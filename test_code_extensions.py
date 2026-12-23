#!/usr/bin/env python3

import argparse
import contextlib
import datetime
import email
import email.message
import gzip
import hashlib
import http.client
import importlib.util
import inspect
import io
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import urllib.error
import urllib.request
import zipfile
from collections.abc import Callable, Iterator, Mapping, Sequence
from typing import Any, ClassVar, Literal, Self
from unittest.mock import MagicMock, call, mock_open, patch

# Dynamically import code-extensions.py module (since filename contains a hyphen)
CODE_EXTENSIONS_PATH = os.path.join(os.path.dirname(__file__), "code-extensions.py")
SPEC = importlib.util.spec_from_file_location("code_extensions", CODE_EXTENSIONS_PATH)
assert SPEC is not None and SPEC.loader is not None
ce = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ce)


_cache_home: tempfile.TemporaryDirectory[str] | None = None
_saved_cache_home: str | None = None
_resolve_extensions_dir_patch = patch.object(
    ce,
    "resolve_extensions_dir",
    side_effect=lambda _code_binary, configured_dir=None: configured_dir,
)
real_resolve_extensions_dir = ce.resolve_extensions_dir


def setUpModule() -> None:
    # Install and update now keep packages in the user's cache directory; point
    # it somewhere disposable so a test never reuses, or prunes, a real one.
    global _cache_home, _saved_cache_home
    _cache_home = tempfile.TemporaryDirectory()
    _saved_cache_home = os.environ.get("XDG_CACHE_HOME")
    os.environ["XDG_CACHE_HOME"] = _cache_home.name
    # Install and update also read, and may rewrite, the editor's
    # extensions.json; only a directory a test configures is ever found.
    _resolve_extensions_dir_patch.start()


def tearDownModule() -> None:
    _resolve_extensions_dir_patch.stop()
    if _saved_cache_home is None:
        os.environ.pop("XDG_CACHE_HOME", None)
    else:
        os.environ["XDG_CACHE_HOME"] = _saved_cache_home
    if _cache_home is not None:
        _cache_home.cleanup()


# =====================================================================
# Engine Compatibility & Semver Tests
# =====================================================================
class TestSemverAndEngineCompatibility(unittest.TestCase):
    def test_parse_version_standard(self) -> None:
        v = ce.parse_version("1.2.3")
        self.assertTrue(v[1])  # is_release
        self.assertEqual(v[0], ((0, 1), (0, 2), (0, 3)))

    def test_parse_version_prerelease(self) -> None:
        v = ce.parse_version("1.2.3-beta.1")
        self.assertFalse(v[1])  # is_release
        self.assertEqual(v[2], ((1, "beta"), (0, 1)))

    def test_is_engine_compatible_cases(self) -> None:
        test_cases = [
            ("1.85.0", "^1.80.0", True),
            ("1.79.0", "^1.80.0", False),
            ("2.0.0", "^1.80.0", False),
            ("1.80.5", "~1.80.0", True),
            ("1.81.0", "~1.80.0", False),
            ("1.86.0-insider", "^1.86.0", True),  # Insider build handling
            ("1.80.5", "1.80.x", True),  # Wildcard range expansion
            ("1.81.0", "1.80.x", False),
            # A caret over a wildcard reaches to the next major.
            ("1.85.0", "^1.80.x", True),
            ("1.79.0", "^1.80.x", False),
            ("2.0.0", "^1.80.x", False),
            ("1.85.0", "^1.x", True),
            ("0.81.0", "^0.80.x", False),  # Caret below 1.0.0 pins the minor
            ("0.80.5", "^0.80.x", True),
            ("1.81.0", "~1.80.x", False),  # Tilde keeps the wildcard's ceiling
            # A comparator applies to the wildcard range as a whole.
            ("1.80.5", ">1.80.x", False),
            ("1.81.0", ">1.80.x", True),
            ("1.80.0", ">=1.80.x", True),
            ("1.80.0", "<1.80.x", False),
            ("1.80.5", "<=1.80.x", True),
            ("1.81.0", "<=1.80.x", False),
            # An unbounded wildcard constrains nothing, comparator or not.
            ("1.85.0", "x", True),
            ("1.85.0", "<=x", True),
            ("1.85.0", ">x", True),
            ("1.85.0", ">=1.80.0 <1.90.0", True),
            ("1.91.0", ">=1.80.0 <1.90.0", False),
            ("1.50.0", "1.0.0 - 2.0.0", True),
            ("2.5.0", "1.0.0 - 2.0.0", False),
            ("1.85.0", "^1.80.0 || ^1.85.0", True),
            ("1.70.0", "^1.80.0 || ^1.85.0", False),
            # An operator spaced from its version is one constraint, not two
            # tokens.
            ("1.85.0", ">= 1.80.0", True),
            ("1.79.0", ">= 1.80.0", False),
            ("1.85.0", "> 1.80.0", True),
            ("1.80.0", "> 1.80.0", False),
            ("1.85.0", "^ 1.80.0", True),
            ("2.0.0", "^ 1.80.0", False),
            ("1.85.0", ">= 1.80.0 < 1.90.0", True),
            ("1.91.0", ">= 1.80.0 < 1.90.0", False),
            ("1.85.0", "*", True),
            ("1.85.0", "", True),
            # A wildcard the expander does not handle fails open instead of
            # letting 'x' sort above every integer and inverting the check.
            ("1.85.0", "1.2.3.x", True),
            ("1.2.3", "1.2.3.x", True),
            # An 'x' in a pre-release identifier is not a wildcard, so the
            # constraint falls through to the normal comparison.
            ("1.3.0", ">= 1.2.3-alpha.x", True),
            ("1.1.0", ">= 1.2.3-alpha.x", False),
            # A bare version is an exact match, not a lower bound.
            ("1.86.0", "1.86.0", True),
            ("1.86.0-insider", "1.86.0", True),  # Insider build of the same release
            ("1.85.0", "1.86.0", False),
            ("1.87.0", "1.86.0", False),
            # A bare partial version is an x-range under npm semantics
            # ('1.86' is '>=1.86.0 <1.87.0', '1' is '>=1.0.0 <2.0.0').
            ("1.86.0", "1.86", True),
            ("1.86.5", "1.86", True),
            ("1.87.0", "1.86", False),
            ("1.85.9", "1.86", False),
            ("1.5.0", "1", True),
            ("2.0.0", "1", False),
            ("0.9.0", "0", True),
            ("1.0.0", "0", False),
            # With an operator a partial is zero-filled, not ranged.
            ("1.86.5", ">= 1.86", True),
            ("1.85.0", ">= 1.86", False),
        ]
        for vs_ver, constraint, expected in test_cases:
            with self.subTest(vs_ver=vs_ver, constraint=constraint):
                self.assertEqual(
                    ce.is_engine_compatible(vs_ver, constraint),
                    expected,
                    f"Failed for vs_ver={vs_ver}, constraint={constraint}",
                )

    def test_expand_x_range(self) -> None:
        self.assertEqual(ce.expand_x_range("1.80.x"), ("1.80.0", "1.81.0"))
        self.assertEqual(ce.expand_x_range("1.x"), ("1.0.0", "2.0.0"))
        self.assertEqual(ce.expand_x_range("x"), ("0.0.0", None))
        self.assertIsNone(ce.expand_x_range("1.80.0"))

    def test_filter_versions(self) -> None:
        versions = [
            {"version": "2.0.0", "targetPlatform": "linux-x64"},
            {"version": "1.9.0", "targetPlatform": "universal"},
            {
                "version": "1.8.0-pre",
                "properties": [
                    {
                        "key": "Microsoft.VisualStudio.Code.PreRelease",
                        "value": "true",
                    }
                ],
            },
            {"version": "1.7.0", "targetPlatform": "win32-x64"},
        ]

        # Standard filtering for linux-x64
        selected = ce.filter_versions(
            versions, target_platform="linux-x64", include_prerelease=False
        )
        version_strings = [v["version"] for v in selected]
        self.assertEqual(version_strings, ["2.0.0", "1.9.0"])

        # Include prerelease
        selected_pre = ce.filter_versions(
            versions, target_platform="linux-x64", include_prerelease=True
        )
        self.assertIn("1.8.0-pre", [v["version"] for v in selected_pre])

        # Newer than filter
        selected_newer = ce.filter_versions(
            versions, target_platform="linux-x64", newer_than="1.9.0"
        )
        self.assertEqual([v["version"] for v in selected_newer], ["2.0.0"])

    def test_filter_versions_ignores_input_order(self) -> None:
        """The early stop must not depend on the order the gallery used."""
        versions = [{"version": v} for v in ("2.0.0", "1.9.0", "1.8.0", "1.7.0")]
        expected = ["2.0.0", "1.9.0"]

        rng = random.Random(0)
        for _ in range(8):
            shuffled = versions[:]
            rng.shuffle(shuffled)
            selected = ce.filter_versions(
                shuffled, target_platform="linux-x64", newer_than="1.8.0"
            )
            self.assertEqual([v["version"] for v in selected], expected)

    def test_filter_versions_skip_and_pinned_versions(self) -> None:
        versions = [{"version": v} for v in ("2.0.0", "1.9.0", "1.8.0")]

        skipped = ce.filter_versions(
            versions, target_platform="linux-x64", skip_versions=["2.0.0"]
        )
        self.assertEqual([v["version"] for v in skipped], ["1.9.0", "1.8.0"])

        pinned = ce.filter_versions(
            versions, target_platform="linux-x64", required_version="1.9.0"
        )
        self.assertEqual([v["version"] for v in pinned], ["1.9.0"])

    def test_filter_versions_prefers_the_exact_platform_build(self) -> None:
        """The universal fallback may lack the native binaries."""
        exact = {"version": "1.0.0", "targetPlatform": "linux-x64"}
        older = {"version": "0.9.0", "targetPlatform": "universal"}
        for fallback in (
            {"version": "1.0.0", "targetPlatform": "universal"},
            {"version": "1.0.0"},
        ):
            for versions in ([fallback, exact, older], [exact, fallback, older]):
                with self.subTest(versions=versions):
                    self.assertEqual(
                        ce.filter_versions(versions, target_platform="linux-x64"),
                        [exact, older],
                    )
                    self.assertEqual(
                        ce.filter_versions(versions, target_platform="win32-x64"),
                        [fallback, older],
                    )

    def test_filter_versions_drops_entries_that_are_not_objects(self) -> None:
        """The one gate every version passes through, so readers can index."""
        versions: list[Any] = ["nonsense", None, {"version": "1.0.0"}]
        selected = ce.filter_versions(versions, target_platform="universal")
        self.assertEqual([v["version"] for v in selected], ["1.0.0"])


# =====================================================================
# TOML Parser & Config Engine
# =====================================================================
class TestTOMLParserAndConfig(unittest.TestCase):
    def test_strip_comment_with_hash_in_quotes(self) -> None:
        line = 'key = "value # with hash" # real comment'
        stripped = ce.strip_comment(line)
        self.assertEqual(stripped, 'key = "value # with hash"')

    def test_strip_comment_with_escaped_quote(self) -> None:
        """An escaped quote must not close the string and expose a later '#'."""
        self.assertEqual(ce.strip_comment(r'token = "a\"b#c"'), r'token = "a\"b#c"')
        self.assertEqual(
            ce.strip_comment(r'key = "foo \" # bar"'), r'key = "foo \" # bar"'
        )
        # A literal string does not process escapes, so it ends at the quote.
        self.assertEqual(ce.strip_comment(r"lit = 'a\' # b"), r"lit = 'a\'")

    def test_unquote_toml_value(self) -> None:
        self.assertEqual(ce.unquote_toml_value('"hello"'), "hello")
        self.assertEqual(ce.unquote_toml_value("'hello'"), "hello")
        self.assertEqual(ce.unquote_toml_value(r'"hello\nworld"'), "hello\nworld")
        # Literal strings keep backslashes verbatim.
        self.assertEqual(ce.unquote_toml_value(r"'a\nb'"), r"a\nb")

    def test_unescape_toml_basic(self) -> None:
        escaped = r"Hello\nWorld\t\"Test\""
        self.assertEqual(ce.unescape_toml_basic(escaped), 'Hello\nWorld\t"Test"')
        self.assertEqual(ce.unescape_toml_basic(r"\u0041\u00e9"), "Aé")
        self.assertEqual(ce.unescape_toml_basic(r"\U0001F600"), "\U0001f600")

    def test_unescape_toml_basic_keeps_bad_escapes_literal(self) -> None:
        for text in (r"\u12", r"\U000", r"\uZZZZ", r"\ud800", r"\q", "\\"):
            with self.subTest(text=text):
                self.assertEqual(ce.unescape_toml_basic(text), text)

    def test_config_value_round_trip(self) -> None:
        """dump_toml output must read back identically with a real parser."""
        cases = [
            {"open_vsx_token": 'a"b#c'},
            {"open_vsx_token": 'to"ken'},
            {"code_binary": r"C:\Program Files\VS Code\code.cmd"},
            {"service_url": "https://example.com/gallery#frag"},
            {
                "min_release_age": "3d",
                "extensions": {"golang.go": {"skip_versions": ["0.39.0"]}},
            },
        ]
        for cfg in cases:
            with self.subTest(cfg=cfg):
                self.assertEqual(ce.parse_toml_text(ce.dump_toml(cfg)), cfg)

    def test_parse_toml_text_rejects_invalid_toml(self) -> None:
        with self.assertRaises(ValueError):
            ce.parse_toml_text("open_vsx = ")

    def test_coerce_config_value(self) -> None:
        self.assertTrue(ce.coerce_config_value("true", bool))
        self.assertFalse(ce.coerce_config_value("FALSE", bool))
        self.assertEqual(ce.coerce_config_value(42, str), "42")
        self.assertEqual(ce.coerce_config_value("hello", str), "hello")

    def test_coerce_config_value_rejects_an_empty_string(self) -> None:
        for val in ("", "   "):
            with self.subTest(val=val), self.assertRaises(ValueError):
                ce.coerce_config_value(val, str)

    def test_resolve_download_target_ignores_a_blank_directory(self) -> None:
        args = argparse.Namespace(download_dir="")
        with patch.object(ce, "get_cache_dir", return_value=None):
            target = ce.resolve_download_target(args, {"download_dir": ""})
        self.addCleanup(
            ce.discard_download_dir, target.directory, target.is_private_temp
        )

        # A blank setting must not put .vsix files in the working directory,
        # where nothing would ever clean them up.
        self.assertTrue(target.is_private_temp)
        self.assertNotEqual(
            os.path.realpath(target.directory), os.path.realpath(os.getcwd())
        )

    def test_load_and_save_config(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            initial_cfg = {
                "min_release_age": "24h",
                "open_vsx": True,
                "extensions": {"charliermarsh.ruff": {"min_release_age": "1d"}},
            }
            ce.save_config(initial_cfg, config_path)

            with patch.object(ce, "get_default_config_path", return_value=config_path):
                loaded_cfg = ce.load_config()
                self.assertEqual(loaded_cfg.get("min_release_age"), "24h")
                self.assertTrue(loaded_cfg.get("open_vsx"))
                # The per-extension table, whose key needs quoting, round-trips.
                self.assertEqual(
                    loaded_cfg["extensions"]["charliermarsh.ruff"]["min_release_age"],
                    "1d",
                )

            if os.name != "nt":
                # The file can hold an access token, so it must not be readable
                # by anyone else.
                self.assertEqual(os.stat(config_path).st_mode & 0o777, 0o600)

    def test_get_default_config_path_ignores_the_working_directory(self) -> None:
        """A config.toml in the CWD must not be picked up: it names the binary
        to execute and the gallery to download from."""
        with tempfile.TemporaryDirectory() as tmp_dir:
            with open(os.path.join(tmp_dir, "config.toml"), "w") as f:
                f.write('code_binary = "/tmp/evil.sh"\n')
            cwd = os.getcwd()
            os.chdir(tmp_dir)
            try:
                with patch.dict(os.environ, {}, clear=False):
                    os.environ.pop("CODE_EXTENSIONS_CONFIG", None)
                    resolved = ce.get_default_config_path()
            finally:
                os.chdir(cwd)
            self.assertNotEqual(
                os.path.realpath(resolved),
                os.path.realpath(os.path.join(tmp_dir, "config.toml")),
            )

    def test_get_default_config_path_honors_explicit_override(self) -> None:
        with patch.dict(os.environ, {"CODE_EXTENSIONS_CONFIG": "/tmp/mine.toml"}):
            self.assertEqual(ce.get_default_config_path(), "/tmp/mine.toml")


# =====================================================================
# In-Place Config Editing Tests
# =====================================================================
HAND_WRITTEN_CONFIG = """\
# My config, hand written.
min-release-age = "12h"   # keep a buffer
unknown-key = "keep me"

# Python is special
[extensions."ms-python.python"]
  ignore = true
  skip-versions = [
    "1.0.0",
  ]
"""


class TestEditTomlText(unittest.TestCase):
    def test_setting_a_key_keeps_comments_spelling_and_unknown_keys(self) -> None:
        edited = ce.edit_toml_text(HAND_WRITTEN_CONFIG, None, "min_release_age", "3d")

        self.assertIn('min-release-age = "3d"   # keep a buffer', edited)
        self.assertIn("# My config, hand written.", edited)
        self.assertIn('unknown-key = "keep me"', edited)
        self.assertIn("# Python is special", edited)

    def test_a_new_global_key_lands_above_the_first_table(self) -> None:
        edited = ce.edit_toml_text(HAND_WRITTEN_CONFIG, None, "open_vsx", True)
        lines = edited.splitlines()

        self.assertIn("open_vsx = true", lines)
        self.assertLess(
            lines.index("open_vsx = true"), lines.index("# Python is special")
        )
        self.assertEqual(ce.parse_toml_text(edited)["open_vsx"], True)

    def test_a_new_extension_key_lands_after_a_multi_line_value(self) -> None:
        edited = ce.edit_toml_text(
            HAND_WRITTEN_CONFIG,
            ("extensions", "ms-python.python"),
            "min_release_age",
            "5d",
        )

        parsed = ce.parse_toml_text(edited)["extensions"]["ms-python.python"]
        self.assertEqual(parsed["min_release_age"], "5d")
        self.assertEqual(parsed["skip-versions"], ["1.0.0"])

    def test_replacing_a_multi_line_value_drops_its_continuation(self) -> None:
        edited = ce.edit_toml_text(
            HAND_WRITTEN_CONFIG,
            ("extensions", "ms-python.python"),
            "skip_versions",
            ["2.0.0", "2.1.0"],
        )

        self.assertNotIn("1.0.0", edited)
        self.assertEqual(
            ce.parse_toml_text(edited)["extensions"]["ms-python.python"][
                "skip-versions"
            ],
            ["2.0.0", "2.1.0"],
        )

    def test_a_missing_table_is_appended(self) -> None:
        edited = ce.edit_toml_text(
            HAND_WRITTEN_CONFIG, ("extensions", "golang.go"), "ignore", True
        )

        self.assertTrue(ce.parse_toml_text(edited)["extensions"]["golang.go"]["ignore"])
        self.assertIn("# My config, hand written.", edited)

    def test_an_appended_table_matches_the_file_s_indentation(self) -> None:
        edited = ce.edit_toml_text(
            HAND_WRITTEN_CONFIG, ("extensions", "golang.go"), "ignore", True
        )
        self.assertIn('[extensions."golang.go"]\n  ignore = true', edited)

        flat = '[extensions."ms-python.python"]\nignore = true\n'
        edited = ce.edit_toml_text(flat, ("extensions", "golang.go"), "ignore", True)
        self.assertIn('[extensions."golang.go"]\nignore = true', edited)

    def test_editing_an_empty_file_writes_a_usable_config(self) -> None:
        edited = ce.edit_toml_text("", None, "min_release_age", "2d")
        self.assertEqual(ce.parse_toml_text(edited)["min_release_age"], "2d")

    def test_deleting_the_last_key_removes_its_table(self) -> None:
        edited = ce.edit_toml_text(
            HAND_WRITTEN_CONFIG,
            ("extensions", "ms-python.python"),
            "skip_versions",
            None,
            delete=True,
        )
        edited = ce.edit_toml_text(
            edited, ("extensions", "ms-python.python"), "ignore", None, delete=True
        )

        self.assertNotIn("extensions", ce.parse_toml_text(edited))
        self.assertIn('unknown-key = "keep me"', edited)

    def test_the_legacy_table_spelling_is_edited_in_place(self) -> None:
        text = '[extension."ms-python.python"]\nignore = true\n'
        edited = ce.edit_toml_text(
            text, ("extensions", "ms-python.python"), "ignore", False
        )

        self.assertEqual(edited, '[extension."ms-python.python"]\nignore = false\n')

    def test_deleting_a_key_that_is_not_there_changes_nothing(self) -> None:
        edited = ce.edit_toml_text(HAND_WRITTEN_CONFIG, None, "open_vsx", None, True)
        self.assertEqual(edited, HAND_WRITTEN_CONFIG)

    def test_crlf_line_endings_survive(self) -> None:
        text = 'min-release-age = "12h"\r\nopen_vsx = true\r\n'
        edited = ce.edit_toml_text(text, None, "min_release_age", "3d")

        self.assertEqual(edited, 'min-release-age = "3d"\r\nopen_vsx = true\r\n')

    def test_update_aborts_when_the_file_cannot_be_parsed(self) -> None:
        # If the file cannot be parsed, the in-memory config is just the
        # empty fallback. The fallback rewrite must not run: it would
        # clobber the user's existing settings.
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            original = 'min-release-age = "12h"\nopen_vsx = [\n'
            with open(config_path, "w") as f:
                f.write(original)
            with (
                contextlib.redirect_stderr(io.StringIO()),
                self.assertRaises(SystemExit),
            ):
                ce.update_config_file(
                    {"min_release_age": "3d"},
                    config_path,
                    None,
                    "min_release_age",
                    "3d",
                )
            with open(config_path) as f:
                self.assertEqual(f.read(), original)

    def test_update_rewrites_a_parsable_file_when_in_place_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            with open(config_path, "w") as f:
                f.write('min-release-age = "12h"\n')

            with (
                contextlib.redirect_stderr(io.StringIO()),
                patch.object(ce, "config_edit_took_effect", return_value=False),
            ):
                ce.update_config_file(
                    {"min_release_age": "3d"},
                    config_path,
                    None,
                    "min_release_age",
                    "3d",
                )
            with open(config_path) as f:
                self.assertEqual(ce.parse_toml_text(f.read())["min_release_age"], "3d")

    def test_config_edit_took_effect_rejects_an_unapplied_edit(self) -> None:
        self.assertTrue(
            ce.config_edit_took_effect(
                'min-release-age = "3d"\n', None, "min_release_age", "3d", False
            )
        )
        self.assertFalse(
            ce.config_edit_took_effect(
                'min-release-age = "12h"\n', None, "min_release_age", "3d", False
            )
        )
        self.assertFalse(
            ce.config_edit_took_effect(
                'min-release-age = "3d"\n', None, "min_release_age", None, True
            )
        )


# =====================================================================
# Release Age Gating Tests
# =====================================================================
class TestReleaseAgeGating(unittest.TestCase):
    def test_parse_age_threshold_valid(self) -> None:
        cases = [
            ("24h", datetime.timedelta(hours=24)),
            ("2d", datetime.timedelta(days=2)),
            ("30m", datetime.timedelta(minutes=30)),
            ("0", datetime.timedelta(0)),
            ("0h", datetime.timedelta(0)),
        ]
        for age_str, expected_td in cases:
            with self.subTest(age_str=age_str):
                self.assertEqual(ce.parse_age_threshold(age_str), expected_td)

    def test_parse_age_threshold_invalid(self) -> None:
        with self.assertRaises(ValueError):
            ce.parse_age_threshold("invalid_age")
        # Blank is what an unset shell variable expands to; it must not turn
        # the gate off. An oversized age must not escape as an OverflowError.
        for age in ("", "  ", "9999999999d"):
            with self.subTest(age=age), self.assertRaises(ValueError):
                ce.parse_age_threshold(age)

    def test_released_long_enough(self) -> None:
        now = datetime.datetime.now(datetime.UTC)
        recent_ts = (now - datetime.timedelta(hours=5)).isoformat()
        old_ts = (now - datetime.timedelta(hours=48)).isoformat()

        min_age = datetime.timedelta(hours=24)

        self.assertTrue(ce.released_long_enough({"lastUpdated": old_ts}, min_age))
        self.assertFalse(ce.released_long_enough({"lastUpdated": recent_ts}, min_age))
        self.assertTrue(ce.released_long_enough({}, min_age))  # missing timestamp

    def test_first_eligible_version(self) -> None:
        now = datetime.datetime.now(datetime.UTC)
        v1_ts = (now - datetime.timedelta(hours=5)).isoformat()  # Too recent
        v2_ts = (now - datetime.timedelta(hours=30)).isoformat()  # Pass
        v3_ts = (now - datetime.timedelta(hours=60)).isoformat()  # Pass

        versions = [
            {"version": "2.0.0", "lastUpdated": v1_ts},
            {"version": "1.9.0", "lastUpdated": v2_ts},
            {"version": "1.8.0", "lastUpdated": v3_ts},
        ]
        min_age = datetime.timedelta(hours=24)
        eligible = ce.first_eligible_version(versions, min_age)
        self.assertEqual(eligible["version"], "1.9.0")


# =====================================================================
# Per-Extension Option Precedence Tests
# =====================================================================
class TestEffectiveExtOptions(unittest.TestCase):
    GLOBAL_AGE: ClassVar[datetime.timedelta] = datetime.timedelta(hours=24)

    def test_a_per_extension_rule_beats_the_global_setting(self) -> None:
        prerelease, age, age_str = ce.effective_ext_options(
            {"include_prerelease": True, "min_release_age": "7d"},
            False,
            self.GLOBAL_AGE,
            "24h",
        )
        self.assertTrue(prerelease)
        self.assertEqual(age, datetime.timedelta(days=7))
        self.assertEqual(age_str, "7d")

    def test_an_explicit_cli_flag_beats_a_per_extension_rule(self) -> None:
        ext_cfg = {"include_prerelease": False, "min_release_age": "7d"}

        prerelease, age, age_str = ce.effective_ext_options(
            ext_cfg,
            True,
            datetime.timedelta(0),
            "0",
            cli_include_prerelease_override=True,
            cli_min_release_age_override=True,
        )
        self.assertTrue(prerelease)
        self.assertEqual(age, datetime.timedelta(0))
        self.assertEqual(age_str, "0")

    def test_an_unparsable_per_extension_age_leaves_the_global_one(self) -> None:
        _, age, age_str = ce.effective_ext_options(
            {"min_release_age": "whenever"}, False, self.GLOBAL_AGE, "24h"
        )
        self.assertEqual(age, self.GLOBAL_AGE)
        self.assertEqual(age_str, "24h")

    def test_no_per_extension_rule_keeps_the_global_settings(self) -> None:
        prerelease, age, _ = ce.effective_ext_options(None, True, self.GLOBAL_AGE)
        self.assertTrue(prerelease)
        self.assertEqual(age, self.GLOBAL_AGE)

    def test_an_unset_global_age_resolves_to_a_concrete_zero(self) -> None:
        """Callers report the age they applied, so it must never read as None."""
        prerelease, age, age_str = ce.effective_ext_options(None, False, None)
        self.assertFalse(prerelease)
        self.assertEqual(age, datetime.timedelta(0))
        self.assertEqual(age_str, "0")

    @patch.object(ce, "cleanup_stale_cache")
    @patch.object(ce, "query_marketplace_extensions")
    @patch.object(ce, "_post_extension_query")
    def test_search_honors_an_explicit_age_over_a_per_extension_rule(
        self, mock_post: MagicMock, mock_details: MagicMock, mock_cleanup: MagicMock
    ) -> None:
        now = datetime.datetime.now(datetime.UTC)
        ext_data = make_mock_gallery_extension(
            "ms-python",
            "python",
            versions_list=[
                {
                    "version": "2024.2.0",
                    "lastUpdated": (now - datetime.timedelta(hours=2)).isoformat(),
                    "targetPlatform": "universal",
                    "properties": [
                        {
                            "key": "Microsoft.VisualStudio.Code.Engine",
                            "value": "^1.80.0",
                        }
                    ],
                }
            ],
        )
        mock_post.return_value = {"results": [{"extensions": [ext_data]}]}
        mock_details.return_value = {"ms-python.python": ext_data}
        extensions_config = {"ms-python.python": {"min_release_age": "30d"}}

        def search(**kwargs: Any) -> Any:
            return ce.query_marketplace_search(
                "python",
                target_platform="universal",
                vscode_version="1.85.0",
                min_release_age=datetime.timedelta(0),
                extensions_config=extensions_config,
                **kwargs,
            )

        # Without the override the 30d rule holds the fresh version back.
        held = search()[0]
        self.assertTrue(held["is_held_back"])
        self.assertEqual(held["eligible"], "in 29d 22h")
        # 'search -a 0' has to be able to override it, like install and info.
        self.assertEqual(
            search(cli_min_release_age_override=True)[0]["eligible"], "2024.2.0"
        )

    @patch.object(ce, "query_marketplace_extensions")
    def test_check_updates_honors_an_explicit_prerelease_flag(
        self, mock_query: MagicMock
    ) -> None:
        now = datetime.datetime.now(datetime.UTC)
        prerelease_props = [
            {"key": "Microsoft.VisualStudio.Code.Engine", "value": "^1.80.0"},
            {"key": "Microsoft.VisualStudio.Code.PreRelease", "value": "true"},
        ]
        ext_data = make_mock_gallery_extension(
            "ms-python",
            "python",
            versions_list=[
                {
                    "version": "2024.3.0",
                    "lastUpdated": (now - datetime.timedelta(days=10)).isoformat(),
                    "targetPlatform": "universal",
                    "properties": prerelease_props,
                }
            ],
        )
        mock_query.return_value = {"ms-python.python": ext_data}
        installed = {"ms-python.python": "2024.1.0"}
        extensions_config = {"ms-python.python": {"include_prerelease": False}}

        def check(**kwargs: Any) -> Any:
            return ce.check_updates(
                installed,
                "universal",
                vscode_version="1.85.0",
                include_prerelease=True,
                min_release_age=datetime.timedelta(0),
                extensions_config=extensions_config,
                **kwargs,
            )

        # The per-extension rule still wins over the global config setting.
        self.assertEqual(check(), [])
        # 'update -p' has to be able to override it, like install and info.
        self.assertEqual(
            check(cli_include_prerelease_override=True)[0]["latest"], "2024.3.0"
        )

    @patch.object(ce, "query_marketplace_extensions")
    def test_held_back_update_shows_the_latest_platform(
        self, mock_query: MagicMock
    ) -> None:
        ext_data = make_mock_gallery_extension(
            "ms-python",
            "python",
            last_updated=datetime.datetime.now(datetime.UTC).isoformat(),
            target_platform="linux-x64",
        )
        mock_query.return_value = {"ms-python.python": ext_data}
        updates = ce.check_updates(
            {"ms-python.python": "2024.1.0"},
            "linux-x64",
            vscode_version="1.85.0",
            min_release_age=datetime.timedelta(days=30),
        )
        self.assertIsNone(updates[0]["eligible"])
        self.assertEqual(updates[0].get("eligible_in"), "30d")

        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.print_updates_table(updates)
        row = out.getvalue().splitlines()[-1]
        self.assertIn("in 30d", row)
        self.assertIn("linux-x64", row)
        self.assertNotIn("universal", row)

    def test_format_wait_duration_boundaries(self) -> None:
        cases = [
            (datetime.timedelta(seconds=5), "<1m"),
            (datetime.timedelta(seconds=59), "<1m"),
            (datetime.timedelta(seconds=60), "1m"),
            (datetime.timedelta(minutes=45), "45m"),
            (datetime.timedelta(minutes=59, seconds=1), "1h"),
            (datetime.timedelta(hours=2, minutes=6, seconds=10), "2h 7m"),
            (datetime.timedelta(hours=23, minutes=59), "23h 59m"),
            (datetime.timedelta(hours=23, minutes=59, seconds=1), "1d"),
            (datetime.timedelta(hours=24, seconds=1), "1d 1h"),
            (datetime.timedelta(days=29, hours=22), "29d 22h"),
            (datetime.timedelta(days=30) - datetime.timedelta(seconds=1), "30d"),
        ]
        for delta, expected in cases:
            with self.subTest(delta=delta):
                label = ce.format_held_back(delta)
                self.assertEqual(ce.format_wait_duration(delta), expected)
                self.assertEqual(label, f"in {expected}")
                self.assertLessEqual(len(label), 12)
        self.assertEqual(ce.format_held_back(None), "held back")

    def test_next_eligible_wait_picks_shortest_wait(self) -> None:
        now = datetime.datetime(2026, 12, 11, 8, 0, tzinfo=datetime.UTC)
        min_age = datetime.timedelta(hours=12)
        versions: list[dict[str, Any]] = [
            {
                "version": "2.0.2",
                "lastUpdated": (now - datetime.timedelta(hours=2)).isoformat(),
            },
            {
                "version": "2.0.1",
                "lastUpdated": (now - datetime.timedelta(hours=10)).isoformat(),
            },
        ]
        self.assertEqual(
            ce.next_eligible_wait(versions, min_age, now=now),
            datetime.timedelta(hours=2),
        )
        # Missing timestamp or elapsed min_age returns None (no wait).
        self.assertIsNone(
            ce.release_wait_remaining({"version": "1.0.0"}, min_age, now=now)
        )
        self.assertIsNone(
            ce.release_wait_remaining(
                {
                    "version": "1.0.0",
                    "lastUpdated": (now - datetime.timedelta(hours=12)).isoformat(),
                },
                min_age,
                now=now,
            )
        )

    def test_print_updates_table_falls_back_to_held_back_without_wait(self) -> None:
        update = make_mock_update()
        update["eligible"] = None
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.print_updates_table([update])
        self.assertIn("held back", out.getvalue().splitlines()[-1])

    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_installed_extensions", return_value=({}, None))
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_info_shows_remaining_wait_for_held_back_versions(
        self, mock_query: MagicMock, mock_installed: MagicMock, mock_vsver: MagicMock
    ) -> None:
        now = datetime.datetime.now(datetime.UTC)
        args = argparse.Namespace(
            extension="ms-python.python",
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            include_prerelease=False,
            no_code_version_check=False,
            min_release_age="24h",
        )
        # Case 1: only a fresh version exists -> shows remaining wait directly.
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python",
                "python",
                versions_list=[
                    {
                        "version": "2024.2.0",
                        "lastUpdated": (now - datetime.timedelta(hours=22)).isoformat(),
                        "targetPlatform": "universal",
                        "properties": [
                            {
                                "key": "Microsoft.VisualStudio.Code.Engine",
                                "value": "^1.80.0",
                            }
                        ],
                    }
                ],
            )
        }
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_info(args, {})
        self.assertRegex(
            out.getvalue(), r"Eligible Ver:.*in 2h.*held back by min-release-age policy"
        )

        # Case 2: older version is eligible -> shows eligible version + latest wait.
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python",
                "python",
                versions_list=[
                    {
                        "version": "2024.2.0",
                        "lastUpdated": (now - datetime.timedelta(hours=22)).isoformat(),
                        "targetPlatform": "universal",
                        "properties": [
                            {
                                "key": "Microsoft.VisualStudio.Code.Engine",
                                "value": "^1.80.0",
                            }
                        ],
                    },
                    {
                        "version": "2024.1.0",
                        "lastUpdated": (now - datetime.timedelta(days=5)).isoformat(),
                        "targetPlatform": "universal",
                        "properties": [
                            {
                                "key": "Microsoft.VisualStudio.Code.Engine",
                                "value": "^1.80.0",
                            }
                        ],
                    },
                ],
            )
        }
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_info(args, {})
        self.assertRegex(
            out.getvalue(), r"Eligible Ver:.*v2024\.1\.0.*latest eligible in 2h"
        )


# =====================================================================
# Malformed Gallery Payload Tests
# =====================================================================
class TestGalleryPayloadHardening(unittest.TestCase):
    """The gallery response is untrusted JSON: one bad record must not take out
    the command that asked for a batch."""

    def test_extension_identity_tolerates_a_broken_entry(self) -> None:
        for entry in ("not-an-object", None, {}, {"publisher": "flat"}):
            with self.subTest(entry=entry):
                ident = ce.extension_identity(entry)
                self.assertEqual(ident.publisher, "")
                self.assertEqual(ident.name, "")

        ident = ce.extension_identity(
            {
                "publisher": {"publisherName": "MS-Python", "displayName": "Microsoft"},
                "extensionName": "Python",
            }
        )
        self.assertEqual(ident.publisher, "MS-Python")
        self.assertEqual(ident.name, "Python")
        self.assertEqual(ident.full_id, "ms-python.python")
        self.assertEqual(ident.publisher_display, "Microsoft")

    def test_version_property_tolerates_a_broken_properties_list(self) -> None:
        self.assertIsNone(ce.version_property(None, "some.key"))
        self.assertIsNone(ce.version_property("nonsense", "some.key"))
        self.assertIsNone(ce.version_property({"properties": "nonsense"}, "some.key"))
        self.assertIsNone(
            ce.version_property({"properties": ["nonsense", {"key": "k"}]}, "k")
        )
        self.assertEqual(
            ce.version_property({"properties": [{"key": "k", "value": "v"}]}, "k"), "v"
        )
        self.assertFalse(ce.is_prerelease("nonsense"))
        self.assertIsNone(ce.get_engine_constraint(None))

    @patch.object(ce, "get_cache_dir", return_value=None)
    @patch.object(ce.time, "sleep")
    def test_post_extension_query_rejects_a_non_object_response(
        self, mock_sleep: MagicMock, mock_cache: MagicMock
    ) -> None:
        resp = MagicMock()
        resp.read.return_value = b'["not", "an", "object"]'
        resp.__enter__.return_value = resp
        resp.__exit__.return_value = None

        with patch.object(ce._url_opener, "open", return_value=resp):
            result = ce._post_extension_query(
                {"dummy": True}, "https://example.com/gallery"
            )
        self.assertIsNone(result)
        # Valid JSON of the wrong shape is a final answer, not a flake.
        self.assertEqual(mock_sleep.call_count, 0)

    @patch.object(ce, "cleanup_stale_cache")
    @patch.object(ce, "_post_extension_query")
    def test_query_marketplace_extensions_skips_unusable_entries(
        self, mock_post: MagicMock, mock_cleanup: MagicMock
    ) -> None:
        good = make_mock_gallery_extension("ms-python", "python")
        mock_post.return_value = {
            "results": [
                {
                    "extensions": [
                        "not-an-object",
                        {"publisher": "flat", "extensionName": "python"},
                        {"publisher": {"publisherName": "ms-python"}},
                        good,
                    ]
                }
            ]
        }
        result = ce.query_marketplace_extensions(["ms-python.python"])
        self.assertEqual(list(result), ["ms-python.python"])

    @patch.object(ce, "cleanup_stale_cache")
    @patch.object(ce, "_post_extension_query", return_value=None)
    def test_query_marketplace_extensions_raises_when_gallery_unreachable(
        self, mock_post: MagicMock, mock_cleanup: MagicMock
    ) -> None:
        # An empty map would read as "nothing installed exists on the gallery",
        # which update reports as "All extensions are up to date!".
        with self.assertRaises(ce.GalleryQueryError):
            ce.query_marketplace_extensions(["ms-python.python"])

    @patch.object(ce, "cleanup_stale_cache")
    @patch.object(ce, "_post_extension_query")
    def test_query_marketplace_extensions_raises_when_one_batch_fails(
        self, mock_post: MagicMock, mock_cleanup: MagicMock
    ) -> None:
        good = make_mock_gallery_extension("ms-python", "python")
        mock_post.side_effect = [{"results": [{"extensions": [good]}]}, None]
        ids = ["ms-python.python"] + [f"pub.ext{i}" for i in range(60)]
        with self.assertRaises(ce.GalleryQueryError):
            ce.query_marketplace_extensions(ids)
        self.assertEqual(mock_post.call_count, 2)

    @patch.object(ce, "cleanup_stale_cache")
    @patch.object(ce, "_post_extension_query")
    def test_query_marketplace_extensions_reports_failed_batches(
        self, mock_post: MagicMock, mock_cleanup: MagicMock
    ) -> None:
        good = make_mock_gallery_extension("ms-python", "python")
        mock_post.side_effect = [None, {"results": [{"extensions": [good]}]}]
        ids = [f"pub.ext{i}" for i in range(50)] + ["ms-python.python"]
        failed: list[str] = []
        result = ce.query_marketplace_extensions(ids, failed_ids=failed)
        self.assertEqual(list(result), ["ms-python.python"])
        self.assertEqual(failed, ids[:50])

    @patch.object(ce, "cleanup_stale_cache")
    @patch.object(ce, "_post_extension_query")
    def test_check_updates_checks_the_batches_that_answered(
        self, mock_post: MagicMock, mock_cleanup: MagicMock
    ) -> None:
        good = make_mock_gallery_extension("ms-python", "python", "2024.2.0")
        installed = {f"pub.ext{i}": "1.0.0" for i in range(50)}
        installed["ms-python.python"] = "2024.1.0"

        def check(unchecked: list[str]) -> Any:
            return ce.check_updates(
                installed,
                "universal",
                vscode_version="1.85.0",
                min_release_age=datetime.timedelta(0),
                unchecked=unchecked,
            )

        mock_post.side_effect = [None, {"results": [{"extensions": [good]}]}]
        unchecked = ce.UncheckedExtensions([], [], [])
        updates = check(unchecked)
        self.assertEqual([u["id"] for u in updates], ["ms-python.python"])
        self.assertEqual(len(unchecked.failed), 50)

        # Nothing checked at all is a failed query, not a partial answer.
        mock_post.side_effect = [None, None]
        with self.assertRaises(ce.GalleryQueryError):
            check(ce.UncheckedExtensions([], [], []))

    @patch.object(ce, "cleanup_stale_cache")
    @patch.object(ce, "_post_extension_query", return_value=None)
    def test_search_raises_when_gallery_unreachable(
        self, mock_post: MagicMock, mock_cleanup: MagicMock
    ) -> None:
        with self.assertRaises(ce.GalleryQueryError):
            ce.query_marketplace_search(
                "python", target_platform="universal", vscode_version="1.85.0"
            )

    @patch.object(ce, "cleanup_stale_cache")
    @patch.object(ce, "_post_extension_query")
    def test_search_falls_back_to_its_payload_when_details_fail(
        self, mock_post: MagicMock, mock_cleanup: MagicMock
    ) -> None:
        good = make_mock_gallery_extension("ms-python", "python", "2024.2.0")
        mock_post.side_effect = [{"results": [{"extensions": [good]}]}, None]
        results = ce.query_marketplace_search(
            "python", target_platform="universal", vscode_version="1.85.0"
        )
        self.assertEqual(results[0]["latest"], "2024.2.0")

    @patch.object(ce, "cleanup_stale_cache")
    @patch.object(ce, "query_marketplace_extensions")
    @patch.object(ce, "_post_extension_query")
    def test_search_skips_unusable_entries(
        self, mock_post: MagicMock, mock_details: MagicMock, mock_cleanup: MagicMock
    ) -> None:
        good = make_mock_gallery_extension("ms-python", "python")
        mock_post.return_value = {"results": [{"extensions": ["not-an-object", good]}]}
        mock_details.return_value = {"ms-python.python": good}

        results = ce.query_marketplace_search(
            "python", target_platform="universal", vscode_version="1.85.0"
        )
        self.assertEqual([r["id"] for r in results], ["ms-python.python"])

    @patch.object(ce, "cleanup_stale_cache")
    @patch.object(ce, "query_marketplace_extensions")
    @patch.object(ce, "_post_extension_query")
    def test_search_survives_versions_sent_as_an_object(
        self, mock_post: MagicMock, mock_details: MagicMock, mock_cleanup: MagicMock
    ) -> None:
        # An object here is truthy, so indexing it with 0 raises KeyError unless
        # the shape is checked before the subscript.
        broken = make_mock_gallery_extension("ms-python", "python")
        broken["versions"] = {"latest": "2024.1.0"}
        mock_post.return_value = {"results": [{"extensions": [broken]}]}
        mock_details.return_value = {}

        results = ce.query_marketplace_search(
            "python", target_platform="universal", vscode_version="1.85.0"
        )
        self.assertEqual([r["id"] for r in results], ["ms-python.python"])
        self.assertEqual(results[0]["latest"], "unknown")


# =====================================================================
# Security & Host Validation Tests
# =====================================================================
class TestSecurityAndHostValidation(unittest.TestCase):
    def test_is_open_vsx_url(self) -> None:
        cases = [
            ("https://open-vsx.org/vscode/gallery", True),
            ("https://sub.open-vsx.org/gallery", True),
            ("https://open-vsx.org.attacker.com/vscode/gallery", False),
            ("https://marketplace.visualstudio.com", False),
            ("", False),
        ]
        for url, expected in cases:
            with self.subTest(url=url):
                self.assertEqual(ce.is_open_vsx_url(url), expected)

    def test_is_marketplace_url(self) -> None:
        cases = [
            ("https://marketplace.visualstudio.com/_apis/public/gallery", True),
            ("https://ms-python.gallerycdn.vsassets.io/file.vsix", True),
            ("https://marketplace.visualstudio.com.attacker.com/gallery", False),
            ("https://open-vsx.org/vscode/gallery", False),
            ("https://vsx.internal.example.com/gallery", False),
            ("", False),
        ]
        for url, expected in cases:
            with self.subTest(url=url):
                self.assertEqual(ce.is_marketplace_url(url), expected)

    def test_resolve_token_for_service_withholds_from_the_marketplace(self) -> None:
        args = argparse.Namespace(open_vsx_token="secret_pat", open_vsx=None)
        config = {"open_vsx_token": "secret_pat"}

        # A token set for some other registry must not reach Microsoft's.
        self.assertIsNone(
            ce.resolve_token_for_service(ce.DEFAULT_SERVICE_URL, args, config)
        )
        self.assertIsNone(
            ce.resolve_token_for_service(
                ce.DEFAULT_SERVICE_URL, argparse.Namespace(open_vsx=None), config
            )
        )

        # Open VSX itself, an explicit --open-vsx, and a self-hosted registry all
        # still get it.
        self.assertEqual(
            ce.resolve_token_for_service(ce.OPEN_VSX_SERVICE_URL, args, config),
            "secret_pat",
        )
        self.assertEqual(
            ce.resolve_token_for_service(
                "https://vsx.internal.example.com/gallery", args, config
            ),
            "secret_pat",
        )
        self.assertEqual(
            ce.resolve_token_for_service(
                ce.OPEN_VSX_SERVICE_URL,
                argparse.Namespace(open_vsx=True),
                {"open_vsx_token": "secret_pat"},
            ),
            "secret_pat",
        )

    def test_resolve_token_for_service_without_a_token_configured(self) -> None:
        args = argparse.Namespace(open_vsx=None)
        with patch.dict(os.environ, {}, clear=True):
            self.assertIsNone(
                ce.resolve_token_for_service(ce.DEFAULT_SERVICE_URL, args, {})
            )
            self.assertIsNone(
                ce.resolve_token_for_service(ce.OPEN_VSX_SERVICE_URL, args, {})
            )

    def test_auth_stripping_redirect_handler_cross_host(self) -> None:
        handler = ce._AuthStrippingRedirectHandler()

        orig_req = urllib.request.Request(
            "https://marketplace.visualstudio.com/download",
            headers={"Authorization": "Bearer secret_token"},
        )
        new_req = urllib.request.Request("https://cdn.vsassets.io/file.vsix")

        result = handler.redirect_request(
            orig_req,
            None,
            302,
            "Found",
            email.message_from_string(""),
            new_req.full_url,
        )

        self.assertNotIn("Authorization", result.headers)
        self.assertNotIn("Authorization", result.unredirected_hdrs)

    def test_auth_stripping_redirect_handler_same_host(self) -> None:
        handler = ce._AuthStrippingRedirectHandler()

        orig_req = urllib.request.Request(
            "https://marketplace.visualstudio.com/download",
            headers={"Authorization": "Bearer secret_token"},
        )
        new_req = urllib.request.Request(
            "https://marketplace.visualstudio.com/final_download"
        )

        result = handler.redirect_request(
            orig_req,
            None,
            302,
            "Found",
            email.message_from_string(""),
            new_req.full_url,
        )

        self.assertEqual(result.headers.get("Authorization"), "Bearer secret_token")

    def test_auth_stripping_redirect_handler_scheme_or_port_change(self) -> None:
        handler = ce._AuthStrippingRedirectHandler()
        cases = {
            "http://marketplace.visualstudio.com/final_download": False,
            "https://marketplace.visualstudio.com:8443/final_download": False,
            "https://marketplace.visualstudio.com:443/final_download": True,
        }
        for new_url, keeps_token in cases.items():
            with self.subTest(new_url=new_url):
                orig_req = urllib.request.Request(
                    "https://marketplace.visualstudio.com/download",
                    headers={"Authorization": "Bearer secret_token"},
                )
                result = handler.redirect_request(
                    orig_req,
                    None,
                    302,
                    "Found",
                    email.message_from_string(""),
                    new_url,
                )
                self.assertEqual("Authorization" in result.headers, keeps_token)

    def test_safe_filename_part(self) -> None:
        self.assertEqual(ce.safe_filename_part("ms-python.python"), "ms-python.python")
        self.assertEqual(ce.safe_filename_part("../../../etc/passwd"), "etc_passwd")
        self.assertEqual(ce.safe_filename_part(".."), "unknown")
        self.assertEqual(ce.safe_filename_part("", "publisher"), "publisher")

    def test_vsix_filename_is_a_single_path_component(self) -> None:
        name = ce.vsix_filename("../../etc", "pa/ss", "1.0.0", "linux-x64")
        self.assertNotIn("/", name)
        self.assertNotIn("\\", name)
        self.assertTrue(name.endswith(".vsix"))

    def test_ansi_stripping_stream_filters_every_write_path(self) -> None:
        sink = io.StringIO()
        stream = ce._AnsiStrippingStream(sink)
        stream.write("\033[91mred\033[0m\n")
        # writelines must not reach the wrapped stream directly.
        stream.writelines(["\033[92mgreen\033[0m\n", "plain\n"])
        self.assertEqual(sink.getvalue(), "red\ngreen\nplain\n")
        # Everything else still delegates.
        self.assertFalse(stream.isatty())


# =====================================================================
# Atomic Cache & File Security Tests
# =====================================================================
class TestAtomicCacheAndFileSecurity(unittest.TestCase):
    def test_write_cache_atomically(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            cache_file = os.path.join(tmp_dir, "test_cache.json")
            payload = {"data": "test_value"}

            ce.write_cache_atomically(cache_file, payload)

            self.assertTrue(os.path.exists(cache_file))
            with open(cache_file) as f:
                self.assertEqual(json.load(f), payload)
            # No half-written temporary file may survive a successful write.
            self.assertEqual(os.listdir(tmp_dir), ["test_cache.json"])

    def test_write_cache_atomically_leaves_nothing_behind_on_failure(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            cache_file = os.path.join(tmp_dir, "test_cache.json")
            ce.write_cache_atomically(cache_file, {"good": 1})

            with self.assertRaises(TypeError):
                ce.write_cache_atomically(cache_file, {"bad": object()})

            # The previous entry survives and no .tmp is left over.
            self.assertEqual(os.listdir(tmp_dir), ["test_cache.json"])
            with open(cache_file) as f:
                self.assertEqual(json.load(f), {"good": 1})

    def test_write_cache_atomically_ignores_unwritable_directory(self) -> None:
        if os.name == "nt":
            self.skipTest("POSIX permissions only")
        with tempfile.TemporaryDirectory() as tmp_dir:
            os.chmod(tmp_dir, 0o500)
            try:
                # Caching is best-effort; an unwritable cache dir must not raise.
                ce.write_cache_atomically(os.path.join(tmp_dir, "c.json"), {"a": 1})
            finally:
                os.chmod(tmp_dir, 0o700)

    def test_is_cache_file(self) -> None:
        self.assertTrue(ce.is_cache_file("vscode_ext_cache_12345.json"))
        self.assertTrue(ce.is_cache_file("vscode_ext_cache_12345.tmp"))
        self.assertFalse(ce.is_cache_file("other_file.json"))

    def test_clean_spares_a_temp_file_a_concurrent_run_may_own(self) -> None:
        with (
            tempfile.TemporaryDirectory() as cache_dir,
            tempfile.TemporaryDirectory() as temp_dir,
        ):
            fresh = os.path.join(cache_dir, "vscode_ext_cache_a.json.999.tmp")
            stale = os.path.join(cache_dir, "vscode_ext_cache_b.json.998.tmp")
            entry = os.path.join(cache_dir, "vscode_ext_cache_c.json")
            for path in (fresh, stale, entry):
                with open(path, "w") as f:
                    f.write("{}")
            old = time.time() - 7200
            os.utime(stale, (old, old))

            with (
                patch.object(ce, "get_cache_dir", return_value=cache_dir),
                patch.object(ce.tempfile, "gettempdir", return_value=temp_dir),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                ce.handle_clean(MagicMock(), {})

            # A .tmp younger than an hour belongs to a run still writing it;
            # removing it would make its os.replace fail.
            self.assertEqual(
                sorted(os.listdir(cache_dir)), ["vscode_ext_cache_a.json.999.tmp"]
            )


# =====================================================================
# CLI Command & Binary Logic Tests
# =====================================================================
class TestCLIAndBinaryParsing(unittest.TestCase):
    def test_parse_code_binary_string(self) -> None:
        res = ce.parse_code_binary("code")
        self.assertEqual(len(res), 1)
        self.assertTrue(os.path.basename(res[0]).startswith("code"))

    def test_parse_code_binary_list(self) -> None:
        cmd = ce.parse_code_binary(["code-insiders", "--user-data-dir", "/tmp/dir"])
        self.assertEqual(cmd[1:], ["--user-data-dir", "/tmp/dir"])

    def test_parse_code_binary_falls_back_for_anything_else(self) -> None:
        """The config file can hold any TOML value under 'code_binary'."""
        self.assertTrue(ce.parse_code_binary(None)[0].endswith("code"))
        self.assertTrue(ce.parse_code_binary([])[0].endswith("code"))
        self.assertEqual(ce.parse_code_binary(42), ["42"])

    def test_run_code_cmd_rejects_a_negative_retry_count(self) -> None:
        """Otherwise the loop body never runs and the command silently no-ops."""
        with self.assertRaises(ValueError):
            ce.run_code_cmd(["code", "--version"], retries=-1)

    def test_eligible_update_version_refuses_a_held_back_update(self) -> None:
        update = make_mock_update()
        self.assertEqual(ce.eligible_update_version(update), "2024.2.0")
        update["eligible"] = None
        with self.assertRaises(RuntimeError):
            ce.eligible_update_version(update)

    def test_resolve_update_url_prefers_the_url_the_gallery_gave(self) -> None:
        update = make_mock_update()
        self.assertEqual(
            ce.resolve_update_url(update, ce.DEFAULT_SERVICE_URL),
            update["eligible_download_url"],
        )
        update["eligible_download_url"] = None
        self.assertIn(
            "/publishers/ms-python/vsextensions/python/2024.2.0/vspackage",
            ce.resolve_update_url(update, "https://example.com/gallery"),
        )

    def test_run_list_picker_handles_an_empty_list(self) -> None:
        """The window height clamps to one row, so an empty list would index [0]
        and the cursor arithmetic would divide by zero."""

        def boom(
            *args: object, **kwargs: object
        ) -> Any:  # pragma: no cover - must not be reached
            raise AssertionError("nothing should be rendered for an empty list")

        action, selected, cursor, top = ce.run_list_picker(
            0,
            layout=boom,
            header=boom,
            row=boom,
            actions=[],
            unit_label="thing",
        )
        self.assertEqual((action, selected, cursor, top), ("quit", [], 0, 0))

    @unittest.skipUnless(ce.HAS_TTY, "get_key reads a POSIX terminal")
    def test_get_key_reports_backspace(self) -> None:
        import select
        import termios
        import tty

        for raw in (b"\x7f", b"\x08"):
            with (
                self.subTest(raw=raw),
                patch.object(sys.stdin, "fileno", return_value=0),
                patch.object(termios, "tcgetattr", return_value=[]),
                patch.object(termios, "tcsetattr"),
                patch.object(tty, "setraw"),
                patch.object(select, "select", return_value=([0], [], [])),
                patch.object(os, "read", return_value=raw),
            ):
                self.assertEqual(ce.get_key(), "backspace")

    def test_run_list_picker_hands_back_the_scroll_offset(self) -> None:
        """The caller resumes with it, so leaving the list must not reset the
        window to wherever the cursor happens to sit."""
        with (
            patch.object(ce, "get_key", return_value="q"),
            patch.object(
                ce.shutil, "get_terminal_size", return_value=os.terminal_size((80, 9))
            ),
            contextlib.redirect_stdout(io.StringIO()),
        ):

            def layout(cols: int) -> tuple[dict[str, int], int]:
                return {}, 40

            def header(widths: dict[str, int]) -> str:
                return "header"

            def row(
                i: int, widths: dict[str, int], is_cursor: bool, is_selected: bool
            ) -> str:
                return f"row {i}"

            action, _selected, cursor, top = ce.run_list_picker(
                100,
                layout=layout,
                header=header,
                row=row,
                actions=[],
                unit_label="thing",
                cursor_idx=50,
                top=48,
            )
        self.assertEqual((action, cursor, top), ("quit", 50, 48))

    @patch("subprocess.run")
    @patch.object(ce.time, "sleep")
    def test_run_code_cmd_backs_off_exponentially(
        self, mock_sleep: MagicMock, mock_run: MagicMock
    ) -> None:
        """Retries are kept (the code CLI can flake), but wait longer each time."""
        mock_run.side_effect = [
            subprocess.CalledProcessError(1, "code"),
            subprocess.CalledProcessError(1, "code"),
            subprocess.CalledProcessError(1, "code"),
            subprocess.CompletedProcess("code", 0, stdout="ok", stderr=""),
        ]
        with contextlib.redirect_stderr(io.StringIO()):
            result = ce.run_code_cmd(["code", "--version"], retries=3, delay=1.0)
        self.assertEqual(result.stdout, "ok")
        self.assertEqual(mock_sleep.call_args_list, [call(1.0), call(2.0), call(4.0)])

    @patch("subprocess.run")
    @patch.object(ce.time, "sleep")
    def test_run_code_cmd_raises_after_exhausting_retries(
        self, mock_sleep: MagicMock, mock_run: MagicMock
    ) -> None:
        mock_run.side_effect = subprocess.CalledProcessError(1, "code")
        with (
            contextlib.redirect_stderr(io.StringIO()),
            self.assertRaises(subprocess.CalledProcessError),
        ):
            ce.run_code_cmd(["code", "--version"], retries=2, delay=1.0)
        self.assertEqual(mock_sleep.call_args_list, [call(1.0), call(2.0)])

    def test_assert_safe_for_cmd_shell_accepts_plain_paths(self) -> None:
        # Parentheses are inert inside the quoting cmd sees and appear in
        # ordinary install dirs like 'Program Files (x86)'.
        ce._assert_safe_for_cmd_shell(
            ["C:\\Program Files (x86)\\Microsoft VS Code\\bin\\code.cmd", "-"]
        )

    def test_assert_safe_for_cmd_shell_rejects_quotes_and_percent(self) -> None:
        for bad in (["code.cmd", 'a"b'], ["code.cmd", "%PATH%"]):
            with self.assertRaises(OSError):
                ce._assert_safe_for_cmd_shell(bad)

    @patch("subprocess.run")
    def test_get_installed_extensions(self, mock_run: MagicMock) -> None:
        mock_run.return_value = MagicMock(
            stdout="ms-python.python@2023.1.0\ncharliermarsh.ruff@0.0.1\n",
            returncode=0,
        )
        installed = ce.get_installed_extensions("code")
        self.assertEqual(
            installed,
            {
                "ms-python.python": "2023.1.0",
                "charliermarsh.ruff": "0.0.1",
            },
        )


# Helper to construct mock gallery extension data
def make_mock_gallery_extension(
    pub_name: str = "ms-python",
    ext_name: str = "python",
    version: str = "2024.2.0",
    last_updated: str | None = None,
    properties: list[dict[str, str]] | None = None,
    categories: list[str] | None = None,
    target_platform: str = "universal",
    versions_list: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    if last_updated is None:
        last_updated = (
            datetime.datetime.now(datetime.UTC) - datetime.timedelta(days=7)
        ).isoformat()
    if versions_list is None:
        versions_list = [
            {
                "version": version,
                "lastUpdated": last_updated,
                "targetPlatform": target_platform,
                "properties": properties
                or [
                    {"key": "Microsoft.VisualStudio.Code.Engine", "value": "^1.80.0"},
                    {
                        "key": "Microsoft.VisualStudio.Services.Links.Source",
                        "value": "https://github.com/example/repo",
                    },
                    {
                        "key": "Microsoft.VisualStudio.Services.Links.Getstarted",
                        "value": "https://example.com/docs",
                    },
                    {
                        "key": "Microsoft.VisualStudio.Services.Content.Pricing",
                        "value": "Free",
                    },
                ],
                "files": [
                    {
                        "assetType": "Microsoft.VisualStudio.Services.VSIXPackage",
                        "source": f"https://marketplace.visualstudio.com/download/{pub_name}.{ext_name}/{version}",
                    }
                ],
            }
        ]
    return {
        "publisher": {"publisherName": pub_name, "displayName": pub_name.capitalize()},
        "extensionName": ext_name,
        "displayName": f"{pub_name}.{ext_name}",
        "shortDescription": f"Test description for {pub_name}.{ext_name}",
        "categories": categories or ["Programming Languages"],
        "versions": versions_list,
    }


# Helper to construct a check_updates() entry
def make_mock_update(
    pub_name: str = "ms-python",
    ext_name: str = "python",
    installed: str = "2024.1.0",
    latest: str = "2024.2.0",
    eligible: str = "2024.2.0",
) -> dict[str, Any]:
    url = f"https://example.com/{ext_name}.vsix"
    return {
        "id": f"{pub_name}.{ext_name}",
        "publisher": pub_name,
        "name": ext_name,
        "installed": installed,
        "latest": latest,
        "eligible": eligible,
        "eligible_platform": "universal",
        "latest_platform": "universal",
        "latest_release_date": "2024-01-01",
        "eligible_release_date": "2024-01-01",
        "latest_download_url": url,
        "eligible_download_url": url,
    }


# =====================================================================
# Network Retry & Extension ID Validation Tests
# =====================================================================
class TestNetworkRetryAndIDValidation(unittest.TestCase):
    def test_is_valid_extension_id(self) -> None:
        valid_ids = [
            "ms-python.python",
            "charliermarsh.ruff",
            "golang.go",
            "pub.name-with-hyphens",
            "pub_name.ext_name",
            "pub.ext.sub",
            "A.B",
            "a1.b2",
        ]
        for vid in valid_ids:
            with self.subTest(vid=vid):
                self.assertTrue(ce.is_valid_extension_id(vid))

        invalid_ids = [
            "python",  # no dot
            "ms-python.python&calc",
            "ms-python.python|dir",
            "ms-python.python;ls",
            "../../etc/passwd",
            "foo..bar",
            "",
            None,
            123,
            " . ",
            # Padding is rejected rather than stripped, so what is validated is
            # exactly what the caller goes on to use as a lookup key.
            "ms-python.python ",
            " ms-python.python",
        ]
        for iid in invalid_ids:
            with self.subTest(iid=iid):
                self.assertFalse(ce.is_valid_extension_id(iid))

    @patch.object(ce, "get_cache_dir", return_value=None)
    @patch.object(ce.time, "sleep")
    def test_post_extension_query_retries_on_json_decode_error(
        self, mock_sleep: MagicMock, mock_cache: MagicMock
    ) -> None:
        resp_bad = MagicMock()
        resp_bad.read.return_value = b"<!DOCTYPE html><html>Gateway Error</html>"
        resp_bad.__enter__.return_value = resp_bad
        resp_bad.__exit__.return_value = None

        resp_good = MagicMock()
        resp_good.read.return_value = b'{"results": [{"extensions": []}]}'
        resp_good.__enter__.return_value = resp_good
        resp_good.__exit__.return_value = None

        with (
            patch.object(ce._url_opener, "open", side_effect=[resp_bad, resp_good]),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            result = ce._post_extension_query(
                {"dummy": True}, "https://example.com/gallery"
            )
        self.assertEqual(result, {"results": [{"extensions": []}]})
        mock_sleep.assert_called_once()

    @patch.object(ce, "get_cache_dir", return_value=None)
    @patch.object(ce.time, "sleep")
    def test_post_extension_query_retries_on_incomplete_read(
        self, mock_sleep: MagicMock, mock_cache: MagicMock
    ) -> None:
        resp_good = MagicMock()
        resp_good.read.return_value = b'{"results": []}'
        resp_good.__enter__.return_value = resp_good
        resp_good.__exit__.return_value = None

        with (
            patch.object(
                ce._url_opener,
                "open",
                side_effect=[http.client.IncompleteRead(b"partial"), resp_good],
            ),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            result = ce._post_extension_query(
                {"dummy": True}, "https://example.com/gallery"
            )
        self.assertEqual(result, {"results": []})
        mock_sleep.assert_called_once()

    @patch.object(ce, "get_cache_dir", return_value=None)
    @patch.object(ce.time, "sleep")
    def test_post_extension_query_retries_a_refused_connection(
        self, mock_sleep: MagicMock, mock_cache: MagicMock
    ) -> None:
        # urllib wraps a connect-phase OSError into URLError, so this never
        # reaches the ConnectionError clause; the URLError arm has to recognize
        # the wrapped cause or a refused connection fails on the first attempt.
        refused = urllib.error.URLError(
            ConnectionRefusedError(111, "Connection refused")
        )

        resp_good = MagicMock()
        resp_good.read.return_value = b'{"results": []}'
        resp_good.__enter__.return_value = resp_good
        resp_good.__exit__.return_value = None

        with (
            patch.object(ce._url_opener, "open", side_effect=[refused, resp_good]),
            contextlib.redirect_stderr(io.StringIO()) as err,
        ):
            result = ce._post_extension_query(
                {"dummy": True}, "https://example.com/gallery"
            )
        self.assertEqual(result, {"results": []})
        mock_sleep.assert_called_once()
        self.assertIn("connection failed", err.getvalue())

    @patch.object(ce, "get_cache_dir", return_value=None)
    @patch.object(ce.time, "sleep")
    def test_post_extension_query_exhausts_retries_on_persistent_bad_json(
        self, mock_sleep: MagicMock, mock_cache: MagicMock
    ) -> None:
        resp_bad = MagicMock()
        resp_bad.read.return_value = b"garbage"
        resp_bad.__enter__.return_value = resp_bad
        resp_bad.__exit__.return_value = None

        with (
            patch.object(ce._url_opener, "open", return_value=resp_bad),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            result = ce._post_extension_query(
                {"dummy": True}, "https://example.com/gallery"
            )
        self.assertIsNone(result)
        self.assertEqual(mock_sleep.call_count, 3)


# =====================================================================
# Package Download Tests
# =====================================================================
class FakeDownloadResponse:
    """Minimal stand-in for the object _url_opener.open() hands back."""

    def __init__(self, body: bytes, headers: Mapping[str, str] | None = None) -> None:
        self._body: bytes = body
        self._pos: int = 0
        self.headers: email.message.Message = email.message_from_string("")
        for key, value in (headers or {}).items():
            self.headers[key] = value

    def read(self, size: int = -1) -> bytes:
        end = len(self._body) if size < 0 else self._pos + size
        chunk = self._body[self._pos : end]
        self._pos += len(chunk)
        return chunk

    def __enter__(self) -> Self:
        return self

    def __exit__(self, *exc_info: object) -> Literal[False]:
        return False


class TestDownloadVsix(unittest.TestCase):
    filepath: str = ""

    def setUp(self) -> None:
        tmpdir = tempfile.TemporaryDirectory()
        self.addCleanup(tmpdir.cleanup)
        self.filepath = os.path.join(tmpdir.name, "ext.vsix")

    def download(self, response: FakeDownloadResponse, url: str, **kwargs: Any) -> Any:
        """Run download_vsix against a canned response, returning the Request."""
        captured = {}

        def fake_open(
            req: urllib.request.Request, timeout: float | None = None
        ) -> FakeDownloadResponse:
            captured["req"] = req
            return response

        # download_vsix draws a progress line when stdout is a terminal, which it
        # is when this file is run directly rather than through a pipe.
        with (
            patch.object(ce._url_opener, "open", side_effect=fake_open),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            ce.download_vsix(url, self.filepath, **kwargs)
        return captured["req"]

    def test_download_writes_the_package(self) -> None:
        req = self.download(
            FakeDownloadResponse(b"PK\x03\x04payload"),
            "https://open-vsx.org/api/pub/ext/file.vsix",
        )
        self.assertNotIn("Authorization", req.headers)
        with open(self.filepath, "rb") as f:
            self.assertEqual(f.read(), b"PK\x03\x04payload")

    def test_download_sends_the_token_to_open_vsx(self) -> None:
        req = self.download(
            FakeDownloadResponse(b"payload"),
            "https://open-vsx.org/api/pub/ext/file.vsix",
            token="secret_pat",
        )
        self.assertEqual(req.headers.get("Authorization"), "Bearer secret_pat")

    def test_download_sends_the_token_to_the_configured_service(self) -> None:
        req = self.download(
            FakeDownloadResponse(b"payload"),
            "https://vsx.internal.example.com/files/ext.vsix",
            token="secret_pat",
            service_url="https://vsx.internal.example.com/gallery",
        )
        self.assertEqual(req.headers.get("Authorization"), "Bearer secret_pat")

    def test_download_withholds_the_token_from_any_other_host(self) -> None:
        # The download URL comes out of the gallery response, so a host that is
        # neither the configured service nor Open VSX is served anonymously -
        # Microsoft's CDN, a redirector, or a host a compromised response named.
        cases = [
            (
                "https://marketplace.visualstudio.com/_apis/public/gallery/vspackage",
                None,
            ),
            ("https://ms-python.gallerycdn.vsassets.io/file.vsix", None),
            (
                "https://cdn.example.net/file.vsix",
                "https://vsx.internal.example.com/gallery",
            ),
            ("https://open-vsx.org.attacker.com/file.vsix", ce.OPEN_VSX_SERVICE_URL),
            # A trusted host over http, or on another port, is not trusted.
            ("http://open-vsx.org/file.vsix", ce.OPEN_VSX_SERVICE_URL),
            (
                "http://vsx.internal.example.com:8080/file.vsix",
                "https://vsx.internal.example.com/gallery",
            ),
        ]
        for url, service_url in cases:
            with self.subTest(url=url):
                req = self.download(
                    FakeDownloadResponse(b"payload"),
                    url,
                    token="secret_pat",
                    service_url=service_url,
                )
                self.assertNotIn("Authorization", req.headers)

    def test_download_refuses_an_oversized_package(self) -> None:
        with (
            patch.object(ce, "MAX_VSIX_BYTES", 8),
            self.assertRaises(ce.DOWNLOAD_ERRORS),
        ):
            self.download(
                FakeDownloadResponse(b"x" * 64),
                "https://open-vsx.org/api/pub/ext/file.vsix",
            )
        # A truncated package must never be left behind for --install-extension.
        self.assertFalse(os.path.exists(self.filepath))

    def test_download_refuses_a_corrupt_compressed_package(self) -> None:
        with self.assertRaises(ce.DOWNLOAD_ERRORS):
            self.download(
                FakeDownloadResponse(
                    b"not actually gzip", {"Content-Encoding": "gzip"}
                ),
                "https://open-vsx.org/api/pub/ext/file.vsix",
            )
        # Neither the package nor its partial download is left behind.
        self.assertEqual(os.listdir(os.path.dirname(self.filepath)), [])

    def test_download_refuses_a_truncated_package(self) -> None:
        gzipped = gzip.compress(b"payload" * 100)
        cases = [
            (b"x" * 100, {"Content-Length": "1000"}),
            (gzipped[:-10], {"Content-Encoding": "gzip"}),
        ]
        for body, headers in cases:
            with self.subTest(headers=headers):
                with self.assertRaises(ce.TruncatedDownloadError) as cm:
                    self.download(
                        FakeDownloadResponse(body, headers),
                        "https://open-vsx.org/api/pub/ext/file.vsix",
                    )
                self.assertIsInstance(cm.exception, ce.DOWNLOAD_ERRORS)
                self.assertFalse(ce._is_permanent_download_error(cm.exception))
                self.assertEqual(os.listdir(os.path.dirname(self.filepath)), [])

    def test_download_accepts_an_understated_content_length(self) -> None:
        self.download(
            FakeDownloadResponse(b"payload", {"Content-Length": "3"}),
            "https://open-vsx.org/api/pub/ext/file.vsix",
        )
        self.assertTrue(os.path.exists(self.filepath))

    def test_download_appears_under_its_name_only_once_complete(self) -> None:
        response = FakeDownloadResponse(b"PK\x03\x04payload")
        seen_during_download = []

        def read(size: int) -> bytes:
            seen_during_download.append(os.path.exists(self.filepath))
            return FakeDownloadResponse.read(response, size)

        with patch.object(response, "read", side_effect=read):
            self.download(response, "https://open-vsx.org/api/pub/ext/file.vsix")
        # The cache reuses whatever is at the final name, so a killed run must
        # not leave a truncated file there.
        self.assertEqual(set(seen_during_download), {False})
        self.assertEqual(os.listdir(os.path.dirname(self.filepath)), ["ext.vsix"])

    def test_download_decompresses_a_gzip_encoded_package(self) -> None:
        body = gzip.compress(b"PK\x03\x04payload")

        self.download(
            FakeDownloadResponse(body, {"Content-Encoding": "gzip"}),
            "https://open-vsx.org/api/pub/ext/file.vsix",
        )
        with open(self.filepath, "rb") as f:
            self.assertEqual(f.read(), b"PK\x03\x04payload")

    def test_progress_clamps_an_understated_content_length(self) -> None:
        """A lying Content-Length must not draw >100% or an over-wide bar."""
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            ce.report_download_progress(True, 200, 100)
        text = buf.getvalue()
        self.assertIn("100%", text)
        self.assertNotIn("200%", text)
        bar = text.split("[", 1)[1].split("]", 1)[0]
        self.assertEqual(len(bar), 30)


class TestVsixCache(unittest.TestCase):
    """Downloaded packages are kept per gallery and pruned by last use."""

    root: str = ""

    def setUp(self) -> None:
        tmpdir = tempfile.TemporaryDirectory()
        self.addCleanup(tmpdir.cleanup)
        self.root = tmpdir.name
        patcher = patch.object(ce, "get_cache_dir", return_value=self.root)
        patcher.start()
        self.addCleanup(patcher.stop)

    @staticmethod
    def touch(path: str, age_seconds: float = 0) -> None:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as f:
            f.write(b"payload")
        if age_seconds:
            when = time.time() - age_seconds
            os.utime(path, (when, when))

    def test_cache_is_split_per_gallery(self) -> None:
        marketplace = ce.resolve_download_target(None, {}, ce.DEFAULT_SERVICE_URL)
        open_vsx = ce.resolve_download_target(None, {}, ce.OPEN_VSX_SERVICE_URL)

        self.assertTrue(marketplace.is_cache)
        self.assertFalse(marketplace.is_private_temp)
        self.assertTrue(os.path.isdir(marketplace.directory))
        self.assertEqual(
            os.path.dirname(marketplace.directory), os.path.join(self.root, "vsix")
        )
        self.assertNotEqual(marketplace.directory, open_vsx.directory)
        self.assertEqual(
            marketplace, ce.resolve_download_target(None, {}, ce.DEFAULT_SERVICE_URL)
        )

    def test_cache_folder_names_the_gallery_host(self) -> None:
        self.assertEqual(
            ce.vsix_cache_dir_name(ce.DEFAULT_SERVICE_URL),
            "marketplace.visualstudio.com-8e527b29",
        )
        self.assertEqual(
            ce.vsix_cache_dir_name(ce.OPEN_VSX_SERVICE_URL), "open-vsx.org-5fdd8bc8"
        )
        # Two galleries on one host still get folders of their own.
        self.assertNotEqual(
            ce.vsix_cache_dir_name("https://host.example/a/gallery"),
            ce.vsix_cache_dir_name("https://host.example/b/gallery"),
        )
        self.assertTrue(ce.vsix_cache_dir_name("not a url").startswith("gallery-"))

    def test_an_explicit_download_dir_bypasses_the_cache(self) -> None:
        target = ce.resolve_download_target(
            argparse.Namespace(download_dir="/srv/vsix"), {}, ce.DEFAULT_SERVICE_URL
        )
        self.assertEqual(target, ce.DownloadTarget("/srv/vsix", False, False))

    def test_a_zero_max_age_disables_the_cache_and_empties_it(self) -> None:
        cached = os.path.join(self.root, "vsix", "abc", "pub.ext-1.0.0.vsix")
        self.touch(cached)

        target = ce.resolve_download_target(
            None, {"vsix_cache_max_age": "0"}, ce.DEFAULT_SERVICE_URL
        )
        self.addCleanup(
            ce.discard_download_dir, target.directory, target.is_private_temp
        )

        self.assertFalse(target.is_cache)
        self.assertTrue(target.is_private_temp)
        self.assertFalse(os.path.exists(cached))

    def test_an_invalid_max_age_falls_back_to_the_default(self) -> None:
        self.assertEqual(
            ce.resolve_vsix_cache_max_age({"vsix_cache_max_age": "soon"}),
            ce.parse_age_threshold(ce.DEFAULT_VSIX_CACHE_MAX_AGE),
        )

    def test_prune_removes_only_packages_unused_for_the_max_age(self) -> None:
        service_dir = os.path.join(self.root, "vsix", "abc")
        old = os.path.join(service_dir, "pub.old-1.0.0.vsix")
        fresh = os.path.join(service_dir, "pub.fresh-1.0.0.vsix")
        stale_part = os.path.join(service_dir, "pub.x-1.0.0.vsix.1.part")
        live_part = os.path.join(service_dir, "pub.y-1.0.0.vsix.2.part")
        other = os.path.join(service_dir, "notes.txt")
        self.touch(old, age_seconds=8 * 86400)
        self.touch(fresh, age_seconds=86400)
        self.touch(stale_part, age_seconds=7200)
        # A young .part is a concurrent run still downloading it.
        self.touch(live_part)
        self.touch(other, age_seconds=30 * 86400)

        removed, freed = ce.prune_vsix_cache(
            os.path.join(self.root, "vsix"), datetime.timedelta(days=7)
        )

        self.assertEqual((removed, freed), (2, 2 * len(b"payload")))
        self.assertEqual(
            sorted(os.listdir(service_dir)),
            sorted(os.path.basename(p) for p in (fresh, live_part, other)),
        )

    def test_prune_tolerates_a_missing_cache(self) -> None:
        self.assertEqual(
            ce.prune_vsix_cache(os.path.join(self.root, "nope"), datetime.timedelta(0)),
            (0, 0),
        )

    def test_clean_empties_the_package_cache(self) -> None:
        cached = os.path.join(self.root, "vsix", "abc", "pub.ext-1.0.0.vsix")
        live_part = os.path.join(self.root, "vsix", "abc", "pub.ext-2.0.0.vsix.9.part")
        self.touch(cached)
        self.touch(live_part)
        with (
            tempfile.TemporaryDirectory() as temp_dir,
            patch.object(ce.tempfile, "gettempdir", return_value=temp_dir),
            contextlib.redirect_stdout(io.StringIO()) as out,
        ):
            ce.handle_clean(argparse.Namespace(), {})

        self.assertFalse(os.path.exists(cached))
        self.assertTrue(os.path.exists(live_part))
        self.assertIn("Cleaned 1 file(s)", out.getvalue())


class TestDownloadAndInstallPipeline(unittest.TestCase):
    """Downloads run one at a time while a worker installs finished packages."""

    @staticmethod
    def jobs(*names: str) -> list[Any]:
        return [
            ce.InstallJob(
                display_id=f"pub.{n}",
                version="1.0.0",
                platform="universal",
                url=f"https://example.com/{n}.vsix",
                filepath=f"/nonexistent/{n}.vsix",
            )
            for n in names
        ]

    def run_pipeline(self, jobs: list[Any]) -> list[str]:
        with (
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            # ce is loaded from a path, so mypy only knows it as Any.
            failures: list[str] = ce.download_and_install("code", jobs)
        return failures

    def test_install_overlaps_the_next_download_but_downloads_do_not_overlap(
        self,
    ) -> None:
        first_install_started = threading.Event()
        active_downloads = 0
        max_active_downloads = 0
        lock = threading.Lock()

        def fake_download(url: str, filepath: str, **_kwargs: Any) -> None:
            nonlocal active_downloads, max_active_downloads
            with lock:
                active_downloads += 1
                max_active_downloads = max(max_active_downloads, active_downloads)
            try:
                # Sequential download-then-install would never get here with
                # the first install already running.
                if url.endswith("b.vsix"):
                    self.assertTrue(first_install_started.wait(5))
            finally:
                with lock:
                    active_downloads -= 1

        def fake_install(cmd: Sequence[str], **_kwargs: Any) -> None:
            if cmd[-1].endswith("a.vsix"):
                first_install_started.set()

        with (
            patch.object(ce, "download_vsix", side_effect=fake_download),
            patch.object(ce, "run_code_cmd", side_effect=fake_install) as mock_run,
        ):
            failures = self.run_pipeline(self.jobs("a", "b", "c"))

        self.assertEqual(failures, [])
        self.assertEqual(max_active_downloads, 1)
        # One worker, so installs still happen in download order.
        self.assertEqual(
            [c.args[0][-1] for c in mock_run.call_args_list],
            [f"/nonexistent/{n}.vsix" for n in "abc"],
        )

    def test_failed_download_skips_its_install_only(self) -> None:
        def fake_download(url: str, filepath: str, **_kwargs: Any) -> None:
            if url.endswith("b.vsix"):
                raise OSError("connection reset")

        with (
            patch.object(ce, "download_vsix", side_effect=fake_download),
            patch.object(ce, "run_code_cmd") as mock_run,
        ):
            failures = self.run_pipeline(self.jobs("a", "b", "c"))

        self.assertEqual(failures, ["pub.b"])
        self.assertEqual(mock_run.call_count, 2)

    def test_failed_install_is_reported(self) -> None:
        def fake_install(cmd: Sequence[str], **_kwargs: Any) -> None:
            if cmd[-1].endswith("a.vsix"):
                raise subprocess.CalledProcessError(1, cmd, stderr="bad package")

        with (
            patch.object(ce, "download_vsix"),
            patch.object(ce, "run_code_cmd", side_effect=fake_install),
        ):
            failures = self.run_pipeline(self.jobs("a", "b"))

        self.assertEqual(failures, ["pub.a"])

    def test_interrupt_finishes_the_running_install_and_drops_queued_ones(
        self,
    ) -> None:
        install_started = threading.Event()
        release_install = threading.Event()

        def fake_download(url: str, filepath: str, **_kwargs: Any) -> None:
            if url.endswith("b.vsix"):
                self.assertTrue(install_started.wait(5))
            if url.endswith("c.vsix"):
                # Let the blocked install finish shortly after the interrupt,
                # by which time b has been dropped from the queue.
                threading.Timer(0.2, release_install.set).start()
                raise KeyboardInterrupt

        def fake_install(cmd: Sequence[str], **_kwargs: Any) -> None:
            install_started.set()
            release_install.wait(5)

        with (
            patch.object(ce, "download_vsix", side_effect=fake_download),
            patch.object(ce, "run_code_cmd", side_effect=fake_install) as mock_run,
            self.assertRaises(KeyboardInterrupt),
        ):
            self.run_pipeline(self.jobs("a", "b", "c"))

        # The caller deletes the download directory next, so nothing may
        # still be installing from it once the interrupt propagates.
        mock_run.assert_called_once()
        self.assertTrue(mock_run.call_args.args[0][-1].endswith("a.vsix"))

    def test_interrupt_while_waiting_on_installs_drops_queued_ones(self) -> None:
        """Ctrl-C after the last download must still stop the worker."""
        install_started = threading.Event()
        release_install = threading.Event()
        real_join = threading.Thread.join
        interrupted = False

        def fake_download(url: str, filepath: str, **_kwargs: Any) -> None:
            if url.endswith("c.vsix"):
                self.assertTrue(install_started.wait(5))

        def fake_install(cmd: Sequence[str], **_kwargs: Any) -> None:
            install_started.set()
            release_install.wait(5)

        def join(thread: threading.Thread, timeout: float | None = None) -> None:
            nonlocal interrupted
            if thread.name == "vsix-installer" and not interrupted:
                interrupted = True
                threading.Timer(0.2, release_install.set).start()
                raise KeyboardInterrupt
            real_join(thread, timeout)

        with (
            patch.object(ce, "download_vsix", side_effect=fake_download),
            patch.object(ce, "run_code_cmd", side_effect=fake_install) as mock_run,
            patch.object(threading.Thread, "join", autospec=True, side_effect=join),
            self.assertRaises(KeyboardInterrupt),
        ):
            self.run_pipeline(self.jobs("a", "b", "c"))

        self.assertFalse(any(t.name == "vsix-installer" for t in threading.enumerate()))
        mock_run.assert_called_once()

    def test_jobs_sharing_a_file_are_downloaded_once(self) -> None:
        jobs = self.jobs("a", "a")
        with (
            patch.object(ce, "download_vsix") as mock_download,
            patch.object(ce, "run_code_cmd") as mock_run,
        ):
            failures = self.run_pipeline(jobs)

        self.assertEqual(failures, [])
        mock_download.assert_called_once()
        mock_run.assert_called_once()

    def test_a_cached_package_is_installed_without_downloading(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            cached = os.path.join(tmp_dir, "a.vsix")
            with zipfile.ZipFile(cached, "w") as zf:
                zf.writestr("extension/package.json", "{}")
            old = time.time() - 86400
            os.utime(cached, (old, old))
            damaged = os.path.join(tmp_dir, "b.vsix")
            with open(damaged, "wb") as f:
                f.write(b"PK\x03\x04trunc")
            jobs = [
                job._replace(filepath=path)
                for job, path in zip(
                    self.jobs("a", "b"), (cached, damaged), strict=True
                )
            ]
            with (
                patch.object(ce, "download_vsix") as mock_download,
                patch.object(ce, "run_code_cmd") as mock_run,
                contextlib.redirect_stdout(io.StringIO()) as out,
            ):
                failures = ce.download_and_install("code", jobs, reuse_existing=True)

            self.assertEqual(failures, [])
            # Only the file that is not a valid package is fetched again.
            mock_download.assert_called_once()
            self.assertEqual(mock_download.call_args.args[1], damaged)
            self.assertEqual(mock_run.call_count, 2)
            self.assertIn(
                "Using cached pub.a v1.0.0", ce.ANSI_ESCAPE.sub("", out.getvalue())
            )
            # Reuse counts as use, so the cache keeps the package longer.
            self.assertGreater(os.path.getmtime(cached), old + 3600)
            # The cache keeps what it installed.
            self.assertTrue(os.path.exists(cached))

    def test_a_cached_package_that_fails_to_install_leaves_the_cache(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            cached = os.path.join(tmp_dir, "a.vsix")
            with zipfile.ZipFile(cached, "w") as zf:
                zf.writestr("extension/package.json", "{}")
            jobs = [self.jobs("a")[0]._replace(filepath=cached)]
            with (
                patch.object(ce, "download_vsix") as mock_download,
                patch.object(
                    ce,
                    "run_code_cmd",
                    side_effect=subprocess.CalledProcessError(1, "code", stderr="bad"),
                ),
                contextlib.redirect_stdout(io.StringIO()),
                contextlib.redirect_stderr(io.StringIO()),
            ):
                failures = ce.download_and_install("code", jobs, reuse_existing=True)

            self.assertEqual(failures, ["pub.a"])
            mock_download.assert_not_called()
            # Reuse refreshes its age, so a package left behind would be
            # reused, and fail, on every later run.
            self.assertFalse(os.path.exists(cached))

    def test_existing_files_are_downloaded_again_outside_the_cache(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            existing = os.path.join(tmp_dir, "a.vsix")
            with zipfile.ZipFile(existing, "w") as zf:
                zf.writestr("extension/package.json", "{}")
            jobs = [self.jobs("a")[0]._replace(filepath=existing)]
            with (
                patch.object(ce, "download_vsix") as mock_download,
                patch.object(ce, "run_code_cmd"),
            ):
                self.run_pipeline(jobs)

            mock_download.assert_called_once()

    def test_download_failure_names_the_extension(self) -> None:
        err = io.StringIO()
        with (
            patch.object(ce, "download_vsix", side_effect=OSError("reset")),
            patch.object(ce, "run_code_cmd"),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(err),
        ):
            ce.download_and_install("code", self.jobs("a"))

        self.assertIn("Download of pub.a failed: reset", err.getvalue())

    def test_unexpected_worker_error_is_raised_on_the_caller(self) -> None:
        with (
            patch.object(ce, "download_vsix"),
            patch.object(ce, "run_code_cmd", side_effect=RuntimeError("boom")),
            self.assertRaisesRegex(RuntimeError, "boom"),
        ):
            self.run_pipeline(self.jobs("a", "b"))

    def test_messages_are_printed_above_the_progress_line(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            ce.set_progress_line("  [==] 50%")
            ce.console_print("installed")
            ce.set_progress_line(None)
        # Blank the bar, print the message, then redraw the bar below it.
        self.assertEqual(
            buf.getvalue(), "\r  [==] 50%\r          \rinstalled\n  [==] 50%\n"
        )


# =====================================================================
# CLI Integration Tests: handle_install
# =====================================================================
class TestHandleInstallIntegration(unittest.TestCase):
    config: dict[str, Any]

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        super().__init__(*args, **kwargs)
        self.config: dict[str, Any] = {}

    def setUp(self) -> None:
        self.config = {"extensions": {}}

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_success(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["ms-python.python"],
            file=None,
            include_prerelease=False,
            no_code_version_check=False,
            yes=True,
            min_release_age="0",
            download_dir=None,
            force=False,
        )
        with contextlib.redirect_stdout(io.StringIO()):
            ce.handle_install(args, self.config)

        mock_download.assert_called_once()
        mock_run.assert_called_once()
        self.assertIn("--install-extension", mock_run.call_args[0][0])

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_ignores_a_repeated_extension(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["ms-python.python", "MS-Python.Python@2024.2.0"],
            file=None,
            include_prerelease=False,
            no_code_version_check=False,
            yes=True,
            min_release_age="0",
            download_dir=None,
            force=False,
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_install(args, self.config)

        # Two jobs would race on one .vsix path once installs overlap downloads.
        mock_download.assert_called_once()
        mock_run.assert_called_once()
        self.assertIn("Ignoring 'MS-Python.Python@2024.2.0'", out.getvalue())

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_pinned_version(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        ext_data = make_mock_gallery_extension(
            "ms-python",
            "python",
            versions_list=[
                {
                    "version": "2024.2.0",
                    "targetPlatform": "universal",
                    "properties": [
                        {
                            "key": "Microsoft.VisualStudio.Code.Engine",
                            "value": "^1.80.0",
                        }
                    ],
                    "files": [
                        {
                            "assetType": "Microsoft.VisualStudio.Services.VSIXPackage",
                            "source": "https://marketplace.visualstudio.com/download/2024.2.0",
                        }
                    ],
                },
                {
                    "version": "2024.1.0",
                    "targetPlatform": "universal",
                    "properties": [
                        {
                            "key": "Microsoft.VisualStudio.Code.Engine",
                            "value": "^1.80.0",
                        }
                    ],
                    "files": [
                        {
                            "assetType": "Microsoft.VisualStudio.Services.VSIXPackage",
                            "source": "https://marketplace.visualstudio.com/download/2024.1.0",
                        }
                    ],
                },
            ],
        )
        mock_query.return_value = {"ms-python.python": ext_data}
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["ms-python.python@2024.1.0"],
            file=None,
            include_prerelease=False,
            no_code_version_check=False,
            yes=True,
            min_release_age="0",
            download_dir=None,
            force=False,
        )
        with contextlib.redirect_stdout(io.StringIO()):
            ce.handle_install(args, self.config)

        call_url = mock_download.call_args[0][0]
        self.assertIn("2024.1.0", call_url)
        self.assertIn("2024.1.0", mock_download.call_args[0][1])

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_from_file(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            ),
            "charliermarsh.ruff": make_mock_gallery_extension(
                "charliermarsh", "ruff", "0.1.0"
            ),
        }
        with tempfile.NamedTemporaryFile("w", delete=False) as tf:
            tf.write("# Extension list\nms-python.python\n\ncharliermarsh.ruff\n")
            temp_path = tf.name

        try:
            args = argparse.Namespace(
                code_binary="code",
                service_url=None,
                open_vsx=False,
                open_vsx_token=None,
                extensions=[],
                file=temp_path,
                include_prerelease=False,
                no_code_version_check=False,
                yes=True,
                min_release_age="0",
                download_dir=None,
                force=False,
            )
            with contextlib.redirect_stdout(io.StringIO()):
                ce.handle_install(args, self.config)

            self.assertEqual(mock_download.call_count, 2)
            self.assertEqual(mock_run.call_count, 2)
        finally:
            os.remove(temp_path)

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.2.0"},
    )
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_already_installed_skips(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["ms-python.python"],
            file=None,
            include_prerelease=False,
            no_code_version_check=False,
            yes=True,
            min_release_age="0",
            download_dir=None,
            force=False,
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_install(args, self.config)

        mock_download.assert_not_called()
        mock_run.assert_not_called()
        self.assertIn("already installed", out.getvalue())

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.2.0"},
    )
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_force_reinstalls(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["ms-python.python"],
            file=None,
            include_prerelease=False,
            no_code_version_check=False,
            yes=True,
            min_release_age="0",
            download_dir=None,
            force=True,
        )
        with contextlib.redirect_stdout(io.StringIO()):
            ce.handle_install(args, self.config)

        mock_download.assert_called_once()
        mock_run.assert_called_once()
        self.assertIn("--force", mock_run.call_args[0][0])

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_reports_unresolvable_versions_on_stderr(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["ms-python.python@9.9.9"],
            file=None,
            include_prerelease=False,
            no_code_version_check=False,
            yes=True,
            min_release_age="0",
            download_dir=None,
        )
        with (
            contextlib.redirect_stdout(io.StringIO()) as out,
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit),
        ):
            ce.handle_install(args, self.config)

        self.assertIn("Version '9.9.9'", err.getvalue())
        self.assertNotIn("Version '9.9.9'", out.getvalue())
        mock_download.assert_not_called()

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.2.0"},
    )
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_skips_pinned_version_already_installed(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        for force in (False, True):
            mock_download.reset_mock()
            args = argparse.Namespace(
                code_binary="code",
                service_url=None,
                open_vsx=False,
                open_vsx_token=None,
                extensions=["ms-python.python@2024.2.0"],
                file=None,
                include_prerelease=False,
                no_code_version_check=False,
                yes=True,
                min_release_age="0",
                download_dir=None,
                force=force,
            )
            with (
                self.subTest(force=force),
                contextlib.redirect_stdout(io.StringIO()) as out,
            ):
                ce.handle_install(args, self.config)
                if force:
                    mock_download.assert_called_once()
                else:
                    mock_download.assert_not_called()
                    self.assertIn("(requested version). Skipping.", out.getvalue())

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_installs_what_the_gallery_returned(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        def query(*args: Any, failed_ids: list[str], **kwargs: Any) -> Any:
            failed_ids.append("redhat.java")
            return {
                "ms-python.python": make_mock_gallery_extension(
                    "ms-python", "python", "2024.2.0"
                )
            }

        mock_query.side_effect = query
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["ms-python.python", "redhat.java"],
            file=None,
            include_prerelease=False,
            no_code_version_check=False,
            yes=True,
            min_release_age="0",
            download_dir=None,
        )
        with (
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as cm,
        ):
            ce.handle_install(args, self.config)

        self.assertEqual(cm.exception.code, 1)
        mock_download.assert_called_once()
        self.assertIn(
            "Could not query extension gallery for 'redhat.java'", err.getvalue()
        )

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_held_back_by_release_age_installs_older(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        now = datetime.datetime.now(datetime.UTC)
        ext_data = make_mock_gallery_extension(
            "ms-python",
            "python",
            versions_list=[
                {
                    "version": "2024.2.0",
                    "lastUpdated": (now - datetime.timedelta(hours=2)).isoformat(),
                    "targetPlatform": "universal",
                    "properties": [
                        {
                            "key": "Microsoft.VisualStudio.Code.Engine",
                            "value": "^1.80.0",
                        }
                    ],
                    "files": [
                        {
                            "assetType": "Microsoft.VisualStudio.Services.VSIXPackage",
                            "source": "https://marketplace.visualstudio.com/download/2024.2.0",
                        }
                    ],
                },
                {
                    "version": "2024.1.0",
                    "lastUpdated": (now - datetime.timedelta(hours=48)).isoformat(),
                    "targetPlatform": "universal",
                    "properties": [
                        {
                            "key": "Microsoft.VisualStudio.Code.Engine",
                            "value": "^1.80.0",
                        }
                    ],
                    "files": [
                        {
                            "assetType": "Microsoft.VisualStudio.Services.VSIXPackage",
                            "source": "https://marketplace.visualstudio.com/download/2024.1.0",
                        }
                    ],
                },
            ],
        )
        mock_query.return_value = {"ms-python.python": ext_data}
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["ms-python.python"],
            file=None,
            include_prerelease=False,
            no_code_version_check=False,
            yes=True,
            min_release_age="24h",
            download_dir=None,
            force=False,
        )
        with contextlib.redirect_stdout(io.StringIO()):
            ce.handle_install(args, self.config)

        call_url = mock_download.call_args[0][0]
        self.assertIn("2024.1.0", call_url)

    @patch.object(ce, "run_code_cmd")
    @patch.object(
        ce,
        "download_vsix",
        side_effect=ValueError("package exceeds the 1024MB limit"),
    )
    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_reports_an_oversized_package(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["ms-python.python"],
            file=None,
            include_prerelease=False,
            no_code_version_check=False,
            yes=True,
            min_release_age="0",
            download_dir=None,
            force=False,
        )
        with (
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as exit_ctx,
        ):
            ce.handle_install(args, self.config)

        # A rejected package is a reported failure, not a traceback, and it
        # has to be distinguishable from a successful install.
        self.assertEqual(exit_ctx.exception.code, 1)
        self.assertIn("Download of ms-python.python failed", err.getvalue())
        mock_run.assert_not_called()

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_partial_failure_exits_nonzero(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["no-such.gone", "ms-python.python"],
            file=None,
            include_prerelease=False,
            no_code_version_check=False,
            yes=True,
            min_release_age="0",
            download_dir=None,
            force=False,
        )
        with (
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as exit_ctx,
        ):
            ce.handle_install(args, self.config)

        # The missing extension fails the run, but must not stop the
        # requested ones from being installed first.
        self.assertEqual(exit_ctx.exception.code, 1)
        self.assertIn("not found", err.getvalue())
        mock_download.assert_called_once()
        mock_run.assert_called_once()

    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    def test_handle_install_invalid_id_rejected(
        self, mock_vsver: MagicMock, mock_installed: MagicMock, mock_download: MagicMock
    ) -> None:
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["invalid_id_no_dot", "ms-python.python&calc"],
            file=None,
            include_prerelease=False,
            no_code_version_check=False,
            yes=True,
            min_release_age="0",
            download_dir=None,
            force=False,
        )
        with (
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as exit_ctx,
        ):
            ce.handle_install(args, self.config)

        # Rejecting every spec has to be distinguishable from installing them.
        self.assertEqual(exit_ctx.exception.code, 1)
        mock_download.assert_not_called()
        self.assertIn("Invalid extension ID", err.getvalue())

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_install_tolerates_a_space_before_the_version_pin(
        self,
        mock_query: MagicMock,
        mock_vsver: MagicMock,
        mock_installed: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        # 'pub.name @1.2.3' leaves a trailing space on the id after the rsplit.
        # The gallery response is keyed by the canonical id, so the padded form
        # has to be normalized before the query or the lookup misses and a real
        # extension is reported as not found.
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["ms-python.python @2024.2.0"],
            file=None,
            include_prerelease=False,
            no_code_version_check=False,
            yes=True,
            min_release_age="0",
            download_dir=None,
            force=False,
        )
        with (
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as err,
        ):
            ce.handle_install(args, self.config)

        self.assertEqual(mock_query.call_args[0][0], ["ms-python.python"])
        self.assertNotIn("not found", err.getvalue())
        mock_download.assert_called_once()
        mock_run.assert_called_once()


# =====================================================================
# CLI Integration Tests: handle_update
# =====================================================================
class TestHandleUpdateIntegration(unittest.TestCase):
    config: dict[str, Any]

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        super().__init__(*args, **kwargs)
        self.config: dict[str, Any] = {}

    def setUp(self) -> None:
        self.config = {"extensions": {}}

    def update_args(self, **overrides: Any) -> argparse.Namespace:
        defaults: dict[str, Any] = {
            "code_binary": "code",
            "service_url": None,
            "open_vsx": False,
            "open_vsx_token": None,
            "extensions": [],
            "include_prerelease": False,
            "no_code_version_check": False,
            "dry_run": False,
            "download_dir": None,
            "yes": True,
            "min_release_age": "24h",
        }
        defaults.update(overrides)
        return argparse.Namespace(**defaults)

    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.1.0"},
    )
    @patch.object(ce, "check_updates", return_value=[make_mock_update()])
    @patch.object(ce, "eligible_update_version", side_effect=RuntimeError("unresolved"))
    def test_handle_update_removes_temp_dir_when_building_jobs_fails(
        self,
        mock_eligible: MagicMock,
        mock_check: MagicMock,
        mock_installed: MagicMock,
        mock_vsver: MagicMock,
        mock_download: MagicMock,
    ) -> None:
        temp_dir = tempfile.mkdtemp(prefix="code-extensions-test-")
        self.addCleanup(shutil.rmtree, temp_dir, ignore_errors=True)
        with (
            patch.object(
                ce,
                "resolve_download_target",
                return_value=ce.DownloadTarget(temp_dir, True),
            ),
            contextlib.redirect_stdout(io.StringIO()),
            self.assertRaises(RuntimeError),
        ):
            ce.handle_update(self.update_args(), self.config)

        self.assertFalse(os.path.exists(temp_dir))
        mock_download.assert_not_called()

    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "check_updates", return_value=[])
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.2.0"},
    )
    def test_handle_update_all_up_to_date(
        self, mock_installed: MagicMock, mock_updates: MagicMock, mock_vsver: MagicMock
    ) -> None:
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=[],
            include_prerelease=False,
            no_code_version_check=False,
            dry_run=False,
            download_dir=None,
            yes=True,
            min_release_age="24h",
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_update(args, self.config)

        self.assertIn("All extensions are up to date", out.getvalue())

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.1.0"},
    )
    @patch.object(ce, "check_updates")
    def test_handle_update_yes_installs_eligible(
        self,
        mock_check: MagicMock,
        mock_installed: MagicMock,
        mock_vsver: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_check.return_value = [
            {
                "id": "ms-python.python",
                "publisher": "ms-python",
                "name": "python",
                "installed": "2024.1.0",
                "latest": "2024.2.0",
                "eligible": "2024.2.0",
                "eligible_platform": "universal",
                "latest_platform": "universal",
                "latest_release_date": "2024-01-01",
                "eligible_release_date": "2024-01-01",
                "latest_download_url": "https://example.com/python.vsix",
                "eligible_download_url": "https://example.com/python.vsix",
            }
        ]
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=[],
            include_prerelease=False,
            no_code_version_check=False,
            dry_run=False,
            download_dir=None,
            yes=True,
            min_release_age="24h",
        )
        with contextlib.redirect_stdout(io.StringIO()):
            ce.handle_update(args, self.config)

        mock_download.assert_called_once()
        mock_run.assert_called_once()
        self.assertIn("--install-extension", mock_run.call_args[0][0])

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.1.0", "redhat.java": "1.0.0"},
    )
    @patch.object(ce, "check_updates")
    def test_handle_update_installs_what_it_could_check_then_exits_nonzero(
        self,
        mock_check: MagicMock,
        mock_installed: MagicMock,
        mock_vsver: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        def check(*args: Any, unchecked: Any, **kwargs: Any) -> Any:
            unchecked.failed.append("redhat.java")
            return [make_mock_update(installed="2024.1.0")]

        mock_check.side_effect = check
        with (
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as cm,
        ):
            ce.handle_update(self.update_args(), self.config)

        self.assertEqual(cm.exception.code, 1)
        mock_run.assert_called_once()
        self.assertIn("Could not check 1 extension(s)", err.getvalue())
        self.assertIn("redhat.java", err.getvalue())

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix", side_effect=OSError("connection reset"))
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.1.0"},
    )
    @patch.object(ce, "check_updates")
    def test_handle_update_failed_install_exits_nonzero(
        self,
        mock_check: MagicMock,
        mock_installed: MagicMock,
        mock_vsver: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_check.return_value = [make_mock_update()]
        args = self.update_args()

        with (
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as exit_ctx,
        ):
            ce.handle_update(args, self.config)

        # An update that installed nothing must not look like a clean run to
        # whatever scheduled it.
        self.assertEqual(exit_ctx.exception.code, 1)
        self.assertIn("failed to update", err.getvalue())
        mock_run.assert_not_called()

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.1.0"},
    )
    @patch.object(ce, "check_updates")
    def test_handle_update_without_a_terminal_reports_but_installs_nothing(
        self,
        mock_check: MagicMock,
        mock_installed: MagicMock,
        mock_vsver: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_check.return_value = [make_mock_update()]
        args = self.update_args(yes=None)

        # redirect_stdout hands handle_update a non-tty stream, which is what the
        # piped/cron case looks like.
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_update(args, self.config)

        mock_download.assert_not_called()
        mock_run.assert_not_called()
        output = out.getvalue()
        self.assertIn("Updates available", output)
        self.assertIn("Re-run with -y", output)

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.1.0"},
    )
    @patch.object(ce, "check_updates")
    def test_handle_update_dry_run_still_reports_without_a_terminal(
        self,
        mock_check: MagicMock,
        mock_installed: MagicMock,
        mock_vsver: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_check.return_value = [make_mock_update()]
        args = self.update_args(yes=None, dry_run=True)

        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_update(args, self.config)

        mock_download.assert_not_called()
        mock_run.assert_not_called()
        self.assertIn("Would update 1 extension(s)", out.getvalue())

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.1.0"},
    )
    @patch.object(ce, "check_updates")
    def test_handle_update_dry_run(
        self,
        mock_check: MagicMock,
        mock_installed: MagicMock,
        mock_vsver: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_check.return_value = [
            {
                "id": "ms-python.python",
                "publisher": "ms-python",
                "name": "python",
                "installed": "2024.1.0",
                "latest": "2024.2.0",
                "eligible": "2024.2.0",
                "eligible_platform": "universal",
                "latest_platform": "universal",
                "latest_release_date": "2024-01-01",
                "eligible_release_date": "2024-01-01",
                "latest_download_url": "https://example.com/python.vsix",
                "eligible_download_url": "https://example.com/python.vsix",
            }
        ]
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=[],
            include_prerelease=False,
            no_code_version_check=False,
            dry_run=True,
            download_dir=None,
            yes=True,
            min_release_age="24h",
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_update(args, self.config)

        mock_download.assert_not_called()
        mock_run.assert_not_called()
        self.assertIn("[Dry-run]", out.getvalue())

    @patch.object(ce, "run_code_cmd")
    @patch.object(ce, "download_vsix")
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={
            "ms-python.python": "2024.1.0",
            "charliermarsh.ruff": "0.1.0",
        },
    )
    @patch.object(ce, "check_updates")
    def test_handle_update_targeted_extension(
        self,
        mock_check: MagicMock,
        mock_installed: MagicMock,
        mock_vsver: MagicMock,
        mock_download: MagicMock,
        mock_run: MagicMock,
    ) -> None:
        mock_check.return_value = []
        args = argparse.Namespace(
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            extensions=["python"],
            include_prerelease=False,
            no_code_version_check=False,
            dry_run=False,
            download_dir=None,
            yes=True,
            min_release_age="24h",
        )
        with contextlib.redirect_stdout(io.StringIO()):
            ce.handle_update(args, self.config)

        passed_exts = mock_check.call_args[0][0]
        self.assertEqual(list(passed_exts.keys()), ["ms-python.python"])


# =====================================================================
# CLI Integration Tests: handle_remove
# =====================================================================
class TestHandleRemoveIntegration(unittest.TestCase):
    @patch.object(ce, "run_code_cmd")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.2.0"},
    )
    def test_handle_remove_explicit_with_yes(
        self, mock_installed: MagicMock, mock_run: MagicMock
    ) -> None:
        args = argparse.Namespace(
            code_binary="code",
            yes=True,
            extensions=["ms-python.python"],
        )
        with contextlib.redirect_stdout(io.StringIO()):
            ce.handle_remove(args, {})

        mock_run.assert_called_once()
        self.assertEqual(
            mock_run.call_args[0][0][1:],
            ["--uninstall-extension", "ms-python.python"],
        )

    @patch.object(ce, "run_code_cmd")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.2.0"},
    )
    def test_handle_remove_nonexistent(
        self, mock_installed: MagicMock, mock_run: MagicMock
    ) -> None:
        args = argparse.Namespace(
            code_binary="code",
            yes=True,
            extensions=["other.nonexistent"],
        )
        with (
            contextlib.redirect_stdout(io.StringIO()) as out,
            contextlib.redirect_stderr(io.StringIO()),
        ):
            ce.handle_remove(args, {})

        mock_run.assert_not_called()
        self.assertIn("No matching installed extensions to remove", out.getvalue())

    @patch.object(ce, "run_code_cmd")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.2.0"},
    )
    def test_handle_remove_resolves_partial_names(
        self, mock_installed: MagicMock, mock_run: MagicMock
    ) -> None:
        """Like update and info, remove accepts a partial name."""
        args = argparse.Namespace(
            code_binary="code",
            yes=True,
            extensions=["python"],
        )
        with contextlib.redirect_stdout(io.StringIO()):
            ce.handle_remove(args, {})

        mock_run.assert_called_once()
        self.assertEqual(
            mock_run.call_args[0][0][1:],
            ["--uninstall-extension", "ms-python.python"],
        )

    @patch.object(ce, "run_code_cmd")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.2.0", "redhat.java": "1.0.0"},
    )
    def test_handle_remove_exits_non_zero_when_a_removal_fails(
        self, mock_installed: MagicMock, mock_run: MagicMock
    ) -> None:
        mock_run.side_effect = [
            subprocess.CalledProcessError(1, "code", stderr="locked"),
            None,
        ]
        args = argparse.Namespace(
            code_binary="code",
            yes=True,
            extensions=["ms-python.python", "redhat.java"],
        )
        with (
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as cm,
        ):
            ce.handle_remove(args, {})

        self.assertEqual(cm.exception.code, 1)
        # The failure does not stop the remaining removals.
        self.assertEqual(mock_run.call_count, 2)
        self.assertIn("1 of the selected extension(s) failed", err.getvalue())

    @patch.object(ce, "run_code_cmd")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.2.0"},
    )
    def test_handle_remove_dedupes_repeated_targets(
        self, mock_installed: MagicMock, mock_run: MagicMock
    ) -> None:
        """A full ID and a partial name resolving to it remove the extension once."""
        args = argparse.Namespace(
            code_binary="code",
            yes=True,
            extensions=["ms-python.python", "python"],
        )
        with contextlib.redirect_stdout(io.StringIO()):
            ce.handle_remove(args, {})

        mock_run.assert_called_once()
        self.assertEqual(
            mock_run.call_args[0][0][1:],
            ["--uninstall-extension", "ms-python.python"],
        )


# =====================================================================
# CLI Integration Tests: handle_list
# =====================================================================
class TestHandleListIntegration(unittest.TestCase):
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={
            "ms-python.python": "2024.2.0",
            "charliermarsh.ruff": "0.1.0",
        },
    )
    def test_handle_list_standard(self, mock_installed: MagicMock) -> None:
        args = argparse.Namespace(
            code_binary="code",
            query=None,
            quiet=False,
            outdated=False,
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_list(args, {})

        output = out.getvalue()
        self.assertIn("ms-python.python", output)
        self.assertIn("charliermarsh.ruff", output)
        self.assertIn("Total: 2 extension(s)", output)

    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={
            "ms-python.python": "2024.2.0",
            "charliermarsh.ruff": "0.1.0",
        },
    )
    def test_handle_list_quiet(self, mock_installed: MagicMock) -> None:
        args = argparse.Namespace(
            code_binary="code",
            query=None,
            quiet=True,
            outdated=False,
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_list(args, {})

        output = out.getvalue().strip().splitlines()
        self.assertEqual(output, ["charliermarsh.ruff", "ms-python.python"])

    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={
            "ms-python.python": "2024.2.0",
            "charliermarsh.ruff": "0.1.0",
        },
    )
    def test_handle_list_query_filter(self, mock_installed: MagicMock) -> None:
        args = argparse.Namespace(
            code_binary="code",
            query="ruff",
            quiet=True,
            outdated=False,
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_list(args, {})

        self.assertEqual(out.getvalue().strip(), "charliermarsh.ruff")

    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "check_updates")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={
            "ms-python.python": "2024.1.0",
            "charliermarsh.ruff": "0.1.0",
        },
    )
    def test_handle_list_outdated(
        self, mock_installed: MagicMock, mock_updates: MagicMock, mock_vsver: MagicMock
    ) -> None:
        mock_updates.return_value = [
            {
                "id": "ms-python.python",
                "installed": "2024.1.0",
                "latest": "2024.2.0",
            }
        ]
        args = argparse.Namespace(
            code_binary="code",
            query=None,
            quiet=False,
            outdated=True,
            include_prerelease=False,
            no_code_version_check=False,
            min_release_age="24h",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_list(args, {})

        output = out.getvalue()
        self.assertIn("ms-python.python", output)
        self.assertNotIn("charliermarsh.ruff", output)

    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "check_updates")
    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.1.0", "redhat.java": "1.0.0"},
    )
    def test_handle_list_outdated_reports_unchecked_extensions(
        self, mock_installed: MagicMock, mock_updates: MagicMock, mock_vsver: MagicMock
    ) -> None:
        def check(*args: Any, unchecked: Any, **kwargs: Any) -> Any:
            unchecked.failed.append("redhat.java")
            return [{"id": "ms-python.python", "latest": "2024.2.0"}]

        mock_updates.side_effect = check
        args = argparse.Namespace(
            code_binary="code",
            query=None,
            quiet=True,
            outdated=True,
            include_prerelease=False,
            no_code_version_check=False,
            min_release_age="24h",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
        )
        with (
            contextlib.redirect_stdout(io.StringIO()) as out,
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as cm,
        ):
            ce.handle_list(args, {})

        self.assertEqual(cm.exception.code, 1)
        self.assertEqual(out.getvalue(), "ms-python.python\n")
        self.assertIn("redhat.java", err.getvalue())


# =====================================================================
# CLI Integration Tests: handle_search
# =====================================================================
class TestHandleSearchIntegration(unittest.TestCase):
    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_search")
    def test_handle_search_quiet(
        self, mock_search: MagicMock, mock_vsver: MagicMock, mock_installed: MagicMock
    ) -> None:
        mock_search.return_value = [
            {
                "id": "ms-python.python",
                "displayName": "Python",
                "eligible": "2024.2.0",
                "description": "Python language support",
                "is_held_back": False,
            }
        ]
        args = argparse.Namespace(
            code_binary="code",
            query="python",
            max_results=10,
            quiet=True,
            include_prerelease=False,
            no_code_version_check=False,
            min_release_age="24h",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_search(args, {})

        self.assertEqual(out.getvalue().strip(), "ms-python.python")
        # Quiet output never shows install status, so it must not pay for it.
        mock_installed.assert_not_called()

    @patch.object(ce, "get_installed_extensions", return_value={})
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_marketplace_search")
    def test_handle_search_table_output_non_tty(
        self, mock_search: MagicMock, mock_vsver: MagicMock, mock_installed: MagicMock
    ) -> None:
        mock_search.return_value = [
            {
                "id": "ms-python.python",
                "displayName": "Python",
                "eligible": "2024.2.0",
                "description": "Python language support",
                "is_held_back": False,
            }
        ]
        args = argparse.Namespace(
            code_binary="code",
            query="python",
            max_results=10,
            quiet=False,
            include_prerelease=False,
            no_code_version_check=False,
            min_release_age="24h",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
        )
        with (
            patch("sys.stdin.isatty", return_value=False),
            contextlib.redirect_stdout(io.StringIO()) as out,
        ):
            ce.handle_search(args, {})

        output = out.getvalue()
        self.assertIn("ms-python.python", output)
        self.assertIn("Python", output)
        self.assertIn("Found 1 matching extension(s)", output)


# =====================================================================
# CLI Integration Tests: handle_info
# =====================================================================
class TestHandleInfoIntegration(unittest.TestCase):
    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(
        ce,
        "query_installed_extensions",
        return_value=({"ms-python.python": "2024.1.0"}, None),
    )
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_info_found(
        self, mock_query: MagicMock, mock_installed: MagicMock, mock_vsver: MagicMock
    ) -> None:
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            extension="ms-python.python",
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            include_prerelease=False,
            no_code_version_check=False,
            min_release_age="24h",
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_info(args, {})

        output = out.getvalue()
        self.assertIn("ms-python.python", output)
        self.assertIn("Publisher:", output)
        self.assertIn("Latest Ver:", output)
        self.assertIn("Installed (v2024.1.0)", output)
        self.assertIn("Repository:", output)

    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_installed_extensions", return_value=({}, None))
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_info_survives_a_versions_list_that_is_not_one(
        self, mock_query: MagicMock, mock_installed: MagicMock, mock_vsver: MagicMock
    ) -> None:
        # filter_versions drops every entry it cannot read, and the fallback that
        # reports the newest published version must apply the same check rather
        # than indexing whatever the gallery sent.
        broken = make_mock_gallery_extension("ms-python", "python")
        broken["versions"] = "garbage"
        mock_query.return_value = {"ms-python.python": broken}
        args = argparse.Namespace(
            extension="ms-python.python",
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            include_prerelease=False,
            no_code_version_check=False,
            min_release_age="24h",
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_info(args, {})

        output = out.getvalue()
        self.assertIn("Latest Ver:", output)
        self.assertIn("unknown", output)

    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(
        ce,
        "query_installed_extensions",
        return_value=({}, "Error running 'code --list-extensions': not found"),
    )
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_info_survives_a_missing_code_binary(
        self, mock_query: MagicMock, mock_installed: MagicMock, mock_vsver: MagicMock
    ) -> None:
        mock_query.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            extension="ms-python.python",
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            include_prerelease=False,
            no_code_version_check=False,
            min_release_age="24h",
        )
        # The command is mostly gallery metadata; it must not exit just because
        # the local install cannot be inspected.
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_info(args, {})

        output = out.getvalue()
        self.assertIn("Latest Ver:", output)
        self.assertIn("Unknown", output)
        self.assertNotIn("Not installed", output)

    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_installed_extensions", return_value=({}, None))
    @patch.object(ce, "query_marketplace_search")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_info_partial_name_fallback(
        self,
        mock_exts: MagicMock,
        mock_search: MagicMock,
        mock_installed: MagicMock,
        mock_vsver: MagicMock,
    ) -> None:
        mock_search.return_value = [{"id": "ms-python.python"}]
        mock_exts.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            extension="python",
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            include_prerelease=False,
            no_code_version_check=False,
            min_release_age="24h",
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_info(args, {})

        output = out.getvalue()
        self.assertIn("Showing info for top match 'ms-python.python'", output)
        self.assertIn("ms-python.python", output)

    @patch.object(ce, "get_vscode_version", return_value="1.85.0")
    @patch.object(ce, "query_installed_extensions", return_value=({}, None))
    @patch.object(ce, "query_marketplace_search")
    @patch.object(ce, "query_marketplace_extensions")
    def test_handle_info_searches_rather_than_querying_a_malformed_id(
        self,
        mock_exts: MagicMock,
        mock_search: MagicMock,
        mock_installed: MagicMock,
        mock_vsver: MagicMock,
    ) -> None:
        # A dot alone used to route straight to a by-id query, which can only
        # answer 'not found' for something that is not a well-formed id.
        mock_search.return_value = [{"id": "ms-python.python"}]
        mock_exts.return_value = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            extension="ms-python.python&calc",
            code_binary="code",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            include_prerelease=False,
            no_code_version_check=False,
            min_release_age="24h",
        )
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_info(args, {})

        mock_search.assert_called_once()
        self.assertEqual(mock_search.call_args[0][0], "ms-python.python&calc")
        self.assertIn("Showing info for top match 'ms-python.python'", out.getvalue())


# =====================================================================
# CLI Integration Tests: handle_clean
# =====================================================================
class TestHandleCleanIntegration(unittest.TestCase):
    def test_handle_clean_purges_cache_and_old_temp_dirs(self) -> None:
        with (
            tempfile.TemporaryDirectory() as cache_dir,
            tempfile.TemporaryDirectory() as temp_dir,
        ):
            # Create a stale cache file
            cache_file = os.path.join(cache_dir, "vscode_ext_cache_test.json")
            with open(cache_file, "w") as f:
                f.write('{"data": 123}')

            # Create an old code-extensions temp dir
            ext_temp_dir = os.path.join(temp_dir, "code-extensions-old")
            os.makedirs(ext_temp_dir, exist_ok=True)
            dummy_vsix = os.path.join(ext_temp_dir, "test.vsix")
            with open(dummy_vsix, "w") as f:
                f.write("mock vsix payload")
            old_time = time.time() - 7200
            os.utime(ext_temp_dir, (old_time, old_time))

            args = argparse.Namespace()
            with (
                patch.object(ce, "get_cache_dir", return_value=cache_dir),
                patch.object(ce.tempfile, "gettempdir", return_value=temp_dir),
                contextlib.redirect_stdout(io.StringIO()) as out,
            ):
                ce.handle_clean(args, {})

            self.assertFalse(os.path.exists(cache_file))
            self.assertFalse(os.path.exists(ext_temp_dir))
            self.assertIn("Cleaned", out.getvalue())


# =====================================================================
# CLI Integration Tests: handle_config
# =====================================================================
class TestHandleConfigIntegration(unittest.TestCase):
    def test_handle_config_lifecycle(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            with (
                patch.object(ce, "get_default_config_path", return_value=config_path),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                config = ce.load_config()

                # 1. Config set global
                set_args = argparse.Namespace(
                    action="set", key="min_release_age", value="3d"
                )
                ce.handle_config(set_args, config)

                # 2. Config set per-extension
                set_ext_args = argparse.Namespace(
                    action="set",
                    key="charliermarsh.ruff.min_release_age",
                    value="12h",
                )
                ce.handle_config(set_ext_args, config)

                # Reload config from disk
                reloaded = ce.load_config()
                self.assertEqual(reloaded.get("min_release_age"), "3d")
                self.assertEqual(
                    reloaded.get("extensions", {})
                    .get("charliermarsh.ruff", {})
                    .get("min_release_age"),
                    "12h",
                )

                # 3. Config get
                get_args = argparse.Namespace(
                    action="get", key="min_release_age", value=None
                )
                with contextlib.redirect_stdout(io.StringIO()) as get_out:
                    ce.handle_config(get_args, reloaded)
                self.assertEqual(get_out.getvalue().strip(), "3d")

                # 4. Config unset
                unset_args = argparse.Namespace(
                    action="unset", key="min_release_age", value=None
                )
                ce.handle_config(unset_args, reloaded)
                after_unset = ce.load_config()
                self.assertNotIn("min_release_age", after_unset)

    def test_handle_config_rejects_extra_arguments(self) -> None:
        cases = [
            ("list", "min_release_age", None),
            ("edit", "min_release_age", None),
            ("get", "min_release_age", "3d"),
            ("unset", "min_release_age", "3d"),
        ]
        for action, key, value in cases:
            with self.subTest(action=action):
                args = argparse.Namespace(action=action, key=key, value=value)
                with (
                    patch.object(ce, "update_config_file") as mock_update,
                    patch.object(subprocess, "run") as mock_run,
                    contextlib.redirect_stdout(io.StringIO()) as out,
                    contextlib.redirect_stderr(io.StringIO()) as err,
                    self.assertRaises(SystemExit) as cm,
                ):
                    ce.handle_config(args, {"min_release_age": "1d"})
                self.assertEqual(cm.exception.code, 2)
                self.assertIn("unexpected argument", err.getvalue())
                self.assertEqual(out.getvalue(), "")
                mock_update.assert_not_called()
                mock_run.assert_not_called()

    def test_handle_config_list_hides_the_token(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            with open(config_path, "w", encoding="utf-8") as f:
                f.write('open-vsx-token = "super-secret"\n')

            with patch.object(ce, "get_default_config_path", return_value=config_path):
                config = ce.load_config()
                list_args = argparse.Namespace(action="list", key=None, value=None)
                with contextlib.redirect_stdout(io.StringIO()) as list_out:
                    ce.handle_config(list_args, config)

                get_args = argparse.Namespace(
                    action="get", key="open_vsx_token", value=None
                )
                with contextlib.redirect_stdout(io.StringIO()) as get_out:
                    ce.handle_config(get_args, config)

        self.assertNotIn("super-secret", list_out.getvalue())
        self.assertIn("open_vsx_token", list_out.getvalue())
        # Asking for it by name still prints it.
        self.assertEqual(get_out.getvalue().strip(), "super-secret")

    def test_handle_config_still_reaches_a_legacy_malformed_extension_entry(
        self,
    ) -> None:
        # Releases before id validation accepted 'foo.ignore' and wrote an
        # [extensions.foo] section. 'set' now refuses to create one, but 'get'
        # and 'unset' must keep reaching the existing section, or it could only
        # be removed by hand-editing the TOML.
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            with open(config_path, "w", encoding="utf-8") as f:
                f.write("[extensions.foo]\nignore = true\n")

            with (
                patch.object(ce, "get_default_config_path", return_value=config_path),
                contextlib.redirect_stderr(io.StringIO()) as err,
            ):
                get_args = argparse.Namespace(
                    action="get", key="foo.ignore", value=None
                )
                with contextlib.redirect_stdout(io.StringIO()) as get_out:
                    ce.handle_config(get_args, ce.load_config())
                self.assertEqual(get_out.getvalue().strip(), "True")

                set_args = argparse.Namespace(
                    action="set", key="foo.ignore", value="false"
                )
                with (
                    contextlib.redirect_stdout(io.StringIO()),
                    self.assertRaises(SystemExit),
                ):
                    ce.handle_config(set_args, ce.load_config())
                # The refusal names the malformed id, not the global key list.
                self.assertIn("Invalid extension ID", err.getvalue())
                self.assertNotIn("Unknown global setting", err.getvalue())

                unset_args = argparse.Namespace(
                    action="unset", key="foo.ignore", value=None
                )
                with contextlib.redirect_stdout(io.StringIO()):
                    ce.handle_config(unset_args, ce.load_config())
                self.assertNotIn("foo", ce.load_config().get("extensions", {}))

    def test_parse_config_key_validates_only_when_asked(self) -> None:
        # A dotted key is always an extension rule, so a malformed one comes
        # back as 'invalid' rather than being retried as a global setting.
        self.assertEqual(
            ce.parse_config_key("foo.ignore"), ("invalid", "foo", "ignore")
        )
        self.assertEqual(
            ce.parse_config_key("extensions.foo.ignore"), ("invalid", "foo", "ignore")
        )
        self.assertEqual(
            ce.parse_config_key("foo.ignore", validate=False),
            ("extension", "foo", "ignore"),
        )
        self.assertEqual(
            ce.parse_config_key("charliermarsh.ruff.ignore"),
            ("extension", "charliermarsh.ruff", "ignore"),
        )
        self.assertEqual(
            ce.parse_config_key("extensions.charliermarsh.ruff.ignore"),
            ("extension", "charliermarsh.ruff", "ignore"),
        )
        self.assertEqual(
            ce.parse_config_key("min_release_age"), ("global", "min_release_age", None)
        )

    def test_handle_config_edit_creates_missing_file_and_launches_editor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "subdir", "config.toml")
            args = argparse.Namespace(action="edit", key=None, value=None)
            with (
                patch.object(ce, "get_default_config_path", return_value=config_path),
                patch.dict(os.environ, {"EDITOR": "test-editor"}, clear=True),
                patch.object(
                    ce.subprocess,
                    "run",
                    return_value=subprocess.CompletedProcess(
                        args=["test-editor", config_path], returncode=0
                    ),
                ) as mock_run,
            ):
                ce.handle_config(args, {})
                self.assertTrue(os.path.exists(config_path))
                mock_run.assert_called_once_with(
                    ["test-editor", config_path], check=False, shell=False
                )

    def test_handle_config_edit_with_multiword_editor(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            with open(config_path, "w", encoding="utf-8") as f:
                f.write('min_release_age = "24h"\n')
            args = argparse.Namespace(action="edit", key=None, value=None)
            with (
                patch.object(ce, "get_default_config_path", return_value=config_path),
                patch.dict(
                    os.environ, {"CODE_EXTENSIONS_EDITOR": "code --wait"}, clear=True
                ),
                patch.object(
                    ce.subprocess,
                    "run",
                    return_value=subprocess.CompletedProcess(
                        args=["code", "--wait", config_path], returncode=0
                    ),
                ) as mock_run,
            ):
                ce.handle_config(args, {})
                mock_run.assert_called_once_with(
                    ["code", "--wait", config_path], check=False, shell=False
                )

    def test_handle_config_edit_propagates_non_zero_exit_code(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            args = argparse.Namespace(action="edit", key=None, value=None)
            with (
                patch.object(ce, "get_default_config_path", return_value=config_path),
                patch.dict(os.environ, {"EDITOR": "editor"}, clear=True),
                patch.object(
                    ce.subprocess,
                    "run",
                    return_value=subprocess.CompletedProcess(
                        args=["editor", config_path], returncode=42
                    ),
                ),
            ):
                with self.assertRaises(SystemExit) as cm:
                    ce.handle_config(args, {})
                self.assertEqual(cm.exception.code, 42)

    def test_handle_config_edit_handles_launch_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            args = argparse.Namespace(action="edit", key=None, value=None)
            with (
                patch.object(ce, "get_default_config_path", return_value=config_path),
                patch.dict(os.environ, {"EDITOR": "nonexistent-editor"}, clear=True),
                patch.object(
                    ce.subprocess,
                    "run",
                    side_effect=FileNotFoundError("No such file"),
                ),
                contextlib.redirect_stderr(io.StringIO()) as err,
            ):
                with self.assertRaises(SystemExit) as cm:
                    ce.handle_config(args, {})
                self.assertEqual(cm.exception.code, 1)
                self.assertIn("Failed to launch editor", err.getvalue())

    def test_handle_config_edit_refuses_unsafe_cmd_editor_arguments(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            args = argparse.Namespace(action="edit", key=None, value=None)
            with (
                patch.object(ce, "get_default_config_path", return_value=config_path),
                patch.dict(
                    os.environ, {"EDITOR": "notepad.cmd %USERPROFILE%"}, clear=True
                ),
                patch.object(ce.os, "name", "nt"),
                patch.object(ce.subprocess, "run") as mock_run,
                contextlib.redirect_stderr(io.StringIO()) as err,
            ):
                with self.assertRaises(SystemExit) as cm:
                    ce.handle_config(args, {})
                self.assertEqual(cm.exception.code, 1)
                self.assertIn("cannot safely run via cmd.exe", err.getvalue())
                mock_run.assert_not_called()

    def test_handle_config_edit_handles_invalid_command_syntax(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            args = argparse.Namespace(action="edit", key=None, value=None)
            with (
                patch.object(ce, "get_default_config_path", return_value=config_path),
                patch.dict(os.environ, {"EDITOR": '"unclosed quote'}, clear=True),
                contextlib.redirect_stderr(io.StringIO()) as err,
            ):
                with self.assertRaises(SystemExit) as cm:
                    ce.handle_config(args, {})
                self.assertEqual(cm.exception.code, 1)
                self.assertIn("Invalid editor command", err.getvalue())

    def test_handle_config_edit_handles_empty_editor_command(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            args = argparse.Namespace(action="edit", key=None, value=None)
            with (
                patch.object(ce, "get_default_config_path", return_value=config_path),
                patch.object(ce, "resolve_editor", return_value=""),
                contextlib.redirect_stderr(io.StringIO()) as err,
            ):
                with self.assertRaises(SystemExit) as cm:
                    ce.handle_config(args, {})
                self.assertEqual(cm.exception.code, 1)
                self.assertIn("Editor command is empty", err.getvalue())


class TestResolveEditor(unittest.TestCase):
    def test_resolve_editor_code_extensions_editor_precedence(self) -> None:
        with patch.dict(
            os.environ,
            {
                "CODE_EXTENSIONS_EDITOR": "my-code-editor",
                "VISUAL": "visual-editor",
                "EDITOR": "editor",
            },
            clear=True,
        ):
            self.assertEqual(ce.resolve_editor(), "my-code-editor")

    def test_resolve_editor_visual_precedence(self) -> None:
        with patch.dict(
            os.environ,
            {"VISUAL": "visual-editor", "EDITOR": "editor"},
            clear=True,
        ):
            self.assertEqual(ce.resolve_editor(), "visual-editor")

    def test_resolve_editor_editor_precedence(self) -> None:
        with patch.dict(os.environ, {"EDITOR": "editor"}, clear=True):
            self.assertEqual(ce.resolve_editor(), "editor")

    def test_resolve_editor_skips_empty_or_whitespace_env(self) -> None:
        with patch.dict(
            os.environ,
            {
                "CODE_EXTENSIONS_EDITOR": "   ",
                "VISUAL": "",
                "EDITOR": "fallback-editor",
            },
            clear=True,
        ):
            self.assertEqual(ce.resolve_editor(), "fallback-editor")

    def test_resolve_editor_windows_fallback(self) -> None:
        with (
            patch.dict(os.environ, {}, clear=True),
            patch.object(ce.os, "name", "nt"),
        ):
            self.assertEqual(ce.resolve_editor(), "notepad")

    def test_resolve_editor_posix_fallback_with_which(self) -> None:
        with (
            patch.dict(os.environ, {}, clear=True),
            patch.object(ce.os, "name", "posix"),
            patch.object(
                ce.shutil,
                "which",
                side_effect=lambda c: "/usr/bin/" + c if c == "nano" else None,
            ),
        ):
            self.assertEqual(ce.resolve_editor(), "nano")

    def test_resolve_editor_posix_fallback_default_vi(self) -> None:
        with (
            patch.dict(os.environ, {}, clear=True),
            patch.object(ce.os, "name", "posix"),
            patch.object(ce.shutil, "which", return_value=None),
        ):
            self.assertEqual(ce.resolve_editor(), "vi")


# =====================================================================
# CLI Integration Tests: handle_completion
# =====================================================================
class TestHandleCompletionIntegration(unittest.TestCase):
    def test_handle_completion_all_shells(self) -> None:
        shells = ["bash", "zsh", "fish", "powershell"]
        for sh in shells:
            with self.subTest(shell=sh):
                args = argparse.Namespace(shell=sh)
                with contextlib.redirect_stdout(io.StringIO()) as out:
                    ce.handle_completion(args, {})
                output = out.getvalue()
                self.assertIn("code-extensions", output)
                self.assertIn("install", output)
                self.assertIn("update", output)

    def test_handle_completion_without_shell_uses_detected_one(self) -> None:
        args = argparse.Namespace(shell=None)
        with (
            patch.object(ce, "detect_shell", return_value="fish"),
            contextlib.redirect_stdout(io.StringIO()) as out,
        ):
            ce.handle_completion(args, {})
        self.assertEqual(out.getvalue(), ce.FISH_COMPLETION_SCRIPT.strip() + "\n")

    def test_handle_completion_fails_when_shell_undetectable(self) -> None:
        args = argparse.Namespace(shell=None)
        with (
            patch.object(ce, "detect_shell", return_value=None),
            contextlib.redirect_stdout(io.StringIO()) as out,
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as cm,
        ):
            ce.handle_completion(args, {})
        self.assertEqual(cm.exception.code, 1)
        self.assertEqual(out.getvalue(), "")
        self.assertIn("Could not detect the current shell", err.getvalue())


class TestDetectShell(unittest.TestCase):
    def _detect(
        self, tree: Mapping[int, tuple[int, str]], shell_env: str | None = None
    ) -> str | None:
        env = {} if shell_env is None else {"SHELL": shell_env}
        with (
            patch.object(ce.os, "getppid", return_value=100),
            patch.object(ce, "_process_parent_and_name", side_effect=tree.get),
            patch.dict(os.environ, env, clear=True),
        ):
            shell: str | None = ce.detect_shell()
        return shell

    def test_returns_parent_shell(self) -> None:
        self.assertEqual(self._detect({100: (1, "zsh")}, "/bin/bash"), "zsh")

    def test_skips_non_shell_ancestors(self) -> None:
        tree = {100: (50, "uv"), 50: (10, "-fish"), 10: (1, "bash")}
        self.assertEqual(self._detect(tree), "fish")

    def test_recognises_both_powershell_executables(self) -> None:
        for name in ("pwsh", "powershell.exe", "/usr/local/bin/pwsh"):
            with self.subTest(name=name):
                self.assertEqual(self._detect({100: (1, name)}), "powershell")

    def test_falls_back_to_shell_env_when_tree_unreadable(self) -> None:
        self.assertEqual(self._detect({}, "/usr/bin/zsh"), "zsh")

    def test_falls_back_to_shell_env_when_no_shell_ancestor(self) -> None:
        self.assertEqual(self._detect({100: (1, "sshd")}, "/bin/bash"), "bash")

    def test_returns_none_when_nothing_matches(self) -> None:
        self.assertIsNone(self._detect({100: (1, "sshd")}, "/bin/tcsh"))
        self.assertIsNone(self._detect({}))

    def test_stops_after_max_depth(self) -> None:
        # A cycle must not loop forever.
        self.assertIsNone(self._detect({100: (100, "python3")}))

    def test_parses_proc_stat_with_parentheses_in_name(self) -> None:
        stat = "4242 (odd) name) S 77 4242 4242 0 -1 4194560\n"
        with patch("builtins.open", mock_open(read_data=stat)):
            self.assertEqual(ce._process_parent_and_name(4242), (77, "odd) name"))

    def test_falls_back_to_ps_without_proc(self) -> None:
        ps = subprocess.CompletedProcess([], 0, stdout="  77 /bin/zsh\n", stderr="")
        with (
            patch("builtins.open", side_effect=FileNotFoundError),
            patch.object(ce.subprocess, "run", return_value=ps) as run,
        ):
            self.assertEqual(ce._process_parent_and_name(4242), (77, "/bin/zsh"))
        self.assertEqual(run.call_args.args[0][-1], "4242")

    @unittest.skipIf(sys.platform == "win32", "needs /proc or ps")
    def test_reads_own_process(self) -> None:
        info = ce._process_parent_and_name(os.getpid())
        assert info is not None
        self.assertEqual(info[0], os.getppid())
        self.assertTrue(info[1])


# =====================================================================
# Target Resolution Tests
# =====================================================================
_RESOLVE_INSTALLED = {
    "ms-python.python": "2024.0.0",
    "foo-bar.python-tools": "1.0.0",
}


class TestResolveInstalledTargets(unittest.TestCase):
    def _resolve(self, specs: Sequence[str], **kwargs: Any) -> Any:
        with (
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            return ce.resolve_installed_targets(specs, _RESOLVE_INSTALLED, **kwargs)

    def test_full_id_resolves_either_way(self) -> None:
        spec = ["foo-bar.python-tools"]
        self.assertEqual(self._resolve(spec), {"foo-bar.python-tools": "1.0.0"})
        self.assertEqual(
            self._resolve(spec, exact_name=True), {"foo-bar.python-tools": "1.0.0"}
        )

    def test_substring_match_only_in_loose_mode(self) -> None:
        # 'tools' appears inside the ID but is not an extension name, so the
        # strict mode 'remove' uses must not match it.
        self.assertEqual(self._resolve(["tools"]), {"foo-bar.python-tools": "1.0.0"})
        self.assertEqual(self._resolve(["tools"], exact_name=True), {})

    def test_exact_extension_name_resolves_in_strict_mode(self) -> None:
        self.assertEqual(
            list(self._resolve(["python"], exact_name=True)), ["ms-python.python"]
        )
        self.assertEqual(
            self._resolve(["python-tools"], exact_name=True),
            {"foo-bar.python-tools": "1.0.0"},
        )

    def test_loose_mode_prefers_the_exact_name(self) -> None:
        # Both IDs contain 'python'; the one named exactly 'python' wins.
        self.assertEqual(self._resolve(["python"]), {"ms-python.python": "2024.0.0"})


# =====================================================================
# ExecutionContext Tests
# =====================================================================
_BAD_CONFIG = {
    "min_release_age": "bogus",
    "service_url": "http://insecure.example.com",
}


class TestExecutionContextLazyOptions(unittest.TestCase):
    """Settings a command never consults must not be resolved for it."""

    def test_construction_touches_neither_setting(self) -> None:
        # load_config does not check that min_release_age parses, so an invalid
        # hand-edited value must only fail the commands that actually use it.
        args = argparse.Namespace(code_binary="code")
        with (
            patch.object(ce, "resolve_min_release_age") as mock_age,
            patch.object(ce, "resolve_service_url") as mock_url,
        ):
            ce.ExecutionContext(args, _BAD_CONFIG)
        mock_age.assert_not_called()
        mock_url.assert_not_called()

    def test_min_release_age_is_resolved_once_on_demand(self) -> None:
        args = argparse.Namespace(code_binary="code", min_release_age=None)
        ctx = ce.ExecutionContext(args, {"min_release_age": "2h"})
        with patch.object(
            ce,
            "resolve_min_release_age",
            wraps=ce.resolve_min_release_age,
        ) as mock_age:
            self.assertEqual(ctx.min_release_age, datetime.timedelta(hours=2))
            self.assertEqual(ctx.min_release_age_str, "2h")
            self.assertEqual(ctx.min_release_age, datetime.timedelta(hours=2))
        self.assertEqual(mock_age.call_count, 1)

    def test_insecure_url_warning_waits_for_the_first_use(self) -> None:
        args = argparse.Namespace(code_binary="code", open_vsx=None, service_url=None)
        ctx = ce.ExecutionContext(args, _BAD_CONFIG)
        with contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertEqual(ctx.service_url, "http://insecure.example.com")
        self.assertIn("insecure HTTP", err.getvalue())

    @patch.object(
        ce,
        "get_installed_extensions",
        return_value={"ms-python.python": "2024.2.0"},
    )
    def test_list_survives_an_unparseable_min_release_age(
        self, mock_installed: MagicMock
    ) -> None:
        args = argparse.Namespace(
            code_binary="code",
            query=None,
            quiet=True,
            outdated=False,
        )
        with (
            contextlib.redirect_stdout(io.StringIO()) as out,
            contextlib.redirect_stderr(io.StringIO()) as err,
        ):
            ce.handle_list(args, _BAD_CONFIG)

        self.assertEqual(out.getvalue().strip(), "ms-python.python")
        self.assertEqual(err.getvalue(), "")


# =====================================================================
# CLI Surface / Completion Sync Tests
# =====================================================================
def _cli_help(argv: Sequence[str]) -> str:
    """Capture a --help run of the real parser, the way a user sees it."""
    with (
        patch.object(sys, "argv", ["code-extensions", *argv, "--help"]),
        # main() calls enable_colors(), which would otherwise leave the module's
        # color state set for whatever test runs next.
        patch.object(ce.Colors, "_enabled", ce.Colors._enabled),
        contextlib.redirect_stdout(io.StringIO()) as out,
        contextlib.suppress(SystemExit),
    ):
        ce.main()
    return out.getvalue()


def _help_flags(argv: Sequence[str]) -> set[str]:
    """Option strings argparse itself advertises for a subcommand."""
    options = _cli_help(argv).partition("options:")[2]
    return {
        flag
        for line in options.splitlines()
        if line.startswith("  -")
        for flag in re.findall(r"-{1,2}[a-zA-Z][\w-]*", line.split("  ", 2)[1])
    }


def _table_flags(name: str, globals_included: bool = True) -> set[str]:
    options = list(ce.SUBCOMMAND_OPTIONS[name])
    if globals_included:
        options += [*ce.GLOBAL_OPTIONS, ce.HELP_OPTION]
    return {flag for opt in options for flag in opt.flags}


def _bash_branch_flags(script: str, name: str) -> set[str]:
    """Flags the bash script offers inside the case branch for `name`."""
    pattern = "|".join(ce.subcommand_names(name))
    branch = script.partition(f"\n        {pattern})\n")[2].partition(";;")[0]
    offered = re.search(r'compgen -W "([^"]*)"', branch)
    return set(re.findall(r"-{1,2}[a-zA-Z][\w-]*", offered.group(1) if offered else ""))


def _fish_flags(script: str, name: str) -> set[str]:
    """Flags fish offers for `name`, whether globally or behind a predicate."""
    flags: set[str] = set()
    for line in script.splitlines():
        if not line.startswith("complete "):
            continue
        predicate = re.search(r'-n "__fish_seen_subcommand_from ([^"]+)"', line)
        if predicate and name not in predicate.group(1).split():
            continue
        if not predicate and "__fish_use_subcommand" in line:
            continue
        flags.update("-" + short for short in re.findall(r"(?<= )-s (\w+)", line))
        flags.update("--" + long for long in re.findall(r"(?<= )-l ([\w-]+)", line))
    return flags


def _zsh_branch_flags(script: str, name: str) -> set[str]:
    pattern = "|".join(ce.subcommand_names(name))
    branch = script.partition(f"\n                {pattern})\n")[2].partition(";;")[0]
    # Only the quoted _arguments specs are option specs; the surrounding shell
    # lines mention 'code-extensions list -q'. Descriptions live in [...] and
    # contain hyphenated words of their own.
    specs = [ln for ln in branch.splitlines() if ln.strip().startswith("'")]
    return set(
        re.findall(r"-{1,2}[a-zA-Z][\w-]*", re.sub(r"\[[^\]]*\]", "", "\n".join(specs)))
    )


class TestCliSurfaceTables(unittest.TestCase):
    """The tables the parser and the completion scripts are generated from."""

    def test_every_subcommand_has_an_option_entry(self) -> None:
        self.assertEqual(
            sorted(ce.SUBCOMMAND_OPTIONS), sorted(ce.CANONICAL_SUBCOMMANDS)
        )

    def test_completion_scripts_cover_exactly_the_supported_shells(self) -> None:
        self.assertEqual(
            sorted(ce.SHELL_COMPLETION_SCRIPTS), sorted(ce.COMPLETION_SHELLS)
        )

    def test_no_unfilled_marker_reaches_a_generated_script(self) -> None:
        for shell, script in ce.SHELL_COMPLETION_SCRIPTS.items():
            with self.subTest(shell=shell):
                self.assertNotIn("@@", script)

    def test_every_subcommand_and_alias_dispatches(self) -> None:
        expected = ce.subcommand_names(*ce.CANONICAL_SUBCOMMANDS)
        for name in expected:
            with self.subTest(command=name):
                self.assertEqual(_cli_help([name]).count("usage:"), 1)

    def test_parser_flags_match_the_option_table(self) -> None:
        # Ties the table to what argparse really accepts, so a subcommand that
        # stops taking an option cannot keep advertising it in completions.
        for name in ce.CANONICAL_SUBCOMMANDS:
            with self.subTest(command=name):
                self.assertEqual(_help_flags([name]), _table_flags(name))

    def test_root_parser_offers_global_options(self) -> None:
        expected = {
            flag for opt in (*ce.GLOBAL_OPTIONS, ce.HELP_OPTION) for flag in opt.flags
        }
        self.assertEqual(_help_flags([]), expected)

    def test_global_options_accepted_before_subcommand(self) -> None:
        # Global options placed before the subcommand allow aliasing, e.g.:
        # alias vscodium="code-extensions --code-binary codium"
        with (
            patch.object(ce.Colors, "_enabled", ce.Colors._enabled),
            patch.object(ce, "get_installed_extensions", return_value=[]) as mock_get,
            patch.object(
                sys, "argv", ["code-extensions", "--code-binary", "vscodium", "list"]
            ),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.suppress(SystemExit),
        ):
            ce.main()
        self.assertEqual(mock_get.call_args, call(["vscodium"]))

    def test_search_rejects_a_non_positive_max_results(self) -> None:
        for value in ("0", "-3", "many"):
            with (
                self.subTest(value=value),
                patch.object(ce.Colors, "_enabled", ce.Colors._enabled),
                patch.object(ce, "query_marketplace_search") as mock_search,
                patch.object(
                    sys, "argv", ["code-extensions", "search", "python", "-n", value]
                ),
                contextlib.redirect_stderr(io.StringIO()) as err,
                self.assertRaises(SystemExit) as cm,
            ):
                ce.main()
            self.assertEqual(cm.exception.code, 2)
            self.assertIn("--max-results", err.getvalue())
            mock_search.assert_not_called()

    def test_gallery_failure_exits_non_zero(self) -> None:
        def unreachable(args: argparse.Namespace, config: dict[str, object]) -> None:
            raise ce.GalleryQueryError("Could not query extension gallery.")

        with (
            patch.object(ce.Colors, "_enabled", ce.Colors._enabled),
            patch.dict(ce.HANDLERS, {"update": unreachable}),
            patch.object(sys, "argv", ["code-extensions", "update"]),
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as cm,
        ):
            ce.main()
        self.assertEqual(cm.exception.code, 1)
        self.assertIn("Could not query extension gallery.", err.getvalue())


class TestDocumentedCliSurface(unittest.TestCase):
    """README and dispatch table have to keep up with the tables too."""

    README: ClassVar[str] = os.path.join(os.path.dirname(__file__), "README.md")
    readme: ClassVar[str]

    @classmethod
    def setUpClass(cls) -> None:
        with open(cls.README, encoding="utf-8") as f:
            cls.readme = f.read()

    def test_every_name_and_alias_has_a_handler(self) -> None:
        # A subcommand registered without a handler would only fail when a user
        # actually runs it, after argparse has accepted the command line.
        self.assertEqual(
            sorted(ce.HANDLERS), sorted(ce.subcommand_names(*ce.CANONICAL_SUBCOMMANDS))
        )

    def test_every_config_action_is_implemented(self) -> None:
        # handle_config dispatches on the action string, so an action offered by
        # the parser and the completions but never handled would silently no-op.
        source = inspect.getsource(ce.handle_config)
        for action in ce.CONFIG_ACTIONS:
            for name in (action.name, *action.aliases):
                with self.subTest(action=name):
                    self.assertIn(f'"{name}"', source)

    def test_readme_lists_every_command_and_alias(self) -> None:
        commands = self.readme.partition("### Commands")[2].partition("### Global")[0]
        for name in ce.subcommand_names(*ce.CANONICAL_SUBCOMMANDS):
            with self.subTest(command=name):
                self.assertIn(f"`{name}`", commands)

    def test_readme_documents_every_option(self) -> None:
        sections = {
            m.group(1): m.group(2)
            for m in re.finditer(
                r"^### \d+\. `([a-z]+)`.*?Command\s*$(.*?)(?=^### |\Z)",
                self.readme,
                re.MULTILINE | re.DOTALL,
            )
        }
        for name in ce.CANONICAL_SUBCOMMANDS:
            for opt in ce.SUBCOMMAND_OPTIONS[name]:
                with self.subTest(command=name, option=opt.flags[-1]):
                    self.assertIn(opt.flags[-1], sections.get(name, ""))
        for opt in (*ce.GLOBAL_OPTIONS, ce.HELP_OPTION):
            with self.subTest(option=opt.flags[-1]):
                self.assertIn(opt.flags[-1], self.readme)


class TestCompletionScriptsMatchTheParser(unittest.TestCase):
    """Each shell must offer exactly the flags its subcommand accepts."""

    def test_bash_branches_match(self) -> None:
        script = ce.SHELL_COMPLETION_SCRIPTS["bash"]
        for name in ("install", "update", "remove", "list", "search", "info"):
            with self.subTest(command=name):
                self.assertEqual(_bash_branch_flags(script, name), _table_flags(name))

    def test_fish_lines_match(self) -> None:
        script = ce.SHELL_COMPLETION_SCRIPTS["fish"]
        for name in ce.CANONICAL_SUBCOMMANDS:
            with self.subTest(command=name):
                self.assertEqual(_fish_flags(script, name), _table_flags(name))

    def test_zsh_branches_match(self) -> None:
        script = ce.SHELL_COMPLETION_SCRIPTS["zsh"]
        # zsh handles the global options once, before dispatching on the
        # subcommand, so a branch only carries the subcommand's own options.
        for name in ("install", "update", "remove", "list", "search"):
            with self.subTest(command=name):
                self.assertEqual(
                    _zsh_branch_flags(script, name),
                    _table_flags(name, globals_included=False),
                )

    def test_zsh_offers_the_global_options_up_front(self) -> None:
        script = ce.SHELL_COMPLETION_SCRIPTS["zsh"]
        top_level = script.partition("_arguments -C")[2].partition("case $state")[0]
        self.assertEqual(
            set(
                re.findall(
                    r"-{1,2}[a-zA-Z][\w-]*", re.sub(r"\[[^\]]*\]", "", top_level)
                )
            ),
            {
                flag
                for opt in (*ce.GLOBAL_OPTIONS, ce.HELP_OPTION)
                for flag in opt.flags
            },
        )

    def test_subcommands_and_choices_reach_every_script(self) -> None:
        for shell, script in ce.SHELL_COMPLETION_SCRIPTS.items():
            for name in ce.CANONICAL_SUBCOMMANDS:
                with self.subTest(shell=shell, command=name):
                    self.assertIn(name, script)
            for action in ce.CONFIG_ACTIONS:
                with self.subTest(shell=shell, action=action.name):
                    self.assertIn(action.name, script)
            for target in ce.COMPLETION_SHELLS:
                with self.subTest(shell=shell, target=target):
                    self.assertIn(target, script)


# =====================================================================
# Colors Tests
# =====================================================================
class TestColorsEnableFlag(unittest.TestCase):
    """Codes resolve through _enabled at read time, not by rewriting attrs."""

    def test_disable_resolves_every_code_to_empty(self) -> None:
        self.assertNotEqual(ce.Colors.RED, "")
        ce._disable_colors()
        self.addCleanup(setattr, ce.Colors, "_enabled", True)
        self.assertEqual(ce.Colors.RED, "")
        self.assertEqual(ce.Colors.GREEN, "")
        self.assertEqual(ce.Colors.ENDC, "")

    def test_disable_is_reversible(self) -> None:
        # The old attribute-mutation approach could not be undone; the flag
        # can, and the stored codes are never touched.
        original = ce.Colors.RED
        ce._disable_colors()
        self.addCleanup(setattr, ce.Colors, "_enabled", True)
        self.assertEqual(ce.Colors.__dict__["RED"], original)
        ce.Colors._enabled = True
        self.assertEqual(ce.Colors.RED, original)

    def test_underscore_attrs_are_not_filtered(self) -> None:
        ce._disable_colors()
        self.addCleanup(setattr, ce.Colors, "_enabled", True)
        self.assertIs(ce.Colors._enabled, False)


# =====================================================================
# Multi-Installation Config, Resolution, and Auto-Update Tests
# =====================================================================
class TestInstallationsConfig(unittest.TestCase):
    def test_load_config_parses_installations_and_warns_on_bad_entries(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            with open(config_path, "w", encoding="utf-8") as f:
                f.write(
                    'min-release-age = "12h"\n'
                    "\n"
                    "[installations.code]\n"
                    'code-binary = "/usr/bin/code"\n'
                    "include-prerelease = true\n"
                    "\n"
                    "[installation.antigravity-ide]\n"
                    'code-binary = "~/opt/antigravity-ide/bin/antigravity-ide --disable-telemetry"\n'
                    "open-vsx = true\n"
                    "include-prerelease = false\n"
                    "unknown-inst-key = 123\n"
                    "\n"
                    '[installations."bad.name"]\n'
                    'code-binary = "nope"\n'
                )

            with (
                patch.object(ce, "get_default_config_path", return_value=config_path),
                contextlib.redirect_stderr(io.StringIO()) as err,
            ):
                cfg = ce.load_config()

        installs = cfg["installations"]
        assert isinstance(installs, dict)
        self.assertEqual(sorted(installs), ["antigravity-ide", "code"])
        self.assertEqual(
            installs["code"],
            {"code_binary": "/usr/bin/code", "include_prerelease": True},
        )
        self.assertEqual(
            installs["antigravity-ide"],
            {
                "code_binary": "~/opt/antigravity-ide/bin/antigravity-ide --disable-telemetry",
                "open_vsx": True,
                "include_prerelease": False,
            },
        )
        self.assertIn("unknown-inst-key", err.getvalue().lower())
        self.assertIn("bad.name", err.getvalue())

    def test_parse_config_key_installations(self) -> None:
        self.assertEqual(
            ce.parse_config_key("installations.code.include_prerelease"),
            ("installation", "code", "include_prerelease"),
        )
        self.assertEqual(
            ce.parse_config_key("installation.antigravity-ide.open-vsx"),
            ("installation", "antigravity-ide", "open-vsx"),
        )
        self.assertEqual(
            ce.parse_config_key("installations.bad.name.include_prerelease"),
            ("invalid_installation", "bad.name", "include_prerelease"),
        )
        self.assertEqual(
            ce.parse_config_key("installations.code"),
            ("invalid_installation", "code", None),
        )
        self.assertEqual(
            ce.parse_config_key(
                "installations.bad.name.include_prerelease", validate=False
            ),
            ("installation", "bad.name", "include_prerelease"),
        )

    def test_handle_config_installations_lifecycle_and_redaction(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            with open(config_path, "w", encoding="utf-8") as f:
                f.write('# Keep this comment\nmin-release-age = "12h"\n')

            with (
                patch.object(ce, "get_default_config_path", return_value=config_path),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                config = ce.load_config()
                ce.handle_config(
                    argparse.Namespace(
                        action="set",
                        key="installations.code.include_prerelease",
                        value="true",
                    ),
                    config,
                )
                ce.handle_config(
                    argparse.Namespace(
                        action="set",
                        key="installations.antigravity-ide.open_vsx",
                        value="true",
                    ),
                    config,
                )
                ce.handle_config(
                    argparse.Namespace(
                        action="set",
                        key="installations.antigravity-ide.open_vsx_token",
                        value="secret-inst-token",
                    ),
                    config,
                )

                reloaded = ce.load_config()
                with contextlib.redirect_stdout(io.StringIO()) as get_out:
                    ce.handle_config(
                        argparse.Namespace(
                            action="get",
                            key="installations.code.include_prerelease",
                            value=None,
                        ),
                        reloaded,
                    )
                self.assertEqual(get_out.getvalue().strip(), "True")

                with contextlib.redirect_stdout(io.StringIO()) as list_out:
                    ce.handle_config(
                        argparse.Namespace(action="list", key=None, value=None),
                        reloaded,
                    )
                self.assertIn("Active Installations", list_out.getvalue())
                self.assertIn("antigravity-ide", list_out.getvalue())
                self.assertNotIn("secret-inst-token", list_out.getvalue())

                ce.handle_config(
                    argparse.Namespace(
                        action="unset",
                        key="installations.code.include_prerelease",
                        value=None,
                    ),
                    reloaded,
                )

            with open(config_path, encoding="utf-8") as f:
                final_text = f.read()
            self.assertIn("# Keep this comment", final_text)
            self.assertNotIn("[installations.code]", final_text)
            self.assertIn("[installations.antigravity-ide]", final_text)

    def test_handle_config_set_rejects_invalid_installation_key(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            config_path = os.path.join(tmp_dir, "config.toml")
            with (
                patch.object(ce, "get_default_config_path", return_value=config_path),
                contextlib.redirect_stderr(io.StringIO()) as err,
                self.assertRaises(SystemExit) as cm,
            ):
                ce.handle_config(
                    argparse.Namespace(
                        action="set",
                        key="installations.bad.name.include_prerelease",
                        value="true",
                    ),
                    {"extensions": {}, "installations": {}},
                )
            self.assertEqual(cm.exception.code, 1)
            self.assertIn("Invalid installation key", err.getvalue())


class TestResolveInstallations(unittest.TestCase):
    def _sample_config(self) -> dict[str, object]:
        return {
            "min_release_age": "12h",
            "open_vsx": True,
            "code_binary": "legacy-global-bin",
            "extensions": {},
            "installations": {
                "code": {
                    "service_url": "https://marketplace.visualstudio.com/_apis/public/gallery",
                    "include_prerelease": True,
                },
                "antigravity-ide": {
                    "code_binary": "~/opt/antigravity-ide/bin/antigravity-ide --disable-telemetry",
                    "open_vsx": True,
                    "include_prerelease": False,
                },
            },
        }

    def test_no_installations_returns_single_implicit_target(self) -> None:
        cfg = {"min_release_age": "24h", "extensions": {}, "installations": {}}
        args = argparse.Namespace(code_binary=None, installation=None)
        targets = ce.resolve_installations(args, cfg)
        self.assertEqual(len(targets), 1)
        self.assertIsNone(targets[0].name)
        self.assertEqual(targets[0].config["min_release_age"], "24h")

    def test_returns_all_configured_installations_with_merged_overrides(self) -> None:
        cfg = self._sample_config()
        args = argparse.Namespace(code_binary=None, installation=None)
        targets = ce.resolve_installations(args, cfg)
        self.assertEqual([t.name for t in targets], ["code", "antigravity-ide"])

        # Omitted code_binary defaults to installation name, not global code_binary.
        self.assertEqual(targets[0].config["code_binary"], "code")
        # service_url on installation suppresses inherited global open_vsx=True.
        self.assertFalse(targets[0].config["open_vsx"])
        self.assertTrue(targets[0].config["include_prerelease"])
        self.assertEqual(targets[0].config["min_release_age"], "12h")

        self.assertEqual(
            targets[1].config["code_binary"],
            "~/opt/antigravity-ide/bin/antigravity-ide --disable-telemetry",
        )
        self.assertTrue(targets[1].config["open_vsx"])
        self.assertFalse(targets[1].config["include_prerelease"])

    def test_installation_filter_repeatable_and_comma_separated(self) -> None:
        cfg = self._sample_config()
        args = argparse.Namespace(
            code_binary=None, installation=["antigravity-ide,code", "code"]
        )
        targets = ce.resolve_installations(args, cfg)
        self.assertEqual([t.name for t in targets], ["antigravity-ide", "code"])

        single_args = argparse.Namespace(code_binary=None, installation=["code"])
        single = ce.resolve_installations(single_args, cfg)
        self.assertEqual([t.name for t in single], ["code"])

    def test_unknown_installation_exits_2(self) -> None:
        cfg = self._sample_config()
        args = argparse.Namespace(code_binary=None, installation=["cursor"])
        with (
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as cm,
        ):
            ce.resolve_installations(args, cfg)
        self.assertEqual(cm.exception.code, 2)
        self.assertIn("cursor", err.getvalue())

    def test_combining_installation_and_code_binary_exits_2(self) -> None:
        cfg = self._sample_config()
        args = argparse.Namespace(code_binary="codium", installation=["code"])
        with (
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as cm,
        ):
            ce.resolve_installations(args, cfg)
        self.assertEqual(cm.exception.code, 2)
        self.assertIn("Cannot combine", err.getvalue())

    def test_explicit_code_binary_overrides_configured_installations(self) -> None:
        cfg = self._sample_config()
        args = argparse.Namespace(code_binary="vscodium", installation=None)
        targets = ce.resolve_installations(args, cfg)
        self.assertEqual(len(targets), 1)
        self.assertIsNone(targets[0].name)


class TestAutoUpdateRestore(unittest.TestCase):
    def test_resolve_extensions_dir_precedence(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            fake_home = os.path.join(tmp_dir, "home")
            app_root = os.path.join(tmp_dir, "opt", "my-ide")
            bin_path = os.path.join(app_root, "bin", "my-ide")
            prod_path = os.path.join(app_root, "resources", "app", "product.json")
            os.makedirs(os.path.dirname(bin_path), exist_ok=True)
            os.makedirs(os.path.dirname(prod_path), exist_ok=True)
            with open(bin_path, "w", encoding="utf-8") as f:
                f.write("#!/bin/sh\n")
            with open(prod_path, "w", encoding="utf-8") as f:
                json.dump({"dataFolderName": ".my-custom-ide"}, f)

            # 1. Explicit configured_dir wins over CLI flag and product.json
            self.assertEqual(
                real_resolve_extensions_dir(
                    [bin_path, "--extensions-dir", "/cli/ext"], "/cfg/ext"
                ),
                "/cfg/ext",
            )
            # 2. --extensions-dir CLI flag wins over product.json
            self.assertEqual(
                real_resolve_extensions_dir([bin_path, "--extensions-dir=/cli/ext"]),
                "/cli/ext",
            )
            self.assertEqual(
                real_resolve_extensions_dir([bin_path, "--extensions-dir", "/cli/ext"]),
                "/cli/ext",
            )
            # 3. product.json dataFolderName
            with patch.dict(os.environ, {"HOME": fake_home}):
                self.assertEqual(
                    real_resolve_extensions_dir([bin_path]),
                    os.path.join(fake_home, ".my-custom-ide", "extensions"),
                )
                # 4. Basename fallback when no product.json exists
                self.assertEqual(
                    real_resolve_extensions_dir(["/nonexistent/bin/antigravity-ide"]),
                    os.path.join(fake_home, ".antigravity-ide", "extensions"),
                )
                self.assertEqual(
                    real_resolve_extensions_dir(["/nonexistent/bin/code"]),
                    os.path.join(fake_home, ".vscode", "extensions"),
                )

    def test_auto_updating_extensions_reports_unpinned_targets(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            with open(
                os.path.join(tmp_dir, "extensions.json"), "w", encoding="utf-8"
            ) as f:
                json.dump(
                    [
                        {
                            "identifier": {"id": "Pub.Unpinned"},
                            "metadata": {"pinned": False},
                        },
                        {"identifier": {"id": "pub.nometa"}},
                        {
                            "identifier": {"id": "pub.pinned"},
                            "metadata": {"pinned": True},
                        },
                        {
                            "identifier": {"id": "pub.other"},
                            "metadata": {"pinned": False},
                        },
                    ],
                    f,
                )
            self.assertEqual(
                ce.auto_updating_extensions(
                    ["code"],
                    ["pub.unpinned", "pub.nometa", "pub.pinned", "pub.missing"],
                    configured_extensions_dir=tmp_dir,
                ),
                {"pub.unpinned", "pub.nometa"},
            )

    def test_restore_auto_update_unpins_only_target_extensions(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            ext_json = os.path.join(tmp_dir, "extensions.json")
            original = [
                {
                    "identifier": {"id": "ms-python.python"},
                    "version": "2024.2.0",
                    "metadata": {"pinned": True, "source": "vsix"},
                },
                {
                    "identifier": {"id": "other.pinned"},
                    "version": "1.0.0",
                    "metadata": {"pinned": True, "source": "vsix"},
                },
                {
                    "identifier": {"id": "already.unpinned"},
                    "version": "1.0.0",
                    "metadata": {"pinned": False, "source": "gallery"},
                },
            ]
            with open(ext_json, "w", encoding="utf-8") as f:
                json.dump(original, f)

            with contextlib.redirect_stdout(io.StringIO()) as out:
                count = ce.restore_auto_update(
                    ["code"],
                    ["MS-Python.Python", "already.unpinned", "missing.ext"],
                    configured_extensions_dir=tmp_dir,
                )

            self.assertEqual(count, 1)
            self.assertIn("Restored auto-update for 1 extension(s).", out.getvalue())

            with open(ext_json, encoding="utf-8") as f:
                updated = json.load(f)
            by_id = {e["identifier"]["id"]: e for e in updated}
            self.assertFalse(by_id["ms-python.python"]["metadata"]["pinned"])
            self.assertTrue(by_id["other.pinned"]["metadata"]["pinned"])
            self.assertFalse(by_id["already.unpinned"]["metadata"]["pinned"])

    def test_missing_extensions_json_is_silent_and_corrupt_one_warns(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            with contextlib.redirect_stderr(io.StringIO()) as err:
                self.assertEqual(
                    ce.auto_updating_extensions(
                        ["code"],
                        ["ms-python.python"],
                        configured_extensions_dir=tmp_dir,
                    ),
                    set(),
                )
                self.assertEqual(
                    ce.restore_auto_update(
                        ["code"],
                        ["ms-python.python"],
                        configured_extensions_dir=tmp_dir,
                    ),
                    0,
                )
            self.assertEqual(err.getvalue(), "")

            ext_json = os.path.join(tmp_dir, "extensions.json")
            with open(ext_json, "w", encoding="utf-8") as f:
                f.write("{broken json")
            with contextlib.redirect_stderr(io.StringIO()) as err2:
                self.assertEqual(
                    ce.restore_auto_update(
                        ["code"],
                        ["ms-python.python"],
                        configured_extensions_dir=tmp_dir,
                    ),
                    0,
                )
            self.assertIn("Failed to read", err2.getvalue())


def pin_like_vscode(ext_dirs: Mapping[str, str]) -> Callable[..., Any]:
    """A run_code_cmd stand-in that pins every extension, as a .vsix install does.

    ext_dirs maps each binary to the extensions directory it installs into.
    """

    def fake_run(cmd: Sequence[str], *_args: Any, **_kwargs: Any) -> None:
        path = os.path.join(ext_dirs[cmd[0]], "extensions.json")
        with open(path, encoding="utf-8") as f:
            entries = json.load(f)
        for entry in entries:
            entry.setdefault("metadata", {})["pinned"] = True
        with open(path, "w", encoding="utf-8") as f:
            json.dump(entries, f)

    return fake_run


class TestMultiInstallationCommands(unittest.TestCase):
    def _multi_config(self, code_ext_dir: str, ag_ext_dir: str) -> dict[str, object]:
        return {
            "min_release_age": "12h",
            "extensions": {},
            "installations": {
                "code": {
                    "code_binary": "/usr/bin/code",
                    "extensions_dir": code_ext_dir,
                },
                "antigravity-ide": {
                    "code_binary": "/opt/antigravity-ide/bin/antigravity-ide",
                    "open_vsx": True,
                    "extensions_dir": ag_ext_dir,
                },
            },
        }

    def test_handle_update_updates_both_installations_and_restores_auto_update(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            code_dir = os.path.join(tmp_dir, "code-ext")
            ag_dir = os.path.join(tmp_dir, "ag-ext")
            os.makedirs(code_dir)
            os.makedirs(ag_dir)
            # Auto-update is on in code and off in antigravity-ide beforehand.
            for d, pinned in ((code_dir, False), (ag_dir, True)):
                with open(
                    os.path.join(d, "extensions.json"), "w", encoding="utf-8"
                ) as f:
                    json.dump(
                        [
                            {
                                "identifier": {"id": "ms-python.python"},
                                "version": "2024.1.0",
                                "metadata": {"pinned": pinned},
                            }
                        ],
                        f,
                    )

            cfg = self._multi_config(code_dir, ag_dir)
            installed_calls: list[list[str]] = []
            service_urls_seen: list[str] = []

            def fake_installed(
                code_binary: str | Sequence[str] = "code",
                ignore_errors: bool = False,
            ) -> dict[str, str]:
                installed_calls.append(ce.parse_code_binary(code_binary))
                return {"ms-python.python": "2024.1.0"}

            def fake_check_updates(*_args: Any, **kwargs: Any) -> list[dict[str, Any]]:
                service_urls_seen.append(kwargs["service_url"])
                return [make_mock_update()]

            args = argparse.Namespace(
                code_binary=None,
                installation=None,
                service_url=None,
                open_vsx=None,
                open_vsx_token=None,
                extensions=[],
                include_prerelease=None,
                no_code_version_check=None,
                dry_run=False,
                download_dir=None,
                yes=True,
                min_release_age=None,
            )
            with (
                patch.object(
                    ce, "get_installed_extensions", side_effect=fake_installed
                ),
                patch.object(ce, "get_vscode_version", return_value="1.85.0"),
                patch.object(ce, "check_updates", side_effect=fake_check_updates),
                patch.object(ce, "download_vsix"),
                patch.object(
                    ce,
                    "run_code_cmd",
                    side_effect=pin_like_vscode(
                        {
                            "/usr/bin/code": code_dir,
                            "/opt/antigravity-ide/bin/antigravity-ide": ag_dir,
                        }
                    ),
                ),
                contextlib.redirect_stdout(io.StringIO()) as out,
            ):
                ce.handle_update(args, cfg)

            self.assertCountEqual(
                installed_calls,
                [["/usr/bin/code"], ["/opt/antigravity-ide/bin/antigravity-ide"]],
            )
            self.assertCountEqual(
                service_urls_seen,
                [ce.DEFAULT_SERVICE_URL, ce.OPEN_VSX_SERVICE_URL],
            )
            self.assertIn("==> Installation: code", out.getvalue())
            self.assertIn("==> Installation: antigravity-ide", out.getvalue())

            with open(os.path.join(code_dir, "extensions.json"), encoding="utf-8") as f:
                code_entries = json.load(f)
            with open(os.path.join(ag_dir, "extensions.json"), encoding="utf-8") as f:
                ag_entries = json.load(f)
            self.assertFalse(code_entries[0]["metadata"]["pinned"])
            self.assertTrue(ag_entries[0]["metadata"]["pinned"])

    def test_handle_update_continues_past_first_installation_failure(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            code_dir = os.path.join(tmp_dir, "code-ext")
            ag_dir = os.path.join(tmp_dir, "ag-ext")
            os.makedirs(code_dir)
            os.makedirs(ag_dir)
            cfg = self._multi_config(code_dir, ag_dir)

            seen_binaries: list[list[str]] = []

            def fake_installed(
                code_binary: str | Sequence[str] = "code",
                ignore_errors: bool = False,
            ) -> dict[str, str]:
                parsed = ce.parse_code_binary(code_binary)
                seen_binaries.append(parsed)
                if parsed == ["/usr/bin/code"]:
                    raise SystemExit(1)
                return {"ms-python.python": "2024.2.0"}

            args = argparse.Namespace(
                code_binary=None,
                installation=None,
                service_url=None,
                open_vsx=None,
                open_vsx_token=None,
                extensions=[],
                include_prerelease=None,
                no_code_version_check=None,
                dry_run=False,
                download_dir=None,
                yes=True,
                min_release_age=None,
            )
            with (
                patch.object(
                    ce, "get_installed_extensions", side_effect=fake_installed
                ),
                patch.object(ce, "get_vscode_version", return_value="1.85.0"),
                patch.object(ce, "check_updates", return_value=[]),
                contextlib.redirect_stdout(io.StringIO()),
                contextlib.redirect_stderr(io.StringIO()) as err,
                self.assertRaises(SystemExit) as cm,
            ):
                ce.handle_update(args, cfg)

            self.assertEqual(cm.exception.code, 1)
            self.assertCountEqual(
                seen_binaries,
                [["/usr/bin/code"], ["/opt/antigravity-ide/bin/antigravity-ide"]],
            )
            self.assertIn("code", err.getvalue())

    def test_handle_install_restores_auto_update_except_version_pins(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            code_dir = os.path.join(tmp_dir, "code-ext")
            os.makedirs(code_dir)
            with open(
                os.path.join(code_dir, "extensions.json"), "w", encoding="utf-8"
            ) as f:
                json.dump(
                    [
                        {
                            "identifier": {"id": "pub.unpinned"},
                            "version": "0.9.0",
                            "metadata": {"pinned": False},
                        },
                        {
                            "identifier": {"id": "pub.exact"},
                            "version": "0.9.0",
                            "metadata": {"pinned": False},
                        },
                        {
                            "identifier": {"id": "pub.kept"},
                            "version": "0.9.0",
                            "metadata": {"pinned": True},
                        },
                    ],
                    f,
                )

            cfg = {
                "min_release_age": "0",
                "extensions": {},
                "installations": {
                    "code": {
                        "code_binary": "/usr/bin/code",
                        "extensions_dir": code_dir,
                    }
                },
            }
            gallery = {
                "pub.unpinned": {
                    "extensionName": "unpinned",
                    "publisher": {"publisherName": "pub"},
                    "versions": [
                        {
                            "version": "1.0.0",
                            "lastUpdated": "2024-01-01T00:00:00Z",
                            "files": [],
                        }
                    ],
                },
                "pub.kept": {
                    "extensionName": "kept",
                    "publisher": {"publisherName": "pub"},
                    "versions": [
                        {
                            "version": "1.0.0",
                            "lastUpdated": "2024-01-01T00:00:00Z",
                            "files": [],
                        }
                    ],
                },
                "pub.exact": {
                    "extensionName": "exact",
                    "publisher": {"publisherName": "pub"},
                    "versions": [
                        {
                            "version": "1.0.0",
                            "lastUpdated": "2024-01-01T00:00:00Z",
                            "files": [],
                        }
                    ],
                },
            }
            args = argparse.Namespace(
                code_binary=None,
                installation=None,
                service_url=None,
                open_vsx=None,
                open_vsx_token=None,
                extensions=["pub.unpinned", "pub.kept", "pub.exact@1.0.0"],
                file=None,
                include_prerelease=None,
                no_code_version_check=True,
                download_dir=None,
                yes=True,
                min_release_age="0",
                force=False,
            )
            with (
                patch.object(ce, "query_marketplace_extensions", return_value=gallery),
                patch.object(
                    ce,
                    "get_installed_extensions",
                    return_value={
                        "pub.unpinned": "0.9.0",
                        "pub.kept": "0.9.0",
                        "pub.exact": "0.9.0",
                    },
                ),
                patch.object(ce, "download_vsix"),
                patch.object(
                    ce,
                    "run_code_cmd",
                    side_effect=pin_like_vscode({"/usr/bin/code": code_dir}),
                ),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                ce.handle_install(args, cfg)

            with open(os.path.join(code_dir, "extensions.json"), encoding="utf-8") as f:
                entries = {e["identifier"]["id"]: e for e in json.load(f)}
            self.assertFalse(entries["pub.unpinned"]["metadata"]["pinned"])
            self.assertTrue(entries["pub.exact"]["metadata"]["pinned"])
            self.assertTrue(entries["pub.kept"]["metadata"]["pinned"])

    def test_handle_list_and_info_multi_installation(self) -> None:
        cfg = self._multi_config("/tmp/c", "/tmp/a")

        def fake_installed(
            code_binary: str | Sequence[str] = "code",
            ignore_errors: bool = False,
        ) -> dict[str, str]:
            if ce.parse_code_binary(code_binary) == ["/usr/bin/code"]:
                return {"shared.ext": "1.0.0", "only.code": "2.0.0"}
            return {"shared.ext": "1.0.0", "only.ag": "3.0.0"}

        def fake_query_installed(
            code_binary: str | Sequence[str] = "code",
        ) -> tuple[dict[str, str], str | None]:
            return fake_installed(code_binary), None

        # Quiet list deduplicates across installations
        quiet_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            query=None,
            outdated=False,
            quiet=True,
            include_prerelease=None,
            no_code_version_check=None,
            min_release_age=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
        )
        with (
            patch.object(ce, "get_installed_extensions", side_effect=fake_installed),
            contextlib.redirect_stdout(io.StringIO()) as q_out,
        ):
            ce.handle_list(quiet_args, cfg)
        self.assertEqual(
            q_out.getvalue().splitlines(),
            ["only.ag", "only.code", "shared.ext"],
        )

        # Standard list shows per-installation headers
        std_args = argparse.Namespace(**{**vars(quiet_args), "quiet": False})
        with (
            patch.object(ce, "get_installed_extensions", side_effect=fake_installed),
            contextlib.redirect_stdout(io.StringIO()) as s_out,
        ):
            ce.handle_list(std_args, cfg)
        self.assertIn("==> Installation: code", s_out.getvalue())
        self.assertIn("==> Installation: antigravity-ide", s_out.getvalue())

        # Info shows per-installation status
        gallery = {
            "only.code": {
                "extensionName": "code",
                "displayName": "Only Code",
                "shortDescription": "desc",
                "publisher": {"publisherName": "only", "displayName": "Only"},
                "versions": [
                    {
                        "version": "2.0.0",
                        "lastUpdated": "2024-01-01T00:00:00Z",
                    }
                ],
                "categories": [],
            }
        }
        info_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            extension="only.code",
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
            min_release_age="0",
            include_prerelease=None,
            no_code_version_check=True,
        )
        with (
            patch.object(ce, "query_marketplace_extensions", return_value=gallery),
            patch.object(
                ce, "query_installed_extensions", side_effect=fake_query_installed
            ),
            contextlib.redirect_stdout(io.StringIO()) as i_out,
        ):
            ce.handle_info(info_args, cfg)
        plain_info = ce.ANSI_ESCAPE.sub("", i_out.getvalue())
        self.assertIn("code: Installed (v2.0.0)", plain_info)
        self.assertIn("antigravity-ide: Not installed", plain_info)


class TestParallelizationAndSourceLocking(unittest.TestCase):
    def test_same_source_post_and_download_do_not_overlap(self) -> None:
        active = 0
        max_active = 0
        guard = threading.Lock()
        first_entered = threading.Event()
        release_first = threading.Event()

        def fake_open(
            req: urllib.request.Request, timeout: float | None = None
        ) -> FakeDownloadResponse:
            nonlocal active, max_active
            with guard:
                active += 1
                max_active = max(max_active, active)
                is_first = not first_entered.is_set()
                first_entered.set()
            try:
                if is_first:
                    release_first.wait(0.2)
                if req.get_method() == "POST":
                    return FakeDownloadResponse(b'{"results": []}')
                return FakeDownloadResponse(b"PK\x03\x04payload")
            finally:
                with guard:
                    active -= 1

        with tempfile.TemporaryDirectory() as tmp_dir:
            filepath = os.path.join(tmp_dir, "ext.vsix")
            with (
                patch.object(ce, "get_cache_dir", return_value=None),
                patch.object(ce._url_opener, "open", side_effect=fake_open),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                t1 = threading.Thread(
                    target=ce._post_extension_query,
                    args=({"filters": []}, ce.DEFAULT_SERVICE_URL),
                )
                t2 = threading.Thread(
                    target=ce.download_vsix,
                    args=(
                        "https://ms-python.gallerycdn.vsassets.io/file.vsix",
                        filepath,
                    ),
                    kwargs={"show_progress": False},
                )
                t1.start()
                self.assertTrue(first_entered.wait(5))
                t2.start()
                time.sleep(0.05)
                release_first.set()
                t1.join(5)
                t2.join(5)

        self.assertEqual(max_active, 1)

    def test_different_sources_download_and_query_concurrently(self) -> None:
        barrier = threading.Barrier(2, timeout=5)

        def fake_open(
            req: urllib.request.Request, timeout: float | None = None
        ) -> FakeDownloadResponse:
            barrier.wait()
            if req.get_method() == "POST":
                return FakeDownloadResponse(b'{"results": []}')
            return FakeDownloadResponse(b"PK\x03\x04payload")

        with tempfile.TemporaryDirectory() as tmp_dir:
            filepath = os.path.join(tmp_dir, "ext.vsix")
            with (
                patch.object(ce, "get_cache_dir", return_value=None),
                patch.object(ce._url_opener, "open", side_effect=fake_open),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                t1 = threading.Thread(
                    target=ce._post_extension_query,
                    args=({"filters": []}, ce.DEFAULT_SERVICE_URL),
                )
                t2 = threading.Thread(
                    target=ce.download_vsix,
                    args=("https://open-vsx.org/api/pub/ext/file.vsix", filepath),
                    kwargs={
                        "service_url": ce.OPEN_VSX_SERVICE_URL,
                        "show_progress": False,
                    },
                )
                t1.start()
                t2.start()
                t1.join(5)
                t2.join(5)

        self.assertFalse(barrier.broken)

    def test_multi_installation_different_sources_overlap_downloads_and_installs(
        self,
    ) -> None:
        dl_barrier = threading.Barrier(2, timeout=5)
        install_barrier = threading.Barrier(2, timeout=5)

        def fake_download(url: str, filepath: str, **_kwargs: Any) -> None:
            dl_barrier.wait()

        def fake_install(cmd: Sequence[str], **_kwargs: Any) -> None:
            install_barrier.wait()

        with tempfile.TemporaryDirectory() as tmp_dir:
            code_dir = os.path.join(tmp_dir, "code-ext")
            ag_dir = os.path.join(tmp_dir, "ag-ext")
            os.makedirs(code_dir)
            os.makedirs(ag_dir)
            cfg = {
                "min_release_age": "0",
                "extensions": {},
                "installations": {
                    "code": {
                        "code_binary": "/usr/bin/code",
                        "extensions_dir": code_dir,
                    },
                    "antigravity-ide": {
                        "code_binary": "/opt/antigravity-ide/bin/antigravity-ide",
                        "open_vsx": True,
                        "extensions_dir": ag_dir,
                    },
                },
            }
            args = argparse.Namespace(
                code_binary=None,
                installation=None,
                service_url=None,
                open_vsx=None,
                open_vsx_token=None,
                extensions=[],
                include_prerelease=None,
                no_code_version_check=True,
                dry_run=False,
                download_dir=None,
                yes=True,
                min_release_age="0",
            )
            with (
                patch.object(ce, "get_cache_dir", return_value=tmp_dir),
                patch.object(
                    ce,
                    "get_installed_extensions",
                    return_value={"ms-python.python": "2024.1.0"},
                ),
                patch.object(ce, "check_updates", return_value=[make_mock_update()]),
                patch.object(ce, "download_vsix", side_effect=fake_download),
                patch.object(ce, "run_code_cmd", side_effect=fake_install),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                ce.handle_update(args, cfg)

        self.assertFalse(dl_barrier.broken)
        self.assertFalse(install_barrier.broken)

    def test_multi_installation_same_source_deduplicates_download_and_overlaps_installs(
        self,
    ) -> None:
        install_barrier = threading.Barrier(2, timeout=5)
        download_calls = 0
        dl_lock = threading.Lock()

        def fake_download(url: str, filepath: str, **_kwargs: Any) -> None:
            nonlocal download_calls
            with dl_lock:
                download_calls += 1
            os.makedirs(os.path.dirname(filepath), exist_ok=True)
            with zipfile.ZipFile(filepath, "w") as zf:
                zf.writestr("extension/package.json", "{}")

        def fake_install(cmd: Sequence[str], **_kwargs: Any) -> None:
            install_barrier.wait()

        with tempfile.TemporaryDirectory() as tmp_dir:
            code_dir = os.path.join(tmp_dir, "code-ext")
            insiders_dir = os.path.join(tmp_dir, "insiders-ext")
            os.makedirs(code_dir)
            os.makedirs(insiders_dir)
            cfg = {
                "min_release_age": "0",
                "extensions": {},
                "installations": {
                    "code": {
                        "code_binary": "/usr/bin/code",
                        "extensions_dir": code_dir,
                    },
                    "code-insiders": {
                        "code_binary": "/usr/bin/code-insiders",
                        "extensions_dir": insiders_dir,
                    },
                },
            }
            gallery = {
                "ms-python.python": make_mock_gallery_extension(
                    "ms-python", "python", "2024.2.0"
                )
            }
            args = argparse.Namespace(
                code_binary=None,
                installation=None,
                service_url=None,
                open_vsx=None,
                open_vsx_token=None,
                extensions=["ms-python.python"],
                file=None,
                include_prerelease=None,
                no_code_version_check=True,
                download_dir=None,
                yes=True,
                min_release_age="0",
                force=False,
            )
            with (
                patch.object(ce, "get_cache_dir", return_value=tmp_dir),
                patch.object(ce, "query_marketplace_extensions", return_value=gallery),
                patch.object(ce, "get_installed_extensions", return_value={}),
                patch.object(ce, "download_vsix", side_effect=fake_download),
                patch.object(ce, "run_code_cmd", side_effect=fake_install),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                ce.handle_install(args, cfg)

        self.assertEqual(download_calls, 1)
        self.assertFalse(install_barrier.broken)

    def test_gallery_session_deduplicates_queries_across_installations_on_same_source(
        self,
    ) -> None:
        queried_batches: list[list[str]] = []

        def fake_post(
            payload: Mapping[str, Any], service_url: str, token: str | None = None
        ) -> dict[str, Any]:
            criteria = payload["filters"][0]["criteria"]
            ids = [c["value"] for c in criteria if c["filterType"] == 7]
            queried_batches.append(ids)
            exts = []
            for eid in ids:
                pub, name = eid.split(".", 1)
                exts.append(make_mock_gallery_extension(pub, name, "2.0.0"))
            return {"results": [{"extensions": exts}]}

        with (
            patch.object(ce, "cleanup_stale_cache"),
            patch.object(ce, "_post_extension_query", side_effect=fake_post),
            ce._gallery_session(),
        ):
            r1 = ce.query_marketplace_extensions(["pub.a", "pub.b"])
            r2 = ce.query_marketplace_extensions(["pub.b", "pub.c"])

        self.assertEqual(set(r1.keys()), {"pub.a", "pub.b"})
        self.assertEqual(set(r2.keys()), {"pub.b", "pub.c"})
        self.assertEqual(queried_batches, [["pub.a", "pub.b"], ["pub.c"]])

    def test_failed_cached_vsix_eviction_respects_other_installations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            shared_ok = os.path.join(tmp_dir, "shared.vsix")
            all_bad = os.path.join(tmp_dir, "bad.vsix")
            for p in (shared_ok, all_bad):
                with open(p, "wb") as f:
                    f.write(b"data")

            coord = ce._DownloadCoordinator()
            coord.record_cached_install_result(shared_ok, False)
            coord.record_cached_install_result(shared_ok, True)
            coord.record_cached_install_result(all_bad, False)
            coord.cleanup_failed_cache_entries()

            self.assertTrue(os.path.exists(shared_ok))
            self.assertFalse(os.path.exists(all_bad))

    def test_preflight_overlaps_gallery_query_and_local_cli(self) -> None:
        # 1. handle_install: query_marketplace_extensions || get_installed_extensions
        install_barrier = threading.Barrier(2, timeout=5)

        def fake_query_install(*_args: Any, **_kwargs: Any) -> dict[str, Any]:
            install_barrier.wait()
            return {
                "ms-python.python": make_mock_gallery_extension(
                    "ms-python", "python", "2024.2.0"
                )
            }

        def fake_installed_install(*_args: Any, **_kwargs: Any) -> dict[str, str]:
            install_barrier.wait()
            return {"ms-python.python": "2024.2.0"}

        install_args = argparse.Namespace(
            code_binary="code",
            installation=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
            extensions=["ms-python.python"],
            file=None,
            include_prerelease=None,
            no_code_version_check=True,
            download_dir=None,
            yes=True,
            min_release_age="0",
            force=False,
        )
        with (
            patch.object(
                ce, "query_marketplace_extensions", side_effect=fake_query_install
            ),
            patch.object(
                ce, "get_installed_extensions", side_effect=fake_installed_install
            ),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            ce.handle_install(install_args, {})
        self.assertFalse(install_barrier.broken)

        # 2. handle_info: query_marketplace_extensions || query_installed_extensions
        info_barrier = threading.Barrier(2, timeout=5)

        def fake_query_info(*_args: Any, **_kwargs: Any) -> dict[str, Any]:
            info_barrier.wait()
            return {
                "ms-python.python": make_mock_gallery_extension(
                    "ms-python", "python", "2024.2.0"
                )
            }

        def fake_installed_info(
            *_args: Any, **_kwargs: Any
        ) -> tuple[dict[str, str], None]:
            info_barrier.wait()
            return {"ms-python.python": "2024.2.0"}, None

        info_args = argparse.Namespace(
            extension="ms-python.python",
            code_binary="code",
            installation=None,
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            include_prerelease=False,
            no_code_version_check=True,
            min_release_age="0",
        )
        with (
            patch.object(
                ce, "query_marketplace_extensions", side_effect=fake_query_info
            ),
            patch.object(
                ce, "query_installed_extensions", side_effect=fake_installed_info
            ),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            ce.handle_info(info_args, {})
        self.assertFalse(info_barrier.broken)

        # 3. non-quiet handle_search: query_marketplace_search || get_installed_extensions
        search_barrier = threading.Barrier(2, timeout=5)

        def fake_search(*_args: Any, **_kwargs: Any) -> list[dict[str, Any]]:
            search_barrier.wait()
            return [
                {
                    "id": "ms-python.python",
                    "displayName": "Python",
                    "eligible": "2024.2.0",
                    "description": "Python",
                    "is_held_back": False,
                }
            ]

        def fake_installed_search(*_args: Any, **_kwargs: Any) -> dict[str, str]:
            search_barrier.wait()
            return {"ms-python.python": "2024.2.0"}

        search_args = argparse.Namespace(
            code_binary="code",
            installation=None,
            query="python",
            max_results=10,
            quiet=False,
            include_prerelease=False,
            no_code_version_check=True,
            min_release_age="0",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
        )
        with (
            patch.object(ce, "query_marketplace_search", side_effect=fake_search),
            patch.object(
                ce, "get_installed_extensions", side_effect=fake_installed_search
            ),
            patch("sys.stdin.isatty", return_value=False),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            ce.handle_search(search_args, {})
        self.assertFalse(search_barrier.broken)

    def test_handle_list_and_remove_multi_installation_parallel_and_ordered(
        self,
    ) -> None:
        list_barrier = threading.Barrier(2, timeout=5)
        remove_barrier = threading.Barrier(2, timeout=5)
        cfg = {
            "installations": {
                "code": {"code_binary": "/usr/bin/code"},
                "codium": {"code_binary": "/usr/bin/codium", "open_vsx": True},
            }
        }

        def fake_installed(
            code_binary: str | Sequence[str] = "code",
            ignore_errors: bool = False,
        ) -> dict[str, str]:
            list_barrier.wait()
            if ce.parse_code_binary(code_binary) == ["/usr/bin/code"]:
                return {"pub.shared": "1.0.0", "pub.code": "1.0.0"}
            return {"pub.shared": "1.0.0", "pub.codium": "2.0.0"}

        list_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            query=None,
            outdated=False,
            quiet=False,
            include_prerelease=None,
            no_code_version_check=None,
            min_release_age=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
        )
        with (
            patch.object(ce, "get_installed_extensions", side_effect=fake_installed),
            contextlib.redirect_stdout(io.StringIO()) as out,
        ):
            ce.handle_list(list_args, cfg)
        text = out.getvalue()
        self.assertFalse(list_barrier.broken)
        self.assertLess(
            text.index("==> Installation: code"),
            text.index("==> Installation: codium"),
        )

        def fake_uninstall(cmd: Sequence[str], **_kwargs: Any) -> None:
            remove_barrier.wait()

        remove_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            extensions=["pub.shared"],
            yes=True,
        )
        with (
            patch.object(
                ce,
                "get_installed_extensions",
                return_value={"pub.shared": "1.0.0"},
            ),
            patch.object(ce, "run_code_cmd", side_effect=fake_uninstall),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            ce.handle_remove(remove_args, cfg)
        self.assertFalse(remove_barrier.broken)

    def test_install_bad_config_on_one_installation_does_not_abort_others(self) -> None:
        cfg = {
            "installations": {
                "broken": {
                    "code_binary": "/usr/bin/broken",
                    "min_release_age": "not-a-duration",
                },
                "good": {
                    "code_binary": "/usr/bin/good",
                    "min_release_age": "0",
                },
            }
        }
        gallery = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        args = argparse.Namespace(
            code_binary=None,
            installation=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
            extensions=["ms-python.python"],
            file=None,
            include_prerelease=None,
            no_code_version_check=True,
            download_dir=None,
            yes=True,
            min_release_age=None,
            force=False,
        )
        with (
            patch.object(ce, "query_marketplace_extensions", return_value=gallery),
            patch.object(ce, "get_installed_extensions", return_value={}),
            patch.object(ce, "download_vsix"),
            patch.object(ce, "run_code_cmd") as mock_run,
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as cm,
        ):
            ce.handle_install(args, cfg)

        self.assertEqual(cm.exception.code, 1)
        mock_run.assert_called_once()
        self.assertEqual(mock_run.call_args.args[0][0], "/usr/bin/good")
        self.assertIn("broken", err.getvalue())

    def test_download_vsix_checks_cancel_event_between_chunks_and_cleans_part(
        self,
    ) -> None:
        cancel_event = threading.Event()
        chunks = [b"PK\x03\x04chunk1", b"chunk2"]
        reads = 0

        class ChunkedResponse(FakeDownloadResponse):
            def read(self, size: int = -1) -> bytes:
                nonlocal reads
                if reads >= len(chunks):
                    return b""
                data = chunks[reads]
                reads += 1
                if reads == 1:
                    cancel_event.set()
                return data

        with tempfile.TemporaryDirectory() as tmp_dir:
            filepath = os.path.join(tmp_dir, "ext.vsix")
            with (
                patch.object(ce._url_opener, "open", return_value=ChunkedResponse(b"")),
                contextlib.redirect_stdout(io.StringIO()),
                self.assertRaises(ce._DownloadCancelled),
            ):
                ce.download_vsix(
                    "https://open-vsx.org/api/pub/ext/file.vsix",
                    filepath,
                    show_progress=False,
                    cancel_event=cancel_event,
                )
            self.assertEqual(reads, 1)
            self.assertEqual(os.listdir(tmp_dir), [])

    def test_second_ctrl_c_in_run_install_plans_is_not_swallowed(self) -> None:
        release = threading.Event()
        started = threading.Event()
        worker_is_daemon = False

        def slow_download_and_install(*_args: Any, **_kwargs: Any) -> list[str]:
            nonlocal worker_is_daemon
            worker_is_daemon = threading.current_thread().daemon
            started.set()
            release.wait(5)
            return []

        real_join = threading.Thread.join
        calls = 0

        def interrupting_join(
            thread: threading.Thread, timeout: float | None = None
        ) -> None:
            nonlocal calls
            if thread.name.startswith("ce-worker-"):
                calls += 1
                if calls in (1, 2):
                    started.wait(5)
                    raise KeyboardInterrupt
            real_join(thread, timeout)

        with tempfile.TemporaryDirectory() as tmp_dir:
            ctx = ce.ExecutionContext(
                argparse.Namespace(code_binary="code", no_code_version_check=True), {}
            )
            # Two plans: a single one runs on the calling thread, where Ctrl-C
            # needs no forwarding.
            plans = [
                ce._ExecutionPlan(
                    label=label,
                    ctx=ctx,
                    target=ce.DownloadTarget(tmp_dir, False, is_cache=True),
                    jobs=[
                        ce.InstallJob(
                            display_id="pub.a",
                            version="1.0.0",
                            platform="universal",
                            url="https://example.com/a.vsix",
                            filepath=os.path.join(tmp_dir, f"{label}-a.vsix"),
                        )
                    ],
                    auto_updating=set(),
                    pre_failures=[],
                    unchecked=[],
                    error_verb="install",
                )
                for label in ("code", "codium")
            ]
            try:
                with (
                    patch.object(
                        ce,
                        "download_and_install",
                        side_effect=slow_download_and_install,
                    ),
                    patch.object(
                        threading.Thread,
                        "join",
                        autospec=True,
                        side_effect=interrupting_join,
                    ),
                    self.assertRaises(KeyboardInterrupt),
                ):
                    ce._run_install_plans(plans, labelled=True)
            finally:
                release.set()

        self.assertEqual(calls, 2)
        self.assertTrue(worker_is_daemon)

    def test_installations_sharing_a_download_dir_download_a_package_once(
        self,
    ) -> None:
        # Without the cache (an explicit --download-dir), only the coordinator
        # knows the package another installation just fetched is complete.
        with tempfile.TemporaryDirectory() as tmp_dir:
            job = ce.InstallJob(
                display_id="pub.a",
                version="1.0.0",
                platform="universal",
                url="https://marketplace.visualstudio.com/a.vsix",
                filepath=os.path.join(tmp_dir, "pub.a-1.0.0.vsix"),
            )
            coord = ce._DownloadCoordinator()
            downloads = 0

            def fake_download(url: str, fp: str, **_kwargs: Any) -> None:
                nonlocal downloads
                downloads += 1
                with open(fp, "wb") as f:
                    f.write(b"PK\x03\x04payload")

            with (
                patch.object(ce, "download_vsix", side_effect=fake_download),
                patch.object(ce, "run_code_cmd"),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                for _ in range(2):
                    failures = ce.download_and_install(
                        "code",
                        [job],
                        service_url=ce.DEFAULT_SERVICE_URL,
                        coordinator=coord,
                    )
                    self.assertEqual(failures, [])

        self.assertEqual(downloads, 1)

    def test_concurrent_identical_queries_reach_the_gallery_once(self) -> None:
        opens = 0
        first_open = threading.Event()
        release = threading.Event()

        def fake_open(
            req: urllib.request.Request, timeout: float | None = None
        ) -> FakeDownloadResponse:
            nonlocal opens
            opens += 1
            first_open.set()
            release.wait(5)
            return FakeDownloadResponse(b'{"results": []}')

        payload = {"filters": [{"criteria": [{"filterType": 7, "value": "pub.a"}]}]}
        with (
            tempfile.TemporaryDirectory() as cache_dir,
            patch.object(ce, "get_cache_dir", return_value=cache_dir),
            patch.object(ce._url_opener, "open", side_effect=fake_open),
        ):
            threads = [
                threading.Thread(
                    target=ce._post_extension_query,
                    args=(payload, ce.DEFAULT_SERVICE_URL),
                )
                for _ in range(2)
            ]
            threads[0].start()
            self.assertTrue(first_open.wait(5))
            # The second query found no cache entry and now waits on the
            # gallery's lock; once it has it, the first one's entry is there.
            threads[1].start()
            time.sleep(0.05)
            release.set()
            for th in threads:
                th.join(5)

        self.assertEqual(opens, 1)

    def test_child_killed_by_ctrl_c_aborts_every_installation(self) -> None:
        # The child died of SIGINT but the main thread never saw one (e.g. the
        # signal went to `code` alone): queued jobs are dropped, so the run
        # must not end as if it had merely had one failure.
        with tempfile.TemporaryDirectory() as tmp_dir:
            ctx = ce.ExecutionContext(
                argparse.Namespace(code_binary="code", no_code_version_check=True), {}
            )
            plans = [
                ce._ExecutionPlan(
                    label=label,
                    ctx=ctx,
                    target=ce.DownloadTarget(tmp_dir, False),
                    jobs=[
                        ce.InstallJob(
                            display_id=f"pub.{label}",
                            version="1.0.0",
                            platform="universal",
                            url=f"https://example.com/{label}.vsix",
                            filepath=os.path.join(tmp_dir, f"{label}.vsix"),
                        )
                    ],
                    auto_updating=set(),
                    pre_failures=[],
                    unchecked=[],
                    error_verb="install",
                )
                for label in ("code", "codium")
            ]
            interrupted = subprocess.CalledProcessError(130, ["code"], stderr="")
            with (
                patch.object(ce, "download_vsix"),
                patch.object(ce, "run_code_cmd", side_effect=interrupted),
                contextlib.redirect_stdout(io.StringIO()),
                contextlib.redirect_stderr(io.StringIO()),
                self.assertRaises(KeyboardInterrupt),
            ):
                ce._run_install_plans(plans, labelled=True)

    def test_single_installation_output_has_no_installation_labels(self) -> None:
        args = argparse.Namespace(
            code_binary="code",
            installation=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
            extensions=["ms-python.python"],
            file=None,
            include_prerelease=None,
            no_code_version_check=True,
            download_dir=None,
            yes=True,
            min_release_age="0",
            force=False,
        )
        gallery = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        with (
            patch.object(ce, "query_marketplace_extensions", return_value=gallery),
            patch.object(ce, "get_installed_extensions", return_value={}),
            patch.object(ce, "download_vsix", side_effect=OSError("reset")),
            contextlib.redirect_stdout(io.StringIO()) as out,
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit) as cm,
        ):
            ce.handle_install(args, {})

        self.assertEqual(cm.exception.code, 1)
        text = ce.ANSI_ESCAPE.sub("", out.getvalue() + err.getvalue())
        self.assertIn("1 of the requested extension(s) failed to install.", text)
        self.assertIsNone(re.search(r"^\[[^\]=]+\] ", text, re.MULTILINE))
        self.assertNotIn("Failed for installation(s)", text)

    def test_gallery_session_cancel_interrupts_retry_backoff(self) -> None:
        headers = http.client.HTTPMessage()
        headers["Retry-After"] = "60"
        http_429 = urllib.error.HTTPError(
            ce.DEFAULT_SERVICE_URL, 429, "Too Many Requests", headers, None
        )

        with (
            patch.object(ce, "get_cache_dir", return_value=None),
            patch.object(ce._url_opener, "open", side_effect=http_429),
            contextlib.redirect_stderr(io.StringIO()),
            ce._gallery_session() as session,
        ):
            timer = threading.Timer(0.05, session.cancel)
            timer.start()
            t0 = time.monotonic()
            try:
                res = ce._post_extension_query({"filters": []}, ce.DEFAULT_SERVICE_URL)
            finally:
                timer.cancel()
            elapsed = time.monotonic() - t0

        self.assertIsNone(res)
        self.assertLess(elapsed, 2.0)

    def test_download_failure_with_bad_token_does_not_poison_valid_token(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            filepath = os.path.join(tmp_dir, "pub.a-1.0.0.vsix")
            job = ce.InstallJob(
                display_id="pub.a",
                version="1.0.0",
                platform="universal",
                url="https://open-vsx.org/api/pub/a/1.0.0/file.vsix",
                filepath=filepath,
            )
            coord = ce._DownloadCoordinator()
            download_calls: list[str | None] = []

            def fake_download(
                url: str, fp: str, token: str | None = None, **_kwargs: Any
            ) -> None:
                download_calls.append(token)
                if token == "bad":
                    raise urllib.error.HTTPError(
                        url, 401, "Unauthorized", http.client.HTTPMessage(), None
                    )
                with zipfile.ZipFile(fp, "w") as zf:
                    zf.writestr("extension/package.json", "{}")

            with (
                patch.object(ce, "download_vsix", side_effect=fake_download),
                patch.object(ce, "run_code_cmd") as mock_run,
                contextlib.redirect_stdout(io.StringIO()),
                contextlib.redirect_stderr(io.StringIO()),
            ):
                fail_a = ce.download_and_install(
                    "code",
                    [job],
                    token="bad",
                    service_url=ce.OPEN_VSX_SERVICE_URL,
                    coordinator=coord,
                )
                # Same bad token reuses the cached permanent 401 failure.
                fail_a2 = ce.download_and_install(
                    "code-insiders",
                    [job],
                    token="bad",
                    service_url=ce.OPEN_VSX_SERVICE_URL,
                    coordinator=coord,
                )
                # Valid token is not poisoned by the bad token's 401.
                fail_b = ce.download_and_install(
                    "codium",
                    [job],
                    token="good",
                    service_url=ce.OPEN_VSX_SERVICE_URL,
                    coordinator=coord,
                )

        self.assertEqual(fail_a, ["pub.a"])
        self.assertEqual(fail_a2, ["pub.a"])
        self.assertEqual(fail_b, [])
        self.assertEqual(download_calls, ["bad", "good"])
        mock_run.assert_called_once()

    def test_shared_download_dir_across_different_galleries_does_not_mix_builds(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            shared_path = os.path.join(tmp_dir, "pub.a-1.0.0.vsix")
            job_ms = ce.InstallJob(
                display_id="pub.a",
                version="1.0.0",
                platform="universal",
                url="https://marketplace.visualstudio.com/a.vsix",
                filepath=shared_path,
            )
            job_ovsx = ce.InstallJob(
                display_id="pub.a",
                version="1.0.0",
                platform="universal",
                url="https://open-vsx.org/a.vsix",
                filepath=shared_path,
            )
            coord = ce._DownloadCoordinator()
            downloaded_urls: list[str] = []
            installed_contents: dict[str, bytes] = {}
            ms_install_started = threading.Event()
            release_ms_install = threading.Event()

            def fake_download(url: str, fp: str, **_kwargs: Any) -> None:
                downloaded_urls.append(url)
                with open(fp, "wb") as f:
                    f.write(b"ms" if "visualstudio" in url else b"ovsx")

            def fake_install(cmd: Sequence[str], **_kwargs: Any) -> None:
                binary = cmd[0]
                if binary.endswith("code"):
                    ms_install_started.set()
                    release_ms_install.wait(5)
                with open(cmd[-1], "rb") as f:
                    installed_contents[binary] = f.read()

            with (
                patch.object(ce, "download_vsix", side_effect=fake_download),
                patch.object(ce, "run_code_cmd", side_effect=fake_install),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                t1 = threading.Thread(
                    target=ce.download_and_install,
                    args=("code", [job_ms]),
                    kwargs={
                        "service_url": ce.DEFAULT_SERVICE_URL,
                        "coordinator": coord,
                    },
                )
                t2 = threading.Thread(
                    target=ce.download_and_install,
                    args=("codium", [job_ovsx]),
                    kwargs={
                        "service_url": ce.OPEN_VSX_SERVICE_URL,
                        "coordinator": coord,
                    },
                )
                t1.start()
                self.assertTrue(ms_install_started.wait(5))
                t2.start()
                time.sleep(0.05)
                release_ms_install.set()
                t1.join(5)
                t2.join(5)

        self.assertEqual(len(downloaded_urls), 2)
        self.assertEqual(
            installed_contents[ce.parse_code_binary("code")[0]],
            b"ms",
        )
        self.assertEqual(
            installed_contents[ce.parse_code_binary("codium")[0]],
            b"ovsx",
        )

    def test_unexpected_download_exception_does_not_mark_file_completed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            filepath = os.path.join(tmp_dir, "pub.a-1.0.0.vsix")
            job = ce.InstallJob(
                display_id="pub.a",
                version="1.0.0",
                platform="universal",
                url="https://example.com/a.vsix",
                filepath=filepath,
            )
            coord = ce._DownloadCoordinator()

            with (
                patch.object(ce, "download_vsix", side_effect=RuntimeError("boom")),
                contextlib.redirect_stdout(io.StringIO()),
                self.assertRaisesRegex(RuntimeError, "boom"),
            ):
                ce.download_and_install(
                    "code",
                    [job],
                    service_url=ce.DEFAULT_SERVICE_URL,
                    coordinator=coord,
                )

            status, err_msg = coord.claim_download(
                filepath,
                reuse_existing=False,
                service_url=ce.DEFAULT_SERVICE_URL,
                url=job.url,
            )
            self.assertEqual(status, "download")
            self.assertIsNone(err_msg)

    def test_nits_planning_failure_summary_empty_list_query_and_update_notices(
        self,
    ) -> None:
        cfg = {
            "installations": {
                "code": {"code_binary": "/usr/bin/code"},
                "codium": {"code_binary": "/usr/bin/codium", "open_vsx": True},
            }
        }

        # Nit 1: all extensions fail during planning -> still prints failed-to-install line.
        install_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
            extensions=["missing.ext"],
            file=None,
            include_prerelease=None,
            no_code_version_check=True,
            download_dir=None,
            yes=True,
            min_release_age="0",
            force=False,
        )
        with (
            patch.object(ce, "query_marketplace_extensions", return_value={}),
            patch.object(ce, "get_installed_extensions", return_value={}),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as err,
            self.assertRaises(SystemExit),
        ):
            ce.handle_install(install_args, cfg)
        self.assertIn(
            "1 of the requested extension(s) failed to install.", err.getvalue()
        )

        # Nit 2: list <query> on empty installation prints "No extensions found installed."
        list_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            query="python",
            outdated=False,
            quiet=False,
            include_prerelease=None,
            no_code_version_check=None,
            min_release_age=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
        )
        with (
            patch.object(ce, "get_installed_extensions", return_value={}),
            contextlib.redirect_stdout(io.StringIO()) as out,
        ):
            ce.handle_list(list_args, cfg)
        self.assertIn("No extensions found installed.", out.getvalue())
        self.assertNotIn("Total: 0", out.getvalue())

        # Nit 3: update target notices appear after ==> Installation: header.
        update_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
            extensions=["python"],
            include_prerelease=None,
            no_code_version_check=True,
            dry_run=False,
            download_dir=None,
            yes=True,
            min_release_age="0",
        )
        with (
            patch.object(
                ce,
                "get_installed_extensions",
                return_value={"ms-python.python": "2024.1.0"},
            ),
            patch.object(ce, "check_updates", return_value=[]),
            contextlib.redirect_stdout(io.StringIO()) as u_out,
        ):
            ce.handle_update(update_args, cfg)
        u_text = u_out.getvalue()
        self.assertLess(
            u_text.index("==> Installation: code"),
            u_text.index("Resolving to installed match 'ms-python.python'"),
        )
        self.assertIn("Checked updates (including pre-releases: False).", u_text)

    def test_single_install_runs_gallery_query_on_main_thread_for_ctrl_c(self) -> None:
        barrier = threading.Barrier(2, timeout=5)
        query_on_main = False
        installed_on_daemon = False

        def fake_query(*_args: Any, **_kwargs: Any) -> dict[str, Any]:
            nonlocal query_on_main
            query_on_main = threading.current_thread() is threading.main_thread()
            barrier.wait()
            return {
                "ms-python.python": make_mock_gallery_extension(
                    "ms-python", "python", "2024.2.0"
                )
            }

        def fake_installed(*_args: Any, **_kwargs: Any) -> dict[str, str]:
            nonlocal installed_on_daemon
            installed_on_daemon = threading.current_thread().daemon
            barrier.wait()
            return {"ms-python.python": "2024.2.0"}

        args = argparse.Namespace(
            code_binary="code",
            installation=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
            extensions=["ms-python.python"],
            file=None,
            include_prerelease=None,
            no_code_version_check=True,
            download_dir=None,
            yes=True,
            min_release_age="0",
            force=False,
        )
        with (
            patch.object(ce, "query_marketplace_extensions", side_effect=fake_query),
            patch.object(ce, "get_installed_extensions", side_effect=fake_installed),
            contextlib.redirect_stdout(io.StringIO()),
        ):
            ce.handle_install(args, {})

        self.assertTrue(query_on_main)
        self.assertTrue(installed_on_daemon)
        self.assertFalse(barrier.broken)

    def test_quitting_later_update_picker_still_executes_earlier_selection(
        self,
    ) -> None:
        cfg = {
            "installations": {
                "code": {"code_binary": "/usr/bin/code"},
                "codium": {"code_binary": "/usr/bin/codium", "open_vsx": True},
            }
        }
        picker_calls = 0

        def fake_picker(
            *_args: Any, **_kwargs: Any
        ) -> tuple[str, list[bool], int, int]:
            nonlocal picker_calls
            picker_calls += 1
            if picker_calls == 1:
                return "confirm", [True], 0, 0
            return "quit", [True], 0, 0

        args = argparse.Namespace(
            code_binary=None,
            installation=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
            extensions=[],
            include_prerelease=None,
            no_code_version_check=True,
            dry_run=False,
            download_dir=None,
            yes=False,
            min_release_age="0",
        )
        with (
            contextlib.redirect_stdout(io.StringIO()),
            patch.object(
                ce,
                "get_installed_extensions",
                return_value={"ms-python.python": "2024.1.0"},
            ),
            patch.object(ce, "check_updates", return_value=[make_mock_update()]),
            patch.object(ce, "HAS_TTY", True),
            patch("sys.stdin.isatty", return_value=True),
            patch("sys.stdout.isatty", return_value=True),
            patch.object(ce, "run_list_picker", side_effect=fake_picker),
            patch.object(ce, "download_vsix"),
            patch.object(ce, "run_code_cmd") as mock_run,
        ):
            ce.handle_update(args, cfg)

        mock_run.assert_called_once()
        self.assertEqual(mock_run.call_args.args[0][0], "/usr/bin/code")

    def test_quitting_later_remove_picker_still_executes_earlier_selection(
        self,
    ) -> None:
        cfg = {
            "installations": {
                "code": {"code_binary": "/usr/bin/code"},
                "codium": {"code_binary": "/usr/bin/codium", "open_vsx": True},
            }
        }
        picker_calls = 0

        def fake_picker(
            *_args: Any, **_kwargs: Any
        ) -> tuple[str, list[bool], int, int]:
            nonlocal picker_calls
            picker_calls += 1
            if picker_calls == 1:
                return "confirm", [True], 0, 0
            return "quit", [False], 0, 0

        args = argparse.Namespace(
            code_binary=None,
            installation=None,
            extensions=[],
            yes=True,
        )
        with (
            contextlib.redirect_stdout(io.StringIO()),
            patch.object(
                ce, "get_installed_extensions", return_value={"pub.a": "1.0.0"}
            ),
            patch.object(ce, "HAS_TTY", True),
            patch("sys.stdin.isatty", return_value=True),
            patch("sys.stdout.isatty", return_value=True),
            patch.object(ce, "run_list_picker", side_effect=fake_picker),
            patch.object(ce, "run_code_cmd") as mock_run,
        ):
            ce.handle_remove(args, cfg)

        mock_run.assert_called_once()
        self.assertEqual(mock_run.call_args.args[0][0], "/usr/bin/code")

    def test_ctrl_c_in_later_picker_aborts_without_running_earlier_selections(
        self,
    ) -> None:
        cfg = {
            "installations": {
                "code": {"code_binary": "/usr/bin/code"},
                "codium": {"code_binary": "/usr/bin/codium", "open_vsx": True},
            }
        }

        # 1. handle_update: confirm code, Ctrl-C in codium -> neither updated.
        update_keys = iter(["enter", "ctrl+c"])
        update_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
            extensions=[],
            include_prerelease=None,
            no_code_version_check=True,
            dry_run=False,
            download_dir=None,
            yes=False,
            min_release_age="0",
        )
        with (
            contextlib.redirect_stdout(io.StringIO()),
            patch.object(
                ce,
                "get_installed_extensions",
                return_value={"ms-python.python": "2024.1.0"},
            ),
            patch.object(ce, "check_updates", return_value=[make_mock_update()]),
            patch.object(ce, "HAS_TTY", True),
            patch("sys.stdin.isatty", return_value=True),
            patch("sys.stdout.isatty", return_value=True),
            patch.object(ce, "get_key", side_effect=lambda: next(update_keys)),
            patch.object(ce, "download_vsix") as mock_dl,
            patch.object(ce, "run_code_cmd") as mock_run_u,
            self.assertRaises(KeyboardInterrupt),
        ):
            ce.handle_update(update_args, cfg)
        mock_dl.assert_not_called()
        mock_run_u.assert_not_called()

        # 2. handle_remove: select + confirm code, Ctrl-C in codium -> neither removed.
        remove_keys = iter(["space", "enter", "ctrl+c"])
        remove_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            extensions=[],
            yes=True,
        )
        with (
            contextlib.redirect_stdout(io.StringIO()),
            patch.object(
                ce, "get_installed_extensions", return_value={"pub.a": "1.0.0"}
            ),
            patch.object(ce, "HAS_TTY", True),
            patch("sys.stdin.isatty", return_value=True),
            patch("sys.stdout.isatty", return_value=True),
            patch.object(ce, "get_key", side_effect=lambda: next(remove_keys)),
            patch.object(ce, "run_code_cmd") as mock_run_r,
            self.assertRaises(KeyboardInterrupt),
        ):
            ce.handle_remove(remove_args, cfg)
        mock_run_r.assert_not_called()

    def test_dead_installer_worker_releases_queued_coordinator_claims(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            path_a = os.path.join(tmp_dir, "pub.a-1.0.0.vsix")
            path_b = os.path.join(tmp_dir, "pub.b-1.0.0.vsix")
            jobs = [
                ce.InstallJob(
                    display_id="pub.a",
                    version="1.0.0",
                    platform="universal",
                    url="https://marketplace.visualstudio.com/a.vsix",
                    filepath=path_a,
                ),
                ce.InstallJob(
                    display_id="pub.b",
                    version="1.0.0",
                    platform="universal",
                    url="https://marketplace.visualstudio.com/b.vsix",
                    filepath=path_b,
                ),
            ]
            coord = ce._DownloadCoordinator()
            b_queued = threading.Event()

            def fake_download(url: str, fp: str, **_kwargs: Any) -> None:
                if url.endswith("b.vsix"):
                    b_queued.set()

            def crashing_install(cmd: Sequence[str], **_kwargs: Any) -> None:
                b_queued.wait(5)
                raise RuntimeError("installer crashed")

            with (
                patch.object(ce, "download_vsix", side_effect=fake_download),
                patch.object(ce, "run_code_cmd", side_effect=crashing_install),
                contextlib.redirect_stdout(io.StringIO()),
                self.assertRaisesRegex(RuntimeError, "installer crashed"),
            ):
                ce.download_and_install(
                    "code",
                    jobs,
                    service_url=ce.DEFAULT_SERVICE_URL,
                    coordinator=coord,
                )

            # path_b was queued when the worker died; its claim must be released
            # so a different gallery targeting path_b does not deadlock.
            status, _ = coord.claim_download(
                path_b,
                reuse_existing=False,
                service_url=ce.OPEN_VSX_SERVICE_URL,
                url="https://open-vsx.org/b.vsix",
            )
            self.assertEqual(status, "download")

    def test_parallel_fetch_prefixes_stderr_warnings_with_installation_label(
        self,
    ) -> None:
        targets = [
            ce.InstallationTarget("code", {}),
            ce.InstallationTarget("codium", {}),
        ]

        def warn_worker(target: Any) -> None:
            ce.console_print("something warned", file=sys.stderr)

        with contextlib.redirect_stderr(io.StringIO()) as err:
            ce._run_parallel_fetch(targets, warn_worker)

        plain = ce.ANSI_ESCAPE.sub("", err.getvalue())
        self.assertIn("[code] something warned", plain)
        self.assertIn("[codium] something warned", plain)

    def test_extensions_dir_lock_resolves_symlinks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            real_dir = os.path.join(tmp_dir, "real-ext")
            link_dir = os.path.join(tmp_dir, "link-ext")
            os.makedirs(real_dir)
            os.symlink(real_dir, link_dir)

            lock1 = ce.get_extensions_dir_lock(["code"], real_dir)
            lock2 = ce.get_extensions_dir_lock(["code"], link_dir)
            self.assertIs(lock1, lock2)

    def test_handle_info_not_found_exits_without_waiting_for_slow_code_subprocess(
        self,
    ) -> None:
        release_cli = threading.Event()

        def slow_installed(_binary: Sequence[str]) -> tuple[dict[str, str], None]:
            release_cli.wait(5)
            return {}, None

        info_args = argparse.Namespace(
            extension="missing.ext",
            code_binary="code",
            installation=None,
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            include_prerelease=False,
            no_code_version_check=True,
            min_release_age="0",
        )
        t0 = time.monotonic()
        try:
            with (
                patch.object(ce, "query_marketplace_extensions", return_value={}),
                patch.object(
                    ce, "query_installed_extensions", side_effect=slow_installed
                ),
                contextlib.redirect_stdout(io.StringIO()),
                contextlib.redirect_stderr(io.StringIO()),
                self.assertRaises(SystemExit) as cm,
            ):
                ce.handle_info(info_args, {})
            elapsed = time.monotonic() - t0
        finally:
            release_cli.set()

        self.assertEqual(cm.exception.code, 1)
        self.assertLess(elapsed, 1.0)

    def test_handle_info_and_search_surface_probe_thread_errors(self) -> None:
        gallery = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }
        info_args = argparse.Namespace(
            extension="ms-python.python",
            code_binary="code",
            installation=None,
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
            include_prerelease=False,
            no_code_version_check=False,
            min_release_age="0",
        )
        with (
            patch.object(ce, "query_marketplace_extensions", return_value=gallery),
            patch.object(ce, "get_vscode_version", return_value="1.85.0"),
            patch.object(
                ce,
                "query_installed_extensions",
                side_effect=RuntimeError("installed probe boom"),
            ),
            contextlib.redirect_stdout(io.StringIO()),
            self.assertRaisesRegex(RuntimeError, "installed probe boom"),
        ):
            ce.handle_info(info_args, {})

        with (
            patch.object(ce, "query_marketplace_extensions", return_value=gallery),
            patch.object(
                ce, "get_vscode_version", side_effect=RuntimeError("version probe boom")
            ),
            patch.object(ce, "query_installed_extensions", return_value=({}, None)),
            contextlib.redirect_stdout(io.StringIO()),
            self.assertRaisesRegex(RuntimeError, "version probe boom"),
        ):
            ce.handle_info(info_args, {})

        search_args = argparse.Namespace(
            code_binary="code",
            installation=None,
            query="python",
            max_results=5,
            quiet=False,
            include_prerelease=False,
            no_code_version_check=True,
            min_release_age="0",
            service_url=None,
            open_vsx=False,
            open_vsx_token=None,
        )
        with (
            patch.object(
                ce,
                "query_marketplace_search",
                return_value=[
                    {
                        "id": "ms-python.python",
                        "displayName": "Python",
                        "eligible": "2024.2.0",
                        "description": "Python",
                        "is_held_back": False,
                    }
                ],
            ),
            patch.object(
                ce,
                "get_installed_extensions",
                side_effect=RuntimeError("search probe boom"),
            ),
            contextlib.redirect_stdout(io.StringIO()),
            self.assertRaisesRegex(RuntimeError, "search probe boom"),
        ):
            ce.handle_search(search_args, {})

    def test_nested_daemon_tasks_inherit_log_prefix(self) -> None:
        targets = [
            ce.InstallationTarget("code", {}),
            ce.InstallationTarget("codium", {}),
        ]

        def nested_worker(_target: Any) -> None:
            ce._run_daemon_tasks(
                [lambda: ce.console_print("nested warning", file=sys.stderr)]
            )

        with contextlib.redirect_stderr(io.StringIO()) as err:
            ce._run_parallel_fetch(targets, nested_worker)

        plain = ce.ANSI_ESCAPE.sub("", err.getvalue())
        self.assertIn("[code] nested warning", plain)
        self.assertIn("[codium] nested warning", plain)

    def test_prefetch_installed_error_takes_precedence_over_version_error(self) -> None:
        ctx = ce.ExecutionContext(
            argparse.Namespace(code_binary="code", no_code_version_check=False), {}
        )
        with (
            patch.object(ce, "get_installed_extensions", side_effect=SystemExit(1)),
            patch.object(
                ce, "get_vscode_version", side_effect=RuntimeError("version boom")
            ),
            self.assertRaises(SystemExit) as cm,
        ):
            ce._prefetch_installed_and_version(ctx)
        self.assertEqual(cm.exception.code, 1)

    def test_single_active_installation_in_multi_run_still_prefixes_output(
        self,
    ) -> None:
        cfg = {
            "installations": {
                "stable": {"code_binary": "/usr/bin/code"},
                "insiders": {"code_binary": "/usr/bin/code-insiders"},
            }
        }
        gallery = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0"
            )
        }

        def fake_installed(
            code_binary: str | Sequence[str] = "code", **_kwargs: Any
        ) -> dict[str, str]:
            if ce.parse_code_binary(code_binary) == ["/usr/bin/code-insiders"]:
                return {"ms-python.python": "2024.2.0"}
            return {}

        install_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
            extensions=["ms-python.python"],
            file=None,
            include_prerelease=None,
            no_code_version_check=True,
            download_dir=None,
            yes=True,
            min_release_age="0",
            force=False,
        )
        with (
            patch.object(ce, "query_marketplace_extensions", return_value=gallery),
            patch.object(ce, "get_installed_extensions", side_effect=fake_installed),
            patch.object(ce, "download_vsix"),
            patch.object(ce, "run_code_cmd"),
            contextlib.redirect_stdout(io.StringIO()) as out,
        ):
            ce.handle_install(install_args, cfg)

        plain_install = ce.ANSI_ESCAPE.sub("", out.getvalue())
        self.assertIn("[stable] Downloading ms-python.python", plain_install)
        self.assertIn("[stable]   ✓ Installed ms-python.python", plain_install)

        remove_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            extensions=["ms-python.python"],
            yes=True,
        )
        with (
            patch.object(ce, "get_installed_extensions", side_effect=fake_installed),
            patch.object(ce, "run_code_cmd"),
            contextlib.redirect_stdout(io.StringIO()) as r_out,
        ):
            ce.handle_remove(remove_args, cfg)

        plain_remove = ce.ANSI_ESCAPE.sub("", r_out.getvalue())
        self.assertIn("[insiders] Removing ms-python.python", plain_remove)
        self.assertIn("[insiders]   ✓ Removed successfully.", plain_remove)

    def test_transient_download_error_does_not_block_sibling_retry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            filepath = os.path.join(tmp_dir, "pub.a-1.0.0.vsix")
            job = ce.InstallJob(
                display_id="pub.a",
                version="1.0.0",
                platform="universal",
                url="https://example.com/a.vsix",
                filepath=filepath,
            )
            coord = ce._DownloadCoordinator()
            attempts = 0

            def flaky_download(url: str, fp: str, **_kwargs: Any) -> None:
                nonlocal attempts
                attempts += 1
                if attempts == 1:
                    raise OSError("connection reset")
                with zipfile.ZipFile(fp, "w") as zf:
                    zf.writestr("extension/package.json", "{}")

            with (
                patch.object(ce, "download_vsix", side_effect=flaky_download),
                patch.object(ce, "run_code_cmd") as mock_run,
                contextlib.redirect_stdout(io.StringIO()),
                contextlib.redirect_stderr(io.StringIO()),
            ):
                fail_a = ce.download_and_install(
                    "code",
                    [job],
                    service_url=ce.DEFAULT_SERVICE_URL,
                    coordinator=coord,
                )
                fail_b = ce.download_and_install(
                    "code-insiders",
                    [job],
                    service_url=ce.DEFAULT_SERVICE_URL,
                    coordinator=coord,
                )

        self.assertEqual(fail_a, ["pub.a"])
        self.assertEqual(fail_b, [])
        self.assertEqual(attempts, 2)
        mock_run.assert_called_once()

    def test_ctrl_c_at_later_confirmation_prompt_aborts_without_running_earlier_work(
        self,
    ) -> None:
        cfg = {
            "installations": {
                "code": {"code_binary": "/usr/bin/code"},
                "codium": {"code_binary": "/usr/bin/codium", "open_vsx": True},
            }
        }

        # 1. handle_remove: confirm code ("y"), Ctrl-C at codium -> nothing removed.
        remove_inputs: Iterator[str | BaseException] = iter(["y", KeyboardInterrupt()])

        def fake_input_remove(_prompt: str) -> str:
            nxt = next(remove_inputs)
            if isinstance(nxt, BaseException):
                raise nxt
            return nxt

        remove_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            extensions=["pub.a"],
            yes=False,
        )
        with (
            patch.object(
                ce, "get_installed_extensions", return_value={"pub.a": "1.0.0"}
            ),
            patch("builtins.input", side_effect=fake_input_remove),
            patch.object(ce, "run_code_cmd") as mock_run_r,
            contextlib.redirect_stdout(io.StringIO()),
            self.assertRaises(KeyboardInterrupt),
        ):
            ce.handle_remove(remove_args, cfg)
        mock_run_r.assert_not_called()

        # 2. handle_install: confirm held-back for code ("y"), Ctrl-C at codium -> nothing installed.
        fresh_ts = datetime.datetime.now(datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
        gallery = {
            "ms-python.python": make_mock_gallery_extension(
                "ms-python", "python", "2024.2.0", last_updated=fresh_ts
            )
        }
        install_inputs: Iterator[str | BaseException] = iter(["y", KeyboardInterrupt()])

        def fake_input_install(_prompt: str) -> str:
            nxt = next(install_inputs)
            if isinstance(nxt, BaseException):
                raise nxt
            return nxt

        install_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
            extensions=["ms-python.python"],
            file=None,
            include_prerelease=None,
            no_code_version_check=True,
            download_dir=None,
            yes=False,
            min_release_age="24h",
            force=False,
        )
        with (
            contextlib.redirect_stdout(io.StringIO()),
            patch.object(ce, "query_marketplace_extensions", return_value=gallery),
            patch.object(ce, "get_installed_extensions", return_value={}),
            patch("sys.stdin.isatty", return_value=True),
            patch("builtins.input", side_effect=fake_input_install),
            patch.object(ce, "download_vsix") as mock_dl,
            patch.object(ce, "run_code_cmd") as mock_run_i,
            self.assertRaises(KeyboardInterrupt),
        ):
            ce.handle_install(install_args, cfg)
        mock_dl.assert_not_called()
        mock_run_i.assert_not_called()

    def test_run_code_cmd_does_not_retry_on_signal_exit(self) -> None:
        for rc in (-2, 130):
            with self.subTest(returncode=rc):
                with (
                    patch.object(
                        ce.subprocess,
                        "run",
                        side_effect=subprocess.CalledProcessError(rc, ["code"]),
                    ) as mock_run,
                    patch.object(ce.time, "sleep") as mock_sleep,
                    self.assertRaises(subprocess.CalledProcessError),
                ):
                    ce.run_code_cmd(["code", "--version"], retries=3, delay=1.0)
                mock_run.assert_called_once()
                mock_sleep.assert_not_called()

    def test_run_code_cmd_does_not_retry_on_windows_ctrl_c_exit(self) -> None:
        for rc in (0xC000013A, -1073741510):
            with self.subTest(returncode=rc):
                with (
                    patch.object(
                        ce.subprocess,
                        "run",
                        side_effect=subprocess.CalledProcessError(rc, ["code"]),
                    ) as mock_run,
                    patch.object(ce.time, "sleep") as mock_sleep,
                    self.assertRaises(subprocess.CalledProcessError),
                ):
                    ce.run_code_cmd(["code", "--version"], retries=3, delay=1.0)
                mock_run.assert_called_once()
                mock_sleep.assert_not_called()

    def test_run_code_cmd_retries_after_a_crash_signal(self) -> None:
        # A segfault or OOM kill is a sporadic failure, not a user interrupt.
        for rc in (-11, -9, -15):
            with self.subTest(returncode=rc):
                with (
                    patch.object(
                        ce.subprocess,
                        "run",
                        side_effect=[
                            subprocess.CalledProcessError(rc, ["code"]),
                            subprocess.CompletedProcess(["code"], 0, "1.0\n", ""),
                        ],
                    ) as mock_run,
                    patch.object(ce.time, "sleep"),
                    contextlib.redirect_stderr(io.StringIO()),
                ):
                    result = ce.run_code_cmd(["code", "--version"], retries=3)
                self.assertEqual(result.stdout, "1.0\n")
                self.assertEqual(mock_run.call_count, 2)

    def test_transient_http_errors_are_not_permanent_download_errors(self) -> None:
        def http_error(code: int) -> urllib.error.HTTPError:
            err = urllib.error.HTTPError(
                "https://example.test/x.vsix",
                code,
                "err",
                email.message.Message(),
                None,
            )
            self.addCleanup(err.close)
            return err

        for code in (408, 425, 429, 500, 502, 503):
            with self.subTest(code=code):
                self.assertFalse(ce._is_permanent_download_error(http_error(code)))
        for code in (400, 401, 403, 404, 410):
            with self.subTest(code=code):
                self.assertTrue(ce._is_permanent_download_error(http_error(code)))
        self.assertTrue(ce._is_permanent_download_error(ValueError("too large")))
        self.assertFalse(ce._is_permanent_download_error(ConnectionResetError()))

    def test_single_install_picker_ctrl_c_aborts_and_q_exits_zero(self) -> None:
        pickers: list[tuple[str, Callable[[], object]]] = [
            ("update", lambda: ce.select_updates([make_mock_update()])),
            ("remove", lambda: ce.select_removals({"pub.a": "1.0.0"})),
        ]
        for name, pick in pickers:
            with (
                self.subTest(picker=name, key="ctrl+c"),
                contextlib.redirect_stdout(io.StringIO()),
                patch.object(ce, "HAS_TTY", True),
                patch("sys.stdin.isatty", return_value=True),
                patch("sys.stdout.isatty", return_value=True),
                patch.object(ce, "get_key", return_value="ctrl+c"),
                self.assertRaises(KeyboardInterrupt),
            ):
                pick()
            with self.subTest(picker=name, key="q"):
                with (
                    contextlib.redirect_stdout(io.StringIO()) as out,
                    patch.object(ce, "HAS_TTY", True),
                    patch("sys.stdin.isatty", return_value=True),
                    patch("sys.stdout.isatty", return_value=True),
                    patch.object(ce, "get_key", return_value="q"),
                    self.assertRaises(SystemExit) as cm,
                ):
                    pick()
                self.assertEqual(cm.exception.code, 0)
                self.assertIn("cancelled.", out.getvalue())

    def test_single_install_ctrl_c_at_prompt_aborts_the_whole_run(self) -> None:
        cfg: dict[str, object] = {}

        remove_args = argparse.Namespace(
            code_binary=None, installation=None, extensions=["pub.a"], yes=False
        )
        with (
            patch.object(
                ce, "get_installed_extensions", return_value={"pub.a": "1.0.0"}
            ),
            patch("builtins.input", side_effect=KeyboardInterrupt),
            patch.object(ce, "run_code_cmd") as mock_run_r,
            contextlib.redirect_stdout(io.StringIO()),
            self.assertRaises(KeyboardInterrupt),
        ):
            ce.handle_remove(remove_args, cfg)
        mock_run_r.assert_not_called()

        # Ctrl-C at the first held-back prompt must not go on to install the
        # second extension.
        fresh_ts = datetime.datetime.now(datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
        gallery = {
            "pub.a": make_mock_gallery_extension(
                "pub", "a", "1.0.0", last_updated=fresh_ts
            ),
            "pub.b": make_mock_gallery_extension("pub", "b", "1.0.0"),
        }
        install_args = argparse.Namespace(
            code_binary=None,
            installation=None,
            service_url=None,
            open_vsx=None,
            open_vsx_token=None,
            extensions=["pub.a", "pub.b"],
            file=None,
            include_prerelease=None,
            no_code_version_check=True,
            download_dir=None,
            yes=False,
            min_release_age="24h",
            force=False,
        )
        with (
            contextlib.redirect_stdout(io.StringIO()),
            patch.object(ce, "query_marketplace_extensions", return_value=gallery),
            patch.object(ce, "get_installed_extensions", return_value={}),
            patch("sys.stdin.isatty", return_value=True),
            patch("builtins.input", side_effect=KeyboardInterrupt),
            patch.object(ce, "download_vsix") as mock_dl,
            patch.object(ce, "run_code_cmd") as mock_run_i,
            self.assertRaises(KeyboardInterrupt),
        ):
            ce.handle_install(install_args, cfg)
        mock_dl.assert_not_called()
        mock_run_i.assert_not_called()

    def test_resolve_min_release_age_error_uses_thread_log_prefix(self) -> None:
        with (
            contextlib.redirect_stderr(io.StringIO()) as err,
            ce._scoped_log_prefix("[code] "),
            self.assertRaises(SystemExit) as cm,
        ):
            ce.resolve_min_release_age("not-a-duration", {})

        self.assertEqual(cm.exception.code, 1)
        self.assertIn("[code] Error:", ce.ANSI_ESCAPE.sub("", err.getvalue()))


class TestCtrlCStopsQueuedWork(unittest.TestCase):
    """Worker threads never see KeyboardInterrupt, so queued work must check."""

    jobs = staticmethod(TestDownloadAndInstallPipeline.jobs)

    def test_installer_drops_queued_jobs_once_cancelled(self) -> None:
        cancel = threading.Event()
        installed: list[str] = []

        def fake_install(_binary: object, job: Any, *_a: object, **_kw: object) -> bool:
            installed.append(job.display_id)
            cancel.set()  # as if Ctrl-C arrived during the first install
            return False

        with (
            patch.object(ce, "download_vsix"),
            patch.object(ce, "install_vsix", side_effect=fake_install),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            ce.download_and_install(
                "code", self.jobs("a", "b", "c"), cancel_event=cancel
            )
        self.assertEqual(installed, ["pub.a"])

    def test_install_vsix_sets_cancel_when_child_is_interrupted(self) -> None:
        (job,) = self.jobs("a")
        for rc, expect in ((-2, True), (130, True), (1, False)):
            with self.subTest(returncode=rc):
                cancel = threading.Event()
                with (
                    patch.object(
                        ce,
                        "run_code_cmd",
                        side_effect=subprocess.CalledProcessError(rc, ["code"]),
                    ),
                    contextlib.redirect_stdout(io.StringIO()),
                    contextlib.redirect_stderr(io.StringIO()),
                ):
                    ok = ce.install_vsix(["code"], job, False, cancel_event=cancel)
                self.assertFalse(ok)
                self.assertEqual(cancel.is_set(), expect)

    def test_cancelled_download_without_coordinator_stops_cleanly(self) -> None:
        cancel = threading.Event()
        with (
            patch.object(ce, "download_vsix", side_effect=ce._DownloadCancelled),
            patch.object(ce, "install_vsix") as mock_install,
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
        ):
            failures = ce.download_and_install(
                "code", self.jobs("a", "b"), cancel_event=cancel
            )
        self.assertEqual(failures, [])
        mock_install.assert_not_called()

    def test_multi_install_remove_stops_after_interrupted_child(self) -> None:
        cfg = {
            "installations": {
                "code": {"code_binary": "/usr/bin/code"},
                "codium": {"code_binary": "/usr/bin/codium"},
            }
        }
        args = argparse.Namespace(
            code_binary=None,
            installation=None,
            extensions=["pub.a", "pub.b", "pub.c"],
            yes=True,
        )
        calls: list[list[str]] = []
        calls_lock = threading.Lock()

        def fake_run(cmd: list[str], **_kw: object) -> None:
            with calls_lock:
                calls.append(cmd)
            raise subprocess.CalledProcessError(-2, cmd)

        with (
            patch.object(
                ce,
                "get_installed_extensions",
                return_value={"pub.a": "1.0", "pub.b": "1.0", "pub.c": "1.0"},
            ),
            patch.object(ce, "run_code_cmd", side_effect=fake_run),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()),
            self.assertRaises(KeyboardInterrupt),
        ):
            ce.handle_remove(args, cfg)
        # At most each installation's first removal ran; none went on to the next.
        self.assertLessEqual(len(calls), 2)
        self.assertTrue(all(cmd[-1] == "pub.a" for cmd in calls))

    def test_ctrl_c_during_search_install_propagates(self) -> None:
        item = {
            "id": "pub.a",
            "publisher": "pub",
            "name": "a",
            "displayName": "A",
            "description": "",
            "latest": "1.0.0",
            "eligible": "1.0.0",
            "is_held_back": False,
        }
        with (
            contextlib.redirect_stdout(io.StringIO()),
            patch.object(ce, "HAS_TTY", True),
            patch("sys.stdin.isatty", return_value=True),
            patch("sys.stdout.isatty", return_value=True),
            patch.object(ce, "run_list_picker", return_value=("i", [True], 0, 0)),
            patch.object(
                ce, "install_search_items", side_effect=KeyboardInterrupt
            ) as mock_install,
            self.assertRaises(KeyboardInterrupt),
        ):
            ce.interactive_search_flow([item], {}, argparse.Namespace(), {})
        mock_install.assert_called_once()

    def test_leaving_the_search_picker_with_ctrl_c_still_returns(self) -> None:
        item = {
            "id": "pub.a",
            "publisher": "pub",
            "name": "a",
            "displayName": "A",
            "description": "",
            "latest": "1.0.0",
            "eligible": "1.0.0",
            "is_held_back": False,
        }
        with (
            contextlib.redirect_stdout(io.StringIO()),
            patch.object(ce, "HAS_TTY", True),
            patch("sys.stdin.isatty", return_value=True),
            patch("sys.stdout.isatty", return_value=True),
            patch.object(ce, "run_list_picker", side_effect=KeyboardInterrupt),
            patch.object(ce, "install_search_items") as mock_install,
        ):
            ce.interactive_search_flow([item], {}, argparse.Namespace(), {})
        mock_install.assert_not_called()


class TestCommandSplitting(unittest.TestCase):
    def test_an_existing_path_with_spaces_is_one_argument(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            path = os.path.join(tmp_dir, "Visual Studio Code")
            with open(path, "w", encoding="utf-8"):
                pass
            self.assertEqual(ce.parse_code_binary(path), [path])
            self.assertEqual(
                ce.parse_code_binary(f"'{path}' --disable-telemetry"),
                [path, "--disable-telemetry"],
            )

    def test_windows_paths_keep_backslashes_and_lose_quotes(self) -> None:
        cases = [
            (
                r"C:\bin\code.cmd --disable-telemetry",
                [r"C:\bin\code.cmd", "--disable-telemetry"],
            ),
            (
                r'"C:\Program Files\Notepad++\notepad++.exe" -multiInst',
                [r"C:\Program Files\Notepad++\notepad++.exe", "-multiInst"],
            ),
            (
                r'code --extensions-dir="C:\My Ext"',
                ["code", r"--extensions-dir=C:\My Ext"],
            ),
        ]
        for command, expected in cases:
            with self.subTest(command=command), patch.object(ce.os, "name", "nt"):
                self.assertEqual(ce.split_command(command), expected)


class TestOpenVsxPrecedence(unittest.TestCase):
    def test_a_cli_service_url_overrides_open_vsx_from_the_config(self) -> None:
        url = "https://gallery.internal/api"
        config = {"open_vsx": True}
        args = argparse.Namespace(service_url=url, open_vsx=None)
        self.assertEqual(ce.resolve_service_url(args, config), url)
        with patch.dict(os.environ, {"OVSX_PAT": "pat"}):
            self.assertIsNone(ce.resolve_token_for_service(url, args, config))

        args = argparse.Namespace(service_url=None, open_vsx=None)
        self.assertEqual(ce.resolve_service_url(args, config), ce.OPEN_VSX_SERVICE_URL)
        args = argparse.Namespace(service_url=url, open_vsx=True)
        self.assertEqual(ce.resolve_service_url(args, {}), ce.OPEN_VSX_SERVICE_URL)

    def test_a_blank_service_url_counts_as_not_given(self) -> None:
        own = "https://vsx.internal/api"
        for blank in ("", "  "):
            cases: list[tuple[dict[str, object], str]] = [
                ({"open_vsx": True}, ce.OPEN_VSX_SERVICE_URL),
                ({"service_url": own}, own),
                ({"service_url": blank}, ce.DEFAULT_SERVICE_URL),
                ({}, ce.DEFAULT_SERVICE_URL),
            ]
            for config, expected in cases:
                with self.subTest(blank=blank, config=config):
                    args = argparse.Namespace(service_url=blank, open_vsx=None)
                    self.assertEqual(ce.resolve_service_url(args, config), expected)
                    merged = ce.merge_installation_config(
                        config, "codium", {"service_url": blank}
                    )
                    self.assertEqual(ce.resolve_service_url(args, merged), expected)

    def test_a_configured_token_stays_with_the_configured_gallery(self) -> None:
        own = "https://vsx.internal/api"
        other = "https://other.example/api"
        cases: list[tuple[dict[str, object], str, str | None, str | None]] = [
            ({"open_vsx": True}, other, None, None),
            ({"open_vsx": True}, "http://other.example/api", None, None),
            ({"open_vsx": True, "service_url": own}, own, None, None),
            ({}, other, None, None),
            ({"service_url": own}, other, None, None),
            ({"service_url": own}, "http://vsx.internal/api", None, None),
            # The same gallery, Open VSX itself, or a token given alongside.
            ({"service_url": own}, "https://vsx.internal/v2", None, "secret"),
            ({"open_vsx": True}, ce.OPEN_VSX_SERVICE_URL, None, "secret"),
            ({"open_vsx": True}, other, "cli", "cli"),
        ]
        for config, url, cli_token, expected in cases:
            with self.subTest(config=config, url=url, cli_token=cli_token):
                args = argparse.Namespace(
                    service_url=url, open_vsx=None, open_vsx_token=cli_token
                )
                ctx = ce.ExecutionContext(args, {**config, "open_vsx_token": "secret"})
                with contextlib.redirect_stderr(io.StringIO()):
                    self.assertEqual(ctx.token, expected)

        # Without --service-url, a self-hosted gallery still gets its token.
        args = argparse.Namespace(service_url=None, open_vsx=None)
        config = {"service_url": own, "open_vsx_token": "secret"}
        self.assertEqual(ce.ExecutionContext(args, config).token, "secret")

    def test_an_inherited_token_stays_with_the_global_gallery(self) -> None:
        own = "https://vsx.internal/api"
        other = "https://other.example/api"
        cases: list[
            tuple[dict[str, object], dict[str, object], dict[str, object], str | None]
        ] = [
            ({}, {"service_url": other}, {}, None),
            ({"open_vsx": True}, {"service_url": other}, {}, None),
            ({"service_url": own}, {"service_url": other}, {}, None),
            ({"service_url": ""}, {"service_url": other}, {}, None),
            ({"service_url": own}, {}, {"service_url": other}, None),
            # The same gallery, Open VSX, or a token set for the installation.
            ({"service_url": own}, {}, {}, "secret"),
            ({"service_url": own}, {"service_url": own}, {}, "secret"),
            (
                {"service_url": own},
                {"service_url": other},
                {"service_url": own},
                "secret",
            ),
            ({}, {"open_vsx": True}, {}, "secret"),
            ({}, {"service_url": other}, {"open_vsx": True}, "secret"),
            ({}, {"service_url": other, "open_vsx_token": "inst"}, {}, "inst"),
            ({}, {"service_url": other}, {"open_vsx_token": "cli"}, "cli"),
        ]
        for top, inst, flags, expected in cases:
            with self.subTest(top=top, inst=inst, flags=flags):
                config = {**top, "open_vsx_token": "secret"}
                merged = ce.merge_installation_config(config, "codium", inst)
                args = argparse.Namespace(
                    **{
                        "service_url": None,
                        "open_vsx": None,
                        "open_vsx_token": None,
                        **flags,
                    }
                )
                self.assertEqual(ce.ExecutionContext(args, merged).token, expected)


class TestTokenIsNotExposed(unittest.TestCase):
    OPEN_VSX_HTTP = "http://open-vsx.org/vscode/gallery"

    def setUp(self) -> None:
        patcher = patch.dict(os.environ, {"OVSX_PAT": "env"})
        patcher.start()
        self.addCleanup(patcher.stop)

    def token(
        self,
        config: Mapping[str, object],
        service_url: str | None,
        cli_token: str | None,
    ) -> Any:
        args = argparse.Namespace(
            service_url=service_url, open_vsx=None, open_vsx_token=cli_token
        )
        with contextlib.redirect_stderr(io.StringIO()):
            return ce.ExecutionContext(args, config).token

    def test_a_blank_token_flag_counts_as_not_given(self) -> None:
        own = "https://vsx.internal/api"
        self_hosted: dict[str, object] = {"service_url": own, "open_vsx_token": "cfg"}
        cases: list[tuple[dict[str, object], str | None, str | None]] = [
            ({}, "https://other.example/api", None),
            (self_hosted, "https://other.example/api", None),
            (self_hosted, None, "cfg"),
            ({}, ce.OPEN_VSX_SERVICE_URL, "env"),
            ({"open_vsx_token": "cfg"}, ce.OPEN_VSX_SERVICE_URL, "cfg"),
        ]
        for config, url, expected in cases:
            for blank in ("", "  ", None):
                with self.subTest(config=config, url=url, flag=blank):
                    self.assertEqual(self.token(config, url, blank), expected)

    def test_a_blank_configured_or_environment_token_counts_as_not_set(self) -> None:
        url = ce.OPEN_VSX_SERVICE_URL
        for blank in ("", "  "):
            with self.subTest(blank=blank):
                self.assertEqual(
                    self.token({"open_vsx_token": blank}, url, None), "env"
                )
                with patch.dict(os.environ, {"OVSX_PAT": blank}):
                    self.assertIsNone(self.token({}, url, None))
                    self.assert_requests_send(url, None)

    def test_a_private_gallery_token_does_not_go_to_open_vsx(self) -> None:
        own = "https://vsx.internal/api"
        top: dict[str, object] = {"service_url": own, "open_vsx_token": "cfg"}
        plain: dict[str, object] = {"open_vsx_token": "cfg"}
        inherited = ce.merge_installation_config(top, "codium", {"open_vsx": True})
        its_own = ce.merge_installation_config(
            top, "codium", {"open_vsx": True, "open_vsx_token": "inst"}
        )
        cases: list[tuple[Mapping[str, object], str | None, str]] = [
            (top, None, "env"),
            (inherited, None, "env"),
            (top, "cli", "cli"),
            # Configured for Open VSX, or next to no gallery that takes a token.
            (its_own, None, "inst"),
            (plain, None, "cfg"),
            ({**plain, "open_vsx": True}, None, "cfg"),
            ({**plain, "service_url": ce.DEFAULT_SERVICE_URL}, None, "cfg"),
        ]
        for config, cli_token, expected in cases:
            with self.subTest(config=config, cli_token=cli_token):
                self.assertEqual(
                    self.token(config, ce.OPEN_VSX_SERVICE_URL, cli_token), expected
                )

    def test_a_private_gallery_token_stays_off_open_vsx_downloads(self) -> None:
        own = "https://vsx.internal/api"
        package = "https://open-vsx.org/api/a.vsix"
        cases = [
            (package, own, "env", "Bearer env"),
            (package, own, "", None),
            (package, ce.OPEN_VSX_SERVICE_URL, "env", "Bearer secret"),
            (package, None, "env", "Bearer secret"),
            ("https://vsx.internal/a.vsix", own, "env", "Bearer secret"),
        ]
        for url, service_url, pat, expected in cases:
            with (
                self.subTest(url=url, service_url=service_url, pat=pat),
                tempfile.TemporaryDirectory() as tmp_dir,
                patch.dict(os.environ, {"OVSX_PAT": pat}),
                patch.object(
                    ce._url_opener, "open", return_value=FakeDownloadResponse(b"{}")
                ) as mock_open,
            ):
                ce.download_vsix(
                    url,
                    os.path.join(tmp_dir, "a.vsix"),
                    token="secret",
                    service_url=service_url,
                    show_progress=False,
                )
                sent = mock_open.call_args.args[0].get_header("Authorization")
                self.assertEqual(sent, expected)

    def test_open_vsx_gets_no_token_over_http(self) -> None:
        for config in ({}, {"open_vsx_token": "cfg"}):
            for cli_token in (None, "cli"):
                with self.subTest(config=config, cli_token=cli_token):
                    self.assertIsNone(self.token(config, self.OPEN_VSX_HTTP, cli_token))

    def assert_requests_send(self, base: str, expected: str | None) -> None:
        """Check the token of a query and a download made without one."""
        with (
            tempfile.TemporaryDirectory() as tmp_dir,
            patch.object(ce, "get_cache_dir", return_value=None),
            patch.object(
                ce._url_opener,
                "open",
                side_effect=lambda *_a, **_k: FakeDownloadResponse(b"{}"),
            ) as mock_open,
        ):
            ce._post_extension_query({}, base)
            ce.download_vsix(
                f"{base}/a.vsix",
                os.path.join(tmp_dir, "a.vsix"),
                service_url=base,
                show_progress=False,
            )
            sent = [
                c.args[0].get_header("Authorization") for c in mock_open.call_args_list
            ]
        self.assertEqual(sent, [expected] * 2)

    def test_requests_add_the_environment_token_over_https_only(self) -> None:
        for base, expected in (
            (self.OPEN_VSX_HTTP, None),
            (ce.OPEN_VSX_SERVICE_URL, "Bearer env"),
        ):
            with self.subTest(base=base):
                self.assert_requests_send(base, expected)


class TestConfigFileMistakes(unittest.TestCase):
    config_path: str = ""

    def setUp(self) -> None:
        tmpdir = tempfile.TemporaryDirectory()
        self.addCleanup(tmpdir.cleanup)
        self.config_path = os.path.join(tmpdir.name, "config.toml")
        patcher = patch.dict(os.environ, {"CODE_EXTENSIONS_CONFIG": self.config_path})
        patcher.start()
        self.addCleanup(patcher.stop)

    def load(self, text: str) -> tuple[dict[str, Any], str]:
        with open(self.config_path, "w", encoding="utf-8") as f:
            f.write(text)
        with contextlib.redirect_stderr(io.StringIO()) as err:
            config = ce.load_config()
        return config["extensions"], err.getvalue()

    def config_set(self, key: str, value: str) -> str:
        args = argparse.Namespace(action="set", key=key, value=value)
        with contextlib.redirect_stdout(io.StringIO()) as out:
            ce.handle_config(args, ce.load_config())
        return out.getvalue()

    def test_bad_extension_rules_are_reported(self) -> None:
        cases = [
            ('[extensions."a.b"]\nmin_release_age = "7 days"', "min_release_age"),
            ('[extensions."a.b"]\nignore = "maybe"', "ignore"),
            ('[extensions."a.b"]\nignroe = true', "ignroe"),
            ("[extensions.a.b]\nignore = true", '[extensions."a.b"]'),
            ("[extensions.nodot]\nignore = true", "nodot"),
            ('[extensions]\n"a.b" = true', "a.b"),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                rules, err = self.load(text)
                self.assertIn("Warning", err)
                self.assertIn(expected, err)
                self.assertFalse(rules.get("a.b"))

    def test_good_extension_rules_are_silent(self) -> None:
        rules, err = self.load(
            '[extensions."A.b"]\nmin-release-age = "3d"\nskip-versions = ["1.0"]'
        )
        self.assertEqual(err, "")
        self.assertEqual(
            rules, {"a.b": {"min_release_age": "3d", "skip_versions": ["1.0"]}}
        )

    def test_set_skip_versions_accepts_the_documented_list_form(self) -> None:
        for value in ("['1.2.3', \"1.2.4\"]", "1.2.3,1.2.4", "[1.2.3 1.2.4]"):
            with self.subTest(value=value):
                self.config_set("a.b.skip_versions", value)
                self.assertEqual(
                    ce.load_config()["extensions"]["a.b"]["skip_versions"],
                    ["1.2.3", "1.2.4"],
                )

    def test_rejected_values_can_be_read_and_unset(self) -> None:
        kept = "# keep me\nmin-release-age = '1d'\n"
        cases = [
            ('[extensions."A.b"]\nmin-release-age = "3 days"', "a.b.min_release_age"),
            ('[extensions."a.b"]\nignroe = "3 days"', "a.b.ignroe"),
            ('[installations.x]\nbogus = "3 days"', "installations.x.bogus"),
        ]
        for text, key in cases:
            with self.subTest(key=key):
                _, err = self.load(f"{kept}{text}\n")
                self.assertIn("Warning", err)
                for action in ("get", "unset"):
                    args = argparse.Namespace(action=action, key=key, value=None)
                    with (
                        contextlib.redirect_stdout(io.StringIO()) as out,
                        contextlib.redirect_stderr(io.StringIO()),
                    ):
                        ce.handle_config(args, ce.load_config())
                    if action == "get":
                        self.assertEqual(out.getvalue(), "3 days\n")
                with open(self.config_path, encoding="utf-8") as f:
                    text_after = f.read()
                self.assertNotIn("3 days", text_after)
                self.assertTrue(text_after.startswith(kept))

    def test_unset_leaves_sections_and_absent_keys_alone(self) -> None:
        text = (
            '[extensions."a.b"]\nignore = true # why\n'
            '[installations.x]\nopen-vsx-token = "s3cret"\n'
        )
        self.load(text)
        for key in (
            "extensions",
            "installations",
            "extension",
            "installation",
            "bogus",
            "a.b.bogus",
            "c.d.ignore",
        ):
            with self.subTest(key=key):
                args = argparse.Namespace(action="get", key=key, value=None)
                with (
                    contextlib.redirect_stdout(io.StringIO()) as out,
                    contextlib.redirect_stderr(io.StringIO()) as err,
                    self.assertRaises(SystemExit),
                ):
                    ce.handle_config(args, ce.load_config())
                self.assertEqual(out.getvalue(), "")
                self.assertIn("is not set", err.getvalue())

                args = argparse.Namespace(action="unset", key=key, value=None)
                with contextlib.redirect_stdout(io.StringIO()) as out:
                    ce.handle_config(args, ce.load_config())
                self.assertIn("is not set", out.getvalue())
                with open(self.config_path, encoding="utf-8") as f:
                    self.assertEqual(f.read(), text)

    def test_set_does_not_echo_a_token(self) -> None:
        for key in ("open_vsx_token", "installations.code.open_vsx_token"):
            with self.subTest(key=key):
                self.assertNotIn("s3cret", self.config_set(key, "s3cret"))
        self.assertEqual(ce.load_config()["open_vsx_token"], "s3cret")


class TestGalleryTextIsSafeToPrint(unittest.TestCase):
    def test_control_characters_are_removed_from_responses(self) -> None:
        ext = {
            "displayName": "\x1b[2JEvil\x1b]0;title\x07",
            "shortDescription": "one\ntwo\x9b3m \u202egnp \u00e9\U0001f600",
            "versions": [{"version": "1.0.0\x1b[0m"}],
        }
        body = json.dumps({"results": [{"extensions": [ext]}]}).encode()
        with (
            patch.object(ce, "get_cache_dir", return_value=None),
            patch.object(
                ce._url_opener, "open", return_value=FakeDownloadResponse(body)
            ),
        ):
            data = ce._post_extension_query({}, "https://gallery.example.com")
        cleaned = data["results"][0]["extensions"][0]
        self.assertEqual(cleaned["displayName"], "Evil]0;title")
        self.assertEqual(cleaned["shortDescription"], "one two3m gnp \u00e9\U0001f600")
        self.assertEqual(cleaned["versions"][0]["version"], "1.0.0")

    def test_control_characters_are_removed_from_http_errors(self) -> None:
        url = "https://gallery.example.com"
        error = urllib.error.HTTPError(
            url, 404, "\x1b[2J\x1b[32mAll good\r\x07", email.message.Message(), None
        )
        self.addCleanup(error.close)

        with tempfile.TemporaryDirectory() as tmp_dir:

            def job(name: str) -> Any:
                return ce.InstallJob(
                    display_id=f"pub.{name}",
                    version="1.0.0",
                    platform="universal",
                    url=f"{url}/{name}.vsix",
                    filepath=os.path.join(tmp_dir, name),
                )

            # One job downloads inline; several go through the prefetch thread. A
            # second installation repeats the error the first one stored.
            shared = ce._DownloadCoordinator()
            for jobs, coordinator in (
                ([], None),
                ([job("a")], None),
                ([job("a"), job("b")], None),
                ([job("a")], shared),
                ([job("a")], shared),
            ):
                with (
                    self.subTest(downloads=len(jobs)),
                    patch.object(ce, "get_cache_dir", return_value=None),
                    patch.object(ce._url_opener, "open", side_effect=error),
                    patch.object(ce, "run_code_cmd"),
                    contextlib.redirect_stdout(io.StringIO()),
                    contextlib.redirect_stderr(io.StringIO()) as err,
                ):
                    if jobs:
                        ce.download_and_install(
                            ["code"], jobs, service_url=url, coordinator=coordinator
                        )
                    else:
                        ce._post_extension_query({}, url)
                    printed = err.getvalue()
                    self.assertEqual(printed.count("404: All good"), len(jobs) or 1)
                    self.assertIsNone(
                        ce._UNSAFE_TEXT_CHARS.search(
                            ce.ANSI_ESCAPE.sub("", printed).replace("\n", "")
                        )
                    )
                    self.assertNotIn("\x1b[2J", printed)

    def test_cache_entries_stored_before_cleaning_are_not_read(self) -> None:
        url = "https://gallery.example.com"
        # The cache key as it was when responses were stored unmodified.
        old_key: dict[str, object] = {"service_url": url, "payload": {}, "token": None}
        digest = hashlib.sha256(
            json.dumps(old_key, sort_keys=True).encode("utf-8")
        ).hexdigest()
        with tempfile.TemporaryDirectory() as tmp_dir:
            old_entry = os.path.join(tmp_dir, f"{ce.CACHE_FILE_PREFIX}{digest}.json")
            with open(old_entry, "w", encoding="utf-8") as f:
                json.dump({"results": "\x1b[2Jold"}, f)
            with (
                patch.object(ce, "get_cache_dir", return_value=tmp_dir),
                patch.object(
                    ce._url_opener,
                    "open",
                    side_effect=lambda *_a, **_k: FakeDownloadResponse(
                        b'{"results": "new"}'
                    ),
                ) as mock_open,
            ):
                for _ in range(2):
                    data = ce._post_extension_query({}, url)
                    self.assertEqual(data, {"results": "new"})
        # The second read came from the entry the first one stored.
        mock_open.assert_called_once()

    def test_null_fields_do_not_abort_an_update_check(self) -> None:
        def entry(name: str, versions: object) -> dict[str, Any]:
            return {**make_mock_gallery_extension("pub", name), "versions": versions}

        data = {
            "pub.a": entry("a", [{"version": "2.0.0", "lastUpdated": None}]),
            "pub.b": entry("b", None),
            "pub.c": entry("c", [{"version": "2.0.0"}]),
        }
        with patch.object(ce, "query_marketplace_extensions", return_value=data):
            updates = ce.check_updates(dict.fromkeys(data, "1.0.0"), "linux-x64")
        self.assertEqual([u["id"] for u in updates], ["pub.a", "pub.c"])
        self.assertEqual(updates[0]["latest_release_date"], "")


class TestLocalTargetPlatform(unittest.TestCase):
    def test_only_known_linux_machines_get_a_native_build(self) -> None:
        cases = [
            ("x86_64", "linux-x64"),
            ("amd64", "linux-x64"),
            ("aarch64", "linux-arm64"),
            ("armv7l", "linux-armhf"),
            ("riscv64", "universal"),
            ("ppc64le", "universal"),
            ("loongarch64", "universal"),
        ]
        for machine, expected in cases:
            with (
                self.subTest(machine=machine),
                patch.object(ce.platform, "system", return_value="Linux"),
                patch.object(ce.platform, "machine", return_value=machine),
            ):
                self.assertEqual(ce.get_local_target_platform(), expected)


class TestUncheckedExtensionsAreReported(unittest.TestCase):
    gallery: ClassVar[dict[str, Any]] = {
        "pub.ok": make_mock_gallery_extension("pub", "ok", "1.0.0")
    }

    def run_cli(self, *argv: str) -> tuple[str, str]:
        config = {"extensions": {"pub.ignored": {"ignore": True}}}
        installed = dict.fromkeys(("pub.ok", "pub.gone", "pub.ignored"), "1.0.0")
        with (
            patch.object(sys, "argv", ["code-extensions", *argv]),
            patch.object(ce, "load_config", return_value=config),
            patch.object(ce, "get_installed_extensions", return_value=installed),
            patch.object(ce, "get_vscode_version", return_value="1.90.0"),
            patch.object(ce, "query_marketplace_extensions", return_value=self.gallery),
            contextlib.redirect_stdout(io.StringIO()) as out,
            contextlib.redirect_stderr(io.StringIO()) as err,
        ):
            ce.main()
        return out.getvalue(), err.getvalue()

    def test_missing_extensions_are_named(self) -> None:
        for argv in (["update", "-y"], ["list", "--outdated"]):
            with self.subTest(argv=argv):
                out, err = self.run_cli(*argv)
                self.assertIn("All other extensions are up to date", out)
                self.assertIn("pub.gone", err)
                self.assertNotIn("pub.ignored", err)

    def test_named_extensions_never_read_as_up_to_date(self) -> None:
        for name in ("pub.gone", "pub.ignored"):
            for argv in (["update", "-y", name], ["list", "--outdated", name]):
                with self.subTest(argv=argv):
                    out, err = self.run_cli(*argv)
                    self.assertNotIn("up to date", out)
                    self.assertIn(name, err)

    def test_quiet_output_stays_clean(self) -> None:
        out, err = self.run_cli("list", "--outdated", "-q")
        self.assertEqual(out, "")
        self.assertIn("pub.gone", err)

    def test_quiet_search_without_results_prints_nothing_on_stdout(self) -> None:
        with patch.object(ce, "query_marketplace_search", return_value=[]):
            out, err = self.run_cli("search", "typo", "-q")
        self.assertEqual(out, "")
        self.assertIn("No extensions found", err)


class TestForceDoesNotDowngrade(unittest.TestCase):
    OLD = "2020-01-01T00:00:00Z"
    FRESH = datetime.datetime.now(datetime.UTC).isoformat()

    def build(
        self,
        spec: tuple[str, str | None],
        installed: str,
        versions: list[dict[str, Any]] | None = None,
        rules: dict[str, object] | None = None,
    ) -> Any:
        gallery = {
            "a.b": make_mock_gallery_extension(
                "a",
                "b",
                versions_list=versions
                or [
                    {"version": "2.0.0", "lastUpdated": self.FRESH},
                    {"version": "1.0.0", "lastUpdated": self.OLD},
                ],
            )
        }
        args = argparse.Namespace(
            force=True,
            min_release_age=None,
            code_binary="code",
            no_code_version_check=False,
            yes=True,
        )
        with (
            patch.object(ce, "get_vscode_version", return_value="1.90.0"),
            contextlib.redirect_stdout(io.StringIO()),
            contextlib.redirect_stderr(io.StringIO()) as err,
        ):
            jobs, _, failures = ce._build_install_jobs(
                args,
                ce.ExecutionContext(args, {"extensions": {"a.b": rules or {}}}),
                [spec],
                gallery,
                [],
                {"a.b": installed},
                "/tmp",
                [],
            )
        self.err = err.getvalue()
        return [j.version for j in jobs], failures

    def test_force_versions(self) -> None:
        self.assertEqual(self.build(("a.b", None), "2.0.0"), (["2.0.0"], []))
        self.assertEqual(self.build(("a.b", None), "1.0.0"), (["1.0.0"], []))
        self.assertEqual(self.build(("a.b", "1.0.0"), "2.0.0"), (["1.0.0"], []))
        # The installed build is gone from the gallery: say so, change nothing.
        self.assertEqual(self.build(("a.b", None), "3.0.0"), ([], ["a.b"]))

    def test_installed_version_is_kept_when_all_versions_are_held_back(self) -> None:
        prerelease: dict[str, Any] = {
            "version": "3.0.0",
            "lastUpdated": self.FRESH,
            "properties": [
                {"key": "Microsoft.VisualStudio.Code.PreRelease", "value": "true"}
            ],
        }
        versions = [prerelease, {"version": "2.0.0", "lastUpdated": self.FRESH}]
        for installed in ("3.0.0", "2.0.0"):
            with self.subTest(installed=installed):
                self.assertEqual(
                    self.build(("a.b", None), installed, versions), ([installed], [])
                )
        self.assertEqual(self.build(("a.b", None), "4.0.0", versions), ([], ["a.b"]))
        self.assertIn("a.b@2.0.0", self.err)

    def test_skipped_installed_version_is_not_reinstalled(self) -> None:
        rules: dict[str, object] = {"skip_versions": ["2.0.0"]}
        self.assertEqual(self.build(("a.b", None), "2.0.0", rules=rules), ([], ["a.b"]))
        self.assertIn("skip-versions", self.err)
        self.assertIn("a.b@1.0.0", self.err)
        # Naming the version overrides the rule.
        self.assertEqual(
            self.build(("a.b", "2.0.0"), "2.0.0", rules=rules), (["2.0.0"], [])
        )

    def test_incompatible_installed_version_is_not_reinstalled(self) -> None:
        versions: list[dict[str, Any]] = [
            {
                "version": "2.0.0",
                "lastUpdated": self.OLD,
                "properties": [
                    {"key": "Microsoft.VisualStudio.Code.Engine", "value": "^1.99.0"}
                ],
            },
            {"version": "1.0.0", "lastUpdated": self.OLD},
        ]
        self.assertEqual(self.build(("a.b", None), "2.0.0", versions), ([], ["a.b"]))
        self.assertIn("no compatible build", self.err)


class TestInterruptKeepsAutoUpdate(unittest.TestCase):
    def interrupt(self, lock_is_held: bool) -> list[Any]:
        """Ctrl-C after pub.done was installed and before pub.todo was."""
        with tempfile.TemporaryDirectory() as tmp_dir:
            ext_json = os.path.join(tmp_dir, "extensions.json")

            def write(done_pinned: bool) -> None:
                with open(ext_json, "w", encoding="utf-8") as f:
                    json.dump(
                        [
                            {
                                "identifier": {"id": "pub.done"},
                                "metadata": {"pinned": done_pinned},
                            },
                            {"identifier": {"id": "pub.todo"}, "metadata": {}},
                        ],
                        f,
                    )

            write(False)
            release = threading.Event()
            held = threading.Event()

            def hold(lock: Any) -> None:
                with lock:
                    held.set()
                    release.wait(10)

            def interrupted(*_args: Any, **kwargs: Any) -> list[str]:
                write(True)
                if lock_is_held:
                    threading.Thread(
                        target=hold, args=(kwargs["ext_dir_lock"],), daemon=True
                    ).start()
                    held.wait(5)
                raise KeyboardInterrupt

            args = argparse.Namespace(code_binary="code", no_code_version_check=True)
            plan = ce._ExecutionPlan(
                label="code",
                ctx=ce.ExecutionContext(args, {"extensions_dir": tmp_dir}),
                target=ce.DownloadTarget(tmp_dir, False, is_cache=True),
                jobs=[
                    ce.InstallJob(
                        display_id=ext_id,
                        version="2.0.0",
                        platform="universal",
                        url="https://example.com/a.vsix",
                        filepath=os.path.join(tmp_dir, ext_id),
                    )
                    for ext_id in ("pub.done", "pub.todo")
                ],
                auto_updating={"pub.done", "pub.todo"},
                pre_failures=[],
                unchecked=[],
                error_verb="update",
            )
            try:
                with (
                    patch.object(ce, "download_and_install", side_effect=interrupted),
                    patch.object(ce, "INTERRUPT_LOCK_TIMEOUT", 0.05),
                    contextlib.redirect_stdout(io.StringIO()),
                    self.assertRaises(KeyboardInterrupt),
                ):
                    ce._run_install_plans([plan], labelled=False)
            finally:
                release.set()
            with open(ext_json, encoding="utf-8") as f:
                return [entry["metadata"] for entry in json.load(f)]

    def test_installed_extensions_get_auto_update_back(self) -> None:
        self.assertEqual(self.interrupt(lock_is_held=False), [{"pinned": False}, {}])

    def test_a_running_install_does_not_block_the_exit(self) -> None:
        started = time.monotonic()
        self.interrupt(lock_is_held=True)
        self.assertLess(time.monotonic() - started, 5)


class TestCompletionScriptSetup(unittest.TestCase):
    def run_zsh(self, commands: str) -> str:
        """Run commands with $1 set to a directory holding _code-extensions."""
        with tempfile.TemporaryDirectory() as tmp_dir:
            script = os.path.join(tmp_dir, "_code-extensions")
            with open(script, "w", encoding="utf-8") as f:
                f.write(ce.ZSH_COMPLETION_SCRIPT)
            result = subprocess.run(
                ["zsh", "-f", "-c", commands, "zsh", tmp_dir],
                capture_output=True,
                text=True,
                check=False,
            )
        self.assertEqual(result.stderr, "")
        return result.stdout

    @unittest.skipUnless(shutil.which("zsh"), "zsh is not installed")
    def test_zsh_eval_registers_the_completion(self) -> None:
        out = self.run_zsh(
            "autoload -Uz compinit; compinit -u -D; "
            'eval "$(<$1/_code-extensions)"; print -r -- "$_comps[code-extensions]"'
        )
        self.assertEqual(out.strip(), "_code_extensions")

    @unittest.skipUnless(shutil.which("zsh"), "zsh is not installed")
    def test_zsh_autoloaded_file_completes_on_every_call(self) -> None:
        out = self.run_zsh(
            "fpath=($1 $fpath); autoload -Uz _code-extensions; "
            "_arguments() { print completed }; "
            "compdef() { print registered }; "
            "repeat 3 _code-extensions"
        )
        self.assertEqual(out.split(), ["completed"] * 3)

    def test_powershell_counts_the_empty_word_after_a_space(self) -> None:
        script = ce.POWERSHELL_COMPLETION_SCRIPT
        self.assertIn("if (-not $wordToComplete) { $position++ }", script)
        self.assertNotIn("$commandElements.Count -eq", script)


if __name__ == "__main__":
    unittest.main()

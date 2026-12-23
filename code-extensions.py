#!/usr/bin/env python3
#
# Copyright (C) 2026 Phi-Long Do
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# This program is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program.  If not, see <https://www.gnu.org/licenses/>.

import argparse
import contextlib
import datetime
import hashlib
import http.client
import importlib.util
import itertools
import json
import math
import os
import platform
import queue
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import tomllib
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from functools import lru_cache, partial
from typing import IO, Any, NamedTuple, NotRequired, TextIO, TypedDict, cast, override

TomlScalar = str | int | float | bool
TomlValue = TomlScalar | list[str] | dict[str, object]


# The gallery sends far more than this; each schema names only the keys this
# tool reads. A key is required here when a reader indexes it directly, which
# is only ever a key that something upstream has already checked for.
class ExtensionFile(TypedDict):
    source: str
    assetType: NotRequired[str]


class ExtensionProperty(TypedDict, total=False):
    key: str
    value: str


class ExtensionVersion(TypedDict):
    version: str
    lastUpdated: NotRequired[str]
    targetPlatform: NotRequired[str | None]
    files: NotRequired[list[ExtensionFile]]
    properties: NotRequired[list[ExtensionProperty]]


class ExtensionPublisher(TypedDict, total=False):
    publisherName: str
    displayName: str | None


class ExtensionMetadata(TypedDict, total=False):
    extensionId: str
    extensionName: str
    displayName: str
    shortDescription: str
    publisher: ExtensionPublisher
    versions: list[ExtensionVersion]
    categories: list[str]


class UpdateInfo(TypedDict):
    id: str
    publisher: str
    name: str
    installed: str
    latest: str
    latest_release_date: str
    latest_platform: str
    latest_download_url: str | None
    eligible: str | None
    eligible_release_date: str
    eligible_platform: str
    eligible_download_url: str | None
    eligible_in: NotRequired[str | None]


class SearchResultItem(TypedDict):
    id: str
    publisher: str
    name: str
    displayName: str
    description: str
    latest: str
    eligible: str
    is_held_back: bool


# select/termios/tty are POSIX-only. Probe for them here instead of importing:
# the two places that need them import them at the point of use, so a platform
# without them reports "no usable terminal" rather than failing at startup.
HAS_TTY = all(
    importlib.util.find_spec(name) is not None for name in ("select", "termios", "tty")
)

# Upper bound on an expanded .vsix, so a hostile or misconfigured gallery cannot
# fill the disk (the largest extensions on the Marketplace are ~200MB).
MAX_VSIX_BYTES = 1024 * 1024 * 1024

# Every way a package download can fail: urllib's URLError/HTTPError and any
# failure writing the .vsix to disk (OSError), a truncated or otherwise
# malformed HTTP response (HTTPException), a corrupt compressed body
# (zlib.error), and the size cap above (ValueError).
DOWNLOAD_ERRORS = (OSError, http.client.HTTPException, zlib.error, ValueError)


# Seconds to wait, after Ctrl-C, for a running install to release the extensions
# directory.
INTERRUPT_LOCK_TIMEOUT = 1.0


class TruncatedDownloadError(http.client.HTTPException):
    """The connection closed before the whole package arrived.

    Not a ValueError: those count as permanent, and this one is worth a retry.
    """


class _DownloadCancelled(Exception):
    """Raised internally when a download is interrupted via cancel_event."""


# HTTP statuses that a retry with the same URL and credentials cannot fix. Other
# 4xx codes (408 Request Timeout, 425 Too Early, 429 Too Many Requests) are
# transient, so they are left out rather than every 4xx being listed as fatal.
PERMANENT_HTTP_ERRORS = frozenset((400, 401, 403, 404, 405, 406, 410, 411, 414, 451))


def _is_permanent_download_error(err: BaseException) -> bool:
    """Whether a download failure is permanent for the same URL/credentials."""
    if isinstance(err, urllib.error.HTTPError):
        return err.code in PERMANENT_HTTP_ERRORS
    return isinstance(err, ValueError)


ANSI_ESCAPE = re.compile(r"\x1b\[[0-9;]*[a-zA-Z]")

# C0 and C1 controls (ESC included), line separators, and the bidirectional
# overrides that reorder the text around them.
_UNSAFE_TEXT_CHARS = re.compile(
    r"[\x00-\x1f\x7f-\x9f\u2028\u2029\u202a-\u202e\u2066-\u2069]"
)


def strip_control_chars(value: object) -> object:
    """Make every string in a decoded JSON value safe to print on one line.

    Publishers choose their display names and descriptions, so an unfiltered
    one could move the cursor, clear the screen or fake this tool's output.
    Lists and dicts are cleaned in place: a response can be tens of megabytes,
    nearly all of it already safe.
    """
    if isinstance(value, str):
        if _UNSAFE_TEXT_CHARS.search(value) is None:
            return value
        return _UNSAFE_TEXT_CHARS.sub(
            lambda m: " " if m[0].isspace() else "", ANSI_ESCAPE.sub("", value)
        )
    items: Iterable[tuple[Any, object]]
    if isinstance(value, dict):
        items = value.items()
    elif isinstance(value, list):
        items = enumerate(value)
    else:
        return value
    for key, item in items:
        # No unsafe character is printable, and this is far cheaper than a call.
        if not (isinstance(item, str) and item.isprintable()):
            value[key] = strip_control_chars(item)
    return value


DEFAULT_SERVICE_URL = "https://marketplace.visualstudio.com/_apis/public/gallery"
OPEN_VSX_SERVICE_URL = "https://open-vsx.org/vscode/gallery"
OPEN_VSX_HOST = "open-vsx.org"
# Microsoft's gallery and the CDN hosts it serves packages from. An Open VSX
# token is meaningless to them, so it is never worth the risk of sending it.
MARKETPLACE_HOSTS = ("visualstudio.com", "vsassets.io")


def url_host(url: str) -> str:
    """Return the normalized hostname of a URL, or empty string on error."""
    try:
        return (urllib.parse.urlsplit(url).hostname or "").lower()
    except ValueError:
        return ""


def url_origin(url: str) -> tuple[str, str, int] | None:
    """Return a URL's (scheme, host, port), with the scheme's default port filled
    in, or None when it cannot be parsed."""
    try:
        parts = urllib.parse.urlsplit(url)
        scheme = parts.scheme.lower()
        port = parts.port or {"http": 80, "https": 443}.get(scheme, 0)
    except ValueError:
        return None
    return scheme, (parts.hostname or "").lower(), port


def error_text(error: object) -> str:
    """An error's message, made safe to print.

    A failed request's message quotes the server's own reason phrase.
    """
    return str(strip_control_chars(str(error)))


class _AuthStrippingRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Strip Authorization headers whenever a redirect leaves the original origin.

    urllib copies every header except Content-* onto the redirected request, so
    without this the access token would be handed to whatever CDN host the
    gallery redirects downloads to (*.vsassets.io, blob storage, GitHub, ...).
    """

    @override
    def redirect_request(
        self,
        req: urllib.request.Request,
        fp: IO[bytes],
        code: int,
        msg: str,
        headers: http.client.HTTPMessage,
        newurl: str,
    ) -> urllib.request.Request | None:
        new_req = super().redirect_request(req, fp, code, msg, headers, newurl)
        if new_req is None:
            return None
        # The scheme and port count too: a same-host redirect from https to
        # http would otherwise send the token in clear text.
        origin = url_origin(req.full_url)
        if origin is None or origin != url_origin(new_req.full_url):
            # Request.add_header() capitalizes header names.
            new_req.headers.pop("Authorization", None)
            new_req.unredirected_hdrs.pop("Authorization", None)
        return new_req


_url_opener = urllib.request.build_opener(_AuthStrippingRedirectHandler)


class _ColorsMeta(type):
    """Resolve public color codes through the class's `_enabled` flag."""

    def __getattribute__(cls, name: str) -> object:
        value = super().__getattribute__(name)
        if (
            not name.startswith("_")
            and isinstance(value, str)
            and not super().__getattribute__("_enabled")
        ):
            return ""
        return value


class Colors(metaclass=_ColorsMeta):
    # The codes below stay intact; whether they render is decided per access
    # by _enabled, so every reader agrees no matter when colors were
    # disabled - and disabling is reversible, which rewriting the attributes
    # was not.
    _enabled: bool = True
    BLUE: str = "\033[94m"
    CYAN: str = "\033[96m"
    GREEN: str = "\033[92m"
    YELLOW: str = "\033[93m"
    RED: str = "\033[91m"
    ENDC: str = "\033[0m"
    BOLD: str = "\033[1m"


def _disable_colors() -> None:
    Colors._enabled = False


def _enable_windows_vt() -> bool:
    """Enable ANSI escape processing on the Windows console. Returns success."""
    if sys.platform != "win32":
        return False
    try:
        import ctypes

        kernel32 = ctypes.windll.kernel32
        handle = kernel32.GetStdHandle(-11)  # STD_OUTPUT_HANDLE
        mode = ctypes.c_uint32()
        if not kernel32.GetConsoleMode(handle, ctypes.byref(mode)):
            return False
        ENABLE_VIRTUAL_TERMINAL_PROCESSING = 0x0004
        return bool(
            kernel32.SetConsoleMode(
                handle, mode.value | ENABLE_VIRTUAL_TERMINAL_PROCESSING
            )
        )
    # The console calls raise OSError when stdout is not attached to a real
    # console, and AttributeError if this ever runs on a build without windll.
    except (ImportError, AttributeError, OSError):
        return False


class _AnsiStrippingStream:
    """Write-through wrapper that removes escape sequences."""

    def __init__(self, stream: TextIO) -> None:
        self._stream: TextIO = stream

    def write(self, text: str) -> int:
        return self._stream.write(ANSI_ESCAPE.sub("", text))

    def writelines(self, lines: Iterable[str]) -> None:
        # Must not fall through to __getattr__, which would reach the wrapped
        # stream directly and let escape sequences past the filter.
        for line in lines:
            self.write(line)

    def __getattr__(self, name: str) -> object:
        return getattr(self._stream, name)


def enable_colors() -> None:
    if not sys.stdout.isatty():
        _disable_colors()
        return
    if os.name == "nt" and not _enable_windows_vt():
        # Legacy console without VT support would print raw escape codes.
        _disable_colors()
        return
    # Colors are decided by stdout, but warnings and errors go to stderr, which
    # may be redirected on its own (`cmd 2>log`). Strip the codes there.
    if not sys.stderr.isatty():
        sys.stderr = _AnsiStrippingStream(sys.stderr)


def get_local_target_platform() -> str:
    system = platform.system().lower()
    machine = platform.machine().lower()

    if system == "linux":
        if "arm" in machine or "aarch64" in machine:
            return "linux-arm64" if "64" in machine else "linux-armhf"
        # Native builds exist for no other architecture (riscv64, ppc64le...), and
        # the x64 one would be preferred to a universal build that does run there.
        return "linux-x64" if machine in ("x86_64", "amd64") else "universal"
    elif system == "darwin":
        return (
            "darwin-arm64"
            if ("arm" in machine or "aarch64" in machine)
            else "darwin-x64"
        )
    elif system == "windows":
        return (
            "win32-arm64" if ("arm" in machine or "aarch64" in machine) else "win32-x64"
        )
    return "universal"


def _comparable_version_parts(
    parts: Sequence[int | str],
) -> tuple[tuple[int, int | str], ...]:
    return tuple((0, x) if isinstance(x, int) else (1, str(x)) for x in parts)


@lru_cache(maxsize=4096)
def parse_version(
    v_str: str,
) -> tuple[tuple[tuple[int, int | str], ...], bool, tuple[tuple[int, int | str], ...]]:
    parts = v_str.split("-")
    main_parts = parts[0].split(".")

    parsed_ints: list[int | str] = []
    for p in main_parts:
        try:
            parsed_ints.append(int(p))
        except ValueError:
            digits = re.findall(r"\d+", p)
            if digits:
                parsed_ints.append(int("".join(digits)))
            else:
                parsed_ints.append(p)

    while len(parsed_ints) < 3:
        parsed_ints.append(0)

    is_release = len(parts) == 1

    prerelease_parts: tuple[int | str, ...] = ()
    if not is_release:
        raw_pre = parts[1].split(".")
        pre_parsed: list[int | str] = []
        for x in raw_pre:
            try:
                pre_parsed.append(int(x))
            except ValueError:
                pre_parsed.append(x)
        prerelease_parts = tuple(pre_parsed)

    return (
        _comparable_version_parts(parsed_ints),
        is_release,
        _comparable_version_parts(prerelease_parts),
    )


def split_command(command: str) -> list[str]:
    """Split a user-written command line into arguments.

    A string that is itself an existing file is one argument, so a path with
    spaces needs no quotes. On Windows the backslash is a path separator, not an
    escape character. Raises ValueError on an unbalanced quote.
    """
    whole = os.path.expanduser(command.strip())
    if os.path.isfile(whole):
        return [whole]
    if os.name != "nt":
        return shlex.split(command)
    lexer = shlex.shlex(command, posix=True)
    lexer.whitespace_split = True
    lexer.commenters = ""
    lexer.escape = ""
    return list(lexer)


def parse_code_binary(code_binary: object) -> list[str]:
    if isinstance(code_binary, (list, tuple)):
        tokens = [str(x) for x in code_binary]
    elif isinstance(code_binary, str):
        try:
            tokens = split_command(code_binary)
        except ValueError:
            # Unbalanced quote: fall back to the raw string as a single token.
            tokens = [code_binary]
    elif code_binary:
        tokens = [str(code_binary)]
    else:
        tokens = ["code"]

    if not tokens:
        tokens = ["code"]

    executable = os.path.expanduser(tokens[0])
    resolved_exec = shutil.which(executable) or executable
    return [resolved_exec, *tokens[1:]]


def _assert_safe_for_cmd_shell(args: Sequence[str]) -> None:
    """Refuse tokens that could escape the quoting of a `cmd /c` command line.

    Launching a .cmd/.bat needs cmd.exe, and CPython hands it
    `cmd /c "<list2cmdline(args)>"`. Inside that one pair of quotes cmd treats
    & | < > ^ ( ) as literals, but two things stay live: an embedded '"',
    which list2cmdline doubles into a close-and-reopen pair that leaves the
    metacharacters in between exposed to cmd itself, and %VAR%, which cmd
    expands whether quoted or not. Neither character belongs in any value this
    path builds itself - the configured binary, extension ids, sanitized .vsix
    filenames - so they are refused outright rather than re-escaped. A
    --download-dir may legitimately contain '%', so the error names the
    offending argument rather than leaving the caller to guess.
    """
    unsafe = [str(arg) for arg in args if re.search(r'["%]', str(arg))]
    if unsafe:
        raise OSError(
            "cannot safely run via cmd.exe; these arguments contain quote or "
            f"percent characters: {', '.join(unsafe)}"
        )


# Exit statuses of a child killed by Ctrl-C: -SIGINT when Python sees the signal
# itself, 130 from a shell wrapper such as /usr/bin/code, and Windows'
# STATUS_CONTROL_C_EXIT (0xC000013A) as an unsigned or signed 32-bit value.
INTERRUPT_EXIT_CODES = frozenset(
    (-int(signal.SIGINT), 130, 0xC000013A, 0xC000013A - (1 << 32))
)


def is_interrupted_exit(err: subprocess.CalledProcessError) -> bool:
    """Whether a `code` child exited because the user pressed Ctrl-C."""
    return err.returncode in INTERRUPT_EXIT_CODES


def run_code_cmd(
    args: Sequence[str], retries: int = 3, delay: float = 1.0
) -> subprocess.CompletedProcess[str]:
    # On Windows the `code` CLI is a batch script (code.cmd); CreateProcess
    # cannot launch .cmd/.bat directly, so route those through the shell, which
    # CPython wraps as `cmd /c "<quoted args>"`.
    #
    # The CLI can also fail sporadically and succeed on retry (a lock held by
    # another instance, first-launch setup), so keep retrying - but back off
    # exponentially: a fast first retry catches the common flake, and a
    # genuinely broken binary is not hammered at a fixed interval.
    use_shell = os.name == "nt" and str(args[0]).lower().endswith((".cmd", ".bat"))
    if use_shell:
        _assert_safe_for_cmd_shell(args)
    for attempt in range(retries + 1):
        try:
            return subprocess.run(
                args, capture_output=True, text=True, check=True, shell=use_shell
            )
        except subprocess.CalledProcessError as e:
            # An interrupted child (Ctrl-C) must not be relaunched. Other
            # signal deaths (a segfault, the OOM killer) are exactly the
            # sporadic failures the retries are for, so only these count.
            if is_interrupted_exit(e):
                raise
            if attempt < retries:
                wait = delay * (2**attempt)
                cmd_str = " ".join(args)
                console_print(
                    f"{Colors.YELLOW}Warning: Command '{cmd_str}' failed with exit code {e.returncode}. Retrying in {wait:g}s... (attempt {attempt + 1}/{retries}){Colors.ENDC}",
                    file=sys.stderr,
                )
                time.sleep(wait)
                continue
            raise
    # Only reachable if a caller asks for a negative number of retries, which
    # would otherwise silently run the command zero times.
    raise ValueError(f"retries must not be negative, got {retries}")


def query_installed_extensions(
    code_binary: str | Sequence[str] = "code",
) -> tuple[dict[str, str], str | None]:
    """Return (mapping of extension id to version, error message or None).

    An empty mapping is ambiguous - no extensions installed, or no usable 'code'
    binary - so callers that need to tell those apart get the error text too.
    """
    binary_cmd = parse_code_binary(code_binary)
    full_cmd = [*binary_cmd, "--list-extensions", "--show-versions"]
    try:
        result = run_code_cmd(full_cmd)
        output = result.stdout
    # A missing or unexecutable binary raises OSError; a non-zero exit raises
    # CalledProcessError, which SubprocessError covers.
    except (OSError, subprocess.SubprocessError) as e:
        return {}, f"Error running '{' '.join(full_cmd)}': {e}"

    extensions: dict[str, str] = {}
    for line in output.strip().splitlines():
        line = line.strip()
        if not line or "@" not in line:
            continue
        ext_id, version = line.rsplit("@", 1)
        extensions[ext_id.lower()] = version

    return extensions, None


def get_installed_extensions(
    code_binary: str | Sequence[str] = "code", ignore_errors: bool = False
) -> dict[str, str]:
    extensions, error = query_installed_extensions(code_binary)
    if error and not ignore_errors:
        console_print(f"{Colors.RED}{error}{Colors.ENDC}", file=sys.stderr)
        sys.exit(1)
    return extensions


class ExtensionIdentity(NamedTuple):
    publisher: str
    name: str
    full_id: str
    publisher_display: str


def extension_identity(ext: object) -> ExtensionIdentity:
    """Pull the identity out of a gallery entry, tolerating a broken payload.

    Every command keys its own bookkeeping off `full_id`, so all of them read
    the identity through here: a malformed entry yields empty strings instead of
    raising, which the callers then skip, rather than one bad record in a batch
    taking out the whole command.
    """
    if not isinstance(ext, dict):
        return ExtensionIdentity("", "", ".", "")
    pub = ext.get("publisher")
    if not isinstance(pub, dict):
        pub = {}
    publisher = str(pub.get("publisherName") or "")
    name = str(ext.get("extensionName") or "")
    return ExtensionIdentity(
        publisher,
        name,
        f"{publisher}.{name}".lower(),
        str(pub.get("displayName") or publisher),
    )


def version_property(version_obj: object, key: str) -> str | None:
    """Read one property off a gallery version, or None if it is not usable.

    Both the version and its properties are gallery-supplied, so anything that
    is not the documented list-of-{key,value} shape counts as "not set" rather
    than an error - which is also what lets callers pass a version they have not
    checked, or none at all.
    """
    if not isinstance(version_obj, dict):
        return None
    properties = version_obj.get("properties") or []
    if not isinstance(properties, list):
        return None
    for p in properties:
        if isinstance(p, dict) and p.get("key") == key:
            value = p.get("value")
            return value if isinstance(value, str) else None
    return None


def is_prerelease(version_obj: object) -> bool:
    return (
        version_property(version_obj, "Microsoft.VisualStudio.Code.PreRelease")
        == "true"
    )


def get_vscode_version(code_binary: str | Sequence[str] = "code") -> str | None:
    binary_cmd = parse_code_binary(code_binary)
    full_cmd = [*binary_cmd, "--version"]
    try:
        result = run_code_cmd(full_cmd)
    except (OSError, subprocess.SubprocessError):
        # The caller treats an unknown version as 'skip the engine check'.
        return None
    lines = result.stdout.strip().splitlines()
    return lines[0].strip() if lines else None


def semver_parts(v_str: str) -> tuple[int, int, int]:
    cleaned = re.sub(r"^[^0-9]+", "", v_str)
    main_part = cleaned.split("-")[0]
    parts = main_part.split(".")
    try:
        major = int(parts[0]) if len(parts) > 0 else 0
        minor = int(parts[1]) if len(parts) > 1 else 0
        patch = int(parts[2]) if len(parts) > 2 else 0
        return major, minor, patch
    except ValueError:
        return 0, 0, 0


def expand_x_range(version_str: str) -> tuple[str, str | None] | None:
    """Expand a wildcard range into [lower, upper) bounds.

    '1.80.x' -> ('1.80.0', '1.81.0'), '1.x' -> ('1.0.0', '2.0.0'),
    'x' -> ('0.0.0', None) meaning unbounded. Returns None when the version
    carries no wildcard, or when it is too odd to interpret.
    """
    core = version_str.split("-", 1)[0].split("+", 1)[0].strip()
    if not core:
        return None
    components = [c.strip() for c in core.split(".")]
    fixed: list[str] = []
    for component in components:
        if component in ("x", "X", "*"):
            break
        fixed.append(component)
    if len(fixed) == len(components):
        return None
    try:
        numbers = [int(c) for c in fixed]
    except ValueError:
        return None
    if not numbers:
        return ("0.0.0", None)
    if len(numbers) == 1:
        return (f"{numbers[0]}.0.0", f"{numbers[0] + 1}.0.0")
    if len(numbers) == 2:
        return (f"{numbers[0]}.{numbers[1]}.0", f"{numbers[0]}.{numbers[1] + 1}.0")
    return None


@lru_cache(maxsize=4096)
def is_engine_compatible(
    vscode_version_str: str | None, engine_constraint: str | None
) -> bool:
    if not vscode_version_str or not engine_constraint:
        return True
    # VS Code reports Insiders and other pre-release builds as e.g.
    # '1.86.0-insider'. Semver ranks that below the 1.86.0 release, so every
    # extension requiring ^1.86.0 would look incompatible. VS Code itself treats
    # such a build as satisfying the corresponding release constraint.
    vscode_version_str = vscode_version_str.split("-", 1)[0]
    constraint_str = engine_constraint.strip()
    # An operator may be spaced from its version ('>= 1.80.0'). Fold it onto
    # the version so the whitespace split below cannot tear the comparator off
    # and evaluate it as its own token.
    constraint_str = re.sub(r"([><=~^]+)\s+", r"\1", constraint_str)
    if constraint_str == "*" or constraint_str == "":
        return True
    if "||" in constraint_str:
        return any(
            is_engine_compatible(vscode_version_str, g)
            for g in constraint_str.split("||")
        )
    parts = [p.strip() for p in re.split(r"\s+", constraint_str) if p.strip()]
    # Hyphen range: 'A - B' means >=A <=B. Only the spaced spelling is treated as
    # a range, since 'A-B' unspaced is a pre-release version.
    if len(parts) == 3 and parts[1] == "-":
        return is_engine_compatible(
            vscode_version_str, f">={parts[0]}"
        ) and is_engine_compatible(vscode_version_str, f"<={parts[2]}")
    if len(parts) > 1:
        return all(is_engine_compatible(vscode_version_str, p) for p in parts)
    single_constraint = parts[0]
    match = re.match(r"^([>=<~^]+)?(.*)$", single_constraint)
    if not match:
        return True
    op, version_str = match.groups()

    # Wildcard ranges ('1.80.x', '1.*'). Without this the wildcard component
    # parses as a string that sorts above every integer, which inverts the
    # comparison: '1.80.x' rejected 1.80.0 and accepted 1.81.0.
    x_range = expand_x_range(version_str)
    # A bare partial version ('1', '1.26') is an x-range under npm semantics:
    # '1.26' means '>=1.26.0 <1.27.0' and '1' means '>=1.0.0 <2.0.0'. A partial
    # with an operator is zero-filled instead ('>=1.26' is '>=1.26.0'), which
    # parse_version already does, so only the bare form needs expanding - and
    # only when it carries no pre-release or build, which would make it a
    # specific version rather than a range.
    if x_range is None and not op:
        core = version_str.split("-", 1)[0].split("+", 1)[0]
        parts = core.split(".")
        if (
            version_str == core
            and len(parts) in (1, 2)
            and all(p.isdigit() for p in parts)
        ):
            if len(parts) == 1:
                x_range = (f"{parts[0]}.0.0", f"{int(parts[0]) + 1}.0.0")
            else:
                x_range = (
                    f"{parts[0]}.{parts[1]}.0",
                    f"{parts[0]}.{int(parts[1]) + 1}.0",
                )
    if x_range is not None:
        lower, upper = x_range
        if upper is None:
            # A wildcard with nothing fixed in front of it ('x', '*') bounds
            # nothing, whichever comparator precedes it. Semver reads '>x' and
            # '<x' as matching no version at all, but an engine spelled that way
            # is a typo, and discarding every version is the worse guess.
            return True
        if op == "^":
            # A caret widens the wildcard's ceiling to the next major, so
            # '^1.80.x' means '>=1.80.0 <2.0.0' rather than the '<1.81.0' the
            # wildcard alone would give. Below 1.0.0 the caret pins the leading
            # non-zero component, which is the bound the wildcard already
            # carries ('^0.80.x' stays '<0.81.0').
            major = semver_parts(lower)[0]
            if major > 0:
                upper = f"{major + 1}.0.0"
        if op in (None, "", "=", "==", "^", "~"):
            return is_engine_compatible(
                vscode_version_str, f">={lower}"
            ) and is_engine_compatible(vscode_version_str, f"<{upper}")
        # An explicit comparator applies to the range as a whole, so it collapses
        # onto whichever bound it faces: '>=1.80.x' and '<1.80.x' clamp at
        # 1.80.0, while '<=1.80.x' and '>1.80.x' take in the entire 1.80 line.
        if op == "<=":
            return is_engine_compatible(vscode_version_str, f"<{upper}")
        if op == ">":
            return is_engine_compatible(vscode_version_str, f">={upper}")
        version_str = lower

    # A wildcard expand_x_range did not handle (e.g. '1.2.3.x'): parse_version
    # would rank 'x' above every integer and invert the comparison, so apply
    # the fail-open policy for unparseable constraints instead. Only the core
    # version counts: '1.2.3-alpha.x' is a pre-release identifier, not a
    # wildcard, and must fall through to the normal comparison.
    wildcard_core = version_str.split("-", 1)[0].split("+", 1)[0]
    if any(part in ("x", "X", "*") for part in wildcard_core.split(".")):
        return True
    if not op:
        # A bare version ('1.86.0') means exactly that version under semver and
        # npm semantics, not a lower bound, so map it onto the '=' handling.
        op = "="
    parsed_vscode = parse_version(vscode_version_str)
    parsed_constraint = parse_version(version_str)
    if op in ("=", "=="):
        return parsed_vscode[0] == parsed_constraint[0]
    if op == ">=":
        return parsed_vscode >= parsed_constraint
    elif op == ">":
        return parsed_vscode > parsed_constraint
    elif op == "<=":
        return parsed_vscode <= parsed_constraint
    elif op == "<":
        return parsed_vscode < parsed_constraint
    elif op == "~":
        if parsed_vscode < parsed_constraint:
            return False
        major, minor, patch = semver_parts(version_str)
        next_minor_ver = f"{major}.{minor + 1}.0"
        return parsed_vscode < parse_version(next_minor_ver)
    elif op == "^":
        if parsed_vscode < parsed_constraint:
            return False
        major, minor, patch = semver_parts(version_str)
        if major > 0:
            return parsed_vscode < parse_version(f"{major + 1}.0.0")
        elif minor > 0:
            return parsed_vscode < parse_version(f"0.{minor + 1}.0")
        else:
            return parsed_vscode < parse_version(f"0.0.{patch + 1}")
    return True


def filter_versions(
    versions: Sequence[ExtensionVersion],
    target_platform: str,
    vscode_version: str | None = None,
    include_prerelease: bool = False,
    skip_versions: Sequence[str] = (),
    required_version: str | None = None,
    newer_than: str | None = None,
) -> list[ExtensionVersion]:
    """Select the gallery versions installable on this host, newest first.

    Shared by install, update, search and info so they cannot drift apart on
    which versions they consider. `required_version` pins an exact version,
    `newer_than` drops every version at or below an installed one.

    Candidates are ordered before being filtered, which is what makes stopping at
    the first version below `newer_than` correct: it holds whatever order the
    gallery used, and --service-url accepts any gallery. Both public galleries do
    order by version descending rather than by publication date -- a maintenance
    release for an older line sits at its numeric position, not first -- but
    nothing here depends on that. Sorting up front is not a cost either: it runs
    the version parser in one pass instead of an interpreted loop, and the early
    stop then skips the rest entirely.

    A version can be published both for this platform and as a universal
    fallback, which may lack the native binaries. Only the exact build is kept
    then, so a caller cannot end up with the fallback whichever one it picks.
    """
    if not isinstance(versions, Sequence):
        return []
    platform = target_platform.lower()
    # isinstance, not just a truthy 'version': this is the one gate every
    # version object passes through, so entries the gallery sent in some other
    # shape are dropped here instead of raising in each reader downstream.
    ordered = sorted(
        (v for v in versions if isinstance(v, dict) and v.get("version")),
        key=lambda v: parse_version(v["version"]),
        reverse=True,
    )
    parsed_floor = parse_version(newer_than) if newer_than else None

    selected: list[tuple[str, ExtensionVersion]] = []
    for ver_obj in ordered:
        version_str = ver_obj["version"]
        if parsed_floor is not None and parse_version(version_str) <= parsed_floor:
            break
        if required_version is not None and version_str != required_version:
            continue
        if version_str in skip_versions:
            continue
        if not include_prerelease and is_prerelease(ver_obj):
            continue
        if vscode_version:
            engine_constraint = get_engine_constraint(ver_obj)
            if engine_constraint and not is_engine_compatible(
                vscode_version, engine_constraint
            ):
                continue
        ver_platform = ver_obj.get("targetPlatform")
        build = "universal" if ver_platform is None else str(ver_platform).lower()
        if build in ("universal", platform):
            selected.append((build, ver_obj))

    exact = {v["version"] for build, v in selected if build == platform}
    return [
        v for build, v in selected if build == platform or v["version"] not in exact
    ]


def release_date(ver_obj: ExtensionVersion | None) -> str:
    """The YYYY-MM-DD a version was published, or '' when the gallery omits it."""
    if ver_obj is None:
        return ""
    return str(ver_obj.get("lastUpdated") or "")[:10]


def get_engine_constraint(version_obj: object) -> str | None:
    return version_property(version_obj, "Microsoft.VisualStudio.Code.Engine")


def parse_age_threshold(age_str: object) -> datetime.timedelta:
    """Parse an age such as '24h'; raises ValueError on anything else.

    A blank string is invalid rather than zero: it is what an unset variable in
    a script expands to, and must not silently turn the release-age gate off.
    """
    if age_str is None:
        return datetime.timedelta(0)
    age_str_clean = str(age_str).lower().strip()
    if not age_str_clean:
        raise ValueError("Empty age. Use '0' to disable the age requirement.")
    if age_str_clean in ("0", "0h", "0d", "0m"):
        return datetime.timedelta(0)

    match = re.match(r"^(\d+)([hdm])$", age_str_clean)
    if not match:
        raise ValueError(
            f"Invalid age format: '{age_str_clean}'. Expected format like '24h', '1d', '30m'."
        )
    value, unit = match.groups()
    val_int = int(value)
    try:
        if unit == "h":
            return datetime.timedelta(hours=val_int)
        elif unit == "d":
            return datetime.timedelta(days=val_int)
        return datetime.timedelta(minutes=val_int)
    except OverflowError:
        raise ValueError(f"Age '{age_str_clean}' is too large.") from None


def release_wait_remaining(
    ver_obj: ExtensionVersion,
    min_age: datetime.timedelta | None,
    *,
    now: datetime.datetime | None = None,
) -> datetime.timedelta | None:
    """Return how much longer the version must wait to pass min_age, or None if eligible.

    A version with no min_age, no lastUpdated, or an unparseable timestamp is
    treated as eligible (None); only a version that is verifiably too recent
    returns a positive timedelta.
    """
    if not min_age or min_age <= datetime.timedelta(0):
        return None
    last_updated = ver_obj.get("lastUpdated")
    if not last_updated:
        return None
    try:
        cleaned_ts = (
            last_updated[:-1] + "+00:00" if last_updated.endswith("Z") else last_updated
        )
        release_dt = datetime.datetime.fromisoformat(cleaned_ts)
        ref_now = now if now is not None else datetime.datetime.now(datetime.UTC)
        remaining = min_age - (ref_now - release_dt)
        return remaining if remaining > datetime.timedelta(0) else None
    # An unparsable timestamp (ValueError), a non-string one (AttributeError,
    # TypeError), or a naive one compared against an aware now (TypeError) all
    # mean the age is unknown, which the gate treats as old enough.
    except (AttributeError, TypeError, ValueError):
        return None


def released_long_enough(
    ver_obj: ExtensionVersion,
    min_age: datetime.timedelta | None,
) -> bool:
    """Return True if the version passes the minimum-release-age gate.

    A version with no min_age, no lastUpdated, or an unparseable timestamp is
    treated as eligible (True); only a version that is verifiably too recent
    returns False.
    """
    return release_wait_remaining(ver_obj, min_age) is None


def next_eligible_wait(
    versions: Sequence[ExtensionVersion],
    min_age: datetime.timedelta | None,
    *,
    now: datetime.datetime | None = None,
) -> datetime.timedelta | None:
    """Shortest remaining wait across held-back versions, or None if unknown."""
    ref_now = now if now is not None else datetime.datetime.now(datetime.UTC)
    waits = [
        wait
        for ver_obj in versions
        if (wait := release_wait_remaining(ver_obj, min_age, now=ref_now)) is not None
    ]
    return min(waits) if waits else None


def format_wait_duration(wait: datetime.timedelta) -> str:
    """Format a positive wait duration concisely so 'in <dur>' fits 12 columns."""
    total_seconds = wait.total_seconds()
    if total_seconds < 60:
        return "<1m"
    total_minutes = math.ceil(total_seconds / 60)
    if total_minutes < 60:
        return f"{total_minutes}m"
    if total_minutes < 24 * 60:
        hours, minutes = divmod(total_minutes, 60)
        return f"{hours}h {minutes}m" if minutes else f"{hours}h"
    total_hours = math.ceil(total_seconds / 3600)
    days, hours = divmod(total_hours, 24)
    return f"{days}d {hours}h" if hours else f"{days}d"


def format_held_back(wait: datetime.timedelta | None) -> str:
    """Label for a held-back cell when no eligible version exists yet."""
    return f"in {format_wait_duration(wait)}" if wait is not None else "held back"


CACHE_FILE_PREFIX = "vscode_ext_cache_"


def first_eligible_version(
    versions: Sequence[ExtensionVersion],
    min_age: datetime.timedelta | None,
) -> ExtensionVersion | None:
    """Newest version that satisfies the minimum-release-age gate, if any."""
    for ver_obj in versions:
        if released_long_enough(ver_obj, min_age):
            return ver_obj
    return None


def get_cache_dir() -> str | None:
    """Return the private cache directory, or None if it cannot be secured.

    Falling back to the shared temp directory would put cache files under
    world-writable, fully predictable paths, letting a local attacker pre-create
    one and dictate which download URL the tool trusts. Losing the cache is the
    lesser evil.
    """
    base = os.environ.get("XDG_CACHE_HOME") or os.path.expanduser("~/.cache")
    cache_dir = os.path.join(base, "code-extensions")
    try:
        os.makedirs(cache_dir, mode=0o700, exist_ok=True)
    except OSError:
        return None
    # makedirs ignores mode for an existing directory.
    restrict_to_owner(cache_dir, 0o700)
    return cache_dir


def is_cache_file(filename: str) -> bool:
    # .tmp covers a partial write left behind by a killed process; the reader
    # only ever opens the final name, so collecting them is safe.
    return filename.startswith(CACHE_FILE_PREFIX) and filename.endswith(
        (".json", ".tmp")
    )


def is_cache_temp_file(filename: str) -> bool:
    """Whether the name is a cache entry mid-write rather than a finished one.

    A .tmp still belonging to a live process must not be removed: its os.replace
    would then fail and that run would lose the entry it just fetched.
    """
    return is_cache_file(filename) and filename.endswith(".tmp")


def write_cache_atomically(cache_file: str, payload: object) -> None:
    """Write a cache entry via a temporary file and a rename.

    Writing in place leaves a half-written entry behind if the process is
    interrupted, or if two runs cache the same query at once. A reader recovers
    from that by refetching, but it also wastes the entry for a full hour.
    """
    tmp_path = f"{cache_file}.{os.getpid()}.{threading.get_ident()}.tmp"
    replaced = False
    try:
        with open(tmp_path, "w", encoding="utf-8") as f:
            # Not json.dump: only dumps uses the C encoder, several times faster.
            f.write(json.dumps(payload))
        os.replace(tmp_path, cache_file)
        replaced = True
    except OSError:
        pass
    finally:
        if not replaced:
            with contextlib.suppress(OSError):
                os.remove(tmp_path)


def cleanup_stale_cache() -> None:
    cache_dir = get_cache_dir()
    if not cache_dir:
        return
    try:
        now = time.time()
        for filename in os.listdir(cache_dir):
            if is_cache_file(filename):
                filepath = os.path.join(cache_dir, filename)
                try:
                    if now - os.path.getmtime(filepath) > 3600:
                        os.remove(filepath)
                except OSError:
                    pass
    except OSError:
        pass


_TOML_ESCAPES = {
    '"': '"',
    "\\": "\\",
    "/": "/",
    "b": "\b",
    "f": "\f",
    "n": "\n",
    "r": "\r",
    "t": "\t",
}


def unescape_toml_basic(text: str) -> str:
    out = []
    i = 0
    while i < len(text):
        char = text[i]
        if char != "\\" or i + 1 >= len(text):
            out.append(char)
            i += 1
            continue
        following = text[i + 1]
        if following in _TOML_ESCAPES:
            out.append(_TOML_ESCAPES[following])
            i += 2
        elif following in ("u", "U"):
            width = 4 if following == "u" else 8
            digits = text[i + 2 : i + 2 + width]
            # A short slice means the escape was truncated by the end of the
            # string; without the length check '\u12' would decode as '\x12'
            # instead of being kept as written. Lone surrogates are not
            # characters either, and would fail later on encode.
            code_point = None
            if len(digits) == width:
                try:
                    code_point = int(digits, 16)
                except ValueError:
                    code_point = None
            if code_point is None or 0xD800 <= code_point <= 0xDFFF:
                out.append(char)
                i += 1
            else:
                out.append(chr(code_point))
                i += 2 + width
        else:
            out.append(char)
            i += 1
    return "".join(out)


def unquote_toml_value(text: str) -> str:
    """Strip one layer of TOML quoting, honouring escapes in basic strings.

    Basic ("...") strings process escapes; literal ('...') strings do not.
    """
    text = text.strip()
    if len(text) >= 2 and text[0] == text[-1]:
        if text[0] == '"':
            return unescape_toml_basic(text[1:-1])
        if text[0] == "'":
            return text[1:-1]
    return text


def split_comment(line: str) -> tuple[str, str]:
    """Split a line into its code and its trailing '#' comment.

    A '#' inside a quoted value is part of the value, not a comment.
    """
    in_quote = None
    escaped = False
    for i, char in enumerate(line):
        if escaped:
            escaped = False
            continue
        # Only basic ("...") strings process escapes; inside a literal string a
        # backslash is just a backslash.
        if char == "\\" and in_quote != "'":
            escaped = True
            continue
        if char in ('"', "'"):
            if in_quote == char:
                in_quote = None
            elif in_quote is None:
                in_quote = char
        elif char == "#" and in_quote is None:
            return line[:i], line[i:]
    return line, ""


def strip_comment(line: str) -> str:
    return split_comment(line)[0].strip()


GLOBAL_CONFIG_SCHEMA = [
    (
        "min_release_age",
        str,
        "Minimum release age threshold (e.g. '24h', '3d', '0')",
        "24h",
    ),
    (
        "code_binary",
        str,
        "VS Code executable path or command (e.g. 'code', 'codium')",
        "code",
    ),
    (
        "include_prerelease",
        bool,
        "Allow pre-release versions by default (true/false)",
        "false",
    ),
    (
        "no_code_version_check",
        bool,
        "Disable engine version check (true/false)",
        "false",
    ),
    (
        "download_dir",
        str,
        "Custom directory path for downloaded .vsix files",
        "package cache",
    ),
    (
        "vsix_cache_max_age",
        str,
        "How long an unused downloaded .vsix is kept for reuse (e.g. '7d', '0' to disable)",
        "7d",
    ),
    ("open_vsx", bool, "Use Open VSX registry by default (true/false)", "false"),
    (
        "open_vsx_token",
        str,
        "Personal access token for Open VSX Registry authentication",
        "none",
    ),
    (
        "service_url",
        str,
        "Custom Extension Gallery API endpoint URL",
        "Marketplace API",
    ),
    ("yes", bool, "Non-interactive mode by default (true/false)", "false"),
    (
        "extensions_dir",
        str,
        "VS Code extensions directory whose extensions.json records auto-update state",
        "auto-detected",
    ),
]

EXT_CONFIG_SCHEMA = [
    (
        "min_release_age",
        str,
        "Per-extension minimum release age override (e.g. '6h', '0')",
    ),
    ("ignore", bool, "Exclude extension from automatic updates (true/false)"),
    (
        "include_prerelease",
        bool,
        "Allow pre-release versions for this extension (true/false)",
    ),
    ("skip_versions", list, "List of version strings to skip (e.g. ['1.2.3'])"),
]

INSTALLATION_CONFIG_SCHEMA = [
    (
        "code_binary",
        str,
        "VS Code executable path or command for this installation (default: installation name)",
    ),
    (
        "open_vsx",
        bool,
        "Use Open VSX registry for this installation (true/false)",
    ),
    (
        "service_url",
        str,
        "Custom Extension Gallery API endpoint URL for this installation",
    ),
    (
        "open_vsx_token",
        str,
        "Personal access token for Open VSX Registry authentication",
    ),
    (
        "min_release_age",
        str,
        "Minimum release age threshold override (e.g. '24h', '3d', '0')",
    ),
    (
        "include_prerelease",
        bool,
        "Allow pre-release versions for this installation (true/false)",
    ),
    (
        "no_code_version_check",
        bool,
        "Disable engine version check for this installation (true/false)",
    ),
    (
        "extensions_dir",
        str,
        "Extensions directory whose extensions.json records auto-update state",
    ),
]

CONFIG_OPTION_TYPES = {entry[0]: entry[1] for entry in GLOBAL_CONFIG_SCHEMA}
EXT_OPTION_TYPES = {entry[0]: entry[1] for entry in EXT_CONFIG_SCHEMA}
EXT_OPTION_KEYS = frozenset(EXT_OPTION_TYPES)
INSTALLATION_OPTION_TYPES = {entry[0]: entry[1] for entry in INSTALLATION_CONFIG_SCHEMA}
INSTALLATION_OPTION_KEYS = frozenset(INSTALLATION_OPTION_TYPES)


def coerce_config_value(val: object, expected_type: type) -> TomlValue:
    if expected_type is bool:
        if isinstance(val, bool):
            return val
        if isinstance(val, str) and val.strip().lower() in ("true", "false"):
            return val.strip().lower() == "true"
        raise ValueError(f"expected true or false, got {val!r}")
    if expected_type is list:
        if isinstance(val, bool):
            raise ValueError(f"expected a list of values, got {val!r}")
        if isinstance(val, list):
            return [str(v) for v in val]
        if isinstance(val, str):
            # Also accept the bracketed, quoted form the help text shows.
            text = val.strip()
            if text.startswith("[") and text.endswith("]"):
                text = text[1:-1]
            items = [
                item for p in re.split(r"[,\s]+", text) if (item := p.strip("'\""))
            ]
            if not items:
                raise ValueError("expected a list of values, got an empty value")
            return items
        return [str(val)]
    if isinstance(val, str):
        # An empty string is never a usable setting: as a download-dir it means
        # the working directory, as a code-binary or service-url it means
        # nothing at all. Refuse it here rather than acting on it later.
        if not val.strip():
            raise ValueError("expected a value, got an empty string")
        return val
    if isinstance(val, (int, float)) and not isinstance(val, bool):
        return str(val)
    raise ValueError(f"expected a string, got {val!r}")


def coerce_config_option(norm_key: str, val: object, expected_type: type) -> TomlValue:
    """coerce_config_value, plus the format of options that hold an age."""
    coerced = coerce_config_value(val, expected_type)
    if norm_key in ("min_release_age", "vsix_cache_max_age"):
        parse_age_threshold(coerced)
    return coerced


def validate_config_value(
    display_key: str, norm_key: str, val: object, expected_type: type
) -> TomlValue:
    """Coerce a value being written to the config, refusing to store junk.

    An unusable value used to be accepted here and only rejected on load, which
    left every later command either warning or exiting until the file was fixed
    by hand.
    """
    try:
        return coerce_config_option(norm_key, val, expected_type)
    except ValueError as e:
        print(
            f"{Colors.RED}Error: Invalid value for '{display_key}': {str(e).rstrip('.')}.{Colors.ENDC}",
            file=sys.stderr,
        )
        sys.exit(1)


def effective_ext_options(
    ext_cfg: Mapping[str, object] | None,
    include_prerelease: bool,
    min_release_age: datetime.timedelta | None,
    min_release_age_str: str | None = None,
    cli_include_prerelease_override: bool = False,
    cli_min_release_age_override: bool = False,
) -> tuple[bool, datetime.timedelta, str]:
    """Merge a per-extension rule with the already-resolved global settings.

    Precedence is the same for every command: an explicitly passed CLI flag wins
    over a per-extension rule, which in turn wins over the global setting. An
    unparsable per-extension age leaves the global one in place; load_config has
    already warned about it.
    """
    ext_cfg = ext_cfg or {}
    eff_include_prerelease = include_prerelease
    if not cli_include_prerelease_override and "include_prerelease" in ext_cfg:
        eff_include_prerelease = bool(ext_cfg["include_prerelease"])

    eff_min_age = min_release_age or datetime.timedelta(0)
    eff_min_age_str = min_release_age_str or "0"
    if not cli_min_release_age_override and "min_release_age" in ext_cfg:
        with contextlib.suppress(ValueError):
            eff_min_age = parse_age_threshold(ext_cfg["min_release_age"])
            eff_min_age_str = str(ext_cfg["min_release_age"])

    return eff_include_prerelease, eff_min_age, eff_min_age_str


def resolve_min_release_age(
    args_val: object | None, config: Mapping[str, object]
) -> tuple[datetime.timedelta, str]:
    """Return (timedelta, source string) for the min-release-age setting."""
    age_str = str(resolve_option(args_val, config, "min_release_age", "24h"))
    try:
        return parse_age_threshold(age_str), age_str
    except ValueError as e:
        console_print(f"{Colors.RED}Error: {e}{Colors.ENDC}", file=sys.stderr)
        sys.exit(1)


def parse_toml_text(text: str) -> dict[str, object]:
    """Parse TOML text, raising a ValueError on invalid input.

    tomllib ships with every supported Python, so no fallback is needed. Kept as a
    single indirection so tests can substitute the parser.
    """
    return tomllib.loads(text)


def load_config() -> dict[str, object]:
    config_path = get_default_config_path()
    config: dict[str, object] = {"extensions": {}, "installations": {}}
    if not os.path.exists(config_path):
        return config

    try:
        with open(config_path, encoding="utf-8") as f:
            parsed = parse_toml_text(f.read())
    # ValueError covers tomllib's decode errors (TOMLDecodeError derives
    # from it) and UnicodeDecodeError.
    except (OSError, ValueError) as e:
        print(
            f"{Colors.YELLOW}Warning: Failed to parse config file '{config_path}': {e}{Colors.ENDC}",
            file=sys.stderr,
        )
        return config

    ext_sections: dict[str, object] = {}
    if "extensions" in parsed and isinstance(parsed["extensions"], dict):
        ext_sections.update(parsed["extensions"])
    if "extension" in parsed and isinstance(parsed["extension"], dict):
        ext_sections.update(parsed["extension"])

    def warn_ext(message: str) -> None:
        print(
            f"{Colors.YELLOW}Warning: {message} in config file '{config_path}'. Ignoring.{Colors.ENDC}",
            file=sys.stderr,
        )

    for ext_id, ext_data in ext_sections.items():
        if not isinstance(ext_data, dict):
            warn_ext(f"Expected a table for 'extensions.{ext_id}'")
            continue
        ext_id_lower = str(ext_id).strip().lower()
        norm_ext_cfg: dict[str, object] = {}

        valid_id = is_valid_extension_id(ext_id_lower)
        if not valid_id and not any(isinstance(v, dict) for v in ext_data.values()):
            warn_ext(f"Invalid extension ID '{ext_id}'")

        for key, val in ext_data.items():
            if not valid_id and isinstance(val, dict):
                # TOML reads an unquoted [extensions.pub.name] as nested tables.
                warn_ext(f'Unquoted extension ID (write [extensions."{ext_id}.{key}"])')
                continue
            norm_key = key.replace("-", "_")
            if norm_key not in EXT_OPTION_TYPES:
                warn_ext(f"Unknown option '{key}' for extension '{ext_id}'")
                continue
            try:
                norm_ext_cfg[norm_key] = coerce_config_option(
                    norm_key, val, EXT_OPTION_TYPES[norm_key]
                )
            except ValueError as e:
                warn_ext(
                    f"Invalid value for 'extensions.{ext_id}.{key}' ({str(e).rstrip('.')})"
                )

        extensions_dict = config["extensions"]
        if isinstance(extensions_dict, dict):
            extensions_dict[ext_id_lower] = norm_ext_cfg

    inst_sections: dict[str, object] = {}
    if "installations" in parsed and isinstance(parsed["installations"], dict):
        inst_sections.update(parsed["installations"])
    if "installation" in parsed and isinstance(parsed["installation"], dict):
        inst_sections.update(parsed["installation"])

    for inst_name, inst_data in inst_sections.items():
        if not isinstance(inst_data, dict):
            continue
        norm_name = str(inst_name).strip().lower()
        if not is_valid_installation_name(norm_name):
            print(
                f"{Colors.YELLOW}Warning: Invalid installation name '{inst_name}' in config file '{config_path}'. Ignoring.{Colors.ENDC}",
                file=sys.stderr,
            )
            continue
        norm_inst_cfg: dict[str, object] = {}
        for key, val in inst_data.items():
            norm_key = key.replace("-", "_")
            if norm_key not in INSTALLATION_OPTION_TYPES:
                print(
                    f"{Colors.YELLOW}Warning: Unknown option '{key}' in [installations.{norm_name}] in '{config_path}'.{Colors.ENDC}",
                    file=sys.stderr,
                )
                continue
            try:
                norm_inst_cfg[norm_key] = coerce_config_value(
                    val, INSTALLATION_OPTION_TYPES[norm_key]
                )
            except ValueError as e:
                print(
                    f"{Colors.YELLOW}Warning: Invalid value for 'installations.{norm_name}.{key}' in '{config_path}': {e}. Ignoring.{Colors.ENDC}",
                    file=sys.stderr,
                )

        installations_dict = config["installations"]
        if isinstance(installations_dict, dict):
            installations_dict[norm_name] = norm_inst_cfg

    for key, val in parsed.items():
        if key in ("extensions", "extension", "installations", "installation"):
            continue
        norm_key = key.replace("-", "_")
        if norm_key not in CONFIG_OPTION_TYPES:
            print(
                f"{Colors.YELLOW}Warning: Unknown option '{key}' in config file '{config_path}'.{Colors.ENDC}",
                file=sys.stderr,
            )
            continue
        try:
            config[norm_key] = coerce_config_value(val, CONFIG_OPTION_TYPES[norm_key])
        except ValueError as e:
            print(
                f"{Colors.YELLOW}Warning: Invalid value for '{key}' in config file '{config_path}': {e}. Ignoring.{Colors.ENDC}",
                file=sys.stderr,
            )

    return config


def resolve_option(
    args_val: object, config: Mapping[str, object], key: str, default: object
) -> object:
    """Resolve one setting from the CLI flag, then the config file, then a default.

    The result is deliberately typed `object`: the config file is user-written
    TOML and can hold any value under any key, so callers coerce what they need
    (`str()`, `bool()`) instead of trusting a type this cannot promise.
    """
    if args_val is not None:
        return args_val
    val = config.get(key)
    if val is not None:
        return val
    return default


def configured_gallery(config: Mapping[str, object]) -> str:
    """The gallery URL a config selects, leaving command-line flags aside."""
    if config.get("open_vsx"):
        return OPEN_VSX_SERVICE_URL
    return str(config.get("service_url") or "").strip() or DEFAULT_SERVICE_URL


def resolve_service_url(args: object, config: Mapping[str, object]) -> str:
    """The gallery to use: --open-vsx, then --service-url, then the config.

    A blank URL counts as not given: it is what an unset variable in a script
    expands to.
    """
    if getattr(args, "open_vsx", None):
        return OPEN_VSX_SERVICE_URL
    cli_url = str(getattr(args, "service_url", None) or "").strip()
    url = (cli_url or configured_gallery(config)).rstrip("/")
    if url.lower().startswith("http://"):
        console_print(
            f"{Colors.YELLOW}Warning: Service URL '{url}' uses insecure HTTP; extension metadata and downloads could be tampered with in transit.{Colors.ENDC}",
            file=sys.stderr,
        )
    return url


def get_default_config_path() -> str:
    # Deliberately NOT ./config.toml: the config can set `code_binary` (which is
    # executed) and `service_url` (where VSIX files are fetched from), so picking
    # one up from the working directory would let any checked-out repository run
    # arbitrary commands. Use CODE_EXTENSIONS_CONFIG for an explicit override.
    override = os.environ.get("CODE_EXTENSIONS_CONFIG")
    if override:
        return os.path.abspath(os.path.expanduser(override))
    base = os.environ.get("XDG_CONFIG_HOME") or os.path.expanduser("~/.config")
    user_config_dir = os.path.join(base, "code-extensions")
    return os.path.join(user_config_dir, "config.toml")


def resolve_editor() -> str:
    """Determine the text editor to use for opening the configuration file.

    Follows the standard precedence: CODE_EXTENSIONS_EDITOR, VISUAL, EDITOR,
    then platform-specific fallbacks (notepad on Windows; nano, vim, vi on POSIX).
    """
    for var in ("CODE_EXTENSIONS_EDITOR", "VISUAL", "EDITOR"):
        val = os.environ.get(var)
        if val and val.strip():
            return val.strip()
    if os.name == "nt":
        return "notepad"
    for candidate in ("nano", "vim", "vi"):
        if shutil.which(candidate):
            return candidate
    return "vi"


def toml_string(value: object) -> str:
    escaped = (
        str(value)
        .replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )
    return f'"{escaped}"'


def toml_key(key: object) -> str:
    key_str = str(key)
    return key_str if re.fullmatch(r"[A-Za-z0-9_-]+", key_str) else toml_string(key_str)


def toml_value(value: object) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, (int, float)):
        return str(value)
    if isinstance(value, (list, tuple)):
        return "[" + ", ".join(toml_value(v) for v in value) + "]"
    return toml_string(value)


def dump_toml(data: Mapping[str, object]) -> str:
    lines: list[str] = []
    for k in sorted(k for k in data if not isinstance(data[k], dict)):
        lines.append(f"{toml_key(k)} = {toml_value(data[k])}")

    for k in sorted(k for k in data if isinstance(data[k], dict) and data[k]):
        subdict = data[k]
        if not isinstance(subdict, dict):
            continue
        scalar_keys = sorted(sk for sk in subdict if not isinstance(subdict[sk], dict))
        sub_tables = sorted(sk for sk in subdict if isinstance(subdict[sk], dict))

        # Emit the parent header only when it carries keys of its own, so a
        # config holding nothing but per-extension rules has no empty
        # '[extensions]' table hanging above them.
        if scalar_keys or not sub_tables:
            if lines:
                lines.append("")
            lines.append(f"[{toml_key(k)}]")
            for sk in scalar_keys:
                lines.append(f"  {toml_key(sk)} = {toml_value(subdict[sk])}")

        for sk in sub_tables:
            if not subdict[sk] or not isinstance(subdict[sk], dict):
                continue
            if lines:
                lines.append("")
            lines.append(f"[{toml_key(k)}.{toml_key(sk)}]")
            for ik in sorted(subdict[sk]):
                lines.append(f"  {toml_key(ik)} = {toml_value(subdict[sk][ik])}")

    return "\n".join(lines).strip() + "\n"


def restrict_to_owner(path: str, mode: int) -> None:
    # POSIX modes are meaningless on Windows, where os.chmod only toggles the
    # read-only attribute; skip it there instead of risking a read-only config.
    if os.name == "nt":
        return
    with contextlib.suppress(OSError):
        os.chmod(path, mode)


def write_config_text(content: str, config_path: str) -> None:
    dir_path = os.path.dirname(config_path)
    if dir_path:
        existed = os.path.isdir(dir_path)
        os.makedirs(dir_path, mode=0o700, exist_ok=True)
        # makedirs ignores mode for a directory that already exists, so tighten
        # explicitly - but only our own config dir, never an arbitrary working
        # directory that happens to hold a config.toml.
        if not existed or os.path.basename(dir_path) == "code-extensions":
            restrict_to_owner(dir_path, 0o700)
    # The config can hold an API token, so restrict an existing file before
    # writing and create a new one already restricted, never widening either.
    restrict_to_owner(config_path, 0o600)
    fd = os.open(config_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(content)


def save_config(config: Mapping[str, object], config_path: str) -> None:
    write_config_text(dump_toml(config), config_path)


SECRET_CONFIG_KEYS = frozenset({"open_vsx_token"})


def redact_config_value(key: str, value: object) -> str:
    """Render a config value for display, masking anything secret.

    'config list' is the one command whose output tends to end up in a bug
    report or a screen share, so the token is shown only when asked for by name
    with 'config get'.
    """
    if key in SECRET_CONFIG_KEYS and value:
        return f"{Colors.YELLOW}<set, hidden>{Colors.ENDC}"
    return repr(value)


def config_table_path(target_type: str, target_name: str) -> tuple[str, str] | None:
    """The TOML table an edited key lives in: None for a global setting."""
    if target_type == "global":
        return None
    if target_type == "installation":
        return ("installations", target_name.lower())
    return ("extensions", target_name.lower())


def normalize_toml_key(key: object) -> str:
    return str(key).strip().replace("-", "_")


def split_toml_table_header(line: str) -> tuple[str, ...] | None:
    """Split a '[table.sub]' header into its parts, or return None.

    Only the first dot separates the table from its subtable, matching how the
    config is read back: '[extensions."ms-python.python"]' names one extension,
    not a table nested three deep.
    """
    stripped = strip_comment(line)
    if not stripped.startswith("[") or not stripped.endswith("]"):
        return None
    inner = stripped[1:-1].strip()
    if not inner:
        return None

    parts = []
    current = []
    in_quote = None
    for char in inner:
        if char in ('"', "'"):
            if in_quote == char:
                in_quote = None
            elif in_quote is None:
                in_quote = char
            current.append(char)
        elif char == "." and in_quote is None:
            parts.append("".join(current))
            current = []
        else:
            current.append(char)
    parts.append("".join(current))

    names = [unquote_toml_value(p.strip()) for p in parts]
    top = names[0].strip()
    # load_config accepts both spellings, so an edit has to find either.
    if top == "extension":
        top = "extensions"
    elif top == "installation":
        top = "installations"
    if len(names) == 1:
        return (top,)
    return (top, ".".join(names[1:]).strip().lower())


def toml_line_key(line: str) -> str | None:
    """The key of a 'key = value' line, normalized, or None for any other line."""
    stripped = strip_comment(line)
    if not stripped or "=" not in stripped or stripped.startswith("["):
        return None
    return normalize_toml_key(unquote_toml_value(stripped.split("=", 1)[0].strip()))


def toml_value_is_complete(text: str) -> bool:
    """Whether an array value opened on this text is already closed."""
    depth = 0
    in_quote = None
    escaped = False
    for char in text:
        if escaped:
            escaped = False
            continue
        if char == "\\" and in_quote != "'":
            escaped = True
            continue
        if char in ('"', "'"):
            if in_quote == char:
                in_quote = None
            elif in_quote is None:
                in_quote = char
        elif in_quote is None:
            if char == "[":
                depth += 1
            elif char == "]":
                depth -= 1
    return depth <= 0


def drop_empty_toml_table(lines: Sequence[str], table: tuple[str, ...]) -> list[str]:
    """Drop `table`'s header once an edit has left it without keys.

    Blank padding inside the emptied table goes with it; any comment there is
    kept, since it may say something the header did not.
    """
    result = []
    i = 0
    while i < len(lines):
        if split_toml_table_header(lines[i]) != table:
            result.append(lines[i])
            i += 1
            continue

        end = i + 1
        while end < len(lines) and split_toml_table_header(lines[end]) is None:
            end += 1
        body = lines[i + 1 : end]
        if any(toml_line_key(line) is not None for line in body):
            result.extend(lines[i:end])
        else:
            result.extend(line for line in body if line.strip())
        i = end
    return result


def edit_toml_text(
    text: str,
    table: tuple[str, ...] | None,
    key: str,
    value: object,
    delete: bool = False,
) -> str:
    """Return `text` with one key set or removed, leaving every other byte alone.

    Rewriting the file from the parsed config would drop the user's comments,
    their key order, and anything this tool does not model, so an edit rewrites
    only the line it owns.
    """
    target_key = normalize_toml_key(key)
    new_line_body = f"{toml_key(key)} = {toml_value(value)}"

    lines = text.splitlines()
    out: list[str] = []
    current: tuple[str, ...] | None = None
    insert_after: int | None = (
        None  # index in `out` of the last line of the target table
    )
    first_header: int | None = None  # index in `out` of the first table header
    key_indent: str | None = None  # indentation the target table's existing keys use
    table_key_indent: str | None = None  # indentation keys use elsewhere in the file
    found = False
    pending: str | None = None  # tail of a multi-line value being dropped
    carry: str | None = None  # tail of a multi-line value being kept

    for line in lines:
        if pending is not None:
            pending += " " + strip_comment(line)
            if toml_value_is_complete(pending):
                pending = None
            continue

        if carry is not None:
            # Still inside somebody else's array; a new key must go after its
            # closing bracket, not into the middle of it.
            carry += " " + strip_comment(line)
            out.append(line)
            if current == table:
                insert_after = len(out) - 1
            if toml_value_is_complete(carry):
                carry = None
            continue

        header = split_toml_table_header(line)
        if header is not None:
            current = header
            if first_header is None:
                first_header = len(out)
            out.append(line)
            if current == table:
                insert_after = len(out) - 1
            continue

        if current == table and toml_line_key(line) == target_key:
            found = True
            code, comment = split_comment(line)
            if not toml_value_is_complete(code):
                pending = code
            if not delete:
                # Keep the key exactly as the file spells it, along with its
                # indentation and any note the user left on the line.
                indent = line[: len(line) - len(line.lstrip())]
                written_key = code.split("=", 1)[0].strip()
                gap = code[len(code.rstrip()) :] if comment else ""
                out.append(f"{indent}{written_key} = {toml_value(value)}{gap}{comment}")
                insert_after = len(out) - 1
            continue

        out.append(line)
        code = strip_comment(line)
        if toml_line_key(line) is not None:
            if not toml_value_is_complete(code):
                carry = code
            indent = line[: len(line) - len(line.lstrip())]
            if current is not None:
                table_key_indent = indent
            # Only a real key marks where a new one may follow: appending after
            # a trailing comment would put the key under a heading meant for the
            # next table.
            if current == table:
                insert_after = len(out) - 1
                if key_indent is None:
                    key_indent = indent

    if not found and not delete:
        if insert_after is not None:
            indent = key_indent if key_indent is not None else ""
            out.insert(insert_after + 1, f"{indent}{new_line_body}")
        elif table is None:
            # A global setting has to land above the first table header, or it
            # would be read as a key of that table - and above the comment
            # introducing that header, which is about the table, not the key.
            if first_header is None:
                pos = len(out)
                while pos > 0 and not out[pos - 1].strip():
                    pos -= 1
            else:
                pos = first_header
                while pos > 0 and (
                    not out[pos - 1].strip() or out[pos - 1].lstrip().startswith("#")
                ):
                    pos -= 1
            out.insert(pos, new_line_body)
        else:
            if out and out[-1].strip():
                out.append("")
            out.append("[" + ".".join(toml_key(part) for part in table) + "]")
            # Match how the file's other tables indent their keys.
            out.append(f"{table_key_indent or ''}{new_line_body}")

    if delete and found and table is not None:
        out = drop_empty_toml_table(out, table)

    if not out:
        return ""
    newline = "\r\n" if "\r\n" in text else "\n"
    return newline.join(line.rstrip("\r") for line in out).rstrip("\r\n") + newline


def raw_config_values(
    parsed: Mapping[str, object], table: tuple[str, ...] | None, key: str
) -> list[object]:
    """Every value parsed TOML holds for a setting, whichever way it is spelled."""
    sections: list[Mapping[str, object]] = []
    if table is None:
        sections.append(parsed)
    else:
        tops = (
            ("installations", "installation")
            if table[0] == "installations"
            else ("extensions", "extension")
        )
        for top in tops:
            entries = parsed.get(top)
            if not isinstance(entries, dict):
                continue
            for name, data in entries.items():
                if str(name).strip().lower() == table[1] and isinstance(data, dict):
                    sections.append(data)

    target_key = normalize_toml_key(key)
    return [
        v
        for section in sections
        for k, v in section.items()
        if normalize_toml_key(k) == target_key
    ]


# Tables load_config always adds to the config. They are not settings: unsetting
# one would delete every rule in it.
CONFIG_SECTIONS = frozenset({"extensions", "installations"})


def rejected_config_value(
    config_path: str, table: tuple[str, ...] | None, key: str
) -> object:
    """The value the file holds for a setting load_config left out, or None.

    load_config drops invalid values and unknown keys with a warning. They have
    to stay reachable, or `config unset` could not remove what it warns about.
    """
    try:
        with open(config_path, encoding="utf-8") as f:
            parsed = parse_toml_text(f.read())
    except (OSError, ValueError):
        return None
    # A table is a section of the file, not a setting.
    values = [
        v for v in raw_config_values(parsed, table, key) if not isinstance(v, dict)
    ]
    return values[-1] if values else None


def config_edit_took_effect(
    text: str,
    table: tuple[str, ...] | None,
    key: str,
    value: object,
    delete: bool,
) -> bool:
    """Whether re-reading the edited text really yields the requested change."""
    try:
        parsed = parse_toml_text(text)
    except ValueError:
        return False
    values = raw_config_values(parsed, table, key)
    if delete:
        return not values
    return bool(values) and all(v == value for v in values)


def update_config_file(
    config: Mapping[str, object],
    config_path: str,
    table: tuple[str, ...] | None,
    key: str,
    value: object = None,
    delete: bool = False,
) -> None:
    """Write one config change, keeping the rest of the file as the user wrote it."""
    try:
        with open(config_path, encoding="utf-8") as f:
            text = f.read()
    except FileNotFoundError:
        text = ""
    except (OSError, ValueError) as e:
        print(
            f"{Colors.RED}Error: Failed to read config file '{config_path}': {e}{Colors.ENDC}",
            file=sys.stderr,
        )
        sys.exit(1)

    edited = edit_toml_text(text, table, key, value, delete=delete)
    if config_edit_took_effect(edited, table, key, value, delete):
        write_config_text(edited, config_path)
        return

    if text:
        try:
            parse_toml_text(text)
        except ValueError as e:
            # The original file did not parse, so the in-memory config is the
            # empty fallback from load_config. A full rewrite from it would
            # destroy the user's existing settings, so abort instead.
            print(
                f"{Colors.RED}Error: Cannot update '{config_path}': {e}{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)

    # Nothing in the file was recognizable enough to edit in place. Fall back to
    # a full rewrite, which is correct but drops comments and anything this tool
    # does not model, so say so rather than losing it silently.
    print(
        f"{Colors.YELLOW}Warning: Could not edit '{config_path}' in place; rewriting it. "
        f"Comments and unrecognized entries will be lost.{Colors.ENDC}",
        file=sys.stderr,
    )
    save_config(config, config_path)


EXTENSION_ID_PATTERN = re.compile(r"^[A-Za-z0-9_-]+(\.[A-Za-z0-9_-]+)+$")
INSTALLATION_NAME_PATTERN = re.compile(r"^[A-Za-z0-9_-]+$")


def is_valid_installation_name(name: object) -> bool:
    """Validate whether an installation name matches '[A-Za-z0-9_-]+'."""
    if not name or not isinstance(name, str):
        return False
    return bool(INSTALLATION_NAME_PATTERN.fullmatch(name))


def is_valid_extension_id(ext_id: object) -> bool:
    """Validate whether an extension identifier conforms to 'publisher.name' format."""
    # Deliberately not stripping: callers key the marketplace response map by the
    # exact string they validated, so accepting ' pub.name ' here while looking up
    # the padded form there would report a real extension as missing.
    if not ext_id or not isinstance(ext_id, str):
        return False
    return bool(EXTENSION_ID_PATTERN.fullmatch(ext_id))


def parse_config_key(key: object, validate: bool = True) -> tuple[str, str, str | None]:
    # `validate` is off for get/unset so that entries an older release wrote with
    # a malformed id stay reachable; only `set` refuses to create new ones.
    key_str = str(key).strip()
    for prefix in ("installations.", "installation."):
        if key_str.startswith(prefix):
            rest = key_str[len(prefix) :]
            if "." in rest:
                inst_name, prop = rest.rsplit(".", 1)
                inst_name = inst_name.strip().lower()
                prop = prop.strip().lower()
                if not validate or is_valid_installation_name(inst_name):
                    return ("installation", inst_name, prop)
                return ("invalid_installation", inst_name, prop)
            return ("invalid_installation", rest.strip().lower(), None)

    key_str = key_str.removeprefix("extensions.")

    if "." in key_str:
        parts = key_str.rsplit(".", 1)
        ext_id, prop = parts[0].strip().lower(), parts[1].strip().lower()
        if not validate or is_valid_extension_id(ext_id):
            return ("extension", ext_id, prop)
        # No global setting contains a dot, so a dotted key was meant as an
        # extension rule. Reporting it as an unknown global would answer with
        # the global option list instead of the actual problem.
        return ("invalid", ext_id, prop)
    return ("global", key_str.lower(), None)


def handle_config(args: argparse.Namespace, config: dict[str, object]) -> None:
    config_path = get_default_config_path()
    action = args.action or "list"

    # argparse fills key and value for every action, so an argument the action
    # does not take would otherwise be dropped without a word.
    max_args = {"list": 0, "edit": 0, "get": 1, "unset": 1, "delete": 1}.get(action, 2)
    extra = [a for a in (args.key, args.value) if a is not None][max_args:]
    if extra:
        print(
            f"{Colors.RED}Error: 'config {action}' got unexpected argument(s): {' '.join(extra)}.{Colors.ENDC}",
            file=sys.stderr,
        )
        sys.exit(2)

    if action == "list":
        print(f"{Colors.BOLD}Configuration file:{Colors.ENDC} {config_path}\n")
        print(f"{Colors.BOLD}Active Global Overrides:{Colors.ENDC}")
        globals_found = False
        for k in sorted(config.keys()):
            if k not in ("extensions", "installations"):
                print(
                    f"  {Colors.CYAN}{k:<22}{Colors.ENDC} = {redact_config_value(k, config[k])}"
                )
                globals_found = True
        if not globals_found:
            print("  (no global settings overridden)")

        insts_val = config.get("installations")
        insts = insts_val if isinstance(insts_val, dict) else {}
        print(f"\n{Colors.BOLD}Active Installations:{Colors.ENDC}")
        if not insts:
            print("  (no installations configured)")
        else:
            for inst_name in sorted(insts.keys()):
                print(f"  {Colors.BOLD}{Colors.CYAN}{inst_name}{Colors.ENDC}:")
                sub_dict = insts[inst_name]
                if isinstance(sub_dict, dict):
                    for pk, pv in sorted(sub_dict.items()):
                        print(f"    {pk} = {redact_config_value(pk, pv)}")

        exts_val = config.get("extensions")
        exts = exts_val if isinstance(exts_val, dict) else {}
        print(f"\n{Colors.BOLD}Active Extension Rules:{Colors.ENDC}")
        if not exts:
            print("  (no extension-specific rules configured)")
        else:
            for ext_id in sorted(exts.keys()):
                print(f"  {Colors.BOLD}{Colors.CYAN}{ext_id}{Colors.ENDC}:")
                sub_dict = exts[ext_id]
                if isinstance(sub_dict, dict):
                    for pk, pv in sorted(sub_dict.items()):
                        print(f"    {pk} = {pv!r}")

        print(
            f"\n{Colors.BOLD}Available Global Settings{Colors.ENDC} (use 'code-extensions config set <key> <val>'):"
        )
        for key, _type, desc, default in GLOBAL_CONFIG_SCHEMA:
            print(f"  {Colors.CYAN}{key:<22}{Colors.ENDC} {desc} [Default: {default}]")

        print(
            f"\n{Colors.BOLD}Available Per-Installation Settings{Colors.ENDC} (use 'code-extensions config set installations.<name>.<key> <val>'):"
        )
        for key, _type, desc in INSTALLATION_CONFIG_SCHEMA:
            print(f"  {Colors.CYAN}{key:<22}{Colors.ENDC} {desc}")

        print(
            f"\n{Colors.BOLD}Available Per-Extension Rules{Colors.ENDC} (use 'code-extensions config set <pub.name>.<key> <val>'):"
        )
        for key, _type, desc in EXT_CONFIG_SCHEMA:
            print(f"  {Colors.CYAN}{key:<22}{Colors.ENDC} {desc}")
        print()
        return

    if action == "edit":
        if not os.path.exists(config_path):
            write_config_text("", config_path)
        else:
            restrict_to_owner(config_path, 0o600)

        editor_cmd = resolve_editor()
        try:
            parts = split_command(editor_cmd)
        except ValueError as e:
            print(
                f"{Colors.RED}Error: Invalid editor command '{editor_cmd}': {e}{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)

        if not parts:
            print(
                f"{Colors.RED}Error: Editor command is empty.{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)

        cmd = [*parts, config_path]
        use_shell = os.name == "nt" and str(parts[0]).lower().endswith((".cmd", ".bat"))
        try:
            if use_shell:
                _assert_safe_for_cmd_shell(cmd)
            result = subprocess.run(cmd, check=False, shell=use_shell)
            if os.path.exists(config_path):
                restrict_to_owner(config_path, 0o600)
            if result.returncode != 0:
                sys.exit(result.returncode)
        except (OSError, subprocess.SubprocessError) as e:
            print(
                f"{Colors.RED}Error: Failed to launch editor '{parts[0]}': {e}{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)
        return

    if action == "get":
        if not args.key:
            print(
                f"{Colors.RED}Error: 'config get' requires a setting key.{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)

        target_type, ext_id, prop = parse_config_key(args.key, validate=False)
        val: object = None
        if target_type != "invalid_installation":
            if target_type == "global":
                norm_key = ext_id.replace("-", "_")
                if norm_key not in CONFIG_SECTIONS:
                    val = config.get(norm_key)
            else:
                norm_key = prop.replace("-", "_") if prop else ""
                tables = config.get(
                    "installations" if target_type == "installation" else "extensions"
                )
                entry = tables.get(ext_id) if isinstance(tables, dict) else None
                val = entry.get(norm_key) if isinstance(entry, dict) else None
            if val is None:
                val = rejected_config_value(
                    config_path, config_table_path(target_type, ext_id), norm_key
                )
        if val is None:
            print(
                f"{Colors.YELLOW}Key '{args.key}' is not set in configuration.{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)
        print(val)
        return

    if action == "set":
        if not args.key or args.value is None:
            print(
                f"{Colors.RED}Error: 'config set' requires both key and value (e.g. 'code-extensions config set min_release_age 3d').{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)

        target_type, ext_id, prop = parse_config_key(args.key)
        if target_type == "invalid":
            print(
                f"{Colors.RED}Error: Invalid extension ID '{ext_id}' in key '{args.key}'. Expected format '<publisher>.<name>.<setting>'.{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)
        if target_type == "invalid_installation":
            print(
                f"{Colors.RED}Error: Invalid installation key '{args.key}'. Expected format 'installations.<name>.<setting>'.{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)

        raw_val = args.value.strip()
        coerced_val: TomlValue = raw_val
        if raw_val.lower() == "true":
            coerced_val = True
        elif raw_val.lower() == "false":
            coerced_val = False

        if target_type == "global":
            norm_key = ext_id.replace("-", "_")
            if norm_key not in CONFIG_OPTION_TYPES:
                print(
                    f"{Colors.RED}Error: Unknown global setting '{args.key}'. Valid keys: {', '.join(sorted(CONFIG_OPTION_TYPES))}.{Colors.ENDC}",
                    file=sys.stderr,
                )
                sys.exit(1)
            stored_val = validate_config_value(
                args.key, norm_key, coerced_val, CONFIG_OPTION_TYPES[norm_key]
            )
            config[norm_key] = stored_val
        elif target_type == "installation":
            norm_prop = prop.replace("-", "_") if prop else ""
            if norm_prop not in INSTALLATION_OPTION_KEYS:
                print(
                    f"{Colors.RED}Error: Unknown per-installation setting '{norm_prop}'. Valid keys: {', '.join(sorted(INSTALLATION_OPTION_KEYS))}.{Colors.ENDC}",
                    file=sys.stderr,
                )
                sys.exit(1)
            insts_val = config.get("installations")
            if not isinstance(insts_val, dict):
                insts_val = {}
                config["installations"] = insts_val
            norm_inst = ext_id.lower()
            if norm_inst not in insts_val or not isinstance(insts_val[norm_inst], dict):
                insts_val[norm_inst] = {}
            stored_val = validate_config_value(
                args.key, norm_prop, coerced_val, INSTALLATION_OPTION_TYPES[norm_prop]
            )
            insts_val[norm_inst][norm_prop] = stored_val
            norm_key = norm_prop
        else:
            norm_prop = prop.replace("-", "_") if prop else ""
            if norm_prop not in EXT_OPTION_KEYS:
                print(
                    f"{Colors.RED}Error: Unknown per-extension setting '{norm_prop}'. Valid keys: {', '.join(sorted(EXT_OPTION_KEYS))}.{Colors.ENDC}",
                    file=sys.stderr,
                )
                sys.exit(1)
            exts_val = config.get("extensions")
            if not isinstance(exts_val, dict):
                exts_val = {}
                config["extensions"] = exts_val
            norm_ext_id = ext_id.lower()
            if norm_ext_id not in exts_val or not isinstance(
                exts_val[norm_ext_id], dict
            ):
                exts_val[norm_ext_id] = {}
            stored_val = validate_config_value(
                args.key, norm_prop, coerced_val, EXT_OPTION_TYPES[norm_prop]
            )
            exts_val[norm_ext_id][norm_prop] = stored_val
            norm_key = norm_prop

        update_config_file(
            config,
            config_path,
            config_table_path(target_type, ext_id),
            norm_key,
            stored_val,
        )
        print(
            f"  {Colors.GREEN}✓ Set '{args.key}' = {redact_config_value(norm_key, stored_val)}{Colors.GREEN} in {config_path}{Colors.ENDC}"
        )
        return

    if action in ("unset", "delete"):
        if not args.key:
            print(
                f"{Colors.RED}Error: 'config unset' requires a setting key.{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)

        target_type, ext_id, prop = parse_config_key(args.key, validate=False)
        changed = False
        norm_key = ""

        if target_type == "global":
            norm_key = ext_id.replace("-", "_")
            if norm_key in config and norm_key not in CONFIG_SECTIONS:
                del config[norm_key]
                changed = True
        elif target_type == "installation":
            insts_val = config.get("installations")
            insts = insts_val if isinstance(insts_val, dict) else {}
            norm_inst = ext_id.lower()
            norm_key = prop.replace("-", "_") if prop else ""
            if (
                norm_inst in insts
                and isinstance(insts[norm_inst], dict)
                and norm_key in insts[norm_inst]
            ):
                del insts[norm_inst][norm_key]
                if not insts[norm_inst]:
                    del insts[norm_inst]
                changed = True
        elif target_type == "extension":
            exts_val = config.get("extensions")
            exts = exts_val if isinstance(exts_val, dict) else {}
            norm_ext_id = ext_id.lower()
            norm_key = prop.replace("-", "_") if prop else ""
            if (
                norm_ext_id in exts
                and isinstance(exts[norm_ext_id], dict)
                and norm_key in exts[norm_ext_id]
            ):
                del exts[norm_ext_id][norm_key]
                if not exts[norm_ext_id]:
                    del exts[norm_ext_id]
                changed = True

        if not changed and target_type != "invalid_installation":
            table = config_table_path(target_type, ext_id)
            changed = rejected_config_value(config_path, table, norm_key) is not None

        if changed:
            update_config_file(
                config,
                config_path,
                config_table_path(target_type, ext_id),
                norm_key,
                delete=True,
            )
            print(f"  {Colors.GREEN}✓ Unset '{args.key}' in {config_path}{Colors.ENDC}")
        else:
            print(
                f"  {Colors.YELLOW}Key '{args.key}' is not set in configuration.{Colors.ENDC}"
            )
        return


def get_vsix_download_url(
    ver_obj: ExtensionVersion | None,
    pub_name: str,
    ext_name: str,
    version: str,
    platform: str | None,
    service_url: str = DEFAULT_SERVICE_URL,
) -> str:
    files = (ver_obj.get("files") or []) if ver_obj else []
    if isinstance(files, list):
        for f in files:
            if not isinstance(f, dict) or not f.get("source"):
                continue
            if f.get("assetType") in (
                "Microsoft.VisualStudio.Services.VSIXPackage",
                "Microsoft.VisualStudio.Code.VSIXPackage",
            ):
                url = str(f["source"])
                if (
                    platform
                    and platform != "universal"
                    and "targetPlatform=" not in url
                ):
                    sep = "&" if "?" in url else "?"
                    url += f"{sep}targetPlatform={platform}"
                return url

    base_url = service_url.rstrip("/")
    url = (
        f"{base_url}/publishers/{pub_name}/vsextensions/{ext_name}/{version}/vspackage"
    )
    if platform and platform != "universal":
        url += f"?targetPlatform={platform}"
    return url


def eligible_update_version(update: UpdateInfo) -> str:
    """The version an update would install, refusing an unresolved one.

    A held-back update carries no eligible version: -y and the non-tty branch
    drop those, and select_updates promotes a deliberately selected one to
    `latest`. Reaching this with None means one of those gates was skipped, so
    raise rather than build a URL, a filename or a report line saying "None".
    """
    version = update["eligible"]
    if version is None:
        raise RuntimeError(f"unresolved eligible version for {update['id']}")
    return version


def resolve_update_url(update: UpdateInfo, service_url: str) -> str:
    eligible_url = update["eligible_download_url"]
    if eligible_url:
        return eligible_url
    return get_vsix_download_url(
        None,
        update["publisher"],
        update["name"],
        eligible_update_version(update),
        update["eligible_platform"] or None,
        service_url,
    )


_UNSAFE_FILENAME_CHARS = re.compile(r"[^A-Za-z0-9._-]+")


def safe_filename_part(value: object, fallback: str = "unknown") -> str:
    """Reduce a gallery-supplied string to something safe inside a filename.

    Publisher, extension name, version and platform all come from the gallery
    response, so a hostile --service-url could otherwise smuggle path separators
    or '..' into the download path.
    """
    cleaned = _UNSAFE_FILENAME_CHARS.sub("_", str(value or "")).strip("._-")
    return cleaned or fallback


def vsix_filename(
    pub_name: str, ext_name: str, version: str, platform: str | None
) -> str:
    filename = (
        f"{safe_filename_part(pub_name, 'publisher')}."
        f"{safe_filename_part(ext_name, 'extension')}-"
        f"{safe_filename_part(version, 'version')}"
    )
    if platform and platform != "universal":
        filename += f"-{safe_filename_part(platform, 'platform')}"
    return filename + ".vsix"


def is_open_vsx_url(url: str | None) -> bool:
    """Whether a URL points at Open VSX, matched on host rather than substring.

    A substring test would accept hosts such as 'open-vsx.org.example.com' and
    hand them the access token.
    """
    if not url:
        return False
    host = url_host(url)
    return host == OPEN_VSX_HOST or host.endswith("." + OPEN_VSX_HOST)


def is_secure_open_vsx_url(url: str | None) -> bool:
    """Whether a URL is Open VSX over https, so safe to send its token to."""
    origin = url_origin(url or "")
    return origin is not None and origin[0] == "https" and is_open_vsx_url(url)


def is_marketplace_url(url: str | None) -> bool:
    """Whether a URL points at Microsoft's Marketplace or one of its CDN hosts."""
    if not url:
        return False
    host = url_host(url)
    return any(
        host == known or host.endswith("." + known) for known in MARKETPLACE_HOSTS
    )


# Set by merge_installation_config, never read from the file: the gallery that an
# installation's inherited open_vsx_token belongs to.
TOKEN_GALLERY_KEY = "_open_vsx_token_gallery"


def given_token(value: object) -> str | None:
    """A token as the user meant it: None when it is unset or blank."""
    return str(value or "").strip() or None


def resolve_token_for_service(
    service_url: str,
    args: object = None,
    config: Mapping[str, object] | None = None,
) -> str | None:
    """The access token to send to a gallery, or None.

    --open-vsx-token goes wherever the user pointed the command, a configured
    token only to the gallery it was configured for, and OVSX_PAT only to Open
    VSX. A token configured without a gallery of its own is for Open VSX. A blank
    token counts as not given: it is what an unset variable in a script expands
    to.
    """
    # A token also covers self-hosted Open VSX registries, whose URLs this tool
    # cannot recognize - but never Microsoft's Marketplace, which would otherwise
    # be handed the credential simply because one happens to be set.
    if is_marketplace_url(service_url):
        return None
    secure_open_vsx = is_secure_open_vsx_url(service_url)
    # Open VSX is served over https: http:// would only expose the token.
    if is_open_vsx_url(service_url) and not secure_open_vsx:
        return None
    cli_token = given_token(getattr(args, "open_vsx_token", None))
    if cli_token:
        return cli_token
    config = config or {}
    config_token = given_token(config.get("open_vsx_token"))
    # The configured token belongs to the gallery configured alongside it. One
    # named by a flag or by a single installation must not receive it. The
    # Marketplace takes no token, so one configured next to it is for Open VSX.
    token_gallery = str(config.get(TOKEN_GALLERY_KEY, configured_gallery(config)))
    if secure_open_vsx:
        owned = is_open_vsx_url(token_gallery) or is_marketplace_url(token_gallery)
    else:
        owned = url_origin(service_url) == url_origin(token_gallery)
    if config_token and owned:
        return config_token
    return given_token(os.environ.get("OVSX_PAT")) if secure_open_vsx else None


class InstallationTarget(NamedTuple):
    name: str | None
    config: dict[str, object]


def _parse_installation_args(raw: object) -> list[str]:
    if not raw:
        return []
    items = raw if isinstance(raw, (list, tuple)) else [raw]
    names: list[str] = []
    seen: set[str] = set()
    for item in items:
        for part in str(item).split(","):
            name = part.strip().lower()
            if name and name not in seen:
                seen.add(name)
                names.append(name)
    return names


def merge_installation_config(
    config: Mapping[str, object], name: str, inst_cfg: Mapping[str, object]
) -> dict[str, object]:
    """Build an effective config dict for one configured installation."""
    # A blank service_url counts as not set, so the global one is inherited.
    if not str(inst_cfg.get("service_url") or "").strip():
        inst_cfg = {k: v for k, v in inst_cfg.items() if k != "service_url"}
    merged = dict(config)
    merged["code_binary"] = inst_cfg.get("code_binary") or name
    for key, val in inst_cfg.items():
        if key != "code_binary":
            merged[key] = val
    # If an installation sets a custom service_url without explicitly setting
    # open_vsx, do not let a global open_vsx=true override it.
    if "service_url" in inst_cfg and "open_vsx" not in inst_cfg:
        merged["open_vsx"] = False
    if "open_vsx_token" not in inst_cfg:
        merged[TOKEN_GALLERY_KEY] = configured_gallery(config)
    return merged


def resolve_installations(
    args: object, config: Mapping[str, object]
) -> list[InstallationTarget]:
    """Resolve which configured VS Code installation(s) a command should run on."""
    raw_inst = getattr(args, "installation", None) if args else None
    requested = _parse_installation_args(raw_inst)
    if raw_inst is not None and not requested:
        print(
            f"{Colors.RED}Error: --installation (-i) requires a non-empty installation name.{Colors.ENDC}",
            file=sys.stderr,
        )
        sys.exit(2)

    has_code_binary = (
        args is not None and getattr(args, "code_binary", None) is not None
    )
    if requested and has_code_binary:
        print(
            f"{Colors.RED}Error: Cannot combine --installation (-i) with --code-binary (-b).{Colors.ENDC}",
            file=sys.stderr,
        )
        sys.exit(2)
    if has_code_binary:
        return [InstallationTarget(None, dict(config))]

    installs_val = config.get("installations")
    installs = installs_val if isinstance(installs_val, dict) else {}

    if requested:
        if not installs:
            print(
                f"{Colors.RED}Error: Unknown installation(s): {', '.join(requested)}. No installations are configured.{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(2)
        targets: list[InstallationTarget] = []
        missing: list[str] = []
        for name in requested:
            inst_cfg = installs.get(name)
            if isinstance(inst_cfg, dict):
                targets.append(
                    InstallationTarget(
                        name, merge_installation_config(config, name, inst_cfg)
                    )
                )
            else:
                missing.append(name)
        if missing:
            available = ", ".join(installs.keys()) or "none"
            print(
                f"{Colors.RED}Error: Unknown installation(s): {', '.join(missing)}. Configured installations: {available}.{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(2)
        return targets

    if installs:
        configured_targets = [
            InstallationTarget(name, merge_installation_config(config, name, inst_cfg))
            for name, inst_cfg in installs.items()
            if isinstance(inst_cfg, dict)
        ]
        if configured_targets:
            return configured_targets

    return [InstallationTarget(None, dict(config))]


class ExecutionContext:
    """Resolved runtime options and environment for command execution."""

    def __init__(self, args: object, config: Mapping[str, object] | None) -> None:
        config = config or {}
        self._args: object = args
        self._config: Mapping[str, object] = config
        self.code_binary: list[str] = parse_code_binary(
            resolve_option(
                getattr(args, "code_binary", None) if args else None,
                config,
                "code_binary",
                "code",
            )
        )
        self.include_prerelease: bool = bool(
            resolve_option(
                getattr(args, "include_prerelease", None) if args else None,
                config,
                "include_prerelease",
                False,
            )
        )
        self.no_code_version_check: bool = bool(
            resolve_option(
                getattr(args, "no_code_version_check", None) if args else None,
                config,
                "no_code_version_check",
                False,
            )
        )
        self.yes: bool = bool(
            resolve_option(
                getattr(args, "yes", None) if args else None, config, "yes", False
            )
        )
        raw_ext_dir = resolve_option(None, config, "extensions_dir", None)
        self.extensions_dir: str | None = (
            os.path.expanduser(str(raw_ext_dir).strip())
            if raw_ext_dir is not None and str(raw_ext_dir).strip()
            else None
        )
        self.target_platform: str = get_local_target_platform()
        exts_val = config.get("extensions")
        self.extensions_config: dict[str, object] = (
            exts_val if isinstance(exts_val, dict) else {}
        )
        self._vscode_version: str | None = None
        self._vscode_version_fetched: bool = False
        self._service_url: str | None = None
        self._token: str | None = None
        self._token_resolved: bool = False
        self._min_release_age: datetime.timedelta = datetime.timedelta(0)
        self._min_release_age_str: str = "0"
        self._min_release_age_resolved: bool = False
        # Reentrant: token resolves service_url under the same lock.
        self._lock: threading.RLock = threading.RLock()
        self._vscode_version_lock: threading.Lock = threading.Lock()

    # Resolved on demand: resolve_service_url warns about insecure HTTP and
    # resolve_min_release_age exits on an unparseable value, neither of which a
    # command that never consults the setting (`list`, `remove`) should trigger.
    @property
    def service_url(self) -> str:
        with self._lock:
            if self._service_url is None:
                self._service_url = resolve_service_url(self._args, self._config)
            return self._service_url

    @property
    def token(self) -> str | None:
        with self._lock:
            if not self._token_resolved:
                self._token = resolve_token_for_service(
                    self.service_url, self._args, self._config
                )
                self._token_resolved = True
            return self._token

    def _resolve_min_release_age(self) -> None:
        with self._lock:
            if not self._min_release_age_resolved:
                self._min_release_age, self._min_release_age_str = (
                    resolve_min_release_age(
                        getattr(self._args, "min_release_age", None)
                        if self._args
                        else None,
                        self._config,
                    )
                )
                self._min_release_age_resolved = True

    @property
    def min_release_age(self) -> datetime.timedelta:
        self._resolve_min_release_age()
        return self._min_release_age

    @property
    def min_release_age_str(self) -> str:
        self._resolve_min_release_age()
        return self._min_release_age_str

    @property
    def vscode_version(self) -> str | None:
        with self._vscode_version_lock:
            if not self._vscode_version_fetched:
                self._vscode_version = (
                    None
                    if self.no_code_version_check
                    else get_vscode_version(self.code_binary)
                )
                self._vscode_version_fetched = True
            return self._vscode_version


# Upper bound on a Retry-After delay. The header comes from the remote
# service, so a hostile or misbehaving gallery must not be able to park the
# tool for hours on end.
MAX_RETRY_AFTER_SECONDS = 60.0


class GalleryQueryError(Exception):
    """The extension gallery could not be queried, so no answer is known.

    Raised instead of returning an empty result: callers would otherwise report
    a dead network as "up to date" or "not found" and exit 0.
    """


_source_locks_guard = threading.Lock()
# threading.RLock is a factory function, not a class, so `threading.RLock |
# None` raises TypeError whenever a signature is evaluated. An alias is
# evaluated lazily and supports `|`.
type _RLockType = threading.RLock

_source_locks: dict[str, threading.RLock] = {}


def marketplace_source_key(
    service_url: str | None, fallback_url: str | None = None
) -> str:
    """Return a normalized key identifying a marketplace source for serialization."""
    url = service_url or fallback_url or ""
    if is_marketplace_url(url):
        return "marketplace.visualstudio.com"
    if is_open_vsx_url(url):
        return OPEN_VSX_HOST
    origin = url_origin(url)
    if origin is not None:
        scheme, host, port = origin
        return f"{scheme}://{host}:{port}"
    return url.strip().rstrip("/").lower()


def get_marketplace_source_lock(
    service_url: str | None, fallback_url: str | None = None
) -> threading.RLock:
    """Return the per-marketplace-source lock guarding all HTTP requests to it."""
    key = marketplace_source_key(service_url, fallback_url)
    with _source_locks_guard:
        lock = _source_locks.get(key)
        if lock is None:
            lock = threading.RLock()
            _source_locks[key] = lock
        return lock


def _read_valid_cache(cache_file: str | None) -> dict[str, object] | None:
    if not cache_file or not os.path.exists(cache_file):
        return None
    try:
        if time.time() - os.path.getmtime(cache_file) < 3600:
            with open(cache_file, encoding="utf-8") as f:
                cached = json.load(f)
            if isinstance(cached, dict):
                return cached
    except (OSError, ValueError):
        pass
    return None


def _post_extension_query(
    payload: Mapping[str, object], service_url: str, token: str | None = None
) -> dict[str, object] | None:
    """POST an extensionquery payload, with a 1h on-disk cache and retries.

    Returns the parsed JSON response, or None if the request ultimately failed.
    """
    if not token and is_secure_open_vsx_url(service_url):
        token = given_token(os.environ.get("OVSX_PAT"))

    req_data = json.dumps(payload).encode("utf-8")
    cache_dir = get_cache_dir()
    cache_file = None
    if cache_dir:
        cache_key_data = {
            # Bump when the stored form changes, so older entries are not read.
            # 2: control characters are removed before storing.
            "format": 2,
            "service_url": service_url,
            "payload": payload,
            # An authenticated response can differ from an anonymous one, so keep
            # their cache entries apart without storing the token itself.
            "token": hashlib.sha256(token.encode("utf-8")).hexdigest()
            if token
            else None,
        }
        payload_hash = hashlib.sha256(
            json.dumps(cache_key_data, sort_keys=True).encode("utf-8")
        ).hexdigest()
        cache_file = os.path.join(cache_dir, f"{CACHE_FILE_PREFIX}{payload_hash}.json")

        cached = _read_valid_cache(cache_file)
        if cached is not None:
            return cached

    query_endpoint = f"{service_url.rstrip('/')}/extensionquery"
    if "api-version=" not in query_endpoint:
        query_endpoint += "?api-version=7.2-preview.1"

    headers = {
        "Content-Type": "application/json",
        "Accept": "application/json; api-version=7.2-preview.1",
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"

    req = urllib.request.Request(
        query_endpoint,
        data=req_data,
        headers=headers,
        method="POST",
    )

    with get_marketplace_source_lock(service_url):
        cached = _read_valid_cache(cache_file)
        if cached is not None:
            return cached

        max_retries = 3
        backoff = 2.0
        err: Exception | None = None
        session = _current_gallery_session()
        cancel_event = session.cancel_event if session is not None else None
        for attempt in range(max_retries + 1):
            if cancel_event is not None and cancel_event.is_set():
                return None
            retry_reason = None
            retry_after = None
            try:
                with _url_opener.open(req, timeout=30) as response:
                    resp_data = json.loads(response.read().decode("utf-8"))
                # A gallery that answers with a bare list or string is as useless to
                # every caller as a failed request, so report it the same way.
                if not isinstance(resp_data, dict):
                    return None
                # The one place gallery data enters the program, so nothing
                # downstream has to remember to clean what it prints. Failed
                # requests are the exception: see error_text.
                resp_data = cast(dict[str, object], strip_control_chars(resp_data))
                if cache_file:
                    write_cache_atomically(cache_file, resp_data)
                return resp_data
            except urllib.error.HTTPError as e:
                err = e
                if 500 <= e.code < 600:
                    retry_reason = f"returned HTTP status {e.code}"
                elif e.code == 429:
                    retry_reason = "rate limited (HTTP 429)"
                    ra = e.headers.get("Retry-After")
                    if ra and ra.strip().isdigit():
                        retry_after = min(float(ra.strip()), MAX_RETRY_AFTER_SECONDS)
            except (urllib.error.URLError, TimeoutError) as e:
                err = e
                # urllib wraps any OSError raised while connecting or sending into
                # URLError, so a refused or reset connection arrives here rather
                # than in the ConnectionError clause below, which only ever sees
                # failures raised while reading the response body.
                cause = getattr(e, "reason", None)
                reason = str(cause if cause is not None else e).lower()
                if (
                    isinstance(e, TimeoutError)
                    or isinstance(cause, TimeoutError)
                    or "timed out" in reason
                    or "timeout" in reason
                ):
                    retry_reason = "request timed out"
                elif isinstance(cause, ConnectionError):
                    retry_reason = "connection failed"
            except (
                json.JSONDecodeError,
                UnicodeDecodeError,
                http.client.HTTPException,
                ConnectionError,
            ) as e:
                err = e
                if isinstance(e, (json.JSONDecodeError, UnicodeDecodeError)):
                    retry_reason = "returned invalid or truncated JSON response"
                else:
                    retry_reason = "connection interrupted or incomplete read"
            # Deliberate last resort: every transient failure is classified above,
            # so anything left is unforeseen and must not abort a bulk update
            # midway. It is reported, without a retry_reason, as a plain failure.
            except Exception as e:  # noqa: BLE001
                err = e

            if retry_reason and attempt < max_retries:
                delay = retry_after if retry_after is not None else backoff
                console_print(
                    f"{Colors.YELLOW}Marketplace API {retry_reason}. Retrying in {delay}s... (attempt {attempt + 1}/{max_retries}){Colors.ENDC}",
                    file=sys.stderr,
                )
                if cancel_event is not None:
                    if cancel_event.wait(delay):
                        return None
                else:
                    time.sleep(delay)
                backoff *= 2.0
            else:
                console_print(
                    f"{Colors.RED}Failed to query marketplace API: {error_text(err)}{Colors.ENDC}",
                    file=sys.stderr,
                )
                break

    return None


# Gallery query flags: IncludeVersions (0x1) | IncludeCategoryAndTags (0x4) |
# IncludeVersionProperties (0x10). Without the category flag the response simply
# omits `categories`, which is what `info` reports.
GALLERY_QUERY_FLAGS = 0x1 | 0x4 | 0x10

# Search payload flags: IncludeFiles (0x2), IncludeVersionProperties (0x10),
# IncludeAssetUri (0x80), IncludeStatistics (0x100) and IncludeLatestVersionOnly
# (0x200). A search only needs summary fields; each hit is re-queried below for
# the full version list the eligibility filters consume.
GALLERY_SEARCH_FLAGS = 0x2 | 0x10 | 0x80 | 0x100 | 0x200


class _GallerySession:
    """In-memory per-ID metadata cache shared across installations in one run."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._entries: dict[
            tuple[str, str | None], dict[str, ExtensionMetadata | None]
        ] = {}
        self.cancel_event = threading.Event()

    def cancel(self) -> None:
        self.cancel_event.set()

    def lookup(
        self, service_url: str, token: str | None, ext_ids: Sequence[str]
    ) -> tuple[dict[str, ExtensionMetadata], list[str]]:
        key = (service_url, token)
        found: dict[str, ExtensionMetadata] = {}
        missing: list[str] = []
        with self._lock:
            bucket = self._entries.get(key)
            if bucket is None:
                return found, list(ext_ids)
            for ext_id in ext_ids:
                norm = ext_id.lower()
                if norm in bucket:
                    meta = bucket[norm]
                    if meta is not None:
                        found[norm] = meta
                else:
                    missing.append(ext_id)
        return found, missing

    def store(
        self,
        service_url: str,
        token: str | None,
        batch_ids: Sequence[str],
        returned: Mapping[str, ExtensionMetadata],
    ) -> None:
        key = (service_url, token)
        with self._lock:
            bucket = self._entries.setdefault(key, {})
            for ext_id in batch_ids:
                norm = ext_id.lower()
                bucket[norm] = returned.get(norm)


# Set and cleared on the main thread only; worker threads just read it.
_active_gallery_session: _GallerySession | None = None


@contextlib.contextmanager
def _gallery_session() -> Iterator[_GallerySession]:
    global _active_gallery_session
    previous = _active_gallery_session
    session = _GallerySession()
    _active_gallery_session = session
    try:
        yield session
    finally:
        _active_gallery_session = previous


def _current_gallery_session() -> _GallerySession | None:
    return _active_gallery_session


def query_marketplace_extensions(
    ext_ids: Sequence[str],
    service_url: str = DEFAULT_SERVICE_URL,
    token: str | None = None,
    failed_ids: list[str] | None = None,
) -> dict[str, ExtensionMetadata]:
    """Fetch gallery metadata for ext_ids, keyed by lowercase full ID.

    Without failed_ids, any batch that cannot be fetched raises
    GalleryQueryError. With it, the IDs of failed batches are appended there
    and the rest are still returned.
    """
    cleanup_stale_cache()
    if not ext_ids:
        return {}

    session = _current_gallery_session()
    extension_map: dict[str, ExtensionMetadata] = {}
    remaining_ids: Sequence[str] = ext_ids
    if session is not None:
        cached_map, remaining_ids = session.lookup(service_url, token, ext_ids)
        extension_map.update(cached_map)
        if not remaining_ids:
            return extension_map

    batch_failed: list[str] = []

    for batch in itertools.batched(remaining_ids, 50):
        criteria = [{"filterType": 8, "value": "Microsoft.VisualStudio.Code"}]
        for ext_id in batch:
            criteria.append({"filterType": 7, "value": ext_id})

        payload = {
            "filters": [
                {
                    "criteria": criteria,
                    "pageNumber": 1,
                    "pageSize": len(batch),
                    "sortBy": 0,
                    "sortOrder": 0,
                }
            ],
            "assetTypes": [],
            "flags": GALLERY_QUERY_FLAGS,
        }

        resp_data = _post_extension_query(payload, service_url, token=token)
        if resp_data is None:
            # A silently skipped batch would read as "these extensions do not
            # exist", so either the caller learns which IDs failed or it raises.
            if failed_ids is None:
                raise GalleryQueryError(
                    f"Could not query extension gallery at {service_url}."
                )
            batch_failed.extend(batch)
            continue

        batch_returned: dict[str, ExtensionMetadata] = {}
        results = resp_data.get("results", [])
        if results and isinstance(results, list):
            extensions = (
                results[0].get("extensions", []) if isinstance(results[0], dict) else []
            )
            if isinstance(extensions, list):
                for ext in extensions:
                    ident = extension_identity(ext)
                    if not ident.publisher or not ident.name:
                        continue
                    extension_map[ident.full_id] = ext
                    batch_returned[ident.full_id] = ext

        if session is not None:
            session.store(service_url, token, batch, batch_returned)

    if failed_ids is not None:
        failed_ids.extend(batch_failed)
    return extension_map


def query_marketplace_search(
    query_text: str,
    max_results: int = 15,
    target_platform: str | None = None,
    vscode_version: str | None = None,
    include_prerelease: bool = False,
    min_release_age: datetime.timedelta | None = None,
    extensions_config: Mapping[str, object] | None = None,
    cli_include_prerelease_override: bool = False,
    cli_min_release_age_override: bool = False,
    service_url: str = DEFAULT_SERVICE_URL,
    token: str | None = None,
) -> list[SearchResultItem]:
    cleanup_stale_cache()
    if not query_text:
        return []

    if target_platform is None:
        target_platform = get_local_target_platform()

    payload = {
        "filters": [
            {
                "criteria": [
                    {"filterType": 8, "value": "Microsoft.VisualStudio.Code"},
                    {"filterType": 10, "value": query_text},
                ],
                "pageNumber": 1,
                "pageSize": max_results,
                "sortBy": 0,
                "sortOrder": 0,
            }
        ],
        "assetTypes": [],
        "flags": GALLERY_SEARCH_FLAGS,
    }

    resp_data = _post_extension_query(payload, service_url, token=token)
    if resp_data is None:
        raise GalleryQueryError(f"Could not query extension gallery at {service_url}.")

    results = resp_data.get("results", [])
    if not results or not isinstance(results, list) or not isinstance(results[0], dict):
        return []

    extensions = results[0].get("extensions", [])
    if not extensions or not isinstance(extensions, list):
        return []

    identities = [extension_identity(ext) for ext in extensions]
    ext_ids = [i.full_id for i in identities if i.publisher and i.name]
    # Re-query each hit by ID instead of trusting the search payload: the
    # detail path is cached, batched, and identical to what install/update
    # consume, so eligibility filtering sees exactly the data those commands
    # see rather than whatever the search endpoint chose to include.
    # A failed detail batch falls back to the search payload below, so the
    # failed IDs are collected only to keep the query from raising.
    ext_details_map = query_marketplace_extensions(
        ext_ids, service_url=service_url, token=token, failed_ids=[]
    )

    search_results: list[SearchResultItem] = []
    for ext, ident in zip(extensions, identities, strict=True):
        if not ident.publisher or not ident.name:
            continue
        full_id = ident.full_id
        display_name = str(ext.get("displayName") or ident.name)
        description = str(ext.get("shortDescription") or "")

        # The by-ID details when the second query returned them, else whatever
        # the search payload itself carried.
        detailed = ext_details_map.get(full_id)
        full_versions = (detailed if detailed is not None else ext).get("versions", [])

        ext_cfg_val = extensions_config.get(full_id, {}) if extensions_config else {}
        ext_cfg: Mapping[str, object] = (
            ext_cfg_val if isinstance(ext_cfg_val, dict) else {}
        )
        skipped_val = ext_cfg.get("skip_versions", [])
        skipped_versions = skipped_val if isinstance(skipped_val, (list, tuple)) else []
        eff_include_prerelease, eff_min_age, _ = effective_ext_options(
            ext_cfg,
            include_prerelease,
            min_release_age,
            cli_include_prerelease_override=cli_include_prerelease_override,
            cli_min_release_age_override=cli_min_release_age_override,
        )

        compatible_versions = filter_versions(
            full_versions,
            target_platform,
            vscode_version=vscode_version,
            include_prerelease=eff_include_prerelease,
            skip_versions=skipped_versions,
        )

        latest_version = "unknown"
        eligible_version = "unknown"
        is_held_back = False

        if compatible_versions:
            latest_ver_obj = compatible_versions[0]
            latest_version = latest_ver_obj["version"]

            eligible_ver_obj = first_eligible_version(compatible_versions, eff_min_age)

            if eligible_ver_obj:
                eligible_version = eligible_ver_obj["version"]
                if eligible_ver_obj != latest_ver_obj:
                    is_held_back = True
            else:
                eligible_version = format_held_back(
                    next_eligible_wait(compatible_versions, eff_min_age)
                )
                is_held_back = True
        else:
            all_versions = full_versions
            # isinstance(list) first: a gallery that sent an object here is
            # truthy, and indexing it with 0 would raise before the shape check.
            if (
                isinstance(all_versions, list)
                and all_versions
                and isinstance(all_versions[0], dict)
            ):
                raw_latest = str(all_versions[0].get("version", "unknown"))
                if not eff_include_prerelease and is_prerelease(all_versions[0]):
                    eligible_version = "pre-release"
                    latest_version = raw_latest
                    is_held_back = True

        search_results.append(
            {
                "id": full_id,
                "publisher": ident.publisher,
                "name": ident.name,
                "displayName": display_name,
                "description": description,
                "latest": latest_version,
                "eligible": eligible_version,
                "is_held_back": is_held_back,
            }
        )

    return search_results


DEFAULT_VSIX_CACHE_MAX_AGE = "7d"

# A .part younger than this may be a concurrent run's download still in flight.
PARTIAL_DOWNLOAD_GRACE_SECONDS = 3600


class DownloadTarget(NamedTuple):
    directory: str
    is_private_temp: bool
    # The persistent package cache, where a package already downloaded - for
    # another editor, or by an earlier run - is installed again without a fetch.
    is_cache: bool = False


def vsix_cache_root() -> str | None:
    cache_dir = get_cache_dir()
    return os.path.join(cache_dir, "vsix") if cache_dir else None


def vsix_cache_dir_name(service_url: str) -> str:
    """Name a gallery's cache folder, e.g. 'open-vsx.org-5fdd8bc8'.

    The host says which gallery it is; the hash of the full URL keeps two
    galleries on one host apart, which the sanitized host alone could not.
    """
    digest = hashlib.sha256(service_url.encode("utf-8")).hexdigest()[:8]
    return f"{safe_filename_part(url_host(service_url), 'gallery')}-{digest}"


def resolve_vsix_cache_max_age(config: Mapping[str, object]) -> datetime.timedelta:
    age = resolve_option(None, config, "vsix_cache_max_age", DEFAULT_VSIX_CACHE_MAX_AGE)
    # A hand-edited junk value only costs the cache its custom lifetime; it is
    # no reason to refuse an install.
    try:
        return parse_age_threshold(age)
    except ValueError:
        return parse_age_threshold(DEFAULT_VSIX_CACHE_MAX_AGE)


def prune_vsix_cache(root: str, max_age: datetime.timedelta) -> tuple[int, int]:
    """Remove cached packages unused for max_age; return (files, bytes) freed.

    Reusing a package refreshes its mtime, so the age counts from last use and
    a version still being rolled out to several editors stays cached.
    """
    now = time.time()
    removed = 0
    freed = 0
    try:
        service_dirs = os.listdir(root)
    except OSError:
        return 0, 0
    for service in service_dirs:
        service_dir = os.path.join(root, service)
        if os.path.islink(service_dir) or not os.path.isdir(service_dir):
            continue
        try:
            names = os.listdir(service_dir)
        except OSError:
            continue
        for name in names:
            if name.endswith(".part"):
                keep_for = float(PARTIAL_DOWNLOAD_GRACE_SECONDS)
            elif name.endswith(".vsix"):
                keep_for = max_age.total_seconds()
            else:
                continue
            path = os.path.join(service_dir, name)
            with contextlib.suppress(OSError):
                st = os.lstat(path)
                if now - st.st_mtime < keep_for:
                    continue
                os.remove(path)
                removed += 1
                freed += st.st_size
    return removed, freed


def resolve_download_target(
    args: object, config: Mapping[str, object] | None, service_url: str = ""
) -> DownloadTarget:
    """Pick the directory .vsix downloads go to.

    Without an explicit --download-dir the files go into the private package
    cache, or failing that a fresh 0700 directory, rather than straight into the
    shared temp directory: the filenames are predictable, so a local attacker
    could otherwise pre-plant a symlink or swap the package between download and
    install. The cache is split per gallery, which can serve different files
    under the same name and version.
    """
    cfg = config or {}
    download_dir = resolve_option(
        getattr(args, "download_dir", None) if args else None,
        cfg,
        "download_dir",
        None,
    )
    # A blank --download-dir would silently mean the working directory, which
    # then keeps the .vsix files nobody asked it to keep.
    if download_dir is not None and str(download_dir).strip():
        return DownloadTarget(os.path.expanduser(str(download_dir)), False)
    root = vsix_cache_root()
    if root:
        max_age = resolve_vsix_cache_max_age(cfg)
        prune_vsix_cache(root, max_age)
        if max_age:
            service_dir = os.path.join(root, vsix_cache_dir_name(service_url))
            with contextlib.suppress(OSError):
                os.makedirs(service_dir, mode=0o700, exist_ok=True)
                return DownloadTarget(service_dir, False, is_cache=True)
    return DownloadTarget(tempfile.mkdtemp(prefix="code-extensions-"), True)


def discard_download_dir(directory: str, is_private_temp: bool) -> None:
    if is_private_temp:
        shutil.rmtree(directory, ignore_errors=True)


def is_reusable_package(filepath: str) -> bool:
    """Whether a cached file is a complete package worth installing as is.

    Downloads land under their final name only once complete, so this mainly
    guards against a file damaged on disk: anything else is fetched again.
    """
    try:
        return os.path.isfile(filepath) and zipfile.is_zipfile(filepath)
    except OSError:
        return False


class InstallJob(NamedTuple):
    display_id: str
    version: str
    platform: str
    url: str
    filepath: str
    force: bool = False


# Downloads run on the main thread while a worker installs finished packages, so
# both write to the terminal at once. Every line goes through console_print,
# which lifts the progress line out of the way and redraws it underneath.
_console_lock = threading.Lock()
_progress_line: str | None = None
_thread_log_prefix = threading.local()


@contextlib.contextmanager
def _scoped_log_prefix(prefix: str) -> Iterator[None]:
    prev: str = getattr(_thread_log_prefix, "prefix", "")
    _thread_log_prefix.prefix = prefix
    try:
        yield
    finally:
        _thread_log_prefix.prefix = prev


def console_print(message: str, file: TextIO | None = None) -> None:
    prefix: str = getattr(_thread_log_prefix, "prefix", "")
    if prefix and not message.startswith(prefix):
        message = f"{prefix}{message}"
    with _console_lock:
        if _progress_line is not None:
            sys.stdout.write("\r" + " " * display_width(_progress_line) + "\r")
            sys.stdout.flush()
        print(message, file=file or sys.stdout, flush=True)
        if _progress_line is not None:
            sys.stdout.write(_progress_line)
            sys.stdout.flush()


def set_progress_line(text: str | None) -> None:
    """Draw text as the live progress line, or end it with a newline (None)."""
    global _progress_line
    with _console_lock:
        if text is None:
            if _progress_line is not None:
                sys.stdout.write("\n")
        else:
            sys.stdout.write("\r" + text)
        sys.stdout.flush()
        _progress_line = text


class _DownloadCoordinator:
    """Coordinate shared .vsix downloads and cache eviction across installations."""

    def __init__(self) -> None:
        self._cond = threading.Condition()
        self._inflight: set[str] = set()
        self._active_users: dict[str, tuple[tuple[str, str], int]] = {}
        self._completed: dict[str, tuple[str, str]] = {}
        self._failed: dict[tuple[str, str, str, str | None], str] = {}
        self._failed_cached: set[str] = set()
        self._succeeded_cached: set[str] = set()
        self._cancelled = False

    def cancel(self) -> None:
        with self._cond:
            self._cancelled = True
            self._cond.notify_all()

    def _inc_active(self, path_key: str, source_id: tuple[str, str]) -> None:
        existing = self._active_users.get(path_key)
        if existing is not None and existing[0] == source_id:
            self._active_users[path_key] = (source_id, existing[1] + 1)
        else:
            self._active_users[path_key] = (source_id, 1)

    def _dec_active(self, path_key: str) -> None:
        existing = self._active_users.get(path_key)
        if existing is None:
            return
        if existing[1] <= 1:
            self._active_users.pop(path_key, None)
        else:
            self._active_users[path_key] = (existing[0], existing[1] - 1)

    def claim_download(
        self,
        filepath: str,
        reuse_existing: bool,
        service_url: str | None = None,
        url: str = "",
        token: str | None = None,
    ) -> tuple[str, str | None]:
        path_key = os.path.abspath(filepath)
        source_id = (service_url or "", url)
        fail_key = (path_key, service_url or "", url, token)
        with self._cond:
            while not self._cancelled and (
                path_key in self._inflight
                or (
                    path_key in self._active_users
                    and self._active_users[path_key][0] != source_id
                    and self._active_users[path_key][1] > 0
                )
            ):
                self._cond.wait()
            if self._cancelled:
                return "cancelled", None
            if self._completed.get(path_key) == source_id:
                self._inc_active(path_key, source_id)
                return "reused", None
            if fail_key in self._failed:
                return "failed", self._failed[fail_key]
            if reuse_existing and is_reusable_package(filepath):
                self._inc_active(path_key, source_id)
                return "cached", None
            if self._completed.get(path_key) != source_id:
                self._completed.pop(path_key, None)
            self._inflight.add(path_key)
            self._inc_active(path_key, source_id)
            return "download", None

    def finish_download(
        self,
        filepath: str,
        *,
        service_url: str | None = None,
        url: str = "",
        token: str | None = None,
        succeeded: bool = False,
        error: str | None = None,
    ) -> None:
        path_key = os.path.abspath(filepath)
        source_id = (service_url or "", url)
        with self._cond:
            self._inflight.discard(path_key)
            if succeeded:
                self._completed[path_key] = source_id
            else:
                self._dec_active(path_key)
                if error is not None:
                    self._failed[(path_key, service_url or "", url, token)] = error
            self._cond.notify_all()

    def release_file(self, filepath: str) -> None:
        path_key = os.path.abspath(filepath)
        with self._cond:
            self._dec_active(path_key)
            self._cond.notify_all()

    def record_cached_install_result(self, filepath: str, succeeded: bool) -> None:
        key = os.path.abspath(filepath)
        with self._cond:
            if succeeded:
                self._succeeded_cached.add(key)
            else:
                self._failed_cached.add(key)

    def cleanup_failed_cache_entries(self) -> None:
        with self._cond:
            to_remove = list(self._failed_cached - self._succeeded_cached)
        for path in to_remove:
            with contextlib.suppress(OSError):
                os.remove(path)


def install_vsix(
    code_binary: Sequence[str],
    job: InstallJob,
    cleanup: bool,
    prefix: str = "",
    ext_dir_lock: _RLockType | None = None,
    cancel_event: threading.Event | None = None,
) -> bool:
    """Install a downloaded .vsix with the code CLI; True on success.

    A child killed by Ctrl-C sets cancel_event, so the caller stops at once
    rather than racing the main thread's own cancel to the next queued job.
    """
    label = f"{Colors.CYAN}{job.display_id}{Colors.ENDC} v{Colors.GREEN}{job.version}{Colors.ENDC}"
    installed = False
    lock_cm: contextlib.AbstractContextManager[object] = (
        ext_dir_lock if ext_dir_lock is not None else contextlib.nullcontext()
    )
    try:
        cmd = [*code_binary, "--install-extension", job.filepath]
        if job.force:
            cmd.append("--force")
        with lock_cm:
            run_code_cmd(cmd, retries=0)
        console_print(f"{prefix}  {Colors.GREEN}✓{Colors.ENDC} Installed {label}.")
        installed = True
    except subprocess.CalledProcessError as e:
        if cancel_event is not None and is_interrupted_exit(e):
            cancel_event.set()
        console_print(
            f"{prefix}  {Colors.RED}✗ Installation of {job.display_id} failed: {(e.stderr or '').strip() or e}{Colors.ENDC}",
            file=sys.stderr,
        )
    # run_code_cmd raises OSError when the binary is missing or unexecutable.
    except OSError as e:
        console_print(
            f"{prefix}  {Colors.RED}✗ Installation of {job.display_id} failed: {e}{Colors.ENDC}",
            file=sys.stderr,
        )

    if cleanup and os.path.exists(job.filepath):
        with contextlib.suppress(OSError):
            os.remove(job.filepath)
    return installed


def download_and_install(
    code_binary: str | Sequence[str],
    jobs: Iterable[InstallJob],
    token: str | None = None,
    service_url: str | None = None,
    cleanup: bool = False,
    reuse_existing: bool = False,
    prefix: str = "",
    show_progress: bool | None = None,
    coordinator: _DownloadCoordinator | None = None,
    cancel_event: threading.Event | None = None,
    ext_dir_lock: _RLockType | None = None,
) -> list[str]:
    """Download each job's .vsix and install it with the code CLI.

    Shared by `install` and `update` so the two cannot drift. Downloads run one
    at a time per marketplace source while a worker thread installs each package
    as soon as it lands. Returns the display ids that failed to download or
    install. A failed download skips the install (the partial file is already
    removed by download_vsix); a failed install still removes the file when
    cleanup is set. With reuse_existing, a valid package already at a job's path
    is installed without downloading it again, and one that fails to install is
    removed so the next run fetches it afresh.
    """
    # Accept a raw string as well as a parsed list, like the other code-CLI
    # helpers, so callers cannot pass "code" and unpack it into characters.
    parsed_code_binary = parse_code_binary(code_binary)
    failures: list[str] = []
    worker_errors: list[BaseException] = []
    ready: queue.Queue[InstallJob | None] = queue.Queue()

    def installer() -> None:
        try:
            while (job := ready.get()) is not None:
                if cancel_event is not None and cancel_event.is_set():
                    # Ctrl-C reaches only the main thread: drop every job
                    # still queued instead of installing them one by one.
                    if coordinator is not None:
                        coordinator.release_file(job.filepath)
                    continue
                try:
                    ok = install_vsix(
                        parsed_code_binary,
                        job,
                        cleanup,
                        prefix=prefix,
                        ext_dir_lock=ext_dir_lock,
                        cancel_event=cancel_event,
                    )
                finally:
                    if coordinator is not None:
                        coordinator.release_file(job.filepath)
                if not ok:
                    failures.append(job.display_id)
                    if reuse_existing:
                        if coordinator is not None:
                            coordinator.record_cached_install_result(
                                job.filepath, False
                            )
                        else:
                            # Reusing a cached package refreshes its age, so one
                            # that fails to install would never leave the cache.
                            with contextlib.suppress(OSError):
                                os.remove(job.filepath)
                elif reuse_existing and coordinator is not None:
                    coordinator.record_cached_install_result(job.filepath, True)
        except BaseException as e:  # noqa: BLE001 - re-raised on the main thread
            worker_errors.append(e)

    def _run_download(job: InstallJob) -> None:
        console_print(
            f"{prefix}Downloading {Colors.CYAN}{job.display_id}{Colors.ENDC} v{Colors.GREEN}{job.version}{Colors.ENDC} ({job.platform})..."
        )
        download_vsix(
            job.url,
            job.filepath,
            token=token,
            service_url=service_url,
            show_progress=show_progress,
            cancel_event=cancel_event,
        )

    def _drain_ready() -> None:
        with contextlib.suppress(queue.Empty):
            while True:
                dropped = ready.get_nowait()
                if dropped is not None and coordinator is not None:
                    coordinator.release_file(dropped.filepath)

    def _drain_and_join() -> None:
        _drain_ready()
        ready.put(None)
        worker.join()
        _drain_ready()

    # Daemon, so a second Ctrl-C while waiting on an install still exits.
    worker = threading.Thread(target=installer, name="vsix-installer", daemon=True)
    worker.start()
    queued: set[str] = set()
    cancelled = False
    try:
        for job in jobs:
            if not worker.is_alive():
                break
            if cancel_event is not None and cancel_event.is_set():
                cancelled = True
                break
            # A second job for the same file would truncate it while the worker
            # installs it, or find it already removed by cleanup.
            if job.filepath in queued:
                continue
            queued.add(job.filepath)

            if coordinator is not None:
                status, err_msg = coordinator.claim_download(
                    job.filepath,
                    reuse_existing,
                    service_url=service_url,
                    url=job.url,
                    token=token,
                )
                if status == "cancelled":
                    cancelled = True
                    break
                if status in ("cached", "reused"):
                    with contextlib.suppress(OSError):
                        os.utime(job.filepath)
                    console_print(
                        f"{prefix}Using cached {Colors.CYAN}{job.display_id}{Colors.ENDC} v{Colors.GREEN}{job.version}{Colors.ENDC} ({job.platform})."
                    )
                    ready.put(job)
                    continue
                if status == "failed":
                    console_print(
                        f"{prefix}{Colors.RED}✗ Download of {job.display_id} failed: {err_msg}{Colors.ENDC}",
                        file=sys.stderr,
                    )
                    failures.append(job.display_id)
                    continue
                succeeded = False
                permanent_err: str | None = None
                dl_cancelled = False
                try:
                    # download_vsix holds the source lock and checks the
                    # cancel event once it has it.
                    _run_download(job)
                    succeeded = True
                except _DownloadCancelled:
                    dl_cancelled = True
                except DOWNLOAD_ERRORS as e:
                    if _is_permanent_download_error(e):
                        permanent_err = error_text(e)
                    console_print(
                        f"{prefix}{Colors.RED}✗ Download of {job.display_id} failed: {error_text(e)}{Colors.ENDC}",
                        file=sys.stderr,
                    )
                    failures.append(job.display_id)
                finally:
                    coordinator.finish_download(
                        job.filepath,
                        service_url=service_url,
                        url=job.url,
                        token=token,
                        succeeded=succeeded,
                        error=permanent_err
                        if (not succeeded and not dl_cancelled)
                        else None,
                    )
                if dl_cancelled:
                    cancelled = True
                    break
                if not succeeded:
                    continue
                ready.put(job)
                continue

            if reuse_existing and is_reusable_package(job.filepath):
                # Refresh the mtime the cache ages packages by.
                with contextlib.suppress(OSError):
                    os.utime(job.filepath)
                console_print(
                    f"{prefix}Using cached {Colors.CYAN}{job.display_id}{Colors.ENDC} v{Colors.GREEN}{job.version}{Colors.ENDC} ({job.platform})."
                )
                ready.put(job)
                continue
            try:
                _run_download(job)
            except _DownloadCancelled:
                cancelled = True
                break
            except DOWNLOAD_ERRORS as e:
                console_print(
                    f"{prefix}{Colors.RED}✗ Download of {job.display_id} failed: {error_text(e)}{Colors.ENDC}",
                    file=sys.stderr,
                )
                failures.append(job.display_id)
                continue
            ready.put(job)

        if cancelled or not worker.is_alive():
            _drain_and_join()
        else:
            ready.put(None)
            worker.join()
            _drain_ready()
    except BaseException:
        # Interrupted, possibly while waiting on the last installs: drop the
        # queued ones and wait for the worker, since the caller is about to
        # delete the download directory. The same Ctrl-C reaches the running
        # `code` child, so that install is cut short and reported as failed.
        _drain_and_join()
        raise

    if worker_errors:
        raise worker_errors[0]
    return failures


_DEFAULT_DATA_FOLDERS: dict[str, str] = {
    "code": ".vscode",
    "code-insiders": ".vscode-insiders",
    "code-exploration": ".vscode-exploration",
    "codium": ".vscode-oss",
    "vscodium": ".vscode-oss",
    "codium-insiders": ".vscodium-insiders",
    "antigravity-ide": ".antigravity-ide",
    "cursor": ".cursor",
    "windsurf": ".windsurf",
}


def _extract_extensions_dir_arg(code_binary: Sequence[str]) -> str | None:
    """Return --extensions-dir from a parsed binary command, if specified."""
    args = list(code_binary[1:])
    for i, token in enumerate(args):
        if token == "--extensions-dir" and i + 1 < len(args):
            val = args[i + 1].strip()
            if val:
                return os.path.expanduser(val)
        elif token.startswith("--extensions-dir="):
            val = token.split("=", 1)[1].strip()
            if val:
                return os.path.expanduser(val)
    return None


def _data_folder_from_product_json(executable: str) -> str | None:
    """Read dataFolderName from product.json adjacent to the editor executable."""
    resolved = shutil.which(executable) or os.path.expanduser(executable)
    real = os.path.realpath(resolved)
    cur = os.path.dirname(real)
    for _ in range(4):
        for res_dir in ("resources", "Resources"):
            product_path = os.path.join(cur, res_dir, "app", "product.json")
            if os.path.isfile(product_path):
                try:
                    with open(product_path, encoding="utf-8") as f:
                        data = json.load(f)
                except (OSError, ValueError):
                    return None
                if isinstance(data, dict):
                    folder = data.get("dataFolderName")
                    if isinstance(folder, str) and folder.strip():
                        return folder.strip()
                return None
        parent = os.path.dirname(cur)
        if parent == cur:
            break
        cur = parent
    return None


def resolve_extensions_dir(
    code_binary: Sequence[str], configured_dir: str | None = None
) -> str | None:
    """Determine the extensions directory containing extensions.json."""
    if configured_dir and configured_dir.strip():
        return os.path.expanduser(configured_dir.strip())
    from_arg = _extract_extensions_dir_arg(code_binary)
    if from_arg:
        return from_arg
    if not code_binary:
        return None
    folder = _data_folder_from_product_json(code_binary[0])
    if folder is None:
        base = os.path.basename(code_binary[0]).lower()
        for suffix in (".exe", ".cmd", ".bat"):
            base = base.removesuffix(suffix)
        folder = _DEFAULT_DATA_FOLDERS.get(base)
    if folder:
        return os.path.expanduser(os.path.join("~", folder, "extensions"))
    return None


_ext_dir_locks_guard = threading.Lock()
_ext_dir_locks: dict[str, threading.RLock] = {}


def get_extensions_dir_lock(
    code_binary: Sequence[str], configured_dir: str | None = None
) -> threading.RLock:
    """Return a per-extensions-dir lock so mutating CLI calls never race on extensions.json."""
    ext_dir = resolve_extensions_dir(code_binary, configured_dir)
    key = (
        f"dir:{os.path.realpath(ext_dir)}"
        if ext_dir
        else f"bin:{' '.join(code_binary)}"
    )
    with _ext_dir_locks_guard:
        lock = _ext_dir_locks.get(key)
        if lock is None:
            lock = threading.RLock()
            _ext_dir_locks[key] = lock
        return lock


def _read_extensions_json(
    code_binary: Sequence[str], configured_extensions_dir: str | None
) -> tuple[str, list[object]] | None:
    """Load extensions.json, or None when it cannot be located or parsed.

    A missing directory or file is silent: there is then no auto-update state
    to preserve. A file that exists but cannot be read is worth a warning.
    """
    ext_dir = resolve_extensions_dir(code_binary, configured_extensions_dir)
    if not ext_dir:
        return None
    ext_json_path = os.path.join(ext_dir, "extensions.json")
    if not os.path.isfile(ext_json_path):
        return None
    try:
        with open(ext_json_path, encoding="utf-8") as f:
            entries = json.load(f)
    except (OSError, ValueError) as e:
        print(
            f"{Colors.YELLOW}Warning: Failed to read '{ext_json_path}': {e}{Colors.ENDC}",
            file=sys.stderr,
        )
        return None
    if not isinstance(entries, list):
        print(
            f"{Colors.YELLOW}Warning: Unexpected format in '{ext_json_path}'; auto-update state is not preserved.{Colors.ENDC}",
            file=sys.stderr,
        )
        return None
    return ext_json_path, entries


def _matching_metadata(
    entries: Sequence[object], ext_ids: Iterable[str]
) -> Iterator[tuple[str, dict[str, object] | None]]:
    """Yield (id, metadata) for each extensions.json entry among ext_ids."""
    target_ids = {eid.strip().lower() for eid in ext_ids if eid.strip()}
    for entry in entries:
        if not isinstance(entry, dict):
            continue
        ident = entry.get("identifier")
        if not isinstance(ident, dict):
            continue
        ext_id = str(ident.get("id") or "").strip().lower()
        if ext_id in target_ids:
            metadata = entry.get("metadata")
            yield ext_id, metadata if isinstance(metadata, dict) else None


def auto_updating_extensions(
    code_binary: Sequence[str],
    ext_ids: Sequence[str],
    configured_extensions_dir: str | None = None,
) -> set[str]:
    """Return the lowercased ids among ext_ids installed with auto-update on.

    VS Code records a disabled auto-update as metadata.pinned=true in
    extensions.json; any other value means the extension auto-updates.
    """
    if not ext_ids:
        return set()
    loaded = _read_extensions_json(code_binary, configured_extensions_dir)
    if loaded is None:
        return set()
    return {
        ext_id
        for ext_id, metadata in _matching_metadata(loaded[1], ext_ids)
        if not (metadata and metadata.get("pinned") is True)
    }


def restore_auto_update(
    code_binary: Sequence[str],
    ext_ids: Iterable[str],
    configured_extensions_dir: str | None = None,
    prefix: str = "",
    ext_dir_lock: _RLockType | None = None,
) -> int:
    """Clear metadata.pinned in extensions.json for the given extensions.

    Installing a .vsix makes VS Code pin the extension, turning its built-in
    auto-update off. For extensions that auto-updated before the install,
    setting pinned=false undoes that, matching VS Code's own "Enable Auto
    Update" action. Returns the number of unpinned entries.
    """
    ext_ids = list(ext_ids)
    if not ext_ids:
        return 0
    lock = ext_dir_lock or get_extensions_dir_lock(
        code_binary, configured_extensions_dir
    )
    with lock:
        loaded = _read_extensions_json(code_binary, configured_extensions_dir)
        if loaded is None:
            return 0
        ext_json_path, entries = loaded

        unpinned = 0
        for _, metadata in _matching_metadata(entries, ext_ids):
            if metadata and metadata.get("pinned") is True:
                metadata["pinned"] = False
                unpinned += 1

        if unpinned > 0:
            tmp_path = f"{ext_json_path}.{os.getpid()}.{threading.get_ident()}.tmp"
            replaced = False
            try:
                mode = os.stat(ext_json_path).st_mode & 0o777
                with open(tmp_path, "w", encoding="utf-8") as f:
                    json.dump(entries, f, separators=(",", ":"))
                if os.name != "nt":
                    with contextlib.suppress(OSError):
                        os.chmod(tmp_path, mode)
                os.replace(tmp_path, ext_json_path)
                replaced = True
            except OSError as e:
                console_print(
                    f"{prefix}{Colors.YELLOW}Warning: Failed to write '{ext_json_path}': {e}{Colors.ENDC}",
                    file=sys.stderr,
                )
                return 0
            finally:
                if not replaced:
                    with contextlib.suppress(OSError):
                        os.remove(tmp_path)
            console_print(
                f"{prefix}  {Colors.GREEN}✓{Colors.ENDC} Restored auto-update for {unpinned} extension(s)."
            )

        return unpinned


def open_for_download(filepath: str) -> int:
    """Open a download target for writing, refusing to follow a symlink."""
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC
    flags |= getattr(os, "O_NOFOLLOW", 0)
    flags |= getattr(os, "O_BINARY", 0)
    return os.open(filepath, flags, 0o600)


def download_vsix(
    url: str,
    filepath: str,
    token: str | None = None,
    service_url: str | None = None,
    show_progress: bool | None = None,
    cancel_event: threading.Event | None = None,
) -> None:
    parent = os.path.dirname(filepath)
    if parent:
        os.makedirs(parent, exist_ok=True)
    effective_show_progress = (
        sys.stdout.isatty() if show_progress is None else show_progress
    )

    # The download host comes from the gallery response, not from the configured
    # service, so it is only trusted with the token when it is the service itself,
    # or Open VSX for a token that is meant for it. Anything else - a CDN, a
    # redirector, a host a compromised response named - is served anonymously. The
    # scheme and port count too, or an http:// URL for a trusted host would send
    # the token in clear text. Redirects are handled by
    # _AuthStrippingRedirectHandler; this covers the first hop.
    origin = url_origin(url)
    from_service = (
        origin is not None
        and bool(origin[1])
        and origin == url_origin(service_url or "")
    )
    to_open_vsx = is_secure_open_vsx_url(url)
    open_vsx_token = service_url is None or is_secure_open_vsx_url(service_url)
    if not from_service and not (to_open_vsx and open_vsx_token):
        token = None
    # Another gallery may leave its packages on Open VSX: its own token stays
    # behind, but OVSX_PAT is for that host.
    if not token and to_open_vsx:
        token = given_token(os.environ.get("OVSX_PAT"))

    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"
    }
    if token:
        headers["Authorization"] = f"Bearer {token}"

    req = urllib.request.Request(
        url,
        headers=headers,
    )

    with get_marketplace_source_lock(service_url, url):
        if cancel_event is not None and cancel_event.is_set():
            raise _DownloadCancelled()
        with _url_opener.open(req, timeout=30) as response:
            content_encoding = response.headers.get("Content-Encoding", "").lower()
            total_size_hdr = response.headers.get("Content-Length")
            total_size: int | None = None
            if total_size_hdr:
                try:
                    total_size = int(total_size_hdr)
                except ValueError:
                    total_size = None

            # Marketplace serves /vspackage gzip-encoded; decompress as we go rather
            # than holding both the compressed and expanded package in memory.
            decompressor = None
            if content_encoding == "gzip":
                decompressor = zlib.decompressobj(16 + zlib.MAX_WBITS)
            elif content_encoding == "deflate":
                decompressor = zlib.decompressobj()

            bytes_read = 0
            bytes_written = 0
            chunk_size = 32768
            ok = False

            # The package only appears under its final name once complete, so a
            # killed run cannot leave a truncated file for the cache to reuse.
            part_path = f"{filepath}.{os.getpid()}.{threading.get_ident()}.part"
            fd = open_for_download(part_path)
            try:
                with os.fdopen(fd, "wb") as f:

                    def emit(data: bytes) -> None:
                        nonlocal bytes_written
                        if not data:
                            return
                        bytes_written += len(data)
                        if bytes_written > MAX_VSIX_BYTES:
                            raise ValueError(
                                f"package exceeds the {MAX_VSIX_BYTES // (1024 * 1024)}MB limit"
                            )
                        f.write(data)

                    while True:
                        if cancel_event is not None and cancel_event.is_set():
                            raise _DownloadCancelled()
                        chunk = response.read(chunk_size)
                        if not chunk:
                            break
                        if cancel_event is not None and cancel_event.is_set():
                            raise _DownloadCancelled()
                        bytes_read += len(chunk)
                        emit(decompressor.decompress(chunk) if decompressor else chunk)
                        report_download_progress(
                            effective_show_progress, bytes_read, total_size
                        )

                    if decompressor:
                        emit(decompressor.flush())
                    # read(size) reports a dropped connection as a normal end of
                    # file, so completeness has to be checked here.
                    if total_size is not None and bytes_read < total_size:
                        raise TruncatedDownloadError(
                            f"connection closed after {bytes_read} of {total_size} bytes"
                        )
                    if decompressor and not decompressor.eof:
                        raise TruncatedDownloadError(
                            "connection closed before the end of the compressed package"
                        )
                os.replace(part_path, filepath)
                ok = True
            finally:
                # Close the progress line either way, so what follows - the next
                # download or an error - starts on a line of its own.
                if effective_show_progress:
                    set_progress_line(None)
                if not ok:
                    # Never leave a truncated package behind for `--install-extension`.
                    with contextlib.suppress(OSError):
                        os.remove(part_path)


def report_download_progress(
    show_progress: bool, bytes_read: int, total_size: int | None
) -> None:
    if not show_progress:
        return
    read_mb = bytes_read / (1024 * 1024)
    if total_size and total_size > 0:
        # Content-Length can understate the body (a re-encoding proxy), so
        # clamp percent and the bar rather than drawing >100% or a bar wider
        # than its frame.
        percent = min(100, (bytes_read * 100) // total_size)
        bar_len = 30
        filled_len = min(bar_len, round(bar_len * bytes_read / float(total_size)))
        bar = "=" * filled_len + " " * (bar_len - filled_len)
        total_mb = total_size / (1024 * 1024)
        set_progress_line(f"  [{bar}] {percent}% ({read_mb:.2f}MB / {total_mb:.2f}MB)")
    else:
        set_progress_line(f"  Downloaded: {read_mb:.2f}MB")


# Final byte of a CSI escape sequence (ESC '[' <byte>) for the arrow keys.
CSI_ARROW_KEYS = {"A": "up", "B": "down", "C": "right", "D": "left"}


def get_key() -> str | None:
    if not HAS_TTY:
        return None
    import select
    import termios
    import tty

    fd = sys.stdin.fileno()
    old_settings = termios.tcgetattr(fd)
    try:
        tty.setraw(fd)
        rlist, _, _ = select.select([fd], [], [], None)
        if not rlist:
            return None
        b = os.read(fd, 1)
        if not b:
            return None
        # A non-ASCII keystroke arrives as several bytes; decoding only the first
        # one yields "" and silently swallows the key.
        lead = b[0]
        if lead >= 0x80:
            if lead >= 0xF0:
                extra = 3
            elif lead >= 0xE0:
                extra = 2
            elif lead >= 0xC0:
                extra = 1
            else:
                extra = 0
            for _ in range(extra):
                rlist, _, _ = select.select([fd], [], [], 0.05)
                if not rlist:
                    break
                more = os.read(fd, 1)
                if not more:
                    break
                b += more
        ch = b.decode("utf-8", errors="ignore")
        if ch == "\x1b":
            rlist, _, _ = select.select([fd], [], [], 0.05)
            if rlist:
                b2 = os.read(fd, 1)
                ch2 = b2.decode("utf-8", errors="ignore") if b2 else ""
                if ch2 == "[":
                    rlist, _, _ = select.select([fd], [], [], 0.05)
                    if rlist:
                        b3 = os.read(fd, 1)
                        ch3 = b3.decode("utf-8", errors="ignore") if b3 else ""
                        if ch3 in CSI_ARROW_KEYS:
                            return CSI_ARROW_KEYS[ch3]
            return "esc"
        elif ch in ("\r", "\n"):
            return "enter"
        elif ch == " ":
            return "space"
        elif ch == "\x03":
            return "ctrl+c"
        # Terminals send DEL for Backspace; some (and Ctrl-H) send BS.
        elif ch in ("\x7f", "\x08"):
            return "backspace"
        else:
            return ch
    finally:
        termios.tcsetattr(fd, termios.TCSADRAIN, old_settings)


def display_width(text: object) -> int:
    clean_text = ANSI_ESCAPE.sub("", str(text))
    w = 0
    for ch in clean_text:
        if unicodedata.east_asian_width(ch) in ("F", "W"):
            w += 2
        else:
            w += 1
    return w


def truncate(text: object, width: int) -> str:
    text_str = str(text)
    if width <= 0:
        return ""
    if display_width(text_str) <= width:
        return text_str

    current_w = 0
    chars: list[str] = []
    for ch in text_str:
        ch_w = 2 if unicodedata.east_asian_width(ch) in ("F", "W") else 1
        if current_w + ch_w > width:
            while chars and (current_w + 1 > width):
                popped = chars.pop()
                current_w -= (
                    2 if unicodedata.east_asian_width(popped) in ("F", "W") else 1
                )
            chars.append("…")
            break
        chars.append(ch)
        current_w += ch_w
    return "".join(chars)


def fit_column(text: object, width: int) -> str:
    t = truncate(text, width)
    dw = display_width(t)
    if dw < width:
        return t + " " * (width - dw)
    return t


def format_action_bar(items: Sequence[tuple[str, str, str]]) -> str:
    formatted = []
    for keys_str, action_name, color_code in items:
        formatted.append(
            f"[{color_code}{Colors.BOLD}{keys_str}{Colors.ENDC}] {action_name}"
        )
    return f"{Colors.BOLD}Actions:{Colors.ENDC} " + "   ".join(formatted)


def prompt_yes_no(
    question: str, default: bool = False, *, raise_on_interrupt: bool = False
) -> bool:
    suffix = " [Y/n] " if default else " [y/N] "
    try:
        reply = input(f"{Colors.YELLOW}{question}{suffix}{Colors.ENDC}").strip().lower()
        if not reply:
            return default
        return reply.startswith("y")
    except KeyboardInterrupt:
        print()
        if raise_on_interrupt:
            raise
        return False
    except EOFError:
        print()
        return False


def print_installation_header(
    target: InstallationTarget, index: int, total: int
) -> None:
    if total <= 1:
        return
    if index > 0:
        print()
    label = target.name or f"installation #{index + 1}"
    print(f"{Colors.BOLD}{Colors.BLUE}==> Installation: {label}{Colors.ENDC}")


class _DaemonTasks[T]:
    """Callables started on daemon threads now, their results collected later.

    Daemon threads let a second Ctrl-C exit at once instead of blocking on
    ThreadPoolExecutor's non-daemon atexit join. Each thread keeps the log
    prefix of the thread that started it.
    """

    def __init__(self, callables: Sequence[Callable[[], T]]) -> None:
        self._results: list[T | None] = [None] * len(callables)
        self._errors: list[BaseException | None] = [None] * len(callables)
        inherited_prefix: str = getattr(_thread_log_prefix, "prefix", "")

        def _worker(idx: int, fn: Callable[[], T]) -> None:
            with _scoped_log_prefix(inherited_prefix):
                try:
                    self._results[idx] = fn()
                except BaseException as e:  # noqa: BLE001 - re-raised by join()
                    self._errors[idx] = e

        self._threads = [
            threading.Thread(
                target=_worker, args=(i, fn), name=f"ce-worker-{i}", daemon=True
            )
            for i, fn in enumerate(callables)
        ]
        for th in self._threads:
            th.start()

    def join(self, on_interrupt: Callable[[], None] | None = None) -> list[T]:
        """Wait for every callable; re-raise the first error, else the results.

        On Ctrl-C, on_interrupt runs (to tell the workers to stop) and the
        workers are still waited for before the KeyboardInterrupt propagates.
        """
        try:
            for th in self._threads:
                th.join()
        except KeyboardInterrupt:
            if on_interrupt is not None:
                on_interrupt()
            # A worker blocked in a network read only sees the cancel when the
            # read returns (up to its 30s timeout). Say so; the threads are
            # daemons, so a second Ctrl-C ends the process at once.
            self._threads[0].join(timeout=0.5)
            if any(th.is_alive() for th in self._threads):
                console_print(
                    f"{Colors.YELLOW}Stopping... waiting for running requests to finish (press Ctrl-C again to quit now).{Colors.ENDC}",
                    file=sys.stderr,
                )
            for th in self._threads:
                th.join()
            raise
        for err in self._errors:
            if err is not None:
                raise err
        return cast(list[T], self._results)


def _run_daemon_tasks[T](
    callables: Sequence[Callable[[], T]],
    on_interrupt: Callable[[], None] | None = None,
) -> list[T]:
    """Run callables concurrently and return their results in order.

    A single callable runs on the calling thread, so Ctrl-C reaches it
    directly, as it did before installations ran in parallel.
    """
    if len(callables) == 1:
        try:
            return [callables[0]()]
        except KeyboardInterrupt:
            if on_interrupt is not None:
                on_interrupt()
            raise
    if not callables:
        return []
    return _DaemonTasks(callables).join(on_interrupt)


def _prefetch_installed_and_version(ctx: ExecutionContext) -> dict[str, str]:
    """Fetch installed extensions and (when enabled) VS Code version in parallel."""
    if ctx.no_code_version_check:
        return get_installed_extensions(ctx.code_binary)
    version_probe = _DaemonTasks([lambda: ctx.vscode_version])
    installed = get_installed_extensions(ctx.code_binary)
    version_probe.join()
    return installed


class _ExecutionPlan(NamedTuple):
    label: str
    ctx: ExecutionContext
    target: DownloadTarget
    jobs: list[InstallJob]
    auto_updating: set[str]
    pre_failures: list[str]
    unchecked: list[str]
    error_verb: str


def _installation_label(target: InstallationTarget, index: int) -> str:
    return target.name or f"installation #{index + 1}"


def _installation_prefix(label: str, labelled: bool) -> str:
    """Prefix for worker output; with a single installation there is none."""
    return f"[{Colors.BLUE}{label}{Colors.ENDC}] " if labelled else ""


def _record_target_error(
    err: BaseException, label: str, labelled: bool, failed_targets: list[str]
) -> None:
    """Note an installation whose fetch failed; with only one, re-raise it.

    A single installation fails the way a command always has: main reports a
    GalleryQueryError and a SystemExit keeps its code.
    """
    if not labelled:
        raise err
    if isinstance(err, GalleryQueryError):
        print(f"{Colors.RED}Error ({label}): {err}{Colors.ENDC}", file=sys.stderr)
    failed_targets.append(label)


def _exit_if_failed(failed_targets: Sequence[str], labelled: bool) -> None:
    if not failed_targets:
        return
    if labelled:
        print(
            f"\n{Colors.RED}✗ Failed for installation(s): {', '.join(failed_targets)}.{Colors.ENDC}",
            file=sys.stderr,
        )
    sys.exit(1)


def _run_parallel_fetch[T](
    targets: Sequence[InstallationTarget],
    fn: Callable[[InstallationTarget], T],
    session: _GallerySession | None = None,
) -> list[T]:
    """Run a Phase 1 discovery function across targets with clean Ctrl-C abort."""
    labelled = len(targets) > 1
    callables: list[Callable[[], T]] = []
    for idx, target in enumerate(targets):
        prefix = _installation_prefix(_installation_label(target, idx), labelled)

        def _task(t: InstallationTarget = target, p: str = prefix) -> T:
            with _scoped_log_prefix(p):
                return fn(t)

        callables.append(_task)

    return _run_daemon_tasks(
        callables,
        on_interrupt=session.cancel if session is not None else None,
    )


def _run_install_plans(plans: Sequence[_ExecutionPlan], labelled: bool) -> list[str]:
    """Execute download/install plans across installations in parallel.

    Returns the labels of installations that had any failure or unchecked
    extensions. Discards every plan's private temp directory before returning.
    """
    coordinator = _DownloadCoordinator()
    show_progress = False if len(plans) > 1 else None
    cancel_event = threading.Event()
    failed_by_label: dict[str, bool] = {
        p.label: bool(p.pre_failures or p.unchecked) for p in plans
    }

    def run_one(plan: _ExecutionPlan) -> None:
        prefix = _installation_prefix(plan.label, labelled)
        ext_dir_lock = get_extensions_dir_lock(
            plan.ctx.code_binary, plan.ctx.extensions_dir
        )
        failures = list(plan.pre_failures)

        def restore() -> None:
            # An explicit version is a deliberate pin, so only the extensions
            # that were auto-updating get that state back. One that was never
            # reached is still unpinned, which makes this a no-op for it.
            failed_set = set(failures)
            restore_auto_update(
                plan.ctx.code_binary,
                [
                    job.display_id
                    for job in plan.jobs
                    if job.display_id.lower() in plan.auto_updating
                    and job.display_id not in failed_set
                ],
                plan.ctx.extensions_dir,
                prefix=prefix,
                ext_dir_lock=ext_dir_lock,
            )

        try:
            failures += download_and_install(
                plan.ctx.code_binary,
                plan.jobs,
                token=plan.ctx.token,
                service_url=plan.ctx.service_url,
                cleanup=plan.target.is_private_temp,
                reuse_existing=plan.target.is_cache,
                prefix=prefix,
                show_progress=show_progress,
                coordinator=coordinator,
                cancel_event=cancel_event,
                ext_dir_lock=ext_dir_lock,
            )
        except BaseException as e:
            # The next run would take the pins VS Code just set for the user's
            # own choice, so undo them for what was installed. After a second
            # Ctrl-C an install may still hold the lock: do not wait for it.
            timeout = INTERRUPT_LOCK_TIMEOUT if isinstance(e, KeyboardInterrupt) else -1
            if ext_dir_lock.acquire(timeout=timeout):
                try:
                    restore()
                finally:
                    ext_dir_lock.release()
            raise
        finally:
            # An exit or Ctrl-C mid-batch must not leak the private temp
            # directory; `clean` is a backstop, not the plan.
            discard_download_dir(plan.target.directory, plan.target.is_private_temp)

        restore()
        if failures:
            console_print(
                f"{prefix}{Colors.RED}✗ {len(failures)} of the {'requested' if plan.error_verb == 'install' else 'selected'} extension(s) failed to {plan.error_verb}.{Colors.ENDC}",
                file=sys.stderr,
            )
            failed_by_label[plan.label] = True

    def _cancel() -> None:
        cancel_event.set()
        coordinator.cancel()

    try:
        _run_daemon_tasks([partial(run_one, plan) for plan in plans], _cancel)
    finally:
        coordinator.cleanup_failed_cache_entries()
    if cancel_event.is_set():
        # A `code` child died of Ctrl-C without the main thread seeing it, and
        # every queued job was dropped: abort rather than report a partial run.
        raise KeyboardInterrupt
    return [p.label for p in plans if failed_by_label[p.label]]


def _parse_install_specs(
    args: argparse.Namespace,
) -> tuple[list[tuple[str, str | None]], list[str]]:
    target_specs = list(args.extensions or [])
    file_option = getattr(args, "file", None)
    if file_option:
        file_path = os.path.expanduser(file_option)
        if not os.path.isfile(file_path):
            print(
                f"{Colors.RED}Error: File '{file_option}' not found.{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)
        try:
            with open(file_path, encoding="utf-8") as f:
                for line in f:
                    line = line.strip()
                    if line and not line.startswith("#"):
                        target_specs.append(line)
        except (OSError, UnicodeDecodeError) as e:
            print(
                f"{Colors.RED}Error reading file '{file_option}': {e}{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)

    if not target_specs:
        print(
            f"{Colors.RED}Error: No extension ID(s) provided. Specify extension ID(s) or pass -f/--file.{Colors.ENDC}",
            file=sys.stderr,
        )
        sys.exit(1)

    parsed_targets: list[tuple[str, str | None]] = []
    failures: list[str] = []
    seen_ids: set[str] = set()
    for spec in target_specs:
        spec = spec.strip()
        if "@" in spec:
            ext_id, req_ver = spec.rsplit("@", 1)
            # A trailing '@' pins nothing. filter_versions tests the pin with
            # 'is not None', so leaving it as '' would match no version and turn
            # 'publisher.name@' into 'no compatible version found'.
            req_ver = req_ver.strip() or None
        else:
            ext_id, req_ver = spec, None
        ext_id_lower = ext_id.strip().lower()
        if not is_valid_extension_id(ext_id_lower):
            print(
                f"{Colors.RED}Error: Invalid extension ID '{spec}'. Expected format 'publisher.name' or 'publisher.name@version'.{Colors.ENDC}",
                file=sys.stderr,
            )
            failures.append(ext_id_lower)
            continue
        # One job per extension: two would download to the same file, the
        # second truncating it while the first is being installed.
        if ext_id_lower in seen_ids:
            print(
                f"{Colors.YELLOW}Ignoring '{spec}': '{ext_id_lower}' is already requested.{Colors.ENDC}"
            )
            continue
        seen_ids.add(ext_id_lower)
        parsed_targets.append((ext_id_lower, req_ver))

    if not parsed_targets:
        # Every spec was rejected, so exit non-zero: a script that pipes a list
        # of ids in has otherwise no way to tell this from a successful install.
        print("No valid extensions specified for installation.", file=sys.stderr)
        sys.exit(1)

    return parsed_targets, failures


def _build_install_jobs(
    args: argparse.Namespace,
    ctx: ExecutionContext,
    parsed_targets: Sequence[tuple[str, str | None]],
    marketplace_data: Mapping[str, ExtensionMetadata],
    unchecked: Sequence[str],
    installed_exts: Mapping[str, str],
    download_dir_resolved: str,
    initial_failures: Sequence[str],
    *,
    raise_on_interrupt: bool = False,
) -> tuple[list[InstallJob], set[str], list[str]]:
    jobs: list[InstallJob] = []
    unpinned_candidate_ids: set[str] = set()
    failures: list[str] = list(initial_failures)
    for ext_id, req_ver in parsed_targets:
        if ext_id in unchecked:
            print(
                f"{Colors.RED}✗ Could not query extension gallery for '{ext_id}'.{Colors.ENDC}",
                file=sys.stderr,
            )
            failures.append(ext_id)
            continue
        ext_obj = marketplace_data.get(ext_id)
        if not ext_obj:
            print(
                f"{Colors.RED}✗ Extension '{ext_id}' not found on extension gallery.{Colors.ENDC}",
                file=sys.stderr,
            )
            failures.append(ext_id)
            continue

        ident = extension_identity(ext_obj)
        full_id = ident.full_id

        ext_cfg_val = ctx.extensions_config.get(full_id, {})
        ext_cfg: Mapping[str, object] = (
            ext_cfg_val if isinstance(ext_cfg_val, dict) else {}
        )
        eff_include_prerelease, eff_min_age, eff_min_age_str = effective_ext_options(
            ext_cfg,
            ctx.include_prerelease,
            ctx.min_release_age,
            ctx.min_release_age_str,
            # bool() rather than `is not None`: programmatic callers (the
            # search TUI, the test suite) pass False to mean "flag not
            # given", which `is not None` would read as an override.
            cli_include_prerelease_override=bool(
                getattr(args, "include_prerelease", None)
            ),
            cli_min_release_age_override=args.min_release_age is not None,
        )

        # An explicitly requested version overrides the config's opinion about
        # pre-releases and skipped versions, the same way it overrides the
        # min-release-age gate below.
        skipped_val = ext_cfg.get("skip_versions", [])
        skipped_versions = (
            []
            if req_ver
            else (skipped_val if isinstance(skipped_val, (list, tuple)) else [])
        )

        compatible_versions = filter_versions(
            ext_obj.get("versions", []),
            ctx.target_platform,
            vscode_version=ctx.vscode_version,
            include_prerelease=eff_include_prerelease or bool(req_ver),
            skip_versions=skipped_versions,
            required_version=req_ver,
        )

        if not compatible_versions:
            if req_ver:
                print(
                    f"{Colors.RED}✗ Version '{req_ver}' for '{full_id}' not found or incompatible with host platform/VS Code.{Colors.ENDC}",
                    file=sys.stderr,
                )
            else:
                print(
                    f"{Colors.RED}✗ No compatible version of '{full_id}' found.{Colors.ENDC}",
                    file=sys.stderr,
                )
            failures.append(full_id)
            continue

        latest_ver_obj = compatible_versions[0]
        eligible_ver_obj = first_eligible_version(compatible_versions, eff_min_age)
        installed_ver = installed_exts.get(full_id)
        force = getattr(args, "force", False)

        if req_ver:
            target_ver_obj = compatible_versions[0]
            is_too_fresh = not released_long_enough(target_ver_obj, eff_min_age)

            if is_too_fresh:
                print(
                    f"{Colors.YELLOW}Warning: Requested version '{req_ver}' of '{full_id}' was released less than {eff_min_age} ago.{Colors.ENDC}"
                )
                if not ctx.yes:
                    if not sys.stdin.isatty():
                        # Nobody to ask, so the age gate stands: that is a
                        # failure for whoever scripted the install.
                        print(
                            f"Skipping installation of '{full_id}@{req_ver}'.",
                            file=sys.stderr,
                        )
                        failures.append(full_id)
                        continue
                    if not prompt_yes_no(
                        f"Do you want to install '{full_id}@{req_ver}' despite minimum release age policy?",
                        raise_on_interrupt=raise_on_interrupt,
                    ):
                        print(f"Skipping installation of '{full_id}@{req_ver}'.")
                        continue
                else:
                    print(
                        f"Installing '{full_id}@{req_ver}' due to explicit version parameter."
                    )
            selected_ver_obj = target_ver_obj
        elif (
            force
            and installed_ver
            and (
                eligible_ver_obj is None
                or parse_version(installed_ver)
                > parse_version(eligible_ver_obj["version"])
            )
        ):
            # --force repairs an installation; it must not replace a newer
            # version with an older one, nor get around the release age. Either
            # takes an explicit '@version'.
            same_version = filter_versions(
                ext_obj.get("versions", []),
                ctx.target_platform,
                vscode_version=ctx.vscode_version,
                include_prerelease=True,
                skip_versions=skipped_versions,
                required_version=installed_ver,
            )
            if not same_version:
                reason = (
                    "is in skip-versions"
                    if installed_ver in skipped_versions
                    else "has no compatible build on the extension gallery"
                )
                other_ver = (eligible_ver_obj or latest_ver_obj)["version"]
                print(
                    f"{Colors.RED}✗ Cannot re-install '{full_id}': the installed v{installed_ver} {reason}. Use '{full_id}@{other_ver}' to install v{other_ver} instead.{Colors.ENDC}",
                    file=sys.stderr,
                )
                failures.append(full_id)
                continue
            why = (
                f"which is newer than the latest eligible version '{eligible_ver_obj['version']}'"
                if eligible_ver_obj
                else f"because every version on the gallery is held back by minimum release age policy ({eff_min_age_str})"
            )
            print(
                f"{Colors.YELLOW}Notice: Re-installing '{full_id}' at the installed v{installed_ver}, {why}.{Colors.ENDC}"
            )
            selected_ver_obj = same_version[0]
        else:
            if eligible_ver_obj:
                selected_ver_obj = eligible_ver_obj
                if eligible_ver_obj != latest_ver_obj:
                    print(
                        f"{Colors.YELLOW}Notice: Latest version '{latest_ver_obj['version']}' of '{full_id}' is held back by minimum release age policy ({eff_min_age_str}). Installing latest eligible version '{eligible_ver_obj['version']}'.{Colors.ENDC}"
                    )
            else:
                latest_ver_str = latest_ver_obj["version"]
                print(
                    f"{Colors.YELLOW}Warning: Latest version '{latest_ver_str}' of '{full_id}' is held back by minimum release age policy, and no older compatible release was found.{Colors.ENDC}"
                )
                if not ctx.yes and sys.stdin.isatty():
                    if prompt_yes_no(
                        f"Install held-back version '{latest_ver_str}' anyway?",
                        raise_on_interrupt=raise_on_interrupt,
                    ):
                        selected_ver_obj = latest_ver_obj
                    else:
                        print(f"Skipping '{full_id}'.")
                        continue
                else:
                    print(
                        f"{Colors.RED}Skipping '{full_id}' (held back by release age requirement). Use --min-release-age 0 to override.{Colors.ENDC}",
                        file=sys.stderr,
                    )
                    failures.append(full_id)
                    continue

        target_version = selected_ver_obj["version"]

        if installed_ver and not force:
            parsed_installed = parse_version(installed_ver)
            parsed_target = parse_version(target_version)
            # A pinned version that is already there needs no download
            # either; --force still re-installs it.
            if parsed_installed == parsed_target:
                reason = "requested" if req_ver else "latest eligible"
                print(
                    f"  {Colors.GREEN}✓ Extension '{full_id}' is already installed at version v{installed_ver} ({reason} version). Skipping.{Colors.ENDC}"
                )
                continue
            # An older pinned version is a deliberate downgrade.
            elif not req_ver and parsed_installed > parsed_target:
                print(
                    f"  {Colors.GREEN}✓ Extension '{full_id}' is already installed at newer version v{installed_ver} (eligible version is v{target_version}). Skipping.{Colors.ENDC}"
                )
                continue

        target_plat = selected_ver_obj.get("targetPlatform") or "universal"
        url = get_vsix_download_url(
            selected_ver_obj,
            ident.publisher,
            ident.name,
            target_version,
            target_plat,
            ctx.service_url,
        )
        filename = vsix_filename(
            ident.publisher, ident.name, target_version, target_plat
        )
        filepath = os.path.join(download_dir_resolved, filename)

        # Downgrading to an older version needs --force, just like a
        # re-install of the same version does.
        if not req_ver:
            unpinned_candidate_ids.add(full_id)
        jobs.append(
            InstallJob(
                display_id=full_id,
                version=target_version,
                platform=target_plat,
                url=url,
                filepath=filepath,
                force=force
                or bool(
                    installed_ver
                    and parse_version(installed_ver) > parse_version(target_version)
                ),
            )
        )
    return jobs, unpinned_candidate_ids, failures


def handle_install(args: argparse.Namespace, config: Mapping[str, object]) -> None:
    targets = resolve_installations(args, config)
    labelled = len(targets) > 1
    parsed_targets, initial_failures = _parse_install_specs(args)
    ext_ids = [t[0] for t in parsed_targets]
    print(f"{Colors.BLUE}Querying extension gallery for installation...{Colors.ENDC}")

    def fetch_target(
        target: InstallationTarget,
    ) -> tuple[
        ExecutionContext,
        dict[str, ExtensionMetadata],
        list[str],
        dict[str, str],
        BaseException | None,
    ]:
        ctx = ExecutionContext(args, target.config)
        unchecked: list[str] = []
        try:
            probes: list[Callable[[], object]] = [
                partial(get_installed_extensions, ctx.code_binary)
            ]
            if not ctx.no_code_version_check:
                probes.append(lambda: ctx.vscode_version)
            local = _DaemonTasks(probes)
            # The gallery query stays on this thread: with one installation it
            # is the main thread, so Ctrl-C cuts its retries short at once.
            gallery = query_marketplace_extensions(
                ext_ids,
                service_url=ctx.service_url,
                token=ctx.token,
                failed_ids=unchecked,
            )
            installed = cast(dict[str, str], local.join()[0])
            return ctx, gallery, unchecked, installed, None
        except (GalleryQueryError, SystemExit) as e:
            if isinstance(e, SystemExit) and e.code in (0, None):
                raise
            return ctx, {}, unchecked, {}, e

    with _gallery_session() as session:
        fetched = _run_parallel_fetch(targets, fetch_target, session=session)

    failed_targets: list[str] = []
    plans: list[_ExecutionPlan] = []
    created_targets: list[DownloadTarget] = []
    try:
        for idx, (target, result) in enumerate(zip(targets, fetched, strict=True)):
            print_installation_header(target, idx, len(targets))
            label = _installation_label(target, idx)
            ctx, marketplace_data, unchecked, installed_exts, err = result
            if err is not None:
                _record_target_error(err, label, labelled, failed_targets)
                continue
            try:
                dl_target = resolve_download_target(
                    args, target.config, ctx.service_url
                )
                created_targets.append(dl_target)
                # Ctrl-C at a prompt aborts the whole run rather than skipping
                # one extension.
                jobs, unpinned_candidate_ids, failures = _build_install_jobs(
                    args,
                    ctx,
                    parsed_targets,
                    marketplace_data,
                    unchecked,
                    installed_exts,
                    dl_target.directory,
                    initial_failures,
                    raise_on_interrupt=True,
                )
                auto_updating = auto_updating_extensions(
                    ctx.code_binary, sorted(unpinned_candidate_ids), ctx.extensions_dir
                )
            except SystemExit as e:
                if e.code in (0, None) or not labelled:
                    raise
                failed_targets.append(label)
                continue
            if not jobs:
                if failures:
                    print(
                        f"{Colors.RED}✗ {len(failures)} of the requested extension(s) failed to install.{Colors.ENDC}",
                        file=sys.stderr,
                    )
                    failed_targets.append(label)
                continue
            plans.append(
                _ExecutionPlan(
                    label=label,
                    ctx=ctx,
                    target=dl_target,
                    jobs=jobs,
                    auto_updating=auto_updating,
                    pre_failures=failures,
                    unchecked=[],
                    error_verb="install",
                )
            )
        _discard_unplanned_targets(created_targets, plans)
    except BaseException:
        for dl_target in created_targets:
            discard_download_dir(dl_target.directory, dl_target.is_private_temp)
        raise

    # Every prompt above is answered before the first download starts, so no
    # installer thread prints over a question.
    for label in _run_install_plans(plans, labelled):
        if label not in failed_targets:
            failed_targets.append(label)
    _exit_if_failed(failed_targets, labelled)


def _discard_unplanned_targets(
    created_targets: Sequence[DownloadTarget], plans: Sequence[_ExecutionPlan]
) -> None:
    """Discard download directories of installations with nothing to download."""
    for dl_target in created_targets:
        if all(plan.target is not dl_target for plan in plans):
            discard_download_dir(dl_target.directory, dl_target.is_private_temp)


class UncheckedExtensions(NamedTuple):
    """Installed extensions an update check could not say anything about."""

    failed: list[str]  # their gallery query failed
    missing: list[str]  # not on the gallery
    ignored: list[str]  # excluded by an `ignore` rule


def report_unchecked(unchecked: UncheckedExtensions, named: bool) -> None:
    """Name the extensions that were not compared with the gallery.

    An `ignore` rule is the user's own choice, so it is only worth repeating
    when they asked about particular extensions.
    """
    if unchecked.failed:
        print(
            f"{Colors.RED}✗ Could not check {len(unchecked.failed)} extension(s) on the extension gallery: {', '.join(unchecked.failed)}{Colors.ENDC}",
            file=sys.stderr,
        )
    if unchecked.missing:
        print(
            f"{Colors.YELLOW}Not on the extension gallery, so not checked: {', '.join(unchecked.missing)}{Colors.ENDC}",
            file=sys.stderr,
        )
    if named and unchecked.ignored:
        print(
            f"{Colors.YELLOW}Ignored by your configuration, so not checked: {', '.join(unchecked.ignored)}{Colors.ENDC}",
            file=sys.stderr,
        )


def print_no_updates(total: int, unchecked: UncheckedExtensions, named: bool) -> None:
    """Say that nothing needs updating, without claiming more than was checked."""
    if unchecked.failed:
        print("No updates for the extensions that could be checked.")
    elif total and len(unchecked.ignored) + len(unchecked.missing) >= total:
        print("No extensions were checked for updates.")
    elif unchecked.missing or (named and unchecked.ignored):
        print(f"{Colors.GREEN}All other extensions are up to date!{Colors.ENDC}")
    else:
        print(f"{Colors.GREEN}All extensions are up to date!{Colors.ENDC}")


def check_updates(
    installed_exts: Mapping[str, str],
    target_platform: str,
    vscode_version: str | None = None,
    include_prerelease: bool = False,
    min_release_age: datetime.timedelta | None = None,
    extensions_config: Mapping[str, object] | None = None,
    cli_include_prerelease_override: bool = False,
    cli_min_release_age_override: bool = False,
    service_url: str = DEFAULT_SERVICE_URL,
    token: str | None = None,
    unchecked: UncheckedExtensions | None = None,
) -> list[UpdateInfo]:
    """List available updates.

    With unchecked, extensions that could not be compared are appended there and
    the others are still checked; if every gallery query failed it raises
    GalleryQueryError, like a call without it does for any failure.
    """
    ext_ids = list(installed_exts.keys())
    if extensions_config:
        ignored = {
            eid
            for eid in ext_ids
            if isinstance(entry_cfg := extensions_config.get(eid.lower()), dict)
            and entry_cfg.get("ignore", False)
        }
        ext_ids = [eid for eid in ext_ids if eid not in ignored]
        if unchecked is not None:
            unchecked.ignored.extend(sorted(ignored))

    failed: list[str] = []
    marketplace_data = query_marketplace_extensions(
        ext_ids,
        service_url=service_url,
        token=token,
        failed_ids=failed if unchecked is not None else None,
    )
    # With nothing checked there is no partial answer to report.
    if failed and len(failed) == len(ext_ids):
        raise GalleryQueryError(f"Could not query extension gallery at {service_url}.")
    if unchecked is not None:
        unchecked.failed.extend(failed)
        unchecked.missing.extend(sorted({*ext_ids} - {*marketplace_data, *failed}))
    updates: list[UpdateInfo] = []

    for full_id, ext in marketplace_data.items():
        ident = extension_identity(ext)
        installed_ver = installed_exts.get(full_id)
        if not installed_ver:
            continue

        ext_cfg_val = extensions_config.get(full_id, {}) if extensions_config else {}
        ext_cfg: Mapping[str, object] = (
            ext_cfg_val if isinstance(ext_cfg_val, dict) else {}
        )
        skipped_val = ext_cfg.get("skip_versions", [])
        skipped_versions = skipped_val if isinstance(skipped_val, (list, tuple)) else []
        eff_include_prerelease, eff_min_age, _ = effective_ext_options(
            ext_cfg,
            include_prerelease,
            min_release_age,
            cli_include_prerelease_override=cli_include_prerelease_override,
            cli_min_release_age_override=cli_min_release_age_override,
        )

        compatible_versions = filter_versions(
            ext.get("versions", []),
            target_platform,
            vscode_version=vscode_version,
            include_prerelease=eff_include_prerelease,
            skip_versions=skipped_versions,
            newer_than=installed_ver,
        )

        if not compatible_versions:
            continue

        latest_ver_obj = compatible_versions[0]
        latest_version = latest_ver_obj["version"]

        # filter_versions(newer_than=...) kept only versions above the installed
        # one, so the latest and any eligible version are both newer than it.
        eligible_ver_obj = first_eligible_version(compatible_versions, eff_min_age)

        latest_release_date = release_date(latest_ver_obj)

        eligible_version: str | None = None
        eligible_release_date = ""
        # Empty while held back, so the table falls back to latest_platform.
        eligible_platform = ""
        eligible_in: str | None = None

        if eligible_ver_obj:
            eligible_version = eligible_ver_obj["version"]
            eligible_release_date = release_date(eligible_ver_obj)
            eligible_platform = eligible_ver_obj.get("targetPlatform") or "universal"
        else:
            wait = next_eligible_wait(compatible_versions, eff_min_age)
            if wait is not None:
                eligible_in = format_wait_duration(wait)

        latest_platform = latest_ver_obj.get("targetPlatform")
        latest_download_url = get_vsix_download_url(
            latest_ver_obj,
            ident.publisher,
            ident.name,
            latest_version,
            latest_platform,
            service_url,
        )
        eligible_download_url = (
            get_vsix_download_url(
                eligible_ver_obj,
                ident.publisher,
                ident.name,
                eligible_version,
                eligible_platform,
                service_url,
            )
            if (eligible_ver_obj and eligible_version)
            else None
        )

        updates.append(
            {
                "id": full_id,
                "publisher": ident.publisher,
                "name": ident.name,
                "installed": installed_ver,
                "latest": latest_version,
                "latest_release_date": latest_release_date,
                "latest_platform": latest_platform or "universal",
                "latest_download_url": latest_download_url,
                "eligible": eligible_version,
                "eligible_release_date": eligible_release_date,
                "eligible_platform": eligible_platform,
                "eligible_download_url": eligible_download_url,
                "eligible_in": eligible_in,
            }
        )

    updates.sort(key=lambda u: u["id"])
    return updates


def print_updates_table(updates: Sequence[UpdateInfo]) -> None:
    widths = (45, 12, 12, 12, 15, 12)
    print(
        f"{Colors.BOLD}{fit_column('Extension ID', 45)} {fit_column('Installed', 12)} {fit_column('Eligible', 12)} {fit_column('Latest', 12)} {fit_column('Release Date', 15)} {fit_column('Platform', 12)}{Colors.ENDC}"
    )
    print("-" * (sum(widths) + len(widths) - 1))
    for update in updates:
        eligible_in = update.get("eligible_in")
        held_label = f"in {eligible_in}" if eligible_in else "held back"
        eligible_str = (
            f"{Colors.GREEN}{fit_column(update['eligible'], 12)}{Colors.ENDC}"
            if update["eligible"]
            else f"{Colors.YELLOW}{fit_column(held_label, 12)}{Colors.ENDC}"
        )
        print(
            f"{Colors.CYAN}{fit_column(update['id'], 45)}{Colors.ENDC} "
            f"{Colors.YELLOW}{fit_column(update['installed'], 12)}{Colors.ENDC} "
            f"{eligible_str} "
            f"{Colors.BLUE}{fit_column(update['latest'], 12)}{Colors.ENDC} "
            f"{fit_column(update['latest_release_date'], 15)} "
            f"{fit_column(update['eligible_platform'] or update['latest_platform'], 12)}"
        )


def run_list_picker(
    count: int,
    layout: Callable[[int], tuple[dict[str, int], int]],
    header: Callable[[dict[str, int]], str],
    row: Callable[[int, dict[str, int], bool, bool], str],
    actions: Sequence[tuple[str, str, str]],
    unit_label: str,
    selected: list[bool] | None = None,
    cursor_idx: int = 0,
    top: int = 0,
    toggle_all: Callable[[], list[bool]] | None = None,
    extra_keys: Sequence[str] = (),
) -> tuple[str, list[bool], int, int]:
    """Drive a scrollable checkbox list until the user commits or leaves.

    Shared by the update, removal and search screens, which differ only in their
    columns, action bar and what a commit means. layout(cols) returns the column
    widths for the current terminal plus the total row width; header and row
    render with those widths. Returns (action, selected, cursor_idx, top) where
    action is "confirm", "quit", or whichever of extra_keys was pressed, so the
    caller can act and, if it wants, resume with the same selection and the same
    stretch of the list on screen.
    """
    if count <= 0:
        # Nothing to show. The window height is clamped to at least one row, so
        # rendering would index an empty list and the cursor arithmetic would
        # divide by zero.
        return "quit", [], 0, 0

    if selected is None:
        selected = [False] * count
    first_frame = True
    prev_lines = 0

    sys.stdout.write("\033[?25l")
    sys.stdout.flush()
    try:
        while True:
            cols, rows = shutil.get_terminal_size((80, 24))
            widths, row_width = layout(cols)
            lines_per_row = max(1, -(-row_width // cols))
            win = max(1, min(count, (rows - 5) // lines_per_row))

            if cursor_idx < top:
                top = cursor_idx
            elif cursor_idx >= top + win:
                top = cursor_idx - win + 1
            top = max(0, min(top, max(0, count - win)))

            out = [
                format_action_bar(actions),
                header(widths),
                "-" * min(cols, row_width),
            ]
            for i in range(top, top + win):
                out.append(row(i, widths, i == cursor_idx, selected[i]))

            status = (
                f"[{top + 1}-{top + win}/{count}]  (scroll with \u2191/\u2193)"
                if win < count
                else f"[{count} {unit_label}{'s' if count != 1 else ''}]"
            )
            out.append(f"{Colors.BOLD}{status}{Colors.ENDC}")

            if not first_frame:
                if prev_lines > 1:
                    sys.stdout.write(f"\r\033[{prev_lines - 1}A")
                else:
                    sys.stdout.write("\r")
                sys.stdout.write("\033[J")
            else:
                first_frame = False

            prev_lines = sum(max(1, -(-display_width(line) // cols)) for line in out)

            sys.stdout.write("\n".join(out))
            sys.stdout.flush()

            key = get_key()
            if key is not None and key in extra_keys:
                return key, selected, cursor_idx, top
            # None means stdin gave EOF (terminal went away); treat it as cancel
            # rather than looping on a dead descriptor.
            if key == "ctrl+c":
                raise KeyboardInterrupt
            if key is None or key in ("esc", "q", "Q"):
                return "quit", selected, cursor_idx, top
            elif key == "up":
                cursor_idx = (cursor_idx - 1) % count
            elif key == "down":
                cursor_idx = (cursor_idx + 1) % count
            elif key == "space":
                selected[cursor_idx] = not selected[cursor_idx]
            elif key in ("a", "A"):
                if any(selected):
                    selected = [False] * count
                else:
                    selected = toggle_all() if toggle_all else [True] * count
            elif key == "enter":
                return "confirm", selected, cursor_idx, top
    finally:
        sys.stdout.write("\n\033[?25h")
        sys.stdout.flush()


def select_updates(
    updates: list[UpdateInfo],
    action_label: str = "Install",
    allow_skip: bool = False,
) -> list[UpdateInfo]:
    if not HAS_TTY or not sys.stdin.isatty() or not sys.stdout.isatty():
        return updates

    n = len(updates)
    W_VER, W_DATE, W_PLAT = 12, 12, 12
    OVERHEAD = 6 + 1 + (W_VER + 1) * 3 + (W_DATE + 1) + W_PLAT + 1

    def layout(cols: int) -> tuple[dict[str, int], int]:
        id_w = max(12, cols - OVERHEAD)
        return {"id": id_w}, OVERHEAD + id_w

    def header(widths: dict[str, int]) -> str:
        return (
            f"{Colors.BOLD}{'':6}{fit_column('Extension ID', widths['id'])} {fit_column('Installed', W_VER)} "
            f"{fit_column('Eligible', W_VER)} {fit_column('Latest', W_VER)} {fit_column('Release', W_DATE)} {fit_column('Platform', W_PLAT)}{Colors.ENDC}"
        )

    def row(i: int, widths: dict[str, int], is_cursor: bool, is_selected: bool) -> str:
        update = updates[i]
        prefix = ">" if is_cursor else " "
        if update["eligible"]:
            mark = f"{Colors.GREEN}x{Colors.ENDC}" if is_selected else " "
            eligible_str = (
                f"{Colors.GREEN}{fit_column(update['eligible'], W_VER)}{Colors.ENDC}"
            )
        else:
            mark = f"{Colors.YELLOW}!{Colors.ENDC}" if is_selected else " "
            eligible_in = update.get("eligible_in")
            held_label = f"in {eligible_in}" if eligible_in else "held back"
            eligible_str = (
                f"{Colors.YELLOW}{fit_column(held_label, W_VER)}{Colors.ENDC}"
            )
        return (
            f"{prefix} [{mark}] {Colors.CYAN}{fit_column(update['id'], widths['id'])}{Colors.ENDC} "
            f"{Colors.YELLOW}{fit_column(update['installed'], W_VER)}{Colors.ENDC} "
            f"{eligible_str} "
            f"{Colors.BLUE}{fit_column(update['latest'], W_VER)}{Colors.ENDC} "
            f"{fit_column(update['latest_release_date'], W_DATE)} "
            f"{fit_column(update['eligible_platform'] or update['latest_platform'], W_PLAT)}"
        )

    eligible_mask = [bool(u["eligible"]) for u in updates]
    # Ctrl-C propagates and aborts the run; only q/Esc quits or skips.
    action, selected, _cursor, _top = run_list_picker(
        n,
        layout,
        header,
        row,
        [
            ("Space", "Toggle", Colors.CYAN),
            ("a", "Toggle All", Colors.CYAN),
            ("\u2191/\u2193", "Move", Colors.CYAN),
            ("Enter", action_label, Colors.GREEN),
            ("q/Esc", "Skip" if allow_skip else "Exit", Colors.RED),
        ],
        "update",
        selected=list(eligible_mask),
        toggle_all=lambda: list(eligible_mask),
    )

    if action == "quit":
        if allow_skip:
            return []
        print("Selection cancelled.")
        sys.exit(0)

    chosen: list[UpdateInfo] = []
    for i in range(n):
        if selected[i]:
            update = updates[i]
            if not update["eligible"]:
                update["eligible"] = update["latest"]
                update["eligible_platform"] = update["latest_platform"]
                update["eligible_release_date"] = update["latest_release_date"]
                update["eligible_download_url"] = update.get("latest_download_url")
            chosen.append(update)
    return chosen


def resolve_installed_targets(
    specs: Sequence[str],
    installed_exts: Mapping[str, str],
    exact_name: bool = False,
    notices: list[tuple[str, bool]] | None = None,
) -> dict[str, str]:
    """Resolve user-supplied specs to a subset of installed extensions.

    Accepts full IDs (``publisher.name``) or partial names (matched as a
    case-insensitive substring against installed IDs, mirroring ``info``).
    With ``exact_name`` a partial must equal the extension name (the part
    after the publisher) rather than merely appear inside the ID, which
    ``remove`` uses since a loose substring hit could delete the wrong
    extension. Returns a dict of the matched installed extensions; unresolved
    or ambiguous specs are reported and skipped.
    """

    def _emit(msg: str, is_stderr: bool = False) -> None:
        if notices is not None:
            notices.append((msg, is_stderr))
        else:
            print(msg, file=sys.stderr if is_stderr else sys.stdout)

    resolved: dict[str, str] = {}
    for spec in specs:
        s = spec.strip().lower()
        if "@" in s:
            s = s.split("@")[0]
        if not s:
            continue
        if s in installed_exts:
            resolved[s] = installed_exts[s]
            continue
        if exact_name:
            matches = sorted(
                eid for eid in installed_exts if eid.split(".", 1)[-1] == s
            )
        else:
            matches = sorted(eid for eid in installed_exts if s in eid)
            # Disambiguate a partial that hits several IDs by preferring one
            # whose extension name (the part after the publisher) matches
            # exactly, e.g. 'python' -> 'ms-python.python' rather than
            # 'ms-python.debugpy'.
            if len(matches) > 1:
                exact_name_hit = [eid for eid in matches if eid.split(".", 1)[-1] == s]
                if len(exact_name_hit) == 1:
                    matches = exact_name_hit
        if len(matches) == 1:
            match = matches[0]
            _emit(
                f"{Colors.YELLOW}Notice: '{spec}' is not a full extension ID. Resolving to installed match '{match}'.{Colors.ENDC}"
            )
            resolved[match] = installed_exts[match]
        elif len(matches) > 1:
            _emit(
                f"{Colors.YELLOW}Notice: '{spec}' matches multiple installed extensions; be more specific:{Colors.ENDC}"
            )
            for m in matches:
                _emit(f"    {m}")
        else:
            _emit(
                f"{Colors.RED}✗ '{spec}' is not installed; skipping.{Colors.ENDC}",
                is_stderr=True,
            )
    return resolved


def handle_update(args: argparse.Namespace, config: Mapping[str, object]) -> None:
    targets = resolve_installations(args, config)
    labelled = len(targets) > 1
    dry_run = bool(getattr(args, "dry_run", None))
    target_specs = list(getattr(args, "extensions", None) or [])
    cli_min_release_age_override = args.min_release_age is not None

    def fetch_target(
        target: InstallationTarget,
    ) -> tuple[
        ExecutionContext,
        bool,
        dict[str, str],
        list[UpdateInfo],
        UncheckedExtensions,
        list[tuple[str, bool]],
        BaseException | None,
    ]:
        ctx = ExecutionContext(args, target.config)
        unchecked = UncheckedExtensions([], [], [])
        target_notices: list[tuple[str, bool]] = []
        try:
            installed_exts = _prefetch_installed_and_version(ctx)
            had_installed = bool(installed_exts)
            if not had_installed:
                return ctx, False, {}, [], unchecked, target_notices, None
            if target_specs:
                installed_exts = resolve_installed_targets(
                    target_specs, installed_exts, notices=target_notices
                )
                if not installed_exts:
                    return ctx, True, {}, [], unchecked, target_notices, None
            updates = check_updates(
                installed_exts,
                ctx.target_platform,
                vscode_version=ctx.vscode_version,
                include_prerelease=ctx.include_prerelease,
                min_release_age=ctx.min_release_age,
                extensions_config=ctx.extensions_config,
                cli_include_prerelease_override=bool(
                    getattr(args, "include_prerelease", None)
                ),
                cli_min_release_age_override=cli_min_release_age_override,
                service_url=ctx.service_url,
                token=ctx.token,
                unchecked=unchecked,
            )
            return (
                ctx,
                True,
                installed_exts,
                updates,
                unchecked,
                target_notices,
                None,
            )
        except (GalleryQueryError, SystemExit) as e:
            if isinstance(e, SystemExit) and e.code in (0, None):
                raise
            return ctx, False, {}, [], unchecked, target_notices, e

    print(f"{Colors.BLUE}Fetching installed VS Code extensions...{Colors.ENDC}")
    with _gallery_session() as session:
        fetched = _run_parallel_fetch(targets, fetch_target, session=session)

    failed_targets: list[str] = []
    plans: list[_ExecutionPlan] = []
    created_targets: list[DownloadTarget] = []
    try:
        for idx, (target, result) in enumerate(zip(targets, fetched, strict=True)):
            print_installation_header(target, idx, len(targets))
            label = _installation_label(target, idx)
            (
                ctx,
                had_installed,
                installed_exts,
                updates,
                unchecked,
                target_notices,
                err,
            ) = result
            for msg, is_stderr in target_notices:
                print(msg, file=sys.stderr if is_stderr else sys.stdout)
            if err is not None:
                _record_target_error(err, label, labelled, failed_targets)
                continue
            if not had_installed:
                print("No extensions found installed.")
                continue
            if not installed_exts:
                print("No matching installed extensions to update.")
                continue
            if target_specs:
                print(
                    f"Checking {len(installed_exts)} selected extension(s) for updates."
                )
            else:
                print(f"Found {len(installed_exts)} extensions installed.")
            print(
                f"{Colors.BLUE}Checked updates (including pre-releases: {ctx.include_prerelease}).{Colors.ENDC}"
            )
            print()
            report_unchecked(unchecked, named=bool(target_specs))
            if unchecked.failed:
                failed_targets.append(label)
            if not updates:
                print_no_updates(
                    len(installed_exts), unchecked, named=bool(target_specs)
                )
                continue

            if ctx.yes:
                print(f"{Colors.GREEN}{Colors.BOLD}Updates available:{Colors.ENDC}")
                print_updates_table(updates)
                print()
                eligible_updates = [u for u in updates if u["eligible"]]
                if not eligible_updates:
                    print(
                        f"{Colors.YELLOW}All available updates are held back by minimum release age policy; nothing to install.{Colors.ENDC}"
                    )
                    continue
                selected_updates = eligible_updates
            elif HAS_TTY and sys.stdin.isatty() and sys.stdout.isatty():
                selected_updates = select_updates(
                    updates,
                    action_label="Dry Run" if dry_run else "Install",
                    allow_skip=labelled,
                )
                if not selected_updates:
                    print(
                        "No updates selected for dry run."
                        if dry_run
                        else "No updates selected for installation."
                    )
                    continue
            else:
                print(f"{Colors.GREEN}{Colors.BOLD}Updates available:{Colors.ENDC}")
                print_updates_table(updates)
                selected_updates = [u for u in updates if u["eligible"]]
                # Without a terminal there is nobody to confirm the selection,
                # so stop at the report rather than installing everything
                # unattended. A dry run changes nothing, so it can still list
                # what an install would pick up.
                if not dry_run:
                    print(
                        f"\n{Colors.YELLOW}Not a terminal: no updates were installed. "
                        f"Re-run with -y to install them.{Colors.ENDC}"
                    )
                    continue

            if dry_run:
                print()
                print(
                    f"{Colors.YELLOW}{Colors.BOLD}[Dry-run] Would update {len(selected_updates)} extension(s):{Colors.ENDC}"
                )
                for update in selected_updates:
                    version = eligible_update_version(update)
                    platform_str = update["eligible_platform"]
                    print(
                        f"  {Colors.CYAN}{update['id']}{Colors.ENDC}: {Colors.YELLOW}{update['installed']}{Colors.ENDC} -> {Colors.GREEN}{version}{Colors.ENDC} ({platform_str})"
                    )
                    print(
                        f"    Download URL: {resolve_update_url(update, ctx.service_url)}"
                    )
                print(
                    f"\n{Colors.YELLOW}[Dry-run] No extensions were downloaded or installed.{Colors.ENDC}"
                )
                continue

            try:
                dl_target = resolve_download_target(
                    args, target.config, ctx.service_url
                )
                created_targets.append(dl_target)
                jobs: list[InstallJob] = []
                for update in selected_updates:
                    version = eligible_update_version(update)
                    platform_str = update["eligible_platform"]
                    jobs.append(
                        InstallJob(
                            display_id=update["id"],
                            version=version,
                            platform=platform_str,
                            url=resolve_update_url(update, ctx.service_url),
                            filepath=os.path.join(
                                dl_target.directory,
                                vsix_filename(
                                    update["publisher"],
                                    update["name"],
                                    version,
                                    platform_str,
                                ),
                            ),
                        )
                    )

                auto_updating = auto_updating_extensions(
                    ctx.code_binary,
                    [job.display_id for job in jobs],
                    ctx.extensions_dir,
                )
            except SystemExit as e:
                if e.code in (0, None) or not labelled:
                    raise
                failed_targets.append(label)
                continue
            plans.append(
                _ExecutionPlan(
                    label=label,
                    ctx=ctx,
                    target=dl_target,
                    jobs=jobs,
                    auto_updating=auto_updating,
                    pre_failures=[],
                    unchecked=unchecked.failed,
                    error_verb="update",
                )
            )
        _discard_unplanned_targets(created_targets, plans)
    except BaseException:
        for dl_target in created_targets:
            discard_download_dir(dl_target.directory, dl_target.is_private_temp)
        raise

    for label in _run_install_plans(plans, labelled):
        if label not in failed_targets:
            failed_targets.append(label)
    _exit_if_failed(failed_targets, labelled)


def select_removals(
    installed_exts: Mapping[str, str], allow_skip: bool = False
) -> list[str]:
    if not HAS_TTY or not sys.stdin.isatty() or not sys.stdout.isatty():
        return []

    ext_list = sorted(installed_exts.items(), key=lambda x: x[0])
    n = len(ext_list)
    if n == 0:
        return []

    W_VER = 15
    OVERHEAD = 6 + 1 + W_VER + 1

    def layout(cols: int) -> tuple[dict[str, int], int]:
        id_w = max(12, cols - OVERHEAD)
        return {"id": id_w}, OVERHEAD + id_w

    def header(widths: dict[str, int]) -> str:
        return (
            f"{Colors.BOLD}{'':6}{fit_column('Extension ID', widths['id'])} "
            f"{fit_column('Version', W_VER)}{Colors.ENDC}"
        )

    def row(i: int, widths: dict[str, int], is_cursor: bool, is_selected: bool) -> str:
        ext_id, ver = ext_list[i]
        prefix = ">" if is_cursor else " "
        mark = f"{Colors.RED}x{Colors.ENDC}" if is_selected else " "
        return (
            f"{prefix} [{mark}] {Colors.CYAN}{fit_column(ext_id, widths['id'])}{Colors.ENDC} "
            f"{Colors.YELLOW}{fit_column(ver, W_VER)}{Colors.ENDC}"
        )

    # Ctrl-C propagates and aborts the run; only q/Esc quits or skips.
    action, selected, _cursor, _top = run_list_picker(
        n,
        layout,
        header,
        row,
        [
            ("Space", "Toggle", Colors.CYAN),
            ("a", "Toggle All", Colors.CYAN),
            ("\u2191/\u2193", "Move", Colors.CYAN),
            ("Enter", "Uninstall", Colors.RED),
            ("q/Esc", "Skip" if allow_skip else "Exit", Colors.YELLOW),
        ],
        "extension",
    )

    if action == "quit":
        if allow_skip:
            return []
        print("Removal selection cancelled.")
        sys.exit(0)

    return [ext_list[i][0] for i in range(n) if selected[i]]


def handle_remove(args: argparse.Namespace, config: Mapping[str, object]) -> None:
    targets = resolve_installations(args, config)
    labelled = len(targets) > 1

    def fetch_target(
        target: InstallationTarget,
    ) -> tuple[ExecutionContext, dict[str, str], BaseException | None]:
        ctx = ExecutionContext(args, target.config)
        try:
            return ctx, get_installed_extensions(ctx.code_binary), None
        except SystemExit as e:
            if e.code in (0, None):
                raise
            return ctx, {}, e

    fetched = _run_parallel_fetch(targets, fetch_target)

    failed_targets: list[str] = []
    removal_plans: list[tuple[str, ExecutionContext, list[str]]] = []

    for idx, (target, result) in enumerate(zip(targets, fetched, strict=True)):
        print_installation_header(target, idx, len(targets))
        label = _installation_label(target, idx)
        ctx, installed_exts, err = result
        if err is not None:
            _record_target_error(err, label, labelled, failed_targets)
            continue
        if not installed_exts:
            print("No extensions found installed.")
            continue

        to_remove: list[str] = []
        if args.extensions:
            # Resolve partial names to exact extension IDs so 'remove python'
            # can target ms-python.python. Unlike 'update'/'info' the match
            # must equal the extension name, not merely appear inside the ID:
            # removing the wrong extension is not recoverable.
            to_remove = list(
                resolve_installed_targets(
                    args.extensions, installed_exts, exact_name=True
                )
            )
            if not to_remove:
                print("No matching installed extensions to remove.")
                continue
        else:
            if HAS_TTY and sys.stdin.isatty() and sys.stdout.isatty():
                to_remove = select_removals(installed_exts, allow_skip=labelled)
                if not to_remove:
                    print("No extensions selected for removal.")
                    continue
            else:
                print(
                    f"{Colors.RED}Error: Standard input is non-interactive. Please specify extension ID(s) to remove.{Colors.ENDC}",
                    file=sys.stderr,
                )
                failed_targets.append(label)
                continue

        print(f"\n{Colors.RED}{Colors.BOLD}Extensions to remove:{Colors.ENDC}")
        for t in to_remove:
            print(f"  - {t} (v{installed_exts.get(t, 'unknown')})")

        if not ctx.yes and not prompt_yes_no(
            f"Are you sure you want to remove {len(to_remove)} extension(s)?",
            default=False,
            raise_on_interrupt=True,
        ):
            print("Removal cancelled.")
            continue

        removal_plans.append((label, ctx, to_remove))

    # Ctrl-C reaches only the main thread, so the removal threads learn of it
    # through this event, or from their own child dying of the same signal.
    removal_cancel = threading.Event()

    def run_removal(plan: tuple[str, ExecutionContext, list[str]]) -> bool:
        label, ctx, to_remove = plan
        prefix = _installation_prefix(label, labelled)
        ext_dir_lock = get_extensions_dir_lock(ctx.code_binary, ctx.extensions_dir)
        failures = 0
        for ext_id in to_remove:
            if removal_cancel.is_set():
                return False
            console_print(f"{prefix}Removing {Colors.CYAN}{ext_id}{Colors.ENDC}...")
            try:
                with ext_dir_lock:
                    run_code_cmd(
                        [*ctx.code_binary, "--uninstall-extension", ext_id], retries=0
                    )
                console_print(
                    f"{prefix}  {Colors.GREEN}✓{Colors.ENDC} Removed successfully."
                )
            except subprocess.CalledProcessError as e:
                if is_interrupted_exit(e):
                    removal_cancel.set()
                    return False
                console_print(
                    f"{prefix}  {Colors.RED}✗ Removal failed: {(e.stderr or '').strip() or e}{Colors.ENDC}",
                    file=sys.stderr,
                )
                failures += 1
            # run_code_cmd raises OSError when the binary is missing.
            except OSError as e:
                console_print(
                    f"{prefix}  {Colors.RED}✗ Removal failed: {e}{Colors.ENDC}",
                    file=sys.stderr,
                )
                failures += 1
        if failures:
            console_print(
                f"{prefix}{Colors.RED}✗ {failures} of the selected extension(s) failed to be removed.{Colors.ENDC}",
                file=sys.stderr,
            )
            return False
        return True

    if removal_plans:
        tasks: list[Callable[[], bool]] = [
            partial(run_removal, plan) for plan in removal_plans
        ]
        outcomes = _run_daemon_tasks(tasks, removal_cancel.set)
        if removal_cancel.is_set():
            # A child died of Ctrl-C without the main thread seeing it.
            raise KeyboardInterrupt
        for (label, _, _), ok in zip(removal_plans, outcomes, strict=True):
            if not ok and label not in failed_targets:
                failed_targets.append(label)

    _exit_if_failed(failed_targets, labelled)


def _print_outdated_results(
    args: argparse.Namespace,
    ext_items: Sequence[tuple[str, str]],
    updates: Sequence[UpdateInfo],
    unchecked: UncheckedExtensions,
) -> None:
    named = bool(args.query)
    total = len(ext_items)
    report_unchecked(unchecked, named)
    update_ids = {u["id"]: u for u in updates}
    ext_items = [item for item in ext_items if item[0] in update_ids]

    if args.quiet:
        for ext_id, _ in ext_items:
            print(ext_id)
        return

    if not ext_items:
        print_no_updates(total, unchecked, named)
        return

    print(
        f"{Colors.BOLD}{fit_column('Extension ID', 45)} {fit_column('Installed', 15)} {fit_column('Latest', 15)}{Colors.ENDC}"
    )
    print("-" * 77)
    for ext_id, installed_ver in ext_items:
        up_info = update_ids[ext_id]
        latest_str = up_info["latest"]
        print(
            f"{Colors.CYAN}{fit_column(ext_id, 45)}{Colors.ENDC} {Colors.YELLOW}{fit_column(installed_ver, 15)}{Colors.ENDC} {Colors.GREEN}{fit_column(latest_str, 15)}{Colors.ENDC}"
        )


def handle_list(args: argparse.Namespace, config: Mapping[str, object]) -> None:
    targets = resolve_installations(args, config)
    labelled = len(targets) > 1

    def fetch_target(
        target: InstallationTarget,
    ) -> tuple[
        bool,
        list[tuple[str, str]],
        list[UpdateInfo],
        UncheckedExtensions,
        BaseException | None,
    ]:
        ctx = ExecutionContext(args, target.config)
        unchecked = UncheckedExtensions([], [], [])
        try:
            if args.outdated:
                installed_exts = _prefetch_installed_and_version(ctx)
            else:
                installed_exts = get_installed_extensions(ctx.code_binary)
            if not installed_exts:
                return False, [], [], unchecked, None
            ext_items = sorted(installed_exts.items(), key=lambda x: x[0])
            if args.query:
                q = args.query.strip().lower()
                ext_items = [item for item in ext_items if q in item[0]]
            updates: list[UpdateInfo] = []
            if args.outdated:
                updates = check_updates(
                    dict(ext_items),
                    ctx.target_platform,
                    vscode_version=ctx.vscode_version,
                    include_prerelease=ctx.include_prerelease,
                    min_release_age=ctx.min_release_age,
                    extensions_config=ctx.extensions_config,
                    cli_include_prerelease_override=bool(
                        getattr(args, "include_prerelease", None)
                    ),
                    cli_min_release_age_override=getattr(args, "min_release_age", None)
                    is not None,
                    service_url=ctx.service_url,
                    token=ctx.token,
                    unchecked=unchecked,
                )
            return True, ext_items, updates, unchecked, None
        except (GalleryQueryError, SystemExit) as e:
            if isinstance(e, SystemExit) and e.code in (0, None):
                raise
            return False, [], [], unchecked, e

    with _gallery_session() as session:
        fetched = _run_parallel_fetch(targets, fetch_target, session=session)

    if args.quiet:
        collected: set[str] = set()
        failed_targets: list[str] = []
        for idx, (target, result) in enumerate(zip(targets, fetched, strict=True)):
            label = _installation_label(target, idx)
            _has_installed, ext_items, updates, unchecked, err = result
            if err is not None:
                _record_target_error(err, label, labelled, failed_targets)
                continue
            if args.outdated:
                report_unchecked(unchecked, named=bool(args.query))
                if unchecked.failed:
                    failed_targets.append(label)
                update_ids = {u["id"] for u in updates}
                collected.update(item[0] for item in ext_items if item[0] in update_ids)
            else:
                collected.update(ext_id for ext_id, _ in ext_items)
        for ext_id in sorted(collected):
            print(ext_id)
        if failed_targets:
            sys.exit(1)
        return

    failed_targets = []
    for idx, (target, result) in enumerate(zip(targets, fetched, strict=True)):
        print_installation_header(target, idx, len(targets))
        label = _installation_label(target, idx)
        has_installed, ext_items, updates, unchecked, err = result
        if err is not None:
            _record_target_error(err, label, labelled, failed_targets)
            continue
        if not has_installed:
            print("No extensions found installed.")
            continue
        if args.outdated:
            _print_outdated_results(args, ext_items, updates, unchecked)
            if unchecked.failed:
                failed_targets.append(label)
            continue
        print(
            f"{Colors.BOLD}{fit_column('Extension ID', 45)} {fit_column('Version', 15)}{Colors.ENDC}"
        )
        print("-" * (45 + 1 + 15))
        for ext_id, ver in ext_items:
            print(
                f"{Colors.CYAN}{fit_column(ext_id, 45)}{Colors.ENDC} {Colors.YELLOW}{fit_column(ver, 15)}{Colors.ENDC}"
            )
        print(f"\nTotal: {len(ext_items)} extension(s)")

    _exit_if_failed(failed_targets, labelled)


def show_search_item_info(
    item: SearchResultItem,
    config: Mapping[str, object],
    args: argparse.Namespace,
) -> str:
    info_args = argparse.Namespace(
        extension=item["id"],
        code_binary=getattr(args, "code_binary", None),
        installation=getattr(args, "installation", None),
        service_url=getattr(args, "service_url", None),
        open_vsx=getattr(args, "open_vsx", None),
        open_vsx_token=getattr(args, "open_vsx_token", None),
        min_release_age=getattr(args, "min_release_age", None),
        include_prerelease=getattr(args, "include_prerelease", None),
        no_code_version_check=getattr(args, "no_code_version_check", None),
    )

    sys.stdout.write("\033[2J\033[H")
    sys.stdout.flush()
    handle_info(info_args, config)

    print(
        format_action_bar(
            [
                ("i/Enter", "Install", Colors.GREEN),
                ("b/Esc", "Back to Search Results", Colors.YELLOW),
                ("q", "Exit", Colors.RED),
            ]
        )
    )

    while True:
        key = get_key()
        if key is None or key in ("q", "Q", "ctrl+c"):
            return "exit"
        if key in ("i", "I", "enter"):
            return "install"
        elif key in ("b", "B", "esc", "backspace"):
            sys.stdout.write("\033[2J\033[H")
            sys.stdout.flush()
            return "back"


def install_search_items(
    ext_ids: Sequence[str], config: Mapping[str, object], args: argparse.Namespace
) -> None:
    print(
        f"\n{Colors.GREEN}{Colors.BOLD}Installing selected extension(s):{Colors.ENDC} {', '.join(ext_ids)}\n"
    )
    install_args = argparse.Namespace(
        extensions=ext_ids,
        file=None,
        include_prerelease=getattr(args, "include_prerelease", False),
        no_code_version_check=getattr(args, "no_code_version_check", False),
        download_dir=getattr(args, "download_dir", None),
        yes=True,
        min_release_age=getattr(args, "min_release_age", None),
        force=False,
        code_binary=getattr(args, "code_binary", None),
        installation=getattr(args, "installation", None),
        service_url=getattr(args, "service_url", None),
        open_vsx=getattr(args, "open_vsx", None),
        open_vsx_token=getattr(args, "open_vsx_token", None),
    )
    handle_install(install_args, config)


def _start_installed_probe(
    args: argparse.Namespace, targets: Sequence[InstallationTarget]
) -> _DaemonTasks[dict[str, str]]:
    """Ask every installation's editor for its extensions, on daemon threads."""
    return _DaemonTasks(
        [
            partial(
                get_installed_extensions,
                ExecutionContext(args, t.config).code_binary,
                ignore_errors=True,
            )
            for t in targets
        ]
    )


def _installed_union(probe: _DaemonTasks[dict[str, str]]) -> dict[str, str]:
    merged: dict[str, str] = {}
    for exts in probe.join():
        merged.update(exts)
    return merged


def interactive_search_flow(
    search_results: list[SearchResultItem],
    config: Mapping[str, object],
    args: argparse.Namespace,
    installed_exts: Mapping[str, str] | None = None,
) -> None:
    if not HAS_TTY or not sys.stdin.isatty() or not sys.stdout.isatty():
        return

    n = len(search_results)
    if n == 0:
        return

    if installed_exts is None:
        installed_exts = _installed_union(
            _start_installed_probe(args, resolve_installations(args, config))
        )
    # Bound to its own name so the row renderer below closes over the resolved
    # mapping rather than the still-optional parameter.
    installed_ids = installed_exts

    W_VER = 12
    W_NAME = 25
    OVERHEAD = 6 + 1 + (W_NAME + 1) + (W_VER + 1) + 1
    max_id_len = max((display_width(res["id"]) for res in search_results), default=35)

    def layout(cols: int) -> tuple[dict[str, int], int]:
        avail = max(20, cols - OVERHEAD)
        id_w = max(12, min(max_id_len, max(35, avail // 3)))
        desc_w = max(10, cols - OVERHEAD - id_w)
        return {"id": id_w, "desc": desc_w}, OVERHEAD + id_w + desc_w

    def header(widths: dict[str, int]) -> str:
        return (
            f"{Colors.BOLD}{'':6}{fit_column('Extension ID', widths['id'])} {fit_column('Display Name', W_NAME)} "
            f"{fit_column('Eligible', W_VER)} {fit_column('Description', widths['desc'])}{Colors.ENDC}"
        )

    def row(i: int, widths: dict[str, int], is_cursor: bool, is_selected: bool) -> str:
        res = search_results[i]
        prefix = ">" if is_cursor else " "
        mark = f"{Colors.GREEN}x{Colors.ENDC}" if is_selected else " "
        ver_color = Colors.YELLOW if res["is_held_back"] else Colors.GREEN
        is_installed = res["id"].lower() in installed_ids
        id_color = Colors.GREEN if is_installed else Colors.CYAN
        return (
            f"{prefix} [{mark}] {id_color}{fit_column(res['id'], widths['id'])}{Colors.ENDC} "
            f"{Colors.BOLD}{fit_column(res['displayName'], W_NAME)}{Colors.ENDC} "
            f"{ver_color}{fit_column(res['eligible'], W_VER)}{Colors.ENDC} "
            f"{fit_column(res['description'], widths['desc'])}"
        )

    actions = [
        ("Space", "Toggle", Colors.CYAN),
        ("a", "Toggle All", Colors.CYAN),
        ("\u2191/\u2193", "Move", Colors.CYAN),
        ("Enter", "View Info", Colors.GREEN),
        ("i", "Install", Colors.GREEN),
        ("q/Esc", "Exit", Colors.RED),
    ]

    selected = [False] * n
    cursor_idx = 0
    # Carried across the detail view so returning to the list shows the same
    # window rather than scrolling the cursor's row to the bottom.
    top = 0
    try:
        while True:
            action, selected, cursor_idx, top = run_list_picker(
                n,
                layout,
                header,
                row,
                actions,
                "result",
                selected=selected,
                cursor_idx=cursor_idx,
                top=top,
                extra_keys=("enter", "i", "I"),
            )
            if action == "quit":
                return
            if action in ("i", "I"):
                to_install = [
                    search_results[i]["id"] for i in range(n) if selected[i]
                ] or [search_results[cursor_idx]["id"]]
                break
            # Enter opens the detail view, which can hand back to the list.
            outcome = show_search_item_info(search_results[cursor_idx], config, args)
            if outcome == "exit":
                return
            if outcome == "install":
                to_install = [search_results[cursor_idx]["id"]]
                break
    except KeyboardInterrupt:
        # Ctrl-C while browsing just leaves the picker.
        return
    # Outside the try: Ctrl-C during the install aborts the run (exit 130)
    # rather than being taken for leaving the picker.
    install_search_items(to_install, config, args)


def handle_search(args: argparse.Namespace, config: Mapping[str, object]) -> None:
    targets = resolve_installations(args, config)
    ctx = ExecutionContext(args, targets[0].config)

    if not args.quiet:
        print(
            f"{Colors.BLUE}Searching extension gallery for '{args.query}'...{Colors.ENDC}"
        )

    # The editors list their extensions while the gallery answers. Quiet output
    # never shows which results are installed, so it skips asking.
    installed_probe = None if args.quiet else _start_installed_probe(args, targets)
    results = query_marketplace_search(
        args.query,
        max_results=args.max_results,
        target_platform=ctx.target_platform,
        vscode_version=ctx.vscode_version,
        include_prerelease=ctx.include_prerelease,
        min_release_age=ctx.min_release_age,
        extensions_config=ctx.extensions_config,
        cli_include_prerelease_override=bool(getattr(args, "include_prerelease", None)),
        cli_min_release_age_override=getattr(args, "min_release_age", None) is not None,
        service_url=ctx.service_url,
        token=ctx.token,
    )

    if not results:
        # Quiet output is piped into other commands, which expect only ids.
        print(
            f"No extensions found matching '{args.query}'.",
            file=sys.stderr if args.quiet else sys.stdout,
        )
        return

    # Quiet output is just the ids, so it never reaches VS Code - and it is the
    # form that gets piped into another command, where spawning the editor to
    # answer a question nobody asked is pure latency.
    if args.quiet:
        for r in results:
            print(r["id"])
        return

    installed_exts = _installed_union(installed_probe) if installed_probe else {}

    if HAS_TTY and sys.stdin.isatty() and sys.stdout.isatty():
        interactive_search_flow(results, config, args, installed_exts=installed_exts)
        return

    max_id_len = max((display_width(r["id"]) for r in results), default=35)
    W_NAME = 25
    W_VER = 12
    cols, _ = shutil.get_terminal_size((100, 24))
    avail = max(20, cols - 4 - W_NAME - W_VER)
    W_ID = max(12, min(max_id_len, max(35, avail // 3)))
    W_DESC = max(10, cols - W_ID - W_NAME - W_VER - 4)

    print(
        f"\n{Colors.BOLD}{fit_column('Extension ID', W_ID)} {fit_column('Display Name', W_NAME)} {fit_column('Eligible', W_VER)} {fit_column('Description', W_DESC)}{Colors.ENDC}"
    )
    print("-" * min(cols, W_ID + W_NAME + W_VER + W_DESC + 4))

    for r in results:
        ver_color = Colors.YELLOW if r["is_held_back"] else Colors.GREEN
        is_installed = r["id"].lower() in installed_exts
        id_color = Colors.GREEN if is_installed else Colors.CYAN
        print(
            f"{id_color}{fit_column(r['id'], W_ID)}{Colors.ENDC} "
            f"{Colors.BOLD}{fit_column(r['displayName'], W_NAME)}{Colors.ENDC} "
            f"{ver_color}{fit_column(r['eligible'], W_VER)}{Colors.ENDC} "
            f"{fit_column(r['description'], W_DESC)}"
        )

    print(f"\nFound {len(results)} matching extension(s).")


def handle_info(args: argparse.Namespace, config: Mapping[str, object]) -> None:
    targets = resolve_installations(args, config)
    ctx = ExecutionContext(args, targets[0].config)

    ext_id = args.extension.strip().lower()
    if "@" in ext_id:
        ext_id = ext_id.split("@")[0].strip()

    # The editors answer while the gallery does.
    version_probe = (
        None
        if ctx.no_code_version_check
        else _DaemonTasks([lambda: ctx.vscode_version])
    )
    installed_probe = _DaemonTasks(
        [
            partial(
                query_installed_extensions, ExecutionContext(args, t.config).code_binary
            )
            for t in targets
        ]
    )

    # Anything that is not a well-formed id is treated as a search term, so a
    # malformed one falls back to the gallery search rather than being sent
    # straight to a by-id query that can only answer 'not found'.
    if not is_valid_extension_id(ext_id):
        print(
            f"{Colors.BLUE}Searching extension gallery for '{ext_id}'...{Colors.ENDC}"
        )
        search_results = query_marketplace_search(
            ext_id, max_results=5, service_url=ctx.service_url, token=ctx.token
        )
        if not search_results:
            print(
                f"{Colors.RED}✗ Extension '{ext_id}' not found on extension gallery.{Colors.ENDC}",
                file=sys.stderr,
            )
            sys.exit(1)
        best_match = search_results[0]["id"]
        print(
            f"{Colors.YELLOW}Notice: '{args.extension}' is not a full extension ID. Showing info for top match '{best_match}'.{Colors.ENDC}\n"
        )
        ext_id = best_match

    print(f"{Colors.BLUE}Fetching extension metadata for '{ext_id}'...{Colors.ENDC}")
    marketplace_data = query_marketplace_extensions(
        [ext_id], service_url=ctx.service_url, token=ctx.token
    )
    ext_obj = marketplace_data.get(ext_id)

    if not ext_obj:
        print(
            f"{Colors.RED}✗ Extension '{ext_id}' not found on extension gallery.{Colors.ENDC}",
            file=sys.stderr,
        )
        sys.exit(1)

    vscode_version = version_probe.join()[0] if version_probe else None
    installed_results = installed_probe.join()

    ident = extension_identity(ext_obj)
    full_id = ident.full_id
    display_name = str(ext_obj.get("displayName") or ident.name)
    description = str(ext_obj.get("shortDescription") or "No description provided.")

    versions = ext_obj.get("versions", [])

    ext_cfg_val = ctx.extensions_config.get(full_id, {})
    ext_cfg: Mapping[str, object] = ext_cfg_val if isinstance(ext_cfg_val, dict) else {}
    skipped_val = ext_cfg.get("skip_versions", [])
    skipped_versions = skipped_val if isinstance(skipped_val, (list, tuple)) else []
    eff_include_prerelease, eff_min_age, _ = effective_ext_options(
        ext_cfg,
        ctx.include_prerelease,
        ctx.min_release_age,
        cli_include_prerelease_override=bool(getattr(args, "include_prerelease", None)),
        cli_min_release_age_override=getattr(args, "min_release_age", None) is not None,
    )

    # Same eligibility filter as install/search/update, so what `info` reports as
    # eligible is what those commands would actually pick.
    compatible_versions = filter_versions(
        versions,
        ctx.target_platform,
        vscode_version=vscode_version,
        include_prerelease=eff_include_prerelease,
        skip_versions=skipped_versions,
    )

    latest_ver = "unknown"
    eligible_ver = "unknown"
    is_held_back = False
    latest_ver_obj = None
    eligible_wait: datetime.timedelta | None = None

    if compatible_versions:
        latest_ver_obj = compatible_versions[0]
        latest_ver = latest_ver_obj["version"]
        eligible_ver_obj = first_eligible_version(compatible_versions, eff_min_age)
        if eligible_ver_obj:
            eligible_ver = eligible_ver_obj["version"]
            is_held_back = eligible_ver != latest_ver
            if is_held_back:
                eligible_wait = release_wait_remaining(latest_ver_obj, eff_min_age)
        else:
            eligible_ver = "held back"
            eligible_wait = next_eligible_wait(compatible_versions, eff_min_age)
            is_held_back = True
    elif isinstance(versions, list) and versions and isinstance(versions[0], dict):
        # Nothing compatible with this host; still report the newest published
        # version so the user sees what exists, but flag it as ineligible. This
        # is the one read of `versions` that bypasses filter_versions, so it
        # repeats that function's shape check rather than trusting the payload.
        latest_ver_obj = versions[0]
        latest_ver = str(latest_ver_obj.get("version", "unknown"))
        eligible_ver = "incompatible"
        is_held_back = True

    categories = ext_obj.get("categories", [])
    cat_str = (
        ", ".join(str(c) for c in categories)
        if isinstance(categories, (list, tuple)) and categories
        else "None"
    )

    # Almost everything reported here is gallery metadata, so a missing or
    # broken 'code' binary costs the installed-version line, not the command.
    target_statuses: list[tuple[str, str]] = []
    for idx, (target, (t_exts, t_err)) in enumerate(
        zip(targets, installed_results, strict=True)
    ):
        t_ver = t_exts.get(full_id)
        if t_err:
            t_status = f"{Colors.YELLOW}Unknown (cannot query VS Code){Colors.ENDC}"
        elif t_ver:
            t_status = f"{Colors.GREEN}Installed (v{t_ver}){Colors.ENDC}"
        else:
            t_status = f"{Colors.YELLOW}Not installed{Colors.ENDC}"
        target_statuses.append((target.name or f"installation #{idx + 1}", t_status))

    repo_url = version_property(
        latest_ver_obj, "Microsoft.VisualStudio.Services.Links.Source"
    )
    homepage_url = version_property(
        latest_ver_obj, "Microsoft.VisualStudio.Services.Links.Getstarted"
    )
    pricing = (
        version_property(
            latest_ver_obj, "Microsoft.VisualStudio.Services.Content.Pricing"
        )
        or "Free"
    )

    print(
        f"\n{Colors.BOLD}{Colors.CYAN}{display_name}{Colors.ENDC} ({Colors.BOLD}{full_id}{Colors.ENDC})"
    )
    # Width, not len: CJK and other wide characters occupy two terminal
    # columns, so an underline sized by len() falls short of the name.
    # +3 for the ' (' and ')' that wrap the id on the line above.
    print("=" * (display_width(display_name) + display_width(full_id) + 3))
    print(
        f"  {Colors.BOLD}Publisher:{Colors.ENDC}   {ident.publisher_display} ({ident.publisher})"
    )
    print(
        f"  {Colors.BOLD}Latest Ver:{Colors.ENDC}  v{latest_ver} ({release_date(latest_ver_obj)})"
    )
    if is_held_back:
        if eligible_ver == "incompatible":
            el_str = "none"
            note = "no version compatible with this VS Code/platform"
        elif eligible_ver == "held back":
            el_str = format_held_back(eligible_wait)
            note = "held back by min-release-age policy"
        else:
            el_str = f"v{eligible_ver}"
            note = (
                f"latest eligible in {format_wait_duration(eligible_wait)}; min-release-age policy"
                if eligible_wait is not None
                else "held back by min-release-age policy"
            )
        print(
            f"  {Colors.BOLD}Eligible Ver:{Colors.ENDC} {Colors.YELLOW}{el_str}{Colors.ENDC} ({Colors.YELLOW}{note}{Colors.ENDC})"
        )
    else:
        print(
            f"  {Colors.BOLD}Eligible Ver:{Colors.ENDC} {Colors.GREEN}v{eligible_ver}{Colors.ENDC} ({Colors.GREEN}latest{Colors.ENDC})"
        )
    if len(targets) == 1:
        print(f"  {Colors.BOLD}Status:{Colors.ENDC}      {target_statuses[0][1]}")
    else:
        for idx, (label, t_status) in enumerate(target_statuses):
            prefix = (
                f"  {Colors.BOLD}Status:{Colors.ENDC}     " if idx == 0 else " " * 14
            )
            print(f"{prefix} {Colors.CYAN}{label}{Colors.ENDC}: {t_status}")
    print(f"  {Colors.BOLD}Pricing:{Colors.ENDC}     {pricing}")
    print(f"  {Colors.BOLD}Categories:{Colors.ENDC}  {cat_str}")
    if repo_url:
        print(f"  {Colors.BOLD}Repository:{Colors.ENDC}  {repo_url}")
    if homepage_url and homepage_url != repo_url:
        print(f"  {Colors.BOLD}Homepage:{Colors.ENDC}    {homepage_url}")
    print(f"\n  {Colors.BOLD}Description:{Colors.ENDC}")
    print(f"    {description}\n")


def dir_size(path: str) -> int:
    total = 0
    for root, _dirs, files in os.walk(path):
        for name in files:
            with contextlib.suppress(OSError):
                total += os.path.getsize(os.path.join(root, name))
    return total


def handle_clean(_args: argparse.Namespace, _config: Mapping[str, object]) -> None:
    cache_dir = get_cache_dir()
    temp_dir = tempfile.gettempdir()

    cleaned_files = 0
    freed_bytes = 0

    print(f"{Colors.BLUE}Cleaning cached data and temporary files...{Colors.ENDC}")

    now = time.time()

    if cache_dir and os.path.exists(cache_dir):
        for f in os.listdir(cache_dir):
            if is_cache_file(f):
                fp = os.path.join(cache_dir, f)
                try:
                    # Same one-hour grace period as the temp directory below: a
                    # young .tmp is probably a concurrent run still writing it.
                    if is_cache_temp_file(f) and now - os.path.getmtime(fp) <= 3600:
                        continue
                    size = os.path.getsize(fp)
                    os.remove(fp)
                    cleaned_files += 1
                    freed_bytes += size
                except OSError:
                    pass

    # Every cached package, whatever its age; a young .part is a concurrent
    # run's download, which the prune spares.
    vsix_root = vsix_cache_root()
    if vsix_root:
        removed, freed = prune_vsix_cache(vsix_root, datetime.timedelta(0))
        cleaned_files += removed
        freed_bytes += freed

    # Download directories left behind by an interrupted run. Anything younger
    # than an hour may belong to a concurrent invocation, so leave it alone.
    if os.path.exists(temp_dir):
        for f in os.listdir(temp_dir):
            if not f.startswith("code-extensions-"):
                continue
            fp = os.path.join(temp_dir, f)
            if not os.path.isdir(fp) or os.path.islink(fp):
                continue
            try:
                if now - os.path.getmtime(fp) <= 3600:
                    continue
                size = dir_size(fp)
                shutil.rmtree(fp)
                cleaned_files += 1
                freed_bytes += size
            except OSError:
                pass

    freed_kb = freed_bytes / 1024.0
    if freed_kb > 1024:
        freed_str = f"{freed_kb / 1024.0:.2f} MB"
    else:
        freed_str = f"{freed_kb:.1f} KB"

    print(
        f"{Colors.GREEN}✓ Cleaned {cleaned_files} file(s) ({freed_str} freed).{Colors.ENDC}"
    )


# --- CLI surface shared with the shell completion scripts --------------------
#
# The completion scripts repeat the subcommand, alias, config-action and shell
# names that argparse also needs. Both sides are generated from these tables, so
# a name added here reaches the parser and all four scripts at once instead of
# silently going missing from one of them.


class CliChoice(NamedTuple):
    name: str
    aliases: tuple[str, ...]
    summary: str


SUBCOMMANDS = (
    CliChoice("install", (), "Install VS Code extension(s)"),
    CliChoice("update", ("upgrade",), "Check and install updates"),
    CliChoice("remove", ("uninstall", "rm"), "Remove installed extension(s)"),
    CliChoice("list", ("ls",), "List installed extensions"),
    CliChoice("search", (), "Search the extension gallery"),
    CliChoice("info", ("show",), "Show detailed metadata for an extension"),
    CliChoice("clean", (), "Purge the API and package caches and temporary files"),
    CliChoice("config", (), "View or modify configuration settings"),
    CliChoice("completion", (), "Generate a shell completion script"),
)

CONFIG_ACTIONS = (
    CliChoice("list", (), "List all configuration settings"),
    CliChoice("get", (), "Get a configuration key value"),
    CliChoice("set", (), "Set a configuration key value"),
    CliChoice("unset", ("delete",), "Unset a configuration key"),
    CliChoice("edit", (), "Open configuration file in text editor"),
)

COMPLETION_SHELLS = ("bash", "fish", "powershell", "zsh")

CANONICAL_SUBCOMMANDS = tuple(c.name for c in SUBCOMMANDS)
SUBCOMMAND_ALIASES = {c.name: list(c.aliases) for c in SUBCOMMANDS}
CONFIG_ACTION_CHOICES = [n for c in CONFIG_ACTIONS for n in (c.name, *c.aliases)]


def subcommand_names(*names: str) -> list[str]:
    """Canonical subcommand names plus their aliases, in registration order."""
    return [n for name in names for n in (name, *SUBCOMMAND_ALIASES[name])]


class AddArgumentKwargs(TypedDict, total=False):
    action: str | type[argparse.Action]
    nargs: int | str | None
    const: object
    default: object
    type: Callable[[str], object]
    choices: Iterable[object] | None
    required: bool
    metavar: str | tuple[str, ...] | None
    dest: str | None
    version: str


# Options, with the argparse help text and the shorter summary the completion
# scripts show. `value` is None for switches, else (label, zsh completer).
class CliOption(NamedTuple):
    flags: tuple[str, ...]
    help: str
    summary: str
    value: tuple[str, str] | None
    # add_argument's keyword options passed through to parser.add_argument.
    kwargs: AddArgumentKwargs


def _switch(
    flags: tuple[str, ...],
    help_text: str,
    summary: str,
    default: object = None,
    dest: str | None = None,
) -> CliOption:
    kwargs: AddArgumentKwargs = {"action": "store_true", "default": default}
    if dest is not None:
        kwargs["dest"] = dest
    return CliOption(flags, help_text, summary, None, kwargs)


def positive_int(value: str) -> int:
    """argparse type for a count that has to be at least 1."""
    try:
        number = int(value)
    except ValueError:
        raise argparse.ArgumentTypeError(f"invalid int value: {value!r}") from None
    if number < 1:
        raise argparse.ArgumentTypeError(f"must be at least 1, got {number}")
    return number


def _valued(
    flags: tuple[str, ...],
    help_text: str,
    summary: str,
    value: tuple[str, str],
    default: object = None,
    type: Callable[[str], object] | None = None,
    dest: str | None = None,
    action: str | None = None,
) -> CliOption:
    kwargs: AddArgumentKwargs = {"default": default}
    if action is not None:
        kwargs["action"] = action
    if type is not None:
        kwargs["type"] = type
    if dest is not None:
        kwargs["dest"] = dest
    return CliOption(flags, help_text, summary, value, kwargs)


# argparse adds -h/--help itself; the completion scripts have to offer it.
HELP_OPTION = _switch(("-h", "--help"), "Show help message", "Show help message")

GLOBAL_OPTIONS = (
    _valued(
        ("-b", "--code-binary"),
        "Path to VS Code binary/executable or its fork (default: code)",
        "VS Code executable binary or fork",
        ("binary", "_files"),
    ),
    _valued(
        ("-i", "--installation"),
        "Configured installation name to target (repeatable or comma-separated; default: all configured)",
        "Configured installation name to target",
        ("name", ""),
        action="append",
    ),
    _valued(
        ("-s", "--service-url"),
        "VS Code Extension Gallery service API URL",
        "VS Code Extension Gallery service API URL",
        ("url", ""),
    ),
    _switch(
        ("--open-vsx",),
        "Use Open VSX Registry (https://open-vsx.org/vscode/gallery)",
        "Use Open VSX Registry",
    ),
    _valued(
        ("--open-vsx-token",),
        "Access token for Open VSX Registry",
        "Access token for Open VSX Registry",
        ("token", ""),
    ),
)

VERSION_FILTER_OPTIONS = (
    _switch(
        ("-p", "--include-prerelease"),
        "Allow pre-release versions (or include them in update/outdated check)",
        "Allow pre-release versions",
    ),
    _switch(
        ("-V", "--no-code-version-check"),
        "Disable VS Code version compatibility check",
        "Disable VS Code version check",
        dest="no_code_version_check",
    ),
    _valued(
        ("-a", "--min-release-age"),
        "Minimum release age threshold (e.g. 24h, 3d, 0)",
        "Minimum release age threshold",
        ("age", ""),
    ),
)

DOWNLOAD_OPTIONS = (
    _valued(
        ("-d", "--download-dir"),
        "Download directory for .vsix files",
        "Download directory",
        ("dir", "_files -/"),
    ),
)

YES_OPTIONS = (
    _switch(
        ("-y", "--yes"),
        "Non-interactive mode / skip confirmation prompt",
        "Non-interactive mode",
    ),
)

QUIET_OPTIONS = (
    _switch(
        ("-q", "--quiet"),
        "Output raw extension IDs only (one per line, ideal for scripting)",
        "Output raw extension IDs only",
        default=False,
    ),
)

# Options each subcommand adds on top of GLOBAL_OPTIONS, in help-output order.
SUBCOMMAND_OPTIONS = {
    "install": VERSION_FILTER_OPTIONS
    + DOWNLOAD_OPTIONS
    + (
        _valued(
            ("-f", "--file"),
            "File containing extension IDs to install (one per line)",
            "File containing extension IDs",
            ("file", "_files"),
        ),
        _switch(
            ("--force",),
            "Force re-installation even if the target version is already installed "
            "(never downgrades unless a version is given)",
            "Force re-installation",
            default=False,
        ),
        _switch(
            ("-y", "--yes"),
            "Non-interactive mode (install a pinned version even when held back; "
            "otherwise skip held-back extensions instead of prompting)",
            "Non-interactive mode",
        ),
    ),
    "update": VERSION_FILTER_OPTIONS
    + DOWNLOAD_OPTIONS
    + YES_OPTIONS
    + (
        _switch(
            ("-n", "--dry-run"),
            "Perform a dry run (show available updates without downloading or installing)",
            "Perform dry run without downloading or installing",
        ),
    ),
    "remove": YES_OPTIONS,
    "list": VERSION_FILTER_OPTIONS
    + QUIET_OPTIONS
    + (
        _switch(
            ("-u", "--outdated"),
            "List only extensions that have updates available",
            "List extensions with updates available",
            default=False,
        ),
    ),
    "search": VERSION_FILTER_OPTIONS
    + QUIET_OPTIONS
    + (
        _valued(
            ("-n", "--max-results"),
            "Maximum number of search results to return (default: 15)",
            "Maximum search results",
            ("number", ""),
            default=15,
            type=positive_int,
        ),
    ),
    "info": (),
    "clean": (),
    "config": (),
    "completion": (),
}


def add_options(
    parser: argparse.ArgumentParser,
    options: Sequence[CliOption],
    *,
    suppress_defaults: bool = False,
) -> argparse.ArgumentParser:
    for opt in options:
        kwargs: AddArgumentKwargs = {**opt.kwargs}
        if suppress_defaults and "default" in kwargs:
            kwargs["default"] = argparse.SUPPRESS
        parser.add_argument(*opt.flags, help=opt.help, **kwargs)
    return parser


def _fish_option(opt: CliOption, predicate: str | None = None) -> str:
    parts = ["complete -c code-extensions"]
    if predicate:
        parts.append(f'-n "{predicate}"')
    parts += [
        f"-l {flag[2:]}" if flag.startswith("--") else f"-s {flag[1:]}"
        for flag in opt.flags
    ]
    parts.append(f'-d "{opt.summary}"')
    if opt.value:
        parts.append("-r")
        if "_files" in opt.value[1]:
            parts.append("-F")
    return " ".join(parts)


def _fish_subcommand_options() -> str:
    """One completion line per option, listing every subcommand that takes it."""
    grouped: dict[tuple[tuple[str, ...], str], tuple[CliOption, list[str]]] = {}
    for name in CANONICAL_SUBCOMMANDS:
        for opt in SUBCOMMAND_OPTIONS[name]:
            grouped.setdefault((opt.flags, opt.summary), (opt, []))[1].append(name)
    return "\n".join(
        _fish_option(
            opt,
            "__fish_seen_subcommand_from " + " ".join(subcommand_names(*names)),
        )
        for opt, names in grouped.values()
    )


def _bash_flags(options: Sequence[CliOption]) -> str:
    return " ".join(flag for opt in options for flag in opt.flags)


def _zsh_option(opt: CliOption) -> str:
    value = f":{opt.value[0]}:{opt.value[1]}" if opt.value else ""
    if len(opt.flags) == 1:
        return f"'{opt.flags[0]}[{opt.summary}]{value}'"
    short, long = opt.flags
    return f"'({short} {long})'{{{short},{long}}}'[{opt.summary}]{value}'"


def _zsh_options(options: Sequence[CliOption], indent: int) -> str:
    pad = " " * indent
    return " \\\n".join(pad + _zsh_option(opt) for opt in options)


# @@ALIASES:remove,info@@ expands to those subcommands and their aliases, joined
# the way the target shell spells a set of alternatives; the other markers are
# filled in per script below.
_ALIAS_MARKER_RE = re.compile(r"@@ALIASES:([a-z,]+)@@")
_FLAGS_MARKER_RE = re.compile(r"@@FLAGS:([a-z]+)@@")


def _render_completion(
    template: str,
    join_names: Callable[[Sequence[str]], str],
    markers: Mapping[str, str],
    format_flags: Callable[[str], str] | None = None,
) -> str:
    script = _ALIAS_MARKER_RE.sub(
        lambda m: join_names(subcommand_names(*m.group(1).split(","))), template
    )
    if format_flags:
        script = _FLAGS_MARKER_RE.sub(lambda m: format_flags(m.group(1)), script)
    for marker, value in markers.items():
        script = script.replace(f"@@{marker}@@", value)
    if "@@" in script:
        # An unresolved marker would be emitted into the user's shell startup.
        raise RuntimeError(f"unfilled marker in completion script: {script}")
    return script


_FISH_TEMPLATE = """# Fish completion script for code-extensions

complete -c code-extensions -f

@@SUBCOMMANDS@@

@@GLOBAL_OPTIONS@@

complete -c code-extensions -n "__fish_seen_subcommand_from @@ALIASES:config@@" -a "@@CONFIG_ACTIONS@@"
complete -c code-extensions -n "__fish_seen_subcommand_from @@ALIASES:completion@@" -a "@@SHELLS@@"

@@SUBCOMMAND_OPTIONS@@

complete -c code-extensions -n "__fish_seen_subcommand_from @@ALIASES:remove,info,update@@" -a "(code-extensions list -q 2>/dev/null)"
"""

FISH_COMPLETION_SCRIPT = _render_completion(
    _FISH_TEMPLATE,
    " ".join,
    {
        "SUBCOMMANDS": "\n".join(
            f'complete -c code-extensions -n "__fish_use_subcommand"'
            f' -a "{c.name}" -d "{c.summary}"'
            for c in SUBCOMMANDS
        ),
        "CONFIG_ACTIONS": " ".join(c.name for c in CONFIG_ACTIONS),
        "SHELLS": " ".join(COMPLETION_SHELLS),
        "GLOBAL_OPTIONS": "\n".join(
            _fish_option(opt) for opt in (*GLOBAL_OPTIONS, HELP_OPTION)
        ),
        "SUBCOMMAND_OPTIONS": _fish_subcommand_options(),
    },
)

_BASH_TEMPLATE = """# Bash completion script for code-extensions

_code_extensions_completion() {
    local cur prev words cword
    _init_completion -n : 2>/dev/null || {
        cur="${COMP_WORDS[COMP_CWORD]}"
        prev="${COMP_WORDS[COMP_CWORD-1]}"
    }

    local commands="@@COMMANDS@@"
    local config_actions="@@CONFIG_ACTIONS@@"
    local shells="@@SHELLS@@"

    if [[ $COMP_CWORD -eq 1 ]]; then
        COMPREPLY=( $(compgen -W "$commands" -- "$cur") )
        return 0
    fi

    local cmd="${COMP_WORDS[1]}"

    case "$cmd" in
        @@ALIASES:config@@)
            if [[ $COMP_CWORD -eq 2 ]]; then
                COMPREPLY=( $(compgen -W "$config_actions" -- "$cur") )
            fi
            ;;
        @@ALIASES:completion@@)
            if [[ $COMP_CWORD -eq 2 ]]; then
                COMPREPLY=( $(compgen -W "$shells" -- "$cur") )
            fi
            ;;
        @@ALIASES:remove@@)
            if [[ "$cur" == -* ]]; then
                COMPREPLY=( $(compgen -W "@@FLAGS:remove@@" -- "$cur") )
            else
                local installed
                installed=$(code-extensions list -q 2>/dev/null)
                COMPREPLY=( $(compgen -W "$installed" -- "$cur") )
            fi
            ;;
        @@ALIASES:update@@)
            if [[ "$cur" == -* ]]; then
                COMPREPLY=( $(compgen -W "@@FLAGS:update@@" -- "$cur") )
            else
                local installed
                installed=$(code-extensions list -q 2>/dev/null)
                COMPREPLY=( $(compgen -W "$installed" -- "$cur") )
            fi
            ;;
        @@ALIASES:info@@)
            if [[ "$cur" == -* ]]; then
                COMPREPLY=( $(compgen -W "@@FLAGS:info@@" -- "$cur") )
            else
                local installed
                installed=$(code-extensions list -q 2>/dev/null)
                COMPREPLY=( $(compgen -W "$installed" -- "$cur") )
            fi
            ;;
        @@ALIASES:install@@)
            COMPREPLY=( $(compgen -W "@@FLAGS:install@@" -- "$cur") )
            ;;
        @@ALIASES:list@@)
            COMPREPLY=( $(compgen -W "@@FLAGS:list@@" -- "$cur") )
            ;;
        @@ALIASES:search@@)
            COMPREPLY=( $(compgen -W "@@FLAGS:search@@" -- "$cur") )
            ;;
        *)
            COMPREPLY=( $(compgen -W "@@GLOBAL_FLAGS@@" -- "$cur") )
            ;;
    esac
}

complete -F _code_extensions_completion code-extensions
"""

BASH_COMPLETION_SCRIPT = _render_completion(
    _BASH_TEMPLATE,
    "|".join,
    {
        "COMMANDS": " ".join(CANONICAL_SUBCOMMANDS),
        "CONFIG_ACTIONS": " ".join(c.name for c in CONFIG_ACTIONS),
        "SHELLS": " ".join(COMPLETION_SHELLS),
        "GLOBAL_FLAGS": _bash_flags((*GLOBAL_OPTIONS, HELP_OPTION)),
    },
    # bash has no per-subcommand option state, so every branch offers the
    # global options too, exactly like the parser accepts them.
    format_flags=lambda name: _bash_flags(
        (*SUBCOMMAND_OPTIONS[name], *GLOBAL_OPTIONS, HELP_OPTION)
    ),
)

_ZSH_TEMPLATE = """#compdef code-extensions

_code_extensions() {
    local -a commands
    commands=(
@@ZSH_COMMANDS@@
    )

    local -a config_actions
    config_actions=(
@@ZSH_CONFIG_ACTIONS@@
    )

    local -a shells
    shells=(@@ZSH_SHELLS@@)

    _arguments -C \\
@@ZSH_GLOBAL_OPTIONS@@ \\
        '1: :->command' \\
        '*:: :->args'

    case $state in
        command)
            _describe -t commands 'code-extensions command' commands
            ;;
        args)
            case $words[1] in
                @@ALIASES:config@@)
                    # Not _values: it reads 'name:summary' as an option taking
                    # a value and would insert 'name='.
                    _describe -t actions 'config action' config_actions
                    ;;
                @@ALIASES:completion@@)
                    _values 'shell' $shells
                    ;;
                @@ALIASES:remove@@)
                    local -a installed
                    installed=($(code-extensions list -q 2>/dev/null))
                    _arguments \\
@@FLAGS:remove@@ \\
                        '*:installed extension:($installed)'
                    ;;
                @@ALIASES:info@@)
                    local -a installed
                    installed=($(code-extensions list -q 2>/dev/null))
                    _values 'installed extensions' $installed
                    ;;
                @@ALIASES:update@@)
                    local -a installed
                    installed=($(code-extensions list -q 2>/dev/null))
                    _arguments \\
@@FLAGS:update@@ \\
                        '*:installed extension:($installed)'
                    ;;
                @@ALIASES:install@@)
                    _arguments \\
@@FLAGS:install@@
                    ;;
                @@ALIASES:list@@)
                    _arguments \\
@@FLAGS:list@@
                    ;;
                @@ALIASES:search@@)
                    _arguments \\
@@FLAGS:search@@
                    ;;
            esac
            ;;
    esac
}

if [[ $zsh_eval_context[-1] == (loadautofunc|shfunc) ]]; then
    # Autoloaded from fpath: this file is the completion function's body, run
    # as loadautofunc on the first call and as shfunc on every later one.
    _code_extensions "$@"
else
    # Run through eval or source: register the function for later.
    compdef _code_extensions code-extensions
fi
"""

ZSH_COMPLETION_SCRIPT = _render_completion(
    _ZSH_TEMPLATE,
    "|".join,
    {
        "ZSH_COMMANDS": "\n".join(
            f"        '{c.name}:{c.summary}'" for c in SUBCOMMANDS
        ),
        "ZSH_CONFIG_ACTIONS": "\n".join(
            f"        '{c.name}:{c.summary}'" for c in CONFIG_ACTIONS
        ),
        "ZSH_SHELLS": " ".join(f"'{sh}'" for sh in COMPLETION_SHELLS),
        "ZSH_GLOBAL_OPTIONS": _zsh_options((*GLOBAL_OPTIONS, HELP_OPTION), 8),
    },
    format_flags=lambda name: _zsh_options(SUBCOMMAND_OPTIONS[name], 24),
)

_POWERSHELL_TEMPLATE = """# PowerShell completion script for code-extensions

Register-ArgumentCompleter -Native -CommandName 'code-extensions' -ScriptBlock {
    param($wordToComplete, $commandAst, $cursorPosition)

    $commandElements = $commandAst.CommandElements
    $command = $commandElements[1].Value
    # After a space the word being completed is empty and has no element yet.
    $position = $commandElements.Count
    if (-not $wordToComplete) { $position++ }

    $subcommands = @@PS_COMMANDS@@
    $configActions = @@PS_CONFIG_ACTIONS@@
    $shells = @@PS_SHELLS@@

    if ($position -eq 2) {
        $subcommands | Where-Object { $_ -like "$wordToComplete*" } | ForEach-Object {
            [System.Management.Automation.CompletionResult]::new($_, $_, 'ParameterValue', $_)
        }
        return
    }

    switch ($command) {
        { $_ -in @@ALIASES:config@@ } {
            if ($position -eq 3) {
                $configActions | Where-Object { $_ -like "$wordToComplete*" } | ForEach-Object {
                    [System.Management.Automation.CompletionResult]::new($_, $_, 'ParameterValue', $_)
                }
            }
        }
        { $_ -in @@ALIASES:completion@@ } {
            if ($position -eq 3) {
                $shells | Where-Object { $_ -like "$wordToComplete*" } | ForEach-Object {
                    [System.Management.Automation.CompletionResult]::new($_, $_, 'ParameterValue', $_)
                }
            }
        }
        { $_ -in @@ALIASES:remove,info,update@@ } {
            $installed = code-extensions list -q 2>$null
            $installed | Where-Object { $_ -like "$wordToComplete*" } | ForEach-Object {
                [System.Management.Automation.CompletionResult]::new($_, $_, 'ParameterValue', $_)
            }
        }
    }
}
"""


def _ps_array(names: Sequence[str]) -> str:
    return "@(" + ", ".join(f"'{n}'" for n in names) + ")"


POWERSHELL_COMPLETION_SCRIPT = _render_completion(
    _POWERSHELL_TEMPLATE,
    _ps_array,
    {
        "PS_COMMANDS": _ps_array(CANONICAL_SUBCOMMANDS),
        "PS_CONFIG_ACTIONS": _ps_array([c.name for c in CONFIG_ACTIONS]),
        "PS_SHELLS": _ps_array(COMPLETION_SHELLS),
    },
)

SHELL_COMPLETION_SCRIPTS = {
    "bash": BASH_COMPLETION_SCRIPT,
    "fish": FISH_COMPLETION_SCRIPT,
    "powershell": POWERSHELL_COMPLETION_SCRIPT,
    "zsh": ZSH_COMPLETION_SCRIPT,
}


# Executable names of the supported shells. Windows PowerShell and PowerShell 7
# run as different executables.
_SHELL_PROCESS_NAMES = {
    "bash": "bash",
    "fish": "fish",
    "zsh": "zsh",
    "powershell": "powershell",
    "pwsh": "powershell",
}

# How many ancestors to inspect before giving up, enough to see past a wrapper
# such as `uv run` without wandering up to the session manager.
_SHELL_DETECT_MAX_DEPTH = 8


def _shell_from_process_name(name: str) -> str | None:
    """The supported shell a process or $SHELL name refers to, if any."""
    # A login shell is reported as "-bash", ps on macOS gives full paths and
    # Windows names end in ".exe".
    base = os.path.basename(name.strip()).lstrip("-").lower()
    base = base.removesuffix(".exe")
    return _SHELL_PROCESS_NAMES.get(base)


def _process_parent_and_name(pid: int) -> tuple[int, str] | None:
    """The parent pid and executable name of a process, or None if unknown."""
    try:
        with open(f"/proc/{pid}/stat", encoding="utf-8") as f:
            stat = f.read()
    except OSError:
        pass
    else:
        # "pid (comm) state ppid ...": comm may itself contain spaces and
        # parentheses, so split on the last closing one.
        head, _, rest = stat.rpartition(")")
        fields = rest.split()
        if "(" not in head or len(fields) < 2 or not fields[1].isdigit():
            return None
        return int(fields[1]), head.partition("(")[2]
    try:
        result = subprocess.run(
            ["ps", "-o", "ppid=,comm=", "-p", str(pid)],
            capture_output=True,
            text=True,
            check=False,
        )
    except OSError:
        return None
    ppid, _, name = result.stdout.strip().partition(" ")
    if result.returncode != 0 or not ppid.isdigit():
        return None
    return int(ppid), name.strip()


def detect_shell() -> str | None:
    """The supported shell this command was run from, or None if unknown.

    Looks for the nearest shell among the parent processes, since $SHELL names
    the login shell rather than the one in use, and falls back to $SHELL when
    the process tree cannot be read.
    """
    pid = os.getppid()
    for _ in range(_SHELL_DETECT_MAX_DEPTH):
        if pid <= 1:
            break
        info = _process_parent_and_name(pid)
        if info is None:
            break
        pid, name = info
        shell = _shell_from_process_name(name)
        if shell is not None:
            return shell
    return _shell_from_process_name(os.environ.get("SHELL", ""))


def handle_completion(args: argparse.Namespace, _config: Mapping[str, object]) -> None:
    requested = args.shell if args.shell is not None else detect_shell()
    if requested is None:
        print(
            f"{Colors.RED}Error: Could not detect the current shell. "
            f"Pass one of: {', '.join(COMPLETION_SHELLS)}{Colors.ENDC}",
            file=sys.stderr,
        )
        sys.exit(1)
    shell = requested.lower().strip()
    script = SHELL_COMPLETION_SCRIPTS.get(shell)
    if script is None:
        print(
            f"{Colors.RED}Error: Unsupported shell '{shell}'. "
            f"Supported: {', '.join(COMPLETION_SHELLS)}{Colors.ENDC}",
            file=sys.stderr,
        )
        sys.exit(1)
    sys.stdout.write(script.strip() + "\n")


HANDLERS = {
    "install": handle_install,
    "update": handle_update,
    "remove": handle_remove,
    "list": handle_list,
    "search": handle_search,
    "info": handle_info,
    "clean": handle_clean,
    "config": handle_config,
    "completion": handle_completion,
}
for _name, _aliases in SUBCOMMAND_ALIASES.items():
    for _alias in _aliases:
        HANDLERS[_alias] = HANDLERS[_name]


def main() -> None:
    enable_colors()
    config = load_config()

    # Options come from SUBCOMMAND_OPTIONS so the parser and the completion
    # scripts cannot disagree about what a subcommand accepts.
    root_parent = add_options(argparse.ArgumentParser(add_help=False), GLOBAL_OPTIONS)
    sub_parent = add_options(
        argparse.ArgumentParser(add_help=False), GLOBAL_OPTIONS, suppress_defaults=True
    )

    parser = argparse.ArgumentParser(
        prog="code-extensions",
        description="VS Code Extension Manager: Install, update, list, search, and remove extensions with security controls.",
        parents=[root_parent],
    )
    subparsers = parser.add_subparsers(dest="command", help="Subcommand to execute")

    # Install sub-parser
    parser_install = subparsers.add_parser(
        "install",
        parents=[sub_parent],
        help="Install VS Code extension(s) by ID (e.g. publisher.name or publisher.name@version)",
    )
    add_options(parser_install, SUBCOMMAND_OPTIONS["install"])
    parser_install.add_argument(
        "extensions",
        nargs="*",
        default=[],
        help="Extension ID(s) to install (e.g. ms-python.python or ms-python.python@2024.1.0)",
    )

    # Update sub-parser
    parser_update = subparsers.add_parser(
        "update",
        aliases=SUBCOMMAND_ALIASES["update"],
        parents=[sub_parent],
        help="Check, download, and install updates for installed extensions",
    )
    add_options(parser_update, SUBCOMMAND_OPTIONS["update"])
    parser_update.add_argument(
        "extensions",
        nargs="*",
        help="Extension ID(s) or partial name(s) to update (default: all installed)",
    )

    # Remove sub-parser
    parser_remove = subparsers.add_parser(
        "remove",
        aliases=SUBCOMMAND_ALIASES["remove"],
        parents=[sub_parent],
        help="Remove installed extension(s)",
    )
    add_options(parser_remove, SUBCOMMAND_OPTIONS["remove"])
    parser_remove.add_argument(
        "extensions",
        nargs="*",
        default=[],
        help="Extension ID(s) to remove (if omitted, launches interactive removal TUI)",
    )

    # List sub-parser
    parser_list = subparsers.add_parser(
        "list",
        aliases=SUBCOMMAND_ALIASES["list"],
        parents=[sub_parent],
        help="List installed extension(s)",
    )
    add_options(parser_list, SUBCOMMAND_OPTIONS["list"])
    parser_list.add_argument(
        "query",
        nargs="?",
        default=None,
        help="Optional search query to filter extensions by ID",
    )

    # Search sub-parser
    parser_search = subparsers.add_parser(
        "search",
        parents=[sub_parent],
        help="Search VS Code Marketplace / Open VSX for extensions",
    )
    add_options(parser_search, SUBCOMMAND_OPTIONS["search"])
    parser_search.add_argument(
        "query",
        help="Search query text (e.g. python, rust, gitlens)",
    )

    # Info / Show sub-parser
    parser_info = subparsers.add_parser(
        "info",
        aliases=SUBCOMMAND_ALIASES["info"],
        parents=[sub_parent],
        help="Show detailed metadata for an extension",
    )
    parser_info.add_argument(
        "extension",
        help="Extension ID (e.g. ms-python.python)",
    )

    # Clean sub-parser
    subparsers.add_parser(
        "clean",
        parents=[sub_parent],
        help="Purge cached API responses, cached .vsix packages and temporary downloads",
    )

    # Config sub-parser
    parser_config = subparsers.add_parser(
        "config",
        parents=[sub_parent],
        help="View or modify configuration settings in config.toml",
    )
    parser_config.add_argument(
        "action",
        nargs="?",
        choices=CONFIG_ACTION_CHOICES,
        default="list",
        help="Action to perform: list, get, set, unset, edit",
    )
    parser_config.add_argument(
        "key",
        nargs="?",
        default=None,
        help="Configuration setting key (e.g. min_release_age or charliermarsh.ruff.min_release_age)",
    )
    parser_config.add_argument(
        "value",
        nargs="?",
        default=None,
        help="Configuration value to set (for 'set' action)",
    )

    # Completion sub-parser
    parser_completion = subparsers.add_parser(
        "completion",
        parents=[sub_parent],
        help=f"Generate shell completion script ({', '.join(COMPLETION_SHELLS)})",
    )
    parser_completion.add_argument(
        "shell",
        nargs="?",
        default=None,
        choices=COMPLETION_SHELLS,
        help="Target shell environment (default: the current shell)",
    )

    # Exclude aliases from the usage and positional argument list in help output.
    # Spelled out rather than derived from argparse's private _choices_actions,
    # whose absence would break every invocation, including --help.
    subparsers.metavar = "{" + ",".join(CANONICAL_SUBCOMMANDS) + "}"

    args = parser.parse_args()

    if not args.command:
        parser.print_help(sys.stderr)
        # Exit 2, argparse's usage-error code, so a script can tell a forgotten
        # subcommand from a successful run of one.
        sys.exit(2)

    try:
        HANDLERS[args.command](args, config)
    except GalleryQueryError as e:
        print(f"{Colors.RED}Error: {e}{Colors.ENDC}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        # Restore the cursor in case we were interrupted inside a TUI.
        if sys.stdout.isatty():
            sys.stdout.write("\033[?25h\n")
            sys.stdout.flush()
        print("Aborted.", file=sys.stderr)
        sys.exit(130)
    except BrokenPipeError:
        # e.g. `code-extensions list -q | head`
        os._exit(0)
    except Exception as e:
        # A terminal that disappears mid-TUI surfaces as termios.error (not an
        # OSError subclass) from the raw-mode restore. There is nowhere left to
        # print a traceback to, so exit like an interrupted run -- but say so on
        # stderr, because the same error also comes from a tcgetattr that fails
        # on a descriptor isatty() nonetheless called a terminal, and vanishing
        # with no output at all leaves nothing to debug.
        if HAS_TTY:
            import termios

            if isinstance(e, termios.error):
                with contextlib.suppress(OSError):
                    print(f"Terminal error: {e}", file=sys.stderr)
                sys.exit(130)
        raise

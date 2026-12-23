# VS Code Extension Manager (`code-extensions`)

A Python script to install, update, list, search, and remove VS Code extensions directly from the VS Code Marketplace or Open VSX Registry. It features an interactive terminal user interface (TUI) for selecting updates, search results, or extensions to remove, along with security controls to mitigate supply-chain attacks.

## Features

- **Subcommands**: Supports `install`, `update`, `list`, `search`, and `remove` commands.
- **Direct VS Code Marketplace API Integration**: Queries extension metadata and package assets directly from the marketplace gallery API.
- **Supply-Chain Security Mitigation**: Holds back releases newer than a specified age (default `24h`) across both `install` and `update` commands to ensure packages have not been compromised or flag-analyzed. This requires VS Code's own extension auto-update to be off (see the note after Installation).
- **Interactive Terminal UI**: Scrollable interactive menus in your terminal to toggle, select, and review updates, search results, or removals.
- **Auto Platform & Architecture Resolution**: Detects and downloads platform-specific `.vsix` packages (e.g. `linux-x64`, `darwin-arm64`, `win32-x64`).
- **VS Code Version Compatibility Checks**: Verifies host VS Code version engine requirements so you never install incompatible extensions.
- **Alternative VS Code Extension Registries & Open VSX**: Query extensions from Open VSX or custom self-hosted VS Code Extension Galleries.
- **Alternative VS Code Forks Supported**: Works with alternative builds or forks (e.g. VSCodium, VS Code Insiders) via `--code-binary`.
- **Package Cache**: Downloaded `.vsix` files are kept in `~/.cache/code-extensions/vsix/` (or under `$XDG_CACHE_HOME`), one folder per gallery (e.g. `marketplace.visualstudio.com-8e527b29`), so updating a second editor to the same versions installs them without downloading again. A package unused for `vsix-cache-max-age` (default `7d`) is removed by the next `install`, or `update` that has updates to apply; set it to `0` to disable the cache, or run `clean` to empty it. An explicit `--download-dir` bypasses the cache.

---

## Installation

Python 3.12 or newer is required. Make the script executable and run:

```bash
chmod +x code-extensions.py
./code-extensions --help
```

No external Python dependencies are required (uses standard library modules like `urllib`, `subprocess`, `argparse`, and `tomllib`). An unparseable config file is skipped with a warning, and `config set`/`config unset` refuse to modify one.

### Disable VS Code's built-in extension auto-update

Required for this tool's version guarantees to hold: the built-in auto-update installs new releases within hours, silently defeating `min-release-age` hold-backs and version pins for every extension. Set in VS Code's user settings:

```json
"extensions.autoUpdate": false
```

Optionally also `"extensions.autoCheckUpdates": false` - that only silences the "update available" indicator.

Installing a `.vsix` normally makes VS Code turn that extension's auto-update off. `code-extensions` restores the previous per-extension auto-update state after an install or update instead, so an extension you left auto-updating keeps doing so (see [Auto-update state](#auto-update-state)).

---

## Usage

```bash
code-extensions <command> [options]
```

### Commands

* `install`: Install extension(s) by ID (e.g. `publisher.name` or `publisher.name@version`).
* `update` (or `upgrade`): Check, download, and install updates for installed extensions.
* `list` (or `ls`): List installed extensions with optional filtering and update checks.
* `search`: Search the VS Code Marketplace / Open VSX for extensions.
* `info` (or `show`): Display detailed metadata and local installation status for an extension.
* `clean`: Purge cached API response JSON files, cached `.vsix` packages and temporary downloads.
* `config`: View or modify global settings and extension-specific rules in `config.toml`.
* `completion`: Generate a shell completion script for bash, fish, powershell or zsh.
* `remove` (or `uninstall`, `rm`): Remove installed extension(s) by ID or interactively select extensions to remove.

### Global Options

Accepted by every command:

* `-b`, `--code-binary <path>`: Path to the VS Code binary/executable or its fork (default: `code`).
* `-i`, `--installation <name>`: Configured installation name to target (repeatable or comma-separated; default: all configured installations). Cannot be combined with `-b`/`--code-binary`.
* `-s`, `--service-url <url>`: Extension Gallery service API URL. Blank counts as not given. Overrides `open-vsx = true` from the configuration file. A token from the configuration file is only sent to the gallery configured there: Open VSX, unless `service-url` names another one and `open-vsx = true` is not set. For another gallery, pass `--open-vsx-token`.
* `--open-vsx`: Use the Open VSX Registry (`https://open-vsx.org/vscode/gallery`) instead of the Marketplace.
* `--open-vsx-token <token>`: Access token for the Open VSX Registry. Blank counts as not given. Without it or a token configured for Open VSX, `OVSX_PAT` from the environment is used, for Open VSX only. No token is sent to Open VSX over `http://`.

### 1. `install` Command

```bash
code-extensions install [extension-id...] [options]
```

* Installs specified extension(s). Supports explicit version parameter (e.g., `ms-python.python@2024.1.0`).
* Supports batch importing extensions from a text file using `-f` / `--file`.
* Respects `min-release-age` policy. If the latest release is too fresh, automatically selects the latest age-eligible version, or warns before proceeding.

**Options**:
* `-f`, `--file <path>`: Text file containing extension IDs to install (one per line).
* `-p`, `--include-prerelease`: Allow pre-release versions.
* `-V`, `--no-code-version-check`: Disable VS Code host compatibility check.
* `-d`, `--download-dir <path>`: Directory for downloading `.vsix` files.
* `-y`, `--yes`: Non-interactive mode. A version pinned with `@` is installed even when it is held back by the release-age policy; an unpinned extension whose only release is held back is skipped rather than prompted for.
* `-a`, `--min-release-age <age>`: Minimum release age threshold (e.g. `24h`, `3d`, `0`).
* `--force`: Force re-installation even if the target version is already installed. If the installed version is newer than the latest age-eligible one, or no version is old enough, that same version is re-installed. If it cannot be (gone from the gallery, incompatible, or in `skip-versions`), nothing is changed; any other version takes an explicit `@version`.

### 2. `update` Command

```bash
code-extensions update [extensions...] [options]
```

* Scans installed extensions, queries marketplace for updates, and launches interactive TUI selection (or auto-installs if `-y`).
* Without a terminal (piped output, cron, CI) the available updates are only reported; pass `-y` to install them.
* Optionally limit the check to one or more extensions by passing full IDs (e.g. `ms-python.python`) or partial names (e.g. `python`, resolved against installed extensions like `info`). Without arguments, all installed extensions are checked.
* Extensions the gallery does not carry are listed as not checked, and so are ones with an `ignore` rule when you name them.

**Options**:
* `-p`, `--include-prerelease`: Include pre-release versions in update check.
* `-n`, `--dry-run`: Perform a dry run (show available updates without downloading or installing).
* `-V`, `--no-code-version-check`: Disable VS Code host compatibility check.
* `-d`, `--download-dir <path>`: Download directory for `.vsix` files.
* `-y`, `--yes`: Non-interactive auto-update.
* `-a`, `--min-release-age <age>`: Minimum release age threshold (e.g. `24h`, `3d`, `0`).

### 3. `list` Command

```bash
code-extensions list [query] [options]
```

* Lists installed extensions, optionally filtering by a search query string.

**Options**:
* `-q`, `--quiet`: Output raw extension IDs only (one per line, ideal for scripting).
* `-u`, `--outdated`: List only extensions that have updates available.
* `-p`, `--include-prerelease`: Count pre-release versions as updates (with `--outdated`).
* `-V`, `--no-code-version-check`: Disable the VS Code version compatibility check (with `--outdated`).
* `-a`, `--min-release-age <age>`: Minimum release age threshold (with `--outdated`).

### 4. `search` Command

```bash
code-extensions search <query> [options]
```

* Searches the VS Code Marketplace or Open VSX Registry for extensions.
* Displays ID, version, display name, and short description. Launches an interactive TUI browser to inspect info or install search results directly.

**Options**:
* `-n`, `--max-results <N>`: Maximum number of search results (default: `15`).
* `-q`, `--quiet`: Output raw extension IDs only (one per line, ideal for piping).
* `-p`, `--include-prerelease`: Include pre-release versions.
* `-V`, `--no-code-version-check`: Disable VS Code host compatibility check.
* `-a`, `--min-release-age <age>`: Minimum release age threshold.

### 5. `info` / `show` Command

```bash
code-extensions info <extension-id>
```

* Displays rich metadata for an extension (publisher, latest version, pricing, repository links, description, eligible version, and local installation status).

### 6. `clean` Command

```bash
code-extensions clean
```

* Purges cached API response JSON files and cached `.vsix` packages (`~/.cache/code-extensions/`), and removes temporary downloaded `.vsix` files.

### 7. `config` Command

```bash
code-extensions config [list|get|set|unset|edit] [key] [value]
```

* View, set, unset, or edit configuration settings and per-extension rules directly in `config.toml`.
* `config edit` opens the configuration file in your default editor (`$CODE_EXTENSIONS_EDITOR`, `$VISUAL`, `$EDITOR`, or system fallback).

**Examples**:
```bash
code-extensions config list
code-extensions config edit
code-extensions config set min_release_age 3d
code-extensions config set code_binary codium
code-extensions config set charliermarsh.ruff.min_release_age 12h
code-extensions config set ms-python.python.ignore true
code-extensions config set installations.code.open_vsx true
code-extensions config get min_release_age
code-extensions config unset charliermarsh.ruff.min_release_age
```

### 8. `completion` Command

```bash
code-extensions completion [shell]
```

* Generates tab completion scripts for **bash**, **fish**, **powershell**, or **zsh**.
* Without `shell`, uses the shell it is run from (falling back to `$SHELL`). On Windows, pass the shell explicitly.

**Usage**:
```bash
# Fish shell (add to ~/.config/fish/config.fish)
code-extensions completion fish | source

# Bash shell (add to ~/.bashrc)
eval "$(code-extensions completion bash)"

# Zsh shell (add to ~/.zshrc, after compinit)
eval "$(code-extensions completion zsh)"

# PowerShell (add to $PROFILE)
code-extensions completion powershell | Out-String | Invoke-Expression
```

### 9. `remove` Command

```bash
code-extensions remove [extension-id...] [options]
```

* Removes specified extension(s). Supports aliases `uninstall` and `rm`.
* If no extension IDs are passed, launches an interactive TUI listing all installed extensions to select which ones to remove.

**Options**:
* `-y`, `--yes`: Skip confirmation prompt.

---

## Configuration File

Set defaults and per-extension rules in `~/.config/code-extensions/config.toml` (or `$XDG_CONFIG_HOME/code-extensions/config.toml` when that variable is set). Set `CODE_EXTENSIONS_CONFIG=/path/to/config.toml` to load a different file; a `config.toml` in the current working directory is *not* picked up automatically, because the file can name the executable to run and the gallery to download from. Because the file can hold an access token, it is written owner-only (`0600`, in a `0700` directory) on Unix-like systems; on Windows it inherits the ACLs of its parent directory instead:

```toml
min-release-age = "12h"        # Default release age buffer (e.g., 24h, 3d, 0)
include-prerelease = false
no-code-version-check = false
code-binary = "code"           # Path to executable or fork (e.g., "codium")
download-dir = "~/Downloads"
vsix-cache-max-age = "7d"      # Keep downloaded .vsix files this long after last use (0 disables)
yes = false
open-vsx = false

[installations.code]
code-binary = "/usr/bin/code"

[installations.antigravity-ide]
code-binary = "~/opt/antigravity-ide/bin/antigravity-ide --disable-telemetry"
open-vsx = true

[extensions."ms-python.python"]
ignore = true                  # Ignore during update checks

[extensions."golang.go"]
min-release-age = "3d"         # Require updates/installs for this extension to be at least 3 days old
skip-versions = ["0.39.0"]
```

Settings are resolved in one order everywhere: a flag passed on the command line wins over a per-extension rule, which wins over the global setting, which falls back to the built-in default. So `-a 0` or `-p` always applies, whatever the config file says about that extension.

### Multiple Installations

Define `[installations.<name>]` tables in `config.toml` to manage several VS Code installations (for example VS Code and a fork) in a single run such as `code-extensions update -y`:

* **Supported per-installation keys**: `code-binary` (defaults to `<name>`), `open-vsx`, `service-url`, `open-vsx-token`, `min-release-age`, `include-prerelease`, `no-code-version-check`, and `extensions-dir`. Any unset key inherits the top-level global setting. A global `open-vsx-token` is only sent to the global gallery: Open VSX, unless the global `service-url` names another one and the global `open-vsx` is not `true`. An installation using another gallery needs its own `open-vsx-token`.
* **Targeting**: Without `-i`/`--installation` (or `-b`/`--code-binary`), commands run across every configured `[installations.<name>]` entry in order. Pass `-i name` (repeatable, or `-i name1,name2`) to run on a subset, or `-b <path>` to target a single binary directly.
### Auto-update state

Installing or updating via `.vsix` makes VS Code mark the extension `"pinned": true` in `<extensions-dir>/extensions.json`, which turns its built-in auto-update off. `code-extensions` reads each extension's state before installing and, for the ones that had auto-update on, resets `"pinned": false` once the install succeeds. Extensions that had it off stay off, a first install keeps VS Code's default (off), and `install id@version` is a deliberate version pin, so it stays off too.

The extensions directory is auto-detected from `extensions-dir`, `--extensions-dir` in `code-binary`, `product.json`, or the binary name; set `extensions-dir` globally or per installation when detection fails.

---

## Examples

```bash
# Search marketplace for extensions
./code-extensions search "python debugger"

# Pipe top search result directly into install
./code-extensions search "ruff" -q -n 1 | xargs ./code-extensions install -y

# Install extensions
./code-extensions install ms-python.python golang.go

# Install specific version respecting 12h release age
./code-extensions install ms-python.python@2024.1.0 -a 12h

# List installed extensions matching "python"
./code-extensions list python

# Export list of installed extension IDs to a file
./code-extensions list -q > extensions.txt

# List extensions that have updates available
./code-extensions list --outdated

# Interactive update check
./code-extensions update

# Auto-upgrade all extensions non-interactively
./code-extensions update -y

# Update a single extension (full ID or partial name)
./code-extensions update ms-python.python
./code-extensions update python -y

# Remove extension directly
./code-extensions remove ms-python.python

# Interactive removal menu
./code-extensions remove
```

---

## License

This project is licensed under the GNU General Public License v3.0 or later (GPL-3.0-or-later) - see the [LICENSE](LICENSE) file for details.

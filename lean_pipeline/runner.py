"""Locating, building and running the Lean-side extractor (`extractor/`)."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Iterator

EXTRACTOR_DIR = Path(__file__).resolve().parent.parent / "extractor"
EXCLUDED_DIRS = {"lake-packages", "build", "node_modules"}  # plus every hidden directory (.lake, .git, ...)
EXCLUDED_FILES = {"lakefile.lean"}


class ExtractorError(RuntimeError):
    pass


def _run(cmd: list[str], cwd: Path) -> str:
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if proc.returncode != 0:
        raise ExtractorError(f"command failed: {' '.join(cmd)}\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout


def binary_path() -> Path:
    return EXTRACTOR_DIR / ".lake" / "build" / "bin" / "lean-extract"


def ensure_built(rebuild: bool = False) -> Path:
    """Build the extractor with `lake` if needed (Lean core only; no Mathlib)."""
    exe = binary_path()
    if rebuild or not exe.exists():
        print("[lean-pipeline] building extractor (lake build)...", file=sys.stderr)
        _run(["lake", "build"], cwd=EXTRACTOR_DIR)
    return exe


def sysroot() -> str:
    """Toolchain prefix of the extractor's pinned Lean version."""
    env = os.environ.get("LEAN_SYSROOT")
    if env:
        return env
    return _run(["lean", "--print-prefix"], cwd=EXTRACTOR_DIR).strip()


def find_lean_files(root: Path) -> list[str]:
    files = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in EXCLUDED_DIRS and not d.startswith("."))
        for fn in sorted(filenames):
            if fn.endswith(".lean") and fn not in EXCLUDED_FILES:
                files.append(os.path.relpath(os.path.join(dirpath, fn), root).replace(os.sep, "/"))
    return files


def run_extractor(root: Path, files: list[str]) -> Iterator[dict]:
    """Yield one JSON record per file, streaming from the extractor process."""
    exe = ensure_built()
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as fh:
        fh.write("\n".join(files) + "\n")
        list_file = fh.name
    try:
        with tempfile.TemporaryFile("w+", encoding="utf-8") as err, subprocess.Popen(
            [str(exe), "extract", "--sysroot", sysroot(), "--root", str(root), "--files-from", list_file],
            stdout=subprocess.PIPE, stderr=err, text=True, encoding="utf-8",
        ) as proc:
            assert proc.stdout is not None
            for line in proc.stdout:
                line = line.strip()
                if line:
                    yield json.loads(line)
            if proc.wait() != 0:
                err.seek(0)
                raise ExtractorError(f"lean-extract exited with code {proc.returncode}:\n{err.read()}")
    finally:
        os.unlink(list_file)


def core_names() -> set[str]:
    """Names of all constants in Lean core (cached next to the extractor build)."""
    cache = EXTRACTOR_DIR / ".lake" / "core-names.txt"
    exe = ensure_built()
    if not cache.exists() or cache.stat().st_mtime < exe.stat().st_mtime:
        out = _run([str(exe), "names", "--sysroot", sysroot()], cwd=EXTRACTOR_DIR)
        cache.write_text(out, encoding="utf-8")
    return set(cache.read_text(encoding="utf-8").split())

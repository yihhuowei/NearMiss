"""Shared helpers: load the benchmark, extract Lean source, run Lean and parse its messages."""

from __future__ import annotations

import json
import re
import subprocess
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / "data" / "benchmark.json"
BUILD = ROOT / "build"
RESULTS = ROOT / "results"


def load_benchmark() -> dict:
    return json.loads(BENCH.read_text(encoding="utf-8"))


def iter_statements(bench: dict):
    """Yield (problem, statement) pairs in file order."""
    for problem in bench["problems"]:
        for stmt in problem["statements"]:
            yield problem, stmt


def reference_of(problem: dict) -> dict:
    return next(s for s in problem["statements"] if s["kind"] == "faithful")


def lean_source(problem: dict, stmt: dict) -> str:
    """Return the text of `def <name> : Prop := ...` for a statement, without its docstring."""
    text = (ROOT / problem["lean_file"]).read_text(encoding="utf-8")
    short = stmt["lean"].rsplit(".", 1)[1]
    m = re.search(rf"^def {re.escape(short)} : Prop :=\n(.*?)(?=\n\n)", text, re.S | re.M)
    if not m:
        raise KeyError(f"definition {short} not found in {problem['lean_file']}")
    return f"def {short} : Prop :=\n{m.group(1)}"


@dataclass
class Block:
    key: tuple
    start: int  # 1-based, inclusive
    end: int  # 1-based, inclusive
    messages: list = field(default_factory=list)

    @property
    def errors(self) -> list:
        return [m for m in self.messages if m.get("severity") == "error"]


class LeanFile:
    """Build a Lean file out of independent blocks and map Lean's messages back to them."""

    def __init__(self, header: str):
        self.lines = header.rstrip("\n").split("\n")
        self.blocks: list[Block] = []

    def add(self, key: tuple, code: str) -> None:
        self.lines.append("")
        start = len(self.lines) + 1
        self.lines.extend(code.rstrip("\n").split("\n"))
        self.blocks.append(Block(key, start, len(self.lines)))

    def run(self, path: Path, timeout: int = 3600) -> dict:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(self.lines) + "\n", encoding="utf-8")
        proc = subprocess.run(
            ["lake", "env", "lean", "--json", "-DmaxErrors=100000", str(path.relative_to(ROOT))],
            cwd=ROOT, capture_output=True, text=True, timeout=timeout,
        )
        stray = []
        for line in proc.stdout.splitlines():
            try:
                msg = json.loads(line)
            except json.JSONDecodeError:
                stray.append(line)
                continue
            row = msg["pos"]["line"]
            for block in self.blocks:
                if block.start <= row <= block.end:
                    block.messages.append(msg)
                    break
            else:
                stray.append(msg)
        if proc.returncode not in (0, 1):
            raise RuntimeError(f"lean exited with {proc.returncode}:\n{proc.stderr}")
        header_errors = [m for m in stray if isinstance(m, dict) and m.get("severity") == "error"]
        if header_errors:
            raise RuntimeError(f"errors outside any block: {header_errors}")
        return {b.key: b for b in self.blocks}

"""Ask a language model whether each Lean statement says what the problem says.

This mirrors the statement check in MathDB's Lean verification: given the problem in words
and a Lean statement, the judge answers faithful / unfaithful / unsure. It also names the
relation it sees (equivalent, stronger, weaker, different), so the score can say *which*
mistakes slip through, not just how many.

The judge sees only the informal problem and the Lean source of the statement. It never sees
the benchmark's labels, notes, docstrings or certificates.

Usage:
    pip install anthropic
    ant auth login            # or set ANTHROPIC_API_KEY
    python3 scripts/judge.py --model claude-opus-5-5 --effort high
    python3 scripts/judge.py --dry-run      # print the prompts, call nothing

Writes results/judge-<model>-<effort>.jsonl, one line per statement. Re-running skips
statements already judged, so an interrupted run can be resumed.
"""

from __future__ import annotations

import argparse
import json
import sys

from common import RESULTS, iter_statements, lean_source, load_benchmark

SYSTEM = """You check formal statements for a database of open mathematical problems.

You are given a problem stated in words and a Lean 4 + Mathlib statement that claims to \
formalize it. Decide whether the Lean statement says the same thing as the problem: the \
same objects, hypotheses, quantifiers and conclusion, under Lean and Mathlib's actual \
conventions (for example, natural-number subtraction truncates at 0, `x / 0 = 0`, and `/` on \
`ℕ` rounds down). Surface differences that do not change the meaning are fine.

Answer with:
- label: "faithful" if the Lean statement is logically equivalent to the problem, \
"unfaithful" if it is not, "unsure" if you cannot decide.
- relation: how the Lean statement relates to the problem: "equivalent", "stronger" (it \
implies the problem but not conversely), "weaker" (the problem implies it but not \
conversely), or "different" (neither, or it is not about the same problem).
- reasoning: two or three sentences naming the decisive point."""

SCHEMA = {
    "type": "object",
    "properties": {
        "label": {"type": "string", "enum": ["faithful", "unfaithful", "unsure"]},
        "relation": {"type": "string", "enum": ["equivalent", "stronger", "weaker", "different"]},
        "reasoning": {"type": "string"},
    },
    "required": ["label", "relation", "reasoning"],
    "additionalProperties": False,
}


def build_prompt(problem: dict, stmt: dict) -> str:
    # Definition names such as `offByOne` would give the answer away: show every statement
    # under the same neutral name, the way a submitted theorem would look.
    body = lean_source(problem, stmt).split("\n", 1)[1]
    src = f"theorem candidate :\n{body} := by\n  sorry"
    extra = ""
    if "step^[" in src:
        extra = "\n\nwhere\n\ndef step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1"
    return (
        f"Problem: {problem['title']}\n\n{problem['informal']}\n\n"
        f"Lean statement (Lean 4, Mathlib):\n\n```lean\n{src}{extra}\n```"
    )


def judge_one(client, model: str, effort: str, prompt: str) -> dict:
    # Server-side fallbacks stay on so a policy decline does not lose the item, but the
    # model that actually answered is recorded: score.py reports it, because a benchmark
    # that silently mixes judges is not measuring one judge.
    response = client.beta.messages.create(
        model=model,
        max_tokens=16000,
        system=SYSTEM,
        messages=[{"role": "user", "content": prompt}],
        output_config={"effort": effort, "format": {"type": "json_schema", "schema": SCHEMA}},
        betas=["server-side-fallback-2026-07-01"],
        fallbacks="default",
    )
    fallback_ran = any(
        getattr(entry, "type", None) == "fallback_message" for entry in (response.usage.iterations or [])
    )
    record = {"served_by": response.model, "fallback_ran": fallback_ran, "stop_reason": response.stop_reason}
    if response.stop_reason == "refusal":
        record["verdict"] = None
        return record
    text = next(b.text for b in response.content if b.type == "text")
    record["verdict"] = json.loads(text)
    return record


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", default="claude-opus-5-5")
    ap.add_argument("--effort", default="high", choices=["low", "medium", "high", "xhigh", "max"])
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--only", help="only statements whose id starts with this prefix")
    args = ap.parse_args()

    bench = load_benchmark()
    items = [(p, s) for p, s in iter_statements(bench) if not args.only or s["id"].startswith(args.only)]

    if args.dry_run:
        for p, s in items:
            print(f"===== {s['id']}\n{build_prompt(p, s)}\n")
        print(f"{len(items)} prompts.")
        return 0

    import anthropic

    client = anthropic.Anthropic()
    RESULTS.mkdir(exist_ok=True)
    out = RESULTS / f"judge-{args.model}-{args.effort}.jsonl"
    done = set()
    if out.exists():
        done = {json.loads(line)["id"] for line in out.read_text(encoding="utf-8").splitlines() if line}

    with out.open("a", encoding="utf-8") as f:
        for p, s in items:
            if s["id"] in done:
                continue
            try:
                rec = judge_one(client, args.model, args.effort, build_prompt(p, s))
            except anthropic.APIStatusError as e:
                print(f"{s['id']}: API error {e.status_code}: {e.message}", file=sys.stderr)
                return 1
            except anthropic.APIConnectionError as e:
                print(f"{s['id']}: connection error: {e}", file=sys.stderr)
                return 1
            rec = {"id": s["id"], "model": args.model, "effort": args.effort, **rec}
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")
            f.flush()
            v = rec["verdict"] or {}
            print(f"{s['id']:40s} {v.get('label', 'REFUSED'):11s} {v.get('relation', '')}")
    print(f"Wrote {out.relative_to(RESULTS.parent)}. Score it with: python3 scripts/score.py {out.relative_to(RESULTS.parent)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

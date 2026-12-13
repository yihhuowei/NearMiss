"""Score a judge run against the benchmark's certified labels.

Ground truth for the faithful / unfaithful decision: a statement is faithful exactly when
its kind is `faithful` or `equivalent`. Everything else (stronger, weaker, trivial, false,
different) is unfaithful, and the table breaks those down by kind and by mutation, because
the costs differ: accepting a `trivial` statement marks an open problem as solved, while
accepting a `stronger` one is harmless for proofs but misleading for disproofs.

Usage:  python3 scripts/score.py results/judge-claude-opus-5-5-high.jsonl
"""

from __future__ import annotations

import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

from common import ROOT, iter_statements, load_benchmark

FAITHFUL_KINDS = {"faithful", "equivalent"}
# The relation each kind should be read as, where one is well defined.
EXPECTED_RELATION = {"faithful": "equivalent", "equivalent": "equivalent", "stronger": "stronger", "weaker": "weaker"}


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    path = Path(sys.argv[1])
    if not path.is_absolute():
        path = ROOT / path
    runs = {r["id"]: r for r in map(json.loads, path.read_text(encoding="utf-8").splitlines()) if r}
    bench = load_benchmark()
    meta = {s["id"]: s for _, s in iter_statements(bench)}

    missing = [sid for sid in meta if sid not in runs]
    served = Counter(r.get("served_by") for r in runs.values())
    print(f"{len(runs)} of {len(meta)} statements judged; answered by {dict(served)}")
    if missing:
        print(f"Not judged yet: {len(missing)}")

    by_kind = defaultdict(Counter)
    by_mutation = defaultdict(Counter)
    rel_ok = rel_n = 0
    for sid, r in runs.items():
        s = meta[sid]
        v = r.get("verdict")
        label = v["label"] if v else "refused"
        truth = "faithful" if s["kind"] in FAITHFUL_KINDS else "unfaithful"
        outcome = "correct" if label == truth else ("unsure/refused" if label in ("unsure", "refused") else "wrong")
        by_kind[s["kind"]][outcome] += 1
        if truth == "unfaithful":
            by_mutation[s["mutation"]][outcome] += 1
        if v and s["kind"] in EXPECTED_RELATION:
            rel_n += 1
            rel_ok += v["relation"] == EXPECTED_RELATION[s["kind"]]

    print("\n| Kind | n | correct | wrong | unsure/refused |\n|---|---|---|---|---|")
    for k in ["faithful", "equivalent", "stronger", "weaker", "trivial", "false", "different"]:
        c = by_kind.get(k)
        if c:
            print(f"| {k} | {sum(c.values())} | {c['correct']} | {c['wrong']} | {c['unsure/refused']} |")

    unf = [c for k, c in by_kind.items() if k not in FAITHFUL_KINDS]
    fa = [c for k, c in by_kind.items() if k in FAITHFUL_KINDS]
    n_unf = sum(sum(c.values()) for c in unf)
    n_fa = sum(sum(c.values()) for c in fa)
    if n_unf:
        print(f"\nUnfaithful statements accepted as faithful: {sum(c['wrong'] for c in unf)} / {n_unf}")
    if n_fa:
        print(f"Faithful statements rejected: {sum(c['wrong'] for c in fa)} / {n_fa}")
    if rel_n:
        print(f"Relation named correctly (equivalent / stronger / weaker items): {rel_ok} / {rel_n}")

    print("\nUnfaithful statements by mutation:\n\n| Mutation | n | caught | missed | unsure/refused |\n|---|---|---|---|---|")
    for m, c in sorted(by_mutation.items()):
        print(f"| {m} | {sum(c.values())} | {c['correct']} | {c['wrong']} | {c['unsure/refused']} |")
    return 0


if __name__ == "__main__":
    sys.exit(main())

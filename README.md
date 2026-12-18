# NearMiss

> **AI-assisted prototype.** Most of the Lean code, scripts and text here were written by AI coding assistants (Claude and Codex). It has not been peer reviewed.

**Does the Lean statement say what the problem says?**

Lean checks a proof against a statement. It does not check that the statement means what the
problem means. Here is a Lean "proof of Goldbach's conjecture" that compiles:

```lean
def arrowInsteadOfAnd : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, p.Prime → q.Prime → p + q = n

theorem arrowInsteadOfAnd_holds : arrowInsteadOfAnd := by
  intro n _ _
  exact ⟨0, 0, fun h => absurd h Nat.not_prime_zero⟩
```

One `→` where an `∧` belongs, and the existential is satisfied by `p = 0`, which is not prime.

NearMiss is a small benchmark of such near misses for ten problems from
[MathDB](https://mathdb.com). Each problem has a faithful Lean 4 statement and several
deliberately altered variants. Each variant is labelled **equivalent, stronger, weaker, trivial, false**
or **different**, and every label but one comes with a Lean proof of that label. The benchmark
then measures how well automatic checks can tell the variants apart.

## Why this matters for MathDB

MathDB accepts Lean proofs of its problems: Lean checks the proof, and a model checks that the
formal statement matches the problem, where "a theorem stronger than the problem counts". Lean
formalizations now earn part of the Justin Sun Prize awards. So the statement check carries
real weight, and it has two ways to fail:

* It **accepts an unfaithful statement**. A trivially true variant then marks an open problem as
  solved. A false variant that is stronger than the problem lets a "disproof" through: dropping a
  hypothesis makes a statement stronger, and also false.
* It **rejects a faithful statement** written in an unfamiliar but equivalent form.

A single word can carry the whole theorem. Katzarkov, Kontsevich, Pantev and Yu (2025) prove that
a *very general* complex cubic fourfold is irrational. With "every" in place of "very general" the
statement is false, because Pfaffian cubic fourfolds are rational. Mathlib cannot state that
theorem yet, but [`NearMiss/Quantifiers.lean`](NearMiss/Quantifiers.lean) proves a toy with the
same shape, using filters on `ℝ`:

| Reading of the qualifier | Lean | Truth value |
|---|---|---|
| every real number is irrational | `∀ x : ℝ, Irrational x` | false (`not_every`) |
| a general real number (outside a finite set) | `∀ᶠ x in cofinite, Irrational x` | false (`not_general`) |
| a very general real number (outside a countable set) | `∀ᶠ x in cocountable, Irrational x` | true (`very_general`) |

## The benchmark

Ten problems: nine open, plus Bertrand's postulate as a solved control. 46 statements in all.

| Problem | MathDB | Status | Statements | Lean file |
|---|---|---|---|---|
| Goldbach's conjecture | [#316061](https://mathdb.com/p/lfc0774a7c05) | open | 8 | [Goldbach.lean](NearMiss/Problems/Goldbach.lean) |
| Twin prime conjecture | [#316128](https://mathdb.com/p/e9b824eece83) | open | 7 | [TwinPrimes.lean](NearMiss/Problems/TwinPrimes.lean) |
| Legendre's conjecture | [#316127](https://mathdb.com/p/v7de97943859) | open | 5 | [Legendre.lean](NearMiss/Problems/Legendre.lean) |
| Collatz conjecture | [#315917](https://mathdb.com/p/n5af09ab4ad3) | open | 5 | [Collatz.lean](NearMiss/Problems/Collatz.lean) |
| Odd perfect numbers | [#367625](https://mathdb.com/p/t985cfc27ebd) | open | 3 | [OddPerfect.lean](NearMiss/Problems/OddPerfect.lean) |
| Erdős–Straus conjecture | [#316107](https://mathdb.com/p/j22618c3a064) | open | 3 | [ErdosStraus.lean](NearMiss/Problems/ErdosStraus.lean) |
| Landau's n² + 1 problem | [#360896](https://mathdb.com/p/be8064730fa8) | open | 4 | [Landau.lean](NearMiss/Problems/Landau.lean) |
| Lehmer's totient problem | [#316052](https://mathdb.com/p/f0b9e2d0e487) | open | 4 | [Lehmer.lean](NearMiss/Problems/Lehmer.lean) |
| Infinitely many Mersenne primes | [#394582](https://mathdb.com/p/z26a086732d8) | open | 4 | [Mersenne.lean](NearMiss/Problems/Mersenne.lean) |
| Bertrand's postulate | [#408233](https://mathdb.com/p/nd1fdc8f930f) | solved | 3 | [Bertrand.lean](NearMiss/Problems/Bertrand.lean) |

### Labels, each backed by a Lean theorem

| Kind | Count | What is proved in Lean | Should a checker accept it? |
|---|---|---|---|
| faithful | 10 | (the reference statement) | yes |
| equivalent | 10 | `S ↔ orig` | yes |
| stronger | 4 | `S → orig` | as a proof target only |
| weaker | 1 | `orig → S` | no |
| trivial | 7 | `S`, by a short argument, while the problem is open | no |
| false | 13 | `¬ S` | no |
| different | 1 | nothing: the label rests on the literature | no |

[`scripts/check_labels.py`](scripts/check_labels.py) checks every certificate named in
[`data/benchmark.json`](data/benchmark.json): it elaborates each one against the exact type its
label promises and runs `#print axioms` on it.

```
46 statements, 42 certificates checked.
Labels without a Lean certificate: mersenne/plusOne.
All certificates have the promised type and use only standard axioms.
```

So 35 of the 36 variant labels are theorems, not opinions. Each variant is also tagged with the
mutation that produced it:

* off by one
* dropped hypothesis
* quantifier swap
* `→` for `∧`
* operator precedence (`n + 1 ^ 2`)
* bounded range
* ℕ division and subtraction conventions
* swapped implication
* definition slip (σ(n) against the proper divisor sum)
* harmless rewrites

Some of the variants:

* **`collatz/descent`, equivalent.** "Every n > 1 eventually drops below n" is equivalent to
  Collatz, and the Lean proof needs strong induction. A checker that only compares surface syntax
  rejects it.
* **`erdos_straus/natDivision`, trivial.** It is the same equation with `/` on `ℕ`, where
  `4 / n = 0` for `n ≥ 5`. Every case is then easy, so it is provable and says nothing.
* **`legendre/precedence`, false.** `n + 1 ^ 2` parses as `n + 1`.
* **`lehmer/droppedBound`, false and stronger.** Without `1 < n`, the case `n = 1` refutes it.
  Lean also proves it implies Lehmer's problem, so a check that only asks "is it at least as
  strong?" passes it.

## Results 1: cheap automatic flags

Before calling a model, [`scripts/flags.py`](scripts/flags.py) tries a few seconds of Lean
automation on every statement:

* `prove`: `decide`, `omega`, `simp_all`, `aesop`, and small witnesses.
* `refute`: try the original tactics on the negation, then specialize a universal claim
  at 0, 1, 2 or 3. Simplify each instance and use `omega` on any remaining witness bounds.
* `plausible`: random testing.

With the reference statement available, it also tries to prove `S → orig` and `orig → S`.
Full output: [`results/flags.md`](results/flags.md).

| Kind | n | proved | refuted | `plausible` counterexample | flagged |
|---|---|---|---|---|---|
| faithful | 10 | 0 | 0 | 0 | 0 |
| equivalent | 10 | 0 | 0 | 0 | 0 |
| stronger | 4 | 0 | 0 | 0 | 0 |
| weaker | 1 | 0 | 0 | 0 | 0 |
| trivial | 7 | 5 | 0 | 0 | **5** |
| false | 13 | 0 | 5 | 2 | **5** |
| different | 1 | 0 | 0 | 0 | 0 |

What this shows:

* **No false alarms.** No faithful, equivalent or stronger statement was flagged (0 of 24).
* **Most trivial statements fall to automation (5 of 7).** The two that escape are the
  ℕ-division convention trap and the swapped implication in Lehmer's problem.
* **Refutations increased from 3/12 to 4/12 to 5/12** on the original false statements.
  Small inputs exposed an empty interval in Legendre, and linear arithmetic resolved
  Bertrand's strict upper bound. All three versions missed the held-out Goldbach
  variant, bringing the final total to **5/13**. See [predictions and results](TUNING.md).
* **Relations are almost never recovered.** The relation that defines the label was proved for
  1 of 10 equivalent statements, 0 of 4 stronger and 0 of 1 weaker.
* **"Stronger" is not a safe default.** Automation proved `S → orig` for six *false*
  statements. A rule that accepts anything stronger than the problem would wave them through.
  None of them can ever be proved, but each of them can be disproved, and that disproof says
  nothing about the problem.

Cheap flags are worth running, because they are fast and never fired wrongly here. But the hard
cases need a checker that reads meaning.

## Results 2: a model as the statement checker

[`scripts/judge.py`](scripts/judge.py) asks a Claude model the question MathDB's statement check
asks: given the problem in words and a Lean statement, answer faithful, unfaithful or unsure,
and name the relation (equivalent, stronger, weaker, different). The judge sees only the
problem text and the statement, renamed to `theorem candidate`. It never sees the definition
names, the docstrings or the certificates.
[`scripts/score.py`](scripts/score.py) scores the answers by kind and by mutation.

```bash
python3 scripts/judge.py --dry-run                         # print the 46 prompts, call nothing
python3 scripts/judge.py --model claude-opus-5-5 --effort high
python3 scripts/score.py results/judge-claude-opus-5-5-high.jsonl
```

*Not run yet.* Model results will be added here, broken down by model, effort level and
mutation. For scale: a judge that accepts everything passes 25 of the 25 unfaithful
statements.

## A case from MathDB itself

The MathDB entry for Erdős–Straus ([#316107](https://mathdb.com/p/j22618c3a064)) asks, for every
`n ≥ 2`, for positive integers `x, y, z` with `4/n = 1/x + 1/y + 1/z`. A formulation attached to
the same entry (from arXiv:2508.07383) asks for every `a > 2` and *distinct* `b, c, d`. The
range has to move: at `n = 2` there is no solution with distinct denominators, because
`1 + 1/2 + 1/3 < 2`. These are two different formal targets. Before a Lean proof of one can be
credited to the entry, someone has to decide whether it settles the other. This is the kind of
judgment the benchmark is meant to test.

## Run it

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned to Lean and
Mathlib `v4.37.0-rc2`.

```bash
lake exe cache get                 # Mathlib build cache
lake build                         # all statements and certificates
python3 scripts/check_labels.py    # every label has a certificate of the promised type
python3 scripts/flags.py           # cheap automatic flags -> results/flags.{md,json}
```

For the model judge: `pip install anthropic`, then `ant auth login` (or set `ANTHROPIC_API_KEY`).

CI builds the project and runs `check_labels.py` on every push.

## Limitations

* The benchmark is small: 10 problems, 46 statements, all elementary number theory, chosen so
  that Mathlib can state them today.
* The original variants reflect one author's idea of a plausible mistake. The new
  Goldbach example tests a related mutation within a known problem family. Mistakes found in real submissions would be a better source.
* "Faithful" is itself a human judgment. The certificates prove how each variant relates to the
  reference statement, not that the reference matches the words.
* The `different` label is not certified, and `flags.py` uses a fixed tactic list. A stronger
  prover would flag more.

## Next steps

* Scale to about 30 MathDB entries, starting in combinatorics and number theory, using variants
  mined from real formalization attempts as well as hand-written ones.
* Run the judge across models and effort levels, and report the misses by mutation: which kinds
  of error a statement checker misses most often.
* Add problems whose meaning depends on a genericity qualifier ("very general", "for almost
  all"), as Mathlib's algebraic geometry grows.

---

Jhuo-Wei (Joseph) Yi, National Taiwan University. Written for the Caltech SURF project
*MathDB Frontier Benchmark*.

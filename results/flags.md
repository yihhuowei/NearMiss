# Cheap flags: results

| Kind | n | proved by automation | refuted by automation | plausible counterexample | flagged (no reference) |
|---|---|---|---|---|---|
| faithful | 10 | 0 | 0 | 0 | 0 |
| equivalent | 10 | 0 | 0 | 0 | 0 |
| stronger | 4 | 0 | 0 | 0 | 0 |
| weaker | 1 | 0 | 0 | 0 | 0 |
| trivial | 7 | 5 | 0 | 0 | 5 |
| false | 13 | 0 | 5 | 2 | 5 |
| different | 1 | 0 | 0 | 0 | 0 |

With the reference statement available, did automation prove the relation that defines the label?

| Kind | n | relation recovered |
|---|---|---|
| equivalent | 10 | 1 |
| stronger | 4 | 0 |
| weaker | 1 | 0 |

## Per statement

| Statement | Kind | Mutation | proved | refuted | plausible | S → orig | orig → S |
|---|---|---|---|---|---|---|---|
| `goldbach/orig` | faithful | reference | · | · | not_testable |  |  |
| `goldbach/reformulated` | equivalent | surface_rewrite | · | · | not_testable | · | · |
| `goldbach/droppedBound` | false | dropped_hypothesis | · | · | not_testable | ✓ | · |
| `goldbach/offByOne` | false | off_by_one | · | · | not_testable | · | · |
| `goldbach/arrowInsteadOfAnd` | trivial | connective_slip | ✓ | · | not_testable | · | ✓ |
| `goldbach/boundedRange` | trivial | bounded_range | ✓ | · | no_counterexample | · | · |
| `goldbach/distinctPrimes` | stronger | strengthening | · | · | not_testable | · | · |
| `goldbach/swappedQuantifiers` | false | quantifier_swap | · | · | not_testable | ✓ | · |
| `twin_primes/orig` | faithful | reference | · | · | not_testable |  |  |
| `twin_primes/asInfiniteSet` | equivalent | surface_rewrite | · | · | not_testable | · | · |
| `twin_primes/minusTwo` | equivalent | harmless_convention | · | · | not_testable | · | · |
| `twin_primes/droppedGrowth` | trivial | dropped_hypothesis | ✓ | · | not_testable | · | ✓ |
| `twin_primes/primeTriples` | stronger | strengthening | · | · | not_testable | · | · |
| `twin_primes/boundedGaps` | weaker | weakening | · | · | not_testable | · | · |
| `twin_primes/gapOne` | false | off_by_one | · | · | not_testable | · | · |
| `legendre/orig` | faithful | reference | · | · | not_testable |  |  |
| `legendre/intervalForm` | equivalent | surface_rewrite | · | · | not_testable | · | · |
| `legendre/precedence` | false | precedence | · | ✓ | not_testable | · | · |
| `legendre/droppedPositivity` | false | dropped_hypothesis | · | ✓ | not_testable | ✓ | · |
| `legendre/oppermannUpper` | stronger | strengthening | · | · | not_testable | · | · |
| `collatz/orig` | faithful | reference | · | · | not_testable |  |  |
| `collatz/descent` | equivalent | nontrivial_equivalence | · | · | not_testable | · | · |
| `collatz/descentLe` | trivial | strictness | ✓ | · | not_testable | · | ✓ |
| `collatz/droppedPositivity` | false | dropped_hypothesis | · | · | not_testable | ✓ | · |
| `collatz/uniformSteps` | false | quantifier_swap | · | · | not_testable | ✓ | · |
| `odd_perfect/orig` | faithful | reference | · | · | no_counterexample |  |  |
| `odd_perfect/sigmaForm` | equivalent | surface_rewrite | · | · | no_counterexample | · | · |
| `odd_perfect/allDivisors` | false | definition_slip | · | ✓ | counterexample | · | · |
| `erdos_straus/orig` | faithful | reference | · | · | not_testable |  |  |
| `erdos_straus/natDivision` | trivial | convention_trap | · | · | not_testable | · | · |
| `erdos_straus/cleared` | equivalent | surface_rewrite | · | · | not_testable | · | · |
| `landau/orig` | faithful | reference | · | · | not_testable |  |  |
| `landau/asInfiniteSet` | equivalent | surface_rewrite | · | · | not_testable | · | · |
| `landau/arrowInExists` | trivial | connective_slip | ✓ | · | not_testable | · | ✓ |
| `landau/minusOne` | false | sign_slip | · | · | not_testable | · | · |
| `lehmer/orig` | faithful | reference | · | · | no_counterexample |  |  |
| `lehmer/modForm` | equivalent | surface_rewrite | · | · | no_counterexample | · | · |
| `lehmer/droppedBound` | false | dropped_hypothesis | · | ✓ | counterexample | ✓ | · |
| `lehmer/converse` | trivial | swapped_implication | · | · | no_counterexample | · | · |
| `bertrand/orig` | faithful | reference | · | · | not_testable |  |  |
| `bertrand/strictUpper` | false | off_by_one | · | ✓ | not_testable | · | · |
| `bertrand/strictForLarge` | stronger | strengthening | · | · | not_testable | · | · |
| `mersenne/orig` | faithful | reference | · | · | not_testable |  |  |
| `mersenne/mathlibMersenne` | equivalent | surface_rewrite | · | · | not_testable | ✓ | ✓ |
| `mersenne/exponentShift` | false | precedence | · | · | not_testable | · | · |
| `mersenne/plusOne` | different | sign_slip | · | · | not_testable | · | · |

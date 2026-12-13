import Mathlib

/-!
# "Every", "general", "very general": a toy model

Katzarkov, Kontsevich, Pantev and Yu (2025) prove that a *very general* complex cubic
fourfold is irrational. The qualifier carries weight: rational cubic fourfolds exist
(for example the Pfaffian ones, which fill out a Hassett divisor), so the statement is
false for *every* cubic fourfold, and the irrational ones are expected to avoid a countable
union of divisors rather than a single closed subset.

Mathlib cannot yet state that theorem. This file is a toy with the same shape, on `ℝ`
in place of the moduli space, `Irrational` in place of "irrational fourfold", and the
countable dense set `ℚ` in place of the rational locus. Each reading of the qualifier is a
different Lean filter, and they get different truth values:

* every point:                         false
* general point (outside a finite set): false
* very general point (outside a countable set): true

A formalization that turns "very general" into "every" or "general" compiles fine and
states a false theorem.
-/

namespace NearMiss.Quantifiers

open Filter

/-- "Every real number is irrational": false. -/
theorem not_every : ¬ ∀ x : ℝ, Irrational x :=
  fun h => Rat.not_irrational 0 (by simpa using h 0)

/-- "A general real number is irrational", i.e. outside a finite set: false, because the
exceptions are infinite. -/
theorem not_general : ¬ ∀ᶠ x in cofinite, Irrational x := by
  rw [eventually_cofinite]
  intro hfin
  have hinf : (Set.range ((↑) : ℚ → ℝ)).Infinite :=
    Set.infinite_range_of_injective Rat.cast_injective
  apply hinf (hfin.subset _)
  rintro _ ⟨q, rfl⟩
  exact Rat.not_irrational q

/-- "A very general real number is irrational", i.e. outside a countable set: true. -/
theorem very_general : ∀ᶠ x in cocountable, Irrational x := by
  rw [Filter.Eventually, mem_cocountable]
  refine (Set.countable_range ((↑) : ℚ → ℝ)).mono ?_
  intro x hx
  simpa [Irrational] using hx

end NearMiss.Quantifiers

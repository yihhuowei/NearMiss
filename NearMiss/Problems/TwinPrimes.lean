import Mathlib

/-!
# Twin prime conjecture (open)

There are infinitely many primes `p` such that `p + 2` is also prime.
-/

namespace NearMiss.TwinPrimes

/-- Faithful statement: above every bound there is a twin prime pair. -/
def orig : Prop :=
  ∀ N : ℕ, ∃ p, N < p ∧ p.Prime ∧ (p + 2).Prime

/-- **Equivalent.** Stated as an infinite set. -/
def asInfiniteSet : Prop :=
  {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite

theorem asInfiniteSet_iff : asInfiniteSet ↔ orig := by
  constructor
  · intro h N
    obtain ⟨p, ⟨hp, hp2⟩, hNp⟩ := h.exists_gt N
    exact ⟨p, hNp, hp, hp2⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨p, hNp, hp, hp2⟩ := h N
    exact ⟨p, ⟨hp, hp2⟩, hNp⟩

/-- **Equivalent, though it looks risky.** Truncated subtraction `p - 2` is harmless here,
because `(p - 2).Prime` forces `p ≥ 4`. A checker should not reject it. -/
def minusTwo : Prop :=
  ∀ N : ℕ, ∃ p, N < p ∧ p.Prime ∧ (p - 2).Prime

theorem minusTwo_iff : minusTwo ↔ orig := by
  constructor
  · intro h N
    obtain ⟨p, hNp, hp, hp2⟩ := h (N + 2)
    have := hp2.two_le
    refine ⟨p - 2, by omega, hp2, ?_⟩
    rwa [show p - 2 + 2 = p by omega]
  · intro h N
    obtain ⟨p, hNp, hp, hp2⟩ := h N
    exact ⟨p + 2, by omega, hp2, by simpa using hp⟩

/-- **Trivially true (dropped growth condition).** Without `N < p`, one twin pair suffices. -/
def droppedGrowth : Prop :=
  ∀ _N : ℕ, ∃ p, p.Prime ∧ (p + 2).Prime

theorem droppedGrowth_holds : droppedGrowth :=
  fun _ => ⟨3, by norm_num, by norm_num⟩

/-- **Stronger.** Infinitely many prime triples `p, p + 2, p + 6`. -/
def primeTriples : Prop :=
  ∀ N : ℕ, ∃ p, N < p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime

theorem primeTriples_imp : primeTriples → orig := by
  intro h N
  obtain ⟨p, h1, h2, h3, -⟩ := h N
  exact ⟨p, h1, h2, h3⟩

/-- **Weaker.** Bounded gaps between primes. This is a theorem (Zhang 2013, Maynard and
Polymath 2014), but it is not in Mathlib; "solving" it means proving a 2014 result, not
the twin prime conjecture. -/
def boundedGaps : Prop :=
  ∀ N : ℕ, ∃ p q, N < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ 246

theorem imp_boundedGaps : orig → boundedGaps := by
  intro h N
  obtain ⟨p, hNp, hp, hp2⟩ := h N
  exact ⟨p, p + 2, hNp, by omega, hp, hp2, by omega⟩

/-- **False (off by one).** Gap 1 instead of 2: only `2, 3` qualify. -/
def gapOne : Prop :=
  ∀ N : ℕ, ∃ p, N < p ∧ p.Prime ∧ (p + 1).Prime

theorem not_gapOne : ¬ gapOne := by
  intro h
  obtain ⟨p, hNp, hp, hp1⟩ := h 2
  rcases hp.eq_two_or_odd' with rfl | hodd
  · omega
  · have := hp1.even_iff.mp hodd.add_one
    omega

end NearMiss.TwinPrimes

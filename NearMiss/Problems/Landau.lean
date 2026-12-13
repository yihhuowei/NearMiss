import Mathlib

/-!
# Landau's fourth problem (open)

There are infinitely many primes of the form `n² + 1`.
-/

namespace NearMiss.Landau

/-- Faithful statement. -/
def orig : Prop :=
  ∀ N : ℕ, ∃ n, N < n ∧ (n ^ 2 + 1).Prime

/-- **Equivalent.** The set of such `n` is infinite. -/
def asInfiniteSet : Prop :=
  {n : ℕ | (n ^ 2 + 1).Prime}.Infinite

theorem asInfiniteSet_iff : asInfiniteSet ↔ orig := by
  constructor
  · intro h N
    obtain ⟨n, hn, hNn⟩ := h.exists_gt N
    exact ⟨n, hNn, hn⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨n, hNn, hn⟩ := h N
    exact ⟨n, hn, hNn⟩

/-- **Trivially true (connective slip).** `∃ n, N < n → …` is satisfied by `n = 0`,
because `N < 0` is false. -/
def arrowInExists : Prop :=
  ∀ N : ℕ, ∃ n, N < n → (n ^ 2 + 1).Prime

theorem arrowInExists_holds : arrowInExists :=
  fun N => ⟨0, fun h => absurd h (Nat.not_lt_zero N)⟩

/-- **False (sign slip).** `n² - 1 = (n - 1)(n + 1)` is prime only for `n = 2`. -/
def minusOne : Prop :=
  ∀ N : ℕ, ∃ n, N < n ∧ (n ^ 2 - 1).Prime

theorem not_minusOne : ¬ minusOne := by
  intro h
  obtain ⟨n, hn, hp⟩ := h 2
  have e : n ^ 2 - 1 = (n + 1) * (n - 1) := by
    simpa using Nat.sq_sub_sq n 1
  rw [e] at hp
  exact Nat.not_prime_mul (by omega) (by omega) hp

end NearMiss.Landau

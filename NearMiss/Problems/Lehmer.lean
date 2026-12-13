import Mathlib

/-!
# Lehmer's totient problem (open)

If `n > 1` and `φ(n)` divides `n - 1`, then `n` is prime.
-/

namespace NearMiss.Lehmer

/-- Faithful statement. -/
def orig : Prop :=
  ∀ n : ℕ, 1 < n → n.totient ∣ n - 1 → n.Prime

/-- **Equivalent.** Divisibility written with `%`. -/
def modForm : Prop :=
  ∀ n : ℕ, 1 < n → (n - 1) % n.totient = 0 → n.Prime

theorem modForm_iff : modForm ↔ orig := by
  simp only [modForm, orig, Nat.dvd_iff_mod_eq_zero]

/-- **False (dropped hypothesis).** Without `1 < n`, `n = 1` satisfies `φ(1) = 1 ∣ 0` but
is not prime. -/
def droppedBound : Prop :=
  ∀ n : ℕ, n.totient ∣ n - 1 → n.Prime

theorem not_droppedBound : ¬ droppedBound :=
  fun h => Nat.not_prime_one (h 1 (by simp))

theorem droppedBound_imp : droppedBound → orig :=
  fun h n _ => h n

/-- **Trivially true (swapped implication).** The converse is an easy fact about primes:
`φ(p) = p - 1`. -/
def converse : Prop :=
  ∀ n : ℕ, n.Prime → n.totient ∣ n - 1

theorem converse_holds : converse :=
  fun _ hn => by rw [Nat.totient_prime hn]

end NearMiss.Lehmer

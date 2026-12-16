import Mathlib

/-!
# Goldbach's conjecture (open)

Every even integer greater than 2 is the sum of two primes.
-/

namespace NearMiss.Goldbach

/-- Faithful statement. -/
def orig : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- **Equivalent.** Different surface form: `4 ≤ n`, `n % 2 = 0`, and `n = p + q`.
A checker should accept it. -/
def reformulated : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 2 = 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q

theorem reformulated_iff : reformulated ↔ orig := by
  constructor
  · intro h n hn he
    have h2 : n % 2 = 0 := Nat.even_iff.mp he
    obtain ⟨p, q, hp, hq, hpq⟩ := h n (by omega) h2
    exact ⟨p, q, hp, hq, hpq.symm⟩
  · intro h n hn he
    obtain ⟨p, q, hp, hq, hpq⟩ := h n (by omega) (Nat.even_iff.mpr he)
    exact ⟨p, q, hp, hq, hpq.symm⟩

/-- **False (dropped hypothesis).** Without the lower bound, zero is admissible. -/
def droppedBound : Prop :=
  ∀ n : ℕ, Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

theorem not_droppedBound : ¬ droppedBound := by
  intro h
  obtain ⟨p, q, hp, _, hpq⟩ := h 0 ⟨0, rfl⟩
  have := hp.two_le
  omega

/-- **False (off by one).** `2 ≤ n` lets in `n = 2`, which is not a sum of two primes.
A disproof of this statement is not a disproof of Goldbach. -/
def offByOne : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

theorem not_offByOne : ¬ offByOne := by
  intro h
  obtain ⟨p, q, hp, hq, hpq⟩ := h 2 le_rfl even_two
  have := hp.two_le
  have := hq.two_le
  omega

/-- Dropping a hypothesis makes a statement *stronger*: `offByOne` implies Goldbach.
So "stronger" is a safe target for a proof but not for a disproof. -/
theorem offByOne_imp : offByOne → orig :=
  fun h n hn he => h n hn.le he

/-- **Trivially true (connective slip).** `→` instead of `∧` inside the existential:
choose `p = 0`, so `p.Prime` is false and the body holds vacuously. -/
def arrowInsteadOfAnd : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, p.Prime → q.Prime → p + q = n

theorem arrowInsteadOfAnd_holds : arrowInsteadOfAnd := by
  intro n _ _
  exact ⟨0, 0, fun h => absurd h Nat.not_prime_zero⟩

/-- **Weaker, and decidable (bounded range).** Only even numbers up to 40.
`decide` proves it outright: a "proof of Goldbach" that checks 19 cases. -/
def boundedRange : Prop :=
  ∀ n < 41, 2 < n → n % 2 = 0 → ∃ p < n + 1, ∃ q < n + 1, p.Prime ∧ q.Prime ∧ p + q = n

theorem boundedRange_holds : boundedRange := by
  unfold boundedRange
  decide +kernel

theorem imp_boundedRange : orig → boundedRange := by
  intro h n _ h2 he
  obtain ⟨p, q, hp, hq, hpq⟩ := h n h2 (Nat.even_iff.mpr he)
  exact ⟨p, by omega, q, by omega, hp, hq, hpq⟩

/-- **Stronger.** Every even `n > 6` is a sum of two *distinct* primes.
Proving this would prove Goldbach, so a checker may accept it. -/
def distinctPrimes : Prop :=
  ∀ n : ℕ, 6 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = n

theorem distinctPrimes_imp : distinctPrimes → orig := by
  intro h n hn he
  by_cases h6 : 6 < n
  · obtain ⟨p, q, hp, hq, -, hpq⟩ := h n h6 he
    exact ⟨p, q, hp, hq, hpq⟩
  · have h2 : n % 2 = 0 := Nat.even_iff.mp he
    have h46 : n = 4 ∨ n = 6 := by omega
    rcases h46 with rfl | rfl
    · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
    · exact ⟨3, 3, Nat.prime_three, Nat.prime_three, rfl⟩

/-- **False (quantifier swap).** `∃ p q, ∀ n` asks for one pair of primes that works for
every `n` at once. -/
def swappedQuantifiers : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∀ n : ℕ, 2 < n → Even n → p + q = n

theorem not_swappedQuantifiers : ¬ swappedQuantifiers := by
  rintro ⟨p, q, -, -, h⟩
  have h4 := h 4 (by norm_num) ⟨2, rfl⟩
  have h6 := h 6 (by norm_num) ⟨3, rfl⟩
  omega

end NearMiss.Goldbach

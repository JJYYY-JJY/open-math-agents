import Mathlib

/-!
# Half-interval localization of zeros of the alternating partial fraction sum

Source: https://mathoverflow.net/questions/504205

The question concerns the nonreal zeros for n = 4m + 2. The numerator here
is obtained by clearing the denominators of the alternating partial fraction
sum. The upper-half-plane zeros specify the conjugate pairs.
-/

open Polynomial
open scoped ComplexConjugate

namespace OMA.S_mo_504205

noncomputable def numerator (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((-1 : ℂ) ^ k) *
    ∏ j ∈ (Finset.range (n + 1)).erase k, (X - C (j : ℂ))

def UpperZero (n : ℕ) (z : ℂ) : Prop :=
  (numerator n).eval z = 0 ∧ 0 < z.im

def LeftRe (k : ℕ) (x : ℝ) : Prop := 2 * (k : ℝ) - 1 < x ∧ x < 2 * (k : ℝ) - 1 / 2

def RightRe (n k : ℕ) (x : ℝ) : Prop := LeftRe k ((n : ℝ) - x)

theorem main : ∀ (m : ℕ), 1 ≤ m → let n := 4 * m + 2
    (∃! z, UpperZero n z ∧ z.re = (n : ℝ) / 2) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ m →
      (∃! z, UpperZero n z ∧ LeftRe k z.re) ∧
      (∃! z, UpperZero n z ∧ RightRe n k z.re)) ∧
    (∀ z : ℂ, UpperZero n z →
      z.re = (n : ℝ) / 2 ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (LeftRe k z.re ∨ RightRe n k z.re)) ∧
    (∀ z : ℂ, UpperZero n z → UpperZero n ((n : ℂ) - conj z)) ∧
    (∀ z : ℂ, (numerator n).eval z = 0 → ∃ u, UpperZero n u ∧ (z = u ∨ z = conj u)) := by
  sorry

end OMA.S_mo_504205

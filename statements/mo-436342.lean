import Mathlib

/-!
# Sharp weight threshold for a weighted half-derivative estimate

Source: https://mathoverflow.net/questions/436342

For each positive α, the source asks which nonnegative β make the indicated
weighted L² estimate hold on all smooth compactly supported functions. The
classification is that the estimate holds exactly for 0 < α < 1 and β ≥ α/2.
The L² norm is measured on the whole real line. The notation `ContDiff ℝ ∞`
specifies the smooth test functions.
-/

namespace OMA.S_mo_436342

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform NNReal

/-- The Japanese bracket raised to the negative weight exponent. -/
noncomputable def weight (a x : ℝ) : ℝ := (1 + x ^ 2) ^ (-a / 2)

/-- The order-one-half Fourier multiplier in the 2π convention. -/
noncomputable def halfDerivative (f : ℝ → ℂ) : ℝ → ℂ :=
  𝓕⁻ (fun ξ : ℝ ↦ (Real.sqrt |2 * Real.pi * ξ| : ℂ) * (𝓕 f) ξ)

/-- The L² norm, valued in the extended nonnegative reals. -/
noncomputable def l2Norm (f : ℝ → ℂ) : ℝ≥0∞ := eLpNorm f 2 volume

/-- The nonnegative exponents for which a uniform estimate holds on the test space. -/
def Admissible (a : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ C : ℝ≥0, 0 < C ∧
    ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      l2Norm (fun x ↦ (weight b x : ℂ) * halfDerivative f x) ≤
        (C : ℝ≥0∞) * (l2Norm (deriv f) + l2Norm (fun x ↦ (weight a x : ℂ) * f x))}

theorem main : ∀ a b : ℝ, 0 < a → 0 ≤ b → (b ∈ Admissible a ↔ a < 1 ∧ a / 2 ≤ b) := by
  sorry

end OMA.S_mo_436342

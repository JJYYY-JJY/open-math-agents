import Mathlib

namespace OMA.S_levine_homogeneous_limit

open Set MeasureTheory Filter
open scoped Topology Interval

/-- A homogeneous integer word has one exponent sign and one letter sign. -/
structure Word where
  negExp : Bool
  negBase : Bool
  letters : List ℕ

def deploy (i : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: rest => List.replicate a i ++ deploy (i + 1) rest

def Word.step (w : Word) : Word :=
  ⟨xor w.negExp w.negBase, w.negExp,
    (deploy (if w.negExp then 0 else 1) w.letters).reverse⟩

def Word.signedLength (w : Word) : ℤ :=
  if w.negExp then -(w.letters.length : ℤ) else (w.letters.length : ℤ)

def levine (w : Word) (n : ℕ) : ℤ := ((Word.step^[n]) w).signedLength

noncomputable def area (f : ℝ → ℝ) : ℝ := ∫ x in 0..1, f x

/-- The normalized tail integral of the inverse of a decreasing profile. -/
noncomputable def transform (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in 0..1, max (f t - max x 0) 0) / area f

noncomputable def linearProfile (x : ℝ) : ℝ := max (1 - max x 0) 0

/-- Mallows's constant is the infimum of the canonical continuous areas. -/
noncomputable def mallows : ℝ :=
  sInf (Set.range fun n : ℕ ↦ area ((transform^[n]) linearProfile))

theorem main :
    ∀ w : Word, (∃ B : ℕ, ∀ n : ℕ, (levine w n).natAbs ≤ B) ∨
      Tendsto (fun n : ℕ ↦ (levine w (n + 2) : ℝ) /
        ((levine w (n + 1) : ℝ) * (levine w n : ℝ))) atTop (𝓝 mallows) := by
  sorry

end OMA.S_levine_homogeneous_limit

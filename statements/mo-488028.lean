import Mathlib

/-!
# Cross-ratio polynomials for the unrestricted Atiyah determinant

Source: https://mathoverflow.net/questions/488028
Credit for the original formalization: @zarnab222-dev

For every number of points, the question asks for polynomials in the cross-ratios
representing `D + D̃` and `D * D̃`. The polynomial coefficients and variables can
depend on the number of points but are independent of the given configuration.
One orientation `i < j` for each denominator pair suffices. The other orientations
of the cross-ratios follow from the two-dimensional determinant identity.

The first vector coordinate is the constant coefficient of `u*t - v`, the second
is its linear coefficient. The determinant matrix uses ascending coefficient
rows. The source uses the bracket with the linear coefficient first, so `D`
reverses the order of the vectors in each denominator factor relative to `bracket`.
Swapping both arguments' coordinate order has no effect on the cross-ratios,
which have two brackets in each of the numerator and denominator. `opposite`
reverses every pair and gives `D̃`.
-/

noncomputable section

open Polynomial BigOperators

namespace OMA.S_mo_488028

variable {K : Type*} [Field K]

abbrev Vector (K : Type*) := Fin 2 → K
abbrev Config (K : Type*) (n : ℕ) := Fin n → Fin n → Vector K
abbrev Edge (n : ℕ) := { ij : Fin n × Fin n // ij.1 < ij.2 }

def first {n : ℕ} (e : Edge n) : Fin n := e.1.1
def second {n : ℕ} (e : Edge n) : Fin n := e.1.2

def bracket (p q : Vector K) : K := p 0 * q 1 - p 1 * q 0

def lin (p : Vector K) : K[X] := C (p 0) + C (p 1) * X

def column {n : ℕ} (p : Config K n) (i : Fin n) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, lin (p i j)

def coeffMatrix {n : ℕ} (p : Config K n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (column p j).coeff i

def opposite {n : ℕ} (p : Config K n) : Config K n := fun i j => p j i

def crossRatio {n : ℕ} (p : Config K n) (e f : Edge n) : K :=
  let u := p (first e) (second e)
  let v := p (second e) (first e)
  let a := p (first f) (second f)
  let b := p (second f) (first f)
  bracket u a * bracket v b / (bracket u v * bracket a b)

def edgeBracket {n : ℕ} (p : Config K n) (e : Edge n) : K :=
  bracket (p (first e) (second e)) (p (second e) (first e))

def Valid {n : ℕ} (p : Config K n) : Prop := ∀ e, edgeBracket p e ≠ 0

abbrev CrossPolynomial (K : Type*) [CommSemiring K] (n : ℕ) := MvPolynomial (Edge n × Edge n) K

def values {n : ℕ} (p : Config K n) : Edge n × Edge n → K := fun ef => crossRatio p ef.1 ef.2

/-- Ascending coefficient rows and the source's bracket in the order (linear, constant). -/
def sourceDeterminant {n : ℕ} (p : Config K n) : K :=
  (coeffMatrix p).det /
    ∏ e : Edge n, bracket (p (second e) (first e)) (p (first e) (second e))

theorem main : ∀ n : ℕ, ∃ P Q : CrossPolynomial ℂ (n+2),
    ∀ p : Config ℂ (n+2), Valid p →
      sourceDeterminant p + sourceDeterminant (opposite p) = MvPolynomial.eval (values p) P ∧
      sourceDeterminant p * sourceDeterminant (opposite p) = MvPolynomial.eval (values p) Q := by
  sorry

end OMA.S_mo_488028

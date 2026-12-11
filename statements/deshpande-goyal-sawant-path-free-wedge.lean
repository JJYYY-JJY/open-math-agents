import Mathlib

namespace OMA.S_deshpande_goyal_sawant_path_free_wedge

namespace PathFreeWedge

open Finset Set
open scoped BigOperators

abbrev Faces (V : Type) := Set (Finset V)

variable {V W I : Type} [DecidableEq V] [DecidableEq W] [DecidableEq I] [Fintype V]

def simplex (s : Finset W) : Faces W := {t | t ⊆ s}

def boundary (s : Finset W) : Faces W := {t | t ⊂ s}

/-- Private copies of each top face are indexed by that face and its vertices. -/
abbrev WedgeVertices (V : Type) := V ⊕ (Finset V × V)

def old (V : Type) : V ↪ WedgeVertices V := ⟨Sum.inl, Sum.inl_injective⟩

def joinedSpheres (root : W) (privateFaces : Finset (Finset W)) : Faces W :=
  simplex {root} ∪ {s | ∃ t ∈ privateFaces, s ∈ boundary (insert root t)}

def Realized (K : Faces V) (x : V → ℝ) : Prop :=
  (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧ (∃ s ∈ K, ∀ v, v ∉ s → x v = 0)

/-- The ordinary geometric realization with barycentric coordinates in a finite vertex set. -/
abbrev realization (K : Faces V) := {x : V → ℝ // Realized K x}

/-- Vertex sets whose induced complete multipartite graph has no path on t vertices. -/
def pathFree (p : V → I) (t : ℕ) : Faces V :=
  {s | ¬∃ l : List V, l.Nodup ∧ l.length = t ∧ l.toFinset ⊆ s ∧
    l.IsChain (fun a b => p a ≠ p b)}

end PathFreeWedge

open PathFreeWedge ContinuousMap

/-- Deshpande, Goyal and Sawant, Conjecture 4.7. Every summand has dimension t - 2. -/
theorem main : ∀ {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    (p : V → I), Function.Surjective p → ∀ (root : V) (t : ℕ), 2 ≤ t →
      ∃ Q : Finset (Finset (WedgeVertices V)),
        (∀ a ∈ Q, a.card = t - 1 ∧ old V root ∉ a) ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint a b) ∧
        Nonempty (realization (pathFree p t) ≃ₕ realization (joinedSpheres (old V root) Q)) := by
  sorry

end OMA.S_deshpande_goyal_sawant_path_free_wedge

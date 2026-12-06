import OMAStatements.S_mo_188699

/-!
Take the regular wreath product of A₅ by the elementary abelian group of rank `d+1`.
The base is perfect and lies in every nontrivial normal subgroup. If all the
projection kernels have nontrivial image under the proposed quotient, the image
of their iterated commutator contains the base despite the trivial intersection.
Hence the quotient factors through one projection, contradicting its rank bound.
-/

noncomputable section

open OMA.S_mo_188699

namespace BoundedSubdirectGeneration

open scoped commutatorElement

theorem GeneratedBy.of_surjective {d : ℕ} {G Q : Type*} [Group G] [Group Q]
    (p : G →* Q) (hp : Function.Surjective p) (hg : GeneratedBy d G) : GeneratedBy d Q := by
  obtain ⟨gen, hgen⟩ := hg
  refine ⟨p ∘ gen, ?_⟩
  rw [Set.range_comp, ← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.mpr hp]

/-- A quotient with a nontrivial perfect subgroup contained in every nontrivial normal
subgroup must factor through one of the subdirect projections. -/
theorem factor_of_perfect_monolith {G H : Type*} [Group G] [Group H]
    (B : Subgroup G) (hB : B ≠ ⊥) (hperfect : ⁅B, B⁆ = B)
    (hmonolith : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → B ≤ N)
    (p : H →* G) (hp : Function.Surjective p) (r : ℕ)
    (N : Fin r → Subgroup H) [∀ i, (N i).Normal]
    (hsubdirect : (⨅ i, N i) = ⊥) : ∃ i, N i ≤ p.ker := by
  classical
  by_contra! hfactor
  have hmap (i : Fin r) : B ≤ (N i).map p :=
    hmonolith _ (Subgroup.Normal.map (inferInstance : (N i).Normal) p hp)
      (fun h => hfactor i ((Subgroup.map_eq_bot_iff (N i)).mp h))
  have hfold (s : Finset (Fin r)) : ∃ L : Subgroup H,
      (∀ i ∈ s, L ≤ N i) ∧ B ≤ L.map p := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⊤, by simp, ?_⟩
      rw [← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hp]
      exact le_top
    | @insert i s hi ih =>
      obtain ⟨L, hL, hLp⟩ := ih
      refine ⟨⁅L, N i⁆, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          exact Subgroup.commutator_le_right L (N i)
        · exact (Subgroup.commutator_mono (hL j hj) le_rfl).trans
            (Subgroup.commutator_le_left (N j) (N i))
      · rw [← hperfect]
        exact Subgroup.commutator_le_map_commutator hLp (hmap i)
  obtain ⟨L, hL, hLp⟩ := hfold Finset.univ
  have hLbot : L = ⊥ := le_bot_iff.mp (by
    rw [← hsubdirect]
    exact le_iInf (fun i => hL i (Finset.mem_univ i)))
  apply hB
  apply le_bot_iff.mp
  simpa only [hLbot, Subgroup.map_bot] using hLp

/-- An abstract form of the obstruction for a fixed generator bound. -/
theorem obstruction_of_perfect_monolith {d : ℕ} {G H : Type*} [Group G] [Group H]
    (B : Subgroup G) (hB : B ≠ ⊥) (hperfect : ⁅B, B⁆ = B)
    (hmonolith : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → B ≤ N)
    (hG : ¬ GeneratedBy d G)
    (r : ℕ) (Q : Fin r → Type*) [∀ i, Group (Q i)]
    (proj : ∀ i, H →* Q i) (p : H →* G)
    (hproj : ∀ i, Function.Surjective (proj i)) (hp : Function.Surjective p)
    (hsubdirect : (⨅ i, (proj i).ker) = ⊥) (hgen : ∀ i, GeneratedBy d (Q i)) : False := by
  obtain ⟨i, hi⟩ := factor_of_perfect_monolith B hB hperfect hmonolith p hp r
    (fun i => (proj i).ker) hsubdirect
  let lift : Q i →* G := (proj i).liftOfSurjective (hproj i) ⟨p, hi⟩
  have hlift : Function.Surjective lift := by
    intro g
    obtain ⟨h, rfl⟩ := hp g
    refine ⟨proj i h, ?_⟩
    exact MonoidHom.liftOfRightInverse_comp_apply (proj i)
      (Function.surjInv (hproj i)) (Function.rightInverse_surjInv (hproj i)) ⟨p, hi⟩ h
  exact hG (GeneratedBy.of_surjective lift hlift (hgen i))

end BoundedSubdirectGeneration

namespace BoundedSubdirectGeneration

open scoped commutatorElement
open RegularWreathProduct

variable {S Q : Type*} [Group S] [Group Q]

private def baseIn : (Q → S) →* S ≀ᵣ Q where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' f g := by ext <;> simp

private def lamp [DecidableEq Q] (i : Q) : S →* S ≀ᵣ Q :=
  baseIn.comp (MonoidHom.mulSingle (fun _ : Q => S) i)

private theorem lamp_left_same [DecidableEq Q] (i : Q) (s : S) : (lamp i s).left i = s :=
  Pi.mulSingle_eq_same (M := fun _ : Q => S) i s

private theorem lamp_left_else [DecidableEq Q] (i j : Q) (h : j ≠ i) (s : S) :
    (lamp i s).left j = 1 := Pi.mulSingle_eq_of_ne (M := fun _ : Q => S) h s

private theorem lamp_right [DecidableEq Q] (i : Q) (s : S) : (lamp i s).right = 1 := rfl

private theorem lamp_ne_one [DecidableEq Q] (i : Q) {s : S} (hs : s ≠ 1) : lamp i s ≠ 1 := by
  intro heq
  exact hs (by simpa [lamp_left_same] using congrArg (fun w : S ≀ᵣ Q => w.left i) heq)

private theorem conjugate_lamp [DecidableEq Q] (w : S ≀ᵣ Q) (i : Q) (s : S) :
    w * lamp i s * w⁻¹ = lamp (w.right * i) (w.left (w.right * i) * s * (w.left (w.right * i))⁻¹) := by
  ext j
  · have hleft : (w * lamp i s * w⁻¹).left j =
          w.left j * (lamp i s).left (w.right⁻¹ * j) * (w.left j)⁻¹ := by
      simp [lamp_right, Pi.mul_apply, Pi.inv_apply]
    rw [hleft]
    by_cases hj : j = w.right * i
    · subst j
      rw [inv_mul_cancel_left, lamp_left_same, lamp_left_same]
    · have hj' : w.right⁻¹ * j ≠ i := by
        intro h
        apply hj
        calc j = w.right * (w.right⁻¹ * j) := by group
             _ = w.right * i := by rw [h]
      rw [lamp_left_else _ _ hj', lamp_left_else _ _ hj]
      simp
  · simp [lamp_right]

/-- The subgroup consisting of configurations with trivial shift. -/
def base (S Q : Type*) [Group S] [Group Q] : Subgroup (S ≀ᵣ Q) :=
  (baseIn (S := S) (Q := Q)).range

private theorem baseIn_eq_of_shift {w : S ≀ᵣ Q} (hw : w.right = 1) : baseIn w.left = w := by
  ext <;> simp [baseIn, hw]

private theorem base_contains_lamp [DecidableEq Q] (i : Q) (s : S) : lamp i s ∈ base S Q :=
  ⟨Pi.mulSingle (M := fun _ : Q => S) i s, rfl⟩

theorem base_ne_bot [Nontrivial S] : base S Q ≠ ⊥ := by
  classical
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  intro h
  have hm := base_contains_lamp (1 : Q) s
  rw [h, Subgroup.mem_bot] at hm
  exact lamp_ne_one 1 hs hm

theorem base_perfect [Finite Q] (hS : commutator S = ⊤) : ⁅base S Q, base S Q⁆ = base S Q := by
  have hf : commutator (Q → S) = ⊤ := by
    simpa only [Subgroup.pi_top, ← commutator_def, hS] using
      (Subgroup.commutator_pi_pi_of_finite (fun _ : Q => (⊤ : Subgroup S)) (fun _ => ⊤))
  rw [base, ← map_commutator_eq, hf, ← MonoidHom.range_eq_map]

private theorem of_lamps [Finite Q] [DecidableEq Q] {N : Subgroup (S ≀ᵣ Q)}
    (h : ∀ i s, lamp i s ∈ N) : base S Q ≤ N := by
  rw [base, MonoidHom.range_eq_map, Subgroup.map_le_iff_le_comap, ← Subgroup.pi_top, Subgroup.pi_le_iff]
  rintro i _ ⟨s, _, rfl⟩
  exact h i s

private theorem fixed_shift_of_normal [Nontrivial S] [DecidableEq Q] (N : Subgroup (S ≀ᵣ Q))
    [N.Normal] (hN : N ≠ ⊥) : ∃ z ∈ N, z ≠ 1 ∧ z.right = 1 := by
  have hex : ∃ w ∈ N, w ≠ 1 := by
    by_contra! h
    exact hN (le_bot_iff.mp (fun w hw => Subgroup.mem_bot.mpr (h w hw)))
  obtain ⟨w, hw, hwn⟩ := hex
  by_cases hfixed : w.right = 1
  · exact ⟨w, hw, hwn, hfixed⟩
  · obtain ⟨s, hs⟩ := exists_ne (1 : S)
    let c : S ≀ᵣ Q := ⁅w, lamp (1 : Q) s⁆
    have hc : c ∈ N := Subgroup.commutator_le_left N ⊤
      (Subgroup.commutator_mem_commutator hw (Subgroup.mem_top _))
    have hcalc : c = lamp w.right (w.left w.right * s * (w.left w.right)⁻¹) * lamp (1 : Q) s⁻¹ := by
      rw [show c = ⁅w, lamp (1 : Q) s⁆ from rfl, commutatorElement_def, conjugate_lamp, mul_one, ← map_inv]
    refine ⟨c, hc, ?_, by simp [hcalc, lamp_right]⟩
    intro he
    have hvalue := congrArg (fun z : S ≀ᵣ Q => z.left (1 : Q)) (hcalc.symm.trans he)
    simp [lamp_right, Pi.mul_apply, lamp_left_else, lamp_left_same, Ne.symm hfixed] at hvalue
    exact hs hvalue

private theorem center_trivial [IsSimpleGroup S] (hperfect : commutator S = ⊤) :
    Subgroup.center S = ⊥ := by
  rcases Subgroup.Normal.eq_bot_or_eq_top (inferInstance : (Subgroup.center S).Normal) with h | h
  · exact h
  · have hc := (commutator_eq_bot_iff_center_eq_top (G := S)).mpr h
    exact False.elim (bot_ne_top (hc.symm.trans hperfect))

private theorem some_nontrivial_lamp [IsSimpleGroup S] [DecidableEq Q]
    (hperfect : commutator S = ⊤) (N : Subgroup (S ≀ᵣ Q)) [N.Normal] (hN : N ≠ ⊥) :
    ∃ (i : Q) (s : S), s ≠ 1 ∧ lamp i s ∈ N := by
  obtain ⟨z, hz, hzn, hzr⟩ := fixed_shift_of_normal N hN
  have hcoord : ∃ i, z.left i ≠ 1 := by
    by_contra! hall
    apply hzn
    ext i
    · exact hall i
    · exact hzr
  obtain ⟨i, hi⟩ := hcoord
  have helem : ∃ s : S, ⁅z.left i, s⁆ ≠ 1 := by
    by_contra! h
    have hcenter : z.left i ∈ Subgroup.center S := Subgroup.mem_center_iff.mpr
      fun s => (commutatorElement_eq_one_iff_mul_comm.mp (h s)).symm
    rw [center_trivial hperfect, Subgroup.mem_bot] at hcenter
    exact hi hcenter
  obtain ⟨s, hs⟩ := helem
  refine ⟨i, ⁅z.left i, s⁆, hs, ?_⟩
  have hc : ⁅z, lamp i s⁆ ∈ N := Subgroup.commutator_le_left N ⊤
    (Subgroup.commutator_mem_commutator hz (Subgroup.mem_top _))
  have hcalc : ⁅z, lamp i s⁆ = lamp i ⁅z.left i, s⁆ := by
    rw [commutatorElement_def, conjugate_lamp, hzr, one_mul, ← map_inv, ← map_mul]
    rfl
  exact hcalc ▸ hc

/-- The base of a regular wreath product by a nonabelian simple group lies in every nontrivial
normal subgroup. -/
theorem base_le_normal [Finite Q] [IsSimpleGroup S] (hperfect : commutator S = ⊤)
    (N : Subgroup (S ≀ᵣ Q)) (hN : N.Normal) (hne : N ≠ ⊥) : base S Q ≤ N := by
  classical
  let _ : N.Normal := hN
  obtain ⟨i, s, hs, hmem⟩ := some_nontrivial_lamp hperfect N hne
  let U := N.comap (lamp i)
  have hU : U.Normal := hN.comap (lamp i)
  have hnU : U ≠ ⊥ := by
    intro he
    have h : s ∈ U := hmem
    exact hs (by simpa only [he, Subgroup.mem_bot] using h)
  have hUt : U = ⊤ := hU.eq_bot_or_eq_top.resolve_left hnU
  have hi : ∀ x, lamp i x ∈ N := by
    intro x
    change x ∈ U
    rw [hUt]
    exact Subgroup.mem_top x
  apply of_lamps
  intro j x
  have hc := hN.conj_mem _ (hi x) (inl (D := S) (j * i⁻¹))
  rw [conjugate_lamp] at hc
  simpa using hc

end BoundedSubdirectGeneration

namespace BoundedSubdirectGeneration

open scoped commutatorElement

private abbrev Elementary (n : ℕ) := Multiplicative (Fin n → ZMod 2)

private theorem elementary_not_generated (d : ℕ) : ¬ GeneratedBy d (Elementary (d+1)) := by
  classical
  rintro ⟨generators, hgen⟩
  let gen : Fin d → Fin (d+1) → ZMod 2 := fun i => Multiplicative.toAdd (generators i)
  let L := Submodule.span (ZMod 2) (Set.range gen)
  have hH : (⊤ : Subgroup (Elementary (d+1))) ≤ L.toAddSubgroup.toSubgroup := by
    rw [← hgen, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change gen i ∈ L
    exact Submodule.subset_span ⟨i, rfl⟩
  have hL : L = ⊤ := by
    apply top_unique
    intro v _
    have hmem : Multiplicative.ofAdd v ∈ L.toAddSubgroup.toSubgroup := hH (Subgroup.mem_top _)
    exact hmem
  let q : Fin d → Set.range gen := fun i => ⟨gen i, ⟨i, rfl⟩⟩
  have hq : Function.Surjective q := by
    rintro ⟨x, ⟨i, rfl⟩⟩
    exact ⟨i, rfl⟩
  let _ : Fintype (Set.range gen) := Fintype.ofFinite _
  have hcard : Fintype.card (Set.range gen) ≤ d := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective q hq
  have hdim : Module.finrank (ZMod 2) L ≤ d := by
    refine le_trans ?_ hcard
    simpa only [Set.toFinset_card] using finrank_span_le_card (R := ZMod 2) (Set.range gen)
  have hambient : Module.finrank (ZMod 2) (Fin (d+1) → ZMod 2) = d+1 := by simp
  rw [hL, finrank_top, hambient] at hdim
  omega

/-- For each proposed bound on the generator numbers of the factors, there is a finite
group that is not a quotient of any finite subdirect product of those factors. -/
theorem unbounded_subdirect_generation :
    ∀ d : ℕ, ∃ (G : Type) (_ : Group G) (_ : Finite G),
      ∀ (r : ℕ) (H : Type) [Group H] [Finite H] (Q : Fin r → Type) [∀ i, Group (Q i)],
        ∀ (proj : ∀ i, H →* Q i) (p : H →* G),
          (∀ i, Function.Surjective (proj i)) → Function.Surjective p →
          (⨅ i, (proj i).ker) = ⊥ → (∀ i, GeneratedBy d (Q i)) → False := by
  intro d
  let S := alternatingGroup (Fin 5)
  let Q₀ := Elementary (d+1)
  let G := S ≀ᵣ Q₀
  refine ⟨G, inferInstance, inferInstance, ?_⟩
  intro r H _ _ Q _ proj p hproj hp hkernel hgen
  have _ : IsSimpleGroup S := alternatingGroup.isSimpleGroup (by simp)
  have hperfect : commutator S = ⊤ := commutator_alternatingGroup_eq_top (by simp)
  have hG : ¬ GeneratedBy d G := by
    intro hg
    exact elementary_not_generated d <|
      GeneratedBy.of_surjective (RegularWreathProduct.rightHom (D := S) (Q := Q₀))
        (fun q => ⟨RegularWreathProduct.inl q, rfl⟩) hg
  exact obstruction_of_perfect_monolith (base S Q₀) base_ne_bot (base_perfect hperfect)
    (base_le_normal hperfect) hG r Q proj p hproj hp hkernel hgen

end BoundedSubdirectGeneration

theorem OMA.solution : type_of% @OMA.S_mo_188699.main :=
  BoundedSubdirectGeneration.unbounded_subdirect_generation

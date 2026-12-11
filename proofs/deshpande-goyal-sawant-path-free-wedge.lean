import OMAStatements.S_deshpande_goyal_sawant_path_free_wedge

namespace OMA.S_deshpande_goyal_sawant_path_free_wedge

open Finset Set
open Relation

namespace PathFreeWedge

variable {V : Type} [DecidableEq V]

def ClosedDown (K : Faces V) : Prop :=
  ∀ ⦃s t : Finset V⦄, t ∈ K → s ⊆ t → s ∈ K

/-- A free nonempty face and its only proper coface, which is one dimension larger. -/
def CollapseStep (K L : Faces V) : Prop :=
  ∃ s : Finset V, ∃ a : V,
    s.Nonempty ∧ a ∉ s ∧ s ∈ K ∧ insert a s ∈ K ∧
      (∀ t ∈ K, s ⊆ t → t = s ∨ t = insert a s) ∧
      L = K \ {s, insert a s}

abbrev Collapses (K L : Faces V) := ReflTransGen CollapseStep K L

abbrev SimpleEquiv (K L : Faces V) :=
  ReflTransGen (fun A B : Faces V =>
    (ClosedDown A ∧ CollapseStep A B) ∨ (ClosedDown B ∧ CollapseStep B A)) K L

theorem collapseStep_closedDown {K L : Faces V} (hK : ClosedDown K)
    (h : CollapseStep K L) : ClosedDown L := by
  obtain ⟨s, a, hs, ha, hsk, hak, hfree, rfl⟩ := h
  intro u v hv huv
  obtain ⟨hvK, hvN⟩ := hv
  refine ⟨hK hvK huv, ?_⟩
  intro hu
  have hs' : s ⊆ u := by
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact Finset.Subset.rfl
    · obtain rfl := Set.mem_singleton_iff.mp hu
      exact Finset.subset_insert _ _
  exact hvN ((hfree v hvK (hs'.trans huv)).elim
    (fun he => he ▸ Set.mem_insert _ _) (fun he => he ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)))

theorem collapses_closedDown {K L : Faces V} (hK : ClosedDown K) (h : Collapses K L) :
    ClosedDown L := by
  induction h with
  | refl => exact hK
  | tail _ hstep ih => exact collapseStep_closedDown ih hstep

theorem simpleEquiv_of_collapses {K L : Faces V} (hK : ClosedDown K)
    (h : Collapses K L) : SimpleEquiv K L := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail hseq hstep ih => exact ih.tail (Or.inl ⟨collapses_closedDown hK hseq, hstep⟩)

theorem simpleEquiv_symm {K L : Faces V} (h : SimpleEquiv K L) : SimpleEquiv L K := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih =>
    apply ReflTransGen.trans _ ih
    apply ReflTransGen.single
    exact hstep.elim Or.inr Or.inl

def paired (add : Finset V → V) (lower : Finset (Finset V)) : Faces V :=
  {s | s ∈ lower ∨ ∃ t ∈ lower, s = insert (add t) t}

theorem lower_mem_paired {add : Finset V → V} {S : Finset (Finset V)}
    {s : Finset V} (hs : s ∈ S) : s ∈ paired add S := Or.inl hs

theorem upper_mem_paired {add : Finset V → V} {S : Finset (Finset V)}
    {s : Finset V} (hs : s ∈ S) : insert (add s) s ∈ paired add S :=
  Or.inr ⟨s, hs, rfl⟩

/-- Descending-cardinality order removes independent cone pairs, with the apex
allowed to vary between groups of faces whose upper faces do not interfere. -/
theorem collapse_pairs (K : Faces V) (add : Finset V → V) (S : Finset (Finset V))
    (hS : ∀ s ∈ S, s.Nonempty ∧ add s ∉ s)
    (hK : ∀ s ∈ S, ∀ t ∈ K, ¬s ⊆ t)
    (hadd : ∀ s ∈ S, ∀ t ∈ S, s ⊆ insert (add t) t → add s = add t) :
    Collapses (K ∪ paired add S) K := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS₀
    · simpa [paired] using ReflTransGen.refl (a := K)
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image S Finset.card hS₀
    obtain ⟨hne, ha⟩ := hS s hs
    have hfree (t : Finset V) (ht : t ∈ K ∪ paired add S) (hst : s ⊆ t) :
        t = s ∨ t = insert (add s) s := by
      rcases ht with ht | ht
      · exact (hK s hs t ht hst).elim
      rcases ht with ht | ⟨u, hu, rfl⟩
      · exact Or.inl (Finset.eq_of_subset_of_card_le hst (hmax t ht)).symm
      · have hea := hadd s hs u hu hst
        have hsu : s ⊆ u := by
          intro v hv
          rcases Finset.mem_insert.mp (hst hv) with hv' | hv'
          · exact (ha (hea.trans hv'.symm ▸ hv)).elim
          · exact hv'
        have he := Finset.eq_of_subset_of_card_le hsu (hmax u hu)
        exact Or.inr (by rw [he])
    have hkeep : K ∪ paired add (S.erase s) =
        (K ∪ paired add S) \ {s, insert (add s) s} := by
      ext t
      constructor
      · intro htNew
        refine ⟨?_, ?_⟩
        · rcases htNew with ht | ht
          · exact Or.inl ht
          · rcases ht with ht | ⟨u, hu, rfl⟩
            · exact Or.inr (lower_mem_paired (Finset.mem_of_mem_erase ht))
            · exact Or.inr (upper_mem_paired (Finset.mem_of_mem_erase hu))
        · have hNotKept (ht : t = s ∨ t = insert (add s) s) : False := by
            rcases htNew with htK | htP
            · exact hK s hs t htK (ht.elim (· ▸ Finset.Subset.rfl) (· ▸ Finset.subset_insert _ _))
            rcases htP with hu | ⟨u, hu, he⟩
            · have huS := Finset.mem_of_mem_erase hu
              rcases ht with heq | heq
              · exact (Finset.ne_of_mem_erase hu) heq
              · have haa := hadd t huS s hs (heq ▸ Finset.Subset.rfl)
                have hi : add t ∈ t := haa.symm ▸ (heq.symm ▸ Finset.mem_insert_self _ _)
                exact (hS t huS).2 hi
            · have huS := Finset.mem_of_mem_erase hu
              rcases ht with heq | heq
              · have hsu : s ⊆ insert (add u) u := by rw [← he, heq]
                have haa := hadd s hs u huS hsu
                have hi : add u ∈ s := by rw [← heq, he]; exact Finset.mem_insert_self _ _
                exact ha (haa ▸ hi)
              · have hsu : s ⊆ insert (add u) u := by
                  rw [← he, heq]
                  exact Finset.subset_insert _ _
                have haa := hadd s hs u huS hsu
                have hh : insert (add u) u = insert (add s) s := he.symm.trans heq
                have hx := congrArg (fun z : Finset V => z.erase (add u)) hh
                have hx' : (insert (add u) u).erase (add u) =
                    (insert (add s) s).erase (add u) := hx
                rw [Finset.erase_insert (hS u huS).2, ← haa, Finset.erase_insert ha] at hx'
                exact (Finset.ne_of_mem_erase hu) hx'
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hNotKept
      · rintro ⟨ht, hnt⟩
        rcases ht with ht | ht
        · exact Or.inl ht
        rcases ht with ht | ⟨u, hu, rfl⟩
        · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨fun e => hnt (e ▸ Set.mem_insert _ _), ht⟩))
        · exact Or.inr (Or.inr ⟨u,
            Finset.mem_erase.mpr ⟨fun e => hnt (e ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)), hu⟩,
            rfl⟩)
    have hstep : CollapseStep (K ∪ paired add S) (K ∪ paired add (S.erase s)) :=
      ⟨s, add s, hne, ha, Or.inr (lower_mem_paired hs), Or.inr (upper_mem_paired hs), hfree, hkeep⟩
    refine (ReflTransGen.single hstep).trans (ih (S.erase s) (Finset.erase_ssubset hs) ?_ ?_ ?_)
    · exact fun u hu => hS u (Finset.mem_of_mem_erase hu)
    · exact fun u hu => hK u (Finset.mem_of_mem_erase hu)
    · exact fun u hu v hv => hadd u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)

end PathFreeWedge

namespace PathFreeWedge

open Finset Set Relation

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]

def outside (p : V → I) (i : I) (s : Finset V) : Finset V :=
  s.filter fun v => p v ≠ i

def truncatedCones (p : V → I) (k h : ℕ) : Faces V :=
  {s | s.card ≤ k ∨ ∃ i, (outside p i s).card ≤ h}

def skeletonStar (root : V) (k : ℕ) : Faces V :=
  {s | s.card ≤ k ∧ (root ∈ s ∨ s.card < k)}

noncomputable def facetsWithApex (L : Faces V) (root : V) (k : ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun s => s ∈ L ∧ s.card = k ∧ root ∉ s

omit [Fintype V] [DecidableEq V] in
private theorem outside_mono (p : V → I) (i : I) {s t : Finset V} (h : s ⊆ t) :
    outside p i s ⊆ outside p i t :=
  Finset.filter_subset_filter _ h

omit [Fintype V] in
private theorem outside_insert_inside (p : V → I) {i : I} {v : V}
    (hv : p v = i) (s : Finset V) : outside p i (insert v s) = outside p i s := by
  ext w
  simp only [outside, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | h, hne⟩
    · exact (hne hv).elim
    · exact ⟨h, hne⟩
  · rintro ⟨h, hne⟩
    exact ⟨Or.inr h, hne⟩

omit [Fintype V] in
private theorem outside_insert_outside (p : V → I) {i : I} {v : V}
    (hv : p v ≠ i) (s : Finset V) : outside p i (insert v s) = insert v (outside p i s) := by
  ext w
  simp only [outside, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hw, hne⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hw, hne⟩
  · rintro (rfl | ⟨hw, hne⟩)
    · exact ⟨Or.inl rfl, hv⟩
    · exact ⟨Or.inr hw, hne⟩

omit [Fintype V] in
private theorem owner_unique (p : V → I) {s : Finset V} {h : ℕ}
    (hs : 2 * h < s.card) {i j : I}
    (hi : (outside p i s).card ≤ h) (hj : (outside p j s).card ≤ h) : i = j := by
  by_contra hne
  have hsub : s ⊆ outside p i s ∪ outside p j s := by
    intro v hv
    by_cases hvi : p v = i
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hv, hvi.trans_ne hne⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hv, hvi⟩))
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le (outside p i s) (outside p j s)
  omega

theorem truncatedCones_closedDown (p : V → I) (k h : ℕ) :
    ClosedDown (truncatedCones p k h) := by
  intro s t ht h
  rcases ht with ht | ⟨i, hi⟩
  · exact Or.inl ((Finset.card_le_card h).trans ht)
  · exact Or.inr ⟨i, (Finset.card_le_card (outside_mono p i h)).trans hi⟩

private noncomputable def apex (p : V → I) (hs : Function.Surjective p) (i : I) : V :=
  Classical.choose (hs i)

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
private theorem apex_part (p : V → I) (hs : Function.Surjective p) (i : I) :
    p (apex p hs i) = i :=
  Classical.choose_spec (hs i)

/-- Reduce all high faces while preserving the entire star of a fixed root
in the size-k truncation of the full simplex. -/
theorem collapse_to_star (p : V → I) (hp : Function.Surjective p)
    (root : V) {k h : ℕ} (hk : 2 * h < k) :
    ∃ L : Faces V, Collapses (truncatedCones p k h) L ∧ ClosedDown L ∧
      skeletonStar root k ⊆ L ∧ ∀ s ∈ L, s.card ≤ k := by
  classical
  let K := truncatedCones p k h
  let band (s : Finset V) : Prop :=
    k ≤ s.card ∧ root ∉ s ∧ ∃ i, i ≠ p root ∧ (outside p i s).card = h
  let owner (s : Finset V) : I :=
    if hs : ∃ i, i ≠ p root ∧ (outside p i s).card = h
    then Classical.choose hs else p root
  have hOwner {s : Finset V} (hs : band s) :
      owner s ≠ p root ∧ (outside p (owner s) s).card = h := by
    obtain ⟨_, _, hh⟩ := hs
    unfold owner
    rw [dif_pos hh]
    exact Classical.choose_spec hh
  have owner_eq {s : Finset V} (hs : band s) {i : I}
      (hi : (outside p i s).card = h) : owner s = i :=
    owner_unique p (hk.trans_le hs.1)
      (hOwner hs).2.le hi.le
  let step₁ (s : Finset V) := apex p hp (owner s)
  let S₁ : Finset (Finset V) := Finset.univ.filter fun s => band s ∧ step₁ s ∉ s
  have memS₁ {s : Finset V} : s ∈ S₁ ↔ band s ∧ step₁ s ∉ s := by simp [S₁]
  let M₁ := paired step₁ S₁
  let K₁ := K \ M₁
  have pair_band {s : Finset V} (hs : s ∈ M₁) : band s := by
    rcases hs with hs | ⟨u, hu, rfl⟩
    · exact (memS₁.mp hs).1
    · obtain ⟨hbu, _⟩ := memS₁.mp hu
      obtain ⟨hDistinct, hCount⟩ := hOwner hbu
      obtain ⟨hCard, hNo, _⟩ := hbu
      have hpart : p (step₁ u) = owner u := apex_part p hp _
      have hroot : root ≠ step₁ u := by
        intro hr
        have hpr := congrArg p hr
        exact hDistinct (hpart.symm.trans hpr.symm)
      exact ⟨hCard.trans (card_le_card (subset_insert _ _)),
        by simp [Finset.mem_insert, hroot, hNo],
        owner u, hDistinct, by rwa [outside_insert_inside p hpart]⟩
  have hSubset₁ : M₁ ⊆ K := by
    intro s hs
    obtain ⟨_, _, i, _, hi⟩ := pair_band hs
    exact Or.inr ⟨i, hi.le⟩
  have high_band_paired {s : Finset V} (hs : band s) (hgt : k < s.card) : s ∈ M₁ := by
    by_cases ha : step₁ s ∈ s
    · let u := s.erase (step₁ s)
      have hsu : insert (step₁ s) u = s := Finset.insert_erase ha
      have hcard : k ≤ u.card := by
        dsimp [u]
        rw [Finset.card_erase_of_mem ha]
        omega
      have hCount : (outside p (owner s) u).card = h := by
        change (outside p (owner s) (s.erase (step₁ s))).card = h
        have hEq : outside p (owner s) (insert (step₁ s) u) = outside p (owner s) u :=
          outside_insert_inside p (apex_part p hp _) u
        rw [hsu] at hEq
        rw [← hEq, (hOwner hs).2]
      have hbu : band u :=
        ⟨hcard, fun hr => hs.2.1 (mem_of_mem_erase hr), owner s, (hOwner hs).1, hCount⟩
      have hown := owner_eq hbu hCount
      have he : step₁ u = step₁ s := congrArg (apex p hp) hown
      exact Or.inr ⟨u, memS₁.mpr ⟨hbu, by rw [he]; exact notMem_erase _ _⟩,
        by rw [he, hsu]⟩
    · exact Or.inl (memS₁.mpr ⟨hs, ha⟩)
  have hhi (s : Finset V) (hs : s ∈ S₁) (t : Finset V) (ht : t ∈ K₁) (hst : s ⊆ t) :
      False := by
    have hbs := (memS₁.mp hs).1
    obtain ⟨htK, htN⟩ := ht
    have hc := Finset.card_le_card hst
    by_cases he : t.card = k
    · have eq := Finset.eq_of_subset_of_card_le hst (by omega : t.card ≤ s.card)
      exact htN (eq ▸ lower_mem_paired hs)
    · have hgt : k < t.card := by have := hbs.1; omega
      obtain ⟨j, hj⟩ : ∃ j, (outside p j t).card ≤ h := htK.resolve_left (by omega)
      have hjs := (Finset.card_le_card (outside_mono p j hst)).trans hj
      have hji := owner_unique p (hk.trans_le hbs.1) hjs (hOwner hbs).2.le
      have hcount : (outside p j t).card = h := by
        have hl := Finset.card_le_card (outside_mono p j hst)
        rw [hji, (hOwner hbs).2] at hl
        rw [hji] at hj ⊢
        exact le_antisymm hj hl
      have hroot : root ∉ t := by
        intro hr
        have hdiff : p root ≠ j := by rw [hji]; exact (hOwner hbs).1.symm
        have hsub : outside p j s ⊂ outside p j t := by
          refine Finset.ssubset_iff_of_subset (outside_mono p j hst) |>.mpr ?_
          exact ⟨root, mem_filter.mpr ⟨hr, hdiff⟩,
            fun ht' => hbs.2.1 (mem_filter.mp ht').1⟩
        have hcards := Finset.card_lt_card hsub
        have hSmall : (outside p j s).card = h := by rw [hji]; exact (hOwner hbs).2
        omega
      exact htN (high_band_paired
        ⟨hgt.le, hroot, j, hji ▸ (hOwner hbs).1, hcount⟩ hgt)
  have hCoherent (s : Finset V) (hs : s ∈ S₁) (t : Finset V) (ht : t ∈ S₁)
      (hst : s ⊆ insert (step₁ t) t) : step₁ s = step₁ t := by
    have hbs := (memS₁.mp hs).1
    obtain ⟨_, hcount⟩ := hOwner ((memS₁.mp ht).1)
    have hpart : p (step₁ t) = owner t := apex_part p hp _
    have hh := Finset.card_le_card (outside_mono p (owner t) hst)
    rw [outside_insert_inside p hpart, hcount] at hh
    exact congrArg (apex p hp) (owner_unique p (hk.trans_le hbs.1) (hOwner hbs).2.le hh)
  have hSplit₁ : K₁ ∪ M₁ = K := Set.sdiff_union_of_subset hSubset₁
  have hCollapse₁ : Collapses K K₁ := hSplit₁ ▸
    collapse_pairs K₁ step₁ S₁ (fun s hs =>
      let ⟨hb, hnot⟩ := memS₁.mp hs
      ⟨Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < k) hb.1), hnot⟩) hhi hCoherent
  have hClosed₁ := collapses_closedDown (truncatedCones_closedDown p k h) hCollapse₁
  let S₂ : Finset (Finset V) := Finset.univ.filter fun s =>
    k ≤ s.card ∧ root ∉ s ∧ insert root s ∈ K₁
  have memS₂ {s : Finset V} :
      s ∈ S₂ ↔ k ≤ s.card ∧ root ∉ s ∧ insert root s ∈ K₁ := by simp [S₂]
  let M₂ := paired (fun _ => root) S₂
  let K₂ := K₁ \ M₂
  have hSubset₂ : M₂ ⊆ K₁ := by
    intro s hs
    rcases hs with hs | ⟨u, hu, rfl⟩
    · exact hClosed₁ (memS₂.mp hs).2.2 (subset_insert _ _)
    · exact (memS₂.mp hu).2.2
  have all_high_paired {s : Finset V} (hs : s ∈ K₁) (hbig : k < s.card) : s ∈ M₂ := by
    by_cases hr : root ∈ s
    · have hins := Finset.insert_erase hr
      have hc : k ≤ (s.erase root).card := by rw [Finset.card_erase_of_mem hr]; omega
      exact Or.inr ⟨s.erase root, memS₂.mpr ⟨hc, notMem_erase _ _, by rw [hins]; exact hs⟩, hins.symm⟩
    · obtain ⟨hsK, hsN⟩ := hs
      obtain ⟨i, hi⟩ : ∃ i, (outside p i s).card ≤ h := hsK.resolve_left (by omega)
      have hi' : (outside p i (insert root s)).card ≤ h := by
        by_cases he : p root = i
        · rwa [outside_insert_inside p he]
        · have hlt : (outside p i s).card < h := by
            by_contra! hh
            exact hsN (high_band_paired ⟨hbig.le, hr, i, Ne.symm he, le_antisymm hi hh⟩ hbig)
          have hOutside : root ∉ outside p i s := fun hmem => hr (Finset.mem_filter.mp hmem).1
          rw [outside_insert_outside p he, Finset.card_insert_of_notMem hOutside]
          omega
      have hNew : insert root s ∈ K₁ := by
        refine ⟨Or.inr ⟨i, hi'⟩, ?_⟩
        intro hm
        exact (pair_band hm).2.1 (mem_insert_self _ _)
      exact Or.inl (memS₂.mpr ⟨hbig.le, hr, hNew⟩)
  have hDim (s : Finset V) (hs : s ∈ K₂) : s.card ≤ k := by
    by_contra! hBig
    exact hs.2 (all_high_paired hs.1 hBig)
  have hNo₂ (s : Finset V) (hs : s ∈ S₂) (t : Finset V) (ht : t ∈ K₂) (hst : s ⊆ t) :
      False := by
    have eq := Finset.eq_of_subset_of_card_le hst ((hDim t ht).trans (memS₂.mp hs).1)
    exact ht.2 (eq ▸ lower_mem_paired hs)
  have hCollapse₂ : Collapses K₁ K₂ := (Set.sdiff_union_of_subset hSubset₂) ▸
    collapse_pairs K₂ (fun _ => root) S₂ (fun s hs =>
      let ⟨hc, hr, _⟩ := memS₂.mp hs
      ⟨Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < k) hc), hr⟩)
      hNo₂ (fun _ _ _ _ _ => rfl)
  have hStar : skeletonStar root k ⊆ K₂ := by
    intro s hs
    obtain ⟨hc, hRoot⟩ := hs
    refine ⟨⟨Or.inl hc, ?_⟩, ?_⟩
    · intro hm
      obtain ⟨hcard, hnot, _⟩ := pair_band hm
      exact hRoot.elim hnot (fun hlt => by omega)
    · intro hm
      rcases hm with hm | ⟨u, hu, he⟩
      · obtain ⟨hcard, hnot, _⟩ := memS₂.mp hm
        exact hRoot.elim hnot (fun hlt => by omega)
      · obtain ⟨hcard, hnot, _⟩ := memS₂.mp hu
        rw [he, Finset.card_insert_of_notMem hnot] at hc
        omega
  exact ⟨K₂, hCollapse₁.trans hCollapse₂, collapses_closedDown hClosed₁ hCollapse₂,
    hStar, hDim⟩

end PathFreeWedge

namespace PathFreeWedge

open Finset Set Relation

variable {W : Type} [DecidableEq W]

/-- The full-projection faces of a simplex prism, after some rows are removed. -/
def stripRows (base : Faces W) (ridge facet : ℕ → Finset W) (m start : ℕ) : Faces W :=
  base ∪ ({s | ∃ j, start ≤ j ∧ j ≤ m ∧ s = ridge j} ∪
    {s | ∃ j, start ≤ j ∧ j < m ∧ s = facet j})

theorem strip_collapses (base : Faces W) (ridge facet : ℕ → Finset W) (m : ℕ)
    (pivot : ℕ → W)
    (hPair : ∀ i < m, (ridge i).Nonempty ∧ pivot i ∉ ridge i ∧
      facet i = insert (pivot i) (ridge i))
    (hBase : ∀ i < m, ∀ t ∈ base, ¬ridge i ⊆ t)
    (hRidge : ∀ i < m, ∀ j ≤ m, ridge i ⊆ ridge j → i = j)
    (hFacet : ∀ i < m, ∀ j < m, ridge i ⊆ facet j → j ≤ i) :
    Collapses (stripRows base ridge facet m 0) (base ∪ {ridge m}) := by
  have hstep (i : ℕ) (hi : i < m) :
      CollapseStep (stripRows base ridge facet m i) (stripRows base ridge facet m (i + 1)) := by
    obtain ⟨hpos, hnot, hEq⟩ := hPair i hi
    have hSub : ridge i ⊆ facet i := by rw [hEq]; exact subset_insert _ _
    have hR : ridge i ∈ stripRows base ridge facet m i :=
      Or.inr (Or.inl ⟨i, le_rfl, hi.le, rfl⟩)
    have hF : facet i ∈ stripRows base ridge facet m i :=
      Or.inr (Or.inr ⟨i, le_rfl, hi, rfl⟩)
    have hNoBig (s : Finset W) (hs : s ∈ stripRows base ridge facet m (i + 1))
        (hsub : ridge i ⊆ s) : False := by
      rcases hs with hb | ⟨j, hj, hm, rfl⟩ | ⟨j, hj, hm, rfl⟩
      · exact hBase i hi s hb hsub
      · have hh := hRidge i hi j hm hsub
        omega
      · have hh := hFacet i hi j hm hsub
        omega
    have hFree (s : Finset W) (hs : s ∈ stripRows base ridge facet m i)
        (hsub : ridge i ⊆ s) : s = ridge i ∨ s = insert (pivot i) (ridge i) := by
      rcases hs with hb | ⟨j, hj, hm, rfl⟩ | ⟨j, hj, hm, rfl⟩
      · exact (hBase i hi s hb hsub).elim
      · have hh := hRidge i hi j hm hsub
        exact Or.inl (hh ▸ rfl)
      · have hj' := hFacet i hi j hm hsub
        have hh : j = i := le_antisymm hj' hj
        exact Or.inr (hh.symm ▸ hEq)
    have hDiff : stripRows base ridge facet m (i + 1) =
        stripRows base ridge facet m i \ {ridge i, facet i} := by
      ext s
      constructor
      · intro hs
        refine ⟨?_, ?_⟩
        · rcases hs with hb | ⟨j, hj, hm, he⟩ | ⟨j, hj, hm, he⟩
          · exact Or.inl hb
          · exact Or.inr (Or.inl ⟨j, by omega, hm, he⟩)
          · exact Or.inr (Or.inr ⟨j, by omega, hm, he⟩)
        · intro hs'
          have hcases : s = ridge i ∨ s = facet i := by simpa using hs'
          exact hNoBig s hs (hcases.elim (fun he => he ▸ Finset.Subset.rfl) (fun he => he ▸ hSub))
      · rintro ⟨hs, hs'⟩
        rcases hs with hb | ⟨j, hj, hm, he⟩ | ⟨j, hj, hm, he⟩
        · exact Or.inl hb
        · by_cases hji : j = i
          · have hh : s = ridge i := he.trans (congrArg ridge hji)
            exact (hs' (by simp [hh])).elim
          · exact Or.inr (Or.inl ⟨j, by omega, hm, he⟩)
        · by_cases hji : j = i
          · have hh : s = facet i := he.trans (congrArg facet hji)
            exact (hs' (by simp [hh])).elim
          · exact Or.inr (Or.inr ⟨j, by omega, hm, he⟩)
    refine ⟨ridge i, pivot i, hpos, hnot, hR, ?_, hFree, ?_⟩
    · rwa [← hEq]
    · rwa [← hEq]
  have hseq (j : ℕ) (hj : j ≤ m) :
      Collapses (stripRows base ridge facet m 0) (stripRows base ridge facet m j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < m := by omega
      exact (ih hj'.le).tail (hstep j hj')
  have hf : stripRows base ridge facet m m = base ∪ {ridge m} := by
    ext s
    simp only [stripRows, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro (hb | ⟨i, h₁, h₂, he⟩ | ⟨i, h₁, h₂, he⟩)
      · exact Or.inl hb
      · have hi : i = m := by omega
        exact Or.inr (he.trans (congrArg ridge hi))
      · omega
    · rintro (hb | he)
      · exact Or.inl hb
      · exact Or.inr (Or.inl ⟨m, le_rfl, le_rfl, he⟩)
  rw [← hf]
  exact hseq m le_rfl

end PathFreeWedge

namespace PathFreeWedge

open Finset Set Relation

variable {W : Type} [DecidableEq W] {m : ℕ}

/-- An ordered prism over a simplex with independently labelled bottom and top. -/
structure Prism (W : Type) (m : ℕ) where
  bottom : Fin m ↪ W
  top : Fin m ↪ W
  disjoint : ∀ i j, bottom i ≠ top j

namespace Prism

variable (P : Prism W m)

def bottomPrefix (i : ℕ) : Finset W :=
  (Finset.univ.filter fun j : Fin m => j.val < i).map P.bottom

def topSuffix (i : ℕ) : Finset W :=
  (Finset.univ.filter fun j : Fin m => i ≤ j.val).map P.top

def ridge (i : ℕ) : Finset W := P.bottomPrefix i ∪ P.topSuffix i

def facet (i : Fin m) : Finset W := insert (P.bottom i) (P.ridge i.val)

def side : Faces W :=
  {s | ∃ i : Fin m, s ⊆ P.facet i ∧
    ∃ j : Fin m, P.bottom j ∉ s ∧ P.top j ∉ s}

def faces : Faces W := {s | ∃ i : Fin m, s ⊆ P.facet i}

theorem bottom_ridge {i : ℕ} (j : Fin m) : P.bottom j ∈ P.ridge i ↔ j.val < i := by
  simp only [ridge, bottomPrefix, topSuffix, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨a, ha, he⟩ | ⟨b, _, he⟩)
    · exact P.bottom.injective he ▸ ha
    · exact (P.disjoint j b he.symm).elim
  · exact fun hj => Or.inl ⟨j, hj, rfl⟩

theorem top_ridge {i : ℕ} (j : Fin m) : P.top j ∈ P.ridge i ↔ i ≤ j.val := by
  simp only [ridge, bottomPrefix, topSuffix, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨a, _, he⟩ | ⟨b, hb, he⟩)
    · exact (P.disjoint a j he).elim
    · exact P.top.injective he ▸ hb
  · exact fun hj => Or.inr ⟨j, hj, rfl⟩

theorem bottom_facet (i j : Fin m) : P.bottom j ∈ P.facet i ↔ j.val ≤ i.val := by
  rw [facet, Finset.mem_insert, P.bottom_ridge]
  constructor
  · rintro (h | h)
    · exact (P.bottom.injective h).le
    · exact h.le
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · exact Or.inr h
    · exact Or.inl (congrArg P.bottom (Fin.ext h))

theorem top_facet (i j : Fin m) : P.top j ∈ P.facet i ↔ i.val ≤ j.val := by
  rw [facet, Finset.mem_insert, P.top_ridge]
  exact or_iff_right (Ne.symm (P.disjoint i j))

theorem facet_from_above (i : Fin m) :
    P.facet i = insert (P.top i) (P.ridge (i.val + 1)) := by
  rw [facet, ridge, ridge]
  have hp : P.bottomPrefix (i.val + 1) = insert (P.bottom i) (P.bottomPrefix i.val) := by
    ext w
    simp only [bottomPrefix, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨j, hlt, rfl⟩
      by_cases he : j = i
      · subst j; exact Or.inl rfl
      · right
        exact ⟨j, by have hne : j.val ≠ i.val := fun h => he (Fin.ext h); omega, rfl⟩
    · rintro (rfl | ⟨j, hlt, rfl⟩)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨j, by omega, rfl⟩
  have hs : P.topSuffix i.val = insert (P.top i) (P.topSuffix (i.val + 1)) := by
    ext w
    simp only [topSuffix, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨j, hle, rfl⟩
      by_cases he : j = i
      · subst j; exact Or.inl rfl
      · right
        exact ⟨j, by have hne : j.val ≠ i.val := fun h => he (Fin.ext h); omega, rfl⟩
    · rintro (rfl | ⟨j, hle, rfl⟩)
      · exact ⟨i, le_rfl, rfl⟩
      · exact ⟨j, by omega, rfl⟩
  rw [hp, hs]
  ext w
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

theorem ridge_subset_ridge {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (h : P.ridge i ⊆ P.ridge j) : i = j := by
  rcases lt_trichotomy i j with hij | he | hji
  · let a : Fin m := ⟨i, lt_of_lt_of_le hij hj⟩
    have ha := (P.top_ridge (i := j) a).mp (h ((P.top_ridge a).mpr le_rfl))
    dsimp [a] at ha
    omega
  · exact he
  · let a : Fin m := ⟨j, lt_of_lt_of_le hji hi⟩
    have hFirst : a.val < i := hji
    have ha := (P.bottom_ridge (i := j) a).mp (h ((P.bottom_ridge a).mpr hFirst))
    dsimp [a] at ha
    omega

theorem ridge_subset_facet {i : ℕ} (hi : i ≤ m) (j : Fin m)
    (h : P.ridge i ⊆ P.facet j) : j.val ≤ i ∧ i ≤ j.val + 1 := by
  constructor
  · by_contra! hn
    let a : Fin m := ⟨i, lt_trans hn j.isLt⟩
    have hh := (P.top_facet j a).mp (h ((P.top_ridge a).mpr le_rfl))
    dsimp [a] at hh
    omega
  · by_contra! hn
    let a : Fin m := ⟨j.val + 1, lt_of_lt_of_le hn hi⟩
    have hxi : a.val < i := hn
    have hh := (P.bottom_facet j a).mp (h ((P.bottom_ridge a).mpr hxi))
    dsimp [a] at hh
    omega

/-- Only the two ridge faces and the whole facet have full projection in a prism facet. -/
theorem full_facet (i : Fin m) {s : Finset W} (hs : s ⊆ P.facet i)
    (hfull : ∀ j : Fin m, P.bottom j ∈ s ∨ P.top j ∈ s) :
    s = P.ridge i.val ∨ s = P.ridge (i.val + 1) ∨ s = P.facet i := by
  have hLow (j : Fin m) (hj : j.val < i.val) : P.bottom j ∈ s := by
    rcases hfull j with h | h
    · exact h
    · exact (not_le_of_gt hj ((P.top_facet i j).mp (hs h))).elim
  have hHigh (j : Fin m) (hj : i.val < j.val) : P.top j ∈ s := by
    rcases hfull j with h | h
    · exact (not_le_of_gt hj ((P.bottom_facet i j).mp (hs h))).elim
    · exact h
  have hR₀ (ht : P.top i ∈ s) : P.ridge i.val ⊆ s := by
    intro w hw
    rcases Finset.mem_union.mp hw with hh | hh
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hh
      exact hLow j (Finset.mem_filter.mp hj).2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hh
      have haj := (Finset.mem_filter.mp hj).2
      rcases lt_or_eq_of_le haj with hl | he
      · exact hHigh j hl
      · rwa [show j = i from Fin.ext he.symm]
  have hR₁ (ht : P.bottom i ∈ s) : P.ridge (i.val + 1) ⊆ s := by
    intro w hw
    rcases Finset.mem_union.mp hw with hh | hh
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hh
      have haj := (Finset.mem_filter.mp hj).2
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ haj) with hl | he
      · exact hLow j hl
      · rwa [show j = i from Fin.ext he]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hh
      exact hHigh j (Finset.mem_filter.mp hj).2
  by_cases hb : P.bottom i ∈ s
  · by_cases ht : P.top i ∈ s
    · right; right
      rw [facet]
      exact Finset.Subset.antisymm hs (Finset.insert_subset_iff.mpr ⟨hb, hR₀ ht⟩)
    · right; left
      refine Finset.Subset.antisymm ?_ (hR₁ hb)
      intro w hw
      have h := hs hw
      rw [P.facet_from_above] at h
      exact (Finset.mem_insert.mp h).resolve_left (fun he => ht (he ▸ hw))
  · left
    have ht := (hfull i).resolve_left hb
    refine Finset.Subset.antisymm ?_ (hR₀ ht)
    intro w hw
    exact (Finset.mem_insert.mp (hs hw)).resolve_left (fun he => hb (he ▸ hw))

theorem faces_decomp (hm : 0 < m) :
    P.faces = stripRows P.side P.ridge
      (fun i => if h : i < m then P.facet ⟨i, h⟩ else ∅) m 0 := by
  classical
  ext s
  constructor
  · rintro ⟨i, hi⟩
    by_cases hfull : ∀ j : Fin m, P.bottom j ∈ s ∨ P.top j ∈ s
    · rcases P.full_facet i hi hfull with h | h | h
      · exact Or.inr (Or.inl ⟨i.val, Nat.zero_le _, i.isLt.le, h⟩)
      · exact Or.inr (Or.inl ⟨i.val + 1, Nat.zero_le _, i.isLt, h⟩)
      · exact Or.inr (Or.inr ⟨i.val, Nat.zero_le _, i.isLt, by simpa only [dif_pos i.isLt] using h⟩)
    · push Not at hfull
      exact Or.inl ⟨i, hi, hfull⟩
  · rintro (⟨i, hi, _⟩ | ⟨j, _, hj, rfl⟩ | ⟨j, _, hj, rfl⟩)
    · exact ⟨i, hi⟩
    · by_cases hj' : j < m
      · exact ⟨⟨j, hj'⟩, subset_insert _ _⟩
      · let i : Fin m := ⟨m - 1, by omega⟩
        have hVal : i.val + 1 = j := by dsimp [i]; omega
        exact ⟨i, by rw [P.facet_from_above, hVal]; exact subset_insert _ _⟩
    · simpa only [dif_pos hj] using
        (show P.facet ⟨j, hj⟩ ∈ P.faces from ⟨⟨j, hj⟩, Finset.Subset.rfl⟩)

end Prism
end PathFreeWedge

namespace PathFreeWedge.Prism

open Finset Set Relation

variable {W : Type} [DecidableEq W] {m : ℕ} (P : Prism W m)

def facetAt (i : ℕ) : Finset W := if h : i < m then P.facet ⟨i, h⟩ else ∅

theorem ridge_full (i : ℕ) (j : Fin m) : P.bottom j ∈ P.ridge i ∨ P.top j ∈ P.ridge i := by
  rcases lt_or_ge j.val i with h | h
  · exact Or.inl ((P.bottom_ridge j).mpr h)
  · exact Or.inr ((P.top_ridge j).mpr h)

theorem ridge_nonempty (hm : 0 < m) (i : ℕ) : (P.ridge i).Nonempty := by
  let j : Fin m := ⟨0, hm⟩
  exact (P.ridge_full i j).elim (fun h => ⟨P.bottom j, h⟩) (fun h => ⟨P.top j, h⟩)

theorem no_ridge_in_side (i : ℕ) {s : Finset W} (hs : s ∈ P.side) :
    ¬P.ridge i ⊆ s := by
  obtain ⟨_, _, j, hb, ht⟩ := hs
  intro h
  exact (P.ridge_full i j).elim (fun hk => hb (h hk)) (fun hk => ht (h hk))

theorem attach_decomp (hm : 0 < m) (B : Faces W) :
    B ∪ P.faces = stripRows (B ∪ P.side) P.ridge P.facetAt m 0 := by
  rw [P.faces_decomp hm]
  exact Set.union_assoc B P.side _ |>.symm

theorem collapse_to_bottom (hm : 0 < m) (B : Faces W)
    (hBase : ∀ i < m, ∀ s ∈ B, ¬P.ridge i ⊆ s) :
    Collapses (B ∪ P.faces) ((B ∪ P.side) ∪ {P.ridge m}) := by
  classical
  rw [P.attach_decomp hm]
  let piv (i : ℕ) : W := P.bottom (if hi : i < m then ⟨i, hi⟩ else ⟨0, hm⟩)
  refine strip_collapses (B ∪ P.side) P.ridge P.facetAt m piv ?_ ?_ ?_ ?_
  · intro i hi
    refine ⟨P.ridge_nonempty hm _, ?_, ?_⟩
    · simp [piv, hi, P.bottom_ridge]
    · simp [piv, facetAt, hi, facet]
  · intro i hi s hs
    exact hs.elim (hBase i hi s) (P.no_ridge_in_side i)
  · intro i hi j hj
    exact P.ridge_subset_ridge hi.le hj
  · intro i hi j hj h
    exact (P.ridge_subset_facet hi.le ⟨j, hj⟩ (by simpa [facetAt, hj] using h)).1

theorem collapse_to_top (hm : 0 < m) (B : Faces W)
    (hBase : ∀ i, 0 < i → i ≤ m → ∀ s ∈ B, ¬P.ridge i ⊆ s) :
    Collapses (B ∪ P.faces) ((B ∪ P.side) ∪ {P.ridge 0}) := by
  classical
  let R (i : ℕ) : Finset W := P.ridge (m - i)
  let F (i : ℕ) : Finset W := P.facetAt (m - 1 - i)
  let piv (i : ℕ) : W := P.top (if hi : m - 1 - i < m then ⟨m - 1 - i, hi⟩ else ⟨0, hm⟩)
  have hreindex : stripRows (B ∪ P.side) P.ridge P.facetAt m 0 =
      stripRows (B ∪ P.side) R F m 0 := by
    ext s
    constructor
    · rintro (h | ⟨i, _, hi, h⟩ | ⟨i, _, hi, h⟩)
      · exact Or.inl h
      · have he : m - (m - i) = i := by omega
        exact Or.inr (Or.inl ⟨m - i, by omega, by omega, by simpa [R, he] using h⟩)
      · have he : m - 1 - (m - 1 - i) = i := by omega
        exact Or.inr (Or.inr ⟨m - 1 - i, by omega, by omega, by simpa [F, he] using h⟩)
    · rintro (h | ⟨i, _, hi, h⟩ | ⟨i, _, hi, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨m - i, by omega, by omega, h⟩)
      · exact Or.inr (Or.inr ⟨m - 1 - i, by omega, by omega, h⟩)
  rw [P.attach_decomp hm, hreindex]
  have hc := strip_collapses (B ∪ P.side) R F m piv
    (by
      intro i hi
      have hidx : m - 1 - i < m := by omega
      have he : m - 1 - i + 1 = m - i := by omega
      refine ⟨P.ridge_nonempty hm _, ?_, ?_⟩
      · simp only [piv, dif_pos hidx, R, P.top_ridge]
        omega
      · dsimp [F, facetAt, piv, R]
        rw [dif_pos hidx, dif_pos hidx, P.facet_from_above, he])
    (by
      intro i hi s hs
      exact hs.elim (hBase (m - i) (by omega) (by omega) s) (P.no_ridge_in_side _))
    (by
      intro i hi j hj h
      have he := P.ridge_subset_ridge (i := m - i) (j := m - j) (by omega) (by omega) h
      omega)
    (by
      intro i hi j hj h
      have hidx : m - 1 - j < m := by omega
      have hsub : P.ridge (m - i) ⊆ P.facet ⟨m - 1 - j, hidx⟩ := by
        simpa [R, F, facetAt, hidx] using h
      have he := (P.ridge_subset_facet (i := m - i) (by omega) ⟨_, hidx⟩ hsub).2
      dsimp at he
      omega)
  simpa [R] using hc

theorem faces_closed : ClosedDown P.faces := by
  rintro s t ⟨i, ht⟩ hst
  exact ⟨i, hst.trans ht⟩

theorem side_closed : ClosedDown P.side := by
  rintro s t ⟨i, ht, j, hB, hT⟩ hst
  exact ⟨i, hst.trans ht, j, fun h => hB (hst h), fun h => hT (hst h)⟩

end PathFreeWedge.Prism

namespace PathFreeWedge

open Finset Set Relation

variable {W : Type} [DecidableEq W]

def cone (root : W) (D : Faces W) : Faces W := D ∪ {s | ∃ t ∈ D, s = insert root t}

theorem closed_union {C D : Faces W} (hC : ClosedDown C) (hD : ClosedDown D) :
    ClosedDown (C ∪ D) :=
  fun {_ _} h hs => h.elim (fun hc => Or.inl (hC hc hs)) (fun hd => Or.inr (hD hd hs))

theorem closed_simplex (s : Finset W) : ClosedDown (simplex s) :=
  fun {_ _} h hs => hs.trans h

theorem closed_boundary (s : Finset W) : ClosedDown (boundary s) :=
  fun {_ _} h hs => Finset.ssubset_of_subset_of_ssubset hs h

theorem closed_cone (root : W) {D : Faces W} (hD : ClosedDown D) :
    ClosedDown (cone root D) := by
  intro s t ht hs
  rcases ht with ht | ⟨u, hu, rfl⟩
  · exact Or.inl (hD ht hs)
  · have hsub : s.erase root ⊆ u := by
      intro v hv
      rcases Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase hv)) with h | h
      · exact (Finset.ne_of_mem_erase hv h).elim
      · exact h
    have hmem := hD hu hsub
    by_cases hr : root ∈ s
    · exact Or.inr ⟨s.erase root, hmem, (Finset.insert_erase hr).symm⟩
    · exact Or.inl (by rwa [Finset.erase_eq_of_notMem hr] at hmem)

theorem cone_monotone {root : W} {C D : Faces W} (h : C ⊆ D) : cone root C ⊆ cone root D := by
  intro s hs
  rcases hs with hs | ⟨t, ht, rfl⟩
  · exact Or.inl (h hs)
  · exact Or.inr ⟨t, h ht, rfl⟩

theorem remove_lateral [Fintype W] (root : W) (B D : Faces W) (test : Finset W → Prop)
    (hno : ∀ s ∈ D, root ∉ s)
    (hpos : ∀ s, test s → s.Nonempty)
    (hkeep : ∀ s ∈ D, ¬test s → s ∈ B ∧ insert root s ∈ B)
    (havoid : ∀ s ∈ D, test s → ∀ t ∈ B, ¬s ⊆ t) :
    Collapses (B ∪ cone root D) B := by
  classical
  let S : Finset (Finset W) := Finset.univ.filter fun s => s ∈ D ∧ test s
  have memS {s : Finset W} : s ∈ S ↔ s ∈ D ∧ test s := by simp [S]
  have hEq : B ∪ cone root D = B ∪ paired (fun _ => root) S := by
    ext s
    constructor
    · rintro (h | h | ⟨t, ht, rfl⟩)
      · exact Or.inl h
      · by_cases ht : test s
        · exact Or.inr (lower_mem_paired (memS.mpr ⟨h, ht⟩))
        · exact Or.inl (hkeep s h ht).1
      · by_cases htest : test t
        · exact Or.inr (upper_mem_paired (memS.mpr ⟨ht, htest⟩))
        · exact Or.inl (hkeep t ht htest).2
    · rintro (h | h | ⟨t, ht, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl (memS.mp h).1)
      · exact Or.inr (Or.inr ⟨t, (memS.mp ht).1, rfl⟩)
  rw [hEq]
  exact collapse_pairs B (fun _ => root) S
    (fun s h => ⟨hpos s (memS.mp h).2, hno s (memS.mp h).1⟩)
    (fun s h => havoid s (memS.mp h).1 (memS.mp h).2) (fun _ _ _ _ _ => rfl)

namespace Prism

variable {m : ℕ} (P : Prism W m)

def bottomSet : Finset W := Finset.univ.map P.bottom
def topSet : Finset W := Finset.univ.map P.top

theorem mem_bottomSet {w : W} : w ∈ P.bottomSet ↔ ∃ j, P.bottom j = w := by
  simp [bottomSet]

theorem mem_topSet {w : W} : w ∈ P.topSet ↔ ∃ j, P.top j = w := by
  simp [topSet]

theorem bottom_mem (j : Fin m) : P.bottom j ∈ P.bottomSet := P.mem_bottomSet.mpr ⟨j, rfl⟩
theorem top_mem (j : Fin m) : P.top j ∈ P.topSet := P.mem_topSet.mpr ⟨j, rfl⟩

theorem top_not_bottom (j : Fin m) : P.top j ∉ P.bottomSet := by
  intro h
  obtain ⟨k, hk⟩ := P.mem_bottomSet.mp h
  exact P.disjoint k j hk

theorem bottom_not_top (j : Fin m) : P.bottom j ∉ P.topSet := by
  intro h
  obtain ⟨k, hk⟩ := P.mem_topSet.mp h
  exact P.disjoint j k hk.symm

theorem ridge_last : P.ridge m = P.bottomSet := by
  have hm : (Finset.univ.filter fun j : Fin m => m ≤ j.val) = ∅ := by
    simp only [Finset.filter_eq_empty_iff, Finset.mem_univ, forall_const]
    exact fun j => not_le_of_gt j.isLt
  simp [ridge, bottomSet, bottomPrefix, topSuffix, hm]

theorem ridge_first : P.ridge 0 = P.topSet := by
  simp [ridge, topSet, bottomPrefix, topSuffix]

theorem ridge_subset_vertices (i : ℕ) : P.ridge i ⊆ P.bottomSet ∪ P.topSet := by
  intro v hv
  rcases Finset.mem_union.mp hv with h | h
  · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_union_left _ (P.bottom_mem j)
  · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_union_right _ (P.top_mem j)

theorem facet_subset_vertices (i : Fin m) : P.facet i ⊆ P.bottomSet ∪ P.topSet := by
  rw [facet]
  exact Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_left _ (P.bottom_mem i), P.ridge_subset_vertices _⟩

theorem boundary_bottom_side (hm : 0 < m) : boundary P.bottomSet ⊆ P.side := by
  intro s hs
  have hu : s ⊆ P.bottomSet := (fun h => (Finset.ssubset_iff_subset_ne.mp h).1) hs
  obtain ⟨w, hw, hnot⟩ := (Finset.ssubset_iff_of_subset hu).mp hs
  obtain ⟨j, rfl⟩ := P.mem_bottomSet.mp hw
  let i : Fin m := ⟨m - 1, by omega⟩
  refine ⟨i, hu.trans ?_, j, hnot, fun h => P.top_not_bottom j (hu h)⟩
  intro v hv
  obtain ⟨k, rfl⟩ := P.mem_bottomSet.mp hv
  apply (P.bottom_facet i k).mpr
  have := k.isLt
  dsimp [i]
  omega

theorem boundary_top_side (hm : 0 < m) : boundary P.topSet ⊆ P.side := by
  intro s hs
  have hu : s ⊆ P.topSet := (fun h => (Finset.ssubset_iff_subset_ne.mp h).1) hs
  obtain ⟨w, hw, hnot⟩ := (Finset.ssubset_iff_of_subset hu).mp hs
  obtain ⟨j, rfl⟩ := P.mem_topSet.mp hw
  let i : Fin m := ⟨0, hm⟩
  refine ⟨i, hu.trans ?_, j, fun h => P.bottom_not_top j (hu h), hnot⟩
  intro v hv
  obtain ⟨k, rfl⟩ := P.mem_topSet.mp hv
  exact (P.top_facet i k).mpr (Nat.zero_le _)

theorem pure_bottom_side {s : Finset W} (hs : s ∈ P.side) (hsub : s ⊆ P.bottomSet) :
    s ∈ boundary P.bottomSet := by
  obtain ⟨_, _, j, hj, _⟩ := hs
  exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨P.bottom j, P.bottom_mem j, hj⟩

theorem pure_top_side {s : Finset W} (hs : s ∈ P.side) (hsub : s ⊆ P.topSet) :
    s ∈ boundary P.topSet := by
  obtain ⟨_, _, j, _, hj⟩ := hs
  exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨P.top j, P.top_mem j, hj⟩

theorem simplex_eq_singleton_union_boundary (s : Finset W) :
    simplex s = {s} ∪ boundary s := by
  ext t
  change t ⊆ s ↔ t = s ∨ t ⊂ s
  exact ⟨eq_or_ssubset_of_subset, fun h => h.elim (· ▸ Finset.Subset.rfl)
    (fun h => (Finset.ssubset_iff_subset_ne.mp h).1)⟩

def privateSphere (root : W) : Faces W := simplex P.topSet ∪ cone root (boundary P.topSet)

theorem privateSphere_eq (root : W) (hroot : root ∉ P.topSet) :
    P.privateSphere root = boundary (insert root P.topSet) := by
  ext s
  constructor
  · rintro (hs | hs | ⟨t, ht, rfl⟩)
    · exact Finset.ssubset_of_subset_of_ssubset hs (Finset.ssubset_insert hroot)
    · exact Finset.ssubset_of_subset_of_ssubset ((fun h => (Finset.ssubset_iff_subset_ne.mp h).1) hs) (Finset.ssubset_insert hroot)
    · have hsub := Finset.insert_subset_insert root ((fun h => (Finset.ssubset_iff_subset_ne.mp h).1) ht)
      obtain ⟨v, hv, hvt⟩ := (Finset.ssubset_iff_of_subset ((fun h => (Finset.ssubset_iff_subset_ne.mp h).1) ht)).mp ht
      exact (Finset.ssubset_iff_of_subset hsub).mpr
        ⟨v, Finset.mem_insert_of_mem hv, fun hh => (Finset.mem_insert.mp hh).elim
          (fun e => hroot (e ▸ hv)) hvt⟩
  · intro hs
    by_cases hr : root ∈ s
    · right; right
      let t := s.erase root
      have hins : insert root t = s := Finset.insert_erase hr
      have ht : t ⊆ P.topSet := by
        intro v hv
        exact (Finset.mem_insert.mp (((fun h => (Finset.ssubset_iff_subset_ne.mp h).1) hs) (Finset.mem_of_mem_erase hv))).resolve_left
          (Finset.ne_of_mem_erase hv)
      have hstrict : t ⊂ P.topSet := by
        rcases eq_or_ssubset_of_subset ht with he | h
        · rw [he] at hins
          rw [← hins] at hs
          exact ((Finset.ssubset_iff_subset_ne.mp hs).2 rfl).elim
        · exact h
      exact ⟨t, hstrict, hins.symm⟩
    · left
      intro v hv
      exact (Finset.mem_insert.mp (((fun h => (Finset.ssubset_iff_subset_ne.mp h).1) hs) hv)).resolve_left (fun e => hr (e ▸ hv))

theorem replace [Fintype W] (hm : 0 < m) (root : W) (D : Faces W) (hD : ClosedDown D)
    (hrootB : root ∉ P.bottomSet) (hrootT : root ∉ P.topSet)
    (hDNew : ∀ s ∈ D, ∀ j, P.top j ∉ s)
    (hDBottom : P.bottomSet ∉ D)
    (hDCone : cone root (boundary P.bottomSet) ⊆ D) :
    SimpleEquiv (D ∪ simplex P.bottomSet) (D ∪ P.privateSphere root) := by
  classical
  let B := D ∪ cone root P.side
  let U := B ∪ P.faces
  have hU : ClosedDown U :=
    closed_union (closed_union hD (closed_cone root P.side_closed)) P.faces_closed
  have hridge (i : ℕ) : root ∉ P.ridge i := by
    intro h
    exact (Finset.mem_union.mp (P.ridge_subset_vertices i h)).elim hrootB hrootT
  have hcone (i : ℕ) (s : Finset W) (hs : s ∈ cone root P.side) : ¬P.ridge i ⊆ s := by
    rcases hs with h | ⟨t, ht, rfl⟩
    · exact P.no_ridge_in_side i h
    · intro h
      apply P.no_ridge_in_side i ht
      exact fun v hv => (Finset.mem_insert.mp (h hv)).resolve_left (fun e => hridge i (e ▸ hv))
  have hDsub (i : ℕ) (hi : i < m) (s : Finset W) (hs : s ∈ D) : ¬P.ridge i ⊆ s := by
    intro h
    let j : Fin m := ⟨i, hi⟩
    exact hDNew s hs j (h ((P.top_ridge j).mpr le_rfl))
  have bot := P.collapse_to_bottom hm B (fun i hi s hs =>
    hs.elim (hDsub i hi s) (hcone i s))
  have top := P.collapse_to_top hm B (by
    intro i _ hi s hs
    rcases hs with hs | hs
    · by_cases hlt : i < m
      · exact hDsub i hlt s hs
      · intro h
        have he : i = m := by omega
        rw [he, P.ridge_last] at h
        exact hDBottom (hD hs h)
    · exact hcone i s hs)
  have hBotEq : (B ∪ P.side) ∪ {P.ridge m} =
      (D ∪ simplex P.bottomSet) ∪ cone root P.side := by
    rw [P.ridge_last, simplex_eq_singleton_union_boundary]
    have hside : P.side ⊆ cone root P.side := fun _ h => Or.inl h
    have hbound : boundary P.bottomSet ⊆ D := fun _ h => hDCone (Or.inl h)
    ext s
    change (((s ∈ D ∨ s ∈ cone root P.side) ∨ s ∈ P.side) ∨ s = P.bottomSet) ↔
      ((s ∈ D ∨ s = P.bottomSet ∨ s ∈ boundary P.bottomSet) ∨ s ∈ cone root P.side)
    have ha := fun h => hside (a := s) h
    have hb := fun h => hbound (a := s) h
    tauto
  have hTopEq : (B ∪ P.side) ∪ {P.ridge 0} =
      (D ∪ P.privateSphere root) ∪ cone root P.side := by
    rw [P.ridge_first, privateSphere, simplex_eq_singleton_union_boundary]
    have hside : P.side ⊆ cone root P.side := fun _ h => Or.inl h
    have hbound := cone_monotone (root := root) (P.boundary_top_side hm)
    ext s
    change (((s ∈ D ∨ s ∈ cone root P.side) ∨ s ∈ P.side) ∨ s = P.topSet) ↔
      ((s ∈ D ∨ (s = P.topSet ∨ s ∈ boundary P.topSet) ∨
        s ∈ cone root (boundary P.topSet)) ∨ s ∈ cone root P.side)
    have ha := fun h => hside (a := s) h
    have hb := fun h => hbound (a := s) h
    have hc : s ∈ boundary P.topSet → s ∈ cone root P.side := fun h => hb (Or.inl h)
    tauto
  rw [hBotEq] at bot
  rw [hTopEq] at top
  have hNoRoot (s : Finset W) (hs : s ∈ P.side) : root ∉ s := by
    intro h
    obtain ⟨i, hi, _⟩ := hs
    exact (Finset.mem_union.mp (P.facet_subset_vertices i (hi h))).elim hrootB hrootT
  let seenNew (s : Finset W) := ∃ j, P.top j ∈ s
  let seenOld (s : Finset W) := ∃ j, P.bottom j ∈ s
  have oldOrNew {s : Finset W} (hs : s ∈ P.side) {w : W} (hw : w ∈ s) :
      (∃ j, P.bottom j = w) ∨ (∃ j, P.top j = w) := by
    obtain ⟨i, hi, _⟩ := hs
    exact (Finset.mem_union.mp (P.facet_subset_vertices i (hi hw))).elim
      (fun h => Or.inl (P.mem_bottomSet.mp h)) (fun h => Or.inr (P.mem_topSet.mp h))
  have pureOld {s : Finset W} (hs : s ∈ P.side) (hn : ¬seenNew s) :
      s ∈ boundary P.bottomSet := by
    refine P.pure_bottom_side hs (fun w hw => ?_)
    exact (oldOrNew hs hw).elim P.mem_bottomSet.mpr
      (fun ⟨j, hj⟩ => (hn ⟨j, hj.symm ▸ hw⟩).elim)
  have pureNew {s : Finset W} (hs : s ∈ P.side) (hn : ¬seenOld s) :
      s ∈ boundary P.topSet := by
    refine P.pure_top_side hs (fun w hw => ?_)
    exact (oldOrNew hs hw).elim (fun ⟨j, hj⟩ => (hn ⟨j, hj.symm ▸ hw⟩).elim)
      P.mem_topSet.mpr
  have deleteNew := remove_lateral root (D ∪ simplex P.bottomSet) P.side seenNew hNoRoot
    (fun s ⟨j, hj⟩ => ⟨P.top j, hj⟩)
    (fun s hs hn =>
      let h := pureOld hs hn
      ⟨Or.inl (hDCone (Or.inl h)), Or.inl (hDCone (Or.inr ⟨s, h, rfl⟩))⟩)
    (by
      intro s _ ⟨j, hj⟩ t ht h
      rcases ht with ht | ht
      · exact hDNew t ht j (h hj)
      · exact P.top_not_bottom j (ht (h hj)))
  have deleteMixed := remove_lateral root (D ∪ P.privateSphere root) P.side
    (fun s => seenNew s ∧ seenOld s) hNoRoot (fun s ⟨⟨j, hj⟩, _⟩ => ⟨P.top j, hj⟩)
    (by
      intro s hs h
      by_cases hn : seenNew s
      · have hp := pureNew hs (fun ho => h ⟨hn, ho⟩)
        exact ⟨Or.inr (Or.inr (Or.inl hp)), Or.inr (Or.inr (Or.inr ⟨s, hp, rfl⟩))⟩
      · have hp := pureOld hs hn
        exact ⟨Or.inl (hDCone (Or.inl hp)), Or.inl (hDCone (Or.inr ⟨s, hp, rfl⟩))⟩)
    (by
      intro s _ ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ t ht h
      rcases ht with ht | ht | ht | ⟨u, hu, rfl⟩
      · exact hDNew t ht j (h hj)
      · exact P.bottom_not_top k (ht (h hk))
      · exact P.bottom_not_top k (((fun h => (Finset.ssubset_iff_subset_ne.mp h).1) ht) (h hk))
      · have hkb : P.bottom k ≠ root := fun he => hrootB (he ▸ P.bottom_mem k)
        exact P.bottom_not_top k (((fun h => (Finset.ssubset_iff_subset_ne.mp h).1) hu) ((Finset.mem_insert.mp (h hk)).resolve_left hkb)))
  exact (simpleEquiv_symm (simpleEquiv_of_collapses hU (bot.trans deleteNew))).trans
    (simpleEquiv_of_collapses hU (top.trans deleteMixed))

end Prism
end PathFreeWedge

namespace PathFreeWedge

open Finset Set Relation

variable {V W : Type} [DecidableEq V] [DecidableEq W]

def liftFaces (e : V ↪ W) (K : Faces V) : Faces W :=
  {s | ∃ t ∈ K, s = t.map e}

theorem subset_map_preimage (e : V ↪ W) {s : Finset W} {t : Finset V} (h : s ⊆ t.map e) :
    ∃ u ⊆ t, s = u.map e := by
  let u := t.filter (fun v => e v ∈ s)
  refine ⟨u, Finset.filter_subset _ _, ?_⟩
  ext w
  constructor
  · intro hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (h hw)
    exact Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hw⟩, rfl⟩
  · rintro hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    exact (Finset.mem_filter.mp hv).2

theorem lift_closed (e : V ↪ W) {K : Faces V} (hK : ClosedDown K) :
    ClosedDown (liftFaces e K) := by
  rintro s _ ⟨t, ht, rfl⟩ hsub
  obtain ⟨u, hu, he⟩ := subset_map_preimage e hsub
  exact ⟨u, hK ht hu, he⟩

def labelled (s : Finset V) : V ↪ WedgeVertices V :=
  ⟨fun v => Sum.inr (s, v), fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩

theorem old_ne_labelled (s : Finset V) (v w : V) : old V v ≠ labelled s w :=
  Sum.inl_ne_inr

noncomputable def facePrism (s : Finset V) {k : ℕ} (hs : s.card = k) :
    Prism (WedgeVertices V) k :=
  let e := (s.equivFinOfCardEq hs).symm.toEmbedding.trans
    (Function.Embedding.subtype fun v => v ∈ s)
  ⟨e.trans (old V), e.trans (labelled s), fun i j => old_ne_labelled s (e i) (e j)⟩

theorem facePrism_bottom (s : Finset V) {k : ℕ} (hs : s.card = k) :
    (facePrism s hs).bottomSet = s.map (old V) := by
  ext w
  rw [Prism.mem_bottomSet (facePrism s hs), Finset.mem_map]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(s.equivFinOfCardEq hs).symm i, ((s.equivFinOfCardEq hs).symm i).property, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨s.equivFinOfCardEq hs ⟨v, hv⟩, ?_⟩
    change old V ((s.equivFinOfCardEq hs).symm (s.equivFinOfCardEq hs ⟨v, hv⟩)).val = old V v
    rw [Equiv.symm_apply_apply]

theorem facePrism_top (s : Finset V) {k : ℕ} (hs : s.card = k) :
    (facePrism s hs).topSet = s.map (labelled s) := by
  ext w
  rw [Prism.mem_topSet (facePrism s hs), Finset.mem_map]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(s.equivFinOfCardEq hs).symm i, ((s.equivFinOfCardEq hs).symm i).property, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨s.equivFinOfCardEq hs ⟨v, hv⟩, ?_⟩
    change labelled s ((s.equivFinOfCardEq hs).symm (s.equivFinOfCardEq hs ⟨v, hv⟩)).val = labelled s v
    rw [Equiv.symm_apply_apply]

def sphereOn (root : V) (s : Finset V) : Faces (WedgeVertices V) :=
  boundary (insert (old V root) (s.map (labelled s)))

def plainStar (root : V) (k : ℕ) : Faces (WedgeVertices V) :=
  liftFaces (old V) {s | root ∉ s ∧ s.card < k}

def oldStar (root : V) (k : ℕ) : Faces (WedgeVertices V) :=
  cone (old V root) (plainStar root k)

def mix (root : V) (k : ℕ) (original copied : Finset (Finset V)) : Faces (WedgeVertices V) :=
  oldStar root k ∪
    ({s | ∃ t ∈ original, s ∈ simplex (t.map (old V))} ∪ {s | ∃ t ∈ copied, s ∈ sphereOn root t})

theorem plainStar_closed (root : V) (k : ℕ) : ClosedDown (plainStar root k) := by
  refine lift_closed _ ?_
  rintro s t ⟨hroot, hcard⟩ hsub
  exact ⟨fun h => hroot (hsub h), (Finset.card_le_card hsub).trans_lt hcard⟩

theorem mix_closed (root : V) (k : ℕ) (original copied : Finset (Finset V)) :
    ClosedDown (mix root k original copied) := by
  refine closed_union (closed_cone _ (plainStar_closed root k)) (closed_union ?_ ?_)
  · rintro s t ⟨u, hu, ht⟩ hst
    exact ⟨u, hu, closed_simplex _ ht hst⟩
  · rintro s t ⟨u, hu, ht⟩ hst
    exact ⟨u, hu, closed_boundary _ ht hst⟩

theorem old_in_map {s : Finset V} {v : V} : old V v ∈ s.map (old V) ↔ v ∈ s :=
  Finset.mem_map' _

theorem labelled_not_mem_old {s t : Finset V} {v : V} : labelled s v ∉ t.map (old V) := by
  intro h
  obtain ⟨w, _, he⟩ := Finset.mem_map.mp h
  exact old_ne_labelled s w v he

theorem old_not_mem_labelled {s t : Finset V} {v : V} : old V v ∉ t.map (labelled s) := by
  intro h
  obtain ⟨w, _, he⟩ := Finset.mem_map.mp h
  exact old_ne_labelled s v w he.symm

theorem oldStar_eq (root : V) (k : ℕ) :
    oldStar root k = liftFaces (old V) (skeletonStar root k) := by
  ext s
  constructor
  · rintro (⟨u, ⟨hu, hc⟩, rfl⟩ | ⟨t, ⟨u, ⟨hu, hc⟩, rfl⟩, rfl⟩)
    · exact ⟨u, ⟨hc.le, Or.inr hc⟩, rfl⟩
    · refine ⟨insert root u, ⟨?_, Or.inl (Finset.mem_insert_self _ _)⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hu]
        exact hc
      · exact (Finset.map_insert _ _ _).symm
  · rintro ⟨u, ⟨hc, h⟩, rfl⟩
    by_cases hr : root ∈ u
    · right
      refine ⟨(u.erase root).map (old V), ⟨u.erase root, ⟨Finset.notMem_erase _ _, ?_⟩, rfl⟩, ?_⟩
      · rw [Finset.card_erase_of_mem hr]
        have hp := Finset.card_pos.mpr (⟨root, hr⟩ : u.Nonempty)
        omega
      · rw [← Finset.map_insert, Finset.insert_erase hr]
    · exact Or.inl ⟨u, ⟨hr, h.resolve_left hr⟩, rfl⟩

theorem boundary_old_cone (root : V) {s : Finset V} {k : ℕ} (hs : s.card = k)
    (hr : root ∉ s) : cone (old V root) (boundary (s.map (old V))) ⊆ oldStar root k := by
  refine cone_monotone ?_
  intro t ht
  have ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp ht
  obtain ⟨u, hu, rfl⟩ := subset_map_preimage (old V) hsub
  have hue : u ≠ s := fun he => hne (congrArg (Finset.map _) he)
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hu, hue⟩)
  exact ⟨u, ⟨fun h => hr (hu h), hs ▸ hlt⟩, rfl⟩

theorem labelled_not_mem_sphere (root : V) {s t : Finset V} (hne : s ≠ t) {v : V} {u}
    (hu : u ∈ sphereOn root t) : labelled s v ∉ u := by
  intro h
  have hsub := (Finset.ssubset_iff_subset_ne.mp hu).1
  rcases Finset.mem_insert.mp (hsub h) with h | h
  · exact old_ne_labelled s root v h.symm
  · obtain ⟨w, _, hw⟩ := Finset.mem_map.mp h
    exact hne ((congrArg Prod.fst (Sum.inr.inj hw)).symm)

theorem old_mem_sphere (root : V) {s : Finset V} {v : V} {u}
    (hu : u ∈ sphereOn root s) (hv : old V v ∈ u) : v = root := by
  have hsub := (Finset.ssubset_iff_subset_ne.mp hu).1
  exact (old V).injective ((Finset.mem_insert.mp (hsub hv)).resolve_right old_not_mem_labelled)

theorem mix_add_original (root : V) (k : ℕ) {A C : Finset (Finset V)} {s : Finset V}
    (hs : s ∈ A) :
    mix root k A C = mix root k (A.erase s) C ∪ simplex (s.map (old V)) := by
  ext u
  simp only [mix, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨t, ht, h⟩ | h)
    · exact Or.inl (Or.inl h)
    · by_cases he : t = s
      · exact Or.inr (he ▸ h)
      · exact Or.inl (Or.inr (Or.inl ⟨t, Finset.mem_erase.mpr ⟨he, ht⟩, h⟩))
    · exact Or.inl (Or.inr (Or.inr h))
  · rintro ((h | ⟨t, ht, h⟩ | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨t, Finset.mem_of_mem_erase ht, h⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨s, hs, h⟩)

theorem mix_add_copied (root : V) (k : ℕ) (A C : Finset (Finset V)) (s : Finset V) :
    mix root k A (insert s C) = mix root k A C ∪ sphereOn root s := by
  ext u
  simp only [mix, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert]
  constructor
  · rintro (h | h | ⟨t, ht | ht, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inr (ht ▸ h)
    · exact Or.inl (Or.inr (Or.inr ⟨t, ht, h⟩))
  · rintro ((h | h | ⟨t, ht, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨t, Or.inr ht, h⟩)
    · exact Or.inr (Or.inr ⟨s, Or.inl rfl, h⟩)

variable [Fintype V]

theorem mix_move_one (root : V) {k : ℕ} (hk : 0 < k)
    {A C : Finset (Finset V)} {s : Finset V} (hs : s ∈ A) (hsC : s ∉ C)
    (hcard : ∀ t ∈ A, t.card = k ∧ root ∉ t) :
    SimpleEquiv (mix root k A C) (mix root k (A.erase s) (insert s C)) := by
  classical
  let D := mix root k (A.erase s) C
  obtain ⟨hc, hr⟩ := hcard s hs
  let P := facePrism s hc
  have hBot : P.bottomSet = s.map (old V) := facePrism_bottom s hc
  have hTop : P.topSet = s.map (labelled s) := facePrism_top s hc
  have hrootB : old V root ∉ P.bottomSet := by rwa [hBot, old_in_map]
  have hrootT : old V root ∉ P.topSet := hTop ▸ old_not_mem_labelled
  have hAvoid (u : Finset (WedgeVertices V)) (hu : u ∈ D) (j : Fin k) : P.top j ∉ u := by
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp (hTop ▸ P.top_mem j)
    rw [← hv]
    rcases hu with hu | ⟨t, _, hu⟩ | ⟨t, ht, hu⟩
    · rw [oldStar_eq] at hu
      obtain ⟨w, _, rfl⟩ := hu
      exact labelled_not_mem_old
    · exact fun h => labelled_not_mem_old (hu h)
    · exact labelled_not_mem_sphere root (s := s) (fun he => hsC (he.symm ▸ ht)) hu
  have hDBottom : P.bottomSet ∉ D := by
    rw [hBot]
    rintro (hu | ⟨t, ht, hu⟩ | ⟨t, _, hu⟩)
    · rw [oldStar_eq] at hu
      obtain ⟨w, ⟨_, hw⟩, he⟩ := hu
      have heq := Finset.map_injective (old V) he
      subst w
      exact hw.elim hr (fun h => (lt_irrefl k) (hc ▸ h))
    · have hsub := Finset.map_subset_map.mp hu
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc, (hcard t (Finset.mem_of_mem_erase ht)).1])
      exact Finset.ne_of_mem_erase ht heq.symm
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (hc ▸ hk)
      exact hr (old_mem_sphere root hu (old_in_map.mpr hv) ▸ hv)
  have hDCone : cone (old V root) (boundary P.bottomSet) ⊆ D := by
    rw [hBot]
    exact fun _ h => Or.inl (boundary_old_cone root hc hr h)
  have hEq := P.replace hk (old V root) D (mix_closed root k _ _)
    hrootB hrootT hAvoid hDBottom hDCone
  rw [hBot, P.privateSphere_eq _ hrootT, hTop] at hEq
  change SimpleEquiv (D ∪ simplex (s.map (old V))) (D ∪ sphereOn root s) at hEq
  rw [mix_add_original root k hs, mix_add_copied]
  exact hEq

theorem mix_move_all (root : V) {k : ℕ} (hk : 0 < k) (A C : Finset (Finset V))
    (hDis : Disjoint A C) (hcard : ∀ t ∈ A, t.card = k ∧ root ∉ t) :
    SimpleEquiv (mix root k A C) (mix root k ∅ (A ∪ C)) := by
  classical
  induction A using Finset.strongInduction generalizing C with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · rw [Finset.empty_union]
    have hsC : s ∉ C := fun h => Finset.disjoint_left.mp hDis hs h
    have hnext : Disjoint (A.erase s) (insert s C) := by
      rw [Finset.disjoint_left]
      intro t ht ht'
      exact (Finset.mem_insert.mp ht').elim (Finset.ne_of_mem_erase ht)
        (fun h => Finset.disjoint_left.mp hDis (Finset.mem_of_mem_erase ht) h)
    have hseq := ih (A.erase s) (Finset.erase_ssubset hs) (insert s C)
      hnext (fun t ht => hcard t (Finset.mem_of_mem_erase ht))
    have hEq : A.erase s ∪ insert s C = A ∪ C := by
      rw [Finset.union_insert, ← Finset.insert_union, Finset.insert_erase hs]
    rw [hEq] at hseq
    exact (mix_move_one root hk hs hsC hcard).trans hseq

theorem lift_star_decomp {L : Faces V} (root : V) (k : ℕ) (hL : ClosedDown L)
    (hStar : skeletonStar root k ⊆ L) (hDim : ∀ t ∈ L, t.card ≤ k) :
    liftFaces (old V) L = mix root k (facetsWithApex L root k) ∅ := by
  classical
  have memF {s : Finset V} : s ∈ facetsWithApex L root k ↔ s ∈ L ∧ s.card = k ∧ root ∉ s := by
    simp [facetsWithApex]
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hc := hDim s hs
    by_cases he : s.card < k ∨ root ∈ s
    · left
      rw [oldStar_eq]
      exact ⟨s, ⟨hc, he.symm⟩, rfl⟩
    · push Not at he
      exact Or.inr (Or.inl ⟨s, memF.mpr ⟨hs, le_antisymm hc he.1, he.2⟩, Finset.Subset.rfl⟩)
  · rintro (hw | ⟨s, hs, hw⟩ | ⟨s, hs, _⟩)
    · rw [oldStar_eq] at hw
      obtain ⟨s, hs, he⟩ := hw
      exact ⟨s, hStar hs, he⟩
    · obtain ⟨t, ht, he⟩ := subset_map_preimage (old V) hw
      exact ⟨t, hL (memF.mp hs).1 ht, he⟩
    · exact (Finset.notMem_empty _ hs).elim

theorem contract_oldStar (root : V) {k : ℕ} (hk : 0 < k) (C : Finset (Finset V)) :
    Collapses (mix root k ∅ C)
      (joinedSpheres (old V root) (C.image fun s => s.map (labelled s))) := by
  classical
  let J := joinedSpheres (old V root) (C.image fun s => s.map (labelled s))
  have hNo (s : Finset (WedgeVertices V)) (hs : s ∈ plainStar root k) : old V root ∉ s := by
    obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hs
    exact fun h => ht (old_in_map.mp h)
  have hCollapse := remove_lateral (old V root) J (plainStar root k) Finset.Nonempty hNo
    (fun _ h => h)
    (by
      intro s _ h
      have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      subst s
      exact ⟨Or.inl (Finset.empty_subset _), Or.inl (by simp [simplex])⟩)
    (by
      intro s hs hne t ht hsub
      obtain ⟨v, hv⟩ := hne
      obtain ⟨u, ⟨hu, _⟩, rfl⟩ := hs
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      rcases ht with ht | ⟨b, hb, ht⟩
      · exact hu (((old V).injective (Finset.mem_singleton.mp (ht (hsub hv)))) ▸ hw)
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
        exact hu (old_mem_sphere root (s := a) ht (hsub hv) ▸ hw))
  have ht : ∀ s : Finset (WedgeVertices V), s ∈ oldStar root k ∪
      {t | ∃ u ∈ C, t ∈ sphereOn root u} ↔
      s ∈ J ∪ cone (old V root) (plainStar root k) := by
    intro s
    constructor
    · rintro (h | ⟨u, hu, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨u.map (labelled u), Finset.mem_image.mpr ⟨u, hu, rfl⟩, h⟩)
    · rintro ((h | ⟨u, hu, h⟩) | h)
      · left
        have hempty : (∅ : Finset (WedgeVertices V)) ∈ plainStar root k :=
          ⟨∅, ⟨by simp, by simpa using hk⟩, by simp⟩
        have hr : ({old V root} : Finset (WedgeVertices V)) ∈ oldStar root k :=
          Or.inr ⟨∅, hempty, by simp⟩
        exact closed_cone _ (plainStar_closed root k) hr h
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        exact Or.inr ⟨a, ha, h⟩
      · exact Or.inl h
  have he : mix root k ∅ C = J ∪ cone (old V root) (plainStar root k) := by
    ext s
    simpa [mix] using ht s
  exact he ▸ hCollapse

theorem finite_wedge {L : Faces V} (root : V) {k : ℕ} (hk : 0 < k)
    (hL : ClosedDown L) (hStar : skeletonStar root k ⊆ L) (hDim : ∀ t ∈ L, t.card ≤ k) :
    ∃ Q : Finset (Finset (WedgeVertices V)),
      (∀ a ∈ Q, a.card = k ∧ old V root ∉ a) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint a b) ∧
      SimpleEquiv (liftFaces (old V) L) (joinedSpheres (old V root) Q) := by
  classical
  let C := facetsWithApex L root k
  let Q := C.image fun s => s.map (labelled s)
  have hcard (s : Finset V) (hs : s ∈ C) : s.card = k ∧ root ∉ s := by
    simp only [C, facetsWithApex, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact hs.2
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨(Finset.card_map _).trans (hcard s hs).1, old_not_mem_labelled⟩
  · intro a ha b hb hne
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.disjoint_left]
    intro w hw hv
    obtain ⟨u, _, he⟩ := Finset.mem_map.mp hw
    obtain ⟨v, _, hf⟩ := Finset.mem_map.mp hv
    have h : s = t := congrArg Prod.fst (Sum.inr.inj (he.trans hf.symm))
    exact hne (h ▸ rfl)
  · rw [lift_star_decomp root k hL hStar hDim]
    have hseq := mix_move_all root hk C ∅ (Finset.disjoint_empty_right C) hcard
    rw [Finset.union_empty] at hseq
    exact hseq.trans (simpleEquiv_of_collapses (mix_closed root k ∅ C) (contract_oldStar root hk C))

end PathFreeWedge

namespace PathFreeWedge

open Finset Set

variable {V I : Type} [DecidableEq V] [DecidableEq I]

def fibre (p : V → I) (i : I) (s : Finset V) : Finset V :=
  s.filter fun v => p v = i

theorem fibre_mono (p : V → I) (i : I) {u s : Finset V} (h : u ⊆ s) :
    fibre p i u ⊆ fibre p i s := Finset.filter_subset_filter _ h

theorem fibre_add_outside (p : V → I) (i : I) (s : Finset V) :
    (fibre p i s).card + (outside p i s).card = s.card :=
  s.card_filter_add_card_filter_not _

theorem fibre_disjoint (p : V → I) {i j : I} (h : i ≠ j) (s : Finset V) :
    Disjoint (fibre p i s) (fibre p j s) := by
  rw [Finset.disjoint_left]
  exact fun x hx hy => h ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

theorem two_fibre_bound (p : V → I) {i j : I} (h : i ≠ j) (s : Finset V) :
    (fibre p i s).card + (fibre p j s).card ≤ s.card := by
  rw [← Finset.card_union_of_disjoint (fibre_disjoint p h s)]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))

theorem fibre_pair_covers (p : V → I) {i j : I} (hne : i ≠ j) {s : Finset V}
    (h : s.card ≤ (fibre p i s).card + (fibre p j s).card) :
    ∀ x ∈ s, p x = i ∨ p x = j := by
  have heQ : fibre p i s ∪ fibre p j s = s := Finset.eq_of_subset_of_card_le
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (by rwa [Finset.card_union_of_disjoint (fibre_disjoint p hne s)])
  intro x hx
  rw [← heQ] at hx
  exact (Finset.mem_union.mp hx).elim
    (fun h => Or.inl (Finset.mem_filter.mp h).2) (fun h => Or.inr (Finset.mem_filter.mp h).2)

theorem fibre_erase_le (p : V → I) (i : I) (a : V) (s : Finset V) :
    (fibre p i (s.erase a)).card ≤ (fibre p i s).card :=
  Finset.card_le_card (fibre_mono p i (Finset.erase_subset _ _))

theorem fibre_erase_of_mem (p : V → I) {i : I} {a : V} {s : Finset V} (ha : a ∈ s)
    (hi : p a = i) : (fibre p i (s.erase a)).card = (fibre p i s).card - 1 := by
  unfold fibre
  rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hi⟩)]

theorem find_off_colour (p : V → I) (s : Finset V) (i : I)
    (h : (fibre p i s).card < s.card) : ∃ b ∈ s, p b ≠ i := by
  have hpos := fibre_add_outside p i s
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (outside p i s).card)
  exact ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩

/-- For a word of length at least two, select two different colours including
every colour whose multiplicity attains the alternating-word bound. -/
theorem choose_two_colours (p : V → I) (s : Finset V) (hn : 2 ≤ s.card)
    (hcap : ∀ i, (fibre p i s).card ≤ (s.card + 1) / 2) :
    ∃ a ∈ s, ∃ b ∈ s, p a ≠ p b ∧
      ∀ i, (fibre p i s).card = (s.card + 1) / 2 → i = p a ∨ i = p b := by
  let cap := (s.card + 1) / 2
  have hpos : 0 < cap := by dsimp [cap]; omega
  have hlt : cap < s.card := by dsimp [cap]; omega
  have hhalf : s.card ≤ 2 * cap := by dsimp [cap]; omega
  by_cases hsat : ∃ i, (fibre p i s).card = cap
  · obtain ⟨i, hi⟩ := hsat
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (hi.symm ▸ hpos)
    obtain ⟨haS, hia⟩ := Finset.mem_filter.mp ha
    by_cases hsecond : ∃ j, j ≠ i ∧ (fibre p j s).card = cap
    · obtain ⟨j, hji, hj⟩ := hsecond
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (hj.symm ▸ hpos)
      obtain ⟨hbS, hjb⟩ := Finset.mem_filter.mp hb
      have hcover := fibre_pair_covers p hji.symm (s := s) (by rw [hi, hj]; omega)
      refine ⟨a, haS, b, hbS, by simpa [hia, hjb] using hji.symm, ?_⟩
      intro r hr
      have hr' : (fibre p r s).card = cap := hr
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (hr'.symm ▸ hpos)
      obtain ⟨hvS, hvr⟩ := Finset.mem_filter.mp hv
      rw [← hvr, hia, hjb]
      exact hcover v hvS
    · obtain ⟨b, hb, hbi⟩ := find_off_colour p s i (hi.symm ▸ hlt)
      refine ⟨a, haS, b, hb, fun h => hbi (h.symm.trans hia), ?_⟩
      intro j hj
      exact Or.inl (by_contra fun h => hsecond ⟨j, fun he => h (he.trans hia.symm), hj⟩)
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    obtain ⟨b, hb, hbi⟩ := find_off_colour p s (p a) ((hcap (p a)).trans_lt hlt)
    exact ⟨a, ha, b, hb, hbi.symm, fun i hi => (hsat ⟨i, hi⟩).elim⟩

theorem alternating_word (p : V → I) (s : Finset V)
    (hcap : ∀ i, (fibre p i s).card ≤ (s.card + 1) / 2) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = s ∧ l.IsChain (fun a b => p a ≠ p b) := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hn : 2 ≤ s.card
    · obtain ⟨a, ha, b, hb, hab, hSat⟩ := choose_two_colours p s hn hcap
      have hne : a ≠ b := fun h => hab (congrArg p h)
      let u := (s.erase a).erase b
      have hba : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
      have hcard : u.card = s.card - 2 := by
        dsimp [u]
        rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem ha]
        omega
      have hu : u ⊂ s := Finset.ssubset_of_subset_of_ssubset
        (Finset.erase_subset _ _) (Finset.erase_ssubset ha)
      have hBound : (s.card + 1) / 2 = (u.card + 1) / 2 + 1 := by omega
      have hcapU (i : I) : (fibre p i u).card ≤ (u.card + 1) / 2 := by
        by_cases hs : (fibre p i s).card = (s.card + 1) / 2
        · rcases hSat i hs with hai | hbi
          · have hErase := fibre_erase_of_mem p ha hai.symm
            have hmono := fibre_erase_le p i b (s.erase a)
            change (fibre p i u).card ≤ _ at hmono
            omega
          · have hErase := fibre_erase_of_mem p hba hbi.symm
            have hmono := fibre_erase_le p i a s
            change (fibre p i u).card = _ at hErase
            have hcap' := hcap i
            omega
        · have hmono := Finset.card_le_card (fibre_mono p i (Finset.ssubset_iff_subset_ne.mp hu).1)
          have hcap' := hcap i
          omega
      obtain ⟨l, hnodup, hel, hchain⟩ := ih u hu hcapU
      have hla : a ∉ l := by
        intro hm
        have hi : a ∈ u := hel ▸ (List.mem_toFinset.mpr hm)
        exact Finset.notMem_erase _ _ (Finset.mem_of_mem_erase hi)
      have hlb : b ∉ l := by
        intro hm
        have hi : b ∈ u := hel ▸ (List.mem_toFinset.mpr hm)
        exact Finset.notMem_erase _ _ hi
      have hNab : (a :: b :: l).Nodup := by simp [List.nodup_cons, hne, hla, hlb, hnodup]
      have hNba : (b :: a :: l).Nodup := by simp [List.nodup_cons, hne.symm, hla, hlb, hnodup]
      have hEba : (b :: a :: l).toFinset = s := by
        rw [List.toFinset_cons, List.toFinset_cons, hel, Finset.insert_comm,
          Finset.insert_erase hba, Finset.insert_erase ha]
      have hEab : (a :: b :: l).toFinset = s := by
        rw [List.toFinset_cons, List.toFinset_cons, hel,
          Finset.insert_erase hba, Finset.insert_erase ha]
      cases l with
      | nil => exact ⟨[a, b], hNab, hEab, List.isChain_cons_cons.mpr ⟨hab, List.IsChain.singleton _⟩⟩
      | cons c l =>
        by_cases hbc : p b ≠ p c
        · exact ⟨a :: b :: c :: l, hNab, hEab, List.isChain_cons_cons.mpr
            ⟨hab, List.isChain_cons_cons.mpr ⟨hbc, hchain⟩⟩⟩
        · have hac : p a ≠ p c := fun h => hab (h.trans (not_not.mp hbc).symm)
          exact ⟨b :: a :: c :: l, hNba, hEba, List.isChain_cons_cons.mpr
            ⟨hab.symm, List.isChain_cons_cons.mpr ⟨hac, hchain⟩⟩⟩
    · rcases s.eq_empty_or_nonempty with rfl | hne
      · exact ⟨[], by simp, by simp, by simp⟩
      · have hc := Finset.card_pos.mpr hne
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
        exact ⟨[a], by simp, by simp, by simp⟩

theorem fibre_insert (p : V → I) (i : I) (a : V) (s : Finset V) :
    fibre p i (insert a s) = if p a = i then insert a (fibre p i s) else fibre p i s := by
  unfold fibre
  rw [Finset.filter_insert]

/-- Trim to the desired length while keeping each part below the alternating-word bound. -/
theorem trim_for_word [Fintype V] (p : V → I) (s : Finset V) (n : ℕ)
    (hsize : n ≤ s.card) (hout : ∀ i, n / 2 ≤ (outside p i s).card) :
    ∃ u ⊆ s, u.card = n ∧ ∀ i, (fibre p i u).card ≤ (n + 1) / 2 := by
  classical
  let cap := (n + 1) / 2
  let options := s.powerset.filter fun u => u.card ≤ n ∧ ∀ i, (fibre p i u).card ≤ cap
  have memO {u : Finset V} : u ∈ options ↔ u ⊆ s ∧ u.card ≤ n ∧
      ∀ i, (fibre p i u).card ≤ cap := by simp [options]
  have hne : options.Nonempty := ⟨∅, memO.mpr ⟨Finset.empty_subset _, by simp [fibre]⟩⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image options Finset.card hne
  obtain ⟨hus, hc, hcap⟩ := memO.mp hu
  refine ⟨u, hus, le_antisymm hc ?_, hcap⟩
  by_contra! hn
  have hblocked (x : V) (hx : x ∈ s) (hxu : x ∉ u) : (fibre p (p x) u).card = cap := by
    refine le_antisymm (hcap (p x)) ?_
    by_contra! hlt
    have hCard := Finset.card_insert_of_notMem hxu
    have hnew : insert x u ∈ options := memO.mpr ⟨Finset.insert_subset hx hus, by omega, by
      intro i
      rw [fibre_insert]
      split_ifs with h
      · have hTwo : x ∉ fibre p i u := fun hmem => hxu ((Finset.mem_filter.mp hmem).1)
        rw [Finset.card_insert_of_notMem hTwo, ← h]
        omega
      · exact hcap i⟩
    have hh := hmax _ hnew
    omega
  have hus' : u ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hus, fun he => by rw [he] at hn; omega⟩
  obtain ⟨x, hx, hxu⟩ := (Finset.ssubset_iff_of_subset hus).mp hus'
  have hsx := hblocked x hx hxu
  have hsubset : outside p (p x) s ⊆ outside p (p x) u := by
    intro v hv
    obtain ⟨hvs, hvx⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨?_, hvx⟩
    by_contra! hvu
    have hb := hblocked v hvs hvu
    have hcard := two_fibre_bound p hvx u
    rw [hb, hsx] at hcard
    dsimp [cap] at hcard
    omega
  have hou := (hout (p x)).trans (Finset.card_le_card hsubset)
  have hsum := fibre_add_outside p (p x) u
  rw [hsx] at hsum
  dsimp [cap] at hsum
  omega

theorem alternating_bound (p : V → I) (i : I) (l : List V)
    (hch : l.IsChain (fun a b => p a ≠ p b)) :
    l.length ≤ 2 * l.countP (fun v => decide (p v ≠ i)) + 1 := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b l ih _ =>
    obtain ⟨hab, hb⟩ := List.isChain_cons_cons.mp hch
    have hbound := ih hb.tail
    simp only [ne_eq, decide_not] at hbound
    simp only [List.length_cons, List.countP_cons, ne_eq, decide_not]
    by_cases ha : p a = i
    · have hbi : p b ≠ i := fun h => hab (ha.trans h.symm)
      simp [ha, hbi]
      omega
    · simp [ha]
      omega

theorem exists_path_iff [Fintype V] (p : V → I) (n : ℕ) (s : Finset V) :
    (∃ l : List V, l.Nodup ∧ l.length = n ∧ l.toFinset ⊆ s ∧
      l.IsChain (fun a b => p a ≠ p b)) ↔
      n ≤ s.card ∧ ∀ i, n / 2 ≤ (outside p i s).card := by
  constructor
  · rintro ⟨l, hnod, hlen, hsub, hch⟩
    have hcard : l.toFinset.card = n := by rwa [List.toFinset_card_of_nodup hnod]
    refine ⟨hcard ▸ Finset.card_le_card hsub, fun i => ?_⟩
    have hb := alternating_bound p i l hch
    have hc : l.countP (fun v => decide (p v ≠ i)) = (outside p i l.toFinset).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnod.filter _)]
      simp [outside, List.toFinset_filter]
    have hmon := Finset.card_le_card (Finset.filter_subset_filter (fun v => p v ≠ i) hsub)
    rw [hlen, hc] at hb
    change (outside p i l.toFinset).card ≤ (outside p i s).card at hmon
    omega
  · rintro ⟨hn, hout⟩
    obtain ⟨u, hus, hc, hcap⟩ := trim_for_word p s n hn hout
    rw [← hc] at hcap
    obtain ⟨l, hnod, hl, hch⟩ := alternating_word p u hcap
    exact ⟨l, hnod, (List.toFinset_card_of_nodup hnod).symm.trans (hl ▸ hc), hl ▸ hus, hch⟩

end PathFreeWedge

namespace PathFreeWedge

open Finset Set Relation ContinuousMap
open scoped unitInterval BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable section

def move (s : Finset V) (a : V) (d : ℝ) (x : V → ℝ) (v : V) : ℝ :=
  x v + (if v = a then (s.card : ℝ) * d else 0) - (if v ∈ s then d else 0)

theorem move_zero (s : Finset V) (a : V) (x : V → ℝ) : move s a 0 x = x := by
  funext v
  simp [move]

theorem move_outside (s : Finset V) (a : V) (d : ℝ) (x : V → ℝ) {v : V}
    (hv : v ∉ insert a s) : move s a d x v = x v := by
  have hva : v ≠ a := fun h => hv (Finset.mem_insert.mpr (Or.inl h))
  have hvs : v ∉ s := fun h => hv (Finset.mem_insert.mpr (Or.inr h))
  simp [move, hva, hvs]

theorem move_nonneg {s : Finset V} {a : V} {d : ℝ} {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hd : 0 ≤ d) (hle : ∀ v ∈ s, d ≤ x v) (v : V) : 0 ≤ move s a d x v := by
  have hap : 0 ≤ (if v = a then (s.card : ℝ) * d else 0) := by
    split_ifs <;> positivity
  have hsub : (if v ∈ s then d else 0) ≤ x v := by
    split_ifs with h
    · exact hle v h
    · exact hx v
  unfold move
  linarith

theorem move_sum (s : Finset V) (a : V) (d : ℝ) (x : V → ℝ) :
    (∑ v, move s a d x v) = ∑ v, x v := by
  unfold move
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hSubtract : (∑ v : V, if v ∈ s then d else 0) = (s.card : ℝ) * d := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  rw [hSubtract]
  simp

theorem min_nonneg {s : Finset V} (hs : s.Nonempty) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ s.inf' hs x := Finset.le_inf' hs x (fun v _ => hx v)

theorem min_eq_zero_of_missing {s t : Finset V} (hs : s.Nonempty) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hout : ∀ v, v ∉ t → x v = 0) (hst : ¬s ⊆ t) :
    s.inf' hs x = 0 := by
  have hmissing : ∃ v ∈ s, v ∉ t := by
    by_contra! hn
    exact hst (fun v hv => hn v hv)
  obtain ⟨v, hv, ht⟩ := hmissing
  have hle := Finset.inf'_le x hv
  rw [hout v ht] at hle
  exact le_antisymm hle (min_nonneg hs hx)

theorem collapseStep_homotopy {K L : Faces V} (hK : ClosedDown K) (h : CollapseStep K L) :
    Nonempty (realization K ≃ₕ realization L) := by
  obtain ⟨s, a, hs, ha, hsK, haK, hfree, rfl⟩ := h
  let L := K \ {s, insert a s}
  let movement (r : I) (x : V → ℝ) := move s a ((r : ℝ) * s.inf' hs x) x
  have noFace (t : Finset V) (ht : ¬s ⊆ t) : t ∉ ({s, insert a s} : Set (Finset V)) := by
    intro he
    exact ht ((Set.mem_insert_iff.mp he).elim (· ▸ Finset.Subset.rfl)
      (fun h' => (Set.mem_singleton_iff.mp h') ▸ Finset.subset_insert _ _))
  have supportUpper (r : I) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
      (hsum : (∑ v, x v) = 1) :
      (∀ v, 0 ≤ movement r x v) ∧ (∑ v, movement r x v) = 1 := by
    have hmin := min_nonneg hs hx
    refine ⟨move_nonneg hx (mul_nonneg (unitInterval.nonneg r) hmin) ?_, ?_⟩
    · exact fun v hv => (mul_le_of_le_one_left hmin (unitInterval.le_one r)).trans (Finset.inf'_le x hv)
    · change (∑ v, move s a _ x v) = 1
      rw [move_sum, hsum]
  have hmoveK (r : I) (x : realization K) : Realized K (movement r x.val) := by
    obtain ⟨hpos, hsum, t, ht, hout⟩ := x.property
    obtain ⟨hp, hm⟩ := supportUpper r x.val hpos hsum
    refine ⟨hp, hm, ?_⟩
    by_cases hst : s ⊆ t
    · have hsub : t ⊆ insert a s := (hfree t ht hst).elim
        (fun he => he ▸ Finset.subset_insert _ _) (· ▸ Finset.Subset.rfl)
      exact ⟨insert a s, haK, fun v hv => (move_outside s a _ _ hv).trans
        (hout v (fun hvt => hv (hsub hvt)))⟩
    · have hz := min_eq_zero_of_missing hs hpos hout hst
      refine ⟨t, ht, ?_⟩
      simpa [movement, hz, move_zero] using hout
  have hmoveL (x : realization K) : Realized L (movement 1 x.val) := by
    obtain ⟨hpos, hsum, t, ht, hout⟩ := x.property
    obtain ⟨hp, hm⟩ := supportUpper 1 x.val hpos hsum
    refine ⟨hp, hm, ?_⟩
    by_cases hst : s ⊆ t
    · obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' hs x.val
      have hva : v ≠ a := fun he => ha (he ▸ hv)
      have hvB : v ∈ insert a s := Finset.mem_insert_of_mem hv
      have hmissing : ¬s ⊆ (insert a s).erase v := fun hsub => Finset.notMem_erase _ _ (hsub hv)
      have hsub : t ⊆ insert a s := (hfree t ht hst).elim
        (fun he => he ▸ Finset.subset_insert _ _) (· ▸ Finset.Subset.rfl)
      refine ⟨(insert a s).erase v, ⟨hK haK (Finset.erase_subset _ _), noFace _ hmissing⟩, ?_⟩
      intro w hw
      by_cases he : w = v
      · subst w
        simp [movement, move, hv, hva, hmin]
      · have hOut : w ∉ insert a s := fun hh => hw (Finset.mem_erase.mpr ⟨he, hh⟩)
        exact (move_outside s a _ _ hOut).trans (hout w (fun hwt => hOut (hsub hwt)))
    · have hz := min_eq_zero_of_missing hs hpos hout hst
      refine ⟨t, ⟨ht, noFace _ hst⟩, ?_⟩
      simpa [movement, hz, move_zero] using hout
  have hfixed (x : realization L) (r : I) : movement r x.val = x.val := by
    obtain ⟨hpos, _, t, ht, hout⟩ := x.property
    have hst : ¬s ⊆ t := by
      intro hsub
      have he := hfree t ht.1 hsub
      exact ht.2 (he.elim (fun h' => h' ▸ Set.mem_insert _ _)
        (fun h' => h' ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hz := min_eq_zero_of_missing hs hpos hout hst
    simp [movement, hz, move_zero]
  have hcont : Continuous (fun y : I × realization K => movement y.1 y.2.val) := by
    have hmin : Continuous (fun y : I × realization K => s.inf' hs y.2.val) :=
      Continuous.finset_inf'_apply hs (fun v _ =>
        (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd))
    have hmass : Continuous (fun y : I × realization K => (y.1 : ℝ) * s.inf' hs y.2.val) :=
      (continuous_subtype_val.comp continuous_fst).mul hmin
    have hweight : Continuous (fun y : I × realization K =>
        (s.card : ℝ) * ((y.1 : ℝ) * s.inf' hs y.2.val)) :=
      continuous_const.mul hmass
    have hx (v : V) : Continuous (fun y : I × realization K => y.2.val v) :=
      (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd)
    apply continuous_pi
    intro v
    change Continuous (fun y : I × realization K =>
      move s a ((y.1 : ℝ) * s.inf' hs y.2.val) y.2.val v)
    unfold move
    apply Continuous.sub (Continuous.add (hx v) ?_) ?_
    · by_cases hva : v = a
      · simpa only [if_pos hva] using hweight
      · simpa only [if_neg hva] using (continuous_const (y := (0 : ℝ)))
    · by_cases hvs : v ∈ s
      · simpa only [if_pos hvs] using hmass
      · simpa only [if_neg hvs] using (continuous_const (y := (0 : ℝ)))
  let inclusion : C(realization L, realization K) :=
    ⟨fun x => ⟨x.val, ⟨x.property.1, x.property.2.1,
      by obtain ⟨t, ht, hz⟩ := x.property.2.2; exact ⟨t, ht.1, hz⟩⟩⟩,
      continuous_subtype_val.subtype_mk _⟩
  let retract : C(realization K, realization L) :=
    ⟨fun x => ⟨movement 1 x.val, hmoveL x⟩,
      (hcont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have H : (ContinuousMap.id (realization K)).Homotopy (inclusion.comp retract) := {
    toFun := fun y => ⟨movement y.1 y.2.val, hmoveK y.1 y.2⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := by intro x; apply Subtype.ext; simp [movement, move_zero]
    map_one_left := by intro x; rfl
  }
  refine ⟨⟨retract, inclusion, ⟨H.symm⟩, ?_⟩⟩
  have he : retract.comp inclusion = ContinuousMap.id (realization L) := by
    ext x : 1
    exact Subtype.ext (hfixed x 1)
  rw [he]

theorem simpleEquiv_homotopy {K L : Faces V} (h : SimpleEquiv K L) :
    Nonempty (realization K ≃ₕ realization L) := by
  induction h with
  | refl => exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
  | tail _ hstep ih =>
    obtain ⟨hx⟩ := ih
    rcases hstep with ⟨hK, hc⟩ | ⟨hL, hc⟩
    · obtain ⟨hy⟩ := collapseStep_homotopy hK hc
      exact ⟨hx.trans hy⟩
    · obtain ⟨hy⟩ := collapseStep_homotopy hL hc
      exact ⟨hx.trans hy.symm⟩

theorem lift_old_homeomorph (K : Faces V) :
    Nonempty (realization K ≃ₜ realization (liftFaces (old V) K)) := by
  let extend (x : V → ℝ) : WedgeVertices V → ℝ := Sum.elim x (fun _ => 0)
  let restrict (x : WedgeVertices V → ℝ) : V → ℝ := fun v => x (old V v)
  have continuous_extend : Continuous extend := by
    apply continuous_pi
    rintro (v | v)
    · exact continuous_apply v
    · exact continuous_const
  have continuous_restrict : Continuous restrict :=
    continuous_pi (fun v => continuous_apply (old V v))
  have hExtend (x : realization K) : Realized (liftFaces (old V) K) (extend x.val) := by
    obtain ⟨hn, hs, s, hK, ho⟩ := x.property
    refine ⟨?_, ?_, s.map (old V), ⟨s, hK, rfl⟩, ?_⟩
    · rintro (v | v)
      · exact hn v
      · exact le_rfl
    · simpa [Fintype.sum_sum_type, extend] using hs
    · rintro (v | v) hv
      · exact ho v (fun h => hv (old_in_map.mpr h))
      · rfl
  have hZero (x : realization (liftFaces (old V) K)) (v : Finset V × V) :
      x.val (Sum.inr v) = 0 := by
    obtain ⟨_, _, _, ⟨s, _, rfl⟩, ho⟩ := x.property
    exact ho _ (fun h => by obtain ⟨w, _, hw⟩ := Finset.mem_map.mp h; cases hw)
  have hRestrict (x : realization (liftFaces (old V) K)) : Realized K (restrict x.val) := by
    obtain ⟨hn, hs, _, ⟨s, hK, rfl⟩, ho⟩ := x.property
    refine ⟨fun v => hn (old V v), ?_, s, hK, ?_⟩
    · simpa [Fintype.sum_sum_type, hZero x, restrict, old] using hs
    · exact fun v hv => ho (old V v) (fun h => hv (old_in_map.mp h))
  exact ⟨{
    toFun := fun x => ⟨extend x.val, hExtend x⟩
    invFun := fun x => ⟨restrict x.val, hRestrict x⟩
    left_inv := by intro x; rfl
    right_inv := by
      intro x
      apply Subtype.ext
      funext v
      cases v with
      | inl v => rfl
      | inr v => exact (hZero x v).symm
    continuous_toFun := (continuous_extend.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_restrict.comp continuous_subtype_val).subtype_mk _
  }⟩

end
end PathFreeWedge

namespace PathFreeWedge

open Finset Set ContinuousMap

variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]

theorem pathFree_eq (p : V → I) {t : ℕ} (ht : 2 ≤ t) :
    pathFree p t = truncatedCones p (t - 1) (t / 2 - 1) := by
  classical
  ext s
  change (¬∃ l : List V, l.Nodup ∧ l.length = t ∧ l.toFinset ⊆ s ∧
    l.IsChain (fun a b => p a ≠ p b)) ↔
    (s.card ≤ t - 1 ∨ ∃ i, (outside p i s).card ≤ t / 2 - 1)
  rw [exists_path_iff]
  constructor
  · intro h
    by_cases hc : t ≤ s.card
    · have hf : ¬∀ i, t / 2 ≤ (outside p i s).card := fun hi => h ⟨hc, hi⟩
      push Not at hf
      obtain ⟨i, hi⟩ := hf
      exact Or.inr ⟨i, by omega⟩
    · exact Or.inl (by omega)
  · rintro (hc | ⟨i, hi⟩) ⟨hs, ho⟩
    · omega
    · have := ho i
      omega

/-- Every complete multipartite path-free complex is homotopy equivalent to a wedge of
spheres all in dimension t - 2, with the wedge represented by simplex boundaries. -/
theorem conjecture_proved (p : V → I) (hp : Function.Surjective p) (root : V) (t : ℕ) (ht : 2 ≤ t) :
    ∃ Q : Finset (Finset (WedgeVertices V)),
      (∀ a ∈ Q, a.card = t - 1 ∧ old V root ∉ a) ∧
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint a b) ∧
      Nonempty (realization (pathFree p t) ≃ₕ realization (joinedSpheres (old V root) Q)) := by
  rw [pathFree_eq p ht]
  obtain ⟨L, hL, hclosed, hs, hd⟩ := collapse_to_star p hp root (by omega : 2 * (t / 2 - 1) < t - 1)
  obtain ⟨Q, hQ, hsep, hW⟩ := finite_wedge root (by omega : 0 < t - 1) hclosed hs hd
  obtain ⟨h₁⟩ := simpleEquiv_homotopy (simpleEquiv_of_collapses (truncatedCones_closedDown _ _ _) hL)
  obtain ⟨h₂⟩ := lift_old_homeomorph L
  obtain ⟨h₃⟩ := simpleEquiv_homotopy hW
  exact ⟨Q, hQ, hsep, ⟨h₁.trans (h₂.toHomotopyEquiv.trans h₃)⟩⟩

end PathFreeWedge

end OMA.S_deshpande_goyal_sawant_path_free_wedge

theorem OMA.solution : type_of% @OMA.S_deshpande_goyal_sawant_path_free_wedge.main :=
  @OMA.S_deshpande_goyal_sawant_path_free_wedge.PathFreeWedge.conjecture_proved

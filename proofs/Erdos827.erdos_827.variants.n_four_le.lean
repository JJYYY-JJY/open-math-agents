import FormalConjectures.ErdosProblems.«827»

/-! The four-point bound in Martínez and Roldán-Pensado, Theorem 1.2.
A collision assigns a chord to each four-set. For each chord the two other
vertices of the assigned four-sets are pairwise disjoint. -/

open Erdos827 EuclideanGeometry Finset

theorem OMA.solution : type_of% @Erdos827.erdos_827.variants.n_four_le := by
  classical
  apply n_le
  intro X size gp
  by_contra! bad
  have intersect {a b c d z : ℝ²} {r s : ℝ} (ab : a ≠ b) (cd : c ≠ d)
      (ca : dist c a = r) (da : dist d a = r) (za : dist z a = r)
      (cb : dist c b = s) (db : dist d b = s) (zb : dist z b = s) :=
    eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) ab cd ca da za cb db zb
  let four := X.powersetCard 4
  let two := X.powersetCard 2
  have assign (G) (hG : G ∈ four) :
      ∃ B ⊆ G, B.card = 2 ∧ ∃ r, ∀ x ∈ G \ B, OnCircleOfRadius (insert x B) r := by
    obtain ⟨gx, g4⟩ := mem_powersetCard.mp hG
    have collision := bad G gx g4
    unfold HasDistinctCircumradii at collision
    push Not at collision
    obtain ⟨T, tg, U, ug, t3, u3, tu, r, ⟨c, hc⟩, ⟨d, hd⟩⟩ := collision
    have sub : T ∪ U ⊆ G := union_subset tg ug
    have big : 3 < (T ∪ U).card :=
      lt_of_not_ge fun small => tu
        ((eq_of_subset_of_card_le subset_union_left (t3 ▸ small)).trans
          (eq_of_subset_of_card_le subset_union_right (u3 ▸ small)).symm)
    have whole : T ∪ U = G := eq_of_subset_of_card_le sub (by omega)
    refine ⟨T ∩ U, inter_subset_left.trans tg, ?_, r, fun x hx => ?_⟩
    · have h := card_union_add_card_inter T U
      rw [whole] at h
      omega
    rcases mem_union.mp (whole ▸ (mem_sdiff.mp hx).1) with h | h
    · exact ⟨c, fun p hp => hc p (insert_subset h inter_subset_left hp)⟩
    · exact ⟨d, fun p hp => hd p (insert_subset h inter_subset_right hp)⟩
  choose! base hb nbase rad hr using assign
  let fiber (B : Finset ℝ²) := four.filter (base · = B)
  have bound (B) (hB : B ∈ two) : (fiber B).card ≤ 3 := by
    obtain ⟨bx, b2⟩ := mem_powersetCard.mp hB
    obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp b2
    have noFour {u v c : ℝ²} {r : ℝ} (ux : u ∈ X) (vx : v ∈ X)
        (ub : u ∉ ({a,b} : Finset ℝ²)) (vb : v ∉ ({a,b} : Finset ℝ²)) (uv : u ≠ v)
        (hu : ∀ w ∈ insert u ({a,b} : Finset ℝ²), dist w c = r)
        (hv : ∀ w ∈ insert v ({a,b} : Finset ℝ²), dist w c = r) : False := by
      refine gp.2 (↑(insert u (insert v ({a,b} : Finset ℝ²))))
          (coe_subset.mpr (insert_subset ux (insert_subset vx bx))) ?_ ⟨c, r, ?_⟩
      · rw [Set.ncard_coe_finset, card_insert_of_notMem (by simp [uv, ub]),
          card_insert_of_notMem vb, card_pair ab]
      · intro w hw
        rcases mem_insert.mp (mem_coe.mp hw) with rfl | hw
        · exact hu _ (mem_insert_self ..)
        exact hv w hw
    have disjoint : (fiber {a,b} : Set (Finset ℝ²)).PairwiseDisjoint (· \ {a,b}) := by
      intro G g H h gh
      obtain ⟨hg, fg⟩ := mem_filter.mp g
      obtain ⟨hh, fh⟩ := mem_filter.mp h
      obtain ⟨gx, g4⟩ := mem_powersetCard.mp hg
      obtain ⟨hx, h4⟩ := mem_powersetCard.mp hh
      have bg : {a,b} ⊆ G := fg ▸ hb G hg
      have bh : {a,b} ⊆ H := fh ▸ hb H hh
      have getG := fg ▸ hr G hg
      have getH := fh ▸ hr H hh
      refine disjoint_left.mpr fun x xg xh => ?_
      have difference (U V : Finset ℝ²) (e : V.card = U.card) (ne : U ≠ V) :
          ∃ y ∈ U, y ∉ V := by
        by_contra! sub
        exact ne (eq_of_subset_of_card_le sub e.le)
      obtain ⟨y, yg, yh⟩ := difference G H (h4.trans g4.symm) gh
      obtain ⟨z, zh, zg⟩ := difference H G (g4.trans h4.symm) gh.symm
      have xb := (mem_sdiff.mp xg).2
      have yb : y ∉ ({a,b} : Finset ℝ²) := fun hy => yh (bh hy)
      have zb : z ∉ ({a,b} : Finset ℝ²) := fun hz => zg (bg hz)
      obtain ⟨c, hc⟩ := getG x xg
      have same : rad G = rad H := by
        obtain ⟨d, hd⟩ := getH x xh
        by_cases cd : c = d
        · exact (hc x (by simp)).symm.trans (cd ▸ hd x (by simp))
        rcases intersect cd ab (hc a (by simp)) (hc b (by simp)) (hc x (by simp))
          (hd a (by simp)) (hd b (by simp)) (hd x (by simp)) with e | e <;>
          exact (xb (by simp [e])).elim
      obtain ⟨d, hd⟩ := getG y (mem_sdiff.mpr ⟨yg, yb⟩)
      obtain ⟨e, he⟩ := same ▸ getH z (mem_sdiff.mpr ⟨zh, zb⟩)
      have xx := gx (mem_sdiff.mp xg).1
      have xy : x ≠ y := fun q => yh (q ▸ (mem_sdiff.mp xh).1)
      have xz : x ≠ z := fun q => zg (q ▸ (mem_sdiff.mp xg).1)
      have yz : y ≠ z := fun q => yh (q.symm ▸ zh)
      have cd : c ≠ d := fun q => noFour xx (gx yg) xb yb xy hc (q ▸ hd)
      have flip {p q : ℝ²} {r : ℝ} (h : dist p q = r) := (dist_comm ..).trans h
      rcases intersect ab cd (flip (hc a (by simp))) (flip (hd a (by simp)))
        (flip (he a (by simp))) (flip (hc b (by simp))) (flip (hd b (by simp)))
        (flip (he b (by simp))) with q | q
      · subst e
        exact noFour xx (hx zh) xb zb xz hc he
      · subst e
        exact noFour (gx yg) (hx zh) yb zb yz hd he
    have le := card_le_card (show (fiber {a,b}).biUnion (· \ {a,b}) ⊆ X \ {a,b} from
      biUnion_subset.mpr fun G g => sdiff_subset_sdiff
        (mem_powersetCard.mp (mem_filter.mp g).1).1 Subset.rfl)
    rw [card_biUnion disjoint, card_sdiff_of_subset bx, size, card_pair ab] at le
    have outside : ∀ G ∈ fiber {a,b}, (G \ {a,b}).card = 2 := fun G g => by
      obtain ⟨hg, fg⟩ := mem_filter.mp g
      rw [card_sdiff_of_subset (fg ▸ hb G hg), (mem_powersetCard.mp hg).2, card_pair ab]
    rw [sum_congr rfl outside, sum_const, smul_eq_mul] at le
    omega
  have maps (G) (g : G ∈ four) : base G ∈ two :=
    mem_powersetCard.mpr ⟨(hb G g).trans (mem_powersetCard.mp g).1, nbase G g⟩
  obtain ⟨B, b₂, large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
    (show two.card * 3 < four.card by simp [two, four, size, Nat.choose])
  exact (bound B b₂).not_gt large

import Mathlib

namespace OMA.S_hopkins_weiler_strict_avoidance

abbrev Position (α : Type*) [Fintype α] := Fin (Fintype.card α)
abbrev Word (α : Type*) [Fintype α] := Position α ≃ α

def Incomp {α : Type*} [PartialOrder α] (a b : α) : Prop := ¬ a ≤ b ∧ ¬ b ≤ a

section
variable {α : Type*} [PartialOrder α] [Fintype α]

/-- A hill with its top in the middle. -/
def A (w : Word α) (j k : Position α) : Prop :=
  j < k ∧ ∃ i < j, w i < w j ∧ w k < w j ∧ Incomp (w i) (w k)

/-- A hill with its top at the end. -/
def B (w : Word α) (j k : Position α) : Prop :=
  j < k ∧ ∃ i < j, w i < w k ∧ w j < w k ∧ Incomp (w i) (w j)

def AFree (w : Word α) : Prop := ∀ j k, ¬ A w j k
def BFree (w : Word α) : Prop := ∀ j k, ¬ B w j k

/-- The four-point induced poset in the first diagram. -/
def HasR1 (α : Type*) [PartialOrder α] : Prop :=
  ∃ c u x y : α, c < u ∧ u < y ∧ x < y ∧ Incomp c x ∧ Incomp u x

/-- The five-point induced poset in the second diagram. -/
def HasR2 (α : Type*) [PartialOrder α] : Prop :=
  ∃ u x c y v : α, u < y ∧ x < y ∧ x < v ∧ c < v ∧
    Incomp u x ∧ Incomp u c ∧ Incomp x c ∧ Incomp y v ∧ Incomp u v ∧ Incomp c y
end

open Relation

private theorem Incomp.symm {α : Type*} [PartialOrder α] {a b : α}
    (h : Incomp a b) : Incomp b a := ⟨h.2, h.1⟩

private theorem Incomp.ne {α : Type*} [PartialOrder α] {a b : α} (h : Incomp a b) : a ≠ b :=
  fun he => h.1 he.le

variable {α : Type*} [Fintype α]

private def exchange (w : Word α) (j k : Position α) : Word α :=
  (Equiv.swap j k).trans w

@[simp] private theorem exchange_left (w : Word α) (j k : Position α) :
    exchange w j k j = w k := by simp [exchange]

@[simp] private theorem exchange_right (w : Word α) (j k : Position α) :
    exchange w j k k = w j := by simp [exchange]

private theorem exchange_other (w : Word α) {j k i : Position α}
    (hj : i ≠ j) (hk : i ≠ k) : exchange w j k i = w i := by
  simp [exchange, Equiv.swap_apply_of_ne_of_ne hj hk]

@[simp] private theorem exchange_twice (w : Word α) (j k : Position α) :
    exchange (exchange w j k) j k = w := by
  ext i
  simp [exchange]

variable [PartialOrder α]

private def FirstB (w : Word α) (j k : Position α) : Prop :=
  B w j k ∧ ∀ p q, B w p q → k ≤ q ∧ (q = k → j ≤ p)

private def LastA (w : Word α) (j k : Position α) : Prop :=
  A w j k ∧ ∀ p q, A w p q → q ≤ k ∧ (q = k → p ≤ j)

private def Separated (w : Word α) : Prop :=
  ∀ p q j k, A w p q → B w j k → q ≤ k

private def Edge (w v : Word α) : Prop :=
  ∃ j k, Separated w ∧ FirstB w j k ∧ v = exchange w j k

private theorem least_pair {ι : Type*} [Fintype ι] [LinearOrder ι] {R : ι → ι → Prop}
    (h : ∃ p q, R p q) :
    ∃ j k, R j k ∧ ∀ p q, R p q → k ≤ q ∧ (q = k → j ≤ p) := by
  classical
  let ends := Finset.univ.filter fun q => ∃ p, R p q
  have he : ends.Nonempty := by
    obtain ⟨p,q,hpq⟩ := h
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hpq⟩⟩
  let k := ends.min' he
  have h k' : k' ∈ ends ↔ ∃ p, R p k' := by simp [ends]
  have hk := (h k).mp (ends.min'_mem he)
  let middles := Finset.univ.filter fun p => R p k
  have hm : middles.Nonempty := by simpa [middles, Finset.nonempty_iff_ne_empty] using hk
  let j := middles.min' hm
  refine ⟨j, k, (Finset.mem_filter.mp (middles.min'_mem hm)).2, ?_⟩
  intro p q hpq
  refine ⟨ends.min'_le q ((h q).mpr ⟨p, hpq⟩), ?_⟩
  rintro rfl
  exact middles.min'_le p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩)

private theorem first_exists {w : Word α} (h : ∃ j k, B w j k) :
    ∃ j k, FirstB w j k := least_pair h

private theorem last_exists {w : Word α} (h : ∃ j k, A w j k) :
    ∃ j k, LastA w j k :=
  least_pair (ι := OrderDual (Position α)) h

private theorem last_pair_unique {w : Word α} {j k j' k' : Position α}
    (h : LastA w j k) (h' : LastA w j' k') : j = j' ∧ k = k' := by
  have h1 := h.2 _ _ h'.1
  have h2 := h'.2 _ _ h.1
  have hk := le_antisymm h2.1 h1.1
  exact ⟨le_antisymm (h2.2 hk) (h1.2 hk.symm), hk⟩

private theorem exchange_A {w : Word α} {j k : Position α} (h : B w j k) :
    A (exchange w j k) j k := by
  rcases h with ⟨hjk, i, hi, hiy, hxy, hix⟩
  refine ⟨hjk, i, hi, ?_⟩
  simpa [exchange_other w hi.ne (hi.trans hjk).ne] using
    And.intro hiy (And.intro hxy hix)

private theorem exchange_B {w : Word α} {j k : Position α} (h : A w j k) :
    B (exchange w j k) j k := by
  rcases h with ⟨hjk, i, hi, hiy, hxy, hix⟩
  refine ⟨hjk, i, hi, ?_⟩
  simpa [exchange_other w hi.ne (hi.trans hjk).ne] using
    And.intro hiy (And.intro hxy hix)

private theorem forward_no_early {w : Word α} {j k : Position α} (h : FirstB w j k)
    {p q : Position α} (hb : B (exchange w j k) p q) : k ≤ q := by
  obtain ⟨hjk, i, hi, hui, hxy, hux⟩ := h.1
  obtain ⟨hpq, a, ha, haq, hpq', hap⟩ := hb
  by_contra! hq
  have impossible {p q} (he : B w p q) (hh : q < k) : False := (h.2 p q he).1.not_gt hh
  by_cases heq : q = j
  · subst q
    rw [exchange_left] at haq hpq'
    rw [exchange_other w (ha.trans hpq).ne (ha.trans (hpq.trans hjk)).ne] at haq hap
    rw [exchange_other w hpq.ne (hpq.trans hjk).ne] at hpq' hap
    have hb' : B w p k := ⟨hpq.trans hjk, a, ha, haq, hpq', hap⟩
    exact (h.2 p k hb').2 rfl |>.not_gt hpq
  · rw [exchange_other w heq hq.ne] at haq hpq'
    by_cases hpa : p = j
    · subst p
      rw [exchange_left] at hpq'
      exact impossible ⟨hpq, i, hi, hui.trans hpq', hxy.trans hpq', hux⟩ hq
    · by_cases haa : a = j
      · subst a
        rw [exchange_left] at haq
        exact impossible ⟨ha.trans hpq, i, hi,
          hui.trans haq, hxy.trans haq, hux⟩ hq
      · rw [exchange_other w haa (ha.trans (hpq.trans hq)).ne] at haq hap
        rw [exchange_other w hpa (hpq.trans hq).ne] at hpq' hap
        exact impossible ⟨hpq, a, ha, haq, hpq', hap⟩ hq

private theorem forward_no_late {w : Word α} {j k : Position α}
    (h : FirstB w j k) (hs : Separated w)
    {p q : Position α} (ha : A (exchange w j k) p q) : q ≤ k := by
  obtain ⟨hjk, i, hi, hui, hxy, hux⟩ := h.1
  obtain ⟨hpq, a, hap, hleft, hright, hinc⟩ := ha
  by_contra! hkq
  have noA {p : Position α} (h' : A w p q) : False := (hs p q j k h' h.1).not_gt hkq
  have noB {p q : Position α} (h' : B w p q) (hh : q < k) : False :=
    (h.2 p q h').1.not_gt hh
  rw [exchange_other w (hjk.trans hkq).ne' hkq.ne'] at hright hinc
  by_cases hpj : p = j
  · subst p
    rw [exchange_left, exchange_other w hap.ne (hap.trans hjk).ne] at hleft
    rw [exchange_left] at hright
    rw [exchange_other w hap.ne (hap.trans hjk).ne] at hinc
    exact noA ⟨hkq, a, hap.trans hjk, hleft, hright, hinc⟩
  · by_cases hpk : p = k
    · subst p
      rw [exchange_right] at hleft hright
      by_cases haj : a = j
      · subst a
        rw [exchange_left] at hleft
        exact hxy.not_gt hleft
      · rw [exchange_other w haj hap.ne] at hleft hinc
        exact noA ⟨hkq, a, hap, hleft.trans hxy, hright.trans hxy, hinc⟩
    · rw [exchange_other w hpj hpk] at hleft hright
      by_cases haj : a = j
      · subst a
        rw [exchange_left] at hleft hinc
        rcases lt_or_gt_of_ne hpk with hpk' | hpk'
        · exact noB ⟨hap, i, hi, hui.trans hleft, hxy.trans hleft, hux⟩ hpk'
        · exact noA ⟨hpq, k, hpk', hleft, hright, hinc⟩
      · by_cases hak : a = k
        · subst a
          rw [exchange_right] at hleft hinc
          exact noA ⟨hpq, j, hjk.trans hap, hleft, hright, hinc⟩
        · rw [exchange_other w haj hak] at hleft hinc
          exact noA ⟨hpq, a, hap, hleft, hright, hinc⟩

private theorem forward_last {w : Word α} {j k : Position α}
    (h : FirstB w j k) (hs : Separated w) : LastA (exchange w j k) j k := by
  refine ⟨exchange_A h.1, fun p q ha => ⟨forward_no_late h hs ha, ?_⟩⟩
  rintro rfl
  by_contra! hjp
  obtain ⟨hpk, a, hap, hleft, hright, hinc⟩ := ha
  rw [exchange_other w hjp.ne' hpk.ne, exchange_right] at hright
  by_cases haj : a = j
  · subst a
    rw [exchange_left, exchange_right] at hinc
    exact hinc.2 h.1.2.choose_spec.2.2.1.le
  · rw [exchange_other w haj (hap.trans hpk).ne, exchange_other w hjp.ne' hpk.ne] at hleft
    rw [exchange_other w haj (hap.trans hpk).ne, exchange_right] at hinc
    by_cases haj' : a < j
    · have hb : B w j p := ⟨hjp, a, haj', hleft, hright, hinc⟩
      exact (h.2 _ _ hb).1.not_gt hpk
    · have hja : j < a := lt_of_le_of_ne (le_of_not_gt haj') (Ne.symm haj)
      have hb : B w a p := ⟨hap, j, hja, hright, hleft, hinc.symm⟩
      exact (h.2 _ _ hb).1.not_gt hpk

private theorem edge_separated {w v : Word α} (h : Edge w v) : Separated v := by
  obtain ⟨j,k,hs,hb,rfl⟩ := h
  exact fun p q a b ha hB => (forward_no_late hb hs ha).trans (forward_no_early hb hB)

private theorem edge_last {w v : Word α} (h : Edge w v) :
    ∃ j k, LastA v j k ∧ w = exchange v j k := by
  obtain ⟨j,k,hs,hb,rfl⟩ := h
  exact ⟨j,k,forward_last hb hs, (exchange_twice ..).symm⟩

private theorem edge_incoming_unique {w w' v : Word α} (h : Edge w v) (h' : Edge w' v) :
    w = w' := by
  obtain ⟨j,k,ha,he⟩ := edge_last h
  obtain ⟨j',k',ha',he'⟩ := edge_last h'
  obtain ⟨rfl,rfl⟩ := last_pair_unique ha ha'
  exact he.trans he'.symm

private theorem level_upper {α : Type*} [PartialOrder α] {a b c y : α} (hn : ¬ HasR1 α)
    (hb : b < y) (hc : c < y) (hab : Incomp a b) (hac : a < c) : b < c := by
  have hcb : ¬ c ≤ b := fun h => hab.1 (hac.le.trans h)
  by_contra h
  have hbc : ¬ b ≤ c := fun h' => h (lt_of_le_of_ne h' (fun e => hcb e.ge))
  exact hn ⟨a, c, b, y, hac, hc, hb, hab, ⟨hcb,hbc⟩⟩

private theorem level_lower {α : Type*} [PartialOrder α] {a b c y : α} (hn : ¬ HasR1 α)
    (ha : a < y) (hb : b < y) (hab : Incomp a b) (hca : c < a) : c < b := by
  have hbc : ¬ b ≤ c := fun h => hab.2 (h.trans hca.le)
  by_contra h
  have hcb : ¬ c ≤ b := fun h' => h (lt_of_le_of_ne h' (fun e => hbc e.ge))
  exact hn ⟨c, a, b, y, hca, ha, hb, ⟨hcb,hbc⟩, hab⟩

private theorem level_incomp {α : Type*} [PartialOrder α] {a b x y : α} (hn : ¬ HasR1 α)
    (ha : a < y) (hb : b < y) (hx : x < y)
    (hax : Incomp a x) (hbx : Incomp b x) (hne : a ≠ b) : Incomp a b :=
  ⟨fun h => hn ⟨a,b,x,y,lt_of_le_of_ne h hne,hb,hx,hax,hbx⟩,
    fun h => hn ⟨b,a,x,y,lt_of_le_of_ne h hne.symm,ha,hx,hbx,hax⟩⟩

private theorem lt_or_gt_of_not_incomp {α : Type*} [PartialOrder α]
    {a b : α} (hne : a ≠ b) (h : ¬ Incomp a b) :
    a < b ∨ b < a := by
  by_cases he : a ≤ b
  · exact Or.inl (lt_of_le_of_ne he hne)
  · exact Or.inr (lt_of_le_of_ne (by_contra fun hb => h ⟨he,hb⟩) hne.symm)

private theorem reverse_no_early {w : Word α} {j k : Position α} (h : LastA w j k)
    (hs : Separated w) {p q : Position α} (hb : B (exchange w j k) p q) : k ≤ q := by
  obtain ⟨hjk, i, hi, hiy, hxy, hix⟩ := h.1
  obtain ⟨hpq, a, ha, haq, hpq', hap⟩ := hb
  by_contra! hq
  have noB {p q : Position α} (h' : B w p q) (hh : q < k) : False :=
    (hs j k p q h.1 h').not_gt hh
  by_cases heq : q = j
  · subst q
    rw [exchange_left] at haq hpq'
    rw [exchange_other w (ha.trans hpq).ne (ha.trans (hpq.trans hjk)).ne] at haq hap
    rw [exchange_other w hpq.ne (hpq.trans hjk).ne] at hpq' hap
    exact noB ⟨hpq, a, ha, haq.trans hxy, hpq'.trans hxy, hap⟩ hjk
  · rw [exchange_other w heq hq.ne] at haq hpq'
    by_cases hpj : p = j
    · subst p
      rw [exchange_left, exchange_other w ha.ne (ha.trans hjk).ne] at hap
      rw [exchange_left] at hpq'
      rw [exchange_other w ha.ne (ha.trans hjk).ne] at haq
      have ha' : A w q k := ⟨hq, a, ha.trans hpq, haq, hpq', hap⟩
      exact (h.2 q k ha').2 rfl |>.not_gt hpq
    · by_cases haj : a = j
      · subst a
        rw [exchange_left, exchange_other w ha.ne' (hpq.trans hq).ne] at hap
        rw [exchange_left] at haq
        rw [exchange_other w ha.ne' (hpq.trans hq).ne] at hpq'
        have ha' : A w q k := ⟨hq, p, hpq, hpq', haq, hap.symm⟩
        exact (h.2 q k ha').2 rfl |>.not_gt (ha.trans hpq)
      · rw [exchange_other w haj (ha.trans (hpq.trans hq)).ne] at haq hap
        rw [exchange_other w hpj (hpq.trans hq).ne] at hpq' hap
        exact noB ⟨hpq, a, ha, haq, hpq', hap⟩ hq

private theorem reverse_first {w : Word α} {j k : Position α} (h : LastA w j k)
    (hs : Separated w) : FirstB (exchange w j k) j k := by
  refine ⟨exchange_B h.1, fun p q hb => ⟨reverse_no_early h hs hb, ?_⟩⟩
  intro he
  subst q
  by_contra! hpj
  obtain ⟨_, a, ha, haq, hpq, hap⟩ := hb
  have hjk := h.1.1
  rw [exchange_other w (ha.trans hpj).ne (ha.trans (hpj.trans hjk)).ne, exchange_right] at haq
  rw [exchange_other w hpj.ne (hpj.trans hjk).ne, exchange_right] at hpq
  rw [exchange_other w (ha.trans hpj).ne (ha.trans (hpj.trans hjk)).ne,
    exchange_other w hpj.ne (hpj.trans hjk).ne] at hap
  have hb' : B w p j := ⟨hpj,a,ha,haq,hpq,hap⟩
  exact (hs j k p j h.1 hb').not_gt hjk

private theorem reverse_late_forbidden {w : Word α} {j k : Position α}
    (hn : ¬ HasR1 α) (hm : ¬ HasR2 α) (h : LastA w j k)
    {p q : Position α} (ha : A (exchange w j k) p q) : q ≤ k := by
  obtain ⟨hjk, i, hi, hui, hxy, hux⟩ := h.1
  obtain ⟨hpq, a, hap, hleft, hright, hinc⟩ := ha
  by_contra! hkq
  have noA {p : Position α} (h' : A w p q) : False := (h.2 p q h').1.not_gt hkq
  have noMiddle {p : Position α} (h' : A w p k) (hh : j < p) : False :=
    (h.2 p k h').2 rfl |>.not_gt hh
  have hiq := hi.trans (hjk.trans hkq)
  have hic : w i ≠ w q := fun he => hiq.ne (w.injective he)
  rw [exchange_other w (hjk.trans hkq).ne' hkq.ne'] at hright hinc
  by_cases hpj : p = j
  · subst p
    rw [exchange_left, exchange_other w hap.ne (hap.trans hjk).ne] at hleft
    rw [exchange_left] at hright
    rw [exchange_other w hap.ne (hap.trans hjk).ne] at hinc
    exact noA ⟨hjk.trans hkq, a, hap, hleft.trans hxy, hright.trans hxy, hinc⟩
  · by_cases hpk : p = k
    · subst p
      rw [exchange_right] at hleft hright
      by_cases haj : a = j
      · subst a
        rw [exchange_left] at hinc
        exact noA ⟨hjk.trans hkq, i, hi, hui, hright,
          level_incomp hn hui hright hxy hux hinc.symm hic⟩
      · rw [exchange_other w haj hap.ne] at hleft hinc
        rcases lt_or_gt_of_ne haj with haj' | hja
        · exact noA ⟨hjk.trans hkq, a, haj', hleft, hright, hinc⟩
        · have hcomp : ¬ Incomp (w i) (w q) := fun he =>
            noA ⟨hjk.trans hkq, i, hi, hui, hright, he⟩
          rcases lt_or_gt_of_not_incomp hic hcomp with huc | hcu
          · have hxc := level_upper hn hxy hright hux huc
            have hua := level_lower hn hright hleft hinc.symm huc
            have hxa := level_lower hn hright hleft hinc.symm hxc
            exact noMiddle ⟨hap,i,hi.trans hja,hua,hxa,hux⟩ hja
          · have hcx := level_lower hn hui hxy hux hcu
            have hax := level_upper hn hleft hxy hinc.symm hcx
            exact noA ⟨hkq,a,hap,hax,hcx,hinc⟩
    · rw [exchange_other w hpj hpk] at hleft hright
      by_cases haj : a = j
      · subst a
        rw [exchange_left] at hleft hinc
        rcases lt_or_gt_of_ne hpk with hpk' | hkp
        · have huv : ¬ w i < w p := fun hv =>
            noMiddle ⟨hpk', i, hi.trans hap, hv, hleft, hux⟩ hap
          have hyv : Incomp (w j) (w p) := ⟨fun hle => huv (hui.trans_le hle),
            fun hle => huv (level_upper hn hui (lt_of_le_of_ne hle
              (fun he => hpj (w.injective he))) hux.symm hleft)⟩
          have hcy : Incomp (w q) (w j) := ⟨fun hle => by
            have hlt := lt_of_le_of_ne hle (fun he => (hjk.trans hkq).ne' (w.injective he))
            exact noA ⟨hjk.trans hkq, i, hi, hui, hlt,
              level_incomp hn hui hlt hxy hux hinc.symm hic⟩,
            fun hle => hyv.1 (hle.trans hright.le)⟩
          have huc : Incomp (w i) (w q) :=
            ⟨fun hle => huv (hle.trans_lt hright), fun hle => hcy.1 (hle.trans hui.le)⟩
          have huv' : Incomp (w i) (w p) := ⟨fun hle => huv
            (lt_of_le_of_ne hle (fun he => (hi.trans hap).ne (w.injective he))),
            fun hle => hyv.2 (hle.trans hui.le)⟩
          exact hm ⟨w i,w k,w q,w j,w p,hui,hxy,hleft,hright,hux,huc,hinc,hyv,huv',hcy⟩
        · exact noA ⟨hpq,k,hkp,hleft,hright,hinc⟩
      · by_cases hak : a = k
        · subst a
          rw [exchange_right] at hleft hinc
          exact noA ⟨hpq,j,hjk.trans hap,hleft,hright,hinc⟩
        · rw [exchange_other w haj hak] at hleft hinc
          exact noA ⟨hpq,a,hap,hleft,hright,hinc⟩

private theorem inverse_step {v : Word α} (hn : ¬ HasR1 α) (hm : ¬ HasR2 α)
    (hs : Separated v) {j k : Position α} (ha : LastA v j k) :
    Edge (exchange v j k) v := by
  have hb := reverse_first ha hs
  refine ⟨j,k,?_,hb,(exchange_twice ..).symm⟩
  exact fun p q a b hA hB => (reverse_late_forbidden hn hm ha hA).trans (hb.2 a b hB).1

private noncomputable def rank (a : α) : ℕ := by
  classical
  exact (Finset.univ.filter fun b => b < a).card

private theorem rank_strict : StrictMono (rank : α → ℕ) := by
  classical
  intro a b hab
  unfold rank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hab⟩, ?_⟩
  intro he
  have h : a ∈ Finset.univ.filter fun x => x < b := by simp [hab]
  exact (Finset.mem_filter.mp (he.symm ▸ h)).2.false

private noncomputable def potential (w : Word α) : ℕ := ∑ p, p.val * rank (w p)

private theorem potential_decreases {w : Word α} {j k : Position α}
    (hjk : j < k) (hxy : w j < w k) : potential (exchange w j k) < potential w := by
  classical
  let rest : Finset (Position α) := (Finset.univ.erase j).erase k
  have hj : j ∈ (Finset.univ : Finset (Position α)) := Finset.mem_univ _
  have hk : k ∈ (Finset.univ : Finset (Position α)).erase j := by simp [hjk.ne']
  have hs (v : Word α) : potential v =
      (∑ p ∈ rest, p.val * rank (v p)) + k.val * rank (v k) + j.val * rank (v j) := by
    rw [potential, ← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hk]
  have he : (∑ p ∈ rest, p.val * rank (exchange w j k p)) = ∑ p ∈ rest, p.val * rank (w p) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hm := Finset.mem_erase.mp hp
    rw [exchange_other w (Finset.mem_erase.mp hm.2).1 hm.1]
  rw [hs, hs w, he, exchange_left, exchange_right]
  have h1 : j.val < k.val := hjk
  have h2 := rank_strict hxy
  nlinarith [Nat.mul_pos (Nat.sub_pos_of_lt h1) (Nat.sub_pos_of_lt h2),
    Nat.sub_add_cancel h1.le, Nat.sub_add_cancel h2.le]

private theorem edge_decreases {w v : Word α} (h : Edge w v) : potential v < potential w := by
  obtain ⟨j,k,hs,hb,rfl⟩ := h
  obtain ⟨hjk,i,hi,hiy,hxy,hix⟩ := hb.1
  exact potential_decreases hjk hxy

private theorem reaches_terminal {β : Type*} {R : β → β → Prop} (m : β → ℕ)
    (hd : ∀ a b, R a b → m b < m a) (a : β) :
    ∃ b, ReflTransGen R a b ∧ ∀ c, ¬ R b c := by
  induction a using (measure m).wf.induction with
  | h a ih =>
    by_cases hx : ∃ b, R a b
    · obtain ⟨b,hab⟩ := hx
      obtain ⟨c,hbc,hc⟩ := ih b (hd a b hab)
      exact ⟨c,hbc.head hab,hc⟩
    · exact ⟨a,.refl,fun c hc => hx ⟨c,hc⟩⟩

private theorem terminal_unique {β : Type*} {R : β → β → Prop}
    (hd : ∀ {a b c}, R a b → R a c → b = c) {a b c : β}
    (hab : ReflTransGen R a b) (hac : ReflTransGen R a c)
    (hb : ∀ x, ¬ R b x) (hc : ∀ x, ¬ R c x) : b = c := by
  induction hab using ReflTransGen.head_induction_on generalizing c with
  | refl =>
    rcases hac.cases_head with he | ⟨x,hx,_⟩
    · exact he
    · exact (hb x hx).elim
  | head hfirst htail ih =>
    rcases hac.cases_head with rfl | ⟨x,hx,hxc⟩
    · exact (hc _ hfirst).elim
    · cases hd hfirst hx
      exact ih hxc hc

private theorem no_incoming {w : Word α} (h : AFree w) (v : Word α) : ¬ Edge v w := by
  intro he
  obtain ⟨j,k,ha,_⟩ := edge_last he
  exact h j k ha.1

private theorem no_outgoing {w : Word α} (h : BFree w) (v : Word α) : ¬ Edge w v := by
  rintro ⟨j,k,_,hb,_⟩
  exact h j k hb.1

private theorem sep_forward {w v : Word α} (h : ReflTransGen Edge w v)
    (hw : Separated w) : Separated v := by
  rcases h.cases_tail with rfl | ⟨u,_,huv⟩
  · exact hw
  · exact edge_separated huv

private theorem sep_backward {w v : Word α} (h : ReflTransGen Edge w v)
    (hv : Separated v) : Separated w := by
  rcases h.cases_head with rfl | ⟨u,⟨j,k,hs,_,_⟩,_⟩
  · exact hv
  · exact hs

private theorem terminal_from_AFree (a : {w : Word α // AFree w}) :
    ∃ b : {w : Word α // BFree w}, ReflTransGen Edge a.val b.val := by
  obtain ⟨b,hab,hb⟩ := reaches_terminal potential (fun _ _ h => edge_decreases h) a.val
  have hs := sep_forward hab (fun p q _ _ hA _ => (a.property p q hA).elim)
  have hf : BFree b := by
    intro j k h
    obtain ⟨p,q,he⟩ := first_exists ⟨j,k,h⟩
    exact hb _ ⟨p,q,hs,he,rfl⟩
  exact ⟨⟨b,hf⟩,hab⟩

private noncomputable def avoidMap (a : {w : Word α // AFree w}) : {w : Word α // BFree w} :=
  (terminal_from_AFree a).choose

private theorem avoidMap_path (a : {w : Word α // AFree w}) :
    ReflTransGen Edge a.val (avoidMap a).val := (terminal_from_AFree a).choose_spec

private theorem avoidMap_injective :
    Function.Injective (avoidMap (α := α)) := by
  intro a b h
  have ha := (avoidMap_path a).swap
  rw [h] at ha
  have hb := (avoidMap_path b).swap
  exact Subtype.ext (terminal_unique edge_incoming_unique ha hb
    (no_incoming a.property) (no_incoming b.property))

private theorem avoidMap_surjective (hn : ¬ HasR1 α) (hm : ¬ HasR2 α) :
    Function.Surjective (avoidMap (α := α)) := by
  classical
  intro b
  let high := Finset.univ.sup (potential (α := α))
  have hh (w : Word α) : potential w ≤ high := Finset.le_sup (Finset.mem_univ w)
  have hd (v w : Word α) (he : Edge w v) : high - potential w < high - potential v := by
    have h := edge_decreases he
    have hw := hh w
    omega
  obtain ⟨a,hba,ha⟩ := reaches_terminal (fun w => high - potential w) hd b.val
  have hab := hba.swap
  have hs := sep_backward hab (fun _ _ j k _ hB => (b.property j k hB).elim)
  have hf : AFree a := by
    intro j k h
    obtain ⟨p,q,he⟩ := last_exists ⟨j,k,h⟩
    exact ha _ (inverse_step hn hm hs he)
  refine ⟨⟨a,hf⟩, Subtype.ext ?_⟩
  exact terminal_unique (fun h h' => by
    rcases h with ⟨j,k,_,hb,rfl⟩
    rcases h' with ⟨j',k',_,hb',rfl⟩
    have h1 := hb.2 _ _ hb'.1
    have h2 := hb'.2 _ _ hb.1
    have hk := le_antisymm h1.1 h2.1
    have hj := le_antisymm (h1.2 hk.symm) (h2.2 hk)
    rw [hj,hk]) (avoidMap_path ⟨a,hf⟩) hab
    (no_outgoing (avoidMap ⟨a,hf⟩).property) (no_outgoing b.property)

private theorem missing_from_image {v : Word α} {j k p q : Position α}
    (ha : LastA v j k) (hl : k < q) (hA : A (exchange v j k) p q)
    (hv : BFree v) : ¬ Function.Surjective (avoidMap (α := α)) := by
  intro hs
  obtain ⟨a,he⟩ := hs ⟨v,hv⟩
  have hp := avoidMap_path a
  rw [he] at hp
  change ReflTransGen Edge a.val v at hp
  rcases hp.cases_tail with heq | ⟨u,_,hu⟩
  · exact a.property j k (heq ▸ ha.1)
  · obtain ⟨j',k',huS,hb,heq⟩ := hu
    have ha' : LastA v j' k' := heq.symm ▸ forward_last hb huS
    obtain ⟨hj,hk⟩ := last_pair_unique ha ha'
    subst j'
    subst k'
    have hu' : exchange v j k = u := by rw [heq, exchange_twice]
    exact (huS p q j k (hu' ▸ hA) hb.1).not_gt hl

/-- Sort by the prescribed block, breaking ties by decreasing size of strict lower ideal. -/
private theorem ordered_word (layer : α → ℕ) (u : α)
    (h : ∀ a b : α, a ≠ u → b ≠ u → a < b → layer b ≤ layer a) :
    ∃ w : Word α,
      (∀ a b : α, layer a < layer b → w.symm a < w.symm b) ∧
      (∀ a b : α, a ≠ u → b ≠ u → a < b → w.symm b < w.symm a) := by
  classical
  let key (a : α) : Lex (ℕ × ℕᵒᵈ) := toLex (layer a, OrderDual.toDual (rank a))
  let e : Word α := (Fintype.equivFin α).symm
  let w : Word α := (Tuple.sort (key ∘ e)).trans e
  have hs : Monotone (key ∘ w) := Tuple.monotone_sort (key ∘ e)
  have before (a b : α) (hab : key a < key b) : w.symm a < w.symm b := by
    by_contra! he
    have hn := hs he
    simp [hab.not_ge] at hn
  refine ⟨w, fun a b hab => before a b (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hab)), ?_⟩
  intro a b ha hb hab
  apply before b a
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases (h a b ha hb hab).lt_or_eq with hl | he
  · exact Or.inl hl
  · exact Or.inr ⟨he, rank_strict hab⟩

private def PivotRises (w : Word α) (u : α) : Prop :=
  ∀ i j, i < j → w i < w j → w i = u

private theorem rises_at_pivot {w : Word α} {u : α}
    (h : ∀ a b : α, a ≠ u → b ≠ u → a < b → w.symm b < w.symm a)
    (hu : ∀ a, a < u → w.symm u < w.symm a) : PivotRises w u := by
  intro i j hij hlt
  by_contra he
  have hh : w.symm (w j) < w.symm (w i) := by
    by_cases hej : w j = u
    · rw [hej]
      exact hu (w i) (hej ▸ hlt)
    · exact h (w i) (w j) he hej hlt
  simp only [Equiv.symm_apply_apply] at hh
  exact hij.not_gt hh

private theorem pivot_BFree {w : Word α} {u : α} (h : PivotRises w u) : BFree w := by
  rintro j k ⟨hjk,i,hi,hiy,hjy,_⟩
  exact hi.ne (w.injective ((h i k (hi.trans hjk) hiy).trans (h j k hjk hjy).symm))

private theorem pivot_A_top {w : Word α} {u : α} {j k : Position α}
    (h : PivotRises w u) (ha : A w j k) : w.symm u < j ∧ u < w j ∧ Incomp u (w k) := by
  obtain ⟨_,i,hi,hiy,_,hix⟩ := ha
  have he := h i j hi hiy
  rw [← he, Equiv.symm_apply_apply]
  exact ⟨hi,hiy,hix⟩

private theorem A_at_values {w : Word α} {u x y : α}
    (hu : w.symm u < w.symm y) (hx : w.symm y < w.symm x)
    (huy : u < y) (hxy : x < y) (hux : Incomp u x) :
    A w (w.symm y) (w.symm x) := by
  exact ⟨hx,w.symm u,hu,by simpa,by simpa,by simpa⟩

private theorem last_at {w : Word α} {j k : Position α} (h : A w j k)
    (hl : ∀ p q, A w p q → q ≤ k) : ∃ p, LastA w p k := by
  obtain ⟨p,q,ha⟩ := last_exists ⟨j,k,h⟩
  have he := le_antisymm (hl p q ha.1) (ha.2 _ _ h).1
  exact ⟨p,he ▸ ha⟩

private theorem missing_R1 (hr : HasR1 α) : ¬ Function.Surjective (avoidMap (α := α)) := by
  classical
  obtain ⟨c,u,x₀,y,hcu,huy,hx₀y,hcx₀,hux₀⟩ := hr
  have hex : ∃ d, ∃ x, x ≤ x₀ ∧ Incomp u x ∧ rank x = d :=
    ⟨rank x₀,x₀,le_rfl,hux₀,rfl⟩
  obtain ⟨x,hxx₀,hux,hmin⟩ := Nat.find_spec hex
  have hxy := hxx₀.trans_lt hx₀y
  have hcx : Incomp c x := ⟨fun h => hcx₀.1 (h.trans hxx₀), fun h => hux.2 (h.trans hcu.le)⟩
  have below {a : α} (ha : a < x) : a < u := by
    by_cases hau : a ≤ u
    · exact lt_of_le_of_ne hau (fun he => hux.1 (he ▸ ha.le))
    · have hua : ¬ u ≤ a := fun h => hux.1 (h.trans ha.le)
      have he := Nat.find_min' hex ⟨a,ha.le.trans hxx₀,⟨hua,hau⟩,rfl⟩
      have hl := rank_strict ha
      rw [hmin] at hl
      exact (he.not_gt hl).elim
  let D (a : α) := a < x ∨ a ≤ c
  have low {a : α} (ha : D a) : a < u := ha.elim below (fun h => h.trans_lt hcu)
  let layer (a : α) : ℕ := if a = u then 0 else if D a then 3 else if a = x then 2 else 1
  have lu : layer u = 0 := by simp [layer]
  have lx : layer x = 2 := by simp [layer, D, hux.ne.symm, hcx.2]
  have lc : layer c = 3 := by simp [layer,D,hcu.ne]
  have ly : layer y = 1 := by simp [layer,D,huy.ne',hxy.ne',hxy.not_gt,(hcu.trans huy).not_ge]
  have horder (a b : α) (ha : a ≠ u) (hb : b ≠ u) (hab : a < b) : layer b ≤ layer a := by
    have hclosed : D b → D a := fun h =>
      h.elim (fun h' => Or.inl (hab.trans h')) (fun h' => Or.inr (hab.le.trans h'))
    by_cases hd : D b
    · simp [layer,ha,hb,hd,hclosed hd]
    · by_cases he : b = x
      · subst b
        simp [lx,layer,ha,show D a from Or.inl hab]
      · simp only [layer,ha,hb,hd,he,if_false]
        split_ifs <;> omega
  obtain ⟨w,hbefore,hdesc⟩ := ordered_word layer u horder
  have hrise : PivotRises w u := rises_at_pivot hdesc (fun a ha => by
    apply hbefore
    rw [lu]
    simp [layer,ha.ne]
    split_ifs <;> omega)
  have hA := A_at_values (w := w)
    (hbefore u y (by rw [lu,ly]; omega)) (hbefore y x (by rw [ly,lx]; omega)) huy hxy hux
  have hlast (p q : Position α) (ha : A w p q) : q ≤ w.symm x := by
    by_contra! hq
    have hD : D (w q) := by
      by_contra hd
      have hne : w q ≠ x := fun he => hq.ne' (w.eq_symm_apply.mpr he)
      have hl : layer (w q) < layer x := by
        rw [lx]
        simp only [layer,hd,hne,if_false]
        split_ifs <;> omega
      have hh := hbefore (w q) x hl
      rw [Equiv.symm_apply_apply] at hh
      exact hq.not_gt hh
    exact (pivot_A_top hrise ha).2.2.2 (low hD).le
  obtain ⟨j,hj⟩ := last_at hA hlast
  have hxc : w.symm x < w.symm c := hbefore x c (by rw [lx,lc]; omega)
  apply missing_from_image hj hxc (hv := pivot_BFree hrise)
  refine ⟨hxc,j,hj.1.1,?_⟩
  rw [exchange_left, exchange_right,
    exchange_other w (hj.1.1.trans hxc).ne' hxc.ne', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨by simpa using hj.1.2.choose_spec.2.2.1,
    hcu.trans (pivot_A_top hrise hj.1).2.1, hcx.symm⟩

private theorem missing_R2 (hn : ¬ HasR1 α) (hr : HasR2 α) :
    ¬ Function.Surjective (avoidMap (α := α)) := by
  classical
  obtain ⟨u,x,c,y,v,huy,hxy,hxv,hcv,hux,huc,hxc,hyv,huv,hcy⟩ := hr
  let D (a : α) := a < x ∨ a ≤ c
  have Dv {a : α} (h : D a) : a ≤ v :=
    h.elim (fun ha => (ha.trans hxv).le) (fun ha => ha.trans hcv.le)
  have hDlow {a : α} (ha : D a) (hay : a < y) : a < u := by
    rcases ha with hax | hac
    · exact level_lower hn hxy huy hux.symm hax
    · have hac' := lt_of_le_of_ne hac (fun h => hcy.1 (h ▸ hay.le))
      exact level_lower hn hxy huy hux.symm (level_lower hn hcv hxv hxc.symm hac')
  let layer (a : α) : ℕ :=
    if a = u then 1 else if D a then 5 else if a = x then 4
    else if a ≤ v then 3 else if a ≤ y then 2 else 0
  have lu : layer u = 1 := by simp [layer]
  have lx : layer x = 4 := by simp [layer,D,hux.ne.symm,hxc.1]
  have lc : layer c = 5 := by simp [layer,D,huc.ne.symm]
  have ly : layer y = 2 := by simp [layer,D,huy.ne',hxy.ne',hxy.not_gt,
    fun hyc : y ≤ c => hcy.2 hyc,hyv.1]
  have lv : layer v = 3 := by simp [layer,D,huv.ne.symm,hxv.ne',hxv.not_gt,hcv.not_ge]
  have horder (a b : α) (ha : a ≠ u) (hb : b ≠ u) (hab : a < b) : layer b ≤ layer a := by
    have hclosed : D b → D a := fun h =>
      h.elim (fun h' => Or.inl (hab.trans h')) (fun h' => Or.inr (hab.le.trans h'))
    by_cases hd : D b
    · simp [layer,ha,hb,hd,hclosed hd]
    · by_cases hbx : b = x
      · subst b
        simp [lx,layer,ha,show D a from Or.inl hab]
      · by_cases hbv : b ≤ v
        · simp only [layer,ha,hb,hd,hbx,hbv,hab.le.trans hbv,if_true,if_false]
          split_ifs <;> omega
        · by_cases hby : b ≤ y
          · simp only [layer,ha,hb,hd,hbx,hbv,hby,hab.le.trans hby,if_true,if_false]
            split_ifs <;> omega
          · simp [layer,hb,hd,hbx,hbv,hby]
  obtain ⟨w,hbefore,hdesc⟩ := ordered_word layer u horder
  have hrise : PivotRises w u := rises_at_pivot hdesc (fun a ha => by
    apply hbefore
    rw [lu]
    have hay := (ha.trans huy).le
    simp only [layer,ha.ne,hay,if_true,if_false]
    split_ifs <;> omega)
  have hu_y := hbefore u y (by rw [lu,ly]; omega)
  have hy_x := hbefore y x (by rw [ly,lx]; omega)
  have hv_x := hbefore v x (by rw [lv,lx]; omega)
  have hx_c := hbefore x c (by rw [lx,lc]; omega)
  have hA := A_at_values (w := w) hu_y hy_x huy hxy hux
  have top_layer {p q : Position α} (ha : A w p q) : layer (w p) = 2 ∧ w p ≤ y := by
    obtain ⟨hup,huP,_⟩ := pivot_A_top hrise ha
    have hpv : ¬ w p ≤ v := fun h => huv.1 (huP.le.trans h)
    have hpx : w p ≠ x := fun h => hux.1 (h ▸ huP.le)
    have hpd : ¬ D (w p) := fun h => hpv (Dv h)
    have hpy : w p ≤ y := by
      by_contra he
      have hl : layer (w p) < layer u := by
        simp [layer,huP.ne',hpx,hpd,hpv,he,lu]
      have hp := hbefore (w p) u hl
      rw [Equiv.symm_apply_apply] at hp
      exact hup.not_gt hp
    exact ⟨by simp [layer,huP.ne',hpx,hpd,hpv,hpy],hpy⟩
  have hlast (p q : Position α) (ha : A w p q) : q ≤ w.symm x := by
    by_contra! hq
    have hD : D (w q) := by
      by_contra hd
      have hne : w q ≠ x := fun he => hq.ne' (w.eq_symm_apply.mpr he)
      have hl : layer (w q) < layer x := by
        rw [lx]
        simp only [layer,hd,hne,if_false]
        split_ifs <;> omega
      have hh := hbefore (w q) x hl
      rw [Equiv.symm_apply_apply] at hh
      exact hq.not_gt hh
    have hqy := ha.2.choose_spec.2.2.1.trans_le (top_layer ha).2
    exact (pivot_A_top hrise ha).2.2.2 (hDlow hD hqy).le
  obtain ⟨j,hj⟩ := last_at hA hlast
  have hj_v : j < w.symm v := by
    have h := hbefore (w j) v (by rw [(top_layer hj.1).1,lv]; omega)
    simpa using h
  apply missing_from_image hj hx_c (hv := pivot_BFree hrise)
  refine ⟨hv_x.trans hx_c,j,hj_v,?_⟩
  rw [exchange_left, exchange_other w hj_v.ne' hv_x.ne,
    exchange_other w (hj_v.trans (hv_x.trans hx_c)).ne' hx_c.ne']
  simpa using And.intro hxv (And.intro hcv hxc)

theorem solved : ∀ (P : Type) [PartialOrder P] [Fintype P],
    Nat.card {w : Word P // AFree w} < Nat.card {w : Word P // BFree w} ↔
      HasR1 P ∨ HasR2 P := by
  intro P _ _
  classical
  constructor
  · intro h
    by_contra hn
    have hf : Function.Bijective (avoidMap (α := P)) := ⟨avoidMap_injective,
      avoidMap_surjective (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e))⟩
    exact h.ne (Nat.card_eq_of_bijective _ hf)
  · intro h
    have hm : ¬ Function.Surjective (avoidMap (α := P)) := by
      by_cases h1 : HasR1 P
      · exact missing_R1 h1
      · exact missing_R2 h1 (h.resolve_left h1)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_not_surjective _ avoidMap_injective hm

end OMA.S_hopkins_weiler_strict_avoidance

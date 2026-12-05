import OMAStatements.S_mo_509617
import Mathlib

/-!
A three-dimensional square pyramid refutes the proposed triangulation theorem.
The positive time axis forces an incident tetrahedron at the apex. Its three
other vertex rays must meet four disjoint corner regions of a horizontal slice.
-/

namespace SpacelikePyramid

open Set Filter OMA.S_mo_509617
open scoped BigOperators RealInnerProductSpace Pointwise

noncomputable section

private abbrev Point := Space 2

private def point (t x y : ℝ) : Point := WithLp.toLp 2 ![t, x, y]

@[simp] private lemma point_time (t x y : ℝ) : point t x y 0 = t := rfl
@[simp] private lemma point_x (t x y : ℝ) : point t x y 1 = x := rfl
@[simp] private lemma point_y (t x y : ℝ) : point t x y 2 = y := rfl

private def size : ℝ := 6 / 5

private def slack (i : Fin 5) (z : Point) : ℝ :=
  ![1 - z 0, size * z 0 - z 1, size * z 0 + z 1,
    size * z 0 - z 2, size * z 0 + z 2] i

private def pyramid : Set Point := { z | ∀ i : Fin 5, 0 ≤ slack i z }

private lemma membership {z : Point} : z ∈ pyramid ↔
    0 ≤ z 0 ∧ z 0 ≤ 1 ∧ |z 1| ≤ size * z 0 ∧ |z 2| ≤ size * z 0 := by
  constructor
  · intro h
    unfold size
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp [slack, size] at h0 h1 h2 h3 h4
    exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith [h2], by linarith [h1]⟩,
      abs_le.mpr ⟨by linarith [h4], by linarith [h3]⟩⟩
  · rintro ⟨ht, ht', hx, hy⟩ i
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
    fin_cases i <;> simp [slack] <;> linarith

private lemma zero_mem : (0 : Point) ∈ pyramid := by
  rw [membership]
  simp

private lemma point_zero_of_time_zero {z : Point} (h : z ∈ pyramid) (h0 : z 0 = 0) : z = 0 := by
  obtain ⟨_, _, hx, hy⟩ := membership.mp h
  ext i
  fin_cases i <;> simp_all

private lemma slack_combo (i : Fin 5) (a b : ℝ) (hab : a + b = 1) (p q : Point) :
    slack i (a • p + b • q) = a * slack i p + b * slack i q := by
  fin_cases i <;> simp [slack, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith [hab]

private lemma pyramid_convex : Convex ℝ pyramid := by
  intro p hp q hq a b ha hb hab i
  rw [slack_combo i a b hab]
  exact add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i))

private def vertex (i : Fin 5) : Point :=
  ![0, point 1 size size, point 1 size (-size), point 1 (-size) size,
    point 1 (-size) (-size)] i

private lemma vertex_mem (i : Fin 5) : vertex i ∈ pyramid := by
  rw [membership]
  fin_cases i <;> norm_num [vertex, size]

private lemma pyramid_hull : pyramid = convexHull ℝ (Set.range vertex) := by
  apply Set.Subset.antisymm _ (convexHull_min (by rintro _ ⟨i, rfl⟩; exact vertex_mem i) pyramid_convex)
  intro z hz
  obtain ⟨ht, ht', hx, hy⟩ := membership.mp hz
  by_cases h0 : z 0 = 0
  · rw [point_zero_of_time_zero hz h0]
    exact subset_convexHull ℝ _ ⟨0, rfl⟩
  have hp : 0 < size * z 0 := mul_pos (by norm_num [size]) (lt_of_le_of_ne ht (Ne.symm h0))
  let a := (z 1 + size * z 0) / (2 * (size * z 0))
  let b := (z 2 + size * z 0) / (2 * (size * z 0))
  have hd : 0 < 2 * (size * z 0) := by positivity
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  have ha₀ : 0 ≤ a := div_nonneg (by linarith) hd.le
  have ha₁ : a ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hb₀ : 0 ≤ b := div_nonneg (by linarith) hd.le
  have hb₁ : b ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hax : a * (2 * (size * z 0)) = z 1 + size * z 0 := div_mul_cancel₀ _ hd.ne'
  have hby : b * (2 * (size * z 0)) = z 2 + size * z 0 := div_mul_cancel₀ _ hd.ne'
  let w : Fin 5 → ℝ := ![1 - z 0, z 0 * a * b, z 0 * a * (1-b),
    z 0 * (1-a) * b, z 0 * (1-a) * (1-b)]
  have hw₀ (i : Fin 5) : 0 ≤ w i := by
    have hsa := sub_nonneg.mpr ha₁
    have hsb := sub_nonneg.mpr hb₁
    fin_cases i <;> simp [w] <;> first | positivity | linarith
  have hw₁ : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]; ring
  have hm := (convex_convexHull ℝ (Set.range vertex)).sum_mem
    (t := Finset.univ) (w := w) (z := vertex) (fun i _ => hw₀ i) hw₁
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hs : (∑ i, w i • vertex i) = z := by
    ext i
    fin_cases i <;> simp [w, vertex, Fin.sum_univ_succ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · ring
    · nlinarith only [hax]
    · nlinarith only [hby]
  exact hs ▸ hm

private lemma pyramid_polytope : IsFinitePolytope pyramid := by
  classical
  refine ⟨Finset.univ.image vertex, ?_⟩
  simp [pyramid_hull]

private lemma spatial_value (z : Point) : spatialNorm z = Real.sqrt (z 1 ^ 2 + z 2 ^ 2) := by
  simp [spatialNorm, Fin.sum_univ_succ]

private lemma coord_abs_le_spatial_left (z : Point) : |z 1| ≤ spatialNorm z := by
  rw [spatial_value, ← Real.sqrt_sq_eq_abs (z 1)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z 2)])

private lemma coord_abs_le_spatial_right (z : Point) : |z 2| ≤ spatialNorm z := by
  rw [spatial_value, ← Real.sqrt_sq_eq_abs (z 2)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (z 1)])

private lemma slack_continuous (i : Fin 5) : Continuous (slack i) := by
  have h0 : Continuous (fun z : Point => z 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun z : Point => z 1) := PiLp.continuous_apply 2 _ 1
  have h2 : Continuous (fun z : Point => z 2) := PiLp.continuous_apply 2 _ 2
  fin_cases i
  · exact continuous_const.sub h0
  · exact (continuous_const.mul h0).sub h1
  · exact (continuous_const.mul h0).add h1
  · exact (continuous_const.mul h0).sub h2
  · exact (continuous_const.mul h0).add h2

private lemma interior_of_strict {z : Point} (hz : ∀ i, 0 < slack i z) : z ∈ interior pyramid := by
  let A : Set Point := ⋂ i : Fin 5, {v : Point | 0 < slack i v}
  have hA : IsOpen A := isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (slack_continuous i))
  have hsub : A ⊆ pyramid := by
    intro v hv i
    exact ((Set.mem_iInter.mp hv) i : 0 < slack i v).le
  apply interior_maximal hsub hA
  exact Set.mem_iInter.mpr hz

private lemma pyramid_interior : (interior pyramid).Nonempty := by
  refine ⟨point (1/2) 0 0, interior_of_strict ?_⟩
  intro i
  fin_cases i <;> norm_num [slack, size]

private lemma supporting_not_interior {u z : Point} {b : ℝ} (hu : u ≠ 0)
    (hs : ∀ x ∈ pyramid, inner ℝ u x ≤ b) (hz : inner ℝ u z = b) : z ∉ interior pyramid := by
  intro hi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let δ := r / (2 * ‖u‖)
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hb : z + δ • u ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    have hmul : δ * (2 * ‖u‖) = r := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hmul, hr]
  have hle := hs _ (hball hb)
  rw [inner_add_right, real_inner_smul_right, hz] at hle
  have hp := mul_pos hδ (real_inner_self_pos.mpr hu)
  linarith

private lemma face_on_one_boundary {u : Point} {b : ℝ} (hu : u ≠ 0)
    (hs : ∀ x ∈ pyramid, inner ℝ u x ≤ b) :
    ∃ i : Fin 5, ∀ x ∈ pyramid, inner ℝ u x = b → slack i x = 0 := by
  classical
  let F := { x : Point | x ∈ pyramid ∧ inner ℝ u x = b }
  by_contra! h
  choose x hxP hxu hne using h
  have hpos (i : Fin 5) : 0 < slack i (x i) := lt_of_le_of_ne (hxP i i) (Ne.symm (hne i))
  have hF : Convex ℝ F := by
    rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ a c ha hc hac
    refine ⟨pyramid_convex hp hq ha hc hac, ?_⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hp', hq', ← add_mul, hac, one_mul]
  let z : Point := ∑ j : Fin 5, (1/5 : ℝ) • x j
  have hz : z ∈ F := hF.sum_mem (t := Finset.univ) (w := fun _ => (1/5 : ℝ))
    (fun _ _ => by norm_num) (by norm_num [Fin.sum_univ_succ]) (fun i _ => ⟨hxP i, hxu i⟩)
  have hslack (i : Fin 5) : slack i z = (1/5 : ℝ) * ∑ j : Fin 5, slack i (x j) := by
    fin_cases i <;> simp [z, slack, Fin.sum_univ_succ, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;> ring
  have hi : z ∈ interior pyramid := interior_of_strict fun i => by
    rw [hslack]
    exact mul_pos (by norm_num) (Finset.sum_pos' (fun j _ => hxP j i) ⟨i, Finset.mem_univ _, hpos i⟩)
  exact supporting_not_interior hu hs hz.2 hi

private def proj (i : Fin 3) : Point →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ i

@[simp] private lemma proj_apply (i : Fin 3) (z : Point) : proj i z = z i := rfl

private def slackLinear (i : Fin 5) : Point →ₗ[ℝ] ℝ :=
  ![-proj 0, size • proj 0 - proj 1, size • proj 0 + proj 1,
    size • proj 0 - proj 2, size • proj 0 + proj 2] i

private lemma slack_decomp (i : Fin 5) (z : Point) : slack i z = slack i 0 + slackLinear i z := by
  fin_cases i <;> simp [slack, slackLinear, smul_eq_mul, sub_eq_add_neg]

private lemma direction_ker_of_slack {S : Set Point} (i : Fin 5) (h : ∀ x ∈ S, slack i x = 0) :
    (affineSpan ℝ S).direction ≤ (slackLinear i).ker := by
  rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
  rintro z ⟨x, hx, y, hy, rfl⟩
  change slackLinear i (x - y) = 0
  rw [map_sub]
  have hx₁ := slack_decomp i x
  have hy₁ := slack_decomp i y
  rw [h x hx] at hx₁
  rw [h y hy] at hy₁
  linarith

private lemma bound_of_slack_linear (i : Fin 5) {z : Point} (hz : slackLinear i z = 0) :
    |z 0| ≤ (5/6 : ℝ) * spatialNorm z := by
  have hL := coord_abs_le_spatial_left z
  have hR := coord_abs_le_spatial_right z
  fin_cases i <;> simp [slackLinear, smul_eq_mul] at hz
  · rw [hz, abs_zero]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · have h := calc
      (5/6 : ℝ) * |z 1| = (5/6 : ℝ) * |size * z 0| := by rw [sub_eq_zero.mp hz]
      _ = |z 0| := by rw [abs_mul, abs_of_pos (by norm_num [size] : 0 < size)]; norm_num [size]; ring
    exact h ▸ mul_le_mul_of_nonneg_left hL (by norm_num)
  · have he : z 1 = -(size * z 0) := by linarith
    have h := calc
      (5/6 : ℝ) * |z 1| = (5/6 : ℝ) * |size * z 0| := by rw [he, abs_neg]
      _ = |z 0| := by rw [abs_mul, abs_of_pos (by norm_num [size] : 0 < size)]; norm_num [size]; ring
    exact h ▸ mul_le_mul_of_nonneg_left hL (by norm_num)
  · have h := calc
      (5/6 : ℝ) * |z 2| = (5/6 : ℝ) * |size * z 0| := by rw [sub_eq_zero.mp hz]
      _ = |z 0| := by rw [abs_mul, abs_of_pos (by norm_num [size] : 0 < size)]; norm_num [size]; ring
    exact h ▸ mul_le_mul_of_nonneg_left hR (by norm_num)
  · have he : z 2 = -(size * z 0) := by linarith
    have h := calc
      (5/6 : ℝ) * |z 2| = (5/6 : ℝ) * |size * z 0| := by rw [he, abs_neg]
      _ = |z 0| := by rw [abs_mul, abs_of_pos (by norm_num [size] : 0 < size)]; norm_num [size]; ring
    exact h ▸ mul_le_mul_of_nonneg_left hR (by norm_num)

private lemma pyramid_spacelike : SpacelikeFaces pyramid := by
  intro u hu b hs
  obtain ⟨i, hi⟩ := face_on_one_boundary hu hs
  refine ⟨5/6, by norm_num, by norm_num, fun z hz => ?_⟩
  apply bound_of_slack_linear i
  exact direction_ker_of_slack i (fun x hx => hi x hx.1 hx.2) hz

private def axis (t : ℝ) : Point := point t 0 0

@[simp] private lemma axis_time (t : ℝ) : axis t 0 = t := rfl
@[simp] private lemma axis_x (t : ℝ) : axis t 1 = 0 := rfl
@[simp] private lemma axis_y (t : ℝ) : axis t 2 = 0 := rfl

private lemma axis_smul (t : ℝ) : axis t = t • axis 1 := by
  ext i
  fin_cases i <;> simp

@[simp] private lemma axis_zero : axis 0 = 0 := by rw [axis_smul]; simp

private lemma axis_spatial (t : ℝ) : spatialNorm (axis t) = 0 := by
  simp [spatial_value]

private lemma axis_mem_pyramid {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : axis t ∈ pyramid := by
  have h : 0 ≤ size * t := mul_nonneg (by norm_num [size]) ht.1
  exact membership.mpr ⟨ht.1, ht.2, by simpa using h, by simpa using h⟩

private lemma incident_simplex {m : ℕ} (v : Fin m → Fin 4 → Point)
    (H : pyramid = ⋃ i, simplexBody (v i)) :
    ∃ i, (0 : Point) ∈ simplexBody (v i) ∧ ∃ t > 0, axis t ∈ simplexBody (v i) := by
  let J := {i : Fin m // ∃ t > 0, axis t ∈ simplexBody (v i)}
  let S : Set Point := ⋃ i : J, simplexBody (v i.1)
  have hc : IsClosed S := isClosed_iUnion_of_finite fun i =>
    ((Set.finite_range (v i.1)).isCompact_convexHull ℝ).isClosed
  have hs : axis '' Ioc (0 : ℝ) 1 ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    have htP := axis_mem_pyramid (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2⟩)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (H ▸ htP)
    exact Set.mem_iUnion.mpr ⟨⟨i, t, ht.1, hi⟩, hi⟩
  have hcont : Continuous axis := by
    have he : axis = fun t : ℝ => t • axis 1 := funext axis_smul
    rw [he]
    exact continuous_id.smul continuous_const
  have ht0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  have hm : axis 0 ∈ closure (axis '' Ioc (0 : ℝ) 1) := mem_closure_image hcont.continuousAt ht0
  rw [axis_zero] at hm
  obtain ⟨i, h0⟩ := Set.mem_iUnion.mp (closure_minimal hs hc hm)
  exact ⟨i.1, h0, i.2⟩

private def basisOf {v : Fin 4 → Point} (hv : AffineIndependent ℝ v) : AffineBasis (Fin 4) ℝ Point :=
  ⟨v, hv, hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
    norm_num [finrank_euclideanSpace_fin, Point, Space])⟩

private lemma coord_nonneg_of_mem (B : AffineBasis (Fin 4) ℝ Point) {z : Point}
    (hz : z ∈ simplexBody B) (i : Fin 4) : 0 ≤ B.coord i z := by
  rw [simplexBody, B.convexHull_eq_nonneg_coord] at hz
  exact hz i

private lemma basis_apex (B : AffineBasis (Fin 4) ℝ Point) (h : ∀ i, B i ∈ pyramid)
    (h0 : 0 ∈ simplexBody B) : ∃ j, B j = 0 := by
  have hn (i : Fin 4) := coord_nonneg_of_mem B h0 i
  obtain ⟨j, hj⟩ : ∃ j, 0 < B.coord j 0 := by
    by_contra! hle
    have hsum : (∑ j, B.coord j 0) ≤ 0 := Finset.sum_nonpos fun i _ => hle i
    linarith [B.sum_coord_apply_eq_one 0]
  refine ⟨j, point_zero_of_time_zero (h j) ?_⟩
  have ht (i : Fin 4) := (membership.mp (h i)).1
  have hB := congrArg (proj 0) (B.linear_combination_coord_eq_self 0)
  simp only [map_sum, map_smul, proj_apply, smul_eq_mul, map_zero] at hB
  have hjle : B.coord j 0 * B j 0 ≤ ∑ i, B.coord i 0 * B i 0 :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hn i) (ht i)) (Finset.mem_univ j)
  rw [hB] at hjle
  exact le_antisymm (nonpos_of_mul_nonpos_right hjle hj) (ht j)

private lemma coord_linear_at_apex (B : AffineBasis (Fin 4) ℝ Point) {j i : Fin 4}
    (hj : B j = 0) (hij : i ≠ j) (z : Point) : (B.coord i).linear z = B.coord i z := by
  have h0 : B.coord i 0 = 0 := hj ▸ B.coord_apply_ne hij
  simpa [h0] using ((B.coord i).map_vadd (0 : Point) z).symm

/-- A face through the apex cannot have any timelike vector in its direction. -/
private lemma timelike_coord_ne_zero (B : AffineBasis (Fin 4) ℝ Point)
    (hS : SpacelikeFaces (simplexBody B)) {j i : Fin 4} (hj : B j = 0) (hij : i ≠ j)
    {z : Point} (hz : spatialNorm z < |z 0|) : B.coord i z ≠ 0 := by
  intro hzero
  let l := (B.coord i).linear
  let u := (InnerProductSpace.toDual ℝ Point).symm (-l).toContinuousLinearMap
  have hu (x : Point) : inner ℝ u x = - B.coord i x := by
    change inner ℝ ((InnerProductSpace.toDual ℝ Point).symm (-l).toContinuousLinearMap) x = _
    rw [InnerProductSpace.toDual_symm_apply]
    change -(l x) = _
    rw [coord_linear_at_apex B hj hij]
  have hu₀ : u ≠ 0 := by
    intro huz
    have h := hu (B i)
    simp [huz] at h
  have hsup (x : Point) (hx : x ∈ simplexBody B) : inner ℝ u x ≤ 0 := by
    rw [hu]
    exact neg_nonpos.mpr (coord_nonneg_of_mem B hx i)
  let F := { x : Point | x ∈ simplexBody B ∧ inner ℝ u x = 0 }
  have hF (k : Fin 4) (hk : i ≠ k) : B k ∈ F := by
    refine ⟨subset_convexHull ℝ _ ⟨k, rfl⟩, ?_⟩
    rw [hu, B.coord_apply_ne hk, neg_zero]
  have h0 : (0 : Point) ∈ affineSpan ℝ F := hj ▸ subset_affineSpan ℝ F (hF j hij)
  have hD (k : Fin 4) (hk : i ≠ k) : B k ∈ (affineSpan ℝ F).direction := by
    simpa only [vsub_eq_sub, sub_zero] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F (hF k hk)) h0
  have hzD : z ∈ (affineSpan ℝ F).direction := by
    rw [← B.linear_combination_coord_eq_self z]
    apply Submodule.sum_mem
    intro k _
    by_cases hk : i = k
    · subst k
      rw [hzero, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hD k hk)
  obtain ⟨q, _, hq, habs⟩ := hS u hu₀ 0 hsup
  have hqz : q * spatialNorm z ≤ spatialNorm z :=
    mul_le_of_le_one_left (spatial_value z ▸ Real.sqrt_nonneg _) hq.le
  exact hz.not_ge ((habs z hzD).trans hqz)

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def corner (b : Bool × Bool) : Point := point 1 ((2/3 : ℝ) * sign b.1) ((2/3 : ℝ) * sign b.2)

private lemma segment_timelike (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (b : Bool × Bool) :
    spatialNorm ((1-θ) • axis 1 + θ • corner b) < |((1-θ) • axis 1 + θ • corner b) 0| := by
  have hθ : θ ^ 2 ≤ 1 := by nlinarith only [mul_nonneg hθ₀ (sub_nonneg.mpr hθ₁), hθ₁]
  let w := (1-θ) • axis 1 + θ • corner b
  have hw0 : w 0 = 1 := by simp [w, corner, smul_eq_mul]
  have hwxy : w 1 ^ 2 + w 2 ^ 2 < 1 := by
    rcases b with ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [w, corner, sign, smul_eq_mul] <;> nlinarith only [hθ]
  rw [spatial_value, show ((1-θ) • axis 1 + θ • corner b) 0 = 1 from hw0, abs_one]
  exact (Real.sqrt_lt_sqrt (by positivity) hwxy).trans_eq Real.sqrt_one

/-- The three non-apex barycentric coordinates stay positive along the timelike segments. -/
private lemma corner_coords (B : AffineBasis (Fin 4) ℝ Point) (hS : SpacelikeFaces (simplexBody B))
    {j i : Fin 4} (hj : B j = 0) (hij : i ≠ j) {t : ℝ} (ht : 0 < t)
    (htS : axis t ∈ simplexBody B) (b : Bool × Bool) : 0 < B.coord i (corner b) := by
  have htL : B.coord i (axis t) ≠ 0 := timelike_coord_ne_zero B hS hj hij (by
    rw [axis_spatial, axis_time, abs_of_pos ht]; exact ht)
  have htpos : 0 < B.coord i (axis t) :=
    lt_of_le_of_ne (coord_nonneg_of_mem B htS i) (Ne.symm htL)
  let l := (B.coord i).linear
  have hl (x : Point) : l x = B.coord i x := coord_linear_at_apex B hj hij x
  have hscale : B.coord i (axis t) = t * B.coord i (axis 1) := by
    rw [← hl, axis_smul, map_smul, smul_eq_mul, hl]
  let a := B.coord i (axis 1)
  let c := B.coord i (corner b)
  have hta : 0 < t * a := hscale ▸ htpos
  have ha : 0 < a := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht.le hn)) hta
  change 0 < c
  by_contra! hc
  let θ := a / (a - c)
  have hd : 0 < a - c := by linarith
  have hθ₀ : 0 ≤ θ := div_nonneg ha.le hd.le
  have hθ₁ : θ ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hθ : θ * (a - c) = a := div_mul_cancel₀ _ hd.ne'
  let w : Point := (1-θ) • axis 1 + θ • corner b
  have hw : B.coord i w = 0 := by
    change B.coord i ((1-θ) • axis 1 + θ • corner b) = 0
    rw [← hl, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hl, hl]
    change (1-θ) * a + θ * c = 0
    nlinarith only [hθ]
  exact (timelike_coord_ne_zero B hS hj hij (segment_timelike θ hθ₀ hθ₁ b)) hw

private def cornerScore (b : Bool × Bool) : Point →ₗ[ℝ] ℝ :=
  sign b.1 • proj 1 + sign b.2 • proj 2 - (5/4 : ℝ) • proj 0

private lemma cornerScore_apply (b : Bool × Bool) (z : Point) :
    cornerScore b z = sign b.1 * z 1 + sign b.2 * z 2 - (5/4 : ℝ) * z 0 := by
  simp [cornerScore, smul_eq_mul]

private lemma cornerScore_corner (b : Bool × Bool) : 0 < cornerScore b (corner b) := by
  rcases b with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> norm_num [cornerScore_apply, corner, sign]

private lemma sign_add_of_ne {a b : Bool} (h : a ≠ b) : sign a + sign b = 0 := by
  cases a <;> cases b <;> simp_all [sign]

private lemma sign_mul_le_abs (a : Bool) (r : ℝ) : sign a * r ≤ |r| := by
  cases a <;> simp [sign, le_abs_self, neg_le_abs]

/-- No nonzero ray of the square pyramid can serve two different corners. -/
private lemma distinct_corner_regions {z : Point} (hz : z ∈ pyramid) (ht : 0 < z 0)
    {b c : Bool × Bool} (hb : 0 ≤ cornerScore b z) (hc : 0 ≤ cornerScore c z) : b = c := by
  obtain ⟨_, _, hx, hy⟩ := membership.mp hz
  rw [cornerScore_apply] at hb hc
  have hfst : b.1 = c.1 := by
    by_contra h
    have hcancel : sign b.1 * z 1 + sign c.1 * z 1 = 0 := by
      rw [← add_mul, sign_add_of_ne h, zero_mul]
    have hB := (sign_mul_le_abs b.2 (z 2)).trans hy
    have hC := (sign_mul_le_abs c.2 (z 2)).trans hy
    unfold size at hB hC
    linarith only [hB, hC, hcancel, hb, hc, ht]
  have hsnd : b.2 = c.2 := by
    by_contra h
    have hcancel : sign b.2 * z 2 + sign c.2 * z 2 = 0 := by
      rw [← add_mul, sign_add_of_ne h, zero_mul]
    have hB := (sign_mul_le_abs b.1 (z 1)).trans hx
    have hC := (sign_mul_le_abs c.1 (z 1)).trans hx
    unfold size at hB hC
    linarith only [hB, hC, hcancel, hb, hc, ht]
  exact Prod.ext hfst hsnd

private lemma vertex_for_corner (B : AffineBasis (Fin 4) ℝ Point)
    (hS : SpacelikeFaces (simplexBody B)) {j : Fin 4} (hj : B j = 0)
    {t : ℝ} (ht : 0 < t) (htS : axis t ∈ simplexBody B) (b : Bool × Bool) :
    ∃ i, i ≠ j ∧ 0 ≤ cornerScore b (B i) := by
  by_contra! h
  have hC := congrArg (cornerScore b) (B.linear_combination_coord_eq_self (corner b))
  simp only [map_sum, map_smul, smul_eq_mul] at hC
  have hsum : (∑ i, B.coord i (corner b) * cornerScore b (B i)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hij : i = j
    · subst i
      rw [hj, map_zero, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (corner_coords B hS hj hij ht htS b).le (h i hij).le
  rw [hC] at hsum
  exact (cornerScore_corner b).not_ge hsum

private lemma impossible_incident_tetrahedron (B : AffineBasis (Fin 4) ℝ Point)
    (hS : SpacelikeFaces (simplexBody B)) (hP : ∀ k, B k ∈ pyramid) (h0 : 0 ∈ simplexBody B)
    {t : ℝ} (ht : 0 < t) (htS : axis t ∈ simplexBody B) : False := by
  obtain ⟨j, hj⟩ := basis_apex B hP h0
  have htime (i : Fin 4) (hi : i ≠ j) : 0 < B i 0 := by
    apply lt_of_le_of_ne (membership.mp (hP i)).1
    intro hz
    exact hi (B.ind.injective ((point_zero_of_time_zero (hP i) hz.symm).trans hj.symm))
  choose f hf using vertex_for_corner B hS hj ht htS
  have hf_inj : Function.Injective f := by
    intro b c hbc
    have hsc : 0 ≤ cornerScore c (B (f b)) := by rw [hbc]; exact (hf c).2
    exact distinct_corner_regions (hP (f b)) (htime _ (hf b).1) (hf b).2 hsc
  have hj_neg : j ∉ Set.range f := by
    rintro ⟨b, hb⟩
    exact (hf b).1 hb
  have hcard := Fintype.card_lt_of_injective_of_notMem (b := j) f hf_inj hj_neg
  norm_num at hcard

end

end SpacelikePyramid

/-- A three-dimensional square pyramid admits no finite cover by tetrahedra with spacelike faces. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509617.main) := by
  intro H
  open SpacelikePyramid in
    obtain ⟨m, v, hv, hcover, _⟩ := H 2 pyramid pyramid_polytope pyramid_interior pyramid_spacelike
    obtain ⟨i, hi, t, ht, htS⟩ := incident_simplex v hcover
    let B := basisOf (hv i).1
    have hP (k : Fin 4) : B k ∈ pyramid := by
      rw [hcover]
      exact Set.mem_iUnion.mpr ⟨i, subset_convexHull ℝ _ ⟨k, rfl⟩⟩
    exact impossible_incident_tetrahedron B (hv i).2 hP hi ht htS

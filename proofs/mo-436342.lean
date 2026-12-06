import OMAStatements.S_mo_436342

/-!
Fourier inversion identifies the half derivative with an absolutely convergent
singular integral. At the endpoint α/2, use the fundamental theorem of calculus
near the diagonal, a Schur estimate at comparable radii, and square integrability
of the remaining kernel. The cutoff scale at x is comparable to ⟨x⟩^α.
A translated bump at that scale forces β ≥ α/2. When α ≥ 1, positive bumps on
disjoint annuli add their singular-integral contributions near the origin, while
the derivative and weighted mass have square-summable contributions.
-/

open MeasureTheory Set Filter Function Finset
open scoped ContDiff ENNReal FourierTransform NNReal SchwartzMap Topology

namespace WeightedHalf

noncomputable def kernel (t : ℝ) : ℝ := |t| ^ (-(3 / 2) : ℝ)

lemma kernel_nonneg (t : ℝ) : 0 ≤ kernel t := Real.rpow_nonneg (abs_nonneg _) _

@[simp] lemma kernel_neg (t : ℝ) : kernel (-t) = kernel t := by simp [kernel]

lemma kernel_measurable : Measurable kernel := by
  unfold kernel
  fun_prop

lemma kernel_mul (a t : ℝ) : kernel (a * t) = kernel a * kernel t := by
  simp only [kernel, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

lemma integrable_of_pos_and_neg {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hm : StronglyMeasurable f) (hp : IntegrableOn f (Ioi 0))
    (hn : IntegrableOn (fun t ↦ f (-t)) (Ioi 0)) : Integrable f := by
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 hp⟩
  have hmp := (Measure.measurePreserving_neg (μ := (volume : Measure ℝ))).restrict_preimage
    (measurableSet_Iio : MeasurableSet (Iio (0 : ℝ)))
  have hh : ((fun x : ℝ ↦ -x) ⁻¹' Set.Iio 0) = Set.Ioi 0 := by ext x; simp
  rw [hh] at hmp
  exact (hmp.integrable_comp hm.aestronglyMeasurable).1 hn

lemma integrable_of_linear_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hm : StronglyMeasurable f) {A B : ℝ}
    (hA : ∀ t, ‖f t‖ ≤ A * |t|) (hB : ∀ t, ‖f t‖ ≤ B) :
    Integrable (fun t ↦ kernel t • f t) := by
  have hpos (g : ℝ → E) (hg : StronglyMeasurable g)
      (hgA : ∀ t, ‖g t‖ ≤ A * |t|) (hgB : ∀ t, ‖g t‖ ≤ B) :
      IntegrableOn (fun t ↦ kernel t • g t) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
    have hm' := kernel_measurable.stronglyMeasurable.smul hg
    constructor
    · have h0 : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ)) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      apply (h0.const_mul A).mono' hm'.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      have h : 0 < t := ht.1
      have he : kernel t * t = t ^ (-(1 / 2) : ℝ) := by
        calc
          _ = t ^ (-(3 / 2) : ℝ) * t ^ (1 : ℝ) := by simp [kernel, abs_of_pos h]
          _ = _ := by rw [← Real.rpow_add h]; norm_num
      calc
        ‖kernel t • g t‖ = kernel t * ‖g t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _)]
        _ ≤ kernel t * (A * t) := mul_le_mul_of_nonneg_left (by simpa [abs_of_pos h] using hgA t) (kernel_nonneg _)
        _ = A * t ^ (-(1 / 2) : ℝ) := by rw [← he]; ring
    · apply ((integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (c := 1) (by norm_num)
        (by norm_num)).const_mul B).mono' hm'.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have h : 0 < t := zero_lt_one.trans ht
      calc
        ‖kernel t • g t‖ = kernel t * ‖g t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _)]
        _ ≤ kernel t * B := mul_le_mul_of_nonneg_left (hgB t) (kernel_nonneg _)
        _ = B * t ^ (-(3 / 2) : ℝ) := by rw [kernel, abs_of_pos h, mul_comm]
  apply integrable_of_pos_and_neg (kernel_measurable.stronglyMeasurable.smul hm) (hpos f hm hA hB)
  change IntegrableOn (fun t ↦ kernel (-t) • f (-t)) (Ioi 0)
  simp only [kernel_neg]
  exact hpos _ (hm.comp_measurable measurable_neg) (fun t ↦ by simpa using hA (-t)) (fun t ↦ hB (-t))

noncomputable def cosineKernel (a t : ℝ) : ℝ := (1 - Real.cos (a * t)) * kernel t

lemma cosineKernel_nonneg (a t : ℝ) : 0 ≤ cosineKernel a t :=
  mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (kernel_nonneg _)

lemma cosineKernel_integrable (a : ℝ) : Integrable (cosineKernel a) := by
  have h := integrable_of_linear_difference (f := fun t ↦ 1 - Real.cos (a * t))
    (A := |a|) (B := 2) (by fun_prop) ?_ ?_
  · exact (show Integrable (fun t ↦ cosineKernel a t) from by
      simpa only [cosineKernel, smul_eq_mul, mul_comm] using h)
  · intro t
    simpa only [Real.norm_eq_abs, abs_sub_comm (1 : ℝ), abs_mul, sub_zero, Real.cos_zero]
      using Real.abs_cos_sub_cos_le (a * t) 0
  · intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (a * t)]

noncomputable def normalization : ℝ := ∫ t, cosineKernel 1 t

lemma normalization_pos : 0 < normalization := by
  apply (integral_pos_iff_support_of_nonneg (fun _ ↦ cosineKernel_nonneg 1 _) (cosineKernel_integrable 1)).2
  have hp : cosineKernel 1 Real.pi ≠ 0 := by
    simp only [cosineKernel, one_mul, Real.cos_pi, sub_neg_eq_add, kernel]
    exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr Real.pi_ne_zero) _).ne'
  have hc : ContinuousAt (cosineKernel 1) Real.pi := by
    unfold cosineKernel kernel
    apply ContinuousAt.mul (by fun_prop)
    exact (continuous_abs.continuousAt : ContinuousAt (fun t : ℝ ↦ |t|) Real.pi).rpow_const
      (Or.inl (abs_ne_zero.mpr Real.pi_ne_zero))
  have ho : Function.support (cosineKernel 1) ∈ 𝓝 Real.pi :=
    hc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hp)
  obtain ⟨s, hs, hsopen, hπ⟩ := mem_nhds_iff.1 ho
  exact (hsopen.measure_pos volume ⟨_, hπ⟩).trans_le (measure_mono hs)

lemma integral_cosineKernel (a : ℝ) :
    (∫ t, cosineKernel a t) = normalization * Real.sqrt |a| := by
  by_cases ha : a = 0
  · simp [ha, cosineKernel]
  have hka : kernel a ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr ha) _).ne'
  have hscale (t : ℝ) : cosineKernel 1 (a * t) = kernel a * cosineKernel a t := by
    simp only [cosineKernel, one_mul, kernel_mul]
    ring
  have h1 := Measure.integral_comp_mul_left (cosineKernel 1) a
  simp_rw [hscale] at h1
  rw [integral_const_mul, smul_eq_mul, ← normalization, abs_inv] at h1
  apply mul_left_cancel₀ hka
  rw [h1]
  suffices kernel a * Real.sqrt |a| = |a|⁻¹ by rw [mul_left_comm, this, mul_comm]
  unfold kernel
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (abs_pos.mpr ha)]
  norm_num [Real.rpow_neg_one]

noncomputable def phase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

lemma phase_norm (a : ℝ) : ‖phase a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

lemma phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma phase_mean (a : ℝ) : (phase a + phase (-a)) / 2 = (Real.cos a : ℂ) := by
  simp only [phase, Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

lemma phase_difference (a b : ℝ) :
    phase a - (phase (a + b) + phase (a - b)) / 2 = phase a * (1 - (Real.cos b : ℂ)) := by
  rw [sub_eq_add_neg a b, phase_add, phase_add, ← mul_add, mul_div_assoc, phase_mean]
  ring

lemma fourierInv_phase (g : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ g x = ∫ ξ, phase (2 * Real.pi * ξ * x) * g ξ := by
  rw [Real.fourierInv_eq']
  simp only [Real.inner_apply, phase, mul_assoc, smul_eq_mul]

lemma schwartz_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : 𝓢(ℝ, E)) :
    LipschitzWith ⟨SchwartzMap.seminorm ℝ 0 1 f, apply_nonneg _ _⟩ f := by
  apply lipschitzWith_of_nnnorm_deriv_le f.differentiable
  intro x
  change ‖deriv f x‖ ≤ SchwartzMap.seminorm ℝ 0 1 f
  simpa using SchwartzMap.le_seminorm' ℝ 0 1 f x

lemma integrable_one_sided_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(ℝ, E)) (x : ℝ) :
    Integrable (fun t ↦ kernel t • (f x - f (x + t))) := by
  apply integrable_of_linear_difference (f := fun t ↦ f x - f (x + t))
    (A := SchwartzMap.seminorm ℝ 0 1 f)
    (B := 2 * SchwartzMap.seminorm ℝ 0 0 f)
    ((continuous_const.sub (f.continuous.comp (continuous_const.add continuous_id))).stronglyMeasurable)
  · intro t
    have h := (schwartz_lipschitz f).dist_le_mul x (x + t)
    change dist (f x) (f (x + t)) ≤ SchwartzMap.seminorm ℝ 0 1 f * dist x (x + t) at h
    simpa only [dist_eq_norm, Real.norm_eq_abs, sub_add_cancel_left, abs_neg] using h
  · intro t
    exact (norm_sub_le _ _).trans (by linarith [f.norm_le_seminorm ℝ x, f.norm_le_seminorm ℝ (x + t)])

lemma integral_symmetrize (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∫ t, kernel t • (f x - (f (x + t) + f (x - t)) / 2)) =
      ∫ t, kernel t • (f x - f (x + t)) := by
  let g : ℝ → ℂ := fun t ↦ kernel t • (f x - f (x + t))
  have hg : Integrable g := integrable_one_sided_difference f x
  have hgn : Integrable (fun t ↦ g (-t)) := (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hg
  have he : (∫ t, g (-t)) = ∫ t, g t := integral_neg_eq_self g volume
  calc
    _ = ∫ t, (g t + g (-t)) * (2 : ℂ)⁻¹ := by
      apply integral_congr_ae
      filter_upwards [] with t
      simp [g, sub_eq_add_neg, div_eq_mul_inv]
      ring
    _ = _ := by rw [integral_mul_const, integral_add hg hgn, he]; ring

lemma integrable_frequency_weight (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun ξ ↦ Real.sqrt |2 * Real.pi * ξ| * ‖f ξ‖) := by
  have h := (f.integrable.norm.add (f.integrable_pow_mul volume 1)).const_mul
    (Real.sqrt (2 * Real.pi))
  apply h.mono' (by fun_prop)
  filter_upwards [] with ξ
  have hξ : √|ξ| ≤ 1 + |ξ| := by nlinarith [Real.sq_sqrt (abs_nonneg ξ), sq_nonneg (√|ξ| - 1)]
  have hn : 0 ≤ 2 * Real.pi := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg hn, Real.sqrt_mul hn]
  simp only [Pi.add_apply, Real.norm_eq_abs, pow_one]
  have hh : √|ξ| * ‖f ξ‖ ≤ ‖f ξ‖ + |ξ| * ‖f ξ‖ := by
    simpa [add_mul] using mul_le_mul_of_nonneg_right hξ (norm_nonneg (f ξ))
  calc
    √(2 * Real.pi) * √|ξ| * ‖f ξ‖ = √(2 * Real.pi) * (√|ξ| * ‖f ξ‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)

noncomputable def halfFourier (f : ℝ → ℂ) : ℝ → ℂ :=
  𝓕⁻ (fun ξ : ℝ ↦ (Real.sqrt |2 * Real.pi * ξ| : ℂ) * (𝓕 f) ξ)

lemma halfFourier_kernel (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    normalization • halfFourier f x = ∫ t, kernel t • (f x - f (x + t)) := by
  let F : 𝓢(ℝ, ℂ) := 𝓕 f
  let G : ℝ → ℂ := fun ξ ↦ phase (2 * Real.pi * ξ * x) * F ξ
  let integrand : ℝ → ℝ → ℂ := fun t ξ ↦ cosineKernel (2 * Real.pi * ξ) t • G ξ
  have hInv (z : ℝ) : f z = ∫ ξ, phase (2 * Real.pi * ξ * z) * F ξ := by
    have h := congrFun (f.continuous.fourierInv_fourier_eq f.integrable
      (show Integrable (𝓕 (f : ℝ → ℂ)) from F.integrable)) z
    rw [fourierInv_phase] at h
    exact h.symm
  have hExp (z : ℝ) : Integrable (fun ξ ↦ phase (2 * Real.pi * ξ * z) * F ξ) := by
    apply F.integrable.norm.mono' (by unfold phase; fun_prop)
    exact Eventually.of_forall fun ξ ↦ by rw [norm_mul, phase_norm, one_mul]
  have hG (ξ : ℝ) : ‖G ξ‖ = ‖F ξ‖ := by simp only [G, norm_mul, phase_norm, one_mul]
  have hGint (ξ : ℝ) : Integrable (fun t ↦ integrand t ξ) :=
    (cosineKernel_integrable (2 * Real.pi * ξ)).smul_const (G ξ)
  have hGprod : Integrable (Function.uncurry integrand) (volume.prod volume) := by
    have hMeas : StronglyMeasurable (Function.uncurry integrand) := by
      unfold Function.uncurry integrand cosineKernel G phase kernel
      fun_prop
    apply (integrable_prod_iff' hMeas.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hGint, ?_⟩
    have hEq (ξ : ℝ) : (∫ t, ‖integrand t ξ‖) =
        normalization * (Real.sqrt |2 * Real.pi * ξ| * ‖F ξ‖) := by
      change (∫ t, ‖cosineKernel (2 * Real.pi * ξ) t • G ξ‖) = _
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cosineKernel_nonneg _ _), hG]
      rw [integral_mul_const, integral_cosineKernel, mul_assoc]
    change Integrable (fun ξ ↦ ∫ t, ‖integrand t ξ‖)
    simp_rw [hEq]
    exact (integrable_frequency_weight F).const_mul normalization
  have hPoint (t : ℝ) :
      kernel t • (f x - (f (x + t) + f (x - t)) / 2) = ∫ ξ, integrand t ξ := by
    rw [hInv x, hInv (x + t), hInv (x - t), ← integral_add (hExp _) (hExp _)]
    simp_rw [div_eq_mul_inv, ← integral_mul_const]
    have hsum : Integrable (fun ξ ↦ (phase (2 * Real.pi * ξ * (x + t)) * F ξ +
        phase (2 * Real.pi * ξ * (x - t)) * F ξ) * (2 : ℂ)⁻¹) :=
      ((hExp (x + t)).add (hExp (x - t))).mul_const _
    rw [← integral_sub (hExp x) hsum, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with ξ
    have ha : (2 * Real.pi * ξ * (x + t)) = (2 * Real.pi * ξ * x) + (2 * Real.pi * ξ) * t := by ring
    have hb : (2 * Real.pi * ξ * (x - t)) = (2 * Real.pi * ξ * x) - (2 * Real.pi * ξ) * t := by ring
    rw [ha, hb]
    have h := phase_difference (2 * Real.pi * ξ * x) ((2 * Real.pi * ξ) * t)
    simp only [integrand, cosineKernel, G, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, div_eq_mul_inv] at h ⊢
    calc
      _ = (kernel t : ℂ) * ((phase (2 * Real.pi * ξ * x) -
          (phase (2 * Real.pi * ξ * x + (2 * Real.pi * ξ) * t) +
          phase (2 * Real.pi * ξ * x - (2 * Real.pi * ξ) * t)) * (2 : ℂ)⁻¹) * F ξ) := by ring
      _ = _ := by rw [h]; ring
  rw [← integral_symmetrize, halfFourier, fourierInv_phase, ← integral_smul]
  simp_rw [hPoint]
  rw [integral_integral_swap hGprod]
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [integrand]
  rw [integral_smul_const, integral_cosineKernel]
  simp only [G, Complex.real_smul, Complex.ofReal_mul, F, SchwartzMap.fourier_coe]
  ring

lemma halfFourier_kernel_of_compact {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : ℝ) : normalization • halfFourier f x = ∫ y, kernel (y - x) • (f x - f y) := by
  have hs := halfFourier_kernel (hc.toSchwartzMap hf) x
  change normalization • halfFourier f x = ∫ t, kernel t • (f x - f (x + t)) at hs
  rw [hs]
  simpa only [add_sub_cancel_left] using
    (integral_add_left_eq_self (μ := volume) (f := fun y ↦ kernel (y - x) • (f x - f y)) x)

lemma halfFourier_measurable {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Measurable (halfFourier f) := by
  let F : 𝓢(ℝ, ℂ) := 𝓕 (hc.toSchwartzMap hf)
  let g : ℝ → ℂ := fun ξ ↦ (√|2 * Real.pi * ξ| : ℂ) * F ξ
  have hg : Continuous g := (by
    exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((continuous_const.mul continuous_id).abs))).mul F.continuous)
  have hm : StronglyMeasurable (Function.uncurry (fun x ξ : ℝ ↦ phase (2 * Real.pi * ξ * x) * g ξ)) := by
    apply Continuous.stronglyMeasurable
    change Continuous (fun p : ℝ × ℝ ↦ phase (2 * Real.pi * p.2 * p.1) * g p.2)
    refine ((show Continuous phase by unfold phase; fun_prop).comp (by fun_prop)).mul (hg.comp continuous_snd)
  have he : halfFourier f = fun x ↦ ∫ ξ, phase (2 * Real.pi * ξ * x) * g ξ := by
    funext x
    exact fourierInv_phase _ x
  rw [he]
  exact hm.integral_prod_right.measurable

section L2

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

noncomputable def energy (μ : Measure X) (f : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, f x ^ 2 ∂μ

noncomputable def normTwo (μ : Measure X) (f : X → ℝ≥0∞) : ℝ≥0∞ := energy μ f ^ (1 / 2 : ℝ)

lemma sq_sqrt_ennreal (z : ℝ≥0∞) : (z ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = z := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

lemma normTwo_mono {f g : X → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : normTwo μ f ≤ normTwo μ g := by
  apply ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ pow_le_pow_left' (h x) 2) (by norm_num)

lemma normTwo_add_le {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    normTwo μ (f + g) ≤ normTwo μ f + normTwo μ g := by
  simpa only [normTwo, energy, ENNReal.rpow_two] using
    ENNReal.lintegral_Lp_add_le (p := 2) hf.aemeasurable hg.aemeasurable (by norm_num)

lemma normTwo_const_mul {f : X → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    normTwo μ (fun x ↦ c * f x) = c * normTwo μ f := by
  simp only [normTwo, energy, mul_pow]
  rw [lintegral_const_mul _ (hf.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

lemma normTwo_enorm {E : Type*} [NormedAddCommGroup E] (f : X → E) :
    normTwo μ (fun x ↦ ‖f x‖ₑ) = eLpNorm f 2 μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [normTwo, energy, ENNReal.toReal_ofNat, ENNReal.rpow_two]

lemma cauchy_energy {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ energy μ f * energy μ g := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (p := 2) (q := 2) μ
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hf.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  simpa only [energy, mul_pow, sq_sqrt_ennreal] using pow_le_pow_left' h 2

noncomputable def kernelApply (ν : Measure Y) (K : X → Y → ℝ≥0∞)
    (f : Y → ℝ≥0∞) (x : X) : ℝ≥0∞ := ∫⁻ y, K x y * f y ∂ν

lemma kernelApply_measurable [SFinite ν] {K : X → Y → ℝ≥0∞} (hK : Measurable (uncurry K))
    {f : Y → ℝ≥0∞} (hf : Measurable f) : Measurable (kernelApply ν K f) := by
  change Measurable (fun x ↦ ∫⁻ y, (fun z : X × Y ↦ K z.1 z.2 * f z.2) (x,y) ∂ν)
  exact (hK.mul (hf.comp measurable_snd)).lintegral_prod_right

lemma energy_schur [SFinite μ] [SFinite ν] {K : X → Y → ℝ≥0∞}
    (hK : Measurable (uncurry K)) {f : Y → ℝ≥0∞} (hf : Measurable f) {R S : ℝ≥0∞}
    (hR : ∀ x, (∫⁻ y, K x y ∂ν) ≤ R) (hS : ∀ y, (∫⁻ x, K x y ∂μ) ≤ S) :
    energy μ (kernelApply ν K f) ≤ (R * S) * energy ν f := by
  have hrow (x : X) : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
  have hcol (y : Y) : Measurable (fun x ↦ K x y) := hK.comp (measurable_id.prodMk measurable_const)
  have hrowSq (x : X) : (kernelApply ν K f x) ^ 2 ≤ R * ∫⁻ y, K x y * f y ^ 2 ∂ν := by
    have h := cauchy_energy (μ := ν) ((hrow x).pow_const (1 / 2 : ℝ))
      (((hrow x).pow_const (1 / 2 : ℝ)).mul hf)
    change (∫⁻ y, (K x y) ^ (1 / 2 : ℝ) * ((K x y) ^ (1 / 2 : ℝ) * f y) ∂ν) ^ 2 ≤
      (∫⁻ y, ((K x y) ^ (1 / 2 : ℝ)) ^ 2 ∂ν) *
        ∫⁻ y, ((K x y) ^ (1 / 2 : ℝ) * f y) ^ 2 ∂ν at h
    simp only [mul_pow, sq_sqrt_ennreal, ← mul_assoc, ← pow_two] at h
    refine h.trans ?_
    gcongr
    exact hR x
  have hm : Measurable (uncurry (fun x y ↦ K x y * f y ^ 2)) :=
    hK.mul ((hf.pow_const (2 : ℕ)).comp measurable_snd)
  calc
    _ ≤ ∫⁻ x, R * ∫⁻ y, K x y * f y ^ 2 ∂ν ∂μ := lintegral_mono hrowSq
    _ = R * ∫⁻ y, (∫⁻ x, K x y ∂μ) * f y ^ 2 ∂ν := by
      rw [lintegral_const_mul _ hm.lintegral_prod_right, lintegral_lintegral_swap hm.aemeasurable]
      congr 1
      exact lintegral_congr fun y ↦ lintegral_mul_const _ (hcol y)
    _ ≤ _ := by
      rw [mul_assoc, energy, ← lintegral_const_mul _ (hf.pow_const (2 : ℕ))]
      gcongr with y
      exact hS y

lemma energy_hilbertSchmidt [SFinite ν] {K : X → Y → ℝ≥0∞}
    (hK : Measurable (uncurry K)) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    energy μ (kernelApply ν K f) ≤ (∫⁻ x, ∫⁻ y, K x y ^ 2 ∂ν ∂μ) * energy ν f := by
  have hrow (x : X) : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, K x y ^ 2 ∂ν) * energy ν f ∂μ :=
      lintegral_mono fun x ↦ cauchy_energy (hrow x) hf
    _ = _ := lintegral_mul_const _ (hK.pow_const (2 : ℕ)).lintegral_prod_right'

lemma normTwo_le_of_energy_le {f g : X → ℝ≥0∞} {c : ℝ≥0∞}
    (h : energy μ f ≤ c * energy μ g) :
    normTwo μ f ≤ c ^ (1 / 2 : ℝ) * normTwo μ g := by
  rw [normTwo, normTwo, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow h (by norm_num)

end L2

lemma radial_lintegral {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hn : ∀ t, 0 ≤ t → 0 ≤ f t) :
    (∫⁻ t : ℝ, ENNReal.ofReal (f |t|)) = 2 * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) := by
  have hiall : Integrable (fun t : ℝ ↦ f |t|) := by
    have h := (integrable_fun_norm_addHaar (volume : Measure ℝ) (f := f)).2
    simpa [Real.norm_eq_abs] using h (by simpa using hi)
  have hreal : (∫ t : ℝ, f |t|) = 2 * ∫ t in Ioi (0 : ℝ), f t := by
    simpa [Real.norm_eq_abs, Real.volume_ball, Measure.real, smul_eq_mul, two_smul] using
      (integral_fun_norm_addHaar (volume : Measure ℝ) f)
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact hn t ht.le
  rw [← ofReal_integral_eq_lintegral_ofReal hiall (ae_of_all _ fun t ↦ hn _ (abs_nonneg t)), hreal,
    ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal hi hnon]
  norm_num

lemma indicator_ofReal {α : Type*} (s : Set α) (f : α → ℝ) (t : α) :
    ENNReal.ofReal (s.indicator f t) = s.indicator (fun x ↦ ENNReal.ofReal (f x)) t := by
  by_cases ht : t ∈ s <;> simp [ht]

lemma lintegral_abs_rpow_near {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    (∫⁻ t in {t : ℝ | |t| ≤ r}, ENNReal.ofReal (|t| ^ p)) =
      2 * ENNReal.ofReal (r ^ (p + 1) / (p + 1)) := by
  let f : ℝ → ℝ := (Iic r).indicator (fun t ↦ t ^ p)
  have hI : IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioc 0 r) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1
      (intervalIntegral.intervalIntegrable_rpow' hp)
  have hInt : IntegrableOn f (Ioi 0) := by
    unfold f IntegrableOn
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioi]
    exact hI
  have hnon (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by
    by_cases hm : t ∈ Iic r <;> simp [f, hm, Real.rpow_nonneg ht]
  have hII (t : ℝ) : ENNReal.ofReal (f |t|) =
      {t : ℝ | |t| ≤ r}.indicator (fun t ↦ ENNReal.ofReal (|t| ^ p)) t := by
    by_cases ht : |t| ≤ r <;> simp [f, ht]
  rw [← lintegral_indicator (measurableSet_le measurable_abs measurable_const)]
  simp_rw [← hII]
  rw [radial_lintegral hInt hnon]
  simp only [f, indicator_ofReal]
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  have hnon' : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] (fun t : ℝ ↦ t ^ p) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnon', ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]

lemma lintegral_abs_rpow_far {p r : ℝ} (hp : p < -1) (hr : 0 < r) :
    (∫⁻ t in {t : ℝ | r < |t|}, ENNReal.ofReal (|t| ^ p)) =
      2 * ENNReal.ofReal (-r ^ (p + 1) / (p + 1)) := by
  let f : ℝ → ℝ := (Ioi r).indicator (fun t ↦ t ^ p)
  have hI := integrableOn_Ioi_rpow_of_lt hp hr
  have hInt : IntegrableOn f (Ioi 0) := by
    unfold f IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]
    exact hI
  have hnon (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by
    by_cases hm : t ∈ Ioi r <;> simp [f, hm, Real.rpow_nonneg ht]
  have hII (t : ℝ) : ENNReal.ofReal (f |t|) =
      {t : ℝ | r < |t|}.indicator (fun t ↦ ENNReal.ofReal (|t| ^ p)) t := by
    by_cases ht : r < |t| <;> simp [f, ht]
  rw [← lintegral_indicator (measurableSet_lt measurable_const measurable_abs)]
  simp_rw [← hII]
  rw [radial_lintegral hInt hnon]
  simp only [f, indicator_ofReal]
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]
  have hnon' : 0 ≤ᵐ[volume.restrict (Ioi r)] (fun t : ℝ ↦ t ^ p) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hr.le.trans ht.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnon', integral_Ioi_rpow_of_lt hp hr]

lemma lintegral_translate (f : ℝ → ℝ≥0∞) (a : ℝ) :
    (∫⁻ t, f (t - a)) = ∫⁻ t, f t := by
  simpa only [sub_eq_add_neg] using
    (lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) f (-a))

lemma lintegral_about (f : ℝ → ℝ≥0∞) (a : ℝ) :
    (∫⁻ t, f (a - t)) = ∫⁻ t, f t := by
  rw [← lintegral_neg_eq_self (f := fun t ↦ f (a - t)) (μ := (volume : Measure ℝ))]
  simpa only [sub_neg_eq_add, add_comm] using
    (lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) f a)

noncomputable def radius (x : ℝ) : ℝ := 1 + |x|

lemma radius_ge (x : ℝ) : 1 ≤ radius x := by simp [radius]

lemma radius_pos (x : ℝ) : 0 < radius x := zero_lt_one.trans_le (radius_ge x)

lemma radius_measurable : Measurable radius := by unfold radius; fun_prop

lemma radius_le_add (x y : ℝ) : radius y ≤ radius x + |y - x| := by
  have h := abs_add_le (y - x) x
  rw [sub_add_cancel] at h
  unfold radius
  linarith

noncomputable def scale (a x : ℝ) : ℝ := (radius x) ^ a

noncomputable def prefactor (a x : ℝ) : ℝ := (Real.sqrt (scale a x))⁻¹

lemma scale_pos (a x : ℝ) : 0 < scale a x := Real.rpow_pos_of_pos (radius_pos x) _

lemma scale_le_radius {a : ℝ} (ha : a ≤ 1) (x : ℝ) : scale a x ≤ radius x := by
  simpa [scale] using Real.rpow_le_rpow_of_exponent_le (radius_ge x) ha

lemma scale_measurable (a : ℝ) : Measurable (scale a) := radius_measurable.pow_const a

lemma prefactor_measurable (a : ℝ) : Measurable (prefactor a) :=
  (Real.continuous_sqrt.measurable.comp (scale_measurable a)).inv

lemma scale_le_two_mul {a x y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hxy : radius x ≤ 2 * radius y) : scale a x ≤ 2 * scale a y := by
  calc
    _ ≤ (2 * radius y) ^ a := Real.rpow_le_rpow (radius_pos x).le hxy ha
    _ = (2 : ℝ) ^ a * scale a y := by rw [scale, Real.mul_rpow (by norm_num) (radius_pos y).le]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (2 : ℝ) by norm_num) ha')
      (scale_pos a y).le

lemma scale_comparable {a x y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : |y - x| ≤ radius x / 2) : scale a y ≤ 2 * scale a x ∧ scale a x ≤ 2 * scale a y := by
  have h₁ := radius_le_add x y
  have h₂ := radius_le_add y x
  rw [abs_sub_comm x y] at h₂
  exact ⟨scale_le_two_mul ha ha' (by linarith [radius_pos x]), scale_le_two_mul ha ha' (by linarith)⟩

lemma prefactor_nonneg (a x : ℝ) : 0 ≤ prefactor a x := inv_nonneg.mpr (Real.sqrt_nonneg _)

lemma prefactor_mul_scale (a x : ℝ) : prefactor a x * scale a x = √(scale a x) := by
  have hp := Real.sqrt_pos.2 (scale_pos a x)
  unfold prefactor
  field_simp
  nlinarith [Real.sq_sqrt (scale_pos a x).le]

lemma prefactor_le_two_mul {a x y : ℝ} (h : scale a y ≤ 2 * scale a x) :
    prefactor a x ≤ 2 * prefactor a y := by
  have hx := Real.sqrt_pos.2 (scale_pos a x)
  have hy := Real.sqrt_pos.2 (scale_pos a y)
  have hsq : √(scale a y) ≤ 2 * √(scale a x) := by
    calc
      _ ≤ √(2 * scale a x) := Real.sqrt_le_sqrt h
      _ = √(2 : ℝ) * √(scale a x) := Real.sqrt_mul (by norm_num) _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]) hx.le
  unfold prefactor
  rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hx hy]
  simpa using hsq

noncomputable def nearPow (r t : ℝ) : ℝ≥0∞ :=
  if |t| ≤ r then ENNReal.ofReal (|t| ^ (-(1 / 2) : ℝ)) else 0

noncomputable def tailPow (p r t : ℝ) : ℝ≥0∞ :=
  if r < |t| then ENNReal.ofReal (|t| ^ p) else 0

lemma nearPow_measurable : Measurable (fun z : ℝ × ℝ ↦ nearPow z.1 z.2) := by
  unfold nearPow
  exact Measurable.ite (measurableSet_le measurable_snd.abs measurable_fst) (by fun_prop) (by fun_prop)

lemma tailPow_measurable (p : ℝ) : Measurable (fun z : ℝ × ℝ ↦ tailPow p z.1 z.2) := by
  unfold tailPow
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd.abs) (by fun_prop) (by fun_prop)

lemma measurable_near (r : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun t ↦ nearPow r (f t)) := nearPow_measurable.comp (measurable_const.prodMk hf)

lemma measurable_tail (p r : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun t ↦ tailPow p r (f t)) := (tailPow_measurable p).comp (measurable_const.prodMk hf)

lemma nearPow_mono {r s t : ℝ} (h : r ≤ s) : nearPow r t ≤ nearPow s t := by
  by_cases ht : |t| ≤ r
  · simp [nearPow, ht, ht.trans h]
  · simp [nearPow, ht]

lemma tailPow_antimono (p : ℝ) {r s t : ℝ} (h : r ≤ s) : tailPow p s t ≤ tailPow p r t := by
  by_cases ht : s < |t|
  · simp [tailPow, ht, h.trans_lt ht]
  · simp [tailPow, ht]

lemma nearPow_mass {r : ℝ} (hr : 0 < r) : (∫⁻ t, nearPow r t) = ENNReal.ofReal (4 * √r) := by
  change (∫⁻ t, {t : ℝ | |t| ≤ r}.indicator (fun t ↦ ENNReal.ofReal (|t| ^ (-(1 / 2) : ℝ))) t) = _
  rw [lintegral_indicator (measurableSet_le measurable_abs measurable_const),
    lintegral_abs_rpow_near (by norm_num) hr, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

lemma tailPow_mass {p r : ℝ} (hp : p < -1) (hr : 0 < r) :
    (∫⁻ t, tailPow p r t) = 2 * ENNReal.ofReal (-r ^ (p + 1) / (p + 1)) := by
  change (∫⁻ t, {t : ℝ | r < |t|}.indicator (fun t ↦ ENNReal.ofReal (|t| ^ p)) t) = _
  rw [lintegral_indicator (measurableSet_lt measurable_const measurable_abs), lintegral_abs_rpow_far hp hr]

lemma tailPow_half_mass {r : ℝ} (hr : 0 < r) :
    (∫⁻ t, tailPow (-(3 / 2)) r t) = ENNReal.ofReal (4 / √r) := by
  rw [tailPow_mass (by norm_num) hr, show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num,
    Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

lemma tailPow_quarter_mass {r : ℝ} (hr : 0 < r) :
    (∫⁻ t, tailPow (-(3 / 2)) (r / 4) t) = ENNReal.ofReal (8 / √r) := by
  rw [tailPow_half_mass (by positivity), Real.sqrt_div hr.le]
  norm_num
  congr 1
  have hn := (Real.sqrt_pos.2 hr).ne'
  field_simp
  norm_num

noncomputable def nearKernel (a x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (prefactor a x) * nearPow (scale a x / 2) (y - x)

noncomputable def middleKernel (a x y : ℝ) : ℝ≥0∞ :=
  if |y - x| ≤ radius x / 2 then
    ENNReal.ofReal (prefactor a x * scale a y) * tailPow (-(3 / 2)) (scale a x / 2) (y - x)
  else 0

noncomputable def farKernel (a x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (prefactor a x * scale a y) * tailPow (-(3 / 2)) (radius x / 2) (y - x)

lemma nearKernel_measurable (a : ℝ) : Measurable (uncurry (nearKernel a)) := by
  change Measurable (fun z : ℝ × ℝ ↦
    ENNReal.ofReal (prefactor a z.1) * nearPow (scale a z.1 / 2) (z.2 - z.1))
  exact ((prefactor_measurable a).comp measurable_fst).ennreal_ofReal.mul
    (nearPow_measurable.comp (((scale_measurable a).comp measurable_fst).div_const _ |>.prodMk
      (measurable_snd.sub measurable_fst)))

lemma tailKernel_measurable {u : ℝ → ℝ} (hu : Measurable u) (a : ℝ) : Measurable
    (fun z : ℝ × ℝ ↦ ENNReal.ofReal (prefactor a z.1 * scale a z.2) *
      tailPow (-(3 / 2)) (u z.1 / 2) (z.2 - z.1)) :=
  (((prefactor_measurable a).comp measurable_fst).mul ((scale_measurable a).comp measurable_snd)).ennreal_ofReal.mul
    ((tailPow_measurable _).comp ((hu.comp measurable_fst |>.div_const _).prodMk
      (measurable_snd.sub measurable_fst)))

lemma middleKernel_measurable (a : ℝ) : Measurable (uncurry (middleKernel a)) := by
  have hm : MeasurableSet {z : ℝ × ℝ | |z.2 - z.1| ≤ radius z.1 / 2} :=
    measurableSet_le (measurable_snd.sub measurable_fst).abs ((radius_measurable.comp measurable_fst).div_const _)
  exact Measurable.ite hm (tailKernel_measurable (scale_measurable a) a) measurable_const

lemma farKernel_measurable (a : ℝ) : Measurable (uncurry (farKernel a)) :=
  tailKernel_measurable radius_measurable a

lemma nearKernel_row (a x : ℝ) : (∫⁻ y, nearKernel a x y) ≤ 4 := by
  let R := scale a x
  have hp := scale_pos a x
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (prefactor a x) * nearPow R (y - x) :=
      lintegral_mono fun y ↦ mul_le_mul' le_rfl (nearPow_mono (by dsimp [R]; linarith))
    _ = ENNReal.ofReal (prefactor a x) * ∫⁻ t, nearPow R t := by
      have hm : Measurable (fun y : ℝ ↦ nearPow R (y - x)) := measurable_near R (measurable_id.sub_const x)
      rw [lintegral_const_mul _ hm, lintegral_translate (nearPow R) x]
    _ = 4 := by
      rw [nearPow_mass hp, ← ENNReal.ofReal_mul (prefactor_nonneg a x)]
      unfold prefactor
      rw [← mul_left_comm, inv_mul_cancel₀ (Real.sqrt_pos.2 hp).ne', mul_one]
      norm_num

lemma nearKernel_column {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (y : ℝ) :
    (∫⁻ x, nearKernel a x y) ≤ 8 := by
  let R := scale a y
  have hp := scale_pos a y
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (2 * prefactor a y) * nearPow R (y - x) := by
      apply lintegral_mono
      intro x
      by_cases ht : |y - x| ≤ scale a x / 2
      · have h := scale_comparable ha ha' (ht.trans (div_le_div_of_nonneg_right (scale_le_radius ha' _) (by norm_num)))
        have hr : scale a x / 2 ≤ R := by dsimp [R]; linarith [h.2]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (prefactor_le_two_mul h.1)) (nearPow_mono hr)
      · simp [nearKernel, nearPow, ht]
    _ = ENNReal.ofReal (2 * prefactor a y) * ∫⁻ t, nearPow R t := by
      have hm : Measurable (fun x : ℝ ↦ nearPow R (y - x)) := measurable_near R (measurable_const.sub measurable_id)
      rw [lintegral_const_mul _ hm, lintegral_about (nearPow R) y]
    _ = 8 := by
      rw [nearPow_mass hp, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (prefactor_nonneg a y))]
      unfold prefactor
      have hS := (Real.sqrt_pos.2 hp).ne'
      calc
        _ = ENNReal.ofReal (8 * ((√(scale a y))⁻¹ * √(scale a y))) := by congr 1; ring
        _ = _ := by rw [inv_mul_cancel₀ hS, mul_one]; norm_num

lemma middleKernel_mass (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (2 * √r) * (∫⁻ y, tailPow (-(3 / 2)) (r / 4) y) = 16 := by
  rw [tailPow_quarter_mass hr, ← ENNReal.ofReal_mul (by positivity)]
  have hS := (Real.sqrt_pos.2 hr).ne'
  calc
    _ = ENNReal.ofReal 16 := by congr 1; field_simp; norm_num
    _ = _ := by norm_num

lemma middleKernel_row {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (x : ℝ) :
    (∫⁻ y, middleKernel a x y) ≤ 16 := by
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (2 * √(scale a x)) * tailPow (-(3 / 2)) (scale a x / 4) (y - x) := by
      apply lintegral_mono
      intro y
      by_cases ht : |y - x| ≤ radius x / 2
      · simp only [middleKernel, if_pos ht]
        have h := (scale_comparable ha ha' ht).1
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (tailPow_antimono _ (by linarith [scale_pos a x]))
        calc
          _ ≤ prefactor a x * (2 * scale a x) := mul_le_mul_of_nonneg_left h (prefactor_nonneg a x)
          _ = _ := by rw [← mul_left_comm, prefactor_mul_scale]
      · simp [middleKernel, ht]
    _ = _ := by
      have hm : Measurable (fun y : ℝ ↦ tailPow (-(3 / 2)) (scale a x / 4) (y - x)) :=
        measurable_tail _ _ (measurable_id.sub_const x)
      rw [lintegral_const_mul _ hm, lintegral_translate (tailPow _ _) x,
        middleKernel_mass _ (scale_pos a x)]

lemma middleKernel_column {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (y : ℝ) :
    (∫⁻ x, middleKernel a x y) ≤ 16 := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (2 * √(scale a y)) * tailPow (-(3 / 2)) (scale a y / 4) (y - x) := by
      apply lintegral_mono
      intro x
      by_cases ht : |y - x| ≤ radius x / 2
      · simp only [middleKernel, if_pos ht]
        have h := (scale_comparable ha ha' ht).1
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (tailPow_antimono _ (by linarith))
        calc
          _ ≤ (2 * prefactor a y) * scale a y :=
            mul_le_mul_of_nonneg_right (prefactor_le_two_mul h) (scale_pos a y).le
          _ = _ := by rw [mul_assoc, prefactor_mul_scale]
      · simp [middleKernel, ht]
    _ = _ := by
      have hm : Measurable (fun x : ℝ ↦ tailPow (-(3 / 2)) (scale a y / 4) (y - x)) :=
        measurable_tail _ _ (measurable_const.sub measurable_id)
      rw [lintegral_const_mul _ hm, lintegral_about (tailPow _ _) y,
        middleKernel_mass _ (scale_pos a y)]

lemma prefactor_sq (a x : ℝ) : prefactor a x ^ 2 = radius x ^ (-a) := by
  rw [prefactor, inv_pow, Real.sq_sqrt (scale_pos a x).le, scale, Real.rpow_neg (radius_pos x).le]

lemma farKernel_sq_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (x y : ℝ) :
    farKernel a x y ^ 2 ≤ ENNReal.ofReal (9 * radius x ^ (-a)) *
      tailPow (2 * a - 3) (radius x / 2) (y - x) := by
  by_cases h : radius x / 2 < |y - x|
  · have ht : 0 < |y - x| := (by linarith [radius_pos x] : 0 < radius x / 2).trans h
    have hy : radius y ≤ 3 * |y - x| := by linarith [radius_le_add x y]
    have hb : scale a y ≤ 3 * |y - x| ^ a := by
      calc
        _ ≤ (3 * |y - x|) ^ a := Real.rpow_le_rpow (radius_pos y).le hy ha
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num) ht.le]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
          simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (3 : ℝ) by norm_num) ha'
    have hq : (|y - x| ^ (-(3 / 2) : ℝ)) ^ 2 = |y - x| ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      norm_num
    have hA : 0 ≤ prefactor a x * scale a y := mul_nonneg (prefactor_nonneg _ _) (scale_pos _ _).le
    have hB : 0 ≤ 9 * radius x ^ (-a) := mul_nonneg (by norm_num) (Real.rpow_nonneg (radius_pos x).le _)
    simp only [farKernel, tailPow, if_pos h]
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_pow (mul_nonneg hA (Real.rpow_nonneg ht.le _)),
      ← ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = radius x ^ (-a) * (scale a y ^ 2 * |y - x| ^ (-3 : ℝ)) := by
        rw [mul_pow, mul_pow, prefactor_sq, hq, mul_assoc]
      _ ≤ radius x ^ (-a) * ((3 * |y - x| ^ a) ^ 2 * |y - x| ^ (-3 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (radius_pos x).le _)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (scale_pos _ _).le hb _) (Real.rpow_nonneg ht.le _)
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (|y - x| ^ a) 2, ← Real.rpow_mul ht.le]
        have he : a * 2 + (-3) = 2 * a - 3 := by ring
        rw [← he, Real.rpow_add ht]
        ring
  · simp [farKernel, tailPow, h]

noncomputable def farConstant (a : ℝ) : ℝ := 18 / ((2 - 2 * a) * (2 : ℝ) ^ (2 * a - 2))

lemma farConstant_pos {a : ℝ} (ha : a < 1) : 0 < farConstant a :=
  div_pos (by norm_num) (mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _))

lemma farKernel_sq_integral {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (x : ℝ) :
    (∫⁻ y, farKernel a x y ^ 2) ≤ ENNReal.ofReal (farConstant a * radius x ^ (a - 2)) := by
  let r := radius x
  have hr : 0 < r := radius_pos x
  have h₀ : 0 ≤ 9 * r ^ (-a) := mul_nonneg (by norm_num) (Real.rpow_nonneg hr.le _)
  have hExp : 2 * a - 3 < -1 := by linarith
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (9 * r ^ (-a)) * tailPow (2 * a - 3) (r / 2) (y - x) :=
      lintegral_mono (farKernel_sq_le ha ha'.le x)
    _ = _ := by
      have hm : Measurable (fun y : ℝ ↦ tailPow (2 * a - 3) (r / 2) (y - x)) :=
        measurable_tail _ _ (measurable_id.sub_const x)
      rw [lintegral_const_mul _ hm, lintegral_translate (tailPow _ _) x,
        tailPow_mass hExp (by positivity), show 2 * a - 3 + 1 = 2 * a - 2 by ring]
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul h₀]
      congr 1
      have hd' : 2 - 2 * a ≠ 0 := by linarith
      have hpow : (2 : ℝ) ^ (2 * a - 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      change (9 * r ^ (-a)) * (2 * (-(r / 2) ^ (2 * a - 2) / (2 * a - 2))) =
        farConstant a * r ^ (a - 2)
      have hneg : -(r / 2) ^ (2 * a - 2) / (2 * a - 2) = (r / 2) ^ (2 * a - 2) / (2 - 2 * a) := by
        rw [show 2 - 2 * a = -(2 * a - 2) by ring, div_neg, neg_div]
      rw [hneg, Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2), farConstant,
        show a - 2 = (-a) + (2 * a - 2) by ring, Real.rpow_add hr]
      field_simp [hd', hpow]
      ring

lemma farKernel_hilbertSchmidt {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    (∫⁻ x, ∫⁻ y, farKernel a x y ^ 2) < ⊤ := by
  have hi : IntegrableOn (fun t : ℝ ↦ (t + 1) ^ (a - 2)) (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith) (by norm_num)
  have hin : Integrable (fun x : ℝ ↦ radius x ^ (a - 2)) := by
    have h := (integrable_fun_norm_addHaar (volume : Measure ℝ) (f := fun t : ℝ ↦ (t + 1) ^ (a - 2))).2
    simpa [radius, Real.norm_eq_abs, add_comm] using h (by simpa using hi)
  have hnn : 0 ≤ᵐ[volume] (fun x : ℝ ↦ farConstant a * radius x ^ (a - 2)) :=
    ae_of_all _ fun x ↦ mul_nonneg (farConstant_pos ha').le (Real.rpow_nonneg (radius_pos x).le _)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (farConstant a * radius x ^ (a - 2)) := lintegral_mono (farKernel_sq_integral ha ha')
    _ < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hin.const_mul _) hnn]
      exact ENNReal.ofReal_lt_top

lemma lintegral_near_split {F : ℝ → ℝ≥0∞} (hF : Measurable F) (h₀ : F 0 = 0) (r : ℝ) :
    (∫⁻ t in {t : ℝ | |t| ≤ r}, F t) =
      (∫⁻ t in Ioc 0 r, F t) + ∫⁻ t in Ioc 0 r, F (-t) := by
  let s : Set ℝ := {t | |t| ≤ r}
  let q : Set ℝ := Ioc 0 r
  have hs : MeasurableSet s := measurableSet_le measurable_abs measurable_const
  have hq : MeasurableSet q := measurableSet_Ioc
  have hsplit (t : ℝ) : s.indicator F t = q.indicator F t + (q.indicator (fun z ↦ F (-z))) (-t) := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hn : t ∉ q := fun hz ↦ (not_lt_of_ge ht.le) hz.1
      rw [indicator_of_notMem hn, zero_add]
      by_cases ht' : |t| ≤ r
      · have hq' : -t ∈ q := ⟨by linarith, by simpa [abs_of_neg ht] using ht'⟩
        rw [indicator_of_mem (show t ∈ s from ht'), indicator_of_mem hq', neg_neg]
      · have hq' : -t ∉ q := fun hz ↦ ht' (by simpa [abs_of_neg ht] using hz.2)
        rw [indicator_of_notMem (show t ∉ s from ht'), indicator_of_notMem hq']
    · simp [s, q, h₀]
    · have hn : -t ∉ q := fun hz ↦ by linarith [hz.1]
      rw [indicator_of_notMem hn, add_zero]
      by_cases ht' : |t| ≤ r
      · have hq' : t ∈ q := ⟨ht, by simpa [abs_of_pos ht] using ht'⟩
        rw [indicator_of_mem (show t ∈ s from ht'), indicator_of_mem hq']
      · have hq' : t ∉ q := fun hz ↦ ht' (by simpa [abs_of_pos ht] using hz.2)
        rw [indicator_of_notMem (show t ∉ s from ht'), indicator_of_notMem hq']
  rw [← lintegral_indicator hs]
  simp_rw [hsplit]
  rw [lintegral_add_left (hF.indicator hq), lintegral_neg_eq_self
    (f := q.indicator (fun t ↦ F (-t))) (μ := volume),
    lintegral_indicator hq, lintegral_indicator hq]

lemma lintegral_rpow_from {s : ℝ} (hs : 0 < s) :
    (∫⁻ t in Ici s, ENNReal.ofReal (t ^ (-(3 / 2) : ℝ))) = ENNReal.ofReal (2 * s ^ (-(1 / 2) : ℝ)) := by
  have ht : Ici s =ᵐ[volume] Ioi s := Ioi_ae_eq_Ici.symm
  rw [Measure.restrict_congr_set ht]
  have hi := integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) hs
  have hnn : ∀ᵐ t ∂volume.restrict (Ioi s), 0 ≤ t ^ (-(3 / 2) : ℝ) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hs.le.trans ht.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_Ioi_rpow_of_lt (by norm_num) hs,
    show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num]
  congr 1
  ring

lemma interval_diff_norm {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal ‖f 0 - f t‖ ≤ ∫⁻ s in Ioc 0 t, ‖deriv f s‖ₑ := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hi : IntervalIntegrable (fun s ↦ ‖deriv f s‖) volume 0 t := hcont.norm.intervalIntegrable 0 t
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le ht hf.continuous.continuousOn
    (hf.differentiable (by norm_num)).differentiableOn (ae_of_all _ fun _ _ ↦ le_rfl) hi
  rw [norm_sub_rev] at h
  rw [intervalIntegral.integral_of_le ht] at h
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hi
  have hnon : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] (fun s : ℝ ↦ ‖deriv f s‖) :=
    ae_of_all _ (fun _ ↦ norm_nonneg _)
  have hn := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_eq_lintegral_ofReal hi' hnon] at hn
  simpa only [ofReal_norm] using hn

lemma local_plus {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (r : ℝ) :
    (∫⁻ t in Ioc 0 r, ENNReal.ofReal (kernel t) * ‖f 0 - f t‖ₑ) ≤
      2 * ∫⁻ s in Ioc 0 r, ENNReal.ofReal (|s| ^ (-(1 / 2) : ℝ)) * ‖deriv f s‖ₑ := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 r)
  let G (t s : ℝ) := ENNReal.ofReal (kernel t) *
    (Iic t).indicator (fun z ↦ ‖deriv f z‖ₑ) s
  have hf' : Measurable (fun s ↦ ‖deriv f s‖ₑ) := (hf.continuous_deriv (by norm_num)).measurable.enorm
  have hm : Measurable (uncurry G) := by
    change Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (kernel z.1) *
      (if z.2 ≤ z.1 then ‖deriv f z.2‖ₑ else 0))
    exact ((kernel_measurable.comp measurable_fst).ennreal_ofReal).mul
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst) (hf'.comp measurable_snd) measurable_const)
  have hs₁ (t : ℝ) (ht : t ∈ Ioc 0 r) :
      (∫⁻ s in Ioc 0 t, ‖deriv f s‖ₑ) = ∫⁻ s, (Iic t).indicator (fun z ↦ ‖deriv f z‖ₑ) s ∂μ := by
    have hset : Iic t ∩ Ioc 0 r = Ioc 0 t := by
      ext z
      simp only [mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun hz ↦ ⟨hz.2.1, hz.1⟩, fun hz ↦ ⟨hz.2, hz.1, hz.2.trans ht.2⟩⟩
    dsimp [μ]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hset]
  have hs₂ (s : ℝ) : (∫⁻ t, G t s ∂μ) =
      (∫⁻ t, (Ici s).indicator (fun z ↦ ENNReal.ofReal (kernel z)) t ∂μ) * ‖deriv f s‖ₑ := by
    have hm' : Measurable ((Ici s).indicator fun z ↦ ENNReal.ofReal (kernel z)) :=
      kernel_measurable.ennreal_ofReal.indicator measurableSet_Ici
    rw [← lintegral_mul_const _ hm']
    exact lintegral_congr fun t ↦ by by_cases h : s ≤ t <;> simp [G, h]
  calc
    _ ≤ ∫⁻ t, (∫⁻ s, G t s ∂μ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      have hm' : Measurable ((Iic t).indicator fun z ↦ ‖deriv f z‖ₑ) := hf'.indicator measurableSet_Iic
      have hD := interval_diff_norm hf ht.1.le
      rw [hs₁ t ht] at hD
      rw [show (fun s ↦ G t s) = fun s ↦ ENNReal.ofReal (kernel t) *
          (Iic t).indicator (fun z ↦ ‖deriv f z‖ₑ) s from rfl, lintegral_const_mul _ hm']
      gcongr
      simpa only [ofReal_norm] using hD
    _ = ∫⁻ s, (∫⁻ t, G t s ∂μ) ∂μ := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ _ := by
      have hm' : Measurable (fun s : ℝ ↦ ENNReal.ofReal (|s| ^ (-(1 / 2) : ℝ)) * ‖deriv f s‖ₑ) :=
        (measurable_abs.pow_const _).ennreal_ofReal.mul hf'
      rw [← lintegral_const_mul _ hm']
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      rw [hs₂]
      have hs' : 0 < s := hs.1
      have hh : (∫⁻ t, (Ici s).indicator (fun z ↦ ENNReal.ofReal (kernel z)) t ∂μ) ≤
          ENNReal.ofReal (2 * s ^ (-(1 / 2) : ℝ)) := by
        dsimp [μ]
        rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
        have hInt : Ici s ∩ Ioc 0 r ⊆ Ici s := inter_subset_left
        refine (lintegral_mono' (Measure.restrict_mono hInt le_rfl) le_rfl).trans ?_
        rw [← lintegral_rpow_from hs']
        exact le_of_eq (setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
          rw [kernel, abs_of_pos (hs'.trans_le ht)])
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at hh
      rw [abs_of_pos hs', ← mul_assoc]
      exact mul_le_mul' hh le_rfl

lemma local_symmetric {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (r : ℝ) :
    (∫⁻ t in {t : ℝ | |t| ≤ r}, ENNReal.ofReal (kernel t) * ‖f 0 - f t‖ₑ) ≤
      2 * ∫⁻ s in {s : ℝ | |s| ≤ r}, ENNReal.ofReal (|s| ^ (-(1 / 2) : ℝ)) * ‖deriv f s‖ₑ := by
  let F : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (kernel t) * ‖f 0 - f t‖ₑ
  let H : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (|t| ^ (-(1 / 2) : ℝ)) * ‖deriv f t‖ₑ
  have hF : Measurable F := kernel_measurable.ennreal_ofReal.mul
    (measurable_const.sub hf.continuous.measurable).enorm
  have hH : Measurable H := (measurable_abs.pow_const _).ennreal_ofReal.mul
    (hf.continuous_deriv (by norm_num)).measurable.enorm
  have hF0 : F 0 = 0 := by simp [F]
  have hH0 : H 0 = 0 := by simp [H]
  change (∫⁻ t in {t : ℝ | |t| ≤ r}, F t) ≤ 2 * ∫⁻ t in {t : ℝ | |t| ≤ r}, H t
  rw [lintegral_near_split hF hF0, lintegral_near_split hH hH0, mul_add]
  apply add_le_add (local_plus hf r)
  have hneg : ContDiff ℝ 1 (fun t : ℝ ↦ f (-t)) := hf.comp contDiff_id.neg
  have hder (t : ℝ) : deriv (fun z : ℝ ↦ f (-z)) t = -deriv f (-t) := by
    exact (((hf.differentiable (by norm_num) _).hasDerivAt.scomp t (hasDerivAt_id t).neg).deriv.trans (by simp))
  have h := local_plus hneg r
  simpa only [F, H, neg_zero, kernel_neg, hder, enorm_neg, abs_neg] using h

noncomputable def bump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma bump_support : Function.support (bump : ℝ → ℝ) = Set.Ioo 1 2 := by
  rw [bump.support_eq]
  ext x
  change |x - 3 / 2| < (1 / 2 : ℝ) ↔ 1 < x ∧ x < 2
  constructor <;> intro h
  · exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  · exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

noncomputable def bumpMass : ℝ := ∫ x, bump x

lemma bumpMass_pos : 0 < bumpMass := by
  apply (integral_pos_iff_support_of_nonneg (fun _ ↦ bump.nonneg)
    (bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport)).2
  rw [bump_support, Real.volume_Ioo]
  norm_num

noncomputable def atomReal (u L m : ℝ) (x : ℝ) : ℝ := m * bump ((x - u) / L)

noncomputable def atom (u L m : ℝ) (x : ℝ) : ℂ := atomReal u L m x

lemma atom_nonneg (u L : ℝ) {m : ℝ} (hm : 0 ≤ m) (x : ℝ) : 0 ≤ atomReal u L m x :=
  mul_nonneg hm bump.nonneg

lemma atomReal_smooth (u L m : ℝ) : ContDiff ℝ ∞ (atomReal u L m) :=
  contDiff_const.mul (bump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

lemma atom_smooth (u L m : ℝ) : ContDiff ℝ ∞ (atom u L m) :=
  Complex.ofRealCLM.contDiff.comp (atomReal_smooth u L m)

lemma atom_support {u L m : ℝ} (hL : 0 < L) :
    Function.support (atom u L m) ⊆ Icc (u + L) (u + 2 * L) := by
  intro x hx
  have hb : (x - u) / L ∈ Function.support (bump : ℝ → ℝ) := by
    intro hz
    change atom u L m x ≠ 0 at hx
    exact hx (by simp [atom, atomReal, show bump ((x - u) / L) = 0 by simpa using hz])
  rw [bump_support] at hb
  exact ⟨by linarith [(lt_div_iff₀ hL).mp hb.1], by linarith [(div_lt_iff₀ hL).mp hb.2]⟩

lemma atom_tsupport {u L m : ℝ} (hL : 0 < L) :
    tsupport (atom u L m) ⊆ Icc (u + L) (u + 2 * L) :=
  closure_minimal (atom_support hL) isClosed_Icc

lemma atom_compact {u L m : ℝ} (hL : 0 < L) : HasCompactSupport (atom u L m) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (atom_tsupport hL)

lemma deriv_atom {u L m x : ℝ} :
    deriv (atom u L m) x = ((m / L * deriv (bump : ℝ → ℝ) ((x - u) / L) : ℝ) : ℂ) := by
  have hSmooth : ContDiff ℝ 1 (bump : ℝ → ℝ) := bump.contDiff
  have hd : HasDerivAt (bump : ℝ → ℝ) (deriv (bump : ℝ → ℝ) ((x - u) / L)) ((x - u) / L) :=
    (hSmooth.differentiable (by norm_num) _).hasDerivAt
  have hline := ((hasDerivAt_id x).sub_const u).div_const L
  have hreal := (hd.scomp x hline).const_mul m
  have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal).deriv
  change deriv (fun t ↦ ((m * bump ((t - u) / L) : ℝ) : ℂ)) x = _
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, smul_eq_mul, one_div,
    div_eq_mul_inv, mul_assoc, one_mul, id_eq] using h

lemma atom_real_integral {u L m : ℝ} (hL : 0 < L) :
    (∫ x, atomReal u L m x) = m * (L * bumpMass) := by
  unfold atomReal
  rw [integral_const_mul]
  have h := integral_add_right_eq_self (-u) (μ := (volume : Measure ℝ))
    (f := fun x ↦ bump (x / L))
  simp only [← sub_eq_add_neg] at h
  rw [h, Measure.integral_comp_div (fun t ↦ bump t) L, abs_of_pos hL, smul_eq_mul, bumpMass]

lemma real_energy_eq {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : MemLp f 2 volume) :
    energy volume (fun x ↦ ‖f x‖ₑ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  unfold energy
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x ↦ sq_nonneg ‖f x‖)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma atom_sq_integral {u L m : ℝ} (hL : 0 < L) :
    (∫ x, ‖atom u L m x‖ ^ 2) = m ^ 2 * (L * ∫ x, bump x ^ 2) := by
  simp only [atom, atomReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [integral_const_mul]
  have h := integral_add_right_eq_self (-u) (μ := (volume : Measure ℝ))
    (f := fun x ↦ bump (x / L) ^ 2)
  simp only [← sub_eq_add_neg] at h
  rw [h, Measure.integral_comp_div (fun t ↦ bump t ^ 2) L, abs_of_pos hL, smul_eq_mul]

lemma deriv_atom_sq_integral {u L m : ℝ} (hL : 0 < L) :
    (∫ x, ‖deriv (atom u L m) x‖ ^ 2) = (m / L) ^ 2 * (L * ∫ x, deriv (bump : ℝ → ℝ) x ^ 2) := by
  simp only [deriv_atom, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [integral_const_mul]
  have h := integral_add_right_eq_self (-u) (μ := (volume : Measure ℝ))
    (f := fun x ↦ deriv (bump : ℝ → ℝ) (x / L) ^ 2)
  simp only [← sub_eq_add_neg] at h
  rw [h, Measure.integral_comp_div (fun t ↦ deriv (bump : ℝ → ℝ) t ^ 2) L, abs_of_pos hL, smul_eq_mul]

lemma integral_kernel_at_zero (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : ℝ) (hx : f x = 0) :
    normalization • halfFourier (fun y ↦ (f y : ℂ)) x = -((∫ y, kernel (y - x) * f y : ℝ) : ℂ) := by
  have hs : ContDiff ℝ ∞ (fun y ↦ (f y : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hh : HasCompactSupport (fun y ↦ (f y : ℂ)) := hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  rw [halfFourier_kernel_of_compact hs hh]
  calc
    _ = ∫ y, -((kernel (y - x) * f y : ℝ) : ℂ) := by
      apply integral_congr_ae
      refine ae_of_all _ fun y ↦ ?_
      change kernel (y - x) • ((f x : ℂ) - (f y : ℂ)) = -((kernel (y - x) * f y : ℝ) : ℂ)
      rw [hx, Complex.ofReal_zero, zero_sub, smul_neg, Complex.real_smul, Complex.ofReal_mul]
    _ = _ := by rw [integral_neg, integral_complex_ofReal]

lemma integrable_kernel_at_zero (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : ℝ) (hx : f x = 0) : Integrable (fun y ↦ kernel (y - x) * f y) := by
  let F := hc.toSchwartzMap hf
  have h := integrable_one_sided_difference F x
  change Integrable (fun t ↦ kernel t • (f x - f (x + t))) at h
  have hh := (measurePreserving_add_right (volume : Measure ℝ) (-x)).integrable_comp_of_integrable h.neg
  have hEq (y : ℝ) : x + (y + -x) = y := by ring
  have hv : (fun y : ℝ ↦ -(kernel (y + -x) • (f x - f (x + (y + -x))))) =
      fun y ↦ kernel (y - x) * f y := by
    funext y
    rw [hEq, hx, zero_sub, smul_neg, neg_neg, smul_eq_mul, ← sub_eq_add_neg]
  change Integrable (fun y ↦ -(kernel (y + -x) • (f x - f (x + (y + -x))))) at hh
  rwa [hv] at hh

lemma lower_kernel_of_atom {u L m x d : ℝ} (hL : 0 < L) (hm : 0 ≤ m)
    (hx : x ∉ Icc (u + L) (u + 2 * L))
    (hBound : ∀ y ∈ Icc (u + L) (u + 2 * L), |y - x| ≤ d) :
    d ^ (-(3 / 2) : ℝ) * (m * (L * bumpMass)) ≤ ∫ y, kernel (y - x) * atomReal u L m y := by
  have hComp : HasCompactSupport (atomReal u L m) := by
    have he : Function.support (atomReal u L m) = Function.support (atom u L m) := by
      ext y; simp [atom, Function.mem_support]
    simpa only [HasCompactSupport, tsupport, he] using atom_compact (u := u) (m := m) hL
  have hz : atomReal u L m x = 0 := by
    suffices h : atom u L m x = 0 by simpa [atom] using h
    exact notMem_support.mp (fun h ↦ hx (atom_support hL h))
  rw [← atom_real_integral hL, ← integral_const_mul]
  apply integral_mono
  · exact (((atomReal_smooth u L m).continuous.integrable_of_hasCompactSupport hComp).const_mul _)
  · exact integrable_kernel_at_zero _ (atomReal_smooth u L m) hComp x hz
  · intro y
    by_cases hy : atomReal u L m y = 0
    · simp [hy]
    have hy' : y ∈ Icc (u + L) (u + 2 * L) := atom_support hL (by simpa [Function.mem_support, atom] using hy)
    have hxy : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr (fun he ↦ hx (he ▸ hy')))
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hxy (hBound y hy') (by norm_num))
      (atom_nonneg u L hm y)

noncomputable def japaneseWeight (a x : ℝ) : ℝ := (1 + x ^ 2) ^ (-a / 2)

noncomputable def radiusWeight (a x : ℝ) : ℝ := radius x ^ (-a)

lemma japaneseWeight_eq_sqrt (a x : ℝ) : japaneseWeight a x = (√(1 + x ^ 2)) ^ (-a) := by
  rw [japaneseWeight, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

lemma japaneseWeight_pos (a x : ℝ) : 0 < japaneseWeight a x := Real.rpow_pos_of_pos (by positivity) _

lemma radiusWeight_pos (a x : ℝ) : 0 < radiusWeight a x := Real.rpow_pos_of_pos (radius_pos x) _

lemma radiusWeight_measurable (a : ℝ) : Measurable (radiusWeight a) := radius_measurable.pow_const _

lemma radiusWeight_eq_inv_scale (a x : ℝ) : radiusWeight a x = (scale a x)⁻¹ :=
  Real.rpow_neg (radius_pos x).le _

lemma radiusWeight_half (a x : ℝ) : radiusWeight (a / 2) x = prefactor a x := by
  rw [radiusWeight, prefactor, scale, Real.sqrt_eq_rpow, ← Real.rpow_mul (radius_pos x).le,
    ← Real.rpow_neg (radius_pos x).le]
  congr 1
  ring

lemma weight_compare {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    radiusWeight a x ≤ japaneseWeight a x ∧ japaneseWeight a x ≤ (2 : ℝ) ^ a * radiusWeight a x := by
  have hj : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h₁ : √(1 + x ^ 2) ≤ radius x := by
    have h := Real.sqrt_le_sqrt (show 1 + x ^ 2 ≤ (radius x) ^ 2 by
      unfold radius
      nlinarith [sq_abs x, abs_nonneg x])
    simpa [Real.sqrt_sq (radius_pos x).le] using h
  have h₂ : radius x ≤ 2 * √(1 + x ^ 2) := by
    have h1 : 1 ≤ √(1 + x ^ 2) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + x ^ 2 by nlinarith [sq_nonneg x])
    have h2 : |x| ≤ √(1 + x ^ 2) := by
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (show x ^ 2 ≤ 1 + x ^ 2 by linarith)
    dsimp [radius]; linarith
  rw [japaneseWeight_eq_sqrt, radiusWeight]
  refine ⟨Real.rpow_le_rpow_of_nonpos hj h₁ (neg_nonpos.mpr ha), ?_⟩
  have h := Real.rpow_le_rpow_of_nonpos (radius_pos x) h₂ (neg_nonpos.mpr ha)
  rw [Real.mul_rpow (by norm_num) hj.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hp : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) _
  have hh := mul_le_mul_of_nonneg_left h hp.le
  rwa [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at hh

def AdmissibleFor (w : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ C : ℝ≥0, 0 < C ∧ ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    eLpNorm (fun x ↦ w b x • halfFourier f x) 2 volume ≤
      (C : ℝ≥0∞) * (eLpNorm (deriv f) 2 volume + eLpNorm (fun x ↦ w a x • f x) 2 volume)

lemma weighted_normTwo {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (f : ℝ → ℂ) :
    eLpNorm (fun x ↦ w x • f x) 2 volume = normTwo volume (fun x ↦ ENNReal.ofReal (w x) * ‖f x‖ₑ) := by
  rw [← normTwo_enorm]
  congr 1
  funext x
  rw [enorm_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hw x)]

lemma weighted_norm_le {w v : ℝ → ℝ} {c : ℝ≥0} (hw : ∀ x, 0 ≤ w x)
    (hv : ∀ x, 0 ≤ v x) (hc : ∀ x, w x ≤ (c : ℝ) * v x) (f : ℝ → ℂ) :
    eLpNorm (fun x ↦ w x • f x) 2 volume ≤ (c : ℝ≥0∞) * eLpNorm (fun x ↦ v x • f x) 2 volume := by
  rw [← show ‖(c : ℝ)‖ₑ = (c : ℝ≥0∞) by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal]]
  rw [← eLpNorm_const_smul]
  apply eLpNorm_mono
  intro x
  change ‖w x • f x‖ ≤ ‖(c : ℝ) • (v x • f x)‖
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw x), abs_of_nonneg (hv x),
    abs_of_nonneg c.coe_nonneg, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)

lemma admissible_comparison {w v : ℝ → ℝ → ℝ} {a b : ℝ} {L M : ℝ≥0}
    (hw : ∀ a x, 0 ≤ w a x) (hv : ∀ a x, 0 ≤ v a x) (hL : 0 < L) (hM : 1 ≤ M)
    (hleft : ∀ x, v b x ≤ (L : ℝ) * w b x) (hright : ∀ x, w a x ≤ (M : ℝ) * v a x) :
    AdmissibleFor w a b → AdmissibleFor v a b := by
  rintro ⟨C, hC, h⟩
  refine ⟨L * C * M, mul_pos (mul_pos hL hC) (zero_lt_one.trans_le hM), ?_⟩
  intro f hf hc
  have hcM : (1 : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by exact_mod_cast hM
  let A := eLpNorm (deriv f) 2 volume
  let B := eLpNorm (fun x ↦ v a x • f x) 2 volume
  calc
    _ ≤ (L : ℝ≥0∞) * eLpNorm (fun x ↦ w b x • halfFourier f x) 2 volume :=
      weighted_norm_le (hv b) (hw b) hleft _
    _ ≤ (L : ℝ≥0∞) * ((C : ℝ≥0∞) * (A + (M : ℝ≥0∞) * B)) := by
      gcongr
      exact (h f hf hc).trans (by gcongr; exact weighted_norm_le (hw a) (hv a) hright _)
    _ ≤ (L : ℝ≥0∞) * ((C : ℝ≥0∞) * ((M : ℝ≥0∞) * (A + B))) := by
      have hh : A + (M : ℝ≥0∞) * B ≤ (M : ℝ≥0∞) * (A + B) := by
        rw [mul_add]
        have hA : A ≤ (M : ℝ≥0∞) * A := by
          simpa only [one_mul] using mul_le_mul' hcM (le_refl A)
        exact add_le_add hA le_rfl
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hh)
    _ = _ := by simp only [ENNReal.coe_mul, mul_assoc, A, B]

lemma admissible_japanese_iff_radius {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AdmissibleFor japaneseWeight a b ↔ AdmissibleFor radiusWeight a b := by
  have hp (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _
  have hn (x : ℝ) (hx : 0 ≤ x) : 1 ≤ (2 : ℝ) ^ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hx
  have hr (a x : ℝ) := (radiusWeight_pos a x).le
  have hj (a x : ℝ) := (japaneseWeight_pos a x).le
  constructor
  · refine admissible_comparison hj hr (L := 1) (M := ⟨(2 : ℝ) ^ a, (hp a).le⟩)
      (by norm_num) (by exact hn a ha) ?_ ?_
    · exact fun x ↦ by simpa using (weight_compare hb x).1
    · exact fun x ↦ (weight_compare ha x).2
  · refine admissible_comparison hr hj (L := ⟨(2 : ℝ) ^ b, (hp b).le⟩) (M := 1)
      (by exact hp b) le_rfl ?_ ?_
    · exact fun x ↦ (weight_compare hb x).2
    · exact fun x ↦ by simpa using (weight_compare ha x).1

lemma local_shifted {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (x r : ℝ) :
    (∫⁻ y in {y : ℝ | |y - x| ≤ r}, ENNReal.ofReal (kernel (y - x)) * ‖f x - f y‖ₑ) ≤
      2 * ∫⁻ y, nearPow r (y - x) * ‖deriv f y‖ₑ := by
  let g : ℝ → ℂ := fun t ↦ f (x + t)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_const.add contDiff_id)
  have hd (t : ℝ) : deriv g t = deriv f (x + t) := by
    exact (((hf.differentiable (by norm_num) _).hasDerivAt.scomp t
      ((hasDerivAt_id t).const_add x)).deriv.trans (by simp))
  have hs : MeasurableSet {t : ℝ | |t| ≤ r} := measurableSet_le measurable_abs measurable_const
  have hxs : MeasurableSet {y : ℝ | |y - x| ≤ r} :=
    measurableSet_le (measurable_id.sub_const x).abs measurable_const
  have ht := local_symmetric hg r
  rw [← lintegral_indicator hs, ← lintegral_indicator hs] at ht
  rw [← lintegral_indicator hxs]
  let F : ℝ → ℝ≥0∞ := {t : ℝ | |t| ≤ r}.indicator
    (fun t ↦ ENNReal.ofReal (kernel t) * ‖g 0 - g t‖ₑ)
  let H : ℝ → ℝ≥0∞ := {t : ℝ | |t| ≤ r}.indicator
    (fun t ↦ ENNReal.ofReal (|t| ^ (-(1 / 2) : ℝ)) * ‖deriv g t‖ₑ)
  change (∫⁻ t, F t) ≤ 2 * ∫⁻ t, H t at ht
  rw [← lintegral_translate F x, ← lintegral_translate H x] at ht
  have hF : (fun y : ℝ ↦ F (y - x)) = {y : ℝ | |y - x| ≤ r}.indicator
      (fun y ↦ ENNReal.ofReal (kernel (y - x)) * ‖f x - f y‖ₑ) := by
    funext y
    have hy : x + (y - x) = y := by ring
    unfold F g
    by_cases hp : |y - x| ≤ r <;> simp [hp, hy]
  have hH : (fun y : ℝ ↦ H (y - x)) = (fun y ↦ nearPow r (y - x) * ‖deriv f y‖ₑ) := by
    funext y
    have hy : x + (y - x) = y := by ring
    unfold H nearPow
    by_cases hp : |y - x| ≤ r <;> simp [hp, hd, hy]
  rw [hF, hH] at ht
  exact ht

lemma weighted_local_bound {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (a x : ℝ) :
    ENNReal.ofReal (prefactor a x) * (∫⁻ y in {y : ℝ | |y - x| ≤ scale a x / 2},
      ENNReal.ofReal (kernel (y - x)) * ‖f x - f y‖ₑ) ≤
        2 * kernelApply volume (nearKernel a) (fun y ↦ ‖deriv f y‖ₑ) x := by
  let H := fun y : ℝ ↦ nearPow (scale a x / 2) (y - x) * ‖deriv f y‖ₑ
  have hm : Measurable H := (measurable_near _ (measurable_id.sub_const x)).mul
    (hf.continuous_deriv (by norm_num)).measurable.enorm
  have hnd : kernelApply volume (nearKernel a) (fun y ↦ ‖deriv f y‖ₑ) x =
      ENNReal.ofReal (prefactor a x) * ∫⁻ y, H y := by
    rw [← lintegral_const_mul _ hm]
    exact lintegral_congr fun y ↦ by simp only [nearKernel, H]; rw [mul_assoc]
  rw [hnd, ← mul_left_comm]
  exact mul_le_mul' le_rfl (local_shifted hf x _)

lemma point_mass_tail (a x : ℝ) :
    ENNReal.ofReal (prefactor a x) * (∫⁻ y, tailPow (-(3 / 2)) (scale a x / 2) (y - x)) ≤
      8 * ENNReal.ofReal (radiusWeight a x) := by
  have h₀ := scale_pos a x
  have hR : scale a x / 4 ≤ scale a x / 2 := by linarith
  calc
    _ ≤ ENNReal.ofReal (prefactor a x) * (∫⁻ y, tailPow (-(3 / 2)) (scale a x / 4) (y - x)) :=
      mul_le_mul' le_rfl (lintegral_mono fun _ ↦ tailPow_antimono _ hR)
    _ = _ := by
      rw [lintegral_translate (tailPow _ _) x, tailPow_quarter_mass h₀,
        ← ENNReal.ofReal_mul (prefactor_nonneg _ _), ← ENNReal.ofReal_ofNat (n := 8),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      change prefactor a x * (8 / √(scale a x)) = 8 * radiusWeight a x
      rw [div_eq_mul_inv, ← show prefactor a x = (√(scale a x))⁻¹ from rfl, ← mul_left_comm,
        ← pow_two, prefactor_sq, radiusWeight]

lemma tail_decompose {a : ℝ} (ha : a ≤ 1) (x y : ℝ) (u : ℝ≥0∞) :
    ENNReal.ofReal (prefactor a x) * (tailPow (-(3 / 2)) (scale a x / 2) (y - x) * u) =
      middleKernel a x y * (ENNReal.ofReal (radiusWeight a y) * u) +
      farKernel a x y * (ENNReal.ofReal (radiusWeight a y) * u) := by
  have hcoef : ENNReal.ofReal (prefactor a x * scale a y) * ENNReal.ofReal (radiusWeight a y) =
      ENNReal.ofReal (prefactor a x) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (prefactor_nonneg a x) (scale_pos a y).le), mul_assoc,
      radiusWeight_eq_inv_scale, mul_inv_cancel₀ (scale_pos a y).ne', mul_one]
  have hrew (k : ℝ≥0∞) : ENNReal.ofReal (prefactor a x) * (k * u) =
      (ENNReal.ofReal (prefactor a x * scale a y) * k) * (ENNReal.ofReal (radiusWeight a y) * u) := by
    rw [← hcoef]
    ac_rfl
  by_cases hm : |y - x| ≤ radius x / 2
  · have hfar : ¬ radius x / 2 < |y - x| := not_lt_of_ge hm
    simp only [middleKernel, if_pos hm, farKernel, show tailPow (-(3 / 2)) (radius x / 2) (y - x) = 0
      by simp [tailPow, hfar], mul_zero, zero_mul, add_zero]
    exact hrew _
  · have hfar : radius x / 2 < |y - x| := lt_of_not_ge hm
    have ht : scale a x / 2 < |y - x| :=
      (div_le_div_of_nonneg_right (scale_le_radius ha _) (by norm_num)).trans_lt hfar
    have hEq : tailPow (-(3 / 2)) (scale a x / 2) (y - x) = tailPow (-(3 / 2)) (radius x / 2) (y - x) := by
      simp [tailPow, hfar, ht]
    simp only [middleKernel, if_neg hm, zero_mul, zero_add, farKernel, hEq]
    exact hrew _

lemma pointwise_estimate {a : ℝ} (ha : a ≤ 1) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : ℝ) :
    ENNReal.ofReal normalization * (ENNReal.ofReal (prefactor a x) * ‖halfFourier f x‖ₑ) ≤
      2 * kernelApply volume (nearKernel a) (fun y ↦ ‖deriv f y‖ₑ) x +
      (8 * (ENNReal.ofReal (radiusWeight a x) * ‖f x‖ₑ) +
        (kernelApply volume (middleKernel a) (fun y ↦ ENNReal.ofReal (radiusWeight a y) * ‖f y‖ₑ) x +
          kernelApply volume (farKernel a) (fun y ↦ ENNReal.ofReal (radiusWeight a y) * ‖f y‖ₑ) x)) := by
  let s : Set ℝ := {y | |y - x| ≤ scale a x / 2}
  let J : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (kernel (y - x)) * ‖f x - f y‖ₑ
  let T : ℝ → ℝ≥0∞ := fun y ↦ tailPow (-(3 / 2)) (scale a x / 2) (y - x)
  let W : ℝ≥0∞ := ENNReal.ofReal (prefactor a x)
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (radiusWeight a y) * ‖f y‖ₑ
  have hs : MeasurableSet s := measurableSet_le (measurable_id.sub_const x).abs measurable_const
  have hT : Measurable T := measurable_tail _ _ (measurable_id.sub_const x)
  have hF : Measurable (fun y ↦ ‖f y‖ₑ) := hf.continuous.measurable.enorm
  have hg : Measurable g := (radiusWeight_measurable a).ennreal_ofReal.mul hF
  have hNear := weighted_local_bound (hf.of_le (by norm_num)) a x
  have hI : (∫⁻ y, J y) = (∫⁻ y in s, J y) + ∫⁻ y in sᶜ, J y := (lintegral_add_compl J hs).symm
  have hTail : (∫⁻ y in sᶜ, J y) ≤ (∫⁻ y, T y) * ‖f x‖ₑ + ∫⁻ y, T y * ‖f y‖ₑ := by
    rw [← lintegral_mul_const _ hT, ← lintegral_add_left (hT.mul_const _), ← lintegral_indicator hs.compl]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ s
    · simp [hy]
    · have hy' : scale a x / 2 < |y - x| := lt_of_not_ge hy
      simp only [indicator_of_mem (mem_compl hy), T, tailPow, if_pos hy', J, kernel, ← mul_add]
      exact mul_le_mul' le_rfl enorm_sub_le
  have hTailF : W * (∫⁻ y, T y * ‖f y‖ₑ) =
      kernelApply volume (middleKernel a) g x + kernelApply volume (farKernel a) g x := by
    have hProd : Measurable (fun y ↦ T y * ‖f y‖ₑ) := hT.mul hF
    rw [← lintegral_const_mul _ hProd]
    have he (y : ℝ) : W * (T y * ‖f y‖ₑ) = middleKernel a x y * g y + farKernel a x y * g y :=
      tail_decompose ha x y _
    simp_rw [he]
    have hm : Measurable (fun y : ℝ ↦ middleKernel a x y * g y) :=
      ((middleKernel_measurable a).comp (measurable_const.prodMk measurable_id)).mul hg
    exact lintegral_add_left hm _
  have hTerm := mul_le_mul' (point_mass_tail a x) (le_refl ‖f x‖ₑ)
  have hFourier := halfFourier_kernel_of_compact hf hc x
  calc
    _ = W * ‖normalization • halfFourier f x‖ₑ := by
      have hn : ‖normalization‖ₑ = ENNReal.ofReal normalization := by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos normalization_pos]
      rw [enorm_smul, hn]
      exact mul_left_comm _ _ _
    _ ≤ W * (∫⁻ y, J y) := by
      rw [hFourier]
      gcongr
      calc
        _ ≤ ∫⁻ y, ‖kernel (y - x) • (f x - f y)‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = _ := by
          apply lintegral_congr
          intro y
          have hn : ‖kernel (y - x)‖ₑ = ENNReal.ofReal (kernel (y - x)) := by
            rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _)]
          rw [enorm_smul, hn]
    _ = W * (∫⁻ y in s, J y) + W * (∫⁻ y in sᶜ, J y) := by rw [hI, mul_add]
    _ ≤ _ := by
      apply add_le_add hNear
      have hh := mul_le_mul' (le_refl W) hTail
      rw [mul_add, ← mul_assoc, hTailF] at hh
      exact hh.trans (add_le_add (by simpa only [g, W, T, mul_assoc] using hTerm) le_rfl)

lemma sufficient_endpoint {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    AdmissibleFor radiusWeight a (a / 2) := by
  let n := ENNReal.ofReal normalization
  let F := (∫⁻ x, ∫⁻ y, farKernel a x y ^ 2) ^ (1 / 2 : ℝ)
  let K : ℝ≥0∞ := 2 * (32 : ℝ≥0∞) ^ (1 / 2 : ℝ) + (8 + ((256 : ℝ≥0∞) ^ (1 / 2 : ℝ) + F))
  have hn0 : n ≠ 0 := (ENNReal.ofReal_pos.2 normalization_pos).ne'
  have hnTop : n ≠ ⊤ := ENNReal.ofReal_ne_top
  have hFTop : F ≠ ⊤ := by
    dsimp [F]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (farKernel_hilbertSchmidt ha ha').ne
  have hKTop : K ≠ ⊤ := by
    dsimp [K]
    finiteness
  have hK0 : K ≠ 0 := by
    have h : (8 : ℝ≥0∞) ≤ K := by
      calc
        _ ≤ 8 + ((256 : ℝ≥0∞) ^ (1 / 2 : ℝ) + F) := le_add_of_nonneg_right zero_le
        _ ≤ _ := le_add_of_nonneg_left zero_le
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) h)
  have hC := (ENNReal.div_lt_top hKTop hn0).ne
  refine ⟨(K / n).toNNReal, ?_, ?_⟩
  · exact ENNReal.toNNReal_pos_iff.2 ⟨ENNReal.div_pos_iff.2 ⟨hK0, hnTop⟩, hC.lt_top⟩
  intro f hf hc
  let d : ℝ → ℝ≥0∞ := fun y ↦ ‖deriv f y‖ₑ
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (radiusWeight a y) * ‖f y‖ₑ
  let l : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (prefactor a y) * ‖halfFourier f y‖ₑ
  let N := kernelApply volume (nearKernel a) d
  let M := kernelApply volume (middleKernel a) g
  let H := kernelApply volume (farKernel a) g
  have hd : Measurable d := (hf.continuous_deriv (by norm_num)).measurable.enorm
  have hg : Measurable g := (radiusWeight_measurable a).ennreal_ofReal.mul hf.continuous.measurable.enorm
  have hl : Measurable l := (prefactor_measurable a).ennreal_ofReal.mul
    (halfFourier_measurable hf hc).enorm
  have hN := kernelApply_measurable (nearKernel_measurable a) hd (ν := volume)
  have hM := kernelApply_measurable (middleKernel_measurable a) hg (ν := volume)
  have hH := kernelApply_measurable (farKernel_measurable a) hg (ν := volume)
  have bN : normTwo volume N ≤ (32 : ℝ≥0∞) ^ (1 / 2 : ℝ) * normTwo volume d := by
    apply normTwo_le_of_energy_le
    convert energy_schur (nearKernel_measurable a) hd (nearKernel_row a) (nearKernel_column ha ha'.le) using 2
    norm_num
  have bM : normTwo volume M ≤ (256 : ℝ≥0∞) ^ (1 / 2 : ℝ) * normTwo volume g := by
    apply normTwo_le_of_energy_le
    convert energy_schur (middleKernel_measurable a) hg (middleKernel_row ha ha'.le)
      (middleKernel_column ha ha'.le) using 2
    norm_num
  have bH : normTwo volume H ≤ F * normTwo volume g :=
    normTwo_le_of_energy_le (energy_hilbertSchmidt (farKernel_measurable a) hg)
  let N₂ : ℝ → ℝ≥0∞ := fun x ↦ 2 * N x
  let g₈ : ℝ → ℝ≥0∞ := fun x ↦ 8 * g x
  have hN₂ : Measurable N₂ := hN.const_mul _
  have hg₈ : Measurable g₈ := hg.const_mul _
  let A := normTwo volume d
  let B := normTwo volume g
  have h0 : n * normTwo volume l ≤ K * (A + B) := by
    rw [← normTwo_const_mul hl n]
    calc
      _ ≤ normTwo volume (N₂ + (g₈ + (M + H))) := normTwo_mono (pointwise_estimate ha'.le hf hc)
      _ ≤ normTwo volume N₂ + (normTwo volume g₈ + (normTwo volume M + normTwo volume H)) := by
        exact (normTwo_add_le hN₂ (hg₈.add (hM.add hH))).trans
          (add_le_add le_rfl ((normTwo_add_le hg₈ (hM.add hH)).trans (add_le_add le_rfl (normTwo_add_le hM hH))))
      _ ≤ (2 * (32 : ℝ≥0∞) ^ (1 / 2 : ℝ)) * A +
          (8 + ((256 : ℝ≥0∞) ^ (1 / 2 : ℝ) + F)) * B := by
        change normTwo volume (fun x ↦ 2 * N x) + (normTwo volume (fun x ↦ 8 * g x) +
          (normTwo volume M + normTwo volume H)) ≤ _
        rw [normTwo_const_mul hN, normTwo_const_mul hg, add_mul, add_mul, mul_assoc]
        exact add_le_add (mul_le_mul' le_rfl bN) (add_le_add le_rfl (add_le_add bM bH))
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul' (le_add_of_nonneg_right zero_le) le_rfl)
          (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl)
  rw [weighted_normTwo (fun x ↦ (radiusWeight_pos _ x).le), weighted_normTwo (fun x ↦ (radiusWeight_pos _ x).le),
    ← normTwo_enorm, ENNReal.coe_toNNReal hC]
  simp_rw [radiusWeight_half]
  have h := mul_le_mul' (le_refl n⁻¹) h0
  rw [ENNReal.inv_mul_cancel_left hn0 hnTop] at h
  change normTwo volume l ≤ (K / n) * (A + B)
  simpa only [div_eq_mul_inv, ← mul_assoc, mul_comm n⁻¹ K] using h

lemma sufficient {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : a / 2 ≤ b) :
    AdmissibleFor radiusWeight a b := by
  obtain ⟨C, hC, h⟩ := sufficient_endpoint ha ha'
  refine ⟨C, hC, fun f hf hc ↦ ?_⟩
  apply le_trans _ (h f hf hc)
  apply eLpNorm_mono
  intro x
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (radiusWeight_pos _ _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (radius_ge x) (neg_le_neg hb)) (norm_nonneg _)

noncomputable def bumpL2 : ℝ := √(∫ x, bump x ^ 2)

noncomputable def bumpDerivL2 : ℝ := √(∫ x, deriv (bump : ℝ → ℝ) x ^ 2)

lemma bumpL2_nonneg : 0 ≤ bumpL2 := Real.sqrt_nonneg _

lemma bumpDerivL2_nonneg : 0 ≤ bumpDerivL2 := Real.sqrt_nonneg _

lemma eLp_eq_sqrt_integral {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume = ENNReal.ofReal (√(∫ x, ‖f x‖ ^ 2)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
  simp only [Real.rpow_two, Real.sqrt_eq_rpow, one_div]

lemma atom_norm {u L m : ℝ} (hL : 0 < L) (hm : 0 ≤ m) :
    eLpNorm (atom u L m) 2 volume = ENNReal.ofReal (m * √L * bumpL2) := by
  rw [eLp_eq_sqrt_integral ((atom_smooth u L m).continuous.memLp_of_hasCompactSupport (atom_compact hL)),
    atom_sq_integral hL, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm, Real.sqrt_mul hL.le, mul_assoc, bumpL2]

lemma deriv_atom_norm {u L m : ℝ} (hL : 0 < L) (hm : 0 ≤ m) :
    eLpNorm (deriv (atom u L m)) 2 volume = ENNReal.ofReal ((m / L) * √L * bumpDerivL2) := by
  have hcont := (atom_smooth u L m).continuous_deriv (by norm_num)
  rw [eLp_eq_sqrt_integral (hcont.memLp_of_hasCompactSupport (atom_compact hL).deriv),
    deriv_atom_sq_integral hL, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hm hL.le),
    Real.sqrt_mul hL.le, mul_assoc, bumpDerivL2]

lemma weighted_atom_norm_le {a u L m R : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (hm : 0 ≤ m)
    (hR : 0 < R) (hRX : R ≤ u + L) :
    eLpNorm (fun x ↦ radiusWeight a x • atom u L m x) 2 volume ≤
      ENNReal.ofReal (R ^ (-a) * (m * √L * bumpL2)) := by
  have hp := Real.rpow_nonneg hR.le (-a)
  rw [ENNReal.ofReal_mul hp, ← atom_norm (u := u) hL hm, ← show ‖R ^ (-a)‖ₑ = ENNReal.ofReal (R ^ (-a)) by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hp], ← eLpNorm_const_smul]
  apply eLpNorm_mono
  intro x
  by_cases hx : atom u L m x = 0
  · change ‖radiusWeight a x • atom u L m x‖ ≤ ‖(R ^ (-a)) • atom u L m x‖
    simp [hx]
  have hs : x ∈ Icc (u + L) (u + 2 * L) := atom_support hL hx
  have hxr : R ≤ radius x := by
    unfold radius
    linarith [le_abs_self x, hRX.trans hs.1]
  change ‖radiusWeight a x • atom u L m x‖ ≤ ‖R ^ (-a) • atom u L m x‖
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (radiusWeight_pos a x), abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR hxr (neg_nonpos.mpr ha)) (norm_nonneg _)

lemma eLp_lower_Icc (f : ℝ → ℂ) {u v c : ℝ} (huv : u ≤ v) (hc : 0 ≤ c)
    (h : ∀ x ∈ Icc u v, c ≤ ‖f x‖) :
    ENNReal.ofReal (c * √(v - u)) ≤ eLpNorm f 2 volume := by
  have hE : ENNReal.ofReal c ^ (2 : ℕ) * ENNReal.ofReal (v-u) ≤ energy volume (fun x ↦ ‖f x‖ₑ) := by
    calc
      _ = ∫⁻ _ in Icc u v, ENNReal.ofReal c ^ (2 : ℕ) := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      _ ≤ ∫⁻ x in Icc u v, ‖f x‖ₑ ^ 2 := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
        rw [← ofReal_norm]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (h x hx)) _
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  rw [← normTwo_enorm, normTwo]
  apply le_trans _ (ENNReal.rpow_le_rpow hE (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr huv) (by norm_num),
    Real.sqrt_eq_rpow, ENNReal.ofReal_mul hc]

lemma norm_kernel_at_zero (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (x : ℝ) (hx : f x = 0) :
    normalization * ‖halfFourier (fun y ↦ (f y : ℂ)) x‖ = ∫ y, kernel (y - x) * f y := by
  have hh := congrArg norm (integral_kernel_at_zero f hf hc x hx)
  have hnn : 0 ≤ ∫ y, kernel (y - x) * f y := integral_nonneg (fun y : ℝ ↦ mul_nonneg (kernel_nonneg (y-x)) (hn y))
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos normalization_pos, norm_neg, Complex.norm_real,
    abs_of_nonneg hnn] using hh

lemma atomReal_compact {u L m : ℝ} (hL : 0 < L) : HasCompactSupport (atomReal u L m) := by
  have he : Function.support (atomReal u L m) = Function.support (atom u L m) := by
    ext y
    simp [atom, Function.mem_support]
  simpa only [HasCompactSupport, tsupport, he] using atom_compact (u := u) (m := m) hL

lemma atomReal_zero {u L m x : ℝ} (hL : 0 < L) (hx : x ∉ Icc (u + L) (u + 2 * L)) :
    atomReal u L m x = 0 := by
  suffices h : atom u L m x = 0 by simpa [atom] using h
  exact notMem_support.mp (fun h ↦ hx (atom_support hL h))

lemma tail_coefficient {L : ℝ} (hL : 0 < L) :
    (2 * L) ^ (-(3 / 2) : ℝ) * L = (2 : ℝ) ^ (-(3 / 2) : ℝ) * (√L)⁻¹ := by
  rw [Real.mul_rpow (by norm_num) hL.le, mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_neg hL.le]
  congr 1
  calc
    _ = L ^ (-(3 / 2) : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hL]; norm_num

noncomputable def tailGain : ℝ := ((2 : ℝ) ^ (-(3 / 2) : ℝ) * bumpMass) / normalization

lemma tailGain_pos : 0 < tailGain :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) bumpMass_pos) normalization_pos

lemma atom_away_lower {u L m x : ℝ} (hL : 0 < L) (hm : 0 ≤ m)
    (hx : x ∉ Icc (u + L) (u + 2 * L)) (hBound : ∀ y ∈ Icc (u + L) (u + 2 * L), |y - x| ≤ 2 * L) :
    tailGain * (m / √L) ≤ ‖halfFourier (atom u L m) x‖ := by
  have h := lower_kernel_of_atom hL hm hx hBound
  rw [← norm_kernel_at_zero _ (atomReal_smooth u L m) (atomReal_compact hL) (atom_nonneg u L hm) x
    (atomReal_zero hL hx)] at h
  have hs := (Real.sqrt_pos.2 hL).ne'
  apply (mul_le_mul_iff_of_pos_left normalization_pos).1
  have he : normalization * (tailGain * (m / √L)) =
      (2 * L) ^ (-(3 / 2) : ℝ) * (m * (L * bumpMass)) := by
    unfold tailGain
    calc
      _ = m * bumpMass * ((2 : ℝ) ^ (-(3 / 2) : ℝ) * (√L)⁻¹) := by field_simp [normalization_pos.ne']
      _ = _ := by rw [← tail_coefficient hL]; ring
  rw [he]
  exact h

noncomputable def shiftedGain (b : ℝ) : ℝ := (3 : ℝ) ^ (-b) * tailGain / √2

lemma shiftedGain_pos (b : ℝ) : 0 < shiftedGain b :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) tailGain_pos) (Real.sqrt_pos.2 (by norm_num))

lemma atom_shifted_test {a b R : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hR : 2 ≤ R) :
    let L := R ^ a
    let f := atom R L 1
    ENNReal.ofReal (shiftedGain b * R ^ (-b)) ≤
        eLpNorm (fun x ↦ radiusWeight b x • halfFourier f x) 2 volume ∧
      eLpNorm (deriv f) 2 volume + eLpNorm (fun x ↦ radiusWeight a x • f x) 2 volume ≤
        ENNReal.ofReal ((bumpDerivL2 + bumpL2) / √L) := by
  let L := R ^ a
  let f := atom R L 1
  have hR0 : 0 < R := by linarith
  have hL : 0 < L := Real.rpow_pos_of_pos hR0 _
  have hs := Real.sqrt_pos.2 hL
  have hLR : L ≤ R := by
    simpa [L] using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ R by linarith) ha'
  have hweight (x) (hx : x ∈ Icc R (R + L / 2)) : (3 * R) ^ (-b) ≤ radiusWeight b x := by
    have hxr : radius x ≤ 3 * R := by
      rw [radius, abs_of_pos (hR0.trans_le hx.1)]
      linarith [hx.2]
    exact Real.rpow_le_rpow_of_nonpos (radius_pos x) hxr (neg_nonpos.mpr hb)
  have hl (x) (hx : x ∈ Icc R (R + L / 2)) :
      (3 * R) ^ (-b) * (tailGain * (1 / √L)) ≤ ‖radiusWeight b x • halfFourier f x‖ := by
    have hout : x ∉ Icc (R + L) (R + 2 * L) := by
      intro hIn
      linarith [hIn.1, hx.2]
    have h := atom_away_lower hL zero_le_one hout (fun y hy ↦ by
      rw [abs_of_nonneg (by linarith [hy.1, hx.2] : 0 ≤ y - x)]
      linarith [hy.2, hx.1])
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (radiusWeight_pos _ _)]
    exact mul_le_mul (hweight x hx) h (by positivity [tailGain_pos]) (radiusWeight_pos _ _).le
  constructor
  · have h := eLp_lower_Icc (fun x ↦ radiusWeight b x • halfFourier f x)
      (show R ≤ R + L / 2 by linarith) (by positivity [tailGain_pos]) hl
    have hh : (3 * R) ^ (-b) * (tailGain * (1 / √L)) * √(R + L / 2 - R) =
        shiftedGain b * R ^ (-b) := by
      rw [show R + L / 2 - R = L / 2 by ring, Real.sqrt_div hL.le,
        Real.mul_rpow (by norm_num) hR0.le, shiftedGain]
      field_simp [hs.ne', (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
    rwa [hh] at h
  · have hd := deriv_atom_norm (u := R) hL (m := 1) zero_le_one
    have hf := weighted_atom_norm_le ha hL (m := 1) zero_le_one hR0 (show R ≤ R + L by linarith)
    have h₁ : (1 / L) * √L = (√L)⁻¹ := by
      field_simp [hs.ne', hL.ne']
      nlinarith [Real.sq_sqrt hL.le]
    have h₂ : R ^ (-a) * (1 * √L * bumpL2) = bumpL2 / √L := by
      rw [Real.rpow_neg hR0.le]
      change L⁻¹ * (1 * √L * bumpL2) = _
      field_simp [hs.ne', hL.ne']
      nlinarith [congrArg (fun z : ℝ ↦ bumpL2 * z) (Real.sq_sqrt hL.le)]
    rw [h₁, mul_comm, ← div_eq_mul_inv] at hd
    rw [h₂] at hf
    change eLpNorm (deriv (atom R L 1)) 2 volume + _ ≤ _
    rw [hd, add_div, ENNReal.ofReal_add (div_nonneg bumpDerivL2_nonneg hs.le) (div_nonneg bumpL2_nonneg hs.le)]
    exact add_le_add le_rfl hf

lemma necessary_small {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (h : AdmissibleFor radiusWeight a b) : a / 2 ≤ b := by
  obtain ⟨C, hCpos, hC⟩ := h
  let B := (C : ℝ) * (bumpDerivL2 + bumpL2)
  have hB : 0 ≤ B := mul_nonneg C.coe_nonneg (add_nonneg bumpDerivL2_nonneg bumpL2_nonneg)
  have hp (R : ℝ) (hR : 2 ≤ R) : shiftedGain b * R ^ (a / 2 - b) ≤ B := by
    let L := R ^ a
    have hR0 : 0 < R := by linarith
    have hL : 0 < L := Real.rpow_pos_of_pos hR0 _
    obtain ⟨hLow, hUp⟩ := atom_shifted_test ha ha' hb hR
    have hEst := hC (atom R L 1) (atom_smooth _ _ _) (atom_compact hL)
    have h := hLow.trans (hEst.trans (mul_le_mul' le_rfl hUp))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h
    have hh := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ (C : ℝ) * ((bumpDerivL2 + bumpL2) / √L) by
      exact mul_nonneg C.coe_nonneg (div_nonneg (add_nonneg bumpDerivL2_nonneg bumpL2_nonneg) (Real.sqrt_nonneg _)))).1 h
    have hL' : √L = R ^ (a / 2) := by
      dsimp [L]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR0.le]
      congr 1
      ring
    rw [hL', ← mul_div_assoc] at hh
    have hpow : 0 < R ^ (a / 2) := Real.rpow_pos_of_pos hR0 _
    have hhh := (le_div_iff₀ hpow).1 hh
    calc
      _ = (shiftedGain b * R ^ (-b)) * R ^ (a / 2) := by
        rw [mul_assoc, ← Real.rpow_add hR0]; congr 2; ring
      _ ≤ _ := hhh
  by_contra! hb'
  have hlarge : ∀ᶠ R : ℝ in atTop, B / shiftedGain b < R ^ (a / 2 - b) :=
    (tendsto_rpow_atTop (y := a / 2 - b) (by linarith)).eventually (eventually_gt_atTop _)
  obtain ⟨R, hR, hR'⟩ := ((eventually_ge_atTop (2 : ℝ)).and hlarge).exists
  exact (not_lt_of_ge (hp R hR)) (by
    have h := (div_lt_iff₀ (shiftedGain_pos b)).1 hR'
    simpa [mul_comm] using h)

lemma pointwise_sq_sum {ι : Type*} (s : Finset ι) (V : ι → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → V i = 0 ∨ V j = 0) :
    ‖∑ i ∈ s, V i‖ₑ ^ 2 = ∑ i ∈ s, ‖V i‖ₑ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hh := ih (fun i hi k hk hne ↦ h i (mem_insert_of_mem hi) k (mem_insert_of_mem hk) hne)
    rw [sum_insert hj, sum_insert hj]
    by_cases hz : V j = 0
    · simpa [hz] using hh
    · have hTail (i : ι) (hi : i ∈ s) : V i = 0 :=
        (h j (mem_insert_self _ _) i (mem_insert_of_mem hi) (fun he ↦ hj (he ▸ hi))).resolve_left hz
      rw [sum_eq_zero hTail, add_zero, sum_eq_zero fun i hi ↦ by simp [hTail i hi], add_zero]

lemma energy_sum_disjoint {ι : Type*} (s : Finset ι) (V : ι → ℝ → ℂ)
    (hM : ∀ i ∈ s, Continuous (V i))
    (h : ∀ x i, i ∈ s → ∀ j ∈ s, i ≠ j → V i x = 0 ∨ V j x = 0) :
    energy volume (fun x ↦ ‖∑ i ∈ s, V i x‖ₑ) = ∑ i ∈ s, energy volume (fun x ↦ ‖V i x‖ₑ) := by
  unfold energy
  simp_rw [pointwise_sq_sum s _ (h _)]
  exact lintegral_finsetSum s (fun i hi ↦ (hM i hi).measurable.enorm.pow_const (2 : ℕ))

lemma norm_sum_disjoint {ι : Type*} (s : Finset ι) (V : ι → ℝ → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i ∈ s, Continuous (V i))
    (h : ∀ x i, i ∈ s → ∀ j ∈ s, i ≠ j → V i x = 0 ∨ V j x = 0)
    (hn : ∀ i ∈ s, eLpNorm (V i) 2 volume ≤ ENNReal.ofReal c) :
    eLpNorm (fun x ↦ ∑ i ∈ s, V i x) 2 volume ≤ ENNReal.ofReal (√(s.card : ℝ) * c) := by
  have hE (i : ι) (hi : i ∈ s) : energy volume (fun x ↦ ‖V i x‖ₑ) ≤ ENNReal.ofReal c ^ (2 : ℕ) := by
    have hh := pow_le_pow_left' (hn i hi) 2
    rw [← normTwo_enorm, normTwo, sq_sqrt_ennreal] at hh
    exact hh
  have hE' : energy volume (fun x ↦ ‖∑ i ∈ s, V i x‖ₑ) ≤
      (ENNReal.ofReal (√(s.card : ℝ) * c)) ^ (2 : ℕ) := by
    rw [energy_sum_disjoint s V hM h]
    calc
      _ ≤ ∑ _ ∈ s, ENNReal.ofReal c ^ (2 : ℕ) := sum_le_sum hE
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (s.card : ℝ))]
  rw [← normTwo_enorm, normTwo]
  apply (ENNReal.rpow_le_rpow hE' (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

noncomputable def ringRadius (j : ℕ) : ℝ := (4 : ℝ) ^ (j + 1)

lemma ringRadius_ge (j : ℕ) : 4 ≤ ringRadius j := by
  rw [ringRadius, pow_succ]
  have h : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  linarith

lemma ringRadius_pos (j : ℕ) : 0 < ringRadius j := (by norm_num : (0 : ℝ) < 4).trans_le (ringRadius_ge j)

lemma ringRadius_mono : Monotone ringRadius := by
  intro i j h
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma ringRadius_gap {i j : ℕ} (h : i < j) : 2 * ringRadius i < ringRadius j := by
  have hu : ringRadius (i + 1) ≤ ringRadius j := ringRadius_mono (by omega)
  have ht : ringRadius (i + 1) = ringRadius i * 4 := by unfold ringRadius; rw [pow_succ]
  linarith [ringRadius_pos i]

lemma disjoint_rings {i j : ℕ} (h : i ≠ j) {x : ℝ} (hi : x ∈ Icc (ringRadius i) (2 * ringRadius i)) :
    x ∉ Icc (ringRadius j) (2 * ringRadius j) := by
  intro hj
  rcases lt_or_gt_of_ne h with h | h
  · exact (not_lt_of_ge (hj.1.trans hi.2)) (ringRadius_gap h)
  · exact (not_lt_of_ge (hi.1.trans hj.2)) (ringRadius_gap h)

noncomputable def ringPiece (j : ℕ) : ℝ → ℂ := atom 0 (ringRadius j) (√(ringRadius j))

noncomputable def ringPieceReal (j : ℕ) : ℝ → ℝ := atomReal 0 (ringRadius j) (√(ringRadius j))

lemma ringPiece_smooth (j : ℕ) : ContDiff ℝ ∞ (ringPiece j) := atom_smooth _ _ _

lemma ringPiece_tsupport (j : ℕ) : tsupport (ringPiece j) ⊆ Icc (ringRadius j) (2 * ringRadius j) := by
  simpa only [ringPiece, zero_add] using atom_tsupport (u := 0) (m := √(ringRadius j)) (ringRadius_pos j)

lemma ringPiece_deriv_bound (j : ℕ) : eLpNorm (deriv (ringPiece j)) 2 volume = ENNReal.ofReal bumpDerivL2 := by
  rw [ringPiece, deriv_atom_norm (ringRadius_pos j) (Real.sqrt_nonneg _)]
  congr 1
  have h : √(ringRadius j) / ringRadius j * √(ringRadius j) = 1 := by
    field_simp [(ringRadius_pos j).ne']
    nlinarith [Real.sq_sqrt (ringRadius_pos j).le]
  rw [h, one_mul]

lemma ringPiece_weight_bound {a : ℝ} (ha : 1 ≤ a) (j : ℕ) :
    eLpNorm (fun x ↦ radiusWeight a x • ringPiece j x) 2 volume ≤ ENNReal.ofReal bumpL2 := by
  let R := ringRadius j
  have hR : 0 < R := ringRadius_pos j
  have h := weighted_atom_norm_le (u := 0) (m := √R) (R := R) (zero_le_one.trans ha) hR
    (Real.sqrt_nonneg _) hR (by simp)
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have he : √R * √R = R := by nlinarith [Real.sq_sqrt hR.le]
  rw [he, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right ?_ bumpL2_nonneg).trans_eq (one_mul _)
  have hA : R ^ (-a) ≤ R⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (show 1 ≤ R by have := ringRadius_ge j; dsimp [R]; linarith)
      (neg_le_neg ha)
  simpa [inv_mul_cancel₀ hR.ne'] using mul_le_mul_of_nonneg_right hA hR.le

noncomputable def ringSumReal (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range n, ringPieceReal j x

noncomputable def ringSum (n : ℕ) (x : ℝ) : ℂ := ∑ j ∈ range n, ringPiece j x

lemma ringSum_cast (n : ℕ) : (fun x ↦ (ringSumReal n x : ℂ)) = ringSum n := by
  funext x
  simp [ringSumReal, ringSum, ringPieceReal, ringPiece, atom]

lemma ringSumReal_smooth (n : ℕ) : ContDiff ℝ ∞ (ringSumReal n) :=
  ContDiff.sum (fun _ _ ↦ atomReal_smooth _ _ _)

lemma ringSum_smooth (n : ℕ) : ContDiff ℝ ∞ (ringSum n) := ContDiff.sum (fun j _ ↦ ringPiece_smooth j)

lemma ringSumReal_compact (n : ℕ) : HasCompactSupport (ringSumReal n) := by
  apply isCompact_Icc.of_isClosed_subset (s := Icc 0 (2 * ringRadius n)) isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hx'
  apply hx
  apply sum_eq_zero
  intro j hj
  apply atomReal_zero (ringRadius_pos j)
  intro hjx
  have hR := ringRadius_mono (show j ≤ n from (mem_range.mp hj).le)
  exact hx' ⟨by linarith [hjx.1, ringRadius_pos j], by linarith [hjx.2]⟩

lemma ringSum_compact (n : ℕ) : HasCompactSupport (ringSum n) := by
  rw [← ringSum_cast]
  exact (ringSumReal_compact n).comp_left (g := Complex.ofReal) Complex.ofReal_zero

lemma ringSumReal_nonneg (n : ℕ) (x : ℝ) : 0 ≤ ringSumReal n x :=
  sum_nonneg fun _ _ ↦ atom_nonneg _ _ (Real.sqrt_nonneg _) x

lemma ringPieceReal_zero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (j : ℕ) : ringPieceReal j x = 0 := by
  apply atomReal_zero (ringRadius_pos j)
  intro hh
  linarith [hh.1, hx.2, ringRadius_ge j]

lemma ringSumReal_zero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) : ringSumReal n x = 0 :=
  sum_eq_zero fun j _ ↦ ringPieceReal_zero hx j

lemma ringSum_lower {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-b) * tailGain * n) ≤
      eLpNorm (fun x ↦ radiusWeight b x • halfFourier (ringSum n) x) 2 volume := by
  have hc : 0 ≤ (2 : ℝ) ^ (-b) * tailGain * n := by positivity [tailGain_pos]
  have h := eLp_lower_Icc (fun x ↦ radiusWeight b x • halfFourier (ringSum n) x)
    (u := 0) (v := 1) zero_le_one hc ?_
  · simpa using h
  · intro x hx
    have hsum := norm_kernel_at_zero _ (ringSumReal_smooth n) (ringSumReal_compact n)
      (ringSumReal_nonneg n) x (ringSumReal_zero hx n)
    rw [ringSum_cast] at hsum
    have hIn (j) : Integrable (fun y ↦ kernel (y - x) * ringPieceReal j y) :=
      integrable_kernel_at_zero _ (atomReal_smooth _ _ _) (atomReal_compact (ringRadius_pos j)) x
        (ringPieceReal_zero hx j)
    have hTerm (j) : normalization * tailGain ≤ ∫ y, kernel (y - x) * ringPieceReal j y := by
      let R := ringRadius j
      have hR := ringRadius_pos j
      have hh := atom_away_lower (u := 0) (m := √R) hR (Real.sqrt_nonneg _) (x := x)
        (fun h ↦ by linarith [h.1, hx.2, ringRadius_ge j])
        (fun y hy ↦ by
          rw [abs_of_nonneg (by linarith [hy.1, hx.2, ringRadius_ge j] : 0 ≤ y - x)]
          linarith [hx.1, hy.2])
      rw [div_self (Real.sqrt_pos.2 hR).ne', mul_one] at hh
      change normalization * tailGain ≤ ∫ y, kernel (y - x) * atomReal 0 R (√R) y
      rw [← norm_kernel_at_zero _ (atomReal_smooth _ _ _) (atomReal_compact hR)
        (atom_nonneg _ _ (Real.sqrt_nonneg R)) x (ringPieceReal_zero hx j)]
      exact mul_le_mul_of_nonneg_left hh normalization_pos.le
    rw [show (fun y ↦ kernel (y - x) * ringSumReal n y) =
      fun y ↦ ∑ j ∈ range n, kernel (y - x) * ringPieceReal j y from by
        funext y; rw [ringSumReal, mul_sum], integral_finsetSum _ (fun j _ ↦ hIn j)] at hsum
    have hTail : tailGain * n ≤ ‖halfFourier (ringSum n) x‖ := by
      apply (mul_le_mul_iff_of_pos_left normalization_pos).1
      rw [hsum]
      calc
        _ = ∑ _ ∈ range n, normalization * tailGain := by simp [sum_const, mul_comm, mul_assoc]
        _ ≤ _ := sum_le_sum fun j _ ↦ hTerm j
    have hW : (2 : ℝ) ^ (-b) ≤ radiusWeight b x :=
      Real.rpow_le_rpow_of_nonpos (radius_pos x) (by rw [radius, abs_of_nonneg hx.1]; linarith [hx.2])
        (neg_nonpos.mpr hb)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (radiusWeight_pos b x), mul_assoc]
    exact mul_le_mul hW hTail (by positivity [tailGain_pos]) (radiusWeight_pos _ _).le

lemma ringSum_upper {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    eLpNorm (deriv (ringSum n)) 2 volume + eLpNorm (fun x ↦ radiusWeight a x • ringSum n x) 2 volume ≤
      ENNReal.ofReal (√(n : ℝ) * (bumpDerivL2 + bumpL2)) := by
  have hD : deriv (ringSum n) = fun x ↦ ∑ j ∈ range n, deriv (ringPiece j) x := by
    funext x
    have he : ringSum n = ∑ j ∈ range n, ringPiece j := by
      funext y
      simp [ringSum, Finset.sum_apply]
    rw [he]
    exact deriv_sum fun j _ ↦ (ringPiece_smooth j).differentiable (by norm_num) x
  have hw : (fun x ↦ radiusWeight a x • ringSum n x) =
      fun x ↦ ∑ j ∈ range n, radiusWeight a x • ringPiece j x := by
    funext x
    rw [ringSum, smul_sum]
  have hsep (V : ℕ → ℝ → ℂ) (hV : ∀ j, Function.support (V j) ⊆ Icc (ringRadius j) (2 * ringRadius j)) :
      ∀ (x : ℝ) (i : ℕ), i ∈ range n → ∀ j ∈ range n, i ≠ j → V i x = 0 ∨ V j x = 0 := by
    intro x i _ j _ hij
    by_cases hi : V i x = 0
    · exact Or.inl hi
    · exact Or.inr (notMem_support.mp (fun hj ↦ disjoint_rings hij (hV i hi) (hV j hj)))
  have hfirst := norm_sum_disjoint (range n) (fun j ↦ deriv (ringPiece j)) bumpDerivL2_nonneg
    (fun j _ ↦ (ringPiece_smooth j).continuous_deriv (by norm_num))
    (hsep _ (fun j ↦ (support_deriv_subset).trans (ringPiece_tsupport j)))
    (fun j _ ↦ (ringPiece_deriv_bound j).le)
  have hc : Continuous (radiusWeight a) := by
    unfold radiusWeight radius
    apply Continuous.rpow_const (by fun_prop)
    exact fun x ↦ Or.inl ((show 0 < 1 + |x| by positivity).ne')
  have hsecond := norm_sum_disjoint (range n) (fun j x ↦ radiusWeight a x • ringPiece j x) bumpL2_nonneg
    (fun j _ ↦ hc.smul (ringPiece_smooth j).continuous)
    (hsep _ (fun j x hx ↦ ringPiece_tsupport j (subset_closure (show x ∈ Function.support (ringPiece j) from
      fun hz ↦ hx (by simp [hz]))))) (fun j _ ↦ ringPiece_weight_bound ha j)
  rw [hD, hw, mul_add, ENNReal.ofReal_add (by positivity [bumpDerivL2_nonneg]) (by positivity [bumpL2_nonneg])]
  simpa only [card_range] using add_le_add hfirst hsecond

lemma necessary_below_one {a b : ℝ} (hb : 0 ≤ b) (h : AdmissibleFor radiusWeight a b) : a < 1 := by
  by_contra! ha
  obtain ⟨C, hCpos, hC⟩ := h
  let A := (2 : ℝ) ^ (-b) * tailGain
  let B := (C : ℝ) * (bumpDerivL2 + bumpL2)
  have hA : 0 < A := by dsimp [A]; exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) tailGain_pos
  have hB : 0 ≤ B := by dsimp [B]; exact mul_nonneg C.coe_nonneg (add_nonneg bumpDerivL2_nonneg bumpL2_nonneg)
  have hp (n : ℕ) : A * n ≤ B * √(n : ℝ) := by
    have h := (ringSum_lower hb n).trans
      ((hC (ringSum n) (ringSum_smooth n) (ringSum_compact n)).trans (mul_le_mul' le_rfl (ringSum_upper ha n)))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity [bumpDerivL2_nonneg, bumpL2_nonneg])).1 h
    simpa [A, B, mul_comm, mul_left_comm, mul_assoc] using h'
  obtain ⟨n, hn⟩ := exists_nat_gt ((B / A + 1) ^ 2)
  have hn' : B / A + 1 < √(n : ℝ) := by
    have h₀ : 0 ≤ B / A + 1 := by positivity
    simpa [Real.sqrt_sq h₀] using Real.sqrt_lt_sqrt (sq_nonneg (B / A + 1)) hn
  have hN : 0 < √(n : ℝ) := by linarith [div_nonneg hB hA.le]
  have hL := (div_lt_iff₀ hA).1 (show B / A < √(n : ℝ) by linarith)
  have hbad := mul_lt_mul_of_pos_right hL hN
  have hE := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  have hh : B * √(n : ℝ) < A * (√(n : ℝ)) ^ 2 := hbad.trans_eq (by ring)
  rw [hE] at hh
  exact (not_lt_of_ge (hp n)) hh

theorem exact_range {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    AdmissibleFor japaneseWeight a b ↔ a < 1 ∧ a / 2 ≤ b := by
  rw [admissible_japanese_iff_radius ha.le hb]
  constructor
  · intro h
    have h₁ := necessary_below_one hb h
    exact ⟨h₁, necessary_small ha.le h₁.le hb h⟩
  · rintro ⟨h₁, h₂⟩
    exact sufficient ha.le h₁ h₂

end WeightedHalf

theorem OMA.solution : type_of% @OMA.S_mo_436342.main := by
  intro a b ha hb
  change (0 ≤ b ∧ WeightedHalf.AdmissibleFor WeightedHalf.japaneseWeight a b) ↔ _
  rw [and_iff_right hb]
  exact WeightedHalf.exact_range ha hb

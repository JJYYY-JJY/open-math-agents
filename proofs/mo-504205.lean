import OMAStatements.S_mo_504205

/-!
Cancel the pole at the bottom left corner of each proposed strip. The signs on
the bottom, right and top admit the logarithm of the resulting function after
rotation through a right angle. The left edge uses the opposite rotation. Its
lower part uses a real sign and its upper part uses the sign of a weighted sum
of second differences. The two logarithms differ by different amounts at the
left corners. A global logarithm would force those amounts to agree.

On the central line, symmetry and a sign change give a zero by the intermediate
value theorem. Reflections and conjugates supply as many distinct roots as the
degree bound permits.
-/

namespace AlternatingPoles

open Finset

noncomputable def reciprocalSquare (y t : ℝ) : ℝ := (t ^ 2 + y ^ 2)⁻¹

lemma reciprocalSquare_pos {y : ℝ} (hy : 0 < y) (t : ℝ) :
    0 < reciprocalSquare y t := by
  unfold reciprocalSquare
  positivity

lemma reciprocalSquare_strictAnti {y : ℝ} (hy : 0 < y) :
    StrictAntiOn (reciprocalSquare y) (Set.Ici 0) := by
  intro x hx z hz hxz
  simp only [Set.mem_Ici] at hx hz
  unfold reciprocalSquare
  apply inv_strictAnti₀ (by positivity)
  nlinarith [mul_pos (sub_pos.mpr hxz) (show 0 < z + x by linarith)]

lemma reciprocalSquare_second {y t : ℝ} (hy : 0 < y) :
    reciprocalSquare y (t - 1) - 2 * reciprocalSquare y t + reciprocalSquare y (t + 1) =
      (2 * (3 * t ^ 2 - y ^ 2 - 1)) *
        ((t - 1) ^ 2 + y ^ 2)⁻¹ * (t ^ 2 + y ^ 2)⁻¹ * ((t + 1) ^ 2 + y ^ 2)⁻¹ := by
  have h₁ : (t - 1) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h₂ : t ^ 2 + y ^ 2 ≠ 0 := by positivity
  have h₃ : (t + 1) ^ 2 + y ^ 2 ≠ 0 := by positivity
  unfold reciprocalSquare
  field_simp
  ring

lemma odd_square_sum (m : ℕ) :
    (∑ j ∈ range m, (2 * (j : ℝ) + 1) ^ 2) =
      (m : ℝ) * (4 * (m : ℝ) ^ 2 - 1) / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

lemma centered_trapezoid_negative {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : 2 * (m : ℝ) ≤ y) :
    (∑ j ∈ range m, (reciprocalSquare y (2 * (j : ℝ)) -
      2 * reciprocalSquare y (2 * (j : ℝ) + 1) +
      reciprocalSquare y (2 * (j : ℝ) + 2))) < 0 := by
  have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy
  let u (j : ℕ) : ℝ := 2 * (j : ℝ) + 1
  let c (j : ℕ) : ℝ := 2 * (3 * u j ^ 2 - y ^ 2 - 1)
  let w (j : ℕ) : ℝ :=
    reciprocalSquare y (u j - 1) * reciprocalSquare y (u j) * reciprocalSquare y (u j + 1)
  have hcmono : Monotone c := by
    intro i j hij
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hnon : 0 ≤ u i := by dsimp [u]; positivity
    have hu : u i ≤ u j := by dsimp [u]; linarith
    dsimp [c]
    nlinarith [pow_le_pow_left₀ hnon hu 2]
  have hwanti : Antitone w := by
    intro i j hij
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    have step (d : ℝ) (hd : -1 ≤ d) :
        reciprocalSquare y (u j + d) ≤ reciprocalSquare y (u i + d) := by
      apply (reciprocalSquare_strictAnti hypos).antitoneOn
      · change 0 ≤ u i + d
        dsimp [u]
        have : 0 ≤ (i : ℝ) := by positivity
        linarith
      · change 0 ≤ u j + d
        dsimp [u]
        have : 0 ≤ (j : ℝ) := by positivity
        linarith
      · dsimp [u]; linarith
    have h₁ : reciprocalSquare y (u j - 1) ≤ reciprocalSquare y (u i - 1) := by
      simpa only [sub_eq_add_neg] using step (-1) le_rfl
    have h₂ : reciprocalSquare y (u j) ≤ reciprocalSquare y (u i) := by
      simpa only [add_zero] using step 0 (by norm_num)
    have h₃ := step 1 (by norm_num)
    unfold w
    exact mul_le_mul
      (mul_le_mul h₁ h₂ (reciprocalSquare_pos hypos _).le (reciprocalSquare_pos hypos _).le)
      h₃ (reciprocalSquare_pos hypos _).le
      (mul_nonneg (reciprocalSquare_pos hypos _).le (reciprocalSquare_pos hypos _).le)
  have hc : (∑ j ∈ range m, c j) < 0 := by
    have hs : (∑ j ∈ range m, c j) =
        2 * (m : ℝ) * (4 * (m : ℝ) ^ 2 - y ^ 2 - 2) := by
      dsimp [c, u]
      rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, odd_square_sum]
      simp
      ring
    rw [hs]
    have he : (2 * (m : ℝ)) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
    apply mul_neg_of_pos_of_neg (by positivity)
    linarith
  have hw : 0 < ∑ j ∈ range m, w j := by
    apply sum_pos
    · intro j hj
      unfold w
      exact mul_pos (mul_pos (reciprocalSquare_pos hypos _) (reciprocalSquare_pos hypos _))
        (reciprocalSquare_pos hypos _)
    · simpa using (Nat.ne_of_gt hm)
  have hmono := (hcmono.antivary hwanti).antivaryOn (range m)
  have hbound := hmono.card_mul_sum_le_sum_mul_sum
  have hsum : (∑ j ∈ range m, c j * w j) < 0 := by
    simp only [card_range] at hbound
    have hprod := hbound.trans_lt (mul_neg_of_neg_of_pos hc hw)
    exact neg_of_mul_neg_right hprod (show 0 ≤ (m : ℝ) by positivity)
  convert hsum using 1
  apply sum_congr rfl
  intro j hj
  have hs := reciprocalSquare_second (t := u j) hypos
  rw [show u j - 1 = 2 * (j : ℝ) by dsimp [u]; ring,
      show u j + 1 = 2 * (j : ℝ) + 2 by dsimp [u]; ring] at hs
  simpa only [c, w, u, add_sub_cancel_right, add_assoc, one_add_one_eq_two, reciprocalSquare,
    mul_assoc] using hs

lemma alternating_bounds (N : ℕ) (f : ℕ → ℝ) (hpos : ∀ i, 0 < f i)
    (hanti : StrictAnti f) :
    0 ≤ (∑ i ∈ range N, (-1 : ℝ) ^ i * f i) ∧
    (∑ i ∈ range N, (-1 : ℝ) ^ i * f i) ≤ f 0 ∧
    (0 < N → 0 < (∑ i ∈ range N, (-1 : ℝ) ^ i * f i)) := by
  induction N generalizing f with
  | zero => simpa using (hpos 0).le
  | succ N ih =>
    have h := ih (fun j ↦ f (j + 1)) (fun j ↦ hpos _) (fun i j hij ↦ hanti (Nat.succ_lt_succ hij))
    have hs : ∑ i ∈ range (N+1), (-1 : ℝ) ^ i * f i =
        f 0 - ∑ i ∈ range N, (-1 : ℝ) ^ i * f (i+1) := by
      rw [sum_range_succ']
      simp only [pow_succ, pow_zero, one_mul, mul_neg_one, neg_mul, sum_neg_distrib]
      ring
    rw [hs]
    have h₁ := hanti (show (0 : ℕ) < 1 by decide)
    exact ⟨by linarith [h.2.1], by linarith [h.1], fun _ ↦ by linarith [h.2.1]⟩

end AlternatingPoles

namespace AlternatingPoles

open Finset Complex
open OMA.S_mo_504205

noncomputable def D (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k / (z - k)

noncomputable def alternating (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range N, (-1 : ℝ) ^ j * f j

lemma alternating_append (l r : ℕ) (f : ℕ → ℝ) :
    alternating (l + r) f = alternating l f + (-1 : ℝ) ^ l *
      alternating r (fun j ↦ f (l + j)) := by
  simp [alternating, sum_range_add, pow_add, mul_sum, mul_assoc]

lemma alternating_turn (N : ℕ) (f : ℕ → ℝ) :
    alternating (N+1) f = f 0 - alternating N (fun j ↦ f (j+1)) := by
  rw [alternating, sum_range_succ']
  simp [alternating, pow_succ, sum_neg_distrib]
  ring

lemma alternating_const (N : ℕ) : alternating (2 * N + 1) (fun _ ↦ 1) = 1 := by
  induction N with
  | zero => simp [alternating]
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 2 by omega, alternating_append, ih]
    norm_num [alternating, sum_range_succ]

lemma centered_trapezoid (m : ℕ) (f : ℕ → ℝ) :
    2 * alternating (2*m) f - f 0 + f (2*m) =
      ∑ j ∈ range m, (f (2*j) - 2 * f (2*j+1) + f (2*j+2)) := by
  induction m with
  | zero => simp [alternating]
  | succ m ih =>
    rw [show 2 * (m+1) = 2*m+2 by omega, alternating_append, sum_range_succ, ← ih]
    simp only [pow_mul, neg_one_sq, one_pow, one_mul]
    simp [alternating, sum_range_succ]
    ring

lemma neg_one_pow_sub (L k : ℕ) (hk : k ≤ L) :
    (-1 : ℝ) ^ (L - k) = (-1) ^ L * (-1) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, pow_add]
  have hs : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  linear_combination -((-1 : ℝ) ^ d) * hs

lemma split_around (L r : ℕ) (x : ℝ) (f : ℝ → ℝ) :
    (∑ k ∈ range (L + 1 + r), (-1 : ℝ)^k * f (x - k)) =
      (-1 : ℝ)^L *
      (alternating (L+1) (fun j ↦ f (x - L + j)) -
       alternating r (fun j ↦ f (x - L - 1 - j))) := by
  have hleft : (∑ k ∈ range (L+1), (-1 : ℝ)^k * f (x-k)) =
      (-1 : ℝ)^L * alternating (L+1) (fun j ↦ f (x-L+j)) := by
    rw [alternating, ← sum_range_reflect, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show L + 1 - 1 - j = L - j by omega, neg_one_pow_sub L j hjL, Nat.cast_sub hjL]
    rw [show x - ((L : ℝ) - j) = x - L + j by ring, mul_assoc]
  have hright : (∑ k ∈ range r, (-1 : ℝ)^(L+1+k) * f (x - ((L+1+k : ℕ) : ℝ))) =
      -((-1 : ℝ)^L * alternating r (fun j ↦ f (x-L-1-j))) := by
    rw [alternating, mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hx : x - ((L + 1 + j : ℕ) : ℝ) = x - L - 1 - j := by push_cast; ring
    rw [hx, pow_add, pow_succ]
    ring
  rw [sum_range_add, hleft, hright, mul_sub]
  exact (sub_eq_add_neg _ _).symm

lemma D_real (n : ℕ) (x y : ℝ) :
    (D n ⟨x,y⟩).re =
      ∑ k ∈ range (n+1), (-1 : ℝ)^k * ((x-k) / ((x-k)^2+y^2)) := by
  change Complex.reCLM (∑ k ∈ range (n+1), (-1 : ℂ)^k / (⟨x,y⟩ - k)) = _
  rw [map_sum]
  apply sum_congr rfl
  intro k hk
  change ((-1 : ℂ)^k / (⟨x,y⟩ - (k : ℂ))).re = _
  have hpow : (-1 : ℂ)^k = ((-1 : ℝ)^k : ℝ) := by norm_cast
  rw [hpow, Complex.div_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.natCast_re, Complex.natCast_im, sub_zero, zero_mul, zero_div, add_zero,
    Complex.normSq_apply, pow_two, ← mul_div_assoc]

lemma D_imag (n : ℕ) (x y : ℝ) :
    (D n ⟨x,y⟩).im =
      -y * ∑ k ∈ range (n+1), (-1 : ℝ)^k * reciprocalSquare y (x-k) := by
  change Complex.imCLM (∑ k ∈ range (n+1), (-1 : ℂ)^k / (⟨x,y⟩ - k)) = _
  rw [map_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  change ((-1 : ℂ)^k / (⟨x,y⟩ - (k : ℂ))).im = _
  have hpow : (-1 : ℂ)^k = ((-1 : ℝ)^k : ℝ) := by norm_cast
  rw [hpow, Complex.div_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.natCast_re, Complex.natCast_im, sub_zero, zero_mul, zero_sub,
    Complex.normSq_apply, pow_two, reciprocalSquare, div_eq_mul_inv]
  ring

lemma cast_ne_poles {x y : ℝ} (hy : 0 < y) (k : ℕ) : (⟨x,y⟩ : ℂ) - k ≠ 0 := by
  intro hz
  have he := congrArg Complex.im hz
  simp at he
  exact hy.ne' he

lemma numerator_eval (n : ℕ) {z : ℂ} (hz : ∀ k ∈ range (n+1), z - k ≠ 0) :
    (numerator n).eval z = (∏ k ∈ range (n+1), (z-k)) * D n z := by
  simp only [numerator, D, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [← Finset.mul_prod_erase (range (n+1)) (fun j : ℕ ↦ z-j) hk]
  exact (mul_div_cancel_left₀ _ (hz k hk)).symm.trans (by ring)

end AlternatingPoles

namespace AlternatingPoles

open Finset Complex

lemma alternating_neg (N : ℕ) (f : ℕ → ℝ) :
    alternating N (fun j ↦ -f j) = -alternating N f := by
  simp [alternating, sum_neg_distrib]

lemma positive_alternating_weight {y d : ℝ} (hy : 0 < y) (hd : 0 ≤ d) (N : ℕ) :
    0 ≤ alternating N (fun j ↦ reciprocalSquare y (d + (j : ℝ))) ∧
      (0 < N → 0 < alternating N (fun j ↦ reciprocalSquare y (d + (j : ℝ)))) := by
  have h := alternating_bounds N (fun j ↦ reciprocalSquare y (d + (j : ℝ)))
    (fun j ↦ reciprocalSquare_pos hy _) (by
      intro i j hij
      apply (reciprocalSquare_strictAnti hy)
      · change 0 ≤ d + (i : ℝ)
        positivity
      · change 0 ≤ d + (j : ℝ)
        positivity
      · have hi : (i : ℝ) < j := by exact_mod_cast hij
        linarith)
  exact ⟨h.1, h.2.2⟩

lemma rho_strictAnti {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (hya : y ≤ a) :
    StrictAntiOn (fun t : ℝ ↦ t / (t^2+y^2)) (Set.Ici a) := by
  intro t ht u hu htu
  change a ≤ t at ht
  change a ≤ u at hu
  have ht₀ := ha.trans_le ht
  have hu₀ := ha.trans_le hu
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hp : 0 < (u-t)*(t*u-y^2) := by
    apply mul_pos (sub_pos.mpr htu)
    apply sub_pos.mpr
    have he : y^2 ≤ t^2 := pow_le_pow_left₀ hy (hya.trans ht) 2
    have hmul := mul_lt_mul_of_pos_left htu ht₀
    nlinarith
  nlinarith

lemma center_real (L r : ℕ) (hL : Odd L) (hr : L ≤ r) (y : ℝ) :
    (D (L+r) ⟨(L : ℝ), y⟩).re =
      alternating (r-L) (fun j ↦ ((L : ℝ)+1+j) / (((L : ℝ)+1+j)^2+y^2)) := by
  let f (t : ℝ) := t / (t^2+y^2)
  let u (j : ℕ) := f (1 + (j : ℝ))
  have hneg (t : ℝ) : f (-t) = -f t := by simp [f, neg_div]
  have hf₀ : f 0 = 0 := by simp [f]
  have hleft : alternating (L+1) (fun j ↦ f (j : ℝ)) = -alternating L u := by
    rw [alternating_turn, Nat.cast_zero, hf₀, zero_sub]
    congr 1
    apply congrArg (alternating L)
    funext j
    simp [u, Nat.cast_add, add_comm]
  have hright : alternating r (fun j ↦ f (0-1-(j : ℝ))) = -alternating r u := by
    have he : (fun j : ℕ ↦ f (0-1-(j : ℝ))) = (fun j ↦ -u j) := by
      funext j
      rw [show (0 : ℝ)-1-(j : ℝ) = -(1+(j : ℝ)) by ring, hneg]
    rw [he, alternating_neg]
  have hsplit : alternating r u = alternating L u -
      alternating (r-L) (fun j ↦ f ((L:ℝ)+1+j)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hr]
    rw [alternating_append, hL.neg_one_pow, neg_one_mul, ← sub_eq_add_neg]
    congr 2
    funext j
    simp [u, Nat.cast_add, add_left_comm, add_comm, add_assoc]
  rw [D_real]
  change (∑ k ∈ range ((L+r)+1), (-1 : ℝ)^k * f ((L:ℝ)-k)) = _
  rw [show L+r+1 = L+1+r by omega, split_around, sub_self]
  simp only [zero_add, hL.neg_one_pow, hleft, hright, hsplit]
  ring

lemma left_real_pos {L r : ℕ} (hL : Odd L) (hr : L < r) {y : ℝ}
    (hy : 0 ≤ y) (hya : y ≤ (L : ℝ)+1) :
    0 < (D (L+r) ⟨(L : ℝ), y⟩).re := by
  rw [center_real L r hL hr.le y]
  apply (alternating_bounds (r-L)
    (fun j ↦ ((L : ℝ)+1+j) / (((L : ℝ)+1+j)^2+y^2)) ?_ ?_).2.2 (Nat.sub_pos_of_lt hr)
  · intro j
    positivity
  · intro i j hij
    apply rho_strictAnti (by positivity : 0 < (L : ℝ)+1) hy hya
    · change (L : ℝ)+1 ≤ (L : ℝ)+1+(i : ℝ)
      exact le_add_of_nonneg_right (by positivity)
    · change (L : ℝ)+1 ≤ (L : ℝ)+1+(j : ℝ)
      exact le_add_of_nonneg_right (by positivity)
    · have hi : (i : ℝ) < j := by exact_mod_cast hij
      linarith

lemma center_imag (L r : ℕ) (hL : Odd L) (y : ℝ) :
    (D (L+r) ⟨(L : ℝ), y⟩).im =
      y * (alternating (L+1) (fun j ↦ reciprocalSquare y (j : ℝ)) +
           alternating (r+1) (fun j ↦ reciprocalSquare y (j : ℝ)) - reciprocalSquare y 0) := by
  let f := reciprocalSquare y
  let u (j : ℕ) := f (j : ℝ)
  have hneg (t : ℝ) : f (-t) = f t := by simp [f, reciprocalSquare]
  have he : (fun j : ℕ ↦ f (0-1-(j : ℝ))) = (fun j ↦ u (j+1)) := by
    funext j
    rw [show (0 : ℝ)-1-(j : ℝ) = -((j : ℝ)+1) by ring, hneg]
    simp [u, Nat.cast_add]
  have hu := alternating_turn r u
  have hu0 : u 0 = f 0 := by simp [u]
  rw [hu0] at hu
  rw [D_imag, show (L+r)+1 = L+1+r by omega, split_around, sub_self, he]
  change -y * ((-1 : ℝ)^L *
    (alternating (L+1) (fun j ↦ f (0 + (j : ℝ))) - alternating r (fun j ↦ u (j+1)))) =
    y * (alternating (L+1) u + alternating (r+1) u - f 0)
  simp only [zero_add, hL.neg_one_pow, hu, u]
  ring

lemma left_imag_neg {L r : ℕ} (hL : Odd L) (hr : L+1 ≤ r) {y : ℝ}
    (hy : (L : ℝ)+1 ≤ y) :
    (D (L+r) ⟨(L : ℝ), y⟩).im < 0 := by
  rw [center_imag L r hL y]
  let u : ℕ → ℝ := fun j ↦ reciprocalSquare y (j : ℝ)
  obtain ⟨k, hk⟩ := hL
  let a := L+1
  have ha : a = 2*(k+1) := by dsimp [a]; omega
  have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hy' : 2 * ((k+1 : ℕ) : ℝ) ≤ y := by
    have hcast := congrArg (fun n : ℕ ↦ (n : ℝ)) ha
    push_cast at hcast
    dsimp [a] at hcast
    push_cast at hcast
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have he : (-1 : ℝ)^a = 1 := by rw [ha, pow_mul]; norm_num
  have ho : (-1 : ℝ)^(a+1) = -1 := by rw [pow_succ, he, one_mul]
  have ht : (∑ j ∈ range (k+1),
      (u (2*j) - 2*u (2*j+1) + u (2*j+2))) < 0 := by
    simpa only [u, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (centered_trapezoid_negative (m := k+1) (by omega) hy')
  rw [← centered_trapezoid, ← ha] at ht
  have h₁ : alternating (a+1) u = alternating a u + u a := by
    simp [alternating, sum_range_succ, he]
  have h₂ : alternating (r+1) u = alternating a u + u a -
      alternating (r-a) (fun j ↦ u (a+1+j)) := by
    conv_lhs => rw [show r+1 = (a+1)+(r-a) by dsimp [a]; omega]
    rw [alternating_append, h₁, ho, neg_one_mul, sub_eq_add_neg]
  have hn : 0 ≤ alternating (r-a) (fun j ↦ u (a+1+j)) := by
    simpa only [u, Nat.cast_add, Nat.cast_one] using
      (positive_alternating_weight hypos (d := (a : ℝ)+1) (by positivity) (r-a)).1
  change y * (alternating a u + alternating (r+1) u - reciprocalSquare y 0) < 0
  have hu0 : u 0 = reciprocalSquare y 0 := by simp [u]
  rw [← hu0, h₂]
  exact mul_neg_of_pos_of_neg hypos (by linarith)

lemma right_imag_neg {L r : ℕ} (hL : Odd L) (hr : L+1 < r) {y : ℝ} (hy : 0 < y) :
    (D (L+r) ⟨(L : ℝ)+1/2, y⟩).im < 0 := by
  let f := reciprocalSquare y
  let u (j : ℕ) := f (1/2+(j : ℝ))
  have hf (z : ℝ) : f (-z) = f z := by simp [f, reciprocalSquare]
  have h₁ :
      (fun j : ℕ ↦ f ((L : ℝ)+1/2-L + j)) = u := by
    funext j
    congr 1
    ring
  have h₂ :
      (fun j : ℕ ↦ f ((L : ℝ)+1/2-L-1-j)) = u := by
    funext j
    rw [show (L : ℝ)+1/2-L-1-j = -(1/2+j) by ring, hf]
  have he : (-1 : ℝ)^(L+1) = 1 := by rw [pow_succ, hL.neg_one_pow]; norm_num
  have happ : alternating r u = alternating (L+1) u +
      alternating (r-(L+1)) (fun j ↦ u (L+1+j)) := by
    conv_lhs => rw [← Nat.add_sub_of_le hr.le]
    rw [alternating_append, he, one_mul]
  have hpos : 0 < alternating (r-(L+1)) (fun j ↦ u (L+1+j)) := by
    have hp := (positive_alternating_weight hy (d := (1/2 : ℝ) + ((L : ℝ)+1))
      (by positivity) (r-(L+1))).2 (Nat.sub_pos_of_lt hr)
    simpa [u, f, add_assoc, Nat.cast_add] using hp
  rw [D_imag, show (L+r)+1 = L+1+r by omega, split_around]
  change -y * ((-1 : ℝ)^L *
    (alternating (L+1) (fun j ↦ f ((L : ℝ)+1/2-L+j)) -
      alternating r (fun j ↦ f ((L : ℝ)+1/2-L-1-j)))) < 0
  rw [h₁, h₂, happ, hL.neg_one_pow]
  nlinarith [mul_pos hy hpos]

end AlternatingPoles

namespace AlternatingPoles

open Finset Complex

lemma bottom_real_neg {L r : ℕ} (hL : Odd L) {x : ℝ}
    (hx₁ : (L : ℝ) < x) (hx₂ : x ≤ (L : ℝ)+1/2) :
    (D (L+r) ⟨x,0⟩).re < 0 := by
  let f (t : ℝ) := 1 / t
  have hval (t : ℝ) : t / (t^2+(0 : ℝ)^2) = f t := by
    by_cases ht : t = 0
    · simp [ht, f]
    · dsimp [f]
      field_simp
      ring
  have he (t : ℝ) : f (-t) = -f t := by simp [f]
  let a (j : ℕ) := f (x-(L : ℝ)+j)
  let b (j : ℕ) := f ((L : ℝ)+1-x+j)
  have hr : (fun j : ℕ ↦ f (x-L-1-j)) = (fun j ↦ -b j) := by
    funext j
    rw [show x-(L : ℝ)-1-j = -((L : ℝ)+1-x+j) by ring, he]
  have hpos (c : ℝ) (hc : 0 < c) (N : ℕ) :
      0 ≤ alternating N (fun j ↦ f (c+(j : ℝ))) ∧
        (0 < N → 0 < alternating N (fun j ↦ f (c+(j : ℝ)))) := by
    have h := alternating_bounds N (fun j ↦ f (c + (j : ℝ)))
      (fun j ↦ by dsimp [f]; positivity) (by
        intro i j hij
        apply one_div_lt_one_div_of_lt (by positivity)
        have hij' : (i : ℝ) < j := by exact_mod_cast hij
        linarith)
    exact ⟨h.1, h.2.2⟩
  have hA := (hpos (x-(L : ℝ)) (sub_pos.mpr hx₁) (L+1)).2 (by omega)
  have hB := (hpos ((L : ℝ)+1-x) (by linarith) r).1
  rw [D_real]
  simp_rw [hval]
  rw [show L+r+1 = L+1+r by omega, split_around, hr, alternating_neg, hL.neg_one_pow]
  linarith

def height (n : ℕ) : ℝ := ((n : ℝ)+1)^2

lemma height_pos (n : ℕ) : 0 < height n := by
  unfold height
  positivity

lemma top_imag_neg {n : ℕ} (hn : Even n) {x : ℝ} (hx₁ : 0 ≤ x) (hx₂ : x ≤ (n : ℝ)) :
    (D n ⟨x,height n⟩).im < 0 := by
  let b := (n : ℝ)+1
  let Y := height n
  have hb : 1 ≤ b := by
    dsimp [b]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hY : 0 < Y := height_pos n
  have hnorm (k : ℕ) (hk : k ∈ range (n+1)) :
      (-1 : ℝ)^k - 1 / b^2 < Y^2 * ((-1 : ℝ)^k * reciprocalSquare Y (x-k)) := by
    let d : ℝ := x-k
    have hk₁ : 0 ≤ (k : ℝ) := by positivity
    have hk₂ : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hd : |d| < b := by
      rw [abs_lt]
      dsimp [d, b]
      exact ⟨by linarith, by linarith⟩
    have hds : d^2 < b^2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ hd (abs_nonneg _) (by decide : 2 ≠ 0)
    have he : Y^2 * reciprocalSquare Y d = 1-d^2/(d^2+Y^2) := by
      unfold reciprocalSquare
      have : d^2+Y^2 ≠ 0 := by positivity
      field_simp
      ring
    have hf : b^2/Y^2 = 1/b^2 := by
      change b^2/(b^2)^2 = 1/b^2
      field_simp [hbpos.ne']
    have hδ : d^2/(d^2+Y^2) < 1/b^2 := by
      rw [← hf]
      exact (div_le_div_of_nonneg_left (sq_nonneg d) (by positivity) (by nlinarith [sq_nonneg d])).trans_lt
        (div_lt_div_of_pos_right hds (by positivity))
    have hδ₀ : 0 ≤ d^2/(d^2+Y^2) := by positivity
    change (-1 : ℝ)^k - 1 / b^2 < Y^2 * ((-1 : ℝ)^k * reciprocalSquare Y d)
    rw [mul_left_comm, he]
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow]
      linarith
    · rw [hk.neg_one_pow]
      have : 0 < 1/b^2 := by positivity
      linarith
  have hsum := sum_lt_sum_of_nonempty (s := range (n+1))
    (by simp) hnorm
  have hsign : (∑ k ∈ range (n+1), (-1 : ℝ)^k) = 1 := by
    obtain ⟨q, hq⟩ := hn
    rw [show n+1 = 2*q+1 by omega]
    simpa only [alternating, mul_one] using alternating_const q
  rw [sum_sub_distrib, hsign, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  push_cast at hsum
  have hf : b*(1/b^2) = 1/b := by field_simp
  change 1 - b * (1/b^2) <
    Y^2 * (∑ k ∈ range (n+1), (-1 : ℝ)^k * reciprocalSquare Y (x-k)) at hsum
  rw [hf] at hsum
  have hnonneg : 0 ≤ 1 - 1/b := sub_nonneg.mpr ((div_le_one hbpos).mpr hb)
  have hpositive := pos_of_mul_pos_right (hnonneg.trans_lt hsum) (sq_nonneg Y)
  rw [D_imag]
  exact mul_neg_of_neg_of_pos (by simpa [Y] using (neg_neg_of_pos hY)) hpositive

end AlternatingPoles

namespace AlternatingPoles

open Set Complex
open scoped Topology unitInterval

/-- A nonvanishing continuous map on a convex set has a continuous logarithm.
Lift the homotopy given by contraction to a chosen point through the exponential. -/
lemma exists_log_on_convex {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] {s : Set V}
    (hconv : Convex ℝ s) {a : V} (ha : a ∈ s) {f : V → ℂ}
    (hf : ContinuousOn f s) (hn : ∀ x ∈ s, f x ≠ 0) :
    ∃ g : V → ℂ, ContinuousOn g s ∧ ∀ x ∈ s, exp (g x) = f x := by
  classical
  let radial (w : unitInterval × s) : s :=
    ⟨(1 - (w.1 : ℝ)) • a + (w.1 : ℝ) • (w.2 : V),
      hconv ha w.2.property (sub_nonneg.mpr w.1.property.2) w.1.property.1 (by ring)⟩
  have hc_radial : Continuous radial := by
    unfold radial
    fun_prop
  have hc_f : Continuous fun x : s ↦ f (x : V) := continuousOn_iff_continuous_domRestrict.mp hf
  let H : C(unitInterval × s, {z : ℂ // z ≠ 0}) :=
    ⟨fun w ↦ ⟨f (radial w), hn _ (radial w).property⟩, (hc_f.comp hc_radial).subtype_mk _⟩
  let G₀ : C(s, ℂ) := ContinuousMap.const _ (log (f a))
  have h₀ (b : s) : H (0, b) = (⟨exp (G₀ b), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    simp [H, radial, G₀, exp_log (hn a ha)]
  let G := isCoveringMap_exp.liftHomotopy H G₀ h₀
  let g (x : V) : ℂ := if hx : x ∈ s then G (1, ⟨x, hx⟩) else 0
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · simpa [Set.domRestrict, g, Function.comp_def] using G.continuous.comp
      (continuous_const.prodMk continuous_id' : Continuous fun x : s ↦ ((1 : unitInterval), x))
  · intro x hx
    have h := congrArg Subtype.val
      (congrFun (isCoveringMap_exp.liftHomotopy_lifts H G₀ h₀) (1, ⟨x, hx⟩))
    simpa [g, hx, G, H, radial, Function.comp_def] using h

lemma difference_constant {s : Set ℝ} (hs : IsPreconnected s) {u v : ℝ → ℂ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) {c : ℂ}
    (hex : ∀ x ∈ s, exp (u x - v x) = c) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    u a - v a = u b - v b := by
  apply isCoveringMap_exp.constOn_of_comp hs (hu.sub hv) ?_ ha hb
  intro x hx y hy
  exact Subtype.ext ((hex x hx).trans (hex y hy).symm)

def box (l r h : ℝ) : Set (ℝ × ℝ) := Icc l r ×ˢ Icc 0 h

lemma boundary_log_obstruction {l r h : ℝ} (hlr : l < r) (hh : 0 < h)
    {f : ℝ × ℝ → ℂ} (hc : ContinuousOn f (box l r h))
    (hb : ∀ x ∈ Icc l r, Complex.I * f (x, 0) ∈ slitPlane)
    (hr : ∀ y ∈ Icc 0 h, Complex.I * f (r, y) ∈ slitPlane)
    (ht : ∀ x ∈ Icc l r, Complex.I * f (x, h) ∈ slitPlane)
    (hl : ∀ y ∈ Icc 0 h, -Complex.I * f (l, y) ∈ slitPlane)
    (hb0 : (Complex.I * f (l, 0)).im < 0) (ht0 : 0 < (Complex.I * f (l, h)).im) :
    ∃ x ∈ Ioo l r, ∃ y ∈ Ioo 0 h, f (x, y) = 0 := by
  classical
  by_contra! hz
  have hn (w : ℝ × ℝ) (hw : w ∈ box l r h) : f w ≠ 0 := by
    obtain ⟨x, y⟩ := w
    rcases hw with ⟨hx, hy⟩
    intro he
    by_cases hxb : x = l
    · subst x
      exact slitPlane_ne_zero (hl _ hy) (by rw [he, mul_zero])
    by_cases hxt : x = r
    · subst x
      exact slitPlane_ne_zero (hr _ hy) (by rw [he, mul_zero])
    by_cases hyb : y = 0
    · subst y
      exact slitPlane_ne_zero (hb _ hx) (by rw [he, mul_zero])
    by_cases hyt : y = h
    · subst y
      exact slitPlane_ne_zero (ht _ hx) (by rw [he, mul_zero])
    exact hz x ⟨lt_of_le_of_ne hx.1 (Ne.symm hxb), lt_of_le_of_ne hx.2 hxt⟩
      y ⟨lt_of_le_of_ne hy.1 (Ne.symm hyb), lt_of_le_of_ne hy.2 hyt⟩ he
  have hp : (l, (0 : ℝ)) ∈ box l r h := ⟨⟨le_rfl, hlr.le⟩, ⟨le_rfl, hh.le⟩⟩
  have hq : (l, h) ∈ box l r h := ⟨⟨le_rfl, hlr.le⟩, ⟨hh.le, le_rfl⟩⟩
  obtain ⟨G, hG, hGe⟩ := exists_log_on_convex ((convex_Icc l r).prod (convex_Icc 0 h)) hp hc hn
  let U (w : ℝ × ℝ) := log (Complex.I * f w) - G w
  let V (w : ℝ × ℝ) := log (-Complex.I * f w) - G w
  have along {a b : ℝ} {p : ℝ → ℝ × ℝ} (hab : a ≤ b) (hp : Continuous p)
      (hbox : MapsTo p (Icc a b) (box l r h)) {c : ℂ}
      (hs : ∀ t ∈ Icc a b, c * f (p t) ∈ slitPlane) :
      log (c * f (p a)) - G (p a) = log (c * f (p b)) - G (p b) := by
    let u (t : ℝ) := log (c * f (p t))
    let v (t : ℝ) := G (p t)
    have hcp : ContinuousOn (fun t ↦ c * f (p t)) (Icc a b) :=
      continuousOn_const.mul (hc.comp hp.continuousOn hbox)
    have hu : ContinuousOn u (Icc a b) := hcp.clog hs
    have hv : ContinuousOn v (Icc a b) := hG.comp hp.continuousOn hbox
    refine difference_constant isPreconnected_Icc hu hv (c := c) ?_ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    intro t ht
    dsimp [u, v]
    rw [exp_sub, exp_log (slitPlane_ne_zero (hs t ht)), hGe _ (hbox ht), mul_div_cancel_right₀ _ (hn _ (hbox ht))]
  have hU₁ : U (l, 0) = U (r, 0) :=
    along hlr.le (p := fun x ↦ (x, 0)) (by fun_prop) (fun x hx ↦ ⟨hx, le_rfl, hh.le⟩) hb
  have hU₂ : U (r, 0) = U (r, h) :=
    along hh.le (p := fun y ↦ (r, y)) (by fun_prop) (fun y hy ↦ ⟨⟨hlr.le, le_rfl⟩, hy⟩) hr
  have hU₃ : U (l, h) = U (r, h) :=
    along hlr.le (p := fun x ↦ (x, h)) (by fun_prop) (fun x hx ↦ ⟨hx, hh.le, le_rfl⟩) ht
  have hV : V (l, 0) = V (l, h) :=
    along hh.le (p := fun y ↦ (l, y)) (by fun_prop) (fun y hy ↦ ⟨⟨le_rfl, hlr.le⟩, hy⟩) hl
  have he := congrArg Complex.im (congrArg₂ Sub.sub (hU₁.trans (hU₂.trans hU₃.symm)) hV)
  change (log (Complex.I * f (l, 0)) - G (l, 0) -
      (log (-Complex.I * f (l, 0)) - G (l, 0))).im =
    (log (Complex.I * f (l, h)) - G (l, h) -
      (log (-Complex.I * f (l, h)) - G (l, h))).im at he
  simp only [sub_im, log_im, neg_mul, arg_neg_eq_arg_add_pi_of_im_neg hb0,
    arg_neg_eq_arg_sub_pi_of_im_pos ht0] at he
  linarith [Real.pi_pos]

end AlternatingPoles

namespace AlternatingPoles

open Finset Complex
open OMA.S_mo_504205

def asComplex (w : ℝ × ℝ) : ℂ := ⟨w.1, w.2⟩

lemma continuous_asComplex : Continuous asComplex := by
  have he : asComplex = fun w ↦ (w.1 : ℂ) + (w.2 : ℂ)*Complex.I := by
    funext w
    apply Complex.ext <;> simp [asComplex, mul_re, mul_im]
  rw [he]
  fun_prop

noncomputable def regularized (n L : ℕ) (w : ℝ × ℝ) : ℂ :=
  (-1 : ℂ)^L + ∑ k ∈ (range (n+1)).erase L,
    (-1 : ℂ)^k * ((asComplex w-L) / (asComplex w-k))

lemma regularized_corner (n L : ℕ) : regularized n L (L, 0) = (-1 : ℂ)^L := by
  have he : asComplex ((L : ℝ), 0) = (L : ℂ) := by
    apply Complex.ext <;> simp [asComplex]
  simp [regularized, he]

lemma regularized_value {n L : ℕ} (hL : L ≤ n) (w : ℝ × ℝ) (hz : asComplex w-L ≠ 0) :
    regularized n L w = (asComplex w-L) * D n (asComplex w) := by
  have hk : L ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_iff.mpr hL)
  have hsplit := sum_erase_add (range (n+1)) (fun k : ℕ ↦ (-1 : ℂ)^k / (asComplex w-k)) hk
  have hp : (asComplex w-L) * ((-1 : ℂ)^L / (asComplex w-L)) = (-1 : ℂ)^L := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hz]
  unfold regularized D
  rw [← hsplit, mul_add, hp, mul_sum, add_comm]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

lemma continuous_regularized (n L : ℕ) (Y : ℝ) :
    ContinuousOn (regularized n L) (box L ((L : ℝ)+1/2) Y) := by
  apply continuousOn_const.add
  apply continuousOn_finsetSum
  intro k hk
  apply continuousOn_const.mul
  apply (continuous_asComplex.sub continuous_const).continuousOn.div
    (continuous_asComplex.sub continuous_const).continuousOn
  rintro ⟨x,y⟩ ⟨hx,hy⟩ he
  have hr : x = (k : ℝ) := by
    have he' := congrArg Complex.re he
    simpa [asComplex, sub_eq_zero] using he'
  rw [hr] at hx
  have hle : (L : ℝ) ≤ (k : ℝ) := hx.1
  have hk₁ : L ≤ k := by exact_mod_cast hle
  have hk₂ : L+1 ≤ k := by
    have hne := (mem_erase.mp hk).1
    omega
  have hk₃ : (L : ℝ)+1 ≤ k := by exact_mod_cast hk₂
  linarith [hx.2]

lemma rotate_right_slit {t y : ℝ} {d : ℂ} (ht : 0 ≤ t) (hy : 0 ≤ y)
    (hpoint : 0 < t ∨ 0 < y) (hd : d.im < 0) :
    Complex.I * ((⟨t,y⟩ : ℂ) * d) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  have him : (Complex.I * ((⟨t,y⟩ : ℂ) * d)).im = t*d.re-y*d.im := by
    simp [mul_re, mul_im]
  have hre : (Complex.I * ((⟨t,y⟩ : ℂ) * d)).re = -(t*d.im+y*d.re) := by
    simp [mul_re, mul_im]
  rw [him, hre]
  by_cases hz : t*d.re-y*d.im = 0
  · left
    by_cases ht₀ : 0 < t
    · have hmul : t * d.re ≤ 0 := by
        rw [sub_eq_zero.mp hz]
        exact mul_nonpos_of_nonneg_of_nonpos hy hd.le
      have hdre := nonpos_of_mul_nonpos_left (by rwa [mul_comm]) ht₀
      linarith [mul_neg_of_pos_of_neg ht₀ hd, mul_nonpos_of_nonneg_of_nonpos hy hdre]
    · have hy₀ := hpoint.resolve_left ht₀
      have ht' : t = 0 := le_antisymm (le_of_not_gt ht₀) ht
      rw [ht', zero_mul, zero_sub, neg_eq_zero] at hz
      exact ((mul_neg_of_pos_of_neg hy₀ hd).ne hz).elim
  · exact Or.inr hz

lemma nonzero_shift {x y : ℝ} {L : ℕ} (h : (L : ℝ) < x ∨ 0 < y) :
    asComplex (x,y)-L ≠ 0 := by
  rintro he
  rcases h with hx | hy
  · have h' := congrArg Complex.re he
    simp [asComplex, sub_eq_zero] at h'
    exact hx.ne' h'
  · have h' := congrArg Complex.im he
    simp [asComplex] at h'
    exact hy.ne' h'

lemma i_regularized_slit {n L : ℕ} (hL : L ≤ n) {x y : ℝ}
    (hx : (L : ℝ) ≤ x) (hy : 0 ≤ y) (hpoint : (L : ℝ) < x ∨ 0 < y)
    (hd : (D n ⟨x,y⟩).im < 0) : Complex.I * regularized n L (x,y) ∈ slitPlane := by
  rw [regularized_value hL (x,y) (nonzero_shift hpoint)]
  have he : asComplex (x,y)-L = (⟨x-(L:ℝ), y⟩ : ℂ) := by
    apply Complex.ext <;> simp [asComplex]
  rw [he]
  exact rotate_right_slit (sub_nonneg.mpr hx) hy
    (hpoint.imp (fun h ↦ sub_pos.mpr h) id) hd

lemma bottom_rotated_neg {L r : ℕ} (hL : Odd L) {x : ℝ}
    (hx : x ∈ Set.Icc (L : ℝ) ((L : ℝ)+1/2)) :
    (Complex.I * regularized (L+r) L (x,0)).im < 0 := by
  rcases eq_or_lt_of_le hx.1 with he | hx₀
  · rw [← he, regularized_corner, hL.neg_one_pow]
    simp
  rw [regularized_value (by omega : L ≤ L+r) _ (nonzero_shift (Or.inl hx₀))]
  have hshift : asComplex (x,0)-L = (⟨x-(L:ℝ),0⟩ : ℂ) := by
    apply Complex.ext <;> simp [asComplex]
  rw [hshift]
  simpa [asComplex, mul_re, mul_im] using
    mul_neg_of_pos_of_neg (sub_pos.mpr hx₀) (bottom_real_neg (r := r) hL hx₀ hx.2)

lemma left_rotated_slit {L r : ℕ} (hL : Odd L) (hr : L+1 ≤ r) {y : ℝ} (hy : 0 ≤ y) :
    -Complex.I * regularized (L+r) L (L,y) ∈ slitPlane := by
  rcases hy.eq_or_lt with he | hy₀
  · rw [← he, regularized_corner, hL.neg_one_pow]
    simp [mem_slitPlane_iff]
  rw [regularized_value (by omega : L ≤ L+r) _ (nonzero_shift (Or.inr hy₀))]
  have hEq : -Complex.I * ((asComplex ((L:ℝ),y)-L) * D (L+r) (asComplex (L,y))) =
      (y : ℂ) * D (L+r) ⟨(L:ℝ),y⟩ := by
    apply Complex.ext <;> simp [asComplex, mul_re, mul_im]
  rw [hEq, mem_slitPlane_iff]
  by_cases hya : y ≤ (L : ℝ)+1
  · left
    simpa [mul_re] using mul_pos hy₀ (left_real_pos hL (by omega : L < r) hy hya)
  · right
    have hi := left_imag_neg hL hr (le_of_not_ge hya)
    simpa [mul_im] using (mul_neg_of_pos_of_neg hy₀ hi).ne

lemma left_strip_exists {L r : ℕ} (hL : Odd L) (hr : L+1 < r) (hn : Even (L+r)) :
    ∃ z : ℂ, UpperZero (L+r) z ∧ (L : ℝ) < z.re ∧ z.re < (L : ℝ)+1/2 := by
  let n := L+r
  let Y := height n
  have hY := height_pos n
  have hlrn : (L : ℝ)+1/2 ≤ n := by
    have : (L : ℝ)+1 ≤ n := by exact_mod_cast (show L+1 ≤ n by dsimp [n]; omega)
    linarith
  have htop (x : ℝ) (hx : x ∈ Set.Icc (L : ℝ) ((L : ℝ)+1/2)) :
      (D n ⟨x,Y⟩).im < 0 :=
    top_imag_neg hn (le_trans (by positivity : 0 ≤ (L:ℝ)) hx.1) (hx.2.trans hlrn)
  have htl : 0 < (Complex.I * regularized n L (L,Y)).im := by
    rw [regularized_value (by dsimp [n]; omega : L ≤ n) _ (nonzero_shift (Or.inr hY))]
    have hei : asComplex ((L:ℝ),Y)-L = ⟨0,Y⟩ := by
      apply Complex.ext <;> simp [asComplex]
    rw [hei]
    simpa [asComplex, mul_im, mul_re] using neg_pos.mpr
      (mul_neg_of_pos_of_neg hY (htop L ⟨le_rfl, by linarith⟩))
  have hnil : L ≤ n := by dsimp [n]; omega
  obtain ⟨x, hx, y, hy, hz⟩ := boundary_log_obstruction
    (l := (L : ℝ)) (r := (L : ℝ)+1/2) (h := Y) (by linarith) hY
    (continuous_regularized n L Y)
    (fun x hx ↦ (mem_slitPlane_iff).2 (.inr (bottom_rotated_neg hL hx).ne))
    (fun y hy ↦ by
      rcases hy.1.eq_or_lt with he | hy₀
      · rw [← he]
        exact (mem_slitPlane_iff).2 (.inr (bottom_rotated_neg hL ⟨by linarith, le_rfl⟩).ne)
      · exact i_regularized_slit hnil (by linarith) hy.1 (Or.inr hy₀) (right_imag_neg hL hr hy₀))
    (fun x hx ↦ i_regularized_slit hnil hx.1 hY.le (Or.inr hY) (htop x hx))
    (fun _ hy ↦ left_rotated_slit hL (by omega) hy.1)
    (bottom_rotated_neg hL ⟨le_rfl, by linarith⟩) htl
  refine ⟨⟨x,y⟩, ⟨?_, hy.1⟩, hx⟩
  rw [regularized_value hnil _ (nonzero_shift (Or.inr hy.1))] at hz
  have hd := (mul_eq_zero.mp hz).resolve_left (nonzero_shift (Or.inr hy.1))
  change D n ⟨x,y⟩ = 0 at hd
  rw [numerator_eval n (fun k _ ↦ cast_ne_poles hy.1 k), hd, mul_zero]

end AlternatingPoles

namespace AlternatingPoles

open Finset Complex
open scoped ComplexConjugate
open OMA.S_mo_504205

lemma D_conjugate (n : ℕ) (z : ℂ) : D n (conj z) = conj (D n z) := by
  unfold D
  simp [map_sum, map_div₀]

lemma D_reflected (n : ℕ) (z : ℂ) :
    D n ((n : ℂ)-z) = (-1 : ℂ)^(n+1) * D n z := by
  unfold D
  rw [← sum_range_reflect, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hpow := congrArg (fun a : ℝ ↦ (a : ℂ)) (neg_one_pow_sub n k hkn)
  push_cast at hpow
  have hd : (n : ℂ)-z-((n-k : ℕ) : ℂ) = -(z-(k:ℂ)) := by
    rw [Nat.cast_sub hkn]
    ring
  rw [show n+1-1-k = n-k by omega, hd, hpow, div_neg, pow_succ]
  ring

lemma D_zero_iff_numerator {n : ℕ} {z : ℂ} (hy : z.im ≠ 0) :
    D n z = 0 ↔ (numerator n).eval z = 0 := by
  have havoid (k : ℕ) : z-k ≠ 0 := by
    intro he
    apply hy
    simpa using congrArg Complex.im he
  rw [numerator_eval n (fun k _ ↦ havoid k), mul_eq_zero]
  have hp : (∏ k ∈ range (n+1), (z-(k : ℂ))) ≠ 0 := prod_ne_zero_iff.mpr (fun k _ ↦ havoid k)
  exact ⟨Or.inr, fun h ↦ h.resolve_left hp⟩

lemma upper_reflect {n : ℕ} {z : ℂ} (h : UpperZero n z) :
    UpperZero n ((n : ℂ)-conj z) := by
  have hp : 0 < ((n : ℂ)-conj z).im := by simpa using h.2
  refine ⟨(D_zero_iff_numerator hp.ne').mp ?_, hp⟩
  rw [D_reflected, D_conjugate, (D_zero_iff_numerator h.2.ne').mpr h.1, map_zero, mul_zero]

lemma lower_conjugate {n : ℕ} {z : ℂ} (h : UpperZero n z) :
    (numerator n).eval (conj z) = 0 ∧ (conj z).im < 0 := by
  have hp : (conj z).im < 0 := by simpa using h.2
  refine ⟨(D_zero_iff_numerator hp.ne).mp ?_, hp⟩
  rw [D_conjugate, (D_zero_iff_numerator h.2.ne').mpr h.1, map_zero]

lemma regularized_center {L : ℕ} {y : ℝ} (hy : 0 < y) :
    regularized (L+L) L (L,y) = (⟨0,y⟩ : ℂ) * D (L+L) ⟨(L:ℝ),y⟩ := by
  rw [regularized_value (by omega : L ≤ L+L) _ (nonzero_shift (Or.inr hy))]
  congr 1
  apply Complex.ext <;> simp [asComplex]

lemma central_exists (L : ℕ) (hL : Odd L) :
    ∃ z : ℂ, UpperZero (L+L) z ∧ z.re = (L : ℝ) := by
  let Y := height (L+L)
  let f (y : ℝ) := (regularized (L+L) L (L,y)).re
  have hY := height_pos (L+L)
  have hcont : ContinuousOn f (Set.Icc 0 Y) :=
    continuous_re.comp_continuousOn ((continuous_regularized (L+L) L Y).comp
      (by fun_prop : ContinuousOn (fun y : ℝ ↦ ((L:ℝ), y)) (Set.Icc 0 Y))
      (fun y hy ↦ ⟨⟨le_rfl, by linarith⟩, hy⟩))
  have hzero : f 0 < 0 := by
    dsimp [f]
    rw [regularized_corner, hL.neg_one_pow]
    simp
  have hd := top_imag_neg (n := L+L) (show Even (L+L) from ⟨L, rfl⟩)
    (Nat.cast_nonneg L) (by push_cast; exact le_add_of_nonneg_right (Nat.cast_nonneg L))
  have htop : 0 < f Y := by
    dsimp [f]
    rw [regularized_center hY]
    simpa [mul_re] using neg_pos.mpr (mul_neg_of_pos_of_neg hY hd)
  obtain ⟨y, hy, hv⟩ := intermediate_value_Icc hY.le hcont
    (show (0:ℝ) ∈ Set.Icc (f 0) (f Y) from ⟨hzero.le, htop.le⟩)
  have hy₀ : 0 < y := lt_of_le_of_ne hy.1 (by
    intro he
    have h' : f 0 = 0 := he ▸ hv
    exact hzero.ne h')
  have hreal : (D (L+L) ⟨(L:ℝ),y⟩).re = 0 := by
    rw [center_real L L hL le_rfl, Nat.sub_self, alternating, range_zero, sum_empty]
  have hD : D (L+L) ⟨(L:ℝ),y⟩ = 0 := by
    have hv' : (regularized (L+L) L (L,y)).re = 0 := hv
    rw [regularized_center hy₀] at hv'
    have hi : (D (L+L) ⟨(L:ℝ),y⟩).im = 0 := by
      have hp : y * (D (L+L) ⟨(L:ℝ),y⟩).im = 0 := by
        simpa [mul_re] using hv'
      exact (mul_eq_zero.mp hp).resolve_left hy₀.ne'
    exact Complex.ext hreal hi
  exact ⟨⟨(L:ℝ), y⟩, ⟨(D_zero_iff_numerator hy₀.ne').mp hD, hy₀⟩, rfl⟩

end AlternatingPoles

namespace AlternatingPoles

open Finset Complex Polynomial
open scoped ComplexConjugate
open OMA.S_mo_504205

lemma numerator_nonzero (n : ℕ) : numerator n ≠ 0 := by
  have h0 : (numerator n).eval 0 ≠ 0 := by
    rw [numerator]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    have hzero : 0 ∈ range (n+1) := by simp
    rw [sum_eq_single_of_mem 0 hzero]
    · simp only [pow_zero, one_mul, zero_sub, prod_ne_zero_iff, neg_ne_zero, Nat.cast_ne_zero]
      intro j hj
      exact (mem_erase.mp hj).1
    · intro k hk hkn
      apply mul_eq_zero_of_right
      exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hkn, hzero⟩) (by simp)
  intro hz
  exact h0 (by rw [hz, eval_zero])

lemma numerator_degree_bound (n : ℕ) : (numerator n).natDegree ≤ n := by
  unfold numerator
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine (natDegree_mul_le ..).trans ?_
  rw [natDegree_C, zero_add]
  have he := natDegree_prod_le ((range (n+1)).erase k) (fun j : ℕ ↦ (X-C (j:ℂ)))
  refine he.trans ?_
  simp only [natDegree_X_sub_C, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hk,
    card_range, Nat.add_sub_cancel]
  exact le_rfl

abbrev Slot (m : ℕ) := Option (Bool × Fin m)

def located {m : ℕ} (i : Slot m) (z : ℂ) : Prop :=
  match i with
  | none => z.re = ((4*m+2 : ℕ) : ℝ)/2
  | some (false,k) => LeftRe (k.val+1) z.re
  | some (true,k) => RightRe (4*m+2) (k.val+1) z.re

lemma left_below {m k : ℕ} {x : ℝ} (hk : k ≤ m) (hx : LeftRe k x) :
    x < ((4*m+2 : ℕ) : ℝ) / 2 := by
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
  unfold LeftRe at hx
  push_cast
  linarith [hx.2]

lemma right_above {m k : ℕ} {x : ℝ} (hk : k ≤ m) (hx : RightRe (4*m+2) k x) :
    ((4*m+2 : ℕ) : ℝ) / 2 < x := by
  have he := left_below hk hx
  linarith

lemma left_separate {i j : ℕ} {x : ℝ} (hi : LeftRe i x) (hj : LeftRe j x) : i = j := by
  by_contra hh
  rcases lt_or_gt_of_ne hh with h | h
  · have he : (i : ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [hi.2, hj.1]
  · have he : (j : ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [hj.2, hi.1]

lemma slot_separate {m : ℕ} {i j : Slot m} {z : ℂ}
    (hi : located i z) (hj : located j z) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      rcases j with ⟨b,k⟩
      cases b
      · exact False.elim ((left_below (Nat.succ_le_of_lt k.isLt) hj).ne hi)
      · exact False.elim ((right_above (Nat.succ_le_of_lt k.isLt) hj).ne hi.symm)
  | some i =>
    rcases i with ⟨b,k⟩
    cases j with
    | none =>
      cases b
      · exact False.elim ((left_below (Nat.succ_le_of_lt k.isLt) hi).ne hj)
      · exact False.elim ((right_above (Nat.succ_le_of_lt k.isLt) hi).ne hj.symm)
    | some j =>
      rcases j with ⟨c,l⟩
      cases b <;> cases c
      · have hh := left_separate hi hj
        have he : k = l := Fin.ext (by omega)
        rw [he]
      · have hb := left_below (Nat.succ_le_of_lt k.isLt) hi
        have hc := right_above (Nat.succ_le_of_lt l.isLt) hj
        exact False.elim ((lt_asymm hb) hc)
      · have hb := right_above (Nat.succ_le_of_lt k.isLt) hi
        have hc := left_below (Nat.succ_le_of_lt l.isLt) hj
        exact False.elim ((lt_asymm hb) hc)
      · have hh := left_separate
          (show LeftRe (k.val+1) (((4*m+2 : ℕ) : ℝ)-z.re) from hi)
          (show LeftRe (l.val+1) (((4*m+2 : ℕ) : ℝ)-z.re) from hj)
        have he : k = l := Fin.ext (by omega)
        rw [he]

lemma left_exists (m : ℕ) (k : Fin m) :
    ∃ z : ℂ, UpperZero (4*m+2) z ∧ LeftRe (k.val+1) z.re := by
  let L := 2*k.val+1
  let r := 4*m+2-L
  have hk := k.isLt
  have he : L+r = 4*m+2 := by dsimp [L,r]; omega
  have hL : Odd L := ⟨k.val, rfl⟩
  have hr : L+1 < r := by dsimp [L,r]; omega
  have hn : Even (L+r) := by rw [he]; exact ⟨2*m+1, by omega⟩
  obtain ⟨z,hz,hz₁,hz₂⟩ := left_strip_exists hL hr hn
  rw [he] at hz
  refine ⟨z, hz, ?_, ?_⟩
  · dsimp [L] at hz₁
    push_cast
    push_cast at hz₁
    linarith
  · dsimp [L] at hz₂
    push_cast
    push_cast at hz₂
    linarith

lemma slot_exists {m : ℕ} (i : Slot m) : ∃ z : ℂ, UpperZero (4*m+2) z ∧ located i z := by
  cases i with
  | none =>
    have hodd : Odd (2*m+1) := ⟨m, by omega⟩
    obtain ⟨z,hz,hr⟩ := central_exists (2*m+1) hodd
    rw [show (2*m+1)+(2*m+1) = 4*m+2 by omega] at hz
    refine ⟨z,hz,?_⟩
    change z.re = ((4*m+2 : ℕ) : ℝ)/2
    rw [hr]
    push_cast
    ring
  | some i =>
    rcases i with ⟨b,k⟩
    rcases left_exists m k with ⟨z,hz,hp⟩
    cases b
    · exact ⟨z,hz,hp⟩
    · refine ⟨((4*m+2 : ℕ) : ℂ)-conj z, upper_reflect hz, ?_⟩
      change LeftRe (k.val+1) (((4*m+2 : ℕ) : ℝ) - (((4*m+2 : ℕ) : ℂ)-conj z).re)
      simp only [sub_re, natCast_re, conj_re, sub_sub_cancel]
      exact hp

theorem all_slots (m : ℕ) :
    (∀ i : Slot m, ∃! z : ℂ, UpperZero (4*m+2) z ∧ located i z) ∧
    (∀ z : ℂ, UpperZero (4*m+2) z → ∃ i : Slot m, located i z) ∧
    (∀ z : ℂ, (numerator (4*m+2)).eval z = 0 →
      ∃ u, UpperZero (4*m+2) u ∧ (z = u ∨ z = conj u)) := by
  classical
  let n := 4*m+2
  choose v hv using (fun i : Slot m ↦ slot_exists i)
  have hv_inj : Function.Injective v := by
    intro i j he
    exact slot_separate (he ▸ (hv i).2) (hv j).2
  let w (s : Bool × Slot m) := if s.1 then conj (v s.2) else v s.2
  have hw_inj : Function.Injective w := by
    rintro ⟨b,i⟩ ⟨c,j⟩ he
    have hi : 0 < (v i).im := (hv i).1.2
    have hj : 0 < (v j).im := (hv j).1.2
    cases b <;> cases c
    · exact Prod.ext rfl (hv_inj he)
    · have him := congrArg Complex.im he
      change (v i).im = (conj (v j)).im at him
      rw [conj_im] at him
      linarith
    · have him := congrArg Complex.im he
      change (conj (v i)).im = (v j).im at him
      rw [conj_im] at him
      linarith
    · change conj (v i) = conj (v j) at he
      have he' := congrArg (fun z : ℂ ↦ conj z) he
      exact Prod.ext rfl (hv_inj (by simpa using he'))
  let selected : Finset ℂ := univ.image w
  let allRoots := (numerator n).roots.toFinset
  have hsub : selected ⊆ allRoots := by
    intro z hz
    obtain ⟨⟨b,i⟩, _, rfl⟩ := mem_image.mp hz
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (numerator_nonzero n)).mpr
    cases b
    · exact (hv i).1.1
    · exact (lower_conjugate (hv i).1).1
  have hselected : selected.card = n := by
    rw [card_image_of_injective _ hw_inj]
    simp [Slot, n]
    omega
  have hall : allRoots = selected := by
    apply (eq_of_subset_of_card_le hsub ?_).symm
    rw [hselected]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (numerator_degree_bound n))
  have findsPair (z : ℂ) (hz : (numerator n).eval z = 0) :
      ∃ i : Slot m, z = v i ∨ z = conj (v i) := by
    have hz' : z ∈ allRoots :=
      Multiset.mem_toFinset.mpr ((mem_roots (numerator_nonzero n)).mpr hz)
    rw [hall] at hz'
    obtain ⟨⟨b,i⟩, _, he⟩ := mem_image.mp hz'
    cases b
    · exact ⟨i, Or.inl he.symm⟩
    · exact ⟨i, Or.inr he.symm⟩
  have finds (z : ℂ) (hz : UpperZero n z) : ∃ i : Slot m, z = v i := by
    obtain ⟨i, hi | hi⟩ := findsPair z hz.1
    · exact ⟨i, hi⟩
    · exact False.elim ((not_lt_of_ge hz.2.le) (hi ▸ (lower_conjugate (hv i).1).2))
  refine ⟨fun i ↦ ⟨v i, hv i, ?_⟩, (fun z hz ↦ ?_), fun z hz ↦ ?_⟩
  · rintro z ⟨hz,hzi⟩
    obtain ⟨j, rfl⟩ := finds z hz
    rw [slot_separate (hv j).2 hzi]
  · obtain ⟨j, rfl⟩ := finds z hz
    exact ⟨j, (hv j).2⟩
  · obtain ⟨i, hi⟩ := findsPair z hz
    exact ⟨v i, (hv i).1, hi⟩

theorem exact_places (m : ℕ) :
    let n := 4*m+2
    (∃! z, UpperZero n z ∧ z.re = (n:ℝ)/2) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ m →
      (∃! z, UpperZero n z ∧ LeftRe k z.re) ∧
      (∃! z, UpperZero n z ∧ RightRe n k z.re)) ∧
    (∀ z : ℂ, UpperZero n z → z.re = (n:ℝ)/2 ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (LeftRe k z.re ∨ RightRe n k z.re)) ∧
    (∀ z : ℂ, UpperZero n z → UpperZero n ((n : ℂ) - conj z)) ∧
    (∀ z : ℂ, (numerator n).eval z = 0 → ∃ u, UpperZero n u ∧ (z = u ∨ z = conj u)) := by
  obtain ⟨hu,ha,hp⟩ := all_slots m
  refine ⟨hu none, ?_, ?_, fun _ hz ↦ upper_reflect hz, hp⟩
  · intro k hk₁ hk₂
    let i : Fin m := ⟨k-1, by omega⟩
    have hi : i.val+1 = k := by dsimp [i]; omega
    exact ⟨by simpa [located, hi] using hu (some (false,i)),
      by simpa [located, hi] using hu (some (true,i))⟩
  · intro z hz
    obtain ⟨i,hi⟩ := ha z hz
    cases i with
    | none => exact Or.inl hi
    | some i =>
      rcases i with ⟨b,k⟩
      exact Or.inr ⟨k.val+1, by omega, Nat.succ_le_of_lt k.isLt,
        by
          cases b
          · exact Or.inl hi
          · exact Or.inr hi⟩

end AlternatingPoles

theorem OMA.solution : type_of% @OMA.S_mo_504205.main := by
  intro m _
  exact AlternatingPoles.exact_places m

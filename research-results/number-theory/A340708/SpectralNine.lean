import Mathlib

namespace NineSpectrum

open scoped BigOperators

private noncomputable def gap (t : ℝ) : ℝ :=
  t - 1 - 3 * (t - 1)^2 / (2 * (1 + 2*t)) - Real.log t

private lemma gapD (t : ℝ) (ht : 0 < t) :
    HasDerivAt gap ((t-1)^3 / (t * (1+2*t)^2)) t := by
  have h := (hasDerivAt_id t).sub_const (1 : ℝ)
  have hn := (h.pow 2).const_mul (3 : ℝ)
  have hd := ((hasDerivAt_const t (1 : ℝ)).add
    ((hasDerivAt_id t).const_mul (2 : ℝ))).const_mul (2 : ℝ)
  have hden : (2 : ℝ) * (1 + 2*t) ≠ 0 := by positivity
  have H := (h.sub (hn.div hd hden)).sub (Real.hasDerivAt_log ht.ne')
  convert H using 1
  all_goals first | rfl | skip
  change (t-1)^3 / (t * (1+2*t)^2) =
    1 - (3*(2*(t-1)^1*1)*(2*(1+2*t)) - 3*(t-1)^2*(2*(0+2*1))) /
      (2*(1+2*t))^2 - t⁻¹
  field_simp [ht.ne', hden, show 1 + 2*t ≠ 0 by positivity] <;> ring

lemma log_scalar (y : ℝ) (hy : 0 < y) :
    Real.log y ≤ y - 1 - 3*(y-1)^2 / (2*(1+2*y)) := by
  have h1 : gap 1 = 0 := by norm_num [gap]
  suffices hg : 0 ≤ gap y by
    unfold gap at hg
    linarith
  rcases le_total y 1 with h | h
  · have ha : AntitoneOn gap (Set.Icc y 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro z hz
        exact (gapD z (lt_of_lt_of_le hy hz.1)).continuousAt.continuousWithinAt
      · intro z hz
        have hm : z ∈ Set.Icc y 1 := interior_subset hz
        exact (gapD z (lt_of_lt_of_le hy hm.1)).differentiableAt.differentiableWithinAt
      · intro z hz
        have hm : z ∈ Set.Icc y 1 := interior_subset hz
        have hz0 := lt_of_lt_of_le hy hm.1
        rw [(gapD z hz0).deriv]
        apply div_nonpos_of_nonpos_of_nonneg
        · have hh : z - 1 ≤ 0 := sub_nonpos.mpr hm.2
          calc
            (z-1)^3 = (z-1)^2 * (z-1) := by ring
            _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh
        · positivity
    simpa only [h1] using
      (ha (show y ∈ Set.Icc y 1 from ⟨le_rfl, h⟩)
          (show (1 : ℝ) ∈ Set.Icc y 1 from ⟨h, le_rfl⟩) h)
  · have hm : MonotoneOn gap (Set.Icc 1 y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro z hz
        exact (gapD z (lt_of_lt_of_le zero_lt_one hz.1)).continuousAt.continuousWithinAt
      · intro z hz
        have hm' : z ∈ Set.Icc 1 y := interior_subset hz
        exact (gapD z (lt_of_lt_of_le zero_lt_one hm'.1)).differentiableAt.differentiableWithinAt
      · intro z hz
        have hz' : z ∈ Set.Icc 1 y := interior_subset hz
        have hz0 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hz'.1
        rw [(gapD z hz0).deriv]
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr hz'.1) _)
          (mul_nonneg hz0.le (sq_nonneg _))
    simpa only [h1] using
      (hm (show (1 : ℝ) ∈ Set.Icc 1 y from ⟨le_rfl, h⟩)
          (show y ∈ Set.Icc 1 y from ⟨h, le_rfl⟩) h)

-- c is the coefficient on the *unscaled* squared deviation.
private lemma term_bound (x a c r : ℝ)
    (hx : 0 < x) (ha : 0 < a) (hr : 0 < r)
    (hc : 2*c*a^2*(1+2*(x/a)) ≤ 3) :
    Real.log (r*(x/a)) ≤ (r-1) + x/a - 1 - c*(x-a)^2 := by
  have hy := div_pos hx ha
  have he : (x-a)^2 = a^2*(x/a-1)^2 := by
    field_simp [ha.ne']
  have hb : c*(x-a)^2 ≤ 3*(x/a-1)^2 / (2*(1+2*(x/a))) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(1+2*(x/a)))).2
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (x/a-1))]
  rw [Real.log_mul hr.ne' hy.ne']
  linarith [Real.log_le_sub_one_of_pos hr, log_scalar (x/a) hy]

-- Kept separate so this conversion does not depend on the API of Real.log_prod.
private lemma exp_sum_log {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) :
    Real.exp (∑ i ∈ s, Real.log (f i)) = ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Real.exp_add,
      Real.exp_log (hf i), ih]

private lemma variance8 (x : Fin 8 → ℝ) (a : ℝ) :
    (∑ i, (x i-a)^2) = (∑ i, x i^2) - (2*a)*(∑ i, x i) + 8*a^2 := by
  calc
    _ = ∑ i, (x i^2 - (2*a)*x i + a^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, nsmul_eq_mul]

private lemma certificate (x : Fin 8 → ℝ) (a c r T : ℝ)
    (hx : ∀ i, 0 < x i) (ha : 0 < a) (hr : 0 < r)
    (hc : ∀ i, 2*c*a^2*(1+2*(x i/a)) ≤ 3)
    (budget : 8*(r-1) + (∑ i, x i)/a - 8 -
      c*((∑ i, x i^2) - (2*a)*(∑ i, x i) + 8*a^2) ≤ 0)
    (margin : a^8 < r^8*T) :
    (∏ i, x i) < T := by
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 8)))
    (fun i _ => term_bound (x i) a c r (hx i) ha hr (hc i))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, variance8] at hs
  have hz : (∑ i, Real.log (r*(x i/a))) ≤ 0 := by linarith only [hs, budget]
  have hp := Real.exp_le_exp.mpr hz
  rw [Real.exp_zero, exp_sum_log Finset.univ (fun i => r*(x i/a))
    (fun i => mul_pos hr (div_pos (hx i) ha))] at hp
  simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  have hp' : r^8 * (∏ i, x i) ≤ a^8 := by
    rw [← mul_div_assoc] at hp
    simpa using (div_le_iff₀ (pow_pos ha 8)).mp hp
  exact (mul_lt_mul_iff_right₀ (pow_pos hr 8)).mp (hp'.trans_lt margin)

theorem spectral38 (x : Fin 8 → ℝ) (hx : ∀ i, 0 < x i)
    (hu : ∀ i, x i ≤ 9) (hs : (∑ i, x i) = 38)
    (hq : 200 ≤ ∑ i, x i^2) :
    (∏ i, x i) < 9*22233 := by
  apply certificate x (19/4) (24/1729) (1+(36/133)/8) _ hx
  · norm_num
  · norm_num
  · intro i
    linarith [hu i]
  · rw [hs]
    linarith
  · norm_num

theorem spectral40 (x : Fin 8 → ℝ) (hx : ∀ i, 0 < x i)
    (hu : ∀ i, x i ≤ 9) (hs : (∑ i, x i) = 40)
    (hq : 220 ≤ ∑ i, x i^2) :
    (∏ i, x i) < 9*39918 := by
  apply certificate x 5 (3/230) (1+(6/23)/8) _ hx
  · norm_num
  · norm_num
  · intro i
    linarith [hu i]
  · rw [hs]
    linarith
  · norm_num

end NineSpectrum
#print axioms NineSpectrum.spectral38
#print axioms NineSpectrum.spectral40

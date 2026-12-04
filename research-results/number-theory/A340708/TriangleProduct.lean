import Mathlib

namespace TriangleSpectrum

open scoped BigOperators

private lemma log_three_halves_cert :
    (19 : ℝ) / 48 < Real.log (3 / 2) := by
  have h := Real.log_le_sub_one_of_pos
    (by norm_num : 0 < ((101 / 97 : ℝ)⁻¹))
  rw [Real.log_inv] at h
  have h₁ : (4 : ℝ) / 101 ≤ Real.log (101 / 97) := by
    linarith only [h]
  have h₂ := Real.log_le_log
    (by positivity : 0 < (101 / 97 : ℝ) ^ 10)
    (by norm_num : (101 / 97 : ℝ) ^ 10 ≤ 3 / 2)
  rw [Real.log_pow] at h₂
  linarith only [h₁, h₂]

theorem resistor_product_bound
    (x : Fin 9 → ℝ)
    (hx : ∀ i, 0 < x i)
    (hs : (∑ i, Real.log (x i / 4)) ≤ 19 / 48) :
    (∏ i, x i) < 10 * 39918 := by
  have hlog : Real.log (∏ i, x i / 4) < Real.log (3 / 2) := by
    calc
      Real.log (∏ i, x i / 4) = ∑ i, Real.log (x i / 4) := by
        apply Real.log_prod
        intro i _
        exact ne_of_gt (div_pos (hx i) (by norm_num))
      _ ≤ 19 / 48 := hs
      _ < Real.log (3 / 2) := log_three_halves_cert
  have hp : (∏ i, x i / 4) < 3 / 2 := by
    by_contra! h
    exact (not_lt_of_ge
      (Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 2) h)) hlog
  rw [Finset.prod_div_distrib] at hp
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
  linarith only [hp]

private noncomputable def gap (y : ℝ) : ℝ :=
  let u := y-1
  u-u^2/2+u^3/3 - Real.log y

private theorem gap_deriv (y : ℝ) (hy : 0 < y) :
    HasDerivAt gap ((y-1)^3/y) y := by
  have h := (hasDerivAt_id y).sub_const (1 : ℝ)
  have g := (((h.sub ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)).sub
    (Real.hasDerivAt_log hy.ne'))
  convert g using 1
  all_goals first | rfl | skip
  change (y-1)^3/y = 1 - (2*(y-1)^1*1)/2 + (3*(y-1)^2*1)/3 - y⁻¹
  field_simp [hy.ne']
  ring

private theorem cubic_log (y : ℝ) (hy : 0 < y) :
    Real.log y ≤ y-1 - (y-1)^2/2 + (y-1)^3/3 := by
  have h1 : gap 1 = 0 := by norm_num [gap]
  suffices h : 0 ≤ gap y by unfold gap at h; linarith
  rcases le_total y 1 with h | h
  · have anti : AntitoneOn gap (Set.Icc y 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro z hz
        exact (gap_deriv z (hy.trans_le hz.1)).continuousAt.continuousWithinAt
      · intro z hz
        have hz' : z ∈ Set.Icc y 1 := interior_subset hz
        exact (gap_deriv z (hy.trans_le hz'.1)).differentiableAt.differentiableWithinAt
      · intro z hz
        have hz' : z ∈ Set.Icc y 1 := interior_subset hz
        rw [(gap_deriv z (hy.trans_le hz'.1)).deriv, pow_succ]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hz'.2)) (hy.le.trans hz'.1)
    simpa only [h1] using anti (show y ∈ Set.Icc y 1 from ⟨le_rfl,h⟩) ⟨h,le_rfl⟩ h
  · have mono : MonotoneOn gap (Set.Icc 1 y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro z hz
        exact (gap_deriv z (zero_lt_one.trans_le hz.1)).continuousAt.continuousWithinAt
      · intro z hz
        have hz' : z ∈ Set.Icc 1 y := interior_subset hz
        exact (gap_deriv z (zero_lt_one.trans_le hz'.1)).differentiableAt.differentiableWithinAt
      · intro z hz
        have hz' : z ∈ Set.Icc 1 y := interior_subset hz
        rw [(gap_deriv z (zero_lt_one.trans_le hz'.1)).deriv]
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr hz'.1) _) (zero_le_one.trans hz'.1)
    simpa only [h1] using mono (show (1 : ℝ) ∈ Set.Icc 1 y from ⟨le_rfl,h⟩) ⟨h,le_rfl⟩ h

/-- The three normalized moment conditions of a four-regular ten-vertex graph
with at least six triangles imply the strict product cutoff. -/
theorem of_three_moments (x : Fin 9 → ℝ) (hx : ∀ i, 0 < x i)
    (h1 : (∑ i, (x i/4-1)) = 1) (h2 : (∑ i, (x i/4-1)^2) = 3/2)
    (h3 : (∑ i, (x i/4-1)^3) ≤ 28/64) : (∏ i, x i) < 10*39918 := by
  apply resistor_product_bound x hx
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 9)))
    (fun i _ => cubic_log (x i/4) (div_pos (hx i) (by norm_num)))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div] at h h1
  linarith only [h, h1, h2, h3]

end TriangleSpectrum
#print axioms TriangleSpectrum.resistor_product_bound
#print axioms TriangleSpectrum.of_three_moments

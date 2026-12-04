import Mathlib

namespace NineSpectrum

/-- The secant between 4 and 5 gives a lower bound at every integer. -/
private theorem int_sq_secant (d : ℤ) : 9 * d - 20 ≤ d ^ 2 := by
  by_cases h : d ≤ 4
  · nlinarith only [mul_nonneg (show 0 ≤ 4 - d by omega) (show 0 ≤ 5 - d by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ d - 4 by omega) (show 0 ≤ d - 5 by omega)]

theorem int_degree_sq_lower (d : Fin 9 → ℤ) :
    9 * (∑ i, d i) - 180 ≤ ∑ i, (d i) ^ 2 := by
  simpa [Finset.sum_sub_distrib, ← Finset.mul_sum] using
    Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 9))) (fun i _ => int_sq_secant (d i))

theorem degree_sq_lower_38 (d : Fin 9 → ℕ) (h : ∑ i, d i = 38) :
    162 ≤ ∑ i, (d i) ^ 2 := by
  have hs : ∑ i, (d i : ℤ) = 38 := by exact_mod_cast h
  have hb := int_degree_sq_lower (fun i => (d i : ℤ))
  norm_num [hs] at hb
  exact_mod_cast hb

theorem degree_sq_lower_40 (d : Fin 9 → ℕ) (h : ∑ i, d i = 40) :
    180 ≤ ∑ i, (d i) ^ 2 := by
  have hs : ∑ i, (d i : ℤ) = 40 := by exact_mod_cast h
  have hb := int_degree_sq_lower (fun i => (d i : ℤ))
  norm_num [hs] at hb
  exact_mod_cast hb

end NineSpectrum

#print axioms NineSpectrum.int_degree_sq_lower
#print axioms NineSpectrum.degree_sq_lower_38
#print axioms NineSpectrum.degree_sq_lower_40

import LapMoments
import LapSpectrumCap
import LapCofactorProduct
import DegreeMomentsNine
import SpectralNine

namespace NineSpectrum

open Finset
open OMA.S_oeis_a340708.Tree

private theorem prod_erase_eq (f : Fin 9 → ℝ) (z : Fin 9) :
    (∏ j ∈ univ.erase z, f j) = ∏ j : Fin 8, f (z.succAbove j) := by
  have he : univ.erase z = (univ : Finset (Fin 8)).map z.succAboveEmb := by
    ext j
    simp [Fin.exists_succAbove_eq_iff]
  rw [he, Finset.prod_map]
  rfl

private theorem graph_bound (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (m q T : ℝ) (hT : 0 < T) (hm : (∑ i, (G.degree i : ℝ)) = m)
    (hq : q ≤ (∑ i, (G.degree i : ℝ) ^ 2) + m)
    (bound : ∀ x : Fin 8 → ℝ, (∀ i, 0 < x i) → (∀ i, x i ≤ 9) →
      (∑ i, x i) = m → q ≤ ∑ i, (x i)^2 → (∏ i, x i) < T) :
    (G.lapMatrix ℝ).adjugate.trace < T := by
  let μ := (G.isHermitian_lapMatrix ℝ).eigenvalues
  have hzprod : ∏ i, μ i = 0 := by
    simpa [μ] using ((G.isHermitian_lapMatrix ℝ).det_eq_prod_eigenvalues.symm.trans
      G.det_lapMatrix_eq_zero)
  obtain ⟨z, _, hz⟩ := Finset.prod_eq_zero_iff.mp hzprod
  rw [trace_adj_eq_prod_except_zero _ (G.isHermitian_lapMatrix ℝ) z hz, prod_erase_eq]
  let x (i : Fin 8) := μ (z.succAbove i)
  change (∏ i, x i) < T
  by_cases hp : ∀ i, 0 < x i
  · apply bound x hp (fun i => lap_eigenvalue_le_nine G _)
    · have hs : (∑ i, μ i) = m := (lap_eigenvalue_sum G).trans hm
      rw [Fin.sum_univ_succAbove μ z, hz, zero_add] at hs
      exact hs
    · have hs : (∑ i, (μ i)^2) = (∑ i, (G.degree i : ℝ)^2) + m :=
        (lap_eigenvalue_sq_sum G).trans (by rw [hm])
      rw [Fin.sum_univ_succAbove (fun i => (μ i)^2) z] at hs
      simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_add] at hs
      exact hs.symm ▸ hq
  · push Not at hp
    obtain ⟨i, hi⟩ := hp
    have hn : 0 ≤ x i := (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi hn)]
    exact hT

theorem nine_graph_bound_38 (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (hd : (∑ i, G.degree i) = 38) : (G.lapMatrix ℝ).adjugate.trace < 9 * 22233 := by
  apply graph_bound G 38 200 _ (by norm_num) (by exact_mod_cast hd) _ spectral38
  have h : (162 : ℝ) ≤ ∑ i, (G.degree i : ℝ)^2 := by
    exact_mod_cast degree_sq_lower_38 (fun i => G.degree i) hd
  linarith

theorem nine_graph_bound_40 (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj]
    (hd : (∑ i, G.degree i) = 40) : (G.lapMatrix ℝ).adjugate.trace < 9 * 39918 := by
  apply graph_bound G 40 220 _ (by norm_num) (by exact_mod_cast hd) _ spectral40
  have h : (180 : ℝ) ≤ ∑ i, (G.degree i : ℝ)^2 := by
    exact_mod_cast degree_sq_lower_40 (fun i => G.degree i) hd
  linarith

end NineSpectrum

#print axioms NineSpectrum.nine_graph_bound_38
#print axioms NineSpectrum.nine_graph_bound_40

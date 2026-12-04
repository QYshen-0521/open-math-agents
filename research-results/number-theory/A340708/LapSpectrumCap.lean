import Mathlib

namespace NineSpectrum

open BigOperators Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Completing the graph can only add nonnegative terms to the Laplacian energy. -/
theorem lap_energy_cap (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) :
    v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) ≤ (Fintype.card V : ℝ) * (v ⬝ᵥ v) := by
  rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  calc
    _ ≤ ∑ i : V, ∑ j : V, (v i - v j)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    _ = 2 * (Fintype.card V : ℝ) * (v ⬝ᵥ v) - 2 * (∑ i, v i)^2 := by
      simp_rw [sub_sq]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul, dotProduct, ← sq]
      ring
    _ ≤ _ := by nlinarith only [sq_nonneg (∑ i, v i)]

/-- The spectrum of a simple graph Laplacian is bounded by its number of vertices. -/
theorem lap_eigenvalue_cap (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues i ≤ Fintype.card V := by
  let H := G.isHermitian_lapMatrix ℝ
  let v : V → ℝ := ⇑(H.eigenvectorBasis i)
  have hne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (H.eigenvectorBasis.orthonormal.ne_zero i)
  have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne
    (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j))
    (Ne.symm (dotProduct_self_eq_zero.ne.mpr hne))
  have h := lap_energy_cap G v
  rw [show G.lapMatrix ℝ *ᵥ v = H.eigenvalues i • v from H.mulVec_eigenvectorBasis i,
    dotProduct_smul, smul_eq_mul] at h
  exact (mul_le_mul_iff_left₀ hpos).mp h

theorem lap_eigenvalue_le_nine (G : SimpleGraph (Fin 9)) [DecidableRel G.Adj] (i : Fin 9) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues i ≤ 9 := by
  simpa using lap_eigenvalue_cap G i

end NineSpectrum

#print axioms NineSpectrum.lap_eigenvalue_le_nine

import Mathlib

namespace NineSpectrum

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

section Laplacian

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem lap_trace : (G.lapMatrix ℝ).trace = ∑ i, (G.degree i : ℝ) := by
  simp [Matrix.trace, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]

theorem lap_sq_diag (i : V) :
    ((G.lapMatrix ℝ) ^ 2) i i = (G.degree i : ℝ) ^ 2 + G.degree i := by
  calc
    _ = ∑ j, ((if i = j then (G.degree i : ℝ) ^ 2 else 0) +
        (if G.Adj i j then 1 else 0)) := by
      rw [pow_two, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, pow_two]
      · by_cases ha : G.Adj i j
        · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
            hij, Ne.symm hij, ha, G.adj_symm ha]
        · have h' : ¬ G.Adj j i := fun h => ha (G.adj_symm h)
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
            hij, Ne.symm hij, ha, h']
    _ = _ := by rw [Finset.sum_add_distrib, ← G.degree_eq_sum_if_adj (R := ℝ)]; simp

theorem lap_sq_trace :
    ((G.lapMatrix ℝ) ^ 2).trace = (∑ i, (G.degree i : ℝ) ^ 2) + ∑ i, (G.degree i : ℝ) := by
  simp [Matrix.trace, lap_sq_diag, Finset.sum_add_distrib]

end Laplacian

/-- The trace of the square is the sum of the squared eigenvalues, with multiplicity. -/
theorem trace_sq_hermitian {A : Matrix V V ℝ} (h : A.IsHermitian) :
    (A ^ 2).trace = ∑ i, (h.eigenvalues i) ^ 2 := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  simp [Matrix.diagonal_pow]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem lap_eigenvalue_sum :
    (∑ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i) = ∑ i, (G.degree i : ℝ) := by
  simpa using ((G.isHermitian_lapMatrix ℝ).trace_eq_sum_eigenvalues.symm.trans (lap_trace G))

theorem lap_eigenvalue_sq_sum :
    (∑ i, ((G.isHermitian_lapMatrix ℝ).eigenvalues i) ^ 2) =
      (∑ i, (G.degree i : ℝ) ^ 2) + ∑ i, (G.degree i : ℝ) :=
  (trace_sq_hermitian (G.isHermitian_lapMatrix ℝ)).symm.trans (lap_sq_trace G)

end NineSpectrum

#print axioms NineSpectrum.lap_eigenvalue_sum
#print axioms NineSpectrum.lap_eigenvalue_sq_sum

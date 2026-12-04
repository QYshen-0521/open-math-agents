import TreeMinor
import Mathlib

namespace OMA.S_oeis_a340708.Tree

open Matrix Finset Unitary

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Taking the trace of the adjugate commutes with changing an eigenbasis. -/
private theorem trace_adj_conj (U D W : Matrix V V ℝ) (h : W * U = 1) :
    (U * D * W).adjugate.trace = D.adjugate.trace := by
  rw [adjugate_mul_distrib, adjugate_mul_distrib, ← Matrix.mul_assoc,
    trace_mul_cycle, ← adjugate_mul_distrib, h, adjugate_one, one_mul]

theorem trace_adj_eq_prod_except_zero (A : Matrix V V ℝ) (hA : A.IsHermitian)
    (z : V) (hz : hA.eigenvalues z = 0) :
    A.adjugate.trace = ∏ j ∈ univ.erase z, hA.eigenvalues j := by
  conv_lhs => rw [hA.spectral_theorem, conjStarAlgAut_apply, trace_adj_conj _ _ _ (by simp)]
  rw [adjugate_diagonal, trace_diagonal]
  apply Finset.sum_eq_single z
  · intro i _ hiz
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hiz.symm, mem_univ _⟩)
    simpa using hz
  · simp

/-- The grounded determinant counts the product of all but one zero eigenvalue
after multiplication by the number of vertices. Multiple zero eigenvalues are allowed. -/
theorem lap_cofactor_prod (E : List (V × V)) (ground z : V)
    (hL : ((lap E).map (Int.castRingHom ℝ)).IsHermitian) (hz : hL.eigenvalues z = 0) :
    (Fintype.card V : ℝ) * (cofactor E ground : ℝ) =
      ∏ j ∈ univ.erase z, hL.eigenvalues j := by
  have hm : (lap E).adjugate.map (Int.castRingHom ℝ) =
      ((lap E).map (Int.castRingHom ℝ)).adjugate := (Int.castRingHom ℝ).map_adjugate _
  rw [← trace_adj_eq_prod_except_zero _ hL z hz, ← hm]
  have he (i : V) : (lap E).adjugate i i = cofactor E ground :=
    (adjugate_diagonal_minor _ _).trans (cofactor_ground_independent E i ground)
  simp [Matrix.trace, Matrix.diag, he, nsmul_eq_mul]

end OMA.S_oeis_a340708.Tree

#print axioms OMA.S_oeis_a340708.Tree.lap_cofactor_prod

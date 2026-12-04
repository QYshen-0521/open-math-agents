import Principal

namespace OMA.S_oeis_a340708.Tree

open Matrix

variable {V : Type*} [DecidableEq V]

/-- A unit edge contributes the outer product of its signed incidence row. -/
def rowVec (e : V × V) (v : V) : ℤ :=
  (if e.1 = v then 1 else 0) - (if e.2 = v then 1 else 0)

def edgeMatrix (e : V × V) : Matrix V V ℤ := fun i j => rowVec e i * rowVec e j

/-- Edge-list Laplacian for an arbitrary finite vertex type. -/
def lap : List (V × V) → Matrix V V ℤ
  | [] => 0
  | e :: E => edgeMatrix e + lap E

@[simp] theorem lap_loop_cons (x : V) (E : List (V × V)) : lap ((x,x)::E) = lap E := by
  have h : edgeMatrix (x,x) = 0 := by ext i j; simp [edgeMatrix, rowVec]
  simp [lap, h]

@[simp] theorem lap_reverse_cons (x y : V) (E : List (V × V)) :
    lap ((y,x)::E) = lap ((x,y)::E) := by
  have h : edgeMatrix (y,x) = edgeMatrix (x,y) := by
    ext i j
    simp only [edgeMatrix, rowVec]
    ring
  simp [lap, h]

theorem lap_perm {E F : List (V × V)} (h : E.Perm F) : lap E = lap F := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp [lap, ih]
  | swap a b l => simp [lap, add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

variable [Fintype V]

/-- The grounded integer determinant with every non-ground vertex retained.
It can be zero for a disconnected graph. -/
def cofactor (E : List (V × V)) (t : V) : ℤ :=
  ((lap E).submatrix (fun j : {v : V // v ≠ t} => j.val) Subtype.val).det

theorem lap_row_sum (E : List (V × V)) (i : V) : ∑ j, lap E i j = 0 := by
  induction E with
  | nil => simp [lap]
  | cons e E ih =>
    have h : ∑ j, rowVec e j = 0 := by simp [rowVec, Finset.sum_sub_distrib]
    simp [lap, Matrix.add_apply, Finset.sum_add_distrib, edgeMatrix, ← Finset.mul_sum, h, ih]

omit [Fintype V] in
theorem lap_symm (E : List (V × V)) (i j : V) : lap E i j = lap E j i := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [lap, edgeMatrix, ih, mul_comm]

/-- All grounded principal cofactors of a matrix with zero row and column
sums agree, regardless of its rank. -/
theorem adjugate_diag_equal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hr : ∀ i, ∑ j, A i j = 0) (hc : ∀ j, ∑ i, A i j = 0)
    (s t : ι) : A.adjugate s s = A.adjugate t t := by
  have fincase {m : ℕ} (B : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
      (br : ∀ i, ∑ j, B i j = 0) (bc : ∀ j, ∑ i, B i j = 0) (a b : Fin (m+1)) :
      B.adjugate a a = B.adjugate b b := by
    let U := Int.negOnePow ((a : ℤ) - (b : ℤ))
    have hrow : (B.submatrix a.succAbove a.succAbove).det =
        U • (B.submatrix b.succAbove a.succAbove).det := by
      apply submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det
        (B.submatrix id a.succAbove) _ a b
      funext j
      change (∑ k : Fin (m+1), fun l : Fin m => B k (a.succAbove l)) j = 0
      rw [Finset.sum_apply]
      exact bc (a.succAbove j)
    have hcol : (B.submatrix b.succAbove a.succAbove).det =
        U • (B.submatrix b.succAbove b.succAbove).det := by
      apply submatrix_succAbove_det_eq_negOnePow_submatrix_succAbove_det'
        (B.submatrix b.succAbove id) _ a b
      intro i
      simp [br]
    rw [hcol, smul_smul, Int.units_mul_self, one_smul] at hrow
    simpa [adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul] using hrow
  let m := Fintype.card ι - 1
  have hcard : Fintype.card ι = m + 1 := by
    have : Nonempty ι := ⟨s⟩
    have := Fintype.card_pos (α := ι)
    dsimp [m]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let B := A.submatrix e e
  have br (i : Fin (m+1)) : ∑ j, B i j = 0 := by
    change (∑ j, A (e i) (e j)) = 0
    rw [e.sum_comp, hr]
  have bc (j : Fin (m+1)) : ∑ i, B i j = 0 := by
    change (∑ i, A (e i) (e j)) = 0
    exact (e.sum_comp (fun i => A i (e j))).trans (hc (e j))
  simpa [B, adjugate_submatrix_equiv_self] using fincase B br bc (e.symm s) (e.symm t)

theorem cofactor_ground_independent (E : List (V × V)) (s t : V) : cofactor E s = cofactor E t := by
  have hc (j : V) : ∑ i, lap E i j = 0 := by
    calc
      _ = ∑ i, lap E j i := Finset.sum_congr rfl (fun i _ => lap_symm E i j)
      _ = 0 := lap_row_sum E j
  simpa [cofactor, adjugate_diagonal_minor] using adjugate_diag_equal (lap E) (lap_row_sum E) hc s t

end OMA.S_oeis_a340708.Tree

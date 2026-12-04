import OMAStatements.S_oeis_a340708

namespace OMA.S_oeis_a340708

open Matrix

/-- A diagonal adjugate entry is the principal determinant left after
removing its row and column. No ordering of the finite indices is needed. -/
theorem adjugate_diagonal_minor {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (i : ι) :
    A.adjugate i i = (A.submatrix (fun j : {j : ι // j ≠ i} => j.val) Subtype.val).det := by
  let M := A.updateRow i (Pi.single i 1)
  have h := M.twoBlockTriangular_det (fun j => j ≠ i) (by
    intro a ha b hb
    have hai : a = i := by simpa using ha
    subst a
    simp [M, hb])
  have left : M.toSquareBlockProp (fun j => j ≠ i) =
      A.submatrix (fun j : {j : ι // j ≠ i} => j.val) Subtype.val := by
    ext j k
    change A.updateRow i (Pi.single i 1) j.val k.val = _
    rw [Matrix.updateRow_ne j.property]
    rfl
  have right : M.toSquareBlockProp (fun j => ¬j ≠ i) = 1 := by
    ext j k
    have hj : j.val = i := by simpa using j.property
    have hk : k.val = i := by simpa using k.property
    have heq : j = k := Subtype.ext (hj.trans hk.symm)
    subst k
    change A.updateRow i (Pi.single i 1) j.val j.val = (1 : Matrix _ _ R) j j
    simp [hj]
  rw [left, right, Matrix.det_one, mul_one] at h
  exact (Matrix.adjugate_apply A i i).trans h

end OMA.S_oeis_a340708

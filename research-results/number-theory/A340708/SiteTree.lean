import TreeMinor
import Grounded

namespace OMA.S_oeis_a340708.Tree

open Matrix

/-- The actual support of the website's ambient edge list. -/
def Used {n : ℕ} (E : Resistors n) (v : Vertex n) : Prop :=
  ∃ e, v = (E e).1 ∨ v = (E e).2

instance {n : ℕ} (E : Resistors n) (v : Vertex n) : Decidable (Used E v) := by
  unfold Used
  infer_instance

abbrev UsedVertex {n : ℕ} (E : Resistors n) := {v : Vertex n // Used E v}

def usedEdge {n : ℕ} (E : Resistors n) (e : Fin n) : UsedVertex E × UsedVertex E :=
  (⟨(E e).1, e, Or.inl rfl⟩, ⟨(E e).2, e, Or.inr rfl⟩)

def usedList {n : ℕ} (E : Resistors n) : List (UsedVertex E × UsedVertex E) :=
  List.ofFn (usedEdge E)

@[simp] theorem usedList_length {n : ℕ} (E : Resistors n) : (usedList E).length = n := by simp [usedList]

private def interiorEquiv {n : ℕ} (E : Resistors n) (t : UsedVertex E) :
    Interior E t.val ≃ {j : UsedVertex E // j ≠ t} where
  toFun j := ⟨⟨j.val,j.property.2⟩, fun h => j.property.1 (congrArg Subtype.val h)⟩
  invFun j := ⟨j.val.val, fun h => j.property (Subtype.ext h), j.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem lap_ofFn {V : Type*} [DecidableEq V] {n : ℕ} (E : Fin n → V × V) (v w : V) :
    lap (List.ofFn E) v w = ∑ e, rowVec (E e) v * rowVec (E e) w := by
  induction n with
  | zero => simp [lap]
  | succ n ih => rw [List.ofFn_succ, Fin.sum_univ_succ]; simp [lap, edgeMatrix, ih]

/-- The arbitrary-edge-list determinant used for deletion–contraction
is exactly the grounded matrix determinant extracted from the website. -/
theorem cofactor_usedList {n : ℕ} (E : Resistors n) (t : UsedVertex E) :
    cofactor (usedList E) t = (reducedLap E t.val).det := by
  rw [cofactor, ← Matrix.det_submatrix_equiv_self (interiorEquiv E t)]
  congr 1
  ext i j
  change lap (usedList E) _ _ = _
  rw [usedList, lap_ofFn]
  apply Finset.sum_congr rfl
  intro e _
  change rowVec (usedEdge E e) ((interiorEquiv E t i).val) *
      rowVec (usedEdge E e) ((interiorEquiv E t j).val) =
    incidence ℤ E e i.val * incidence ℤ E e j.val
  simp [rowVec, usedEdge, interiorEquiv, incidence, Subtype.ext_iff]

end OMA.S_oeis_a340708.Tree

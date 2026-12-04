import FastCofactor
import CoreCoverage

namespace OMA.S_oeis_a340708.Tree

open Matrix Canonical

def deleteDet : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → Fin n → ℤ
  | 0, _, t => Fin.elim0 t
  | _k+1, M, t => fastDet (M.submatrix t.succAbove t.succAbove)

theorem deleteDet_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (t : Fin n) :
    deleteDet M t = M.adjugate t t := by
  cases n with
  | zero => exact Fin.elim0 t
  | succ k => simp [deleteDet,fastDet_eq,adjugate_fin_succ_eq_det_submatrix,← two_mul,pow_mul]

def pairNumber : {n : ℕ} → (A : Bits n) → (s t : Fin n) → s ≠ t → ℤ
  | 0, _, s, _, _ => Fin.elim0 s
  | _k+1, A, s, t, h =>
    deleteDet ((lapBits A).submatrix t.succAbove t.succAbove) ((finSuccAboveEquiv t).symm ⟨s,h⟩)

def groundedBits {n : ℕ} (A : Bits n) (q : Fin n) : Matrix {i : Fin n // i ≠ q} {i : Fin n // i ≠ q} ℤ :=
  (lapBits A).submatrix Subtype.val Subtype.val

theorem pairNumber_eq {n : ℕ} (A : Bits n) (s t : Fin n) (hs : s ≠ t) :
    pairNumber A s t hs = (groundedBits A t).adjugate ⟨s,hs⟩ ⟨s,hs⟩ := by
  cases n with
  | zero => exact Fin.elim0 t
  | succ k =>
    let e := finSuccAboveEquiv t
    have he : (lapBits A).submatrix t.succAbove t.succAbove = (groundedBits A t).submatrix e e := by
      ext i j
      rfl
    rw [pairNumber,deleteDet_eq,he,adjugate_submatrix_equiv_self]
    simp [e]

private theorem lap_of_vector {V : Type} [DecidableEq V] {m : ℕ} (P : Fin m → V × V) (i j : V) :
    lap (List.ofFn P) i j = ∑ z, rowVec (P z) i * rowVec (P z) j := by
  induction m with
  | zero => simp [lap]
  | succ m ih => rw [List.ofFn_succ,Fin.sum_univ_succ]; simp [lap,edgeMatrix,ih]

private def interiorLabel {n v : ℕ} (E : Resistors n) (e : Fin v ≃ UsedVertex E) (t : Fin v) :
    {i : Fin v // i ≠ t} ≃ Interior E (e t).val where
  toFun i := ⟨(e i).val,fun h => i.property (e.injective (Subtype.ext h)),(e i).property⟩
  invFun j := ⟨e.symm ⟨j.val,j.property.2⟩,fun h => j.property.1 (by
    have hh := congrArg e h
    simpa using congrArg Subtype.val hh)⟩
  left_inv i := Subtype.ext (e.symm_apply_apply i.val)
  right_inv j := by ext; simp

private theorem grounded_encoded {n v : ℕ} {E : Resistors n} (e : Fin v ≃ UsedVertex E)
    (hl : Loopless (usedList E)) (hp : ¬HasParallel (usedList E)) (t : Fin v) :
    groundedBits (bitsFor (usedList E) e) t =
      (reducedLap E (e t).val).submatrix (interiorLabel E e t) (interiorLabel E e t) := by
  rw [groundedBits,lapBits_bitsFor _ _ hl hp]
  ext i j
  change lap (usedList E) (e i) (e j) = _
  rw [usedList,lap_of_vector]
  apply Finset.sum_congr rfl
  intro z _
  change rowVec (usedEdge E z) (e i) * rowVec (usedEdge E z) (e j) =
    incidence ℤ E z (e i).val * incidence ℤ E z (e j).val
  simp [rowVec,usedEdge,incidence,Subtype.ext_iff]

/-- A two-root minor in the canonical bit matrix is the exact numerator
of the resistance in the original site network. -/
theorem pairNumber_encoded {n v : ℕ} {E : Resistors n} (e : Fin v ≃ UsedVertex E)
    (hl : Loopless (usedList E)) (hp : ¬HasParallel (usedList E)) (s t : Fin v) (hs : s ≠ t) :
    pairNumber (bitsFor (usedList E) e) s t hs =
      twoTerminalMinor E (e t).val (interiorLabel E e t ⟨s,hs⟩) := by
  rw [pairNumber_eq,grounded_encoded e hl hp,adjugate_submatrix_equiv_self,submatrix_apply,
    adjugate_diagonal_minor,twoTerminalMinor]

theorem pairNumber_on_support {n v : ℕ} {E : Resistors n} (e : Fin v ≃ UsedVertex E)
    (hl : Loopless (usedList E)) (hp : ¬HasParallel (usedList E)) (s t : UsedVertex E)
    (hs : s.val ≠ t.val) :
    pairNumber (bitsFor (usedList E) e) (e.symm s) (e.symm t)
      (e.symm.injective.ne (fun h => hs (congrArg Subtype.val h))) =
      twoTerminalMinor E t.val ⟨s.val,hs,s.property⟩ := by
  obtain ⟨s,rfl⟩ := e.surjective s
  obtain ⟨t,rfl⟩ := e.surjective t
  simpa [interiorLabel] using pairNumber_encoded e hl hp s t (fun h => hs (congrArg (fun i => (e i).val) h))

end OMA.S_oeis_a340708.Tree

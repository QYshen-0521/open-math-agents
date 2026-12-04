import EncodedCore

namespace OMA.S_oeis_a340708.Tree

open Matrix Canonical

private def materialize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  .ofArray (.ofFn fun k : Fin (n*n) => A k.divNat k.modNat) Array.size_ofFn

private theorem materialize_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : materialize A = A :=
  Matrix.ofArray_ofFn A

/-- Materializing each Bird iterate keeps repeated matrix reads constant-time. -/
private def birdIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ → Matrix (Fin n) (Fin n) ℤ
  | 0 => A
  | t+1 => materialize (BirdDet.Spec.stepEntry A (birdIter A t))

private theorem birdIter_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) :
    birdIter A t = (BirdDet.Spec.stepEntry A)^[t] A := by
  induction t with
  | zero => rfl
  | succ t ih => rw [birdIter,materialize_eq,ih,Function.iterate_succ_apply']

def fastDet : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | k+1, A => (-1 : ℤ)^k * birdIter (materialize A) k 0 0

/-- The link between the two public Bird representations follows the
scalar summation argument of mathlib's Bird correctness file (Paul Cadman,
Apache 2.0). Its public determinant theorem uses the raw array algorithm. -/
private theorem tail_as_fin {n : ℕ} (i : Fin n) (f : ℕ → ℤ) :
    BirdDet.sumFrom n (i.val+1) f = ∑ k ∈ Finset.Ioi i, f k.val := by
  have interval (lo : ℕ) : BirdDet.sumFrom n lo f = ∑ k ∈ Finset.Ico lo n, f k := by
    induction lo using BirdDet.sumFrom_induct n with
    | step lo h ih => rw [BirdDet.sumFrom_step n lo f h, ih, ← Finset.sum_eq_sum_Ico_succ_bot h f]
    | stop lo h => rw [BirdDet.sumFrom_stop n lo f h,Finset.Ico_eq_empty h,Finset.sum_empty]
  calc
    _ = ∑ k ∈ Finset.Ico (i.val+1) n, f k := interval _
    _ = ∑ k ∈ (Finset.range n).filter (i.val < ·), f k := by congr; ext; aesop
    _ = ∑ k ∈ Finset.range n, if i.val < k then f k else 0 := by rw [Finset.sum_filter]
    _ = ∑ k : Fin n, if i.val < k.val then f k.val else 0 := by rw [← Fin.sum_univ_eq_sum_range]
    _ = _ := by simp [← Finset.sum_filter,Finset.filter_lt_eq_Ioi]

private theorem arrayBird_eq_matrixBird {n : ℕ} (D : Array ℤ) (hD : D.size = n*n) :
    BirdDet.birdDet n D = BirdDet.Spec.birdDet (Matrix.ofArray D hD) := by
  have entries (t : ℕ) (i j : Fin n) :
      ((BirdDet.stepEntry n D)^[t] (BirdDet.get n D)) i.val j.val =
        (BirdDet.Spec.stepEntry (.ofArray D hD))^[t] (.ofArray D hD) i j := by
    rw [Matrix.ofArray_eq_of_getD]
    induction t generalizing i j with
    | zero => simp [BirdDet.get_eq]
    | succ t ih =>
      simp_rw [Function.iterate_succ_apply',BirdDet.stepEntry_eq,BirdDet.Spec.stepEntry_eq,
        tail_as_fin,ih,Matrix.of_apply,BirdDet.get_eq]
  cases n with
  | zero => rfl
  | succ k => simp [BirdDet.birdDet_succ,BirdDet.Spec.birdDetSpec_succ,← entries k]

theorem fastDet_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : fastDet A = A.det := by
  have h := (BirdDet.det_eq_birdDet (.ofFn fun k : Fin (n*n) => A k.divNat k.modNat) Array.size_ofFn).trans
    (arrayBird_eq_matrixBird _ Array.size_ofFn)
  rw [Matrix.ofArray_ofFn] at h
  rw [h]
  cases n with
  | zero => rfl
  | succ k => rw [fastDet,materialize_eq,birdIter_eq,BirdDet.Spec.birdDetSpec_succ]

private def store {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Vector ℤ (n*n) :=
  ⟨Array.ofFn fun k : Fin (n*n) => A k.divNat k.modNat, Array.size_ofFn⟩

private def view {n : ℕ} (v : Vector ℤ (n*n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.ofArray v.toArray v.size_toArray

private theorem view_store {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : view (store A) = A :=
  Matrix.ofArray_ofFn A

/-- Return an array at every step, so evaluating its entries cannot
    re-evaluate the preceding matrix-valued function. -/
private def storedBird {n : ℕ} (A : Vector ℤ (n*n)) : ℕ → Vector ℤ (n*n)
  | 0 => A
  | k+1 => let previous := storedBird A k
           store (BirdDet.Spec.stepEntry (view A) (view previous))

private theorem view_storedBird {n : ℕ} (A : Vector ℤ (n*n)) (k : ℕ) :
    view (storedBird A k) = (BirdDet.Spec.stepEntry (view A))^[k] (view A) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [storedBird, view_store, ih, Function.iterate_succ_apply']

def storedDet : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | k+1, A => (-1 : ℤ)^k * view (storedBird (store A) k) 0 0

theorem storedDet_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : storedDet A = A.det := by
  rw [← fastDet_eq]
  cases n with
  | zero => rfl
  | succ k => rw [storedDet,fastDet,view_storedBird,view_store,materialize_eq,birdIter_eq]

def treeNumber : {n : ℕ} → Bits n → ℤ
  | 0, _ => 0
  | _k+1, A => fastDet ((lapBits A).submatrix Fin.succ Fin.succ)

def storedTree : {n : ℕ} → Bits n → ℤ
  | 0, _ => 0
  | _k+1, A => storedDet ((lapBits A).submatrix Fin.succ Fin.succ)

theorem storedTree_eq {n : ℕ} (A : Bits n) : storedTree A = treeNumber A := by
  cases n with
  | zero => rfl
  | succ k => simp only [storedTree,treeNumber,storedDet_eq,fastDet_eq]

private theorem lapBits_rowSum {n : ℕ} (A : Bits n) (hl : ∀ i, A i i = false) (i : Fin n) :
    ∑ j, lapBits A i j = 0 := by
  have entry (j : Fin n) : lapBits A i j =
      (if i = j then (degree A i : ℤ) else 0) - ((A i j).toNat : ℤ) := by
    by_cases he : i = j
    · subst j; simp [lapBits,hl]
    · cases h : A i j <;> simp [lapBits,he,h]
  simp_rw [entry]
  simp [Finset.sum_sub_distrib,degree]

theorem cofactorBits_independent {n : ℕ} (A : Bits n) (hs : ∀ a b, A a b = A b a)
    (hl : ∀ i, A i i = false) (i j : Fin n) : cofactorBits A i = cofactorBits A j := by
  have symm (a b : Fin n) : lapBits A a b = lapBits A b a := by
    by_cases he : a = b
    · subst b; rfl
    · simp [lapBits,he,Ne.symm he,hs a b]
  have col (b : Fin n) : ∑ a, lapBits A a b = 0 := by
    simpa only [symm _ b] using lapBits_rowSum A hl b
  simpa only [adjugate_diagonal_minor,cofactorBits] using
    adjugate_diag_equal (lapBits A) (lapBits_rowSum A hl) col i j

theorem treeNumber_eq {n : ℕ} (A : Bits n) (hs : ∀ a b, A a b = A b a)
    (hl : ∀ i, A i i = false) (q : Fin n) : treeNumber A = cofactorBits A q := by
  cases n with
  | zero => exact Fin.elim0 q
  | succ k =>
    rw [cofactorBits_independent A hs hl q 0,treeNumber,fastDet_eq,cofactorBits,← adjugate_diagonal_minor,
      adjugate_fin_succ_eq_det_submatrix]
    simp [Fin.succAbove_zero]

end OMA.S_oeis_a340708.Tree

import ScanReduction

namespace OMA.S_oeis_a340708.Canonical

variable {n : ℕ}

/-- Enumerate only the masks for the current row. Evaluate the recursive
    test after the ordering and prefix guards have succeeded. -/
def guardedRows (d : Fin n → ℕ) (test : Bits n → Bool) :
    ℕ → ℕ → Bits n → (Fin n → ℕ) → Bool
  | 0, _, P, _ => test P
  | fuel+1, done, P, need =>
    if hi : done < n then
      let i : Fin n := ⟨done,hi⟩
      if ∀ j, i ≤ j → need j ≤ n-1-i.val then
        checkOn (choices i need) fun M =>
          if OrderedMask d P i M then
            let next := addMask P i M
            if Passes d next (done+1) then guardedRows d test fuel (done+1) next (decNeed need M)
            else true
          else true
      else true
    else true

theorem guardedRows_eq (d : Fin n → ℕ) (test : Bits n → Bool) (fuel done : ℕ)
    (P : Bits n) (need : Fin n → ℕ) :
    guardedRows d test fuel done P need = scanRows d test fuel done P need := by
  induction fuel generalizing done P need with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : done < n
    · let i : Fin n := ⟨done,h⟩
      by_cases cap : ∀ j, i ≤ j → need j ≤ n-1-i.val
      · dsimp only [i] at cap
        simp only [guardedRows, scanRows, dif_pos h, if_pos cap]
        rw [Bool.eq_iff_iff, checkOn_iff, decide_eq_true_eq]
        constructor
        · intro ok M hm ho hp
          simpa only [if_pos ho, if_pos hp, ih] using ok M hm
        · intro ok M hm
          by_cases ho : OrderedMask d P ⟨done,h⟩ M
          · by_cases hp : Passes d (addMask P ⟨done,h⟩ M) (done+1)
            · simpa only [if_pos ho, if_pos hp, ih] using ok M hm ho hp
            · simp only [if_pos ho, if_neg hp]
          · simp only [if_neg ho]
      · dsimp only [i] at cap
        simp only [guardedRows, scanRows, dif_pos h, if_neg cap]
    · simp only [guardedRows, scanRows, dif_neg h]

def guardedScan (n m : ℕ) (test : Bits n → Bool) : Bool :=
  scanDegrees (fun d => guardedRows d test n 0 (fun _ _ => false) d)
    n 0 (2*m) (n-1) (fun _ => 0)

theorem guardedScan_eq (n m : ℕ) (test : Bits n → Bool) : guardedScan n m test = scan n m test := by
  simp only [guardedScan, scan, guardedRows_eq]

end OMA.S_oeis_a340708.Canonical

namespace OMA.S_oeis_a340708.Tree

open Canonical

def guardedOrders (m : ℕ) (test : (v : ℕ) → Bits v → Bool) : Bool :=
  checkOn (Finset.Icc 4 (2*m/3)) fun v => guardedScan v m (test v)

theorem guardedOrders_eq (m : ℕ) (test : (v : ℕ) → Bits v → Bool) :
    guardedOrders m test = everyOrder m test := by
  simp only [guardedOrders, everyOrder, guardedScan_eq]

def storedTreeBound (m : ℕ) (bound : ℤ) : Bool :=
  guardedOrders m fun _ A => decide (storedTree A ≤ bound)

theorem storedTreeBound_eq (m : ℕ) (bound : ℤ) : storedTreeBound m bound = checkTreeBound m bound := by
  simp only [storedTreeBound, checkTreeBound, guardedOrders_eq, storedTree_eq]

private def storedDelete : {n : ℕ} → Matrix (Fin n) (Fin n) ℤ → Fin n → ℤ
  | 0, _, t => Fin.elim0 t
  | _k+1, M, t => storedDet (M.submatrix t.succAbove t.succAbove)

private theorem storedDelete_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (t : Fin n) :
    storedDelete M t = deleteDet M t := by
  cases n with
  | zero => exact Fin.elim0 t
  | succ k => simp only [storedDelete,deleteDet,storedDet_eq,fastDet_eq]

private def storedPair : {v : ℕ} → (A : Bits v) → (s t : Fin v) → s ≠ t → ℤ
  | 0, _, s, _, _ => Fin.elim0 s
  | _k+1, A, s, t, h =>
    storedDelete ((lapBits A).submatrix t.succAbove t.succAbove) ((finSuccAboveEquiv t).symm ⟨s,h⟩)

private theorem storedPair_eq {v : ℕ} (A : Bits v) (s t : Fin v) (h : s ≠ t) :
    storedPair A s t h = pairNumber A s t h := by
  cases v with
  | zero => exact Fin.elim0 s
  | succ k => simp only [storedPair,pairNumber,storedDelete_eq]

private def storedPairs {v : ℕ} (bound : ℕ) (A : Bits v) : Bool :=
  let T := storedTree A
  if T.natAbs ≤ bound then true else
    decide (∀ s t : Fin v, (hs : s ≠ t) → (Rat.divInt (storedPair A s t hs) T).den ≤ bound)

def storedDenBound (m bound : ℕ) : Bool := guardedOrders m fun _ A => storedPairs bound A

theorem storedDenBound_eq (m bound : ℕ) : storedDenBound m bound = checkDenBound m bound := by
  simp only [storedDenBound,checkDenBound,guardedOrders_eq,storedPairs,checkPairs,
    storedTree_eq,storedPair_eq]

end OMA.S_oeis_a340708.Tree

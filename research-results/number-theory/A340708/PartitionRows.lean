import PartitionScan

namespace OMA.S_oeis_a340708.Canonical

variable {n : ℕ}

/-- Concrete states can be replaced after each prefix, instead of retaining
    nested function updates throughout the rest of the row computation. -/
def rowBits (n bits : ℕ) : Bits n := fun i j => bits.testBit (n*i.val+j.val)

@[simp] theorem rowBits_zero (n : ℕ) : rowBits n 0 = fun _ _ => false := by
  funext i j
  simp [rowBits]

def coversMasks (d : Fin n → ℕ) (i : Fin n) (P : Bits n) (need : Fin n → ℕ)
    (ms : List (Finset (Fin n))) : Bool :=
  if ∀ j, i ≤ j → need j ≤ n-1-i.val then
    checkOn (choices i need) fun M =>
      if OrderedMask d P i M then
        if Passes d (addMask P i M) (i.val+1) then decide (M ∈ ms) else true
      else true
  else true

theorem guardedRows_of_masks (d : Fin n → ℕ) (i : Fin n) (P : Bits n) (need : Fin n → ℕ)
    (ms : List (Finset (Fin n))) (fuel : ℕ) (test : Bits n → Bool)
    (cover : coversMasks d i P need ms = true)
    (children : ∀ M ∈ ms, guardedRows d test fuel (i.val+1)
      (addMask P i M) (decNeed need M) = true) :
    guardedRows d test (fuel+1) i.val P need = true := by
  simp only [guardedRows, dif_pos i.isLt]
  by_cases cap : ∀ j, i ≤ j → need j ≤ n-1-i.val
  · simp only [coversMasks, if_pos cap, checkOn_iff] at cover
    simp only [if_pos cap, checkOn_iff]
    intro M hm
    by_cases ho : OrderedMask d P i M
    · by_cases hp : Passes d (addMask P i M) (i.val+1)
      · simpa only [if_pos ho, if_pos hp] using children M
          (of_decide_eq_true (by simpa only [if_pos ho, if_pos hp] using cover M hm))
      · simp only [if_pos ho, if_neg hp]
    · simp only [if_neg ho]
  · simp only [if_neg cap]

end OMA.S_oeis_a340708.Canonical

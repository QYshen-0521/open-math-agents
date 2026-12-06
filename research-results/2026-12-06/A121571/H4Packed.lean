import A121571.H4Rows

namespace DistinctFourth
open Finset OMA.S_oeis_a121571

def mask (cap j : ℕ) : ℕ :=
  let row := fun k => (packedRows cap 71 primeList).getD k 0
  row (64+j) ||| (row (48+j) ||| (row j <<< 2))

theorem mask_spec (cap j q : ℕ) (hj : j ≤ 7) (hq : q ≤ cap)
    (hb : 240*q+145+j ≤ bound) :
    (mask cap j).testBit q = true ↔ Rep (240*q+145+j) := by
  rw [h4_rows j q hj hb]
  simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  rw [packedRows_spec _ _ _ _ _ (by omega) hq,
      packedRows_spec _ _ _ _ _ (by omega) hq,
      packedRows_spec _ _ _ _ _ (by omega) (by omega)]
  simp only [reachable_spec _ primes_distinct, primes_match]

end DistinctFourth
#print axioms DistinctFourth.mask_spec

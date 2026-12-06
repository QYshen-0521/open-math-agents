import A121571.Pages

namespace DistinctFourth
open Finset

/-- Count set bits in the least significant 2^d positions. -/
def pagePop : ℕ → ℕ → ℕ
  | 0, v => if v.testBit 0 then 1 else 0
  | d+1, v => if v = 0 then 0 else
      pagePop d (v % 2^(2^d)) + pagePop d (v >>> (2^d : ℕ))

theorem pagePop_eq (d v : ℕ) :
    pagePop d v = ∑ i ∈ range (2^d), if v.testBit i then 1 else 0 := by
  induction d generalizing v with
  | zero => rw [pagePop,pow_zero,sum_range_one]
  | succ d ih =>
    by_cases h : v = 0
    · simp [pagePop,h]
    rw [pagePop,if_neg h,ih,ih,show 2^(d+1) = 2^d + 2^d by ring, sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [Nat.testBit_mod_two_pow]
      simp [mem_range.mp hi]
    · simp [Nat.testBit_shiftRight]

open scoped Classical in
theorem pageHits (j n len : ℕ) (hj : j ≤ 7) (hlen : len ≤ 4096)
    (hb : ∀ i < len, 240*(4096*n+i)+145+j ≤ bound) :
    ((range len).filter fun i => OMA.S_oeis_a121571.Rep (240*(4096*n+i)+145+j)).card =
      pagePop 12 (pageMask primeList j n % 2^len) := by
  classical
  rw [pagePop_eq,show 2^12 = 4096 by decide, ←sum_filter]
  rw [sum_const,smul_eq_mul,mul_one]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_range,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq]
  by_cases h : i < len
  · have hi : i < 4096 := by omega
    simp only [h,hi,true_and]
    rw [←pageMask_spec j (4096*n+i) hj (hb i h),atBit,show (4096*n+i)/4096 = n by omega,
      show (4096*n+i)%4096 = i by omega]
  · simp [h]

end DistinctFourth
#print axioms DistinctFourth.pageHits


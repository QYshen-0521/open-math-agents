import A121571.H4Exact
import A121571.PageCount

namespace DistinctFourth
open Finset

def pageMisses (j n len : ℕ) : ℕ :=
  len - pagePop 12 (pageMask primeList j n % 2^len)

theorem pageMisses_spec (j n len cap : ℕ) (hj : j ≤ 7) (hl : len ≤ 4096)
    (hc : 4096*n+len ≤ cap+1) (hb : 240*cap+145+j ≤ bound) :
    ∑ i ∈ range len, (if (mask cap j).testBit (4096*n+i) = false then 1 else 0) =
      pageMisses j n len := by
  classical
  have b (i : ℕ) (hi : i < len) : 240*(4096*n+i)+145+j ≤ bound := by omega
  unfold pageMisses
  rw [←pageHits j n len hj hl b,←sum_filter,sum_const,smul_eq_mul,mul_one]
  let P := fun i => OMA.S_oeis_a121571.Rep (240*(4096*n+i)+145+j)
  have he : (range len).filter (fun i => (mask cap j).testBit (4096*n+i) = false) =
      (range len).filter (fun i => ¬P i) := by
    ext i
    simp only [mem_range,mem_filter]
    by_cases hi : i < len
    · rw [show P i ↔ _ from (mask_spec cap j (4096*n+i) hj (by omega) (b i hi)).symm]
      simp [hi]
    · simp [hi]
  rw [he]
  change ((range len).filter fun i => ¬ P i).card = len - ((range len).filter P).card
  have both := card_filter_add_card_filter_not (s := range len) P
  rw [card_range] at both
  omega

theorem pages_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (4096*n), f i = ∑ m ∈ range n, ∑ i ∈ range 4096, f (4096*m+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ _ n,Nat.mul_succ,sum_range_add,ih]

theorem split_misses (cap n l j : ℕ) (hc : cap+1 = 4096*n+l) (hl : l ≤ 4096)
    (hj : j ≤ 7) (hb : 240*cap+145+j ≤ bound) :
    ((range (cap+1)).filter (fun i => (mask cap j).testBit i = false)).card =
      (∑ m ∈ range n, pageMisses j m 4096) + pageMisses j n l := by
  rw [card_filter,hc,sum_range_add,pages_sum,pageMisses_spec j n l cap hj hl (by omega) hb]
  exact congrArg (· + pageMisses j n l)
    (sum_congr (rfl : range n = range n) fun m hm =>
      pageMisses_spec j m 4096 cap hj le_rfl (by have := mem_range.mp hm; omega) hb)

def pageTotal (r : ℕ) : ℕ :=
  (∑ m ∈ range 346120, pageMisses (r-145) m 4096) + pageMisses (r-145) 346120 3004

theorem h4_paged : OMA.R_oeis_a121571_R1_H3_R1.H4 ↔
    ∑ r ∈ Icc 145 152, pageTotal r = 1379519046 := by
  rw [h4_exact]
  have e : ∑ r ∈ Icc 145 152, misses r = ∑ r ∈ Icc 145 152, pageTotal r := by
    apply sum_congr rfl
    intro r hr
    have := mem_Icc.mp hr
    exact split_misses 1417710523 346120 3004 (r-145) (by decide) (by decide)
      (by omega) (by unfold bound; omega)
  rw [e]

end DistinctFourth
#print axioms DistinctFourth.h4_paged

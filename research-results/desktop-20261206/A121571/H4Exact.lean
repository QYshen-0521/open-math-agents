import A121571.H4Packed
import OMAReductions.R_oeis_a121571_R1_H3_R1

namespace DistinctFourth
open Finset OMA.S_oeis_a121571

def misses (r : ℕ) : ℕ :=
  ((range 1417710524).filter (fun q => (mask 1417710523 (r-145)).testBit q = false)).card

open scoped Classical in
theorem misses_spec (r : ℕ) (hr : 145 ≤ r ∧ r ≤ 152) :
    ((range (340250525752 / 240 + 1)).filter (fun q =>
      240*q+r ≤ 340250525752 ∧ 0 < 240*q+r ∧ ¬ Rep (240*q+r))).card = misses r := by
  classical
  unfold misses
  rw [show 340250525752 / 240 + 1 = 1417710524 by decide]
  apply congrArg Finset.card
  ext q
  simp only [mem_filter, mem_range]
  by_cases h : q < 1417710524
  · have eq : 240*q+145+(r-145) = 240*q+r := by omega
    have hb : 240*q+r ≤ 340250525752 := by omega
    have hp : 0 < 240*q+r := by omega
    have hm := mask_spec 1417710523 (r-145) q (by omega) (by omega)
      (by rw [eq]; exact hb)
    rw [eq] at hm
    simp only [h,hb,hp,true_and,←hm,Bool.not_eq_true]
  · simp only [h,false_and]

theorem h4_exact : OMA.R_oeis_a121571_R1_H3_R1.H4 ↔
    ∑ r ∈ Icc 145 152, misses r = 1379519046 := by
  classical
  unfold OMA.R_oeis_a121571_R1_H3_R1.H4
  rw [← sum_filter]
  have eq : (range 240).filter (fun r => 145 ≤ r ∧ r ≤ 152) = Icc 145 152 := by
    ext r
    simp only [mem_filter,mem_range,mem_Icc]
    omega
  rw [eq]
  have e := sum_congr (rfl : Icc 145 152 = Icc 145 152)
    (fun r hr => misses_spec r (mem_Icc.mp hr))
  rw [e]

end DistinctFourth
#print axioms DistinctFourth.h4_exact

import A121571.PageCount
import A121571.Pilot145

namespace DistinctFourth
open Finset

def pilotWord : ℕ := 0x4000000000000010000020000002000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000008000000000000020000000000004000000000000000000001000000000000004000000000000800000000000000000000000000000000000000000002000000000000400000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000400000000000001000000000000200000000000000000000080000000000000200000000000040000000000000000000000000000000000000000000100000000000020000000000000080000000000000000000400000000000000000000000000000000000100000000000000400000200000080000000800000000000100000000000000000000040200000000000140000000000020100000000000000000000040000000000008000000080000020000010000000000000040000000000000000000000

def ps37 : List ℕ := [37,31,29,23,19,17,13,11,7]

theorem ps37_reach (k q : ℕ) (h : q < 8192) :
    Reach large k q ↔ Reach ps37.toFinset k q := by
  rw [show ps37.toFinset = (Icc 7 37).filter Nat.Prime by decide +kernel]
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    refine ⟨s,?_,hk,hw⟩
    intro p hp
    have hh := hs hp
    simp only [large,mem_filter,mem_Icc] at hh ⊢
    refine ⟨⟨hh.1.1,?_⟩,hh.2⟩
    have le : weight p ≤ q := hw ▸ single_le_sum (fun _ _ => Nat.zero_le _) hp
    by_contra! bad
    have lo : weight 38 ≤ weight p := by unfold weight; gcongr; omega
    have num : 8192 ≤ weight 38 := by decide
    omega
  · rintro ⟨s,hs,hk,hw⟩
    refine ⟨s,?_,hk,hw⟩
    intro p hp
    have hh := hs hp
    simp only [large,mem_filter,mem_Icc] at hh ⊢
    exact ⟨⟨hh.1.1,by omega⟩,hh.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem pilotPage : shiftPage (pageRows ps37 4) 2 1 = pilotWord := by decide +kernel

theorem pilotRep (i : ℕ) (hi : i < 4096) :
    OMA.S_oeis_a121571.Rep (240*(4096+i)+149) ↔ pilotWord.testBit i = true := by
  have hb : 240*(4096+i)+145+4 ≤ bound := by unfold bound; omega
  have hm := h4_rows 4 (4096+i) (by decide) hb
  have hn (k : ℕ) (hk : 48 ≤ k) : ¬Reach large k (4096+i) := by
    intro h
    have := minimum48 hk h
    omega
  have e := shiftPage_spec (pageRows ps37 4) 2 (4096+i)
  rw [pageRows_spec,atBit,show (4096+i)/4096=1 by omega,
    show (4096+i)%4096=i by omega,pilotPage] at e
  rw [show 240*(4096+i)+149 = 240*(4096+i)+145+4 by omega,hm,e]
  simp only [hn (64+4) (by decide),hn (48+4) (by decide),false_or,
    Bool.and_eq_true,decide_eq_true_eq,reachable_spec _ (show ps37.Nodup by decide),
    ps37_reach 4 (4096+i-2) (by omega)]

theorem pop_card (d v : ℕ) :
    pagePop d v = ((range (2^d)).filter fun i => v.testBit i = true).card := by
  rw [pagePop_eq,←sum_filter,sum_const,smul_eq_mul,mul_one]

open scoped Classical in
theorem pilotHits :
    ((range 4096).filter fun i => OMA.S_oeis_a121571.Rep (240*(4096+i)+149)).card = 43 := by
  classical
  have cw : pagePop 12 pilotWord = 43 := by decide +kernel
  rw [pop_card,show 2^12=4096 by decide] at cw
  rw [← cw]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_range]
  by_cases h : i < 4096
  · rw [pilotRep i h]
  · simp [h]

#print axioms pilotHits
end DistinctFourth

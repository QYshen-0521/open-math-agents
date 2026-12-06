import A121571.H4Rows

namespace DistinctFourth
open Finset OMA.S_oeis_a121571

theorem deficit_bound {k q : ℕ} (h : Reach large k q) (w : ℕ) :
    k*w ≤ q + ∑ p ∈ large, (w - weight p) := by
  obtain ⟨s,hs,rfl,rfl⟩ := h
  calc
    _ = ∑ _ ∈ s, w := by simp
    _ ≤ ∑ p ∈ s, (weight p + (w-weight p)) := sum_le_sum fun p _ => by omega
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg hs (by intros; exact Nat.zero_le _)) _

theorem minimum48 {k q : ℕ} (hk : 48 ≤ k) (h : Reach large k q) : 112470414 ≤ q := by
  have hd : (∑ p ∈ large, (weight 233 - weight p)) = 476988690 := by decide +kernel
  have ht := deficit_bound h (weight 233)
  rw [hd] at ht
  norm_num [weight] at ht
  omega

theorem prefix145 (q : ℕ) (h : q < 112470414) : Rep (240*q+145) ↔ q = 2 := by
  have hb : 240*q+145+0 ≤ bound := by unfold bound; omega
  have rows := h4_rows 0 q (by decide) hb
  simp only [Nat.add_zero,reach_zero] at rows
  rw [rows]
  have h64 : ¬Reach large 64 q := fun r => by have := minimum48 (by decide) r; omega
  have h48 : ¬Reach large 48 q := fun r => by have := minimum48 (by decide) r; omega
  simp only [h64,h48,false_or]
  omega

open scoped Classical in
theorem prefix145_count :
    ((range 112470414).filter (fun q => ¬Rep (240*q+145))).card = 112470413 := by
  classical
  have eq : (range 112470414).filter (fun q => ¬Rep (240*q+145)) =
      (range 112470414).erase 2 := by
    ext q
    simp only [mem_filter, mem_range, mem_erase]
    by_cases h : q < 112470414
    · rw [prefix145 q h]
      tauto
    · tauto
  rw [eq,card_erase_of_mem (mem_range.mpr (by omega)),card_range]

end DistinctFourth
#print axioms DistinctFourth.prefix145_count

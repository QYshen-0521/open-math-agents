import A121571.BitRows

namespace DistinctFourth
open Finset OMA.S_oeis_a121571

/-- For all eight residues in H4 exactly three small-prime offsets are possible. -/
theorem h4_rows (j q : ℕ) (hj : j ≤ 7) (hb : 240*q+145+j ≤ bound) :
    Rep (240*q+145+j) ↔
      Reach large (64+j) q ∨ Reach large (48+j) q ∨
        (2 ≤ q ∧ Reach large j (q-2)) := by
  rw [rep_iff_rows hb]
  constructor
  · rintro ⟨e,he,k,z,hz,eq⟩
    have hk : k ≤ 75 := by
      obtain ⟨s,hs,hk,hw⟩ := hz
      have h := large_sum hs
      rw [hw,hk] at h
      have hle : (∑ p ∈ s, p^4) ≤ bound := by omega
      exact hk ▸ max_card hs hle
    have ex := extravalue.mpr ⟨e,he,rfl⟩
    simp only [extras,List.mem_cons,List.not_mem_nil,or_false] at ex
    have cases' : (k=64+j ∧ z=q) ∨ (k=48+j ∧ z=q) ∨
        (2 ≤ q ∧ k=j ∧ z=q-2) := by omega
    rcases cases' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨h,rfl,rfl⟩
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr ⟨h,hz⟩)
  · intro h
    rcases h with a | b | ⟨hq,c⟩
    · obtain ⟨e,he,v⟩ := extravalue.mp (show 81 ∈ extras by decide)
      exact ⟨e,he,_,_,a,by omega⟩
    · obtain ⟨e,he,v⟩ := extravalue.mp (show 97 ∈ extras by decide)
      exact ⟨e,he,_,_,b,by omega⟩
    · obtain ⟨e,he,v⟩ := extravalue.mp (show 625 ∈ extras by decide)
      exact ⟨e,he,_,_,c,by omega⟩

end DistinctFourth
#print axioms DistinctFourth.max_card
#print axioms DistinctFourth.h4_rows

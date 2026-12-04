import Canonical

namespace OMA.S_oeis_a340708.Canonical

variable {n : ℕ}

/-- Unresolved neighbors of vertex j just before row i. -/
def pending (A : Bits n) (i : ℕ) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun k => i ≤ k.val ∧ A j k = true)

def mask (A : Bits n) (i : Fin n) : Finset (Fin n) :=
  (Finset.Ioi i).filter (fun j => A i j = true)

@[simp] theorem mem_pending {A : Bits n} {i : ℕ} {j k : Fin n} :
    k ∈ pending A i j ↔ i ≤ k.val ∧ A j k = true := by simp [pending]

@[simp] theorem mem_mask {A : Bits n} {i j : Fin n} :
    j ∈ mask A i ↔ i < j ∧ A i j = true := by simp [mask]

theorem pending_zero (A : Bits n) (j : Fin n) : (pending A 0 j).card = degree A j := by
  have h (k : Fin n) : (A j k).toNat = (if A j k = true then 1 else 0) := by cases A j k <;> rfl
  simp [degree, h, pending]

theorem pending_end (A : Bits n) (j : Fin n) : pending A n j = ∅ := by
  ext k
  simp [not_le.mpr k.isLt]

theorem pending_self {A : Bits n} (hl : ∀ i, A i i = false) (i : Fin n) :
    pending A i.val i = mask A i := by
  ext k
  simp only [mem_pending, mem_mask]
  constructor
  · rintro ⟨h,hk⟩
    refine ⟨lt_of_le_of_ne h ?_, hk⟩
    intro he
    subst k
    simp [hl] at hk
  · exact fun ⟨h,hk⟩ => ⟨h.le,hk⟩

theorem pending_succ {A : Bits n} (hs : ∀ a b, A a b = A b a) (i j : Fin n) :
    (pending A i.val j).card = (pending A (i.val+1) j).card + (A i j).toNat := by
  by_cases h : A j i = true
  · have he : pending A i.val j = insert i (pending A (i.val+1) j) := by
      ext k
      simp only [mem_pending, Finset.mem_insert]
      constructor
      · rintro ⟨hk,he⟩
        rcases eq_or_lt_of_le hk with hh | hh
        · exact Or.inl (Fin.ext hh.symm)
        · exact Or.inr ⟨hh,he⟩
      · rintro (rfl | ⟨hki,he⟩)
        · exact ⟨le_rfl,h⟩
        · exact ⟨by omega,he⟩
    have hnot : i ∉ pending A (i.val+1) j := by simp
    simp [he, hnot, hs i j, h]
  · have he : pending A i.val j = pending A (i.val+1) j := by
      ext k
      simp only [mem_pending]
      constructor
      · rintro ⟨hik,he⟩
        have hne : i.val ≠ k.val := fun hh => h ((Fin.ext hh) ▸ he)
        exact ⟨by omega,he⟩
      · exact fun ⟨hh,he⟩ => ⟨by omega,he⟩
    simp [he, hs i j, Bool.eq_false_iff.mpr h]

theorem pending_capacity {A : Bits n} (hl : ∀ i, A i i = false) (i j : Fin n) (hij : i ≤ j) :
    (pending A i.val j).card ≤ n - 1 - i.val := by
  have hsub : pending A i.val j ⊆ (Finset.Ici i).erase j := by
    intro k hk
    obtain ⟨hik,he⟩ := mem_pending.mp hk
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_Ici.mpr hik⟩
    intro hh
    subst k
    simp [hl] at he
  have h := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_Ici.mpr hij), Fin.card_Ici] at h
  omega

theorem mask_allowed {A : Bits n} (hs : ∀ a b, A a b = A b a) {i j : Fin n}
    (hj : j ∈ mask A i) : 0 < (pending A i.val j).card :=
  Finset.card_pos.mpr ⟨i,mem_pending.mpr ⟨le_rfl,(hs j i).trans (mem_mask.mp hj).2⟩⟩

theorem mask_mandatory {A : Bits n} (hs : ∀ a b, A a b = A b a) (hl : ∀ i, A i i = false)
    {i j : Fin n} (hij : i < j) (h : n-1-i.val-1 < (pending A i.val j).card) :
    j ∈ mask A i := by
  apply mem_mask.mpr
  refine ⟨hij, ?_⟩
  by_contra he
  have hsub : pending A i.val j ⊆ (Finset.Ioi i).erase j := by
    intro k hk
    obtain ⟨hik,hk⟩ := mem_pending.mp hk
    have hki : k ≠ i := by intro hki; subst k; exact he ((hs i j).trans hk)
    have hkj : k ≠ j := by rintro rfl; simp [hl] at hk
    exact Finset.mem_erase.mpr ⟨hkj,Finset.mem_Ioi.mpr (lt_of_le_of_ne hik hki.symm)⟩
  have bound := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_Ioi.mpr hij), Fin.card_Ioi] at bound
  omega

/-- Exact bounds applied by the nonincreasing degree-sequence loop. -/
theorem sequence_window {d : Fin n → ℕ} (hs : Antitone d) (hm : ∀ k, 3 ≤ d k) (i : Fin n) :
    d i + 3*(n-1-i.val) ≤ ∑ k ∈ Finset.Ici i, d k ∧
    (∑ k ∈ Finset.Ici i, d k) ≤ d i * (n-i.val) := by
  constructor
  · rw [Finset.Ici_eq_cons_Ioi, Finset.sum_cons]
    have h : (∑ _k ∈ Finset.Ioi i, 3) ≤ ∑ k ∈ Finset.Ioi i, d k := Finset.sum_le_sum fun k _ => hm k
    simpa [Fin.card_Ioi, Nat.mul_comm] using Nat.add_le_add_left h (d i)
  · have h : (∑ k ∈ Finset.Ici i, d k) ≤ ∑ _k ∈ Finset.Ici i, d i :=
      Finset.sum_le_sum (fun k hk => hs (Finset.mem_Ici.mp hk))
    simpa [Fin.card_Ici, Nat.mul_comm] using h

end OMA.S_oeis_a340708.Canonical

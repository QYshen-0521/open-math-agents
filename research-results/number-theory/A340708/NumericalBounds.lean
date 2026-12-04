import UpperStep

namespace OMA.S_oeis_a340708.Tree

theorem base_zero : UpperAt 0 1 := by
  intro V _ _ E hm q
  have he : E = [] := List.length_eq_zero_iff.mp hm
  subst E
  cases isEmpty_or_nonempty {v : V // v ≠ q} with
  | inl hi =>
    letI := hi
    simp [cofactor, lap]
  | inr hi =>
    letI := hi
    simp [cofactor,lap]

theorem base_one : UpperAt 1 1 := by
  intro V _ _ E hm q
  obtain ⟨⟨x,y⟩,rfl⟩ := List.length_eq_one_iff.mp hm
  by_cases h : x = y
  · subst y
    simpa [cofactor] using base_zero ([] : List (V × V)) rfl q
  · rw [leaf_contraction h [] q (by simp)]
    exact base_zero _ (by simp) _

/-- Recorded simple-core maxima from the external finite graph enumeration.
Missing edge counts below six and seven have no simple minimum-degree-three
core with any edges. -/
def coreTable : ℕ → ℤ
  | 6 => 16
  | 8 => 45
  | 9 => 81
  | 10 => 135
  | 11 => 231
  | 12 => 432
  | 13 => 720
  | 14 => 1280
  | 15 => 2304
  | 16 => 4096
  | 17 => 7168
  | 18 => 12584
  | 19 => 22720
  | 20 => 40960
  | _ => 0

/-- Accumulated upper bounds after deletion and contraction. -/
def uniformTable : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | k+2 => max (coreTable (k+2)) (uniformTable (k+1) + uniformTable k)

theorem uniformTable_nonneg (n : ℕ) : 0 ≤ uniformTable n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h₀ h₁ => exact le_trans (add_nonneg h₁ h₀) (le_max_right _ _)

theorem upper_of_core_table {N : ℕ} (hc : ∀ k ≤ N, CoreUpperAt k (coreTable k)) :
    ∀ k ≤ N, UpperAt k (uniformTable k) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact fun _ => base_zero
  | one => exact fun _ => base_one
  | more k h₀ h₁ =>
    intro hk
    exact upper_step (uniformTable_nonneg _) (uniformTable_nonneg _)
      (h₁ (by omega)) (h₀ (by omega)) (hc _ hk)

end OMA.S_oeis_a340708.Tree

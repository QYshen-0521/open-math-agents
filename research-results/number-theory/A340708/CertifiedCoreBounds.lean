import SmallScans

namespace OMA.S_oeis_a340708.Tree

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem scan_nine : checkTreeBound 9 81 = true := by decide +kernel
theorem scan_ten : checkTreeBound 10 135 = true := by decide +kernel

/-- All simple-core tree-number upper bounds through ten edges. -/
theorem core_upper_through_ten (k : ℕ) (hk : k ≤ 10) : CoreUpperAt k (coreTable k) := by
  by_cases small : k ≤ 5 ∨ k = 7
  · have zero : coreTable k = 0 := by
      rcases small with h | rfl
      · interval_cases k <;> rfl
      · rfl
    rw [zero]
    exact no_small_core small
  · have vals : k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases vals with rfl | rfl | rfl | rfl
    · exact coreUpper_of_scan scan_six
    · exact coreUpper_of_scan scan_eight
    · exact coreUpper_of_scan scan_nine
    · exact coreUpper_of_scan scan_ten

/-- Transfer the verified table to multigraphs by deletion and contraction. -/
theorem upper_through_ten (k : ℕ) (hk : k ≤ 10) : UpperAt k (uniformTable k) :=
  upper_of_core_table core_upper_through_ten k hk

private theorem upper_from_remaining {N : ℕ}
    (checks : ∀ k, 11 ≤ k → k ≤ N → checkTreeBound k (coreTable k) = true) :
    ∀ k ≤ N, UpperAt k (uniformTable k) := by
  apply upper_of_core_table
  intro k hk
  by_cases small : k ≤ 10
  · exact core_upper_through_ten k small
  · exact coreUpper_of_scan (checks k (by omega) hk)

/-- The first outstanding target of upstream reduction #175551. Its 19-edge
    pair scan needs the tree bounds only through 18 edges. -/
theorem denominator19_upper_of_remaining
    (checks : ∀ k, 11 ≤ k → k ≤ 18 → checkTreeBound k (coreTable k) = true)
    (pairs : checkDenBound 19 22233 = true) :
    ∀ d ∈ Denominators 19, d ≤ 22233 := by
  have u := upper_from_remaining checks
  have maximum := greatest_of_denom_scan (m := 17) LowerBounds.denominator19
    (u 18 (by decide)) (u 17 (by decide)) (by decide) pairs
  exact fun _ hd => maximum.2 hd

/-- The second outstanding target of the same reduction. -/
theorem denominator20_upper_of_remaining
    (checks : ∀ k, 11 ≤ k → k ≤ 19 → checkTreeBound k (coreTable k) = true)
    (pairs : checkDenBound 20 39918 = true) :
    ∀ d ∈ Denominators 20, d ≤ 39918 := by
  have u := upper_from_remaining checks
  have maximum := greatest_of_denom_scan (m := 18) LowerBounds.denominator20
    (u 19 (by decide)) (u 18 (by decide)) (by decide) pairs
  exact fun _ hd => maximum.2 hd

end OMA.S_oeis_a340708.Tree

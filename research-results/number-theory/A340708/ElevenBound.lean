import PartitionScan

namespace OMA.S_oeis_a340708.Tree

set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem scan_eleven : checkTreeBound 11 231 = true := by
  rw [← storedTreeBound_eq]
  decide +kernel

theorem core_upper_through_eleven (k : ℕ) (hk : k ≤ 11) : CoreUpperAt k (coreTable k) := by
  by_cases ten : k ≤ 10
  · exact core_upper_through_ten k ten
  · obtain rfl : k = 11 := by omega
    exact coreUpper_of_scan scan_eleven

theorem upper_through_eleven (k : ℕ) (hk : k ≤ 11) : UpperAt k (uniformTable k) :=
  upper_of_core_table core_upper_through_eleven k hk

#print axioms scan_eleven
#print axioms upper_through_eleven

end OMA.S_oeis_a340708.Tree

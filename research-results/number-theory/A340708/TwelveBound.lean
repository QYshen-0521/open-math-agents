import ElevenBound
import Partition12Rows3Split

namespace OMA.S_oeis_a340708.Tree

theorem core_upper_through_twelve (k : ℕ) (hk : k ≤ 12) : CoreUpperAt k (coreTable k) := by
  by_cases earlier : k ≤ 11
  · exact core_upper_through_eleven k earlier
  · obtain rfl : k = 12 := by omega
    exact coreUpper_of_scan Part12.bound

theorem upper_through_twelve (k : ℕ) (hk : k ≤ 12) : UpperAt k (uniformTable k) :=
  upper_of_core_table core_upper_through_twelve k hk

theorem upper_eleven : UpperAt 11 231 := upper_through_eleven 11 (by decide)

theorem upper_twelve : UpperAt 12 432 := upper_through_twelve 12 (by decide)

#print axioms Part12.bound
#print axioms upper_through_twelve
#print axioms upper_twelve

end OMA.S_oeis_a340708.Tree

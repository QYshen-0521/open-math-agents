import TwelveBound
import Partition13Rows3Split

namespace OMA.S_oeis_a340708.Tree

theorem core_upper_through_thirteen (k : ℕ) (hk : k ≤ 13) : CoreUpperAt k (coreTable k) := by
  by_cases earlier : k ≤ 12
  · exact core_upper_through_twelve k earlier
  · obtain rfl : k = 13 := by omega
    exact coreUpper_of_scan Part13.bound

theorem upper_through_thirteen (k : ℕ) (hk : k ≤ 13) : UpperAt k (uniformTable k) :=
  upper_of_core_table core_upper_through_thirteen k hk

theorem upper_thirteen : UpperAt 13 720 := upper_through_thirteen 13 (by decide)

#print axioms Part13.bound
#print axioms upper_through_thirteen
#print axioms upper_thirteen

end OMA.S_oeis_a340708.Tree

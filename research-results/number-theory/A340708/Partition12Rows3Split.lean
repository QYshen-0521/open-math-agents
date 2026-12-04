import DegreeParts.Part12V6D0Rows3
import DegreeParts.Part12V6D1Rows3
import DegreeParts.Part12V6D2Rows3
import DegreeParts.Part12V6D3Rows3
import DegreeParts.Part12V7D0Rows3
import DegreeParts.Part12V7D1Rows3
import DegreeParts.Part12V7D2Rows3
import DegreeParts.Part12V8D0Rows3
import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part12

set_option maxRecDepth 150000
set_option maxHeartbeats 0

private theorem order_4 : guardedScan 4 12 (fun A => decide (storedTree A ≤ (432:ℤ))) = true := by
  apply guardedScan_of_degrees _ _ []
  · decide +kernel
  · intro d h
    simp at h

private theorem order_5 : guardedScan 5 12 (fun A => decide (storedTree A ≤ (432:ℤ))) = true := by
  apply guardedScan_of_degrees _ _ []
  · decide +kernel
  · intro d h
    simp at h

private theorem order_6 : guardedScan 6 12 (fun A => decide (storedTree A ≤ (432:ℤ))) = true := by
  apply guardedScan_of_degrees _ _ [degrees_6_0, degrees_6_1, degrees_6_2, degrees_6_3]
  · decide +kernel
  · intro d h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact rows_6_0
    · exact rows_6_1
    · exact rows_6_2
    · exact rows_6_3

private theorem order_7 : guardedScan 7 12 (fun A => decide (storedTree A ≤ (432:ℤ))) = true := by
  apply guardedScan_of_degrees _ _ [degrees_7_0, degrees_7_1, degrees_7_2]
  · decide +kernel
  · intro d h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact rows_7_0
    · exact rows_7_1
    · exact rows_7_2

private theorem order_8 : guardedScan 8 12 (fun A => decide (storedTree A ≤ (432:ℤ))) = true := by
  apply guardedScan_of_degrees _ _ [degrees_8_0]
  · decide +kernel
  · intro d h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    exact rows_8_0

theorem bound : checkTreeBound 12 432 = true := by
  apply checkTreeBound_of_orders
  intro v lo hi
  interval_cases v
  · exact order_4
  · exact order_5
  · exact order_6
  · exact order_7
  · exact order_8

#print axioms bound
end Part12
end OMA.S_oeis_a340708.Tree

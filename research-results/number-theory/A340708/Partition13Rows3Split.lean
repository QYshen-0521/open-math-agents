import DegreeParts.Part13V6D0Rows3
import DegreeParts.Part13V6D1Rows3
import DegreeParts.Part13V6D2Rows3
import DegreeParts.Part13V7D0Rows3
import DegreeParts.Part13V7D1Rows3
import DegreeParts.Part13V7D2Rows3
import DegreeParts.Part13V7D3Rows3
import DegreeParts.Part13V7D4Rows3
import DegreeParts.Part13V8D0Rows3
import DegreeParts.Part13V8D1Rows3
import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part13

set_option maxRecDepth 150000
set_option maxHeartbeats 0

private theorem order_4 : guardedScan 4 13 (fun A => decide (storedTree A ≤ (720:ℤ))) = true := by
  apply guardedScan_of_degrees _ _ []
  · decide +kernel
  · intro d h
    simp at h

private theorem order_5 : guardedScan 5 13 (fun A => decide (storedTree A ≤ (720:ℤ))) = true := by
  apply guardedScan_of_degrees _ _ []
  · decide +kernel
  · intro d h
    simp at h

private theorem order_6 : guardedScan 6 13 (fun A => decide (storedTree A ≤ (720:ℤ))) = true := by
  apply guardedScan_of_degrees _ _ [degrees_6_0, degrees_6_1, degrees_6_2]
  · decide +kernel
  · intro d h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact rows_6_0
    · exact rows_6_1
    · exact rows_6_2

private theorem order_7 : guardedScan 7 13 (fun A => decide (storedTree A ≤ (720:ℤ))) = true := by
  apply guardedScan_of_degrees _ _ [degrees_7_0, degrees_7_1, degrees_7_2, degrees_7_3, degrees_7_4]
  · decide +kernel
  · intro d h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact rows_7_0
    · exact rows_7_1
    · exact rows_7_2
    · exact rows_7_3
    · exact rows_7_4

private theorem order_8 : guardedScan 8 13 (fun A => decide (storedTree A ≤ (720:ℤ))) = true := by
  apply guardedScan_of_degrees _ _ [degrees_8_0, degrees_8_1]
  · decide +kernel
  · intro d h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact rows_8_0
    · exact rows_8_1

theorem bound : checkTreeBound 13 720 = true := by
  apply checkTreeBound_of_orders
  intro v lo hi
  interval_cases v
  · exact order_4
  · exact order_5
  · exact order_6
  · exact order_7
  · exact order_8

#print axioms bound
end Part13
end OMA.S_oeis_a340708.Tree

import DegreeParts.Part13V8D0Rows3Leaf3
import DegreeParts.Part13V8D0Rows3Leaf4
import DegreeParts.Part13V8D0Rows3Leaf6
import DegreeParts.Part13V8D0Rows3Leaf7
import DegreeParts.Part13V8D0Rows3Leaf8
import DegreeParts.Part13V8D0Rows3Leaf9
import DegreeParts.Part13V8D0Rows3Leaf11
import DegreeParts.Part13V8D0Rows3Leaf12
import DegreeParts.Part13V8D0Rows3Leaf13
import DegreeParts.Part13V8D0Rows3Leaf15
import DegreeParts.Part13V8D0Rows3Leaf16
import DegreeParts.Part13V8D0Rows3Leaf17
import DegreeParts.Part13V8D0Rows3Leaf20
import DegreeParts.Part13V8D0Rows3Leaf21
import DegreeParts.Part13V8D0Rows3Leaf23
import DegreeParts.Part13V8D0Rows3Leaf24
import DegreeParts.Part13V8D0Rows3Leaf25
import DegreeParts.Part13V8D0Rows3Leaf26
import DegreeParts.Part13V8D0Rows3Leaf28
import DegreeParts.Part13V8D0Rows3Leaf29
import DegreeParts.Part13V8D0Rows3Leaf30
import DegreeParts.Part13V8D0Rows3Data

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part13

set_option maxRecDepth 150000
set_option maxHeartbeats 0

private theorem node_8_0_2 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 2 (rowBits 8 12935437598) (![4, 3, 1, 1, 1, 3, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (2 : Fin 8) (rowBits 8 12935437598) (![4, 3, 1, 1, 1, 3, 3, 3] : Fin 8 → ℕ) [({3} : Finset (Fin 8)), ({5} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 8 12935437598) (2 : Fin 8) ({3} : Finset (Fin 8)) = (rowBits 8 13003070750) := by decide +kernel
      have hn : decNeed (![4, 3, 1, 1, 1, 3, 3, 3] : Fin 8 → ℕ) ({3} : Finset (Fin 8)) = (![4, 3, 1, 0, 1, 3, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_3
    · have hb : addMask (rowBits 8 12935437598) (2 : Fin 8) ({5} : Finset (Fin 8)) = (rowBits 8 4410984045854) := by decide +kernel
      have hn : decNeed (![4, 3, 1, 1, 1, 3, 3, 3] : Fin 8 → ℕ) ({5} : Finset (Fin 8)) = (![4, 3, 1, 1, 1, 2, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_4

private theorem node_8_0_5 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 2 (rowBits 8 2203368762654) (![4, 3, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (2 : Fin 8) (rowBits 8 2203368762654) (![4, 3, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) [({3} : Finset (Fin 8)), ({4} : Finset (Fin 8)), ({5} : Finset (Fin 8)), ({6} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · have hb : addMask (rowBits 8 2203368762654) (2 : Fin 8) ({3} : Finset (Fin 8)) = (rowBits 8 2203436395806) := by decide +kernel
      have hn : decNeed (![4, 3, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) ({3} : Finset (Fin 8)) = (![4, 3, 1, 0, 2, 2, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_6
    · have hb : addMask (rowBits 8 2203368762654) (2 : Fin 8) ({4} : Finset (Fin 8)) = (rowBits 8 2220549680414) := by decide +kernel
      have hn : decNeed (![4, 3, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) ({4} : Finset (Fin 8)) = (![4, 3, 1, 1, 1, 2, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_7
    · have hb : addMask (rowBits 8 2203368762654) (2 : Fin 8) ({5} : Finset (Fin 8)) = (rowBits 8 6601417370910) := by decide +kernel
      have hn : decNeed (![4, 3, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) ({5} : Finset (Fin 8)) = (![4, 3, 1, 1, 2, 1, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_8
    · have hb : addMask (rowBits 8 2203368762654) (2 : Fin 8) ({6} : Finset (Fin 8)) = (rowBits 8 1128103279799582) := by decide +kernel
      have hn : decNeed (![4, 3, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) ({6} : Finset (Fin 8)) = (![4, 3, 1, 1, 2, 2, 2, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_9

private theorem node_8_0_10 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 2 (rowBits 8 565153288643870) (![4, 3, 1, 2, 2, 2, 2, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (2 : Fin 8) (rowBits 8 565153288643870) (![4, 3, 1, 2, 2, 2, 2, 3] : Fin 8 → ℕ) [({3} : Finset (Fin 8)), ({5} : Finset (Fin 8)), ({7} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 8 565153288643870) (2 : Fin 8) ({3} : Finset (Fin 8)) = (rowBits 8 565153356277022) := by decide +kernel
      have hn : decNeed (![4, 3, 1, 2, 2, 2, 2, 3] : Fin 8 → ℕ) ({3} : Finset (Fin 8)) = (![4, 3, 1, 1, 2, 2, 2, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_11
    · have hb : addMask (rowBits 8 565153288643870) (2 : Fin 8) ({5} : Finset (Fin 8)) = (rowBits 8 569551337252126) := by decide +kernel
      have hn : decNeed (![4, 3, 1, 2, 2, 2, 2, 3] : Fin 8 → ℕ) ({5} : Finset (Fin 8)) = (![4, 3, 1, 2, 2, 1, 2, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_12
    · have hb : addMask (rowBits 8 565153288643870) (2 : Fin 8) ({7} : Finset (Fin 8)) = (rowBits 8 288795529448744222) := by decide +kernel
      have hn : decNeed (![4, 3, 1, 2, 2, 2, 2, 3] : Fin 8 → ℕ) ({7} : Finset (Fin 8)) = (![4, 3, 1, 2, 2, 2, 2, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_13

private theorem node_8_0_14 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 2 (rowBits 8 144680341364400414) (![4, 3, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (2 : Fin 8) (rowBits 8 144680341364400414) (![4, 3, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) [({3, 4} : Finset (Fin 8)), ({3, 5} : Finset (Fin 8)), ({5, 6} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 8 144680341364400414) (2 : Fin 8) ({3, 4} : Finset (Fin 8)) = (rowBits 8 144680358612951326) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) ({3, 4} : Finset (Fin 8)) = (![4, 3, 2, 1, 1, 2, 2, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_15
    · have hb : addMask (rowBits 8 144680341364400414) (2 : Fin 8) ({3, 5} : Finset (Fin 8)) = (rowBits 8 144684739480641822) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) ({3, 5} : Finset (Fin 8)) = (![4, 3, 2, 1, 2, 1, 2, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_16
    · have hb : addMask (rowBits 8 144680341364400414) (2 : Fin 8) ({5, 6} : Finset (Fin 8)) = (rowBits 8 145810639324045598) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) ({5, 6} : Finset (Fin 8)) = (![4, 3, 2, 2, 2, 1, 1, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_17

private theorem node_8_0_1 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 7 1 (rowBits 8 4311810334) (![4, 3, 2, 2, 2, 3, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (1 : Fin 8) (rowBits 8 4311810334) (![4, 3, 2, 2, 2, 3, 3, 3] : Fin 8 → ℕ) [({2, 3, 4} : Finset (Fin 8)), ({2, 3, 5} : Finset (Fin 8)), ({2, 5, 6} : Finset (Fin 8)), ({5, 6, 7} : Finset (Fin 8))] 6
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · have hb : addMask (rowBits 8 4311810334) (1 : Fin 8) ({2, 3, 4} : Finset (Fin 8)) = (rowBits 8 12935437598) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 2, 3, 3, 3] : Fin 8 → ℕ) ({2, 3, 4} : Finset (Fin 8)) = (![4, 3, 1, 1, 1, 3, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_2
    · have hb : addMask (rowBits 8 4311810334) (1 : Fin 8) ({2, 3, 5} : Finset (Fin 8)) = (rowBits 8 2203368762654) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 2, 3, 3, 3] : Fin 8 → ℕ) ({2, 3, 5} : Finset (Fin 8)) = (![4, 3, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_5
    · have hb : addMask (rowBits 8 4311810334) (1 : Fin 8) ({2, 5, 6} : Finset (Fin 8)) = (rowBits 8 565153288643870) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 2, 3, 3, 3] : Fin 8 → ℕ) ({2, 5, 6} : Finset (Fin 8)) = (![4, 3, 1, 2, 2, 2, 2, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_10
    · have hb : addMask (rowBits 8 4311810334) (1 : Fin 8) ({5, 6, 7} : Finset (Fin 8)) = (rowBits 8 144680341364400414) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 2, 3, 3, 3] : Fin 8 → ℕ) ({5, 6, 7} : Finset (Fin 8)) = (![4, 3, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_14

private theorem node_8_0_19 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 2 (rowBits 8 3311470328892) (![4, 4, 1, 1, 1, 1, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (2 : Fin 8) (rowBits 8 3311470328892) (![4, 4, 1, 1, 1, 1, 3, 3] : Fin 8 → ℕ) [({3} : Finset (Fin 8)), ({6} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 8 3311470328892) (2 : Fin 8) ({3} : Finset (Fin 8)) = (rowBits 8 3311537962044) := by decide +kernel
      have hn : decNeed (![4, 4, 1, 1, 1, 1, 3, 3] : Fin 8 → ℕ) ({3} : Finset (Fin 8)) = (![4, 4, 1, 0, 1, 1, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_20
    · have hb : addMask (rowBits 8 3311470328892) (2 : Fin 8) ({6} : Finset (Fin 8)) = (rowBits 8 1129211381365820) := by decide +kernel
      have hn : decNeed (![4, 4, 1, 1, 1, 1, 3, 3] : Fin 8 → ℕ) ({6} : Finset (Fin 8)) = (![4, 4, 1, 1, 1, 1, 2, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_21

private theorem node_8_0_22 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 2 (rowBits 8 564062400502844) (![4, 4, 1, 1, 1, 2, 2, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (2 : Fin 8) (rowBits 8 564062400502844) (![4, 4, 1, 1, 1, 2, 2, 3] : Fin 8 → ℕ) [({3} : Finset (Fin 8)), ({5} : Finset (Fin 8)), ({6} : Finset (Fin 8)), ({7} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · have hb : addMask (rowBits 8 564062400502844) (2 : Fin 8) ({3} : Finset (Fin 8)) = (rowBits 8 564062468135996) := by decide +kernel
      have hn : decNeed (![4, 4, 1, 1, 1, 2, 2, 3] : Fin 8 → ℕ) ({3} : Finset (Fin 8)) = (![4, 4, 1, 0, 1, 2, 2, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_23
    · have hb : addMask (rowBits 8 564062400502844) (2 : Fin 8) ({5} : Finset (Fin 8)) = (rowBits 8 568460449111100) := by decide +kernel
      have hn : decNeed (![4, 4, 1, 1, 1, 2, 2, 3] : Fin 8 → ℕ) ({5} : Finset (Fin 8)) = (![4, 4, 1, 1, 1, 1, 2, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_24
    · have hb : addMask (rowBits 8 564062400502844) (2 : Fin 8) ({6} : Finset (Fin 8)) = (rowBits 8 1689962311539772) := by decide +kernel
      have hn : decNeed (![4, 4, 1, 1, 1, 2, 2, 3] : Fin 8 → ℕ) ({6} : Finset (Fin 8)) = (![4, 4, 1, 1, 1, 2, 1, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_25
    · have hb : addMask (rowBits 8 564062400502844) (2 : Fin 8) ({7} : Finset (Fin 8)) = (rowBits 8 288794438560603196) := by decide +kernel
      have hn : decNeed (![4, 4, 1, 1, 1, 2, 2, 3] : Fin 8 → ℕ) ({7} : Finset (Fin 8)) = (![4, 4, 1, 1, 1, 2, 2, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_26

private theorem node_8_0_27 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 2 (rowBits 8 144679241886452796) (![4, 4, 1, 1, 2, 2, 2, 2] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (2 : Fin 8) (rowBits 8 144679241886452796) (![4, 4, 1, 1, 2, 2, 2, 2] : Fin 8 → ℕ) [({3} : Finset (Fin 8)), ({4} : Finset (Fin 8)), ({6} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 8 144679241886452796) (2 : Fin 8) ({3} : Finset (Fin 8)) = (rowBits 8 144679241954085948) := by decide +kernel
      have hn : decNeed (![4, 4, 1, 1, 2, 2, 2, 2] : Fin 8 → ℕ) ({3} : Finset (Fin 8)) = (![4, 4, 1, 0, 2, 2, 2, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_28
    · have hb : addMask (rowBits 8 144679241886452796) (2 : Fin 8) ({4} : Finset (Fin 8)) = (rowBits 8 144679259067370556) := by decide +kernel
      have hn : decNeed (![4, 4, 1, 1, 2, 2, 2, 2] : Fin 8 → ℕ) ({4} : Finset (Fin 8)) = (![4, 4, 1, 1, 1, 2, 2, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_29
    · have hb : addMask (rowBits 8 144679241886452796) (2 : Fin 8) ({6} : Finset (Fin 8)) = (rowBits 8 145805141797489724) := by decide +kernel
      have hn : decNeed (![4, 4, 1, 1, 2, 2, 2, 2] : Fin 8 → ℕ) ({6} : Finset (Fin 8)) = (![4, 4, 1, 1, 2, 2, 1, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_30

private theorem node_8_0_18 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 7 1 (rowBits 8 1103823437884) (![4, 4, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (1 : Fin 8) (rowBits 8 1103823437884) (![4, 4, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) [({2, 3, 4, 5} : Finset (Fin 8)), ({2, 3, 4, 6} : Finset (Fin 8)), ({2, 3, 6, 7} : Finset (Fin 8))] 6
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 8 1103823437884) (1 : Fin 8) ({2, 3, 4, 5} : Finset (Fin 8)) = (rowBits 8 3311470328892) := by decide +kernel
      have hn : decNeed (![4, 4, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) ({2, 3, 4, 5} : Finset (Fin 8)) = (![4, 4, 1, 1, 1, 1, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_19
    · have hb : addMask (rowBits 8 1103823437884) (1 : Fin 8) ({2, 3, 4, 6} : Finset (Fin 8)) = (rowBits 8 564062400502844) := by decide +kernel
      have hn : decNeed (![4, 4, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) ({2, 3, 4, 6} : Finset (Fin 8)) = (![4, 4, 1, 1, 1, 2, 2, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_22
    · have hb : addMask (rowBits 8 1103823437884) (1 : Fin 8) ({2, 3, 6, 7} : Finset (Fin 8)) = (rowBits 8 144679241886452796) := by decide +kernel
      have hn : decNeed (![4, 4, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) ({2, 3, 6, 7} : Finset (Fin 8)) = (![4, 4, 1, 1, 2, 2, 2, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_27

private theorem node_8_0_0 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 8 0 (rowBits 8 0) (![4, 4, 3, 3, 3, 3, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (0 : Fin 8) (rowBits 8 0) (![4, 4, 3, 3, 3, 3, 3, 3] : Fin 8 → ℕ) [({1, 2, 3, 4} : Finset (Fin 8)), ({2, 3, 4, 5} : Finset (Fin 8))] 7
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 8 0) (0 : Fin 8) ({1, 2, 3, 4} : Finset (Fin 8)) = (rowBits 8 4311810334) := by decide +kernel
      have hn : decNeed (![4, 4, 3, 3, 3, 3, 3, 3] : Fin 8 → ℕ) ({1, 2, 3, 4} : Finset (Fin 8)) = (![4, 3, 2, 2, 2, 3, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_1
    · have hb : addMask (rowBits 8 0) (0 : Fin 8) ({2, 3, 4, 5} : Finset (Fin 8)) = (rowBits 8 1103823437884) := by decide +kernel
      have hn : decNeed (![4, 4, 3, 3, 3, 3, 3, 3] : Fin 8 → ℕ) ({2, 3, 4, 5} : Finset (Fin 8)) = (![4, 4, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_18

theorem rows_8_0 : treeRows 720 degrees_8_0 = true := by
  simpa only [treeRows, rowBits_zero, degrees_8_0] using node_8_0_0

end Part13
end OMA.S_oeis_a340708.Tree

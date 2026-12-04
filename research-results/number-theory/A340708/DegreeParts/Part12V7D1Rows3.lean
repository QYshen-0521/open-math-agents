import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part12

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def degrees_7_1 : Fin 7 → ℕ := ![5, 4, 3, 3, 3, 3, 3]

private theorem node_7_1_3 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 35179908798) (![5, 3, 1, 0, 1, 2, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_4 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 172610866878) (![5, 3, 1, 1, 1, 1, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_5 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 17627358482110) (![5, 3, 1, 1, 1, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_2 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 2 (rowBits 7 35171389118) (![5, 3, 1, 1, 1, 2, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (2 : Fin 7) (rowBits 7 35171389118) (![5, 3, 1, 1, 1, 2, 3] : Fin 7 → ℕ) [({3} : Finset (Fin 7)), ({5} : Finset (Fin 7)), ({6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 35171389118) (2 : Fin 7) ({3} : Finset (Fin 7)) = (rowBits 7 35179908798) := by decide +kernel
      have hn : decNeed (![5, 3, 1, 1, 1, 2, 3] : Fin 7 → ℕ) ({3} : Finset (Fin 7)) = (![5, 3, 1, 0, 1, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_3
    · have hb : addMask (rowBits 7 35171389118) (2 : Fin 7) ({5} : Finset (Fin 7)) = (rowBits 7 172610866878) := by decide +kernel
      have hn : decNeed (![5, 3, 1, 1, 1, 2, 3] : Fin 7 → ℕ) ({5} : Finset (Fin 7)) = (![5, 3, 1, 1, 1, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_4
    · have hb : addMask (rowBits 7 35171389118) (2 : Fin 7) ({6} : Finset (Fin 7)) = (rowBits 7 17627358482110) := by decide +kernel
      have hn : decNeed (![5, 3, 1, 1, 1, 2, 3] : Fin 7 → ℕ) ({6} : Finset (Fin 7)) = (![5, 3, 1, 1, 1, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_5

private theorem node_7_1_7 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 8830736066238) (![5, 3, 1, 0, 2, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_8 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 8831801550526) (![5, 3, 1, 1, 1, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_9 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 26422914639550) (![5, 3, 1, 1, 2, 2, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_6 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 2 (rowBits 7 8830727546558) (![5, 3, 1, 1, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (2 : Fin 7) (rowBits 7 8830727546558) (![5, 3, 1, 1, 2, 2, 2] : Fin 7 → ℕ) [({3} : Finset (Fin 7)), ({4} : Finset (Fin 7)), ({6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 8830727546558) (2 : Fin 7) ({3} : Finset (Fin 7)) = (rowBits 7 8830736066238) := by decide +kernel
      have hn : decNeed (![5, 3, 1, 1, 2, 2, 2] : Fin 7 → ℕ) ({3} : Finset (Fin 7)) = (![5, 3, 1, 0, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_7
    · have hb : addMask (rowBits 7 8830727546558) (2 : Fin 7) ({4} : Finset (Fin 7)) = (rowBits 7 8831801550526) := by decide +kernel
      have hn : decNeed (![5, 3, 1, 1, 2, 2, 2] : Fin 7 → ℕ) ({4} : Finset (Fin 7)) = (![5, 3, 1, 1, 1, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_8
    · have hb : addMask (rowBits 7 8830727546558) (2 : Fin 7) ({6} : Finset (Fin 7)) = (rowBits 7 26422914639550) := by decide +kernel
      have hn : decNeed (![5, 3, 1, 1, 2, 2, 2] : Fin 7 → ℕ) ({6} : Finset (Fin 7)) = (![5, 3, 1, 1, 2, 2, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_9

private theorem node_7_1_1 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 6 1 (rowBits 7 34630287550) (![5, 3, 2, 2, 2, 2, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (1 : Fin 7) (rowBits 7 34630287550) (![5, 3, 2, 2, 2, 2, 3] : Fin 7 → ℕ) [({2, 3, 4} : Finset (Fin 7)), ({2, 3, 6} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 34630287550) (1 : Fin 7) ({2, 3, 4} : Finset (Fin 7)) = (rowBits 7 35171389118) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 2, 2, 2, 3] : Fin 7 → ℕ) ({2, 3, 4} : Finset (Fin 7)) = (![5, 3, 1, 1, 1, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_2
    · have hb : addMask (rowBits 7 34630287550) (1 : Fin 7) ({2, 3, 6} : Finset (Fin 7)) = (rowBits 7 8830727546558) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 2, 2, 2, 3] : Fin 7 → ℕ) ({2, 3, 6} : Finset (Fin 7)) = (![5, 3, 1, 1, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_6

private theorem node_7_1_12 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 4501945900668) (![5, 4, 1, 0, 1, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_13 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 22094124473980) (![5, 4, 1, 1, 1, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_11 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 2 (rowBits 7 4501937380988) (![5, 4, 1, 1, 1, 1, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (2 : Fin 7) (rowBits 7 4501937380988) (![5, 4, 1, 1, 1, 1, 2] : Fin 7 → ℕ) [({3} : Finset (Fin 7)), ({6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 4501937380988) (2 : Fin 7) ({3} : Finset (Fin 7)) = (rowBits 7 4501945900668) := by decide +kernel
      have hn : decNeed (![5, 4, 1, 1, 1, 1, 2] : Fin 7 → ℕ) ({3} : Finset (Fin 7)) = (![5, 4, 1, 0, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_12
    · have hb : addMask (rowBits 7 4501937380988) (2 : Fin 7) ({6} : Finset (Fin 7)) = (rowBits 7 22094124473980) := by decide +kernel
      have hn : decNeed (![5, 4, 1, 1, 1, 1, 2] : Fin 7 → ℕ) ({6} : Finset (Fin 7)) = (![5, 4, 1, 1, 1, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_13

private theorem node_7_1_10 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 6 1 (rowBits 7 4432676798588) (![5, 4, 2, 2, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (1 : Fin 7) (rowBits 7 4432676798588) (![5, 4, 2, 2, 2, 2, 2] : Fin 7 → ℕ) [({2, 3, 4, 5} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 4432676798588) (1 : Fin 7) ({2, 3, 4, 5} : Finset (Fin 7)) = (rowBits 7 4501937380988) := by decide +kernel
    have hn : decNeed (![5, 4, 2, 2, 2, 2, 2] : Fin 7 → ℕ) ({2, 3, 4, 5} : Finset (Fin 7)) = (![5, 4, 1, 1, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_1_11

private theorem node_7_1_0 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (432:ℤ))) 7 0 (rowBits 7 0) (![5, 4, 3, 3, 3, 3, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (0 : Fin 7) (rowBits 7 0) (![5, 4, 3, 3, 3, 3, 3] : Fin 7 → ℕ) [({1, 2, 3, 4, 5} : Finset (Fin 7)), ({2, 3, 4, 5, 6} : Finset (Fin 7))] 6
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 2, 3, 4, 5} : Finset (Fin 7)) = (rowBits 7 34630287550) := by decide +kernel
      have hn : decNeed (![5, 4, 3, 3, 3, 3, 3] : Fin 7 → ℕ) ({1, 2, 3, 4, 5} : Finset (Fin 7)) = (![5, 3, 2, 2, 2, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_1
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({2, 3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 4432676798588) := by decide +kernel
      have hn : decNeed (![5, 4, 3, 3, 3, 3, 3] : Fin 7 → ℕ) ({2, 3, 4, 5, 6} : Finset (Fin 7)) = (![5, 4, 2, 2, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_10

theorem rows_7_1 : treeRows 432 degrees_7_1 = true := by
  simpa only [treeRows, rowBits_zero, degrees_7_1] using node_7_1_0

end Part12
end OMA.S_oeis_a340708.Tree

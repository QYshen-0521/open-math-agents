import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part13

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def degrees_8_1 : Fin 8 → ℕ := ![5, 3, 3, 3, 3, 3, 3, 3]

private theorem node_8_1_3 : guardedRows degrees_8_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 3 (rowBits 8 1103924759870) (![5, 2, 1, 0, 2, 2, 3, 3] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_1_4 : guardedRows degrees_8_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 3 (rowBits 8 1121038044478) (![5, 2, 1, 1, 1, 2, 3, 3] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_1_5 : guardedRows degrees_8_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 3 (rowBits 8 1127003768163646) (![5, 2, 1, 1, 2, 2, 2, 3] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_1_2 : guardedRows degrees_8_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 2 (rowBits 8 1103857126718) (![5, 2, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_1 (2 : Fin 8) (rowBits 8 1103857126718) (![5, 2, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) [({3} : Finset (Fin 8)), ({4} : Finset (Fin 8)), ({6} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 8 1103857126718) (2 : Fin 8) ({3} : Finset (Fin 8)) = (rowBits 8 1103924759870) := by decide +kernel
      have hn : decNeed (![5, 2, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) ({3} : Finset (Fin 8)) = (![5, 2, 1, 0, 2, 2, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_1_3
    · have hb : addMask (rowBits 8 1103857126718) (2 : Fin 8) ({4} : Finset (Fin 8)) = (rowBits 8 1121038044478) := by decide +kernel
      have hn : decNeed (![5, 2, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) ({4} : Finset (Fin 8)) = (![5, 2, 1, 1, 1, 2, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_1_4
    · have hb : addMask (rowBits 8 1103857126718) (2 : Fin 8) ({6} : Finset (Fin 8)) = (rowBits 8 1127003768163646) := by decide +kernel
      have hn : decNeed (![5, 2, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) ({6} : Finset (Fin 8)) = (![5, 2, 1, 1, 2, 2, 2, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_1_5

private theorem node_8_1_7 : guardedRows degrees_8_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 3 (rowBits 8 1689953688044862) (![5, 2, 1, 2, 2, 2, 1, 3] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_1_8 : guardedRows degrees_8_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 3 (rowBits 8 288794429937108286) (![5, 2, 1, 2, 2, 2, 2, 2] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_1_6 : guardedRows degrees_8_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 2 (rowBits 8 564053777007934) (![5, 2, 1, 2, 2, 2, 2, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_1 (2 : Fin 8) (rowBits 8 564053777007934) (![5, 2, 1, 2, 2, 2, 2, 3] : Fin 8 → ℕ) [({6} : Finset (Fin 8)), ({7} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 8 564053777007934) (2 : Fin 8) ({6} : Finset (Fin 8)) = (rowBits 8 1689953688044862) := by decide +kernel
      have hn : decNeed (![5, 2, 1, 2, 2, 2, 2, 3] : Fin 8 → ℕ) ({6} : Finset (Fin 8)) = (![5, 2, 1, 2, 2, 2, 1, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_1_7
    · have hb : addMask (rowBits 8 564053777007934) (2 : Fin 8) ({7} : Finset (Fin 8)) = (rowBits 8 288794429937108286) := by decide +kernel
      have hn : decNeed (![5, 2, 1, 2, 2, 2, 2, 3] : Fin 8 → ℕ) ({7} : Finset (Fin 8)) = (![5, 2, 1, 2, 2, 2, 2, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_1_8

private theorem node_8_1_10 : guardedRows degrees_8_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 3 (rowBits 8 434035517923901758) (![5, 2, 2, 2, 2, 2, 1, 1] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_1_9 : guardedRows degrees_8_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 2 (rowBits 8 144679241852764478) (![5, 2, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_1 (2 : Fin 8) (rowBits 8 144679241852764478) (![5, 2, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) [({6, 7} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 8 144679241852764478) (2 : Fin 8) ({6, 7} : Finset (Fin 8)) = (rowBits 8 434035517923901758) := by decide +kernel
    have hn : decNeed (![5, 2, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) ({6, 7} : Finset (Fin 8)) = (![5, 2, 2, 2, 2, 2, 1, 1] : Fin 8 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_8_1_10

private theorem node_8_1_1 : guardedRows degrees_8_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 7 1 (rowBits 8 1103823438142) (![5, 2, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_1 (1 : Fin 8) (rowBits 8 1103823438142) (![5, 2, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) [({2, 3} : Finset (Fin 8)), ({2, 6} : Finset (Fin 8)), ({6, 7} : Finset (Fin 8))] 6
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 8 1103823438142) (1 : Fin 8) ({2, 3} : Finset (Fin 8)) = (rowBits 8 1103857126718) := by decide +kernel
      have hn : decNeed (![5, 2, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) ({2, 3} : Finset (Fin 8)) = (![5, 2, 1, 1, 2, 2, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_1_2
    · have hb : addMask (rowBits 8 1103823438142) (1 : Fin 8) ({2, 6} : Finset (Fin 8)) = (rowBits 8 564053777007934) := by decide +kernel
      have hn : decNeed (![5, 2, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) ({2, 6} : Finset (Fin 8)) = (![5, 2, 1, 2, 2, 2, 2, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_1_6
    · have hb : addMask (rowBits 8 1103823438142) (1 : Fin 8) ({6, 7} : Finset (Fin 8)) = (rowBits 8 144679241852764478) := by decide +kernel
      have hn : decNeed (![5, 2, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) ({6, 7} : Finset (Fin 8)) = (![5, 2, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_1_9

private theorem node_8_1_0 : guardedRows degrees_8_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 8 0 (rowBits 8 0) (![5, 3, 3, 3, 3, 3, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_1 (0 : Fin 8) (rowBits 8 0) (![5, 3, 3, 3, 3, 3, 3, 3] : Fin 8 → ℕ) [({1, 2, 3, 4, 5} : Finset (Fin 8))] 7
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 8 0) (0 : Fin 8) ({1, 2, 3, 4, 5} : Finset (Fin 8)) = (rowBits 8 1103823438142) := by decide +kernel
    have hn : decNeed (![5, 3, 3, 3, 3, 3, 3, 3] : Fin 8 → ℕ) ({1, 2, 3, 4, 5} : Finset (Fin 8)) = (![5, 2, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_8_1_1

theorem rows_8_1 : treeRows 720 degrees_8_1 = true := by
  simpa only [treeRows, rowBits_zero, degrees_8_1] using node_8_1_0

end Part13
end OMA.S_oeis_a340708.Tree

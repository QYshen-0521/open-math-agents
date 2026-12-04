import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part12

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def degrees_8_0 : Fin 8 → ℕ := ![3, 3, 3, 3, 3, 3, 3, 3]

private theorem node_8_0_3 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 3 (rowBits 8 118164750) (![3, 2, 1, 0, 3, 3, 3, 3] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_0_4 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 3 (rowBits 8 17231449358) (![3, 2, 1, 1, 2, 3, 3, 3] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_0_2 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 6 2 (rowBits 8 50531598) (![3, 2, 1, 1, 3, 3, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (2 : Fin 8) (rowBits 8 50531598) (![3, 2, 1, 1, 3, 3, 3, 3] : Fin 8 → ℕ) [({3} : Finset (Fin 8)), ({4} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 8 50531598) (2 : Fin 8) ({3} : Finset (Fin 8)) = (rowBits 8 118164750) := by decide +kernel
      have hn : decNeed (![3, 2, 1, 1, 3, 3, 3, 3] : Fin 8 → ℕ) ({3} : Finset (Fin 8)) = (![3, 2, 1, 0, 3, 3, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_3
    · have hb : addMask (rowBits 8 50531598) (2 : Fin 8) ({4} : Finset (Fin 8)) = (rowBits 8 17231449358) := by decide +kernel
      have hn : decNeed (![3, 2, 1, 1, 3, 3, 3, 3] : Fin 8 → ℕ) ({4} : Finset (Fin 8)) = (![3, 2, 1, 1, 2, 3, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_4

private theorem node_8_0_6 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 3 (rowBits 8 25787831566) (![3, 2, 1, 2, 1, 3, 3, 3] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_0_7 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 3 (rowBits 8 4406655522062) (![3, 2, 1, 2, 2, 2, 3, 3] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_0_5 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 6 2 (rowBits 8 8606913806) (![3, 2, 1, 2, 2, 3, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (2 : Fin 8) (rowBits 8 8606913806) (![3, 2, 1, 2, 2, 3, 3, 3] : Fin 8 → ℕ) [({4} : Finset (Fin 8)), ({5} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 8 8606913806) (2 : Fin 8) ({4} : Finset (Fin 8)) = (rowBits 8 25787831566) := by decide +kernel
      have hn : decNeed (![3, 2, 1, 2, 2, 3, 3, 3] : Fin 8 → ℕ) ({4} : Finset (Fin 8)) = (![3, 2, 1, 2, 1, 3, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_6
    · have hb : addMask (rowBits 8 8606913806) (2 : Fin 8) ({5} : Finset (Fin 8)) = (rowBits 8 4406655522062) := by decide +kernel
      have hn : decNeed (![3, 2, 1, 2, 2, 3, 3, 3] : Fin 8 → ℕ) ({5} : Finset (Fin 8)) = (![3, 2, 1, 2, 2, 2, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_7

private theorem node_8_0_9 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 3 (rowBits 8 6622859571470) (![3, 2, 2, 2, 1, 1, 3, 3] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_0_10 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 3 (rowBits 8 1128124722000142) (![3, 2, 2, 2, 1, 2, 2, 3] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_0_11 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 3 (rowBits 8 289358483701182734) (![3, 2, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) = true := by
  decide +kernel

private theorem node_8_0_8 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 6 2 (rowBits 8 2207630045454) (![3, 2, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (2 : Fin 8) (rowBits 8 2207630045454) (![3, 2, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) [({4, 5} : Finset (Fin 8)), ({4, 6} : Finset (Fin 8)), ({6, 7} : Finset (Fin 8))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 8 2207630045454) (2 : Fin 8) ({4, 5} : Finset (Fin 8)) = (rowBits 8 6622859571470) := by decide +kernel
      have hn : decNeed (![3, 2, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) ({4, 5} : Finset (Fin 8)) = (![3, 2, 2, 2, 1, 1, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_9
    · have hb : addMask (rowBits 8 2207630045454) (2 : Fin 8) ({4, 6} : Finset (Fin 8)) = (rowBits 8 1128124722000142) := by decide +kernel
      have hn : decNeed (![3, 2, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) ({4, 6} : Finset (Fin 8)) = (![3, 2, 2, 2, 1, 2, 2, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_10
    · have hb : addMask (rowBits 8 2207630045454) (2 : Fin 8) ({6, 7} : Finset (Fin 8)) = (rowBits 8 289358483701182734) := by decide +kernel
      have hn : decNeed (![3, 2, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) ({6, 7} : Finset (Fin 8)) = (![3, 2, 2, 2, 2, 2, 2, 2] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_11

private theorem node_8_0_1 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 7 1 (rowBits 8 16843022) (![3, 2, 2, 2, 3, 3, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (1 : Fin 8) (rowBits 8 16843022) (![3, 2, 2, 2, 3, 3, 3, 3] : Fin 8 → ℕ) [({2, 3} : Finset (Fin 8)), ({2, 4} : Finset (Fin 8)), ({4, 5} : Finset (Fin 8))] 6
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 8 16843022) (1 : Fin 8) ({2, 3} : Finset (Fin 8)) = (rowBits 8 50531598) := by decide +kernel
      have hn : decNeed (![3, 2, 2, 2, 3, 3, 3, 3] : Fin 8 → ℕ) ({2, 3} : Finset (Fin 8)) = (![3, 2, 1, 1, 3, 3, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_2
    · have hb : addMask (rowBits 8 16843022) (1 : Fin 8) ({2, 4} : Finset (Fin 8)) = (rowBits 8 8606913806) := by decide +kernel
      have hn : decNeed (![3, 2, 2, 2, 3, 3, 3, 3] : Fin 8 → ℕ) ({2, 4} : Finset (Fin 8)) = (![3, 2, 1, 2, 2, 3, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_5
    · have hb : addMask (rowBits 8 16843022) (1 : Fin 8) ({4, 5} : Finset (Fin 8)) = (rowBits 8 2207630045454) := by decide +kernel
      have hn : decNeed (![3, 2, 2, 2, 3, 3, 3, 3] : Fin 8 → ℕ) ({4, 5} : Finset (Fin 8)) = (![3, 2, 2, 2, 2, 2, 3, 3] : Fin 8 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_8_0_8

private theorem node_8_0_0 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 8 0 (rowBits 8 0) (![3, 3, 3, 3, 3, 3, 3, 3] : Fin 8 → ℕ) = true := by
  apply guardedRows_of_masks degrees_8_0 (0 : Fin 8) (rowBits 8 0) (![3, 3, 3, 3, 3, 3, 3, 3] : Fin 8 → ℕ) [({1, 2, 3} : Finset (Fin 8))] 7
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 8 0) (0 : Fin 8) ({1, 2, 3} : Finset (Fin 8)) = (rowBits 8 16843022) := by decide +kernel
    have hn : decNeed (![3, 3, 3, 3, 3, 3, 3, 3] : Fin 8 → ℕ) ({1, 2, 3} : Finset (Fin 8)) = (![3, 2, 2, 2, 3, 3, 3, 3] : Fin 8 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_8_0_1

theorem rows_8_0 : treeRows 432 degrees_8_0 = true := by
  simpa only [treeRows, rowBits_zero, degrees_8_0] using node_8_0_0

end Part12
end OMA.S_oeis_a340708.Tree

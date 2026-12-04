import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part12

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def degrees_7_0 : Fin 7 → ℕ := ![4, 4, 4, 3, 3, 3, 3]

private theorem node_7_0_3 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 1894174366) (![4, 3, 2, 0, 0, 3, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_4 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 138259648158) (![4, 3, 2, 0, 1, 2, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_5 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 17730438221470) (![4, 3, 2, 1, 1, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_2 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 2 (rowBits 7 811650718) (![4, 3, 2, 1, 1, 3, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 811650718) (![4, 3, 2, 1, 1, 3, 3] : Fin 7 → ℕ) [({3, 4} : Finset (Fin 7)), ({3, 5} : Finset (Fin 7)), ({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 811650718) (2 : Fin 7) ({3, 4} : Finset (Fin 7)) = (rowBits 7 1894174366) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 1, 1, 3, 3] : Fin 7 → ℕ) ({3, 4} : Finset (Fin 7)) = (![4, 3, 2, 0, 0, 3, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_3
    · have hb : addMask (rowBits 7 811650718) (2 : Fin 7) ({3, 5} : Finset (Fin 7)) = (rowBits 7 138259648158) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 1, 1, 3, 3] : Fin 7 → ℕ) ({3, 5} : Finset (Fin 7)) = (![4, 3, 2, 0, 1, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_4
    · have hb : addMask (rowBits 7 811650718) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 17730438221470) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 1, 1, 3, 3] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![4, 3, 2, 1, 1, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_5

private theorem node_7_0_7 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 206442256030) (![4, 3, 2, 0, 2, 1, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_8 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 17661189871262) (![4, 3, 2, 0, 2, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_9 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 207507740318) (![4, 3, 2, 1, 1, 1, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_10 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 17662255355550) (![4, 3, 2, 1, 1, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_11 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 17798620829342) (![4, 3, 2, 1, 2, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_6 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 2 (rowBits 7 68994258590) (![4, 3, 2, 1, 2, 2, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 68994258590) (![4, 3, 2, 1, 2, 2, 3] : Fin 7 → ℕ) [({3, 5} : Finset (Fin 7)), ({3, 6} : Finset (Fin 7)), ({4, 5} : Finset (Fin 7)), ({4, 6} : Finset (Fin 7)), ({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · have hb : addMask (rowBits 7 68994258590) (2 : Fin 7) ({3, 5} : Finset (Fin 7)) = (rowBits 7 206442256030) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 1, 2, 2, 3] : Fin 7 → ℕ) ({3, 5} : Finset (Fin 7)) = (![4, 3, 2, 0, 2, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_7
    · have hb : addMask (rowBits 7 68994258590) (2 : Fin 7) ({3, 6} : Finset (Fin 7)) = (rowBits 7 17661189871262) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 1, 2, 2, 3] : Fin 7 → ℕ) ({3, 6} : Finset (Fin 7)) = (![4, 3, 2, 0, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_8
    · have hb : addMask (rowBits 7 68994258590) (2 : Fin 7) ({4, 5} : Finset (Fin 7)) = (rowBits 7 207507740318) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 1, 2, 2, 3] : Fin 7 → ℕ) ({4, 5} : Finset (Fin 7)) = (![4, 3, 2, 1, 1, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_9
    · have hb : addMask (rowBits 7 68994258590) (2 : Fin 7) ({4, 6} : Finset (Fin 7)) = (rowBits 7 17662255355550) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 1, 2, 2, 3] : Fin 7 → ℕ) ({4, 6} : Finset (Fin 7)) = (![4, 3, 2, 1, 1, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_10
    · have hb : addMask (rowBits 7 68994258590) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 17798620829342) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 1, 2, 2, 3] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![4, 3, 2, 1, 2, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_11

private theorem node_7_0_13 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 26594709664414) (![4, 3, 2, 2, 2, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_12 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 2 (rowBits 7 8865083093662) (![4, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 8865083093662) (![4, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) [({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 8865083093662) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 26594709664414) := by decide +kernel
    have hn : decNeed (![4, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![4, 3, 2, 2, 2, 1, 1] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_0_13

private theorem node_7_0_15 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 208053099678) (![4, 3, 3, 0, 0, 1, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_16 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 17662800714910) (![4, 3, 3, 0, 0, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_17 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 17799166188702) (![4, 3, 3, 0, 1, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_14 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 2 (rowBits 7 69531098270) (![4, 3, 3, 1, 1, 2, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 69531098270) (![4, 3, 3, 1, 1, 2, 3] : Fin 7 → ℕ) [({3, 4, 5} : Finset (Fin 7)), ({3, 4, 6} : Finset (Fin 7)), ({3, 5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 69531098270) (2 : Fin 7) ({3, 4, 5} : Finset (Fin 7)) = (rowBits 7 208053099678) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 1, 1, 2, 3] : Fin 7 → ℕ) ({3, 4, 5} : Finset (Fin 7)) = (![4, 3, 3, 0, 0, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_15
    · have hb : addMask (rowBits 7 69531098270) (2 : Fin 7) ({3, 4, 6} : Finset (Fin 7)) = (rowBits 7 17662800714910) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 1, 1, 2, 3] : Fin 7 → ℕ) ({3, 4, 6} : Finset (Fin 7)) = (![4, 3, 3, 0, 0, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_16
    · have hb : addMask (rowBits 7 69531098270) (2 : Fin 7) ({3, 5, 6} : Finset (Fin 7)) = (rowBits 7 17799166188702) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 1, 1, 2, 3] : Fin 7 → ℕ) ({3, 5, 6} : Finset (Fin 7)) = (![4, 3, 3, 0, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_17

private theorem node_7_0_19 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 26594722346142) (![4, 3, 3, 0, 2, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_20 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 26595787830430) (![4, 3, 3, 1, 1, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_18 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 2 (rowBits 7 8865087255710) (![4, 3, 3, 1, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 8865087255710) (![4, 3, 3, 1, 2, 2, 2] : Fin 7 → ℕ) [({3, 5, 6} : Finset (Fin 7)), ({4, 5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 8865087255710) (2 : Fin 7) ({3, 5, 6} : Finset (Fin 7)) = (rowBits 7 26594722346142) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 1, 2, 2, 2] : Fin 7 → ℕ) ({3, 5, 6} : Finset (Fin 7)) = (![4, 3, 3, 0, 2, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_19
    · have hb : addMask (rowBits 7 8865087255710) (2 : Fin 7) ({4, 5, 6} : Finset (Fin 7)) = (rowBits 7 26595787830430) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 1, 2, 2, 2] : Fin 7 → ℕ) ({4, 5, 6} : Finset (Fin 7)) = (![4, 3, 3, 1, 1, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_20

private theorem node_7_0_1 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 6 1 (rowBits 7 270549150) (![4, 3, 3, 2, 2, 3, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (1 : Fin 7) (rowBits 7 270549150) (![4, 3, 3, 2, 2, 3, 3] : Fin 7 → ℕ) [({2, 3, 4} : Finset (Fin 7)), ({2, 3, 5} : Finset (Fin 7)), ({2, 5, 6} : Finset (Fin 7)), ({3, 4, 5} : Finset (Fin 7)), ({3, 5, 6} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · have hb : addMask (rowBits 7 270549150) (1 : Fin 7) ({2, 3, 4} : Finset (Fin 7)) = (rowBits 7 811650718) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 2, 2, 3, 3] : Fin 7 → ℕ) ({2, 3, 4} : Finset (Fin 7)) = (![4, 3, 2, 1, 1, 3, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_2
    · have hb : addMask (rowBits 7 270549150) (1 : Fin 7) ({2, 3, 5} : Finset (Fin 7)) = (rowBits 7 68994258590) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 2, 2, 3, 3] : Fin 7 → ℕ) ({2, 3, 5} : Finset (Fin 7)) = (![4, 3, 2, 1, 2, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_6
    · have hb : addMask (rowBits 7 270549150) (1 : Fin 7) ({2, 5, 6} : Finset (Fin 7)) = (rowBits 7 8865083093662) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 2, 2, 3, 3] : Fin 7 → ℕ) ({2, 5, 6} : Finset (Fin 7)) = (![4, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_12
    · have hb : addMask (rowBits 7 270549150) (1 : Fin 7) ({3, 4, 5} : Finset (Fin 7)) = (rowBits 7 69531098270) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 2, 2, 3, 3] : Fin 7 → ℕ) ({3, 4, 5} : Finset (Fin 7)) = (![4, 3, 3, 1, 1, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_14
    · have hb : addMask (rowBits 7 270549150) (1 : Fin 7) ({3, 5, 6} : Finset (Fin 7)) = (rowBits 7 8865087255710) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 2, 2, 3, 3] : Fin 7 → ℕ) ({3, 5, 6} : Finset (Fin 7)) = (![4, 3, 3, 1, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_18

private theorem node_7_0_23 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 17834599914682) (![4, 3, 4, 0, 0, 0, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_22 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 2 (rowBits 7 103890820282) (![4, 3, 4, 1, 1, 1, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 103890820282) (![4, 3, 4, 1, 1, 1, 3] : Fin 7 → ℕ) [({3, 4, 5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 103890820282) (2 : Fin 7) ({3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 17834599914682) := by decide +kernel
    have hn : decNeed (![4, 3, 4, 1, 1, 1, 3] : Fin 7 → ℕ) ({3, 4, 5, 6} : Finset (Fin 7)) = (![4, 3, 4, 0, 0, 0, 2] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_0_23

private theorem node_7_0_25 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 26561973464250) (![4, 3, 4, 0, 0, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_24 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 2 (rowBits 7 8831264369850) (![4, 3, 4, 1, 1, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 8831264369850) (![4, 3, 4, 1, 1, 2, 2] : Fin 7 → ℕ) [({3, 4, 5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 8831264369850) (2 : Fin 7) ({3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 26561973464250) := by decide +kernel
    have hn : decNeed (![4, 3, 4, 1, 1, 2, 2] : Fin 7 → ℕ) ({3, 4, 5, 6} : Finset (Fin 7)) = (![4, 3, 4, 0, 0, 1, 1] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_0_25

private theorem node_7_0_21 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 6 1 (rowBits 7 34630271162) (![4, 3, 4, 2, 2, 2, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (1 : Fin 7) (rowBits 7 34630271162) (![4, 3, 4, 2, 2, 2, 3] : Fin 7 → ℕ) [({3, 4, 5} : Finset (Fin 7)), ({3, 4, 6} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 34630271162) (1 : Fin 7) ({3, 4, 5} : Finset (Fin 7)) = (rowBits 7 103890820282) := by decide +kernel
      have hn : decNeed (![4, 3, 4, 2, 2, 2, 3] : Fin 7 → ℕ) ({3, 4, 5} : Finset (Fin 7)) = (![4, 3, 4, 1, 1, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_22
    · have hb : addMask (rowBits 7 34630271162) (1 : Fin 7) ({3, 4, 6} : Finset (Fin 7)) = (rowBits 7 8831264369850) := by decide +kernel
      have hn : decNeed (![4, 3, 4, 2, 2, 2, 3] : Fin 7 → ℕ) ({3, 4, 6} : Finset (Fin 7)) = (![4, 3, 4, 1, 1, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_24

private theorem node_7_0_28 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 31028739456120) (![4, 4, 4, 0, 0, 0, 0] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_27 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 2 (rowBits 7 13298030361720) (![4, 4, 4, 1, 1, 1, 1] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 13298030361720) (![4, 4, 4, 1, 1, 1, 1] : Fin 7 → ℕ) [({3, 4, 5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 13298030361720) (2 : Fin 7) ({3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 31028739456120) := by decide +kernel
    have hn : decNeed (![4, 4, 4, 1, 1, 1, 1] : Fin 7 → ℕ) ({3, 4, 5, 6} : Finset (Fin 7)) = (![4, 4, 4, 0, 0, 0, 0] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_0_28

private theorem node_7_0_26 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 6 1 (rowBits 7 4432676782200) (![4, 4, 4, 2, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (1 : Fin 7) (rowBits 7 4432676782200) (![4, 4, 4, 2, 2, 2, 2] : Fin 7 → ℕ) [({3, 4, 5, 6} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 4432676782200) (1 : Fin 7) ({3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 13298030361720) := by decide +kernel
    have hn : decNeed (![4, 4, 4, 2, 2, 2, 2] : Fin 7 → ℕ) ({3, 4, 5, 6} : Finset (Fin 7)) = (![4, 4, 4, 1, 1, 1, 1] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_0_27

private theorem node_7_0_0 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (432:ℤ))) 7 0 (rowBits 7 0) (![4, 4, 4, 3, 3, 3, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (0 : Fin 7) (rowBits 7 0) (![4, 4, 4, 3, 3, 3, 3] : Fin 7 → ℕ) [({1, 2, 3, 4} : Finset (Fin 7)), ({1, 3, 4, 5} : Finset (Fin 7)), ({3, 4, 5, 6} : Finset (Fin 7))] 6
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 2, 3, 4} : Finset (Fin 7)) = (rowBits 7 270549150) := by decide +kernel
      have hn : decNeed (![4, 4, 4, 3, 3, 3, 3] : Fin 7 → ℕ) ({1, 2, 3, 4} : Finset (Fin 7)) = (![4, 3, 3, 2, 2, 3, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_1
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 3, 4, 5} : Finset (Fin 7)) = (rowBits 7 34630271162) := by decide +kernel
      have hn : decNeed (![4, 4, 4, 3, 3, 3, 3] : Fin 7 → ℕ) ({1, 3, 4, 5} : Finset (Fin 7)) = (![4, 3, 4, 2, 2, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_21
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 4432676782200) := by decide +kernel
      have hn : decNeed (![4, 4, 4, 3, 3, 3, 3] : Fin 7 → ℕ) ({3, 4, 5, 6} : Finset (Fin 7)) = (![4, 4, 4, 2, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_26

theorem rows_7_0 : treeRows 432 degrees_7_0 = true := by
  simpa only [treeRows, rowBits_zero, degrees_7_0] using node_7_0_0

end Part12
end OMA.S_oeis_a340708.Tree

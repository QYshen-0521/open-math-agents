import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part13

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def degrees_7_0 : Fin 7 → ℕ := ![4, 4, 4, 4, 4, 3, 3]

private theorem node_7_0_3 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 1894174366) (![4, 3, 2, 1, 1, 3, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_4 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 138259648158) (![4, 3, 2, 1, 2, 2, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_5 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 17730438221470) (![4, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_2 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 811650718) (![4, 3, 2, 2, 2, 3, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 811650718) (![4, 3, 2, 2, 2, 3, 3] : Fin 7 → ℕ) [({3, 4} : Finset (Fin 7)), ({3, 5} : Finset (Fin 7)), ({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 811650718) (2 : Fin 7) ({3, 4} : Finset (Fin 7)) = (rowBits 7 1894174366) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 2, 3, 3] : Fin 7 → ℕ) ({3, 4} : Finset (Fin 7)) = (![4, 3, 2, 1, 1, 3, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_3
    · have hb : addMask (rowBits 7 811650718) (2 : Fin 7) ({3, 5} : Finset (Fin 7)) = (rowBits 7 138259648158) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 2, 3, 3] : Fin 7 → ℕ) ({3, 5} : Finset (Fin 7)) = (![4, 3, 2, 1, 2, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_4
    · have hb : addMask (rowBits 7 811650718) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 17730438221470) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 2, 3, 3] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![4, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_5

private theorem node_7_0_7 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 206442256030) (![4, 3, 2, 1, 3, 1, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_8 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 17661189871262) (![4, 3, 2, 1, 3, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_9 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 207507740318) (![4, 3, 2, 2, 2, 1, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_10 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 17662255355550) (![4, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_11 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 17798620829342) (![4, 3, 2, 2, 3, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_6 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 68994258590) (![4, 3, 2, 2, 3, 2, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 68994258590) (![4, 3, 2, 2, 3, 2, 3] : Fin 7 → ℕ) [({3, 5} : Finset (Fin 7)), ({3, 6} : Finset (Fin 7)), ({4, 5} : Finset (Fin 7)), ({4, 6} : Finset (Fin 7)), ({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · have hb : addMask (rowBits 7 68994258590) (2 : Fin 7) ({3, 5} : Finset (Fin 7)) = (rowBits 7 206442256030) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 3, 2, 3] : Fin 7 → ℕ) ({3, 5} : Finset (Fin 7)) = (![4, 3, 2, 1, 3, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_7
    · have hb : addMask (rowBits 7 68994258590) (2 : Fin 7) ({3, 6} : Finset (Fin 7)) = (rowBits 7 17661189871262) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 3, 2, 3] : Fin 7 → ℕ) ({3, 6} : Finset (Fin 7)) = (![4, 3, 2, 1, 3, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_8
    · have hb : addMask (rowBits 7 68994258590) (2 : Fin 7) ({4, 5} : Finset (Fin 7)) = (rowBits 7 207507740318) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 3, 2, 3] : Fin 7 → ℕ) ({4, 5} : Finset (Fin 7)) = (![4, 3, 2, 2, 2, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_9
    · have hb : addMask (rowBits 7 68994258590) (2 : Fin 7) ({4, 6} : Finset (Fin 7)) = (rowBits 7 17662255355550) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 3, 2, 3] : Fin 7 → ℕ) ({4, 6} : Finset (Fin 7)) = (![4, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_10
    · have hb : addMask (rowBits 7 68994258590) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 17798620829342) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 3, 2, 3] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![4, 3, 2, 2, 3, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_11

private theorem node_7_0_13 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26594709664414) (![4, 3, 2, 3, 3, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_12 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 8865083093662) (![4, 3, 2, 3, 3, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 8865083093662) (![4, 3, 2, 3, 3, 2, 2] : Fin 7 → ℕ) [({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 8865083093662) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 26594709664414) := by decide +kernel
    have hn : decNeed (![4, 3, 2, 3, 3, 2, 2] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![4, 3, 2, 3, 3, 1, 1] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_0_13

private theorem node_7_0_1 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 1 (rowBits 7 270549150) (![4, 3, 3, 3, 3, 3, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (1 : Fin 7) (rowBits 7 270549150) (![4, 3, 3, 3, 3, 3, 3] : Fin 7 → ℕ) [({2, 3, 4} : Finset (Fin 7)), ({2, 3, 5} : Finset (Fin 7)), ({2, 5, 6} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 270549150) (1 : Fin 7) ({2, 3, 4} : Finset (Fin 7)) = (rowBits 7 811650718) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 3, 3, 3, 3] : Fin 7 → ℕ) ({2, 3, 4} : Finset (Fin 7)) = (![4, 3, 2, 2, 2, 3, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_2
    · have hb : addMask (rowBits 7 270549150) (1 : Fin 7) ({2, 3, 5} : Finset (Fin 7)) = (rowBits 7 68994258590) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 3, 3, 3, 3] : Fin 7 → ℕ) ({2, 3, 5} : Finset (Fin 7)) = (![4, 3, 2, 2, 3, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_6
    · have hb : addMask (rowBits 7 270549150) (1 : Fin 7) ({2, 5, 6} : Finset (Fin 7)) = (rowBits 7 8865083093662) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 3, 3, 3, 3] : Fin 7 → ℕ) ({2, 5, 6} : Finset (Fin 7)) = (![4, 3, 2, 3, 3, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_12

private theorem node_7_0_16 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 241599043246) (![4, 3, 2, 2, 3, 0, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_17 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 17696346658478) (![4, 3, 2, 2, 3, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_15 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 103085561518) (![4, 3, 2, 2, 4, 1, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 103085561518) (![4, 3, 2, 2, 4, 1, 3] : Fin 7 → ℕ) [({4, 5} : Finset (Fin 7)), ({4, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 103085561518) (2 : Fin 7) ({4, 5} : Finset (Fin 7)) = (rowBits 7 241599043246) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 4, 1, 3] : Fin 7 → ℕ) ({4, 5} : Finset (Fin 7)) = (![4, 3, 2, 2, 3, 0, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_16
    · have hb : addMask (rowBits 7 103085561518) (2 : Fin 7) ({4, 6} : Finset (Fin 7)) = (rowBits 7 17696346658478) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 4, 1, 3] : Fin 7 → ℕ) ({4, 6} : Finset (Fin 7)) = (![4, 3, 2, 2, 3, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_17

private theorem node_7_0_19 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 8968972592814) (![4, 3, 2, 2, 3, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_20 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26423720208046) (![4, 3, 2, 2, 3, 2, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_18 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 8830459111086) (![4, 3, 2, 2, 4, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 8830459111086) (![4, 3, 2, 2, 4, 2, 2] : Fin 7 → ℕ) [({4, 5} : Finset (Fin 7)), ({4, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 8830459111086) (2 : Fin 7) ({4, 5} : Finset (Fin 7)) = (rowBits 7 8968972592814) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 4, 2, 2] : Fin 7 → ℕ) ({4, 5} : Finset (Fin 7)) = (![4, 3, 2, 2, 3, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_19
    · have hb : addMask (rowBits 7 8830459111086) (2 : Fin 7) ({4, 6} : Finset (Fin 7)) = (rowBits 7 26423720208046) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 2, 4, 2, 2] : Fin 7 → ℕ) ({4, 6} : Finset (Fin 7)) = (![4, 3, 2, 2, 3, 2, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_20

private theorem node_7_0_22 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 242131720878) (![4, 3, 2, 3, 2, 0, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_23 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 17696879336110) (![4, 3, 2, 3, 2, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_24 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 17833244809902) (![4, 3, 2, 3, 3, 0, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_21 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 103618239150) (![4, 3, 2, 3, 3, 1, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 103618239150) (![4, 3, 2, 3, 3, 1, 3] : Fin 7 → ℕ) [({4, 5} : Finset (Fin 7)), ({4, 6} : Finset (Fin 7)), ({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 103618239150) (2 : Fin 7) ({4, 5} : Finset (Fin 7)) = (rowBits 7 242131720878) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 3, 3, 1, 3] : Fin 7 → ℕ) ({4, 5} : Finset (Fin 7)) = (![4, 3, 2, 3, 2, 0, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_22
    · have hb : addMask (rowBits 7 103618239150) (2 : Fin 7) ({4, 6} : Finset (Fin 7)) = (rowBits 7 17696879336110) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 3, 3, 1, 3] : Fin 7 → ℕ) ({4, 6} : Finset (Fin 7)) = (![4, 3, 2, 3, 2, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_23
    · have hb : addMask (rowBits 7 103618239150) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 17833244809902) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 3, 3, 1, 3] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![4, 3, 2, 3, 3, 0, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_24

private theorem node_7_0_26 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26424252885678) (![4, 3, 2, 3, 2, 2, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_27 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26560618359470) (![4, 3, 2, 3, 3, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_25 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 8830991788718) (![4, 3, 2, 3, 3, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 8830991788718) (![4, 3, 2, 3, 3, 2, 2] : Fin 7 → ℕ) [({4, 6} : Finset (Fin 7)), ({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 8830991788718) (2 : Fin 7) ({4, 6} : Finset (Fin 7)) = (rowBits 7 26424252885678) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 3, 3, 2, 2] : Fin 7 → ℕ) ({4, 6} : Finset (Fin 7)) = (![4, 3, 2, 3, 2, 2, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_26
    · have hb : addMask (rowBits 7 8830991788718) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 26560618359470) := by decide +kernel
      have hn : decNeed (![4, 3, 2, 3, 3, 2, 2] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![4, 3, 2, 3, 3, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_27

private theorem node_7_0_28 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 8899174396590) (![4, 3, 2, 3, 4, 1, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 8899174396590) (![4, 3, 2, 3, 4, 1, 2] : Fin 7 → ℕ) [] 4
  · decide +kernel
  · intro M hm
    simp at hm

private theorem node_7_0_30 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26630411810990) (![4, 3, 3, 3, 2, 0, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_29 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 8899711236270) (![4, 3, 3, 3, 3, 1, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 8899711236270) (![4, 3, 3, 3, 3, 1, 2] : Fin 7 → ℕ) [({4, 5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 8899711236270) (2 : Fin 7) ({4, 5, 6} : Finset (Fin 7)) = (rowBits 7 26630411810990) := by decide +kernel
    have hn : decNeed (![4, 3, 3, 3, 3, 1, 2] : Fin 7 → ℕ) ({4, 5, 6} : Finset (Fin 7)) = (![4, 3, 3, 3, 2, 0, 1] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_0_30

private theorem node_7_0_14 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 1 (rowBits 7 34361852078) (![4, 3, 3, 3, 4, 2, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (1 : Fin 7) (rowBits 7 34361852078) (![4, 3, 3, 3, 4, 2, 3] : Fin 7 → ℕ) [({2, 3, 5} : Finset (Fin 7)), ({2, 3, 6} : Finset (Fin 7)), ({2, 4, 5} : Finset (Fin 7)), ({2, 4, 6} : Finset (Fin 7)), ({2, 5, 6} : Finset (Fin 7)), ({4, 5, 6} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · have hb : addMask (rowBits 7 34361852078) (1 : Fin 7) ({2, 3, 5} : Finset (Fin 7)) = (rowBits 7 103085561518) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 3, 4, 2, 3] : Fin 7 → ℕ) ({2, 3, 5} : Finset (Fin 7)) = (![4, 3, 2, 2, 4, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_15
    · have hb : addMask (rowBits 7 34361852078) (1 : Fin 7) ({2, 3, 6} : Finset (Fin 7)) = (rowBits 7 8830459111086) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 3, 4, 2, 3] : Fin 7 → ℕ) ({2, 3, 6} : Finset (Fin 7)) = (![4, 3, 2, 2, 4, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_18
    · have hb : addMask (rowBits 7 34361852078) (1 : Fin 7) ({2, 4, 5} : Finset (Fin 7)) = (rowBits 7 103618239150) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 3, 4, 2, 3] : Fin 7 → ℕ) ({2, 4, 5} : Finset (Fin 7)) = (![4, 3, 2, 3, 3, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_21
    · have hb : addMask (rowBits 7 34361852078) (1 : Fin 7) ({2, 4, 6} : Finset (Fin 7)) = (rowBits 7 8830991788718) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 3, 4, 2, 3] : Fin 7 → ℕ) ({2, 4, 6} : Finset (Fin 7)) = (![4, 3, 2, 3, 3, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_25
    · have hb : addMask (rowBits 7 34361852078) (1 : Fin 7) ({2, 5, 6} : Finset (Fin 7)) = (rowBits 7 8899174396590) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 3, 4, 2, 3] : Fin 7 → ℕ) ({2, 5, 6} : Finset (Fin 7)) = (![4, 3, 2, 3, 4, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_28
    · have hb : addMask (rowBits 7 34361852078) (1 : Fin 7) ({4, 5, 6} : Finset (Fin 7)) = (rowBits 7 8899711236270) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 3, 4, 2, 3] : Fin 7 → ℕ) ({4, 5, 6} : Finset (Fin 7)) = (![4, 3, 3, 3, 3, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_29

private theorem node_7_0_32 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 13297218810598) (![4, 3, 2, 4, 4, 1, 1] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 13297218810598) (![4, 3, 2, 4, 4, 1, 1] : Fin 7 → ℕ) [] 4
  · decide +kernel
  · intro M hm
    simp at hm

private theorem node_7_0_34 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 4640188816614) (![4, 3, 3, 2, 2, 0, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_35 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 22094936431846) (![4, 3, 3, 2, 2, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_36 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 22231301905638) (![4, 3, 3, 2, 3, 0, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_33 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 4501666815206) (![4, 3, 3, 3, 3, 1, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 4501666815206) (![4, 3, 3, 3, 3, 1, 2] : Fin 7 → ℕ) [({3, 4, 5} : Finset (Fin 7)), ({3, 4, 6} : Finset (Fin 7)), ({3, 5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 4501666815206) (2 : Fin 7) ({3, 4, 5} : Finset (Fin 7)) = (rowBits 7 4640188816614) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 3, 3, 1, 2] : Fin 7 → ℕ) ({3, 4, 5} : Finset (Fin 7)) = (![4, 3, 3, 2, 2, 0, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_34
    · have hb : addMask (rowBits 7 4501666815206) (2 : Fin 7) ({3, 4, 6} : Finset (Fin 7)) = (rowBits 7 22094936431846) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 3, 3, 1, 2] : Fin 7 → ℕ) ({3, 4, 6} : Finset (Fin 7)) = (![4, 3, 3, 2, 2, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_35
    · have hb : addMask (rowBits 7 4501666815206) (2 : Fin 7) ({3, 5, 6} : Finset (Fin 7)) = (rowBits 7 22231301905638) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 3, 3, 1, 2] : Fin 7 → ℕ) ({3, 5, 6} : Finset (Fin 7)) = (![4, 3, 3, 2, 3, 0, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_36

private theorem node_7_0_38 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 31027923547366) (![4, 3, 3, 3, 3, 0, 0] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_0_37 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 13297222972646) (![4, 3, 3, 3, 4, 1, 1] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (2 : Fin 7) (rowBits 7 13297222972646) (![4, 3, 3, 3, 4, 1, 1] : Fin 7 → ℕ) [({4, 5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 13297222972646) (2 : Fin 7) ({4, 5, 6} : Finset (Fin 7)) = (rowBits 7 31027923547366) := by decide +kernel
    have hn : decNeed (![4, 3, 3, 3, 4, 1, 1] : Fin 7 → ℕ) ({4, 5, 6} : Finset (Fin 7)) = (![4, 3, 3, 3, 3, 0, 0] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_0_38

private theorem node_7_0_31 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 1 (rowBits 7 4432406266086) (![4, 3, 3, 4, 4, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (1 : Fin 7) (rowBits 7 4432406266086) (![4, 3, 3, 4, 4, 2, 2] : Fin 7 → ℕ) [({2, 5, 6} : Finset (Fin 7)), ({3, 4, 5} : Finset (Fin 7)), ({3, 5, 6} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 4432406266086) (1 : Fin 7) ({2, 5, 6} : Finset (Fin 7)) = (rowBits 7 13297218810598) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 4, 4, 2, 2] : Fin 7 → ℕ) ({2, 5, 6} : Finset (Fin 7)) = (![4, 3, 2, 4, 4, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_32
    · have hb : addMask (rowBits 7 4432406266086) (1 : Fin 7) ({3, 4, 5} : Finset (Fin 7)) = (rowBits 7 4501666815206) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 4, 4, 2, 2] : Fin 7 → ℕ) ({3, 4, 5} : Finset (Fin 7)) = (![4, 3, 3, 3, 3, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_33
    · have hb : addMask (rowBits 7 4432406266086) (1 : Fin 7) ({3, 5, 6} : Finset (Fin 7)) = (rowBits 7 13297222972646) := by decide +kernel
      have hn : decNeed (![4, 3, 3, 4, 4, 2, 2] : Fin 7 → ℕ) ({3, 5, 6} : Finset (Fin 7)) = (![4, 3, 3, 3, 4, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_37

private theorem node_7_0_0 : guardedRows degrees_7_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 7 0 (rowBits 7 0) (![4, 4, 4, 4, 4, 3, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_0 (0 : Fin 7) (rowBits 7 0) (![4, 4, 4, 4, 4, 3, 3] : Fin 7 → ℕ) [({1, 2, 3, 4} : Finset (Fin 7)), ({1, 2, 3, 5} : Finset (Fin 7)), ({1, 2, 5, 6} : Finset (Fin 7))] 6
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 2, 3, 4} : Finset (Fin 7)) = (rowBits 7 270549150) := by decide +kernel
      have hn : decNeed (![4, 4, 4, 4, 4, 3, 3] : Fin 7 → ℕ) ({1, 2, 3, 4} : Finset (Fin 7)) = (![4, 3, 3, 3, 3, 3, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_1
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 2, 3, 5} : Finset (Fin 7)) = (rowBits 7 34361852078) := by decide +kernel
      have hn : decNeed (![4, 4, 4, 4, 4, 3, 3] : Fin 7 → ℕ) ({1, 2, 3, 5} : Finset (Fin 7)) = (![4, 3, 3, 3, 4, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_14
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 2, 5, 6} : Finset (Fin 7)) = (rowBits 7 4432406266086) := by decide +kernel
      have hn : decNeed (![4, 4, 4, 4, 4, 3, 3] : Fin 7 → ℕ) ({1, 2, 5, 6} : Finset (Fin 7)) = (![4, 3, 3, 4, 4, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_0_31

theorem rows_7_0 : treeRows 720 degrees_7_0 = true := by
  simpa only [treeRows, rowBits_zero, degrees_7_0] using node_7_0_0

end Part13
end OMA.S_oeis_a340708.Tree

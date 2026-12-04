import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part13

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def degrees_7_3 : Fin 7 → ℕ := ![6, 4, 4, 3, 3, 3, 3]

private theorem node_7_3_3 : guardedRows degrees_7_3 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 4434300423934) (![6, 3, 2, 0, 0, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_3_4 : guardedRows degrees_7_3 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 4570665897726) (![6, 3, 2, 0, 1, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_3_5 : guardedRows degrees_7_3 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 22162844471038) (![6, 3, 2, 1, 1, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_3_2 : guardedRows degrees_7_3 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 4433217900286) (![6, 3, 2, 1, 1, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_3 (2 : Fin 7) (rowBits 7 4433217900286) (![6, 3, 2, 1, 1, 2, 2] : Fin 7 → ℕ) [({3, 4} : Finset (Fin 7)), ({3, 5} : Finset (Fin 7)), ({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 4433217900286) (2 : Fin 7) ({3, 4} : Finset (Fin 7)) = (rowBits 7 4434300423934) := by decide +kernel
      have hn : decNeed (![6, 3, 2, 1, 1, 2, 2] : Fin 7 → ℕ) ({3, 4} : Finset (Fin 7)) = (![6, 3, 2, 0, 0, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_3_3
    · have hb : addMask (rowBits 7 4433217900286) (2 : Fin 7) ({3, 5} : Finset (Fin 7)) = (rowBits 7 4570665897726) := by decide +kernel
      have hn : decNeed (![6, 3, 2, 1, 1, 2, 2] : Fin 7 → ℕ) ({3, 5} : Finset (Fin 7)) = (![6, 3, 2, 0, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_3_4
    · have hb : addMask (rowBits 7 4433217900286) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 22162844471038) := by decide +kernel
      have hn : decNeed (![6, 3, 2, 1, 1, 2, 2] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![6, 3, 2, 1, 1, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_3_5

private theorem node_7_3_7 : guardedRows degrees_7_3 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 4640459349246) (![6, 3, 3, 0, 0, 0, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_3_8 : guardedRows degrees_7_3 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 22095206964478) (![6, 3, 3, 0, 0, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_3_6 : guardedRows degrees_7_3 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 4501937347838) (![6, 3, 3, 1, 1, 1, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_3 (2 : Fin 7) (rowBits 7 4501937347838) (![6, 3, 3, 1, 1, 1, 2] : Fin 7 → ℕ) [({3, 4, 5} : Finset (Fin 7)), ({3, 4, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 4501937347838) (2 : Fin 7) ({3, 4, 5} : Finset (Fin 7)) = (rowBits 7 4640459349246) := by decide +kernel
      have hn : decNeed (![6, 3, 3, 1, 1, 1, 2] : Fin 7 → ℕ) ({3, 4, 5} : Finset (Fin 7)) = (![6, 3, 3, 0, 0, 0, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_3_7
    · have hb : addMask (rowBits 7 4501937347838) (2 : Fin 7) ({3, 4, 6} : Finset (Fin 7)) = (rowBits 7 22095206964478) := by decide +kernel
      have hn : decNeed (![6, 3, 3, 1, 1, 1, 2] : Fin 7 → ℕ) ({3, 4, 6} : Finset (Fin 7)) = (![6, 3, 3, 0, 0, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_3_8

private theorem node_7_3_1 : guardedRows degrees_7_3 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 1 (rowBits 7 4432676798718) (![6, 3, 3, 2, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_3 (1 : Fin 7) (rowBits 7 4432676798718) (![6, 3, 3, 2, 2, 2, 2] : Fin 7 → ℕ) [({2, 3, 4} : Finset (Fin 7)), ({3, 4, 5} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 4432676798718) (1 : Fin 7) ({2, 3, 4} : Finset (Fin 7)) = (rowBits 7 4433217900286) := by decide +kernel
      have hn : decNeed (![6, 3, 3, 2, 2, 2, 2] : Fin 7 → ℕ) ({2, 3, 4} : Finset (Fin 7)) = (![6, 3, 2, 1, 1, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_3_2
    · have hb : addMask (rowBits 7 4432676798718) (1 : Fin 7) ({3, 4, 5} : Finset (Fin 7)) = (rowBits 7 4501937347838) := by decide +kernel
      have hn : decNeed (![6, 3, 3, 2, 2, 2, 2] : Fin 7 → ℕ) ({3, 4, 5} : Finset (Fin 7)) = (![6, 3, 3, 1, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_3_6

private theorem node_7_3_0 : guardedRows degrees_7_3 (fun A => decide (storedTree A ≤ (720:ℤ))) 7 0 (rowBits 7 0) (![6, 4, 4, 3, 3, 3, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_3 (0 : Fin 7) (rowBits 7 0) (![6, 4, 4, 3, 3, 3, 3] : Fin 7 → ℕ) [({1, 2, 3, 4, 5, 6} : Finset (Fin 7))] 6
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 4432676798718) := by decide +kernel
    have hn : decNeed (![6, 4, 4, 3, 3, 3, 3] : Fin 7 → ℕ) ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) = (![6, 3, 3, 2, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_3_1

theorem rows_7_3 : treeRows 720 degrees_7_3 = true := by
  simpa only [treeRows, rowBits_zero, degrees_7_3] using node_7_3_0

end Part13
end OMA.S_oeis_a340708.Tree

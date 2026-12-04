import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part12

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def degrees_7_2 : Fin 7 → ℕ := ![6, 3, 3, 3, 3, 3, 3]

private theorem node_7_2_3 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 4432689547006) (![6, 2, 1, 0, 2, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_2_4 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (432:ℤ))) 4 3 (rowBits 7 4433755031294) (![6, 2, 1, 1, 1, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_2_2 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (432:ℤ))) 5 2 (rowBits 7 4432681027326) (![6, 2, 1, 1, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_2 (2 : Fin 7) (rowBits 7 4432681027326) (![6, 2, 1, 1, 2, 2, 2] : Fin 7 → ℕ) [({3} : Finset (Fin 7)), ({4} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 4432681027326) (2 : Fin 7) ({3} : Finset (Fin 7)) = (rowBits 7 4432689547006) := by decide +kernel
      have hn : decNeed (![6, 2, 1, 1, 2, 2, 2] : Fin 7 → ℕ) ({3} : Finset (Fin 7)) = (![6, 2, 1, 0, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_3
    · have hb : addMask (rowBits 7 4432681027326) (2 : Fin 7) ({4} : Finset (Fin 7)) = (rowBits 7 4433755031294) := by decide +kernel
      have hn : decNeed (![6, 2, 1, 1, 2, 2, 2] : Fin 7 → ℕ) ({4} : Finset (Fin 7)) = (![6, 2, 1, 1, 1, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_4

private theorem node_7_2_1 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (432:ℤ))) 6 1 (rowBits 7 4432676798718) (![6, 2, 2, 2, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_2 (1 : Fin 7) (rowBits 7 4432676798718) (![6, 2, 2, 2, 2, 2, 2] : Fin 7 → ℕ) [({2, 3} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 4432676798718) (1 : Fin 7) ({2, 3} : Finset (Fin 7)) = (rowBits 7 4432681027326) := by decide +kernel
    have hn : decNeed (![6, 2, 2, 2, 2, 2, 2] : Fin 7 → ℕ) ({2, 3} : Finset (Fin 7)) = (![6, 2, 1, 1, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_2_2

private theorem node_7_2_0 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (432:ℤ))) 7 0 (rowBits 7 0) (![6, 3, 3, 3, 3, 3, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_2 (0 : Fin 7) (rowBits 7 0) (![6, 3, 3, 3, 3, 3, 3] : Fin 7 → ℕ) [({1, 2, 3, 4, 5, 6} : Finset (Fin 7))] 6
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 4432676798718) := by decide +kernel
    have hn : decNeed (![6, 3, 3, 3, 3, 3, 3] : Fin 7 → ℕ) ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) = (![6, 2, 2, 2, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_2_1

theorem rows_7_2 : treeRows 432 degrees_7_2 = true := by
  simpa only [treeRows, rowBits_zero, degrees_7_2] using node_7_2_0

end Part12
end OMA.S_oeis_a340708.Tree

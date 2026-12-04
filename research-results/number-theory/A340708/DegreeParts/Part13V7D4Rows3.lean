import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part13

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def degrees_7_4 : Fin 7 → ℕ := ![6, 5, 3, 3, 3, 3, 3]

private theorem node_7_4_3 : guardedRows degrees_7_4 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 4501945900798) (![6, 4, 1, 0, 1, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_4_4 : guardedRows degrees_7_4 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 22094124474110) (![6, 4, 1, 1, 1, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_4_2 : guardedRows degrees_7_4 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 4501937381118) (![6, 4, 1, 1, 1, 1, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_4 (2 : Fin 7) (rowBits 7 4501937381118) (![6, 4, 1, 1, 1, 1, 2] : Fin 7 → ℕ) [({3} : Finset (Fin 7)), ({6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 4501937381118) (2 : Fin 7) ({3} : Finset (Fin 7)) = (rowBits 7 4501945900798) := by decide +kernel
      have hn : decNeed (![6, 4, 1, 1, 1, 1, 2] : Fin 7 → ℕ) ({3} : Finset (Fin 7)) = (![6, 4, 1, 0, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_4_3
    · have hb : addMask (rowBits 7 4501937381118) (2 : Fin 7) ({6} : Finset (Fin 7)) = (rowBits 7 22094124474110) := by decide +kernel
      have hn : decNeed (![6, 4, 1, 1, 1, 1, 2] : Fin 7 → ℕ) ({6} : Finset (Fin 7)) = (![6, 4, 1, 1, 1, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_4_4

private theorem node_7_4_1 : guardedRows degrees_7_4 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 1 (rowBits 7 4432676798718) (![6, 4, 2, 2, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_4 (1 : Fin 7) (rowBits 7 4432676798718) (![6, 4, 2, 2, 2, 2, 2] : Fin 7 → ℕ) [({2, 3, 4, 5} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 4432676798718) (1 : Fin 7) ({2, 3, 4, 5} : Finset (Fin 7)) = (rowBits 7 4501937381118) := by decide +kernel
    have hn : decNeed (![6, 4, 2, 2, 2, 2, 2] : Fin 7 → ℕ) ({2, 3, 4, 5} : Finset (Fin 7)) = (![6, 4, 1, 1, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_4_2

private theorem node_7_4_0 : guardedRows degrees_7_4 (fun A => decide (storedTree A ≤ (720:ℤ))) 7 0 (rowBits 7 0) (![6, 5, 3, 3, 3, 3, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_4 (0 : Fin 7) (rowBits 7 0) (![6, 5, 3, 3, 3, 3, 3] : Fin 7 → ℕ) [({1, 2, 3, 4, 5, 6} : Finset (Fin 7))] 6
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 4432676798718) := by decide +kernel
    have hn : decNeed (![6, 5, 3, 3, 3, 3, 3] : Fin 7 → ℕ) ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) = (![6, 4, 2, 2, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_4_1

theorem rows_7_4 : treeRows 720 degrees_7_4 = true := by
  simpa only [treeRows, rowBits_zero, degrees_7_4] using node_7_4_0

end Part13
end OMA.S_oeis_a340708.Tree

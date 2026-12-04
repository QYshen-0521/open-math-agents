import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part13

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def degrees_7_2 : Fin 7 → ℕ := ![5, 5, 4, 3, 3, 3, 3]

private theorem node_7_2_3 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 104973393598) (![5, 4, 2, 0, 0, 1, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_2_4 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 17696086482622) (![5, 4, 2, 0, 1, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_2_2 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 103890869950) (![5, 4, 2, 1, 1, 1, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_2 (2 : Fin 7) (rowBits 7 103890869950) (![5, 4, 2, 1, 1, 1, 3] : Fin 7 → ℕ) [({3, 4} : Finset (Fin 7)), ({3, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 103890869950) (2 : Fin 7) ({3, 4} : Finset (Fin 7)) = (rowBits 7 104973393598) := by decide +kernel
      have hn : decNeed (![5, 4, 2, 1, 1, 1, 3] : Fin 7 → ℕ) ({3, 4} : Finset (Fin 7)) = (![5, 4, 2, 0, 0, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_3
    · have hb : addMask (rowBits 7 103890869950) (2 : Fin 7) ({3, 6} : Finset (Fin 7)) = (rowBits 7 17696086482622) := by decide +kernel
      have hn : decNeed (![5, 4, 2, 1, 1, 1, 3] : Fin 7 → ℕ) ({3, 6} : Finset (Fin 7)) = (![5, 4, 2, 0, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_4

private theorem node_7_2_6 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 8832346943166) (![5, 4, 2, 0, 0, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_2_7 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 8968712416958) (![5, 4, 2, 0, 1, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_2_8 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26423460032190) (![5, 4, 2, 0, 1, 2, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_2_9 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26560890990270) (![5, 4, 2, 1, 1, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_2_5 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 8831264419518) (![5, 4, 2, 1, 1, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_2 (2 : Fin 7) (rowBits 7 8831264419518) (![5, 4, 2, 1, 1, 2, 2] : Fin 7 → ℕ) [({3, 4} : Finset (Fin 7)), ({3, 5} : Finset (Fin 7)), ({3, 6} : Finset (Fin 7)), ({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · have hb : addMask (rowBits 7 8831264419518) (2 : Fin 7) ({3, 4} : Finset (Fin 7)) = (rowBits 7 8832346943166) := by decide +kernel
      have hn : decNeed (![5, 4, 2, 1, 1, 2, 2] : Fin 7 → ℕ) ({3, 4} : Finset (Fin 7)) = (![5, 4, 2, 0, 0, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_6
    · have hb : addMask (rowBits 7 8831264419518) (2 : Fin 7) ({3, 5} : Finset (Fin 7)) = (rowBits 7 8968712416958) := by decide +kernel
      have hn : decNeed (![5, 4, 2, 1, 1, 2, 2] : Fin 7 → ℕ) ({3, 5} : Finset (Fin 7)) = (![5, 4, 2, 0, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_7
    · have hb : addMask (rowBits 7 8831264419518) (2 : Fin 7) ({3, 6} : Finset (Fin 7)) = (rowBits 7 26423460032190) := by decide +kernel
      have hn : decNeed (![5, 4, 2, 1, 1, 2, 2] : Fin 7 → ℕ) ({3, 6} : Finset (Fin 7)) = (![5, 4, 2, 0, 1, 2, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_8
    · have hb : addMask (rowBits 7 8831264419518) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 26560890990270) := by decide +kernel
      have hn : decNeed (![5, 4, 2, 1, 1, 2, 2] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![5, 4, 2, 1, 1, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_9

private theorem node_7_2_11 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 9038505868478) (![5, 4, 3, 0, 0, 0, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_2_12 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26493253483710) (![5, 4, 3, 0, 0, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_2_10 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 8899983867070) (![5, 4, 3, 1, 1, 1, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_2 (2 : Fin 7) (rowBits 7 8899983867070) (![5, 4, 3, 1, 1, 1, 2] : Fin 7 → ℕ) [({3, 4, 5} : Finset (Fin 7)), ({3, 4, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 8899983867070) (2 : Fin 7) ({3, 4, 5} : Finset (Fin 7)) = (rowBits 7 9038505868478) := by decide +kernel
      have hn : decNeed (![5, 4, 3, 1, 1, 1, 2] : Fin 7 → ℕ) ({3, 4, 5} : Finset (Fin 7)) = (![5, 4, 3, 0, 0, 0, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_11
    · have hb : addMask (rowBits 7 8899983867070) (2 : Fin 7) ({3, 4, 6} : Finset (Fin 7)) = (rowBits 7 26493253483710) := by decide +kernel
      have hn : decNeed (![5, 4, 3, 1, 1, 1, 2] : Fin 7 → ℕ) ({3, 4, 6} : Finset (Fin 7)) = (![5, 4, 3, 0, 0, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_12

private theorem node_7_2_1 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 1 (rowBits 7 34630287550) (![5, 4, 3, 2, 2, 2, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_2 (1 : Fin 7) (rowBits 7 34630287550) (![5, 4, 3, 2, 2, 2, 3] : Fin 7 → ℕ) [({2, 3, 4, 5} : Finset (Fin 7)), ({2, 3, 4, 6} : Finset (Fin 7)), ({3, 4, 5, 6} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 34630287550) (1 : Fin 7) ({2, 3, 4, 5} : Finset (Fin 7)) = (rowBits 7 103890869950) := by decide +kernel
      have hn : decNeed (![5, 4, 3, 2, 2, 2, 3] : Fin 7 → ℕ) ({2, 3, 4, 5} : Finset (Fin 7)) = (![5, 4, 2, 1, 1, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_2
    · have hb : addMask (rowBits 7 34630287550) (1 : Fin 7) ({2, 3, 4, 6} : Finset (Fin 7)) = (rowBits 7 8831264419518) := by decide +kernel
      have hn : decNeed (![5, 4, 3, 2, 2, 2, 3] : Fin 7 → ℕ) ({2, 3, 4, 6} : Finset (Fin 7)) = (![5, 4, 2, 1, 1, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_5
    · have hb : addMask (rowBits 7 34630287550) (1 : Fin 7) ({3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 8899983867070) := by decide +kernel
      have hn : decNeed (![5, 4, 3, 2, 2, 2, 3] : Fin 7 → ℕ) ({3, 4, 5, 6} : Finset (Fin 7)) = (![5, 4, 3, 1, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_10

private theorem node_7_2_15 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 31028739456250) (![5, 4, 4, 0, 0, 0, 0] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_2_14 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 13298030361850) (![5, 4, 4, 1, 1, 1, 1] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_2 (2 : Fin 7) (rowBits 7 13298030361850) (![5, 4, 4, 1, 1, 1, 1] : Fin 7 → ℕ) [({3, 4, 5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 13298030361850) (2 : Fin 7) ({3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 31028739456250) := by decide +kernel
    have hn : decNeed (![5, 4, 4, 1, 1, 1, 1] : Fin 7 → ℕ) ({3, 4, 5, 6} : Finset (Fin 7)) = (![5, 4, 4, 0, 0, 0, 0] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_2_15

private theorem node_7_2_13 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 1 (rowBits 7 4432676782330) (![5, 4, 4, 2, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_2 (1 : Fin 7) (rowBits 7 4432676782330) (![5, 4, 4, 2, 2, 2, 2] : Fin 7 → ℕ) [({3, 4, 5, 6} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 4432676782330) (1 : Fin 7) ({3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 13298030361850) := by decide +kernel
    have hn : decNeed (![5, 4, 4, 2, 2, 2, 2] : Fin 7 → ℕ) ({3, 4, 5, 6} : Finset (Fin 7)) = (![5, 4, 4, 1, 1, 1, 1] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_2_14

private theorem node_7_2_18 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 13299112935036) (![5, 5, 2, 0, 0, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_2_17 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 13298030411388) (![5, 5, 2, 1, 1, 1, 1] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_2 (2 : Fin 7) (rowBits 7 13298030411388) (![5, 5, 2, 1, 1, 1, 1] : Fin 7 → ℕ) [({3, 4} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 13298030411388) (2 : Fin 7) ({3, 4} : Finset (Fin 7)) = (rowBits 7 13299112935036) := by decide +kernel
    have hn : decNeed (![5, 5, 2, 1, 1, 1, 1] : Fin 7 → ℕ) ({3, 4} : Finset (Fin 7)) = (![5, 5, 2, 0, 0, 1, 1] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_2_18

private theorem node_7_2_16 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 1 (rowBits 7 4432676798588) (![5, 5, 3, 2, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_2 (1 : Fin 7) (rowBits 7 4432676798588) (![5, 5, 3, 2, 2, 2, 2] : Fin 7 → ℕ) [({2, 3, 4, 5, 6} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 4432676798588) (1 : Fin 7) ({2, 3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 13298030411388) := by decide +kernel
    have hn : decNeed (![5, 5, 3, 2, 2, 2, 2] : Fin 7 → ℕ) ({2, 3, 4, 5, 6} : Finset (Fin 7)) = (![5, 5, 2, 1, 1, 1, 1] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_2_17

private theorem node_7_2_0 : guardedRows degrees_7_2 (fun A => decide (storedTree A ≤ (720:ℤ))) 7 0 (rowBits 7 0) (![5, 5, 4, 3, 3, 3, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_2 (0 : Fin 7) (rowBits 7 0) (![5, 5, 4, 3, 3, 3, 3] : Fin 7 → ℕ) [({1, 2, 3, 4, 5} : Finset (Fin 7)), ({1, 3, 4, 5, 6} : Finset (Fin 7)), ({2, 3, 4, 5, 6} : Finset (Fin 7))] 6
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 2, 3, 4, 5} : Finset (Fin 7)) = (rowBits 7 34630287550) := by decide +kernel
      have hn : decNeed (![5, 5, 4, 3, 3, 3, 3] : Fin 7 → ℕ) ({1, 2, 3, 4, 5} : Finset (Fin 7)) = (![5, 4, 3, 2, 2, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_1
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 4432676782330) := by decide +kernel
      have hn : decNeed (![5, 5, 4, 3, 3, 3, 3] : Fin 7 → ℕ) ({1, 3, 4, 5, 6} : Finset (Fin 7)) = (![5, 4, 4, 2, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_13
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({2, 3, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 4432676798588) := by decide +kernel
      have hn : decNeed (![5, 5, 4, 3, 3, 3, 3] : Fin 7 → ℕ) ({2, 3, 4, 5, 6} : Finset (Fin 7)) = (![5, 5, 3, 2, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_2_16

theorem rows_7_2 : treeRows 720 degrees_7_2 = true := by
  simpa only [treeRows, rowBits_zero, degrees_7_2] using node_7_2_0

end Part13
end OMA.S_oeis_a340708.Tree

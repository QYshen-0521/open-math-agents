import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part13

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def degrees_7_1 : Fin 7 → ℕ := ![5, 4, 4, 4, 3, 3, 3]

private theorem node_7_1_3 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 36253912766) (![5, 3, 2, 1, 0, 2, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_4 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 172619386558) (![5, 3, 2, 1, 1, 1, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_5 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 17627367001790) (![5, 3, 2, 1, 1, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_6 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 173684870846) (![5, 3, 2, 2, 0, 1, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_7 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 17628432486078) (![5, 3, 2, 2, 0, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_8 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 17764797959870) (![5, 3, 2, 2, 1, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_2 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 35171389118) (![5, 3, 2, 2, 1, 2, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (2 : Fin 7) (rowBits 7 35171389118) (![5, 3, 2, 2, 1, 2, 3] : Fin 7 → ℕ) [({3, 4} : Finset (Fin 7)), ({3, 5} : Finset (Fin 7)), ({3, 6} : Finset (Fin 7)), ({4, 5} : Finset (Fin 7)), ({4, 6} : Finset (Fin 7)), ({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · have hb : addMask (rowBits 7 35171389118) (2 : Fin 7) ({3, 4} : Finset (Fin 7)) = (rowBits 7 36253912766) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 2, 1, 2, 3] : Fin 7 → ℕ) ({3, 4} : Finset (Fin 7)) = (![5, 3, 2, 1, 0, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_3
    · have hb : addMask (rowBits 7 35171389118) (2 : Fin 7) ({3, 5} : Finset (Fin 7)) = (rowBits 7 172619386558) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 2, 1, 2, 3] : Fin 7 → ℕ) ({3, 5} : Finset (Fin 7)) = (![5, 3, 2, 1, 1, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_4
    · have hb : addMask (rowBits 7 35171389118) (2 : Fin 7) ({3, 6} : Finset (Fin 7)) = (rowBits 7 17627367001790) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 2, 1, 2, 3] : Fin 7 → ℕ) ({3, 6} : Finset (Fin 7)) = (![5, 3, 2, 1, 1, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_5
    · have hb : addMask (rowBits 7 35171389118) (2 : Fin 7) ({4, 5} : Finset (Fin 7)) = (rowBits 7 173684870846) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 2, 1, 2, 3] : Fin 7 → ℕ) ({4, 5} : Finset (Fin 7)) = (![5, 3, 2, 2, 0, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_6
    · have hb : addMask (rowBits 7 35171389118) (2 : Fin 7) ({4, 6} : Finset (Fin 7)) = (rowBits 7 17628432486078) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 2, 1, 2, 3] : Fin 7 → ℕ) ({4, 6} : Finset (Fin 7)) = (![5, 3, 2, 2, 0, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_7
    · have hb : addMask (rowBits 7 35171389118) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 17764797959870) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 2, 1, 2, 3] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![5, 3, 2, 2, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_8

private theorem node_7_1_10 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26422923159230) (![5, 3, 2, 1, 2, 2, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_11 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 8969241028286) (![5, 3, 2, 2, 1, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_12 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26423988643518) (![5, 3, 2, 2, 1, 2, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_9 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 8830727546558) (![5, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (2 : Fin 7) (rowBits 7 8830727546558) (![5, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) [({3, 6} : Finset (Fin 7)), ({4, 5} : Finset (Fin 7)), ({4, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 8830727546558) (2 : Fin 7) ({3, 6} : Finset (Fin 7)) = (rowBits 7 26422923159230) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) ({3, 6} : Finset (Fin 7)) = (![5, 3, 2, 1, 2, 2, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_10
    · have hb : addMask (rowBits 7 8830727546558) (2 : Fin 7) ({4, 5} : Finset (Fin 7)) = (rowBits 7 8969241028286) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) ({4, 5} : Finset (Fin 7)) = (![5, 3, 2, 2, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_11
    · have hb : addMask (rowBits 7 8830727546558) (2 : Fin 7) ({4, 6} : Finset (Fin 7)) = (rowBits 7 26423988643518) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) ({4, 6} : Finset (Fin 7)) = (![5, 3, 2, 2, 1, 2, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_12

private theorem node_7_1_14 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 242400156350) (![5, 3, 2, 3, 0, 0, 3] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_15 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 17697147771582) (![5, 3, 2, 3, 0, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_13 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 103886674622) (![5, 3, 2, 3, 1, 1, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (2 : Fin 7) (rowBits 7 103886674622) (![5, 3, 2, 3, 1, 1, 3] : Fin 7 → ℕ) [({4, 5} : Finset (Fin 7)), ({4, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 103886674622) (2 : Fin 7) ({4, 5} : Finset (Fin 7)) = (rowBits 7 242400156350) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 3, 1, 1, 3] : Fin 7 → ℕ) ({4, 5} : Finset (Fin 7)) = (![5, 3, 2, 3, 0, 0, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_14
    · have hb : addMask (rowBits 7 103886674622) (2 : Fin 7) ({4, 6} : Finset (Fin 7)) = (rowBits 7 17697147771582) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 3, 1, 1, 3] : Fin 7 → ℕ) ({4, 6} : Finset (Fin 7)) = (![5, 3, 2, 3, 0, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_15

private theorem node_7_1_17 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26424521321150) (![5, 3, 2, 3, 0, 2, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_18 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26560886794942) (![5, 3, 2, 3, 1, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_16 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 8831260224190) (![5, 3, 2, 3, 1, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (2 : Fin 7) (rowBits 7 8831260224190) (![5, 3, 2, 3, 1, 2, 2] : Fin 7 → ℕ) [({4, 6} : Finset (Fin 7)), ({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 8831260224190) (2 : Fin 7) ({4, 6} : Finset (Fin 7)) = (rowBits 7 26424521321150) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 3, 1, 2, 2] : Fin 7 → ℕ) ({4, 6} : Finset (Fin 7)) = (![5, 3, 2, 3, 0, 2, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_17
    · have hb : addMask (rowBits 7 8831260224190) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 26560886794942) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 3, 1, 2, 2] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![5, 3, 2, 3, 1, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_18

private theorem node_7_1_20 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 26630680246462) (![5, 3, 3, 3, 0, 0, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_19 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 8899979671742) (![5, 3, 3, 3, 1, 1, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (2 : Fin 7) (rowBits 7 8899979671742) (![5, 3, 3, 3, 1, 1, 2] : Fin 7 → ℕ) [({4, 5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    have hb : addMask (rowBits 7 8899979671742) (2 : Fin 7) ({4, 5, 6} : Finset (Fin 7)) = (rowBits 7 26630680246462) := by decide +kernel
    have hn : decNeed (![5, 3, 3, 3, 1, 1, 2] : Fin 7 → ℕ) ({4, 5, 6} : Finset (Fin 7)) = (![5, 3, 3, 3, 0, 0, 1] : Fin 7 → ℕ) := by decide +kernel
    rw [hb, hn]
    exact node_7_1_20

private theorem node_7_1_1 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 1 (rowBits 7 34630287550) (![5, 3, 3, 3, 2, 2, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (1 : Fin 7) (rowBits 7 34630287550) (![5, 3, 3, 3, 2, 2, 3] : Fin 7 → ℕ) [({2, 3, 4} : Finset (Fin 7)), ({2, 3, 6} : Finset (Fin 7)), ({2, 4, 5} : Finset (Fin 7)), ({2, 4, 6} : Finset (Fin 7)), ({4, 5, 6} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · have hb : addMask (rowBits 7 34630287550) (1 : Fin 7) ({2, 3, 4} : Finset (Fin 7)) = (rowBits 7 35171389118) := by decide +kernel
      have hn : decNeed (![5, 3, 3, 3, 2, 2, 3] : Fin 7 → ℕ) ({2, 3, 4} : Finset (Fin 7)) = (![5, 3, 2, 2, 1, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_2
    · have hb : addMask (rowBits 7 34630287550) (1 : Fin 7) ({2, 3, 6} : Finset (Fin 7)) = (rowBits 7 8830727546558) := by decide +kernel
      have hn : decNeed (![5, 3, 3, 3, 2, 2, 3] : Fin 7 → ℕ) ({2, 3, 6} : Finset (Fin 7)) = (![5, 3, 2, 2, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_9
    · have hb : addMask (rowBits 7 34630287550) (1 : Fin 7) ({2, 4, 5} : Finset (Fin 7)) = (rowBits 7 103886674622) := by decide +kernel
      have hn : decNeed (![5, 3, 3, 3, 2, 2, 3] : Fin 7 → ℕ) ({2, 4, 5} : Finset (Fin 7)) = (![5, 3, 2, 3, 1, 1, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_13
    · have hb : addMask (rowBits 7 34630287550) (1 : Fin 7) ({2, 4, 6} : Finset (Fin 7)) = (rowBits 7 8831260224190) := by decide +kernel
      have hn : decNeed (![5, 3, 3, 3, 2, 2, 3] : Fin 7 → ℕ) ({2, 4, 6} : Finset (Fin 7)) = (![5, 3, 2, 3, 1, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_16
    · have hb : addMask (rowBits 7 34630287550) (1 : Fin 7) ({4, 5, 6} : Finset (Fin 7)) = (rowBits 7 8899979671742) := by decide +kernel
      have hn : decNeed (![5, 3, 3, 3, 2, 2, 3] : Fin 7 → ℕ) ({4, 5, 6} : Finset (Fin 7)) = (![5, 3, 3, 3, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_19

private theorem node_7_1_23 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 4434298326774) (![5, 3, 2, 2, 0, 2, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_24 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 4570663800566) (![5, 3, 2, 2, 1, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_25 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 4571729284854) (![5, 3, 2, 3, 0, 1, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_26 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 22162842373878) (![5, 3, 2, 3, 1, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_22 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 4433215803126) (![5, 3, 2, 3, 1, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (2 : Fin 7) (rowBits 7 4433215803126) (![5, 3, 2, 3, 1, 2, 2] : Fin 7 → ℕ) [({3, 4} : Finset (Fin 7)), ({3, 5} : Finset (Fin 7)), ({4, 5} : Finset (Fin 7)), ({5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · have hb : addMask (rowBits 7 4433215803126) (2 : Fin 7) ({3, 4} : Finset (Fin 7)) = (rowBits 7 4434298326774) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 3, 1, 2, 2] : Fin 7 → ℕ) ({3, 4} : Finset (Fin 7)) = (![5, 3, 2, 2, 0, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_23
    · have hb : addMask (rowBits 7 4433215803126) (2 : Fin 7) ({3, 5} : Finset (Fin 7)) = (rowBits 7 4570663800566) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 3, 1, 2, 2] : Fin 7 → ℕ) ({3, 5} : Finset (Fin 7)) = (![5, 3, 2, 2, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_24
    · have hb : addMask (rowBits 7 4433215803126) (2 : Fin 7) ({4, 5} : Finset (Fin 7)) = (rowBits 7 4571729284854) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 3, 1, 2, 2] : Fin 7 → ℕ) ({4, 5} : Finset (Fin 7)) = (![5, 3, 2, 3, 0, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_25
    · have hb : addMask (rowBits 7 4433215803126) (2 : Fin 7) ({5, 6} : Finset (Fin 7)) = (rowBits 7 22162842373878) := by decide +kernel
      have hn : decNeed (![5, 3, 2, 3, 1, 2, 2] : Fin 7 → ℕ) ({5, 6} : Finset (Fin 7)) = (![5, 3, 2, 3, 1, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_26

private theorem node_7_1_27 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 4501931088630) (![5, 3, 2, 4, 1, 1, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (2 : Fin 7) (rowBits 7 4501931088630) (![5, 3, 2, 4, 1, 1, 2] : Fin 7 → ℕ) [] 4
  · decide +kernel
  · intro M hm
    simp at hm

private theorem node_7_1_29 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 4640457252086) (![5, 3, 3, 2, 0, 0, 2] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_30 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 22095204867318) (![5, 3, 3, 2, 0, 1, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_31 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 4 3 (rowBits 7 22232635825398) (![5, 3, 3, 3, 0, 0, 1] : Fin 7 → ℕ) = true := by
  decide +kernel

private theorem node_7_1_28 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 4501935250678) (![5, 3, 3, 3, 1, 1, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (2 : Fin 7) (rowBits 7 4501935250678) (![5, 3, 3, 3, 1, 1, 2] : Fin 7 → ℕ) [({3, 4, 5} : Finset (Fin 7)), ({3, 4, 6} : Finset (Fin 7)), ({4, 5, 6} : Finset (Fin 7))] 4
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · have hb : addMask (rowBits 7 4501935250678) (2 : Fin 7) ({3, 4, 5} : Finset (Fin 7)) = (rowBits 7 4640457252086) := by decide +kernel
      have hn : decNeed (![5, 3, 3, 3, 1, 1, 2] : Fin 7 → ℕ) ({3, 4, 5} : Finset (Fin 7)) = (![5, 3, 3, 2, 0, 0, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_29
    · have hb : addMask (rowBits 7 4501935250678) (2 : Fin 7) ({3, 4, 6} : Finset (Fin 7)) = (rowBits 7 22095204867318) := by decide +kernel
      have hn : decNeed (![5, 3, 3, 3, 1, 1, 2] : Fin 7 → ℕ) ({3, 4, 6} : Finset (Fin 7)) = (![5, 3, 3, 2, 0, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_30
    · have hb : addMask (rowBits 7 4501935250678) (2 : Fin 7) ({4, 5, 6} : Finset (Fin 7)) = (rowBits 7 22232635825398) := by decide +kernel
      have hn : decNeed (![5, 3, 3, 3, 1, 1, 2] : Fin 7 → ℕ) ({4, 5, 6} : Finset (Fin 7)) = (![5, 3, 3, 3, 0, 0, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_31

private theorem node_7_1_32 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 2 (rowBits 7 13298024085750) (![5, 3, 3, 4, 1, 1, 1] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (2 : Fin 7) (rowBits 7 13298024085750) (![5, 3, 3, 4, 1, 1, 1] : Fin 7 → ℕ) [] 4
  · decide +kernel
  · intro M hm
    simp at hm

private theorem node_7_1_21 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 6 1 (rowBits 7 4432674701558) (![5, 3, 3, 4, 2, 2, 2] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (1 : Fin 7) (rowBits 7 4432674701558) (![5, 3, 3, 4, 2, 2, 2] : Fin 7 → ℕ) [({2, 3, 4} : Finset (Fin 7)), ({2, 4, 5} : Finset (Fin 7)), ({3, 4, 5} : Finset (Fin 7)), ({4, 5, 6} : Finset (Fin 7))] 5
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · have hb : addMask (rowBits 7 4432674701558) (1 : Fin 7) ({2, 3, 4} : Finset (Fin 7)) = (rowBits 7 4433215803126) := by decide +kernel
      have hn : decNeed (![5, 3, 3, 4, 2, 2, 2] : Fin 7 → ℕ) ({2, 3, 4} : Finset (Fin 7)) = (![5, 3, 2, 3, 1, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_22
    · have hb : addMask (rowBits 7 4432674701558) (1 : Fin 7) ({2, 4, 5} : Finset (Fin 7)) = (rowBits 7 4501931088630) := by decide +kernel
      have hn : decNeed (![5, 3, 3, 4, 2, 2, 2] : Fin 7 → ℕ) ({2, 4, 5} : Finset (Fin 7)) = (![5, 3, 2, 4, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_27
    · have hb : addMask (rowBits 7 4432674701558) (1 : Fin 7) ({3, 4, 5} : Finset (Fin 7)) = (rowBits 7 4501935250678) := by decide +kernel
      have hn : decNeed (![5, 3, 3, 4, 2, 2, 2] : Fin 7 → ℕ) ({3, 4, 5} : Finset (Fin 7)) = (![5, 3, 3, 3, 1, 1, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_28
    · have hb : addMask (rowBits 7 4432674701558) (1 : Fin 7) ({4, 5, 6} : Finset (Fin 7)) = (rowBits 7 13298024085750) := by decide +kernel
      have hn : decNeed (![5, 3, 3, 4, 2, 2, 2] : Fin 7 → ℕ) ({4, 5, 6} : Finset (Fin 7)) = (![5, 3, 3, 4, 1, 1, 1] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_32

private theorem node_7_1_0 : guardedRows degrees_7_1 (fun A => decide (storedTree A ≤ (720:ℤ))) 7 0 (rowBits 7 0) (![5, 4, 4, 4, 3, 3, 3] : Fin 7 → ℕ) = true := by
  apply guardedRows_of_masks degrees_7_1 (0 : Fin 7) (rowBits 7 0) (![5, 4, 4, 4, 3, 3, 3] : Fin 7 → ℕ) [({1, 2, 3, 4, 5} : Finset (Fin 7)), ({1, 2, 4, 5, 6} : Finset (Fin 7))] 6
  · decide +kernel
  · intro M hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 2, 3, 4, 5} : Finset (Fin 7)) = (rowBits 7 34630287550) := by decide +kernel
      have hn : decNeed (![5, 4, 4, 4, 3, 3, 3] : Fin 7 → ℕ) ({1, 2, 3, 4, 5} : Finset (Fin 7)) = (![5, 3, 3, 3, 2, 2, 3] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_1
    · have hb : addMask (rowBits 7 0) (0 : Fin 7) ({1, 2, 4, 5, 6} : Finset (Fin 7)) = (rowBits 7 4432674701558) := by decide +kernel
      have hn : decNeed (![5, 4, 4, 4, 3, 3, 3] : Fin 7 → ℕ) ({1, 2, 4, 5, 6} : Finset (Fin 7)) = (![5, 3, 3, 4, 2, 2, 2] : Fin 7 → ℕ) := by decide +kernel
      rw [hb, hn]
      exact node_7_1_21

theorem rows_7_1 : treeRows 720 degrees_7_1 = true := by
  simpa only [treeRows, rowBits_zero, degrees_7_1] using node_7_1_0

end Part13
end OMA.S_oeis_a340708.Tree

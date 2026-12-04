import SimpleCount

namespace OMA.S_oeis_a340708.Tree

open Matrix

variable {V : Type} [DecidableEq V]

/-- Encode the undirected edge list by its adjacency bit at two labels. -/
def adjBit (E : List (V × V)) (v w : V) : Bool := decide (w ∈ neighbors v E)

theorem adjBit_symm (E : List (V × V)) (v w : V) : adjBit E v w = adjBit E w v := by
  simp [adjBit, mem_neighbors_iff, or_comm]

theorem adjBit_diag (E : List (V × V)) (hl : Loopless E) (v : V) : adjBit E v v = false := by
  have h : v ∉ neighbors v E := fun hh => neighbors_ne_self E hl v hh rfl
  simp [adjBit, h]

/-- The diagonal degree minus the number of edges to the column vertex.
The identity is valid for multigraphs as long as they are loopless. -/
theorem lap_entry_count (E : List (V × V)) (hl : Loopless E) (v w : V) :
    lap E v w =
      (if v = w then ((neighbors v E).length : ℤ) else 0) - ((neighbors v E).count w : ℤ) := by
  induction E with
  | nil => simp [lap, neighbors]
  | cons p E ih =>
    obtain ⟨a,b⟩ := p
    have hab : a ≠ b := hl (a,b) (by simp)
    have tail : Loopless E := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have h := ih tail
    by_cases av : a = v <;> by_cases bv : b = v <;> by_cases aw : a = w <;>
      by_cases bw : b = w <;> by_cases vw : v = w <;>
      simp_all [lap, edgeMatrix, rowVec, neighbors, eq_comm] <;> omega

theorem lap_entry_simple (E : List (V × V)) (hl : Loopless E) (hp : ¬HasParallel E) (v w : V) :
    lap E v w = if v = w then ((neighbors v E).length : ℤ) else if adjBit E v w then -1 else 0 := by
  rw [lap_entry_count E hl]
  by_cases h : w ∈ neighbors v E
  · have hne : v ≠ w := neighbors_ne_self E hl w h
    simp [hne, adjBit, h, List.count_eq_one_of_mem (nodup_neighbors E hl hp v) h]
  · simp [adjBit,h,List.count_eq_zero_of_not_mem h]

theorem bit_degree [Fintype V] (E : List (V × V)) (hl : Loopless E) (hp : ¬HasParallel E) (v : V) :
    (∑ w, (adjBit E v w).toNat) = (neighbors v E).length := by
  let S := (neighbors v E).toFinset
  have one (w : V) : (adjBit E v w).toNat = if w ∈ S then 1 else 0 := by
    by_cases hw : w ∈ neighbors v E <;> simp [adjBit,S,hw]
  simp_rw [one]
  have hcard : S.card = (neighbors v E).length := List.toFinset_card_of_nodup (nodup_neighbors E hl hp v)
  simpa using hcard

end OMA.S_oeis_a340708.Tree

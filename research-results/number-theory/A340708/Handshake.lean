import Peeling

namespace OMA.S_oeis_a340708.Tree

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Handshaking for the edge-list degree used by the pruning theorem. -/
theorem sum_degrees (E : List (V × V)) (hl : Loopless E) :
    ∑ x, (neighbors x E).length = 2 * E.length := by
  induction E with
  | nil => simp [neighbors]
  | cons e E ih =>
    obtain ⟨a,b⟩ := e
    have hab : a ≠ b := hl (a,b) (by simp)
    have tail : Loopless E := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have inc (x : V) : (neighbors x ((a,b)::E)).length =
        ((if a = x then 1 else 0) + (if b = x then 1 else 0)) + (neighbors x E).length := by
      by_cases h : a = x <;> by_cases h' : b = x <;> simp_all [neighbors] <;> omega
    simp_rw [inc]
    simp [Finset.sum_add_distrib, ih tail, Nat.mul_succ, Nat.add_comm]

/-- Every loopless minimum-degree-three core with `m` edges has at most
`⌊2m/3⌋` vertices, as required by the finite canonical enumeration. -/
theorem vertex_bound (E : List (V × V)) (hl : Loopless E)
    (hmin : ∀ x, 3 ≤ (neighbors x E).length) : Fintype.card V ≤ 2 * E.length / 3 := by
  have h : (∑ _x : V, 3) ≤ ∑ x, (neighbors x E).length := Finset.sum_le_sum (fun i _ => hmin i)
  simp [sum_degrees E hl] at h
  omega

end OMA.S_oeis_a340708.Tree

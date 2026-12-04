import Handshake
import UpperStep

namespace OMA.S_oeis_a340708.Tree

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
private theorem parallel_cons {E : List (V × V)} {p : V × V} (hp : HasParallel E) :
    HasParallel (p::E) := by
  obtain ⟨x,y,F,hxy,h | h⟩ := hp
  · refine ⟨x,y,p::F,hxy,Or.inl ?_⟩
    exact (h.cons p).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
  · refine ⟨x,y,p::F,hxy,Or.inr ?_⟩
    exact (h.cons p).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))

theorem mem_neighbors_iff (E : List (V × V)) (x y : V) :
    y ∈ neighbors x E ↔ (x,y) ∈ E ∨ (y,x) ∈ E := by
  induction E with
  | nil => simp [neighbors]
  | cons p E ih =>
    obtain ⟨a,b⟩ := p
    by_cases ha : a = x <;> by_cases hb : b = x <;> simp_all [neighbors, Prod.mk.injEq] <;> grind

theorem nodup_neighbors (E : List (V × V)) (hl : Loopless E) (hp : ¬HasParallel E) (x : V) :
    (neighbors x E).Nodup := by
  induction E with
  | nil => simp [neighbors]
  | cons p E ih =>
    obtain ⟨a,b⟩ := p
    have hab : a ≠ b := hl (a,b) (by simp)
    have tail : Loopless E := fun p h => hl p (List.mem_cons_of_mem _ h)
    have tind : (neighbors x E).Nodup := ih tail (fun h => hp (parallel_cons h))
    have noPair : (a,b) ∉ E ∧ (b,a) ∉ E := by
      constructor
      · intro h
        exact hp ⟨a,b,E.erase (a,b),hab,Or.inl ((List.perm_cons_erase h).cons _)⟩
      · intro h
        exact hp ⟨a,b,E.erase (b,a),hab,Or.inr ((List.perm_cons_erase h).cons _)⟩
    by_cases ha : a = x
    · subst a
      simpa [neighbors, mem_neighbors_iff, noPair.1, noPair.2] using tind
    · by_cases hb : b = x
      · subst b
        simpa [neighbors, ha, mem_neighbors_iff, noPair.1, noPair.2] using tind
      · simpa [neighbors, ha,hb] using tind

theorem simple_degree_lt_card [Fintype V] (E : List (V × V)) (hl : Loopless E) (hp : ¬HasParallel E)
    (x : V) : (neighbors x E).length < Fintype.card V := by
  have hsub : (neighbors x E).toFinset ⊆ Finset.univ.erase x := by
    intro y hy
    have hy' := List.mem_toFinset.mp hy
    exact Finset.mem_erase.mpr ⟨(neighbors_ne_self E hl y hy').symm, Finset.mem_univ _⟩
  have h := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (nodup_neighbors E hl hp x)] at h
  simpa [Finset.card_erase_of_mem (Finset.mem_univ x)] using
    (show (neighbors x E).length < (Finset.univ : Finset V).card from by
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
      simp at h ⊢
      omega)

theorem core_vertex_interval [Fintype V] (E : List (V × V)) (h : SimpleCore E) (v : V) :
    4 ≤ Fintype.card V ∧ Fintype.card V ≤ 2 * E.length / 3 := by
  have hu := simple_degree_lt_card E h.1 h.2.1 v
  have hl := h.2.2.2 v
  exact ⟨by omega, vertex_bound E h.1 h.2.2.2⟩

theorem no_small_core {m : ℕ} (hm : m ≤ 5 ∨ m = 7) : CoreUpperAt m 0 := by
  intro V _ _ E he h q
  obtain ⟨hlo,hhi⟩ := core_vertex_interval E h q
  rw [he] at hhi
  rcases hm with hm | rfl
  · omega
  · have card : Fintype.card V = 4 := by omega
    have hdeg (x : V) : (neighbors x E).length ≤ 3 := by
      have hh := simple_degree_lt_card E h.1 h.2.1 x
      omega
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ => hdeg x)
    simp [sum_degrees E h.1, he, card] at hh

end OMA.S_oeis_a340708.Tree

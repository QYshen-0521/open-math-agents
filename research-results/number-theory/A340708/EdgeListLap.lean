import GraphModel
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

namespace OMA.S_oeis_a340708.Tree

variable {V : Type} [DecidableEq V]

/-- Forget the ordering and orientation of the edges in a loopless list. -/
def edgeListGraph (E : List (V × V)) (hl : Loopless E) : SimpleGraph V where
  Adj v w := w ∈ neighbors v E
  symm := ⟨fun v w h => by simpa only [mem_neighbors_iff, or_comm] using h⟩
  loopless := ⟨fun v h => neighbors_ne_self E hl v h rfl⟩

instance (E : List (V × V)) (hl : Loopless E) : DecidableRel (edgeListGraph E hl).Adj :=
  fun v w => inferInstanceAs (Decidable (w ∈ neighbors v E))

variable [Fintype V]

theorem edgeListGraph_degree (E : List (V × V)) (hl : Loopless E) (hp : ¬HasParallel E)
    (v : V) : (edgeListGraph E hl).degree v = (neighbors v E).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hn : (edgeListGraph E hl).neighborFinset v = (neighbors v E).toFinset := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
    rfl
  exact hn ▸ List.toFinset_card_of_nodup (nodup_neighbors E hl hp v)

theorem edgeListGraph_sum_degrees (E : List (V × V)) (hl : Loopless E) (hp : ¬HasParallel E) :
    ∑ v, (edgeListGraph E hl).degree v = 2 * E.length := by
  simpa only [edgeListGraph_degree E hl hp] using sum_degrees E hl

/-- The circuit's integer Laplacian agrees entrywise with the real graph Laplacian. -/
theorem map_lap_eq_edgeListGraph_lapMatrix (E : List (V × V)) (hl : Loopless E)
    (hp : ¬HasParallel E) :
    (lap E).map (Int.castRingHom ℝ) = (edgeListGraph E hl).lapMatrix ℝ := by
  ext v w
  rw [Matrix.map_apply, lap_entry_simple E hl hp]
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    SimpleGraph.adjMatrix_apply, edgeListGraph_degree E hl hp]
  by_cases he : v = w
  · subst w
    simp
  · by_cases ha : w ∈ neighbors v E <;>
      simp [he, edgeListGraph, adjBit, ha]

theorem edgeListGraph_preconnected (E : List (V × V)) (hl : Loopless E)
    (hc : ¬Disconnected E) : (edgeListGraph E hl).Preconnected := by
  classical
  let G := edgeListGraph E hl
  intro a b
  by_contra hn
  let S := Finset.univ.filter (fun x => G.Reachable a x)
  have hm (x : V) : x ∈ S ↔ G.Reachable a x := by simp [S]
  refine hc ⟨S, ⟨a, (hm a).2 SimpleGraph.Reachable.rfl⟩, ?_, ?_⟩
  · intro hall
    exact hn ((hm b).1 (hall ▸ Finset.mem_univ b))
  · rintro ⟨x, y⟩ he
    have hadj : G.Adj x y := (mem_neighbors_iff E x y).2 (Or.inl he)
    exact (hm x).trans ((Iff.intro (fun h => h.trans hadj.reachable)
      (fun h => h.trans hadj.reachable.symm)).trans (hm y).symm)

end OMA.S_oeis_a340708.Tree

#print axioms OMA.S_oeis_a340708.Tree.map_lap_eq_edgeListGraph_lapMatrix
#print axioms OMA.S_oeis_a340708.Tree.edgeListGraph_sum_degrees
#print axioms OMA.S_oeis_a340708.Tree.edgeListGraph_preconnected

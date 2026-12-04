import NineEdgeLists
import SmallGraphBound

namespace OMA.S_oeis_a340708.Tree

private theorem bound_from_degree_sum {n m : ℕ} {b : ℤ}
    (cutoff : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∑ i, G.degree i) = 2 * m → (G.lapMatrix ℝ).adjugate.trace < n * (b : ℝ))
    (E : List (Fin n × Fin n)) (hl : Loopless E) (hp : ¬HasParallel E)
    (hm : E.length = m) (ground : Fin n) : cofactor E ground < b := by
  have hd := edgeListGraph_sum_degrees E hl hp
  rw [hm] at hd
  have h := cutoff (edgeListGraph E hl) hd
  rw [trace_lap_adj E hl hp ground, Fintype.card_fin] at h
  have hn : (0 : ℝ) < n := by exact_mod_cast ground.pos
  exact_mod_cast (mul_lt_mul_iff_right₀ hn).mp h

theorem seven_vertices_nineteen_edges (E : List (Fin 7 × Fin 7)) (hl : Loopless E)
    (hp : ¬HasParallel E) (hm : E.length = 19) (q : Fin 7) : cofactor E q < 22233 :=
  bound_from_degree_sum (fun G _ h => NineSpectrum.seven_graph_bound_38 G h) E hl hp hm q

theorem seven_vertices_twenty_edges (E : List (Fin 7 × Fin 7)) (hl : Loopless E)
    (hp : ¬HasParallel E) (hm : E.length = 20) (q : Fin 7) : cofactor E q < 39918 :=
  bound_from_degree_sum (fun G _ h => NineSpectrum.seven_graph_bound_40 G h) E hl hp hm q

theorem eight_vertices_nineteen_edges (E : List (Fin 8 × Fin 8)) (hl : Loopless E)
    (hp : ¬HasParallel E) (hm : E.length = 19) (q : Fin 8) : cofactor E q < 22233 :=
  bound_from_degree_sum (fun G _ h => NineSpectrum.eight_graph_bound_38 G h) E hl hp hm q

theorem eight_vertices_twenty_edges (E : List (Fin 8 × Fin 8)) (hl : Loopless E)
    (hp : ¬HasParallel E) (hm : E.length = 20) (q : Fin 8) : cofactor E q < 39918 :=
  bound_from_degree_sum (fun G _ h => NineSpectrum.eight_graph_bound_40 G h) E hl hp hm q

end OMA.S_oeis_a340708.Tree

#print axioms OMA.S_oeis_a340708.Tree.seven_vertices_nineteen_edges
#print axioms OMA.S_oeis_a340708.Tree.seven_vertices_twenty_edges
#print axioms OMA.S_oeis_a340708.Tree.eight_vertices_nineteen_edges
#print axioms OMA.S_oeis_a340708.Tree.eight_vertices_twenty_edges

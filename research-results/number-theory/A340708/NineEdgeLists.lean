import NineGraphBound
import EdgeListLap

namespace OMA.S_oeis_a340708.Tree

open Matrix

theorem trace_lap_adj {V : Type} [Fintype V] [DecidableEq V]
    (E : List (V × V)) (hl : Loopless E)
    (hp : ¬HasParallel E) (ground : V) :
    ((edgeListGraph E hl).lapMatrix ℝ).adjugate.trace = Fintype.card V * (cofactor E ground : ℝ) := by
  have hm : (lap E).adjugate.map (Int.castRingHom ℝ) =
      ((lap E).map (Int.castRingHom ℝ)).adjugate := (Int.castRingHom ℝ).map_adjugate _
  rw [← map_lap_eq_edgeListGraph_lapMatrix E hl hp, ← hm]
  have he (i : V) : (lap E).adjugate i i = cofactor E ground :=
    (adjugate_diagonal_minor _ _).trans (cofactor_ground_independent E i ground)
  simp [Matrix.trace, Matrix.diag, he, nsmul_eq_mul]

/-- No nine-vertex simple core with nineteen edges reaches the proposed extremum. -/
theorem nine_vertices_nineteen_edges (E : List (Fin 9 × Fin 9)) (hl : Loopless E)
    (hp : ¬HasParallel E) (hm : E.length = 19) (ground : Fin 9) : cofactor E ground < 22233 := by
  have hd := edgeListGraph_sum_degrees E hl hp
  rw [hm] at hd
  have h := NineSpectrum.nine_graph_bound_38 (edgeListGraph E hl) hd
  rw [trace_lap_adj E hl hp ground, Fintype.card_fin] at h
  norm_num only [Nat.cast_ofNat] at h
  exact_mod_cast (show (cofactor E ground : ℝ) < 22233 by linarith)

/-- No nine-vertex simple core with twenty edges reaches the proposed extremum. -/
theorem nine_vertices_twenty_edges (E : List (Fin 9 × Fin 9)) (hl : Loopless E)
    (hp : ¬HasParallel E) (hm : E.length = 20) (ground : Fin 9) : cofactor E ground < 39918 := by
  have hd := edgeListGraph_sum_degrees E hl hp
  rw [hm] at hd
  have h := NineSpectrum.nine_graph_bound_40 (edgeListGraph E hl) hd
  rw [trace_lap_adj E hl hp ground, Fintype.card_fin] at h
  norm_num only [Nat.cast_ofNat] at h
  exact_mod_cast (show (cofactor E ground : ℝ) < 39918 by linarith)

end OMA.S_oeis_a340708.Tree

#print axioms OMA.S_oeis_a340708.Tree.nine_vertices_nineteen_edges
#print axioms OMA.S_oeis_a340708.Tree.nine_vertices_twenty_edges

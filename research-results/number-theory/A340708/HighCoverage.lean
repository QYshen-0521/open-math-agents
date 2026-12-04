import HighGraphs
import Relabel
import LowerBounds

namespace OMA.S_oeis_a340708

open HighGraphs

/-- A terminal of a terminal-path network occurs as an endpoint in the
edge list. The witness of an edge on its path ensures the path is nonempty. -/
private theorem source_interior_of_paths {n : ℕ} {E : Resistors n} {s t : Vertex n}
    (hst : s ≠ t) (paths : ∀ e, OnTerminalPath E s t e) : IsInterior E t s := by
  have hn : 0 < n := by have := s.isLt; omega
  obtain ⟨l, v, p, hs, _, _, hadj, j, _⟩ := paths ⟨0,hn⟩
  have hl : 0 < l := by have := j.isLt; omega
  let b : Fin l := ⟨0,hl⟩
  have hb : v b.castSucc = s := hs
  refine ⟨hst, p b, ?_⟩
  rcases hadj b with h | h <;> simp [h, hb]

/-- A list of graph representatives need only cover networks whose
grounded Laplacian minor exceeds the proposed denominator bound. -/
def HighCovered {n : ℕ} (bound : ℕ) (representatives : List (Resistors n)) : Prop :=
  ∀ (E : Resistors n) (s t : Vertex n), s ≠ t → (∀ e, OnTerminalPath E s t e) →
    bound < (reducedLap E t).det.natAbs →
    ∃ F ∈ representatives, SameNetwork E F

theorem greatest_of_high_covered {n d : ℕ} {representatives : List (Resistors n)}
    (hd : d ∈ Denominators n) (hc : HighCovered d representatives)
    (hbound : ∀ F ∈ representatives, GraphVoltageBound F d) : IsGreatest (Denominators n) d := by
  refine ⟨hd, ?_⟩
  rintro z ⟨r, ⟨E, s, t, hst, paths, u, hr, hK⟩, rfl⟩
  change ∀ v, current E u v = _ at hK
  rw [hr]
  by_cases small : (reducedLap E t).det.natAbs ≤ d
  · have hs := source_interior_of_paths hst paths
    have hdvd := cramer_den_dvd _ _ _ (reduced_kirchhoff u hK) (⟨s,hs⟩ : Interior E t)
    have hdvd' : (u s - u t).den ∣ (reducedLap E t).det.natAbs := by
      simpa using (Int.natAbs_dvd_natAbs.mpr hdvd)
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (reducedLap_det_pos paths).ne') hdvd').trans small
  · obtain ⟨F, hF, hEF⟩ := hc E s t hst paths (lt_of_not_ge small)
    exact ((hbound F hF).of_sameNetwork hEF) s t u hst hK

private theorem GraphVoltageBound.mono {n a b : ℕ} {E : Resistors n}
    (h : GraphVoltageBound E a) (hab : a ≤ b) : GraphVoltageBound E b :=
  fun s t u hst hK => (h s t u hst hK).trans hab

def high19 : List (Resistors 19) := [edges0, edges2, edges3, edges4, edges5, edges7]

def high20 : List (Resistors 20) := [edges1, edges6, edges8, edges9]

/-- Once the finite classification is certified, every electrical and
arithmetic consequence required by the exact target has already been proved. -/
theorem main_of_high_graph_classification (h19 : HighCovered 22233 high19)
    (h20 : HighCovered 39918 high20) : type_of% main := by
  constructor
  · apply greatest_of_high_covered LowerBounds.denominator19 h19
    intro F h
    simp only [high19, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact all_pairs0.mono (by decide)
    · exact all_pairs2.mono (by decide)
    · exact all_pairs3
    · exact all_pairs4.mono (by decide)
    · exact all_pairs5.mono (by decide)
    · exact all_pairs7.mono (by decide)
  · apply greatest_of_high_covered LowerBounds.denominator20 h20
    intro F h
    simp only [high20, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact all_pairs1.mono (by decide)
    · exact all_pairs6.mono (by decide)
    · exact all_pairs8
    · exact all_pairs9.mono (by decide)

end OMA.S_oeis_a340708

import HighCoverage
import SiteTree
import NumericalBounds
import SimpleCount

namespace OMA.S_oeis_a340708

open OMA.S_oeis_a340708.Tree

/-- The sink is an actual used endpoint: take the final edge of a path
covering any resistor. The ambient vertex type ensures some resistor exists. -/
theorem sink_used {n : ℕ} {E : Resistors n} {s t : Vertex n}
    (paths : ∀ e, OnTerminalPath E s t e) : Used E t := by
  have hn : 0 < n := by have := t.isLt; omega
  obtain ⟨l, v, p, _, ht, _, steps, j, _⟩ := paths ⟨0,hn⟩
  have hl : l ≠ 0 := by have := j.isLt; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
  let i := Fin.last k
  have hi : v i.succ = t := ht
  refine ⟨p i, ?_⟩
  rcases steps i with h | h <;> simp [h,hi]

/-- Only simple, connected graphs of minimum degree at least three and
at most the handshaking bound in vertices reach this finite classification. -/
def ClassifiedCore (n bound : ℕ) (representatives : List (Resistors n)) : Prop :=
  ∀ (E : Resistors n) (s t : Vertex n), s ≠ t → (∀ e, OnTerminalPath E s t e) →
    SimpleCore (usedList E) → 4 ≤ Fintype.card (UsedVertex E) → Fintype.card (UsedVertex E) ≤ 2*n/3 →
    bound < (reducedLap E t).det.natAbs → ∃ F ∈ representatives, SameNetwork E F

theorem high_covered_of_classified {m bound : ℕ} {L : List (Resistors (m+2))}
    (h₁ : UpperAt (m+1) (uniformTable (m+1))) (h₀ : UpperAt m (uniformTable m))
    (hthreshold : uniformTable (m+1) + uniformTable m ≤ (bound : ℤ))
    (hclassified : ClassifiedCore (m+2) bound L) : HighCovered bound L := by
  intro E s t hst paths hlarge
  let t' : UsedVertex E := ⟨t,sink_used paths⟩
  obtain hsmall | hcore := le_or_simpleCore (uniformTable_nonneg _) (uniformTable_nonneg _)
    h₁ h₀ (usedList E) (usedList_length E) t'
  · have h : (reducedLap E t).det ≤ (bound : ℤ) := by
      simpa only [cofactor_usedList] using hsmall.trans hthreshold
    have hp := reducedLap_det_pos paths
    omega
  · have hv := core_vertex_interval (usedList E) hcore t'
    exact hclassified E s t hst paths hcore hv.1 (by simpa using hv.2) hlarge

/-- All that remains is the certified enumeration of simple cores through
19 edges and the canonical classification of the high 19- and 20-edge
cores. The rest of the original electrical-network theorem is proved. -/
theorem main_of_simple_core_enumeration
    (hc : ∀ k ≤ 19, CoreUpperAt k (coreTable k))
    (h19 : ClassifiedCore 19 22233 high19) (h20 : ClassifiedCore 20 39918 high20) :
    type_of% main := by
  have U := upper_of_core_table hc
  exact main_of_high_graph_classification
    (high_covered_of_classified (m := 17) (U 18 (by decide)) (U 17 (by decide)) (by decide) h19)
    (high_covered_of_classified (m := 18) (U 19 (by decide)) (U 18 (by decide)) (by decide) h20)

/-- There are no simple cores with at most five edges or with exactly
seven edges. The remaining numerical maxima are needed only for edge
counts six and eight through nineteen. -/
theorem main_of_remaining_core_enumeration
    (hc : ∀ k, 6 ≤ k → k ≠ 7 → k ≤ 19 → CoreUpperAt k (coreTable k))
    (h19 : ClassifiedCore 19 22233 high19) (h20 : ClassifiedCore 20 39918 high20) :
    type_of% main := by
  apply main_of_simple_core_enumeration _ h19 h20
  intro k hk
  by_cases small : k ≤ 5 ∨ k = 7
  · have htab : coreTable k = 0 := by
      rcases small with h | rfl
      · interval_cases k <;> rfl
      · rfl
    rw [htab]
    exact no_small_core small
  · exact hc k (by omega) (by omega) hk

end OMA.S_oeis_a340708

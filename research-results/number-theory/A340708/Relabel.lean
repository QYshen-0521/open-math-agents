import Green

namespace OMA.S_oeis_a340708

/-- The same unlabeled undirected multigraph, represented by two edge
lists in the fixed ambient vertex type. Edge order and orientation can
both change, and unused vertex labels may be permuted. -/
def SameNetwork {n : ℕ} (E F : Resistors n) : Prop :=
  ∃ (σ : Vertex n ≃ Vertex n) (τ : Fin n ≃ Fin n), ∀ e,
    F (τ e) = (σ (E e).1, σ (E e).2) ∨
    F (τ e) = (σ (E e).2, σ (E e).1)

/-- Bounds proved for a canonical representative apply to every labeling
and orientation of its edge list. -/
theorem GraphVoltageBound.of_sameNetwork {n b : ℕ} {E F : Resistors n}
    (hF : GraphVoltageBound F b) (h : SameNetwork E F) : GraphVoltageBound E b := by
  obtain ⟨σ, τ, hτ⟩ := h
  intro s t u hst hK
  let w : Vertex n → ℚ := u ∘ σ.symm
  have hcur (v : Vertex n) : current F w (σ v) = current E u v := by
    unfold current
    rw [← τ.sum_comp]
    apply Finset.sum_congr rfl
    intro e _
    rcases hτ e with h | h <;> simp [h, w, add_comm]
  have hKF (v : Vertex n) : current F w v =
      if v = σ s then 1 else if v = σ t then -1 else 0 := by
    obtain ⟨a, rfl⟩ := σ.surjective v
    simp [hcur, hK]
  simpa [w] using hF (σ s) (σ t) w (σ.injective.ne hst) hKF

end OMA.S_oeis_a340708

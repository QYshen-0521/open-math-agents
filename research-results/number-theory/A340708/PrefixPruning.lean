import Canonical

namespace OMA.S_oeis_a340708.Canonical

set_option maxSynthPendingDepth 64
set_option synthInstance.maxSize 4096

variable {n : ℕ}

/-- Only the edges touching a completely assigned row are visible.
The C++ adjacency masks store zero in the unresolved positions. -/
def visibleBits (A : Bits n) (done : ℕ) : Bits n :=
  fun i j => if i.val < done ∨ j.val < done then A i j else false

theorem prefix_complete (A : Bits n) : visibleBits A n = A := by
  funext i j
  simp [visibleBits,i.isLt]

theorem prefix_empty (A : Bits n) : visibleBits A 0 = fun _ _ => false := by
  funext i j
  simp [visibleBits]

def EarlyOK (P : Bits n) (p q : Fin n) : Prop :=
  ∀ k, k < p → (∀ a, a < k → P a p = P a q) → P k p ≠ P k q → P k p = true

instance (P : Bits n) (p q : Fin n) : Decidable (EarlyOK P p q) := by unfold EarlyOK; infer_instance

def LaterOK (P : Bits n) (p q : Fin n) (done : ℕ) : Prop :=
  (∀ a, a < p → P a p = P a q) → ∀ k, p < k → k ≠ q → (q.val < done ∨ k.val < done) →
    (∀ b, p < b → b < k → b ≠ q → (q.val < done ∨ b.val < done) → P p b = P q b) →
    P p k ≠ P q k → P p k = true

instance (P : Bits n) (p q : Fin n) (done : ℕ) : Decidable (LaterOK P p q done) := by
  unfold LaterOK
  infer_instance

/-- Equivalent to examining the least differing known bit for each pair
of equal degrees in maximal_so_far(done). -/
def Passes (d : Fin n → ℕ) (P : Bits n) (done : ℕ) : Prop :=
  ∀ p q, p.val < done → p < q → d p = d q →
    EarlyOK P p q ∧ LaterOK P p q done

instance (d : Fin n → ℕ) (P : Bits n) (done : ℕ) : Decidable (Passes d P done) := by
  unfold Passes
  infer_instance

theorem passes_prefix {A : Bits n} (hs : ∀ i j, A i j = A j i)
    (hm : IsMaximal A) (done : ℕ) : Passes (degree A) (visibleBits A done) done := by
  intro p q hp hpq hd
  have known (a b : Fin n) (h : a.val < done ∨ b.val < done) : visibleBits A done a b = A a b := by
    simp [visibleBits,h]
  constructor
  · intro k hkp hf hdiff
    have hk : k.val < done := lt_trans hkp hp
    apply (known k p (Or.inl hk)).trans
    apply earlier_prune hm hpq hd hkp
    · intro a ha
      have hh : a.val < done := lt_trans ha hk
      simpa only [known a p (Or.inl hh), known a q (Or.inl hh)] using hf a ha
    · simpa only [known k p (Or.inl hk),known k q (Or.inl hk)] using hdiff
  · intro hbefore k hpk hkq hknown hf hdiff
    apply (known p k (Or.inl hp)).trans
    apply later_prune hs hm hpq hd hpk hkq hknown
    · intro a ha
      have hh : a.val < done := lt_trans ha hp
      simpa only [known a p (Or.inl hh),known a q (Or.inl hh)] using hbefore a ha
    · intro b hpb hbk hbq hb
      simpa only [known p b (Or.inl hp), known q b hb] using hf b hpb hbk hbq hb
    · simpa only [known p k (Or.inl hp), known q k hknown] using hdiff

def OrderedMask (d : Fin n → ℕ) (P : Bits n) (i : Fin n) (M : Finset (Fin n)) : Prop :=
  ∀ p q, i < p → p < q → d p = d q → (∀ a, a < i → P a p = P a q) → q ∈ M → p ∈ M

instance (d : Fin n → ℕ) (P : Bits n) (i : Fin n) (M : Finset (Fin n)) :
    Decidable (OrderedMask d P i M) := by unfold OrderedMask; infer_instance

end OMA.S_oeis_a340708.Canonical

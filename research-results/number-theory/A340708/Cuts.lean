import TreeMinor

namespace OMA.S_oeis_a340708.Tree

open Matrix

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A nonempty proper cut with no crossing edge. -/
def Disconnected (E : List (V × V)) : Prop :=
  ∃ C : Finset V, C.Nonempty ∧ C ≠ Finset.univ ∧ ∀ e ∈ E, e.1 ∈ C ↔ e.2 ∈ C

private theorem zero_minor_of_cut (E : List (V × V)) (C : Finset V) (q : V)
    (hn : C.Nonempty) (hq : q ∉ C) (hedges : ∀ e ∈ E, e.1 ∈ C ↔ e.2 ∈ C) : cofactor E q = 0 := by
  let w (j : {v : V // v ≠ q}) : ℤ := if j.val ∈ C then 1 else 0
  have select (v : V) :
      (∑ i : {v : V // v ≠ q}, (if v = i.val then (1 : ℤ) else 0) * w i) =
        if v ∈ C then 1 else 0 := by
    by_cases hv : v = q
    · subst v
      have hnot (i : {v : V // v ≠ q}) : q ≠ i.val := i.property.symm
      simp [hnot, hq]
    · have heq (i : {v : V // v ≠ q}) : v = i.val ↔ (⟨v,hv⟩ : {v : V // v ≠ q}) = i :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simp only [heq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rfl
  have hrow (i : {v : V // v ≠ q}) : ∑ j : {v : V // v ≠ q}, lap E i.val j.val * w j = 0 := by
    induction E with
    | nil => simp [lap]
    | cons e E ih =>
      have he := hedges e (by simp)
      have ht (f) (hf : f ∈ E) := hedges f (List.mem_cons_of_mem _ hf)
      have hzero : (∑ j : {v : V // v ≠ q}, rowVec e j.val * w j) = 0 := by
        simp only [rowVec, sub_mul, Finset.sum_sub_distrib, select]
        simp [he]
      simp only [lap, Matrix.add_apply, add_mul, Finset.sum_add_distrib, edgeMatrix, mul_assoc,
        ← Finset.mul_sum, hzero, ih ht, mul_zero, zero_add]
  obtain ⟨v,hv⟩ := hn
  have hvq : v ≠ q := fun h => hq (h ▸ hv)
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := w)
    (i := (⟨v,hvq⟩ : {v : V // v ≠ q}))
  · funext i
    exact hrow i
  · simp [w,hv]

theorem disconnected_cofactor_zero (E : List (V × V)) (h : Disconnected E) (q : V) :
    cofactor E q = 0 := by
  obtain ⟨C, hC, hproper, hedges⟩ := h
  obtain ⟨v,hv⟩ : ∃ v, v ∉ C := by
    by_contra! he
    exact hproper (Finset.eq_univ_of_forall he)
  rw [cofactor_ground_independent E q v]
  exact zero_minor_of_cut E C v hC hv hedges

end OMA.S_oeis_a340708.Tree

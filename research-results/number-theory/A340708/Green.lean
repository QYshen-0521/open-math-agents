import ResistanceMinor

namespace OMA.S_oeis_a340708

/-- The discrete Green identity on an edge list, including repeated edges. -/
theorem current_pairing {n : ℕ} (E : Resistors n) (u w : Vertex n → ℚ) :
    (∑ v, current E u v * w v) =
      ∑ e, (u (E e).1 - u (E e).2) * (w (E e).1 - w (E e).2) := by
  simp only [current, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [add_mul, ite_mul, Finset.sum_add_distrib]
  ring

private theorem pairing_delta {n : ℕ} (s t : Vertex n) (D : ℚ) (u : Vertex n → ℚ) :
    (∑ v, ((if v = s then D else 0) - (if v = t then D else 0)) * u v) =
        D * (u s - u t) := by
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib, mul_sub]

private theorem green_reciprocity {n : ℕ} {E : Resistors n} {s t a b : Vertex n}
    (u w : Vertex n → ℚ) (D : ℚ)
    (hu : ∀ v, current E u v = (if v = s then 1 else 0) - (if v = t then 1 else 0))
    (hw : ∀ v, current E w v = (if v = a then D else 0) - (if v = b then D else 0)) :
    w s - w t = D * (u a - u b) := by
  have h : (∑ v, current E u v * w v) = ∑ v, current E w v * u v := by
    rw [current_pairing, current_pairing]
    apply Finset.sum_congr rfl
    intro _ _
    exact mul_comm _ _
  simpa only [hu, hw, pairing_delta, one_mul] using h

/-- Integer current of a tabulated vector, enabling certificates checked
using only integer addition before their potentials are divided by the common scale. -/
def intCurrent {n : ℕ} (E : Resistors n) (u : Vertex n → ℤ) (v : Vertex n) : ℤ :=
  ∑ e : Fin n,
    ((if (E e).1 = v then u v - u (E e).2 else 0) +
     (if (E e).2 = v then u v - u (E e).1 else 0))

private theorem current_intCast {n : ℕ} (E : Resistors n) (u : Vertex n → ℤ) (v : Vertex n) :
    current E (fun x => (u x : ℚ)) v = (intCurrent E u v : ℚ) := by
  unfold current intCurrent
  push_cast
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : (E e).1 = v <;> by_cases h' : (E e).2 = v <;> simp [h,h']

/-- An upper bound that applies to every terminal choice and every solution
of Kirchhoff's equations for this very edge list. -/
def GraphVoltageBound {n : ℕ} (E : Resistors n) (bound : ℕ) : Prop :=
  ∀ (s t : Vertex n) (u : Vertex n → ℚ), s ≠ t →
    (∀ v, current E u v = if v = s then 1 else if v = t then -1 else 0) →
    (u s - u t).den ≤ bound

/-- The candidate resistance read from two columns of the common-ground
integer voltage matrix. -/
def tableResistance {n k : ℕ} (η : Fin k → Vertex n) (W : Fin k → Vertex n → ℤ)
    (D : ℤ) (i j : Fin k) : ℚ :=
  Rat.divInt (W i (η i) - W i (η j) - (W j (η i) - W j (η j))) D

private theorem source_in_image {n k : ℕ} (E : Resistors n) (η : Fin k → Vertex n)
    (he : ∀ e, (∃ i, η i = (E e).1) ∧ (∃ i, η i = (E e).2))
    (u : Vertex n → ℚ) {v : Vertex n} (hnz : current E u v ≠ 0) : ∃ i, η i = v := by
  by_contra! hn
  have h₁ (e : Fin n) : (E e).1 ≠ v := by
    obtain ⟨i, hi⟩ := (he e).1
    simpa [← hi] using hn i
  have h₂ (e : Fin n) : (E e).2 ≠ v := by
    obtain ⟨i, hi⟩ := (he e).2
    simpa [← hi] using hn i
  simp [current, h₁, h₂] at hnz

/-- An integer Green table certifies the resistance for every terminal pair
at once. Kirchhoff's concrete equations, not a matrix-inverse oracle,
verify the columns. -/
theorem graph_bound_of_integer_table {n k : ℕ} (E : Resistors n) (η : Fin k → Vertex n)
    (W : Fin k → Vertex n → ℤ) (anchor : Vertex n) (D : ℤ) (bound : ℕ)
    (hD : D ≠ 0)
    (he : ∀ e, (∃ i, η i = (E e).1) ∧ (∃ i, η i = (E e).2))
    (hW : ∀ i v, intCurrent E (W i) v =
      (if v = η i then D else 0) - (if v = anchor then D else 0))
    (hc : ∀ i j, (tableResistance η W D i j).den ≤ bound) : GraphVoltageBound E bound := by
  intro s t u hst hK
  obtain ⟨i, rfl⟩ := source_in_image E η he u (v := s) (by simp [hK])
  obtain ⟨j, rfl⟩ := source_in_image E η he u (v := t) (by simp [hK, Ne.symm hst])
  have hdrive (v : Vertex n) : current E u v =
      (if v = η i then 1 else 0) - (if v = η j then 1 else 0) := by
    rw [hK]
    by_cases h : v = η i <;> by_cases h' : v = η j <;> simp_all
  have col (p : Fin k) :
      ((W p (η i) : ℚ) - (W p (η j) : ℚ)) = (D : ℚ) * (u (η p) - u anchor) := by
    apply green_reciprocity u (fun v => (W p v : ℚ)) (D : ℚ) hdrive
    intro v
    rw [current_intCast, hW]
    by_cases h : v = η p <;> by_cases h' : v = anchor <;> simp [h,h']
  have hr : u (η i) - u (η j) = tableResistance η W D i j := by
    unfold tableResistance
    rw [Rat.divInt_eq_div]
    apply (eq_div_iff (by exact_mod_cast hD)).2
    push_cast
    linear_combination -(col i) + col j
  rw [hr]
  exact hc i j

end OMA.S_oeis_a340708

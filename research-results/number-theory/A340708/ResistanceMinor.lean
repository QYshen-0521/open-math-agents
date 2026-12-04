import Grounded
import Cramer
import Principal

namespace OMA.S_oeis_a340708

open Matrix

/-- Net current into the network at a vertex, in the sign convention of
the website statement. -/
def current {n : ℕ} (E : Resistors n) (u : Vertex n → ℚ) (v : Vertex n) : ℚ :=
  ∑ e : Fin n,
    ((if (E e).1 = v then u v - u (E e).2 else 0) +
     (if (E e).2 = v then u v - u (E e).1 else 0))

private theorem terminal_isInterior {n : ℕ} {E : Resistors n} {s t : Vertex n} {u : Vertex n → ℚ}
    (hst : s ≠ t) (hs : current E u s = 1) : IsInterior E t s := by
  refine ⟨hst, ?_⟩
  by_contra! hn
  have h₁ (e : Fin n) : (E e).1 ≠ s := (hn e).1.symm
  have h₂ (e : Fin n) : (E e).2 ≠ s := (hn e).2.symm
  simp [current, h₁, h₂] at hs

/-- Every active vertex has its original voltage relative to ground after
restriction and zero extension. -/
private theorem relative_voltage_on_edge {n : ℕ} {E : Resistors n} {t : Vertex n}
    (u : Vertex n → ℚ) {v : Vertex n} (active : ∃ e, v = (E e).1 ∨ v = (E e).2) :
    zeroExtend (fun i : Interior E t => u i.val - u t) v = u v - u t := by
  by_cases h : v = t
  · simp [h, zeroExtend, IsInterior]
  · simp [zeroExtend, show IsInterior E t v from ⟨h, active⟩]

/-- Restricting the unit-current Kirchhoff equations to the interior
vertices gives the reduced integer Laplacian system with a unit source. -/
theorem reduced_kirchhoff {n : ℕ} {E : Resistors n} {s t : Vertex n} (u : Vertex n → ℚ)
    (hK : ∀ v, current E u v = (if v = s then 1 else if v = t then -1 else 0)) :
    (reducedLap E t).map (Int.castRingHom ℚ) *ᵥ (fun i : Interior E t => u i.val - u t) =
      (Int.castRingHom ℚ) ∘ (fun i : Interior E t => if i.val = s then (1 : ℤ) else 0) := by
  rw [map_reducedLap, ← Matrix.mulVec_mulVec]
  funext i
  have hdrop (e : Fin n) : (reducedInc ℚ E t *ᵥ (fun j : Interior E t => u j.val - u t)) e =
      u (E e).1 - u (E e).2 := by
    rw [incidence_gives_drop, relative_voltage_on_edge u ⟨e, Or.inl rfl⟩,
      relative_voltage_on_edge u ⟨e, Or.inr rfl⟩, sub_sub_sub_cancel_right]
  have hedge (e : Fin n) : incidence ℚ E e i.val * (u (E e).1 - u (E e).2) =
      (if (E e).1 = i.val then u i.val - u (E e).2 else 0) +
      (if (E e).2 = i.val then u i.val - u (E e).1 else 0) := by
    unfold incidence
    split_ifs <;> simp_all
  change (∑ e, incidence ℚ E e i.val *
    ((reducedInc ℚ E t *ᵥ (fun j : Interior E t => u j.val - u t)) e)) = _
  simp_rw [hdrop, hedge]
  change current E u i.val = _
  rw [hK]
  simp [i.property.1, apply_ite]

/-- For every solution admitted by the website's edge-list semantics, the
reduced denominator divides a strictly positive integer principal minor of
the network Laplacian. The ground is the sink of the unit current. -/
theorem resistance_den_dvd_minor {n : ℕ} {r : ℚ} (hr : IsResistance n r) :
    ∃ (E : Resistors n) (s t : Vertex n), s ≠ t ∧
      (∀ e, OnTerminalPath E s t e) ∧
      0 < (reducedLap E t).det ∧ (r.den : ℤ) ∣ (reducedLap E t).det := by
  obtain ⟨E, s, t, hst, paths, u, hr, hK⟩ := hr
  change ∀ v, current E u v = _ at hK
  have hs : IsInterior E t s := terminal_isInterior hst (by simpa using hK s)
  refine ⟨E, s, t, hst, paths, reducedLap_det_pos paths, ?_⟩
  rw [hr]
  exact cramer_den_dvd _ _ _ (reduced_kirchhoff u hK) ⟨s, hs⟩

/-- The two-terminal principal cofactor removes the source as well as the sink. -/
def twoTerminalMinor {n : ℕ} (E : Resistors n) (t : Vertex n) (s : Interior E t) : ℤ :=
  ((reducedLap E t).submatrix (fun j : {j : Interior E t // j ≠ s} => j.val) Subtype.val).det

/-- The exact pair of principal minors for a particular voltage witness.
Consequently the denominator of the electrical resistance can be evaluated
even when the spanning-tree count and the separating-forest count share
a nontrivial common factor. -/
theorem voltage_eq_minor_ratio {n : ℕ} {E : Resistors n} {s t : Vertex n}
    (paths : ∀ e, OnTerminalPath E s t e) (sint : IsInterior E t s)
    (u : Vertex n → ℚ)
    (hK : ∀ v, current E u v = (if v = s then 1 else if v = t then -1 else 0)) :
    u s - u t = Rat.divInt (twoTerminalMinor E t ⟨s,sint⟩) (reducedLap E t).det := by
  let i : Interior E t := ⟨s,sint⟩
  let A := reducedLap E t
  let b (j : Interior E t) : ℤ := if j.val = s then 1 else 0
  have h : (((A.adjugate *ᵥ b) i : ℤ) : ℚ) = (A.det : ℚ) * (u s - u t) :=
    integral_adjugate_coordinate _ _ _ (reduced_kirchhoff u hK) i
  have hb (j : Interior E t) : j.val = s ↔ j = i :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hnum : (A.adjugate *ᵥ b) i = twoTerminalMinor E t i := by
    change (∑ j, A.adjugate i j * b j) = _
    simp only [b, hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact adjugate_diagonal_minor A i
  rw [hnum] at h
  rw [Rat.divInt_eq_div]
  apply (eq_div_iff (by exact_mod_cast (reducedLap_det_pos paths).ne')).2
  simpa [i, A, mul_comm] using h.symm

/-- Every resistance has the precise reduced denominator obtained by taking
the gcd of its grounded Laplacian determinant and its two-terminal minor. -/
theorem resistance_den_by_minors {n : ℕ} {r : ℚ} (hr : IsResistance n r) :
    ∃ (E : Resistors n) (s t : Vertex n) (sint : IsInterior E t s),
      s ≠ t ∧ (∀ e, OnTerminalPath E s t e) ∧ 0 < (reducedLap E t).det ∧
      r = Rat.divInt (twoTerminalMinor E t ⟨s,sint⟩) (reducedLap E t).det ∧
      r.den = (reducedLap E t).det.natAbs /
        (reducedLap E t).det.gcd (twoTerminalMinor E t ⟨s,sint⟩) := by
  obtain ⟨E, s, t, hst, paths, u, hr, hK⟩ := hr
  change ∀ v, current E u v = _ at hK
  have hs : IsInterior E t s := terminal_isInterior hst (by simpa using hK s)
  have hratio := hr.trans (voltage_eq_minor_ratio paths hs u hK)
  refine ⟨E, s, t, hs, hst, paths, reducedLap_det_pos paths, hratio, ?_⟩
  rw [hratio, Rat.den_divInt, if_neg (reducedLap_det_pos paths).ne']

end OMA.S_oeis_a340708

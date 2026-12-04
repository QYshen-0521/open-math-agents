import OMAStatements.S_oeis_a340708

namespace OMA.S_oeis_a340708

open Matrix

/-- Vertices incident with a resistor, other than the grounded terminal. -/
def IsInterior {n : ℕ} (E : Resistors n) (t v : Vertex n) : Prop :=
  v ≠ t ∧ ∃ e, v = (E e).1 ∨ v = (E e).2

instance {n : ℕ} (E : Resistors n) (t v : Vertex n) : Decidable (IsInterior E t v) := by
  unfold IsInterior
  infer_instance

abbrev Interior {n : ℕ} (E : Resistors n) (t : Vertex n) :=
  {v : Vertex n // IsInterior E t v}

/-- Oriented incidence, with orientation chosen merely by the edge-list order. -/
def incidence (R : Type*) [Ring R] {n : ℕ} (E : Resistors n) : Matrix (Fin n) (Vertex n) R :=
  fun e v => (if (E e).1 = v then 1 else 0) - (if (E e).2 = v then 1 else 0)

def reducedInc (R : Type*) [Ring R] {n : ℕ} (E : Resistors n) (t : Vertex n) :
    Matrix (Fin n) (Interior E t) R :=
  (incidence R E).submatrix id Subtype.val

/-- Integer grounded graph Laplacian on the vertices that occur in the edge list. -/
def reducedLap {n : ℕ} (E : Resistors n) (t : Vertex n) :
    Matrix (Interior E t) (Interior E t) ℤ :=
  (reducedInc ℤ E t)ᵀ * reducedInc ℤ E t

theorem reducedLap_is_submatrix {n : ℕ} (E : Resistors n) (t : Vertex n) :
    reducedLap E t = ((incidence ℤ E)ᵀ * incidence ℤ E).submatrix Subtype.val Subtype.val := by
  rfl

/-- Potentials on the reduced vertex set are zero-extended past the grounded
terminal and the unused ambient vertices. -/
def zeroExtend {R : Type*} [Zero R] {n : ℕ} {E : Resistors n} {t : Vertex n}
    (x : Interior E t → R) (v : Vertex n) : R :=
  if h : IsInterior E t v then x ⟨v, h⟩ else 0

theorem incidence_gives_drop {R : Type*} [CommRing R] {n : ℕ} (E : Resistors n) (t : Vertex n)
    (x : Interior E t → R) (e : Fin n) :
    (reducedInc R E t *ᵥ x) e = zeroExtend x (E e).1 - zeroExtend x (E e).2 := by
  have select (v : Vertex n) :
      (∑ i : Interior E t, (if v = i.val then (1 : R) else 0) * x i) = zeroExtend x v := by
    by_cases hv : IsInterior E t v
    · have heq (i : Interior E t) : v = i.val ↔ (⟨v,hv⟩ : Interior E t) = i :=
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simp [heq, ite_mul, zeroExtend, hv]
    · have hne (i : Interior E t) : v ≠ i.val := fun h => hv (h ▸ i.property)
      simp [hne, zeroExtend, hv]
  simp only [Matrix.mulVec, dotProduct, reducedInc, Matrix.submatrix_apply, id_eq, incidence, sub_mul,
    Finset.sum_sub_distrib, select]

/-- Equal values at the ends of every edge propagate along the supplied
simple terminal paths to both ends of every resistor. -/
theorem eq_ground_along_paths {R : Type*} {n : ℕ} {E : Resistors n} {s t : Vertex n}
    (paths : ∀ e, OnTerminalPath E s t e) (u : Vertex n → R)
    (hu : ∀ e, u (E e).1 = u (E e).2) (e : Fin n) :
    u (E e).1 = u t ∧ u (E e).2 = u t := by
  obtain ⟨l, v, p, _, ht, _, hsteps, j, rfl⟩ := paths e
  have hstep (i : Fin l) : u (v i.castSucc) = u (v i.succ) := by
    rcases hsteps i with h | h
    · simpa [h] using hu (p i)
    · simpa [h] using (hu (p i)).symm
  have hc (i : Fin (l + 1)) : u (v i) = u (v 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hstep i).symm.trans ih
  have hconst (i : Fin (l + 1)) : u (v i) = u t := (hc i).trans (by simpa [ht] using (hc (Fin.last l)).symm)
  rcases hsteps j with h | h <;> simp [h, hconst]

theorem reducedInc_injective {R : Type*} [CommRing R] {n : ℕ}
    {E : Resistors n} {s t : Vertex n} (paths : ∀ e, OnTerminalPath E s t e) :
    Function.Injective (reducedInc R E t).mulVec := by
  intro x y hxy
  let u (v : Vertex n) := zeroExtend x v - zeroExtend y v
  have hground : u t = 0 := by simp [u, zeroExtend, IsInterior]
  have heq (e : Fin n) : u (E e).1 = u (E e).2 := by
    have he := congrFun hxy e
    rw [incidence_gives_drop, incidence_gives_drop] at he
    dsimp [u]
    linear_combination he
  funext i
  obtain ⟨e, hi | hi⟩ := i.2.2
  · have h := (eq_ground_along_paths paths u heq e).1
    rw [← hi, hground] at h
    exact sub_eq_zero.mp (by simpa [u, zeroExtend, i.2] using h)
  · have h := (eq_ground_along_paths paths u heq e).2
    rw [← hi, hground] at h
    exact sub_eq_zero.mp (by simpa [u, zeroExtend, i.2] using h)

theorem map_reducedInc {R : Type*} [CommRing R] {n : ℕ} (E : Resistors n) (t : Vertex n) :
    (reducedInc ℤ E t).map (Int.castRingHom R) = reducedInc R E t := by
  ext e i
  change ((Int.castRingHom R) ((if (E e).1 = i.val then 1 else 0) -
    (if (E e).2 = i.val then 1 else 0))) = _
  by_cases h₁ : (E e).1 = i.val <;> by_cases h₂ : (E e).2 = i.val <;>
    simp [reducedInc, incidence, h₁, h₂]

theorem map_reducedLap {R : Type*} [CommRing R] {n : ℕ} (E : Resistors n) (t : Vertex n) :
    (reducedLap E t).map (Int.castRingHom R) = (reducedInc R E t)ᵀ * reducedInc R E t := by
  rw [reducedLap, Matrix.map_mul]
  change ((reducedInc ℤ E t).map (Int.castRingHom R))ᵀ *
    (reducedInc ℤ E t).map (Int.castRingHom R) = _
  rw [map_reducedInc]

/-- All diagonal ground cofactors for a terminal-path network are positive. -/
theorem reducedLap_det_pos {n : ℕ} {E : Resistors n} {s t : Vertex n}
    (paths : ∀ e, OnTerminalPath E s t e) : 0 < (reducedLap E t).det := by
  have h := (Matrix.PosDef.conjTranspose_mul_self (reducedInc ℝ E t)
    (reducedInc_injective paths)).det_pos
  have h' : 0 < (Int.castRingHom ℝ) (reducedLap E t).det := by
    rw [RingHom.map_det]
    change 0 < ((reducedLap E t).map (Int.castRingHom ℝ)).det
    rw [map_reducedLap]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  change 0 < ((reducedLap E t).det : ℝ) at h'
  exact_mod_cast h'

end OMA.S_oeis_a340708

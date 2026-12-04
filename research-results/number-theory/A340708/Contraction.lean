import TreeMinor

namespace OMA.S_oeis_a340708.Tree

open Matrix

variable {V : Type*} [DecidableEq V]

/-- Contract the vertex `x` onto the distinct vertex `t`. -/
def collapse {x t : V} (h : x ≠ t) (v : V) : {w : V // w ≠ x} :=
  if hv : v = x then ⟨t,h.symm⟩ else ⟨v,hv⟩

def contract {x t : V} (h : x ≠ t) (E : List (V × V)) :
    List ({w : V // w ≠ x} × {w : V // w ≠ x}) :=
  E.map (fun e => (collapse h e.1, collapse h e.2))

@[simp] theorem length_contract {x t : V} (h : x ≠ t) (E : List (V × V)) :
    (contract h E).length = E.length := by simp [contract]

private theorem collapse_eq_interior {x t : V} {h : x ≠ t} {a : V} {y : {w : V // w ≠ x}}
    (hy : y.val ≠ t) : collapse h a = y ↔ a = y.val := by
  by_cases ha : a = x
  · subst a
    simp [collapse, Subtype.ext_iff, Ne.symm hy, Ne.symm y.property]
  · simp [collapse, ha, Subtype.ext_iff]

private theorem lap_contract_at {x t : V} (h : x ≠ t) (E : List (V × V))
    (i j : {w : V // w ≠ x}) (hi : i.val ≠ t) (hj : j.val ≠ t) :
    lap (contract h E) i j = lap E i.val j.val := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change rowVec (collapse h e.1,collapse h e.2) i * rowVec (collapse h e.1,collapse h e.2) j +
      lap (contract h E) i j = _
    simp [ih, lap, edgeMatrix, rowVec, collapse_eq_interior hi, collapse_eq_interior hj]

private def swapDeleted {x t : V} (h : x ≠ t) :
    {a : {v : V // v ≠ t} // a ≠ ⟨x,h⟩} ≃
    {b : {v : V // v ≠ x} // b ≠ ⟨t,h.symm⟩} where
  toFun a := ⟨⟨a.val.val, fun hx => a.property (Subtype.ext hx)⟩,
    fun ht => a.val.property (congrArg Subtype.val ht)⟩
  invFun b := ⟨⟨b.val.val, fun ht => b.property (Subtype.ext ht)⟩,
    fun hx => b.val.property (congrArg Subtype.val hx)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype V]

private theorem contraction_minor {x t : V} (h : x ≠ t) (E : List (V × V)) :
    cofactor (contract h E) ⟨t,h.symm⟩ =
      (((lap E).submatrix (fun j : {v : V // v ≠ t} => j.val) Subtype.val).submatrix
        (fun j : {j : {v : V // v ≠ t} // j ≠ ⟨x,h⟩} => j.val) Subtype.val).det := by
  unfold cofactor
  rw [← Matrix.det_submatrix_equiv_self (swapDeleted h)]
  congr 1
  ext i j
  exact lap_contract_at h E _ _ i.val.property j.val.property

/-- Deletion–contraction for the grounded Laplacian determinant. This
identity holds for disconnected graphs as well, with their zero cofactors. -/
theorem deletion_contraction {x t : V} (h : x ≠ t) (E : List (V × V)) (q : V) :
    cofactor ((x,t)::E) q = cofactor E t + cofactor (contract h E) ⟨t,h.symm⟩ := by
  rw [cofactor_ground_independent _ q t, contraction_minor]
  let i : {v : V // v ≠ t} := ⟨x,h⟩
  let A : Matrix {v : V // v ≠ t} {v : V // v ≠ t} ℤ := (lap E).submatrix Subtype.val Subtype.val
  have char (j : {v : V // v ≠ t}) : rowVec (x,t) j.val = if i = j then 1 else 0 := by
    have hx : x = j.val ↔ i = j := ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩
    simp [rowVec, hx, Ne.symm j.property]
  have hmat : (lap ((x,t)::E)).submatrix (fun j : {v : V // v ≠ t} => j.val) Subtype.val =
      A.updateRow i (A i + Pi.single i 1) := by
    ext j k
    change rowVec (x,t) j.val * rowVec (x,t) k.val + A j k = _
    rw [char, char]
    by_cases hj : i = j
    · subst j
      simp [Pi.single_apply, eq_comm, add_comm]
    · simp [hj, Matrix.updateRow_ne (Ne.symm hj)]
  change ((lap ((x,t)::E)).submatrix (fun j : {v : V // v ≠ t} => j.val) Subtype.val).det =
    A.det + _
  rw [hmat, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, ← Matrix.adjugate_apply,
    adjugate_diagonal_minor]

/-- A non-ground isolated vertex gives a zero row in the grounded Laplacian. -/
theorem isolated_cofactor {x t : V} (h : x ≠ t) (E : List (V × V))
    (isolated : ∀ e ∈ E, e.1 ≠ x ∧ e.2 ≠ x) : cofactor E t = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (⟨x,h⟩ : {v : V // v ≠ t})
  intro j
  change lap E x j.val = 0
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨hl,hr⟩ := isolated e (by simp)
    have ht (f) (hf : f ∈ E) := isolated f (List.mem_cons_of_mem _ hf)
    simp [lap, edgeMatrix, rowVec, hl, hr, ih ht]

/-- Removing a leaf by contracting its one incident edge leaves the cofactor unchanged. -/
theorem leaf_contraction {x t : V} (h : x ≠ t) (E : List (V × V)) (q : V)
    (isolated : ∀ e ∈ E, e.1 ≠ x ∧ e.2 ≠ x) :
    cofactor ((x,t)::E) q = cofactor (contract h E) ⟨t,h.symm⟩ := by
  rw [deletion_contraction h E q, isolated_cofactor h E isolated, zero_add]

/-- Parallel edges give one branch with one fewer edge and another with
two fewer edges. The parallel edge left over after contraction is a loop. -/
theorem parallel_recurrence {x t : V} (h : x ≠ t) (E : List (V × V)) (q : V) :
    cofactor ((x,t)::(x,t)::E) q =
      cofactor ((x,t)::E) t + cofactor (contract h E) ⟨t,h.symm⟩ := by
  rw [deletion_contraction h]
  congr 1
  change cofactor ((collapse h x, collapse h t) :: contract h E) _ = _
  have hx : collapse h x = (⟨t,h.symm⟩ : {v : V // v ≠ x}) := by simp [collapse]
  have ht : collapse h t = (⟨t,h.symm⟩ : {v : V // v ≠ x}) := by simp [collapse, h.symm]
  simp [cofactor, hx, ht]

/-- A degree-two vertex gives branches with one and two fewer edges.
The remaining edge becomes a leaf in the deletion branch. -/
theorem degree_two_recurrence {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (E : List (V × V)) (q : V) (isolated : ∀ e ∈ E, e.1 ≠ x ∧ e.2 ≠ x) :
    cofactor ((x,y)::(x,z)::E) q =
      cofactor (contract hxz E) ⟨z,hxz.symm⟩ +
      cofactor (contract hxy ((x,z)::E)) ⟨y,hxy.symm⟩ := by
  rw [deletion_contraction hxy, leaf_contraction hxz E y isolated]

end OMA.S_oeis_a340708.Tree

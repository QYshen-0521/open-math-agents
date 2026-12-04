import Contraction
import Cuts
import Peeling

namespace OMA.S_oeis_a340708.Tree

/-- A uniform cofactor bound for all finite multigraphs with exactly `m`
edges, including loops, parallel edges, and disconnected graphs. -/
def UpperAt (m : ℕ) (b : ℤ) : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] (E : List (V × V)), E.length = m →
    ∀ q : V, cofactor E q ≤ b

/-- Exactly the loopless, connected, simple graphs of minimum degree three
that must be included in the remaining canonical graph enumeration. -/
def SimpleCore {V : Type} [DecidableEq V] [Fintype V] (E : List (V × V)) : Prop :=
  Loopless E ∧ ¬ HasParallel E ∧ ¬ Disconnected E ∧ ∀ x, 3 ≤ (neighbors x E).length

def CoreUpperAt (m : ℕ) (b : ℤ) : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] (E : List (V × V)), E.length = m →
    SimpleCore E → ∀ q : V, cofactor E q ≤ b

private theorem exists_other_vertex {V : Type} [DecidableEq V] (E : List (V × V))
    (hl : Loopless E) (h : 0 < E.length) (x : V) : ∃ y : V, x ≠ y := by
  cases E with
  | nil => simp at h
  | cons p E =>
    by_cases h : x = p.1
    · exact ⟨p.2, h ▸ hl p (by simp)⟩
    · exact ⟨p.1,h⟩

private theorem cofactor_congr {V : Type} [DecidableEq V] [Fintype V]
    {E F : List (V × V)} (h : lap E = lap F) (q : V) : cofactor E q = cofactor F q := by
  simp [cofactor,h]

theorem low_degree_bound {m : ℕ} {A B : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : UpperAt (m+1) A) (h₀ : UpperAt m B)
    {V : Type} [DecidableEq V] [Fintype V] (E : List (V × V)) (hm : E.length = m+2)
    (hl : Loopless E) (x q : V) (hd : (neighbors x E).length ≤ 2) :
    cofactor E q ≤ A+B := by
  have allNe := neighbors_ne_self (x := x) E hl
  have notInc := outside_avoids x E
  obtain ⟨hmat,hlen⟩ := split_incident x E
  rw [cofactor_congr hmat]
  generalize hN : neighbors x E = L at hd hlen allNe ⊢
  cases L with
  | nil =>
    obtain ⟨z,hxz⟩ := exists_other_vertex E hl (by omega) x
    change cofactor (outside x E) q ≤ _
    rw [cofactor_ground_independent _ q z, isolated_cofactor hxz _ notInc]
    omega
  | cons y L =>
    have hxy : x ≠ y := allNe y (by simp)
    cases L with
    | nil =>
      change cofactor ((x,y)::outside x E) q ≤ _
      rw [leaf_contraction hxy _ q notInc]
      have lF : (outside x E).length = m+1 := by simp at hlen; omega
      exact (h₁ _ (by simp [lF]) _).trans (by omega)
    | cons z L =>
      have hxz : x ≠ z := allNe z (by simp)
      cases L with
      | nil =>
        change cofactor ((x,y)::(x,z)::outside x E) q ≤ _
        rw [degree_two_recurrence hxy hxz _ q notInc]
        have lF : (outside x E).length = m := by simp at hlen; omega
        have hdel := h₀ (contract hxz (outside x E)) (by simp [lF]) ⟨z,hxz.symm⟩
        have hcon := h₁ (contract hxy ((x,z)::outside x E)) (by simp [lF]) ⟨y,hxy.symm⟩
        omega
      | cons w L =>
        simp at hd

/-- Every graph above the deletion–contraction threshold is already a
connected simple graph of minimum degree at least three. -/
theorem le_or_simpleCore {m : ℕ} {A B : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : UpperAt (m+1) A) (h₀ : UpperAt m B)
    {V : Type} [DecidableEq V] [Fintype V] (E : List (V × V)) (hm : E.length = m+2) (q : V) :
    cofactor E q ≤ A+B ∨ SimpleCore E := by
  by_cases hl : Loopless E
  · by_cases hd : Disconnected E
    · left
      rw [disconnected_cofactor_zero E hd q]
      omega
    by_cases hp : HasParallel E
    · left
      obtain ⟨x,y,F,hxy,hperm⟩ := hp
      have prep : cofactor E q = cofactor ((x,y)::(x,y)::F) q := by
        rcases hperm with hp | hp
        · exact cofactor_congr (lap_perm hp) q
        · apply cofactor_congr
          rw [lap_perm hp]
          change edgeMatrix (x,y) + lap ((y,x)::F) = edgeMatrix (x,y) + lap ((x,y)::F)
          rw [lap_reverse_cons y x]
      rw [prep, parallel_recurrence hxy F q]
      have hlen : F.length = m := by
        rcases hperm with hp | hp <;> have hh := hp.length_eq <;> simp at hh <;> omega
      have hh1 := h₁ ((x,y)::F) (by simp [hlen]) y
      have hh0 := h₀ (contract hxy F) (by simp [hlen]) ⟨y,hxy.symm⟩
      exact add_le_add hh1 hh0
    by_cases hmin : ∀ x, 3 ≤ (neighbors x E).length
    · exact Or.inr ⟨hl,hp,hd,hmin⟩
    push Not at hmin
    obtain ⟨x,hx⟩ := hmin
    exact Or.inl (low_degree_bound hA hB h₁ h₀ E hm hl x q (by omega))
  · left
    unfold Loopless at hl
    push Not at hl
    obtain ⟨⟨x,y⟩,he,hxy⟩ := hl
    change x = y at hxy
    subst y
    let F := E.erase (x,x)
    have hp : E.Perm ((x,x)::F) := List.perm_cons_erase he
    have hlen : F.length = m+1 := by
      have h := hp.length_eq
      simp at h
      omega
    have heq : cofactor E q = cofactor F q := cofactor_congr ((lap_perm hp).trans (lap_loop_cons x F)) q
    rw [heq]
    exact (h₁ F hlen q).trans (by omega)

/-- For `m+2` edges, no nonsimple or low-degree graph can exceed
`U(m+1)+U(m)`. Only the connected simple core needs enumeration. -/
theorem upper_step {m : ℕ} {A B S : ℤ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : UpperAt (m+1) A) (h₀ : UpperAt m B) (hcore : CoreUpperAt (m+2) S) :
    UpperAt (m+2) (max S (A+B)) := by
  intro V _ _ E hm q
  rcases le_or_simpleCore hA hB h₁ h₀ E hm q with h | h
  · exact h.trans (le_max_right _ _)
  · exact (hcore E hm h q).trans (le_max_left _ _)

end OMA.S_oeis_a340708.Tree

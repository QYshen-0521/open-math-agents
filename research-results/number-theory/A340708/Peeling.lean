import TreeMinor

namespace OMA.S_oeis_a340708.Tree

variable {V : Type*} [DecidableEq V]

/-- Each occurrence of an edge incident with `x` contributes the other
endpoint once. For loopless lists this is the usual multigraph degree. -/
def neighbors (x : V) : List (V × V) → List V
  | [] => []
  | (a,b)::E => if a = x then b :: neighbors x E else if b = x then a :: neighbors x E else neighbors x E

def outside (x : V) : List (V × V) → List (V × V)
  | [] => []
  | (a,b)::E => if a = x ∨ b = x then outside x E else (a,b) :: outside x E

def Loopless (E : List (V × V)) : Prop := ∀ e ∈ E, e.1 ≠ e.2

/-- Two distinct edge occurrences have the same unordered endpoints. -/
def HasParallel (E : List (V × V)) : Prop :=
  ∃ (x y : V) (tail : List (V × V)), x ≠ y ∧
    (E.Perm ((x,y)::(x,y)::tail) ∨ E.Perm ((x,y)::(y,x)::tail))

theorem lap_append (E F : List (V × V)) : lap (E ++ F) = lap E + lap F := by
  induction E with
  | nil => simp [lap]
  | cons e E ih => simp [lap, ih, add_assoc]

theorem split_incident (x : V) (E : List (V × V)) :
    lap E = lap ((neighbors x E).map (fun y => (x,y)) ++ outside x E) ∧
    E.length = (neighbors x E).length + (outside x E).length := by
  simp only [lap_append]
  induction E with
  | nil => simp [neighbors, outside, lap]
  | cons e E ih =>
    rcases e with ⟨a,b⟩
    by_cases ha : a = x
    · subst a
      simp [neighbors, outside, lap, ih.1, ih.2, add_assoc, Nat.succ_add]
    · by_cases hb : b = x
      · subst b
        have flip : edgeMatrix (a,x) = edgeMatrix (x,a) := by
          ext i j
          simp only [edgeMatrix,rowVec]
          ring
        simp [neighbors, outside, lap, ha, flip, ih.1, ih.2, add_assoc, Nat.succ_add]
      · simp [neighbors, outside, lap, ha, hb, ih.1, ih.2, add_left_comm, add_assoc]

theorem outside_avoids (x : V) (E : List (V × V)) : ∀ e ∈ outside x E, e.1 ≠ x ∧ e.2 ≠ x := by
  induction E with
  | nil => simp [outside]
  | cons p E ih =>
    obtain ⟨a,b⟩ := p
    by_cases h : a = x ∨ b = x
    · simpa [outside, h] using ih
    · simpa [outside, h, not_or.mp h] using ih

theorem neighbors_ne_self {x : V} (E : List (V × V)) (hl : Loopless E) :
    ∀ y ∈ neighbors x E, x ≠ y := by
  induction E with
  | nil => simp [neighbors]
  | cons p E ih =>
    obtain ⟨a,b⟩ := p
    have hab : a ≠ b := hl (a,b) (by simp)
    have ht : Loopless E := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    by_cases ha : a = x
    · subst a
      simpa [neighbors, hab] using ih ht
    · by_cases hb : b = x
      · subst b
        simpa [neighbors, ha, Ne.symm hab] using ih ht
      · simpa [neighbors, ha,hb] using ih ht

end OMA.S_oeis_a340708.Tree

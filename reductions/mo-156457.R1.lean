import OMAStatements.S_mo_156457
import Mathlib

/-!
# Eliminating the product inequalities

Each row (a,r,l) with 0 ≤ a, 0 ≤ r ≤ a*l is covered by three polynomial
parametrizations over nonnegative integers. In the strict case divide r
by a. If u is the remainder, w the quotient, then write a=1+u+v and
l=1+w+t, so r=(1+u+v)*w+u. The boundary and the a=0 cases are separate.

After this substitution the source is a finite disjunction of individual
quadratic equations in unrestricted natural unknowns. The only external
decision result left is the classical algorithm for a single quadratic
equation in positive integers, applied to each choice of row forms
(translate natural variables by one). See F. Grunewald and D. Segal,
"On the integer solutions of quadratic equations", J. reine angew. Math.
569 (2004), 13–45, https://ora.ox.ac.uk/objects/uuid:3b286f93c-7ace-4de8-9606-e3f65a93dfdd.
-/
namespace OMA.R_mo_156457_R1
open OMA.S_mo_156457

private abbrev Inputs := ℕ × ℕ × ℕ × ℕ
private abbrev Linear := ℤ × ℤ × ℤ × ℤ × ℤ
private abbrev Row := Linear × Linear × Linear × Linear

private def evalL (s : Linear) (x : Inputs) : ℤ :=
  s.1 + s.2.1*x.1 + s.2.2.1*x.2.1 + s.2.2.2.1*x.2.2.1 + s.2.2.2.2*x.2.2.2

private def values (s : Row) (x : Inputs) : ℤ × ℤ × ℤ :=
  let a := evalL s.1 x
  (a, a * evalL s.2.2.1 x + evalL s.2.2.2 x, evalL s.2.1 x)

private def forms : List Row :=
  let z : Linear := (0,0,0,0,0)
  let u : Linear := (0,1,0,0,0)
  let v : Linear := (0,0,1,0,0)
  let w : Linear := (0,0,0,1,0)
  [(z,(0,1,-1,0,0),z,z), ((1,1,0,0,0),v,v,z),
    ((1,1,1,0,0),(1,0,0,1,1),w,u)]

/-- A finite disjunction of individual quadratics. Choosing a row from the
finite list fixes all its integer coefficients. Both its first coordinate
and its last coordinate are affine. Only its middle coordinate is quadratic. -/
private def HasQuadraticRoot (input : Coefficients × List Row) : Prop :=
  let ((constant,kWeight,rWeights,lWeights,rows),allowed) := input
  ∃ (s : Fin rows.length → Row) (_ : ∀ i, s i ∈ allowed)
    (x : Fin rows.length → Inputs) (slack : ℕ),
    let v := fun i => values (s i) (x i)
    let a := fun i => (v i).1
    let r := fun i => (v i).2.1
    let l := fun i => (v i).2.2
    decode constant + decode kWeight * ((List.ofFn a).sum + slack) +
      dot rWeights r + dot lWeights l =
        (List.ofFn (fun i : Fin rows.length =>
          a i * (decode (rows.get i).1 + dot (rows.get i).2 l))).sum

/-- The single-quadratic decision theorem, restricted to an explicitly coded
finite family of sums of products of affine forms, with no side inequalities. -/
def H1 : Prop := ComputablePred HasQuadraticRoot

/-- The boundary, zero row and strict interior give unrestricted
parametrizations. The quotient-remainder parametrization uses four naturals. -/
def H2 : Prop := ∀ a r l : ℤ, (0 ≤ a ∧ 0 ≤ r ∧ r ≤ a*l) ↔
    (∃ u v : ℕ, a=0 ∧ r=0 ∧ l=(u:ℤ)-v) ∨
    (∃ u v : ℕ, a=1+(u:ℤ) ∧ r=(1+(u:ℤ))*v ∧ l=v) ∨
    (∃ u v w t : ℕ, a=1+(u:ℤ)+v ∧ r=(1+(u:ℤ)+v)*w+u ∧ l=1+(w:ℤ)+t)

theorem local_iff (h : H2) (a r l : ℤ) :
    (0 ≤ a ∧ 0 ≤ r ∧ r ≤ a*l) ↔ ∃ s ∈ forms, ∃ x, values s x = (a,r,l) := by
  rw [h]
  constructor
  · rintro (⟨u,v,rfl,rfl,rfl⟩|⟨u,v,rfl,rfl,rfl⟩|⟨u,v,w,t,rfl,rfl,rfl⟩)
    · refine ⟨_,List.mem_cons_self, (u,v,0,0),?_⟩
      simp [values,evalL]; ring
    · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,(u,v,0,0),?_⟩
      simp [values,evalL]
    · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),(u,v,w,t),?_⟩
      simp [values,evalL]
  · rintro ⟨s,hs,⟨u,v,w,t⟩,eq⟩
    simp only [forms,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · left
      exact ⟨u,v,by simpa [values,evalL,sub_eq_add_neg] using congrArg Prod.fst eq.symm,
        by simpa [values,evalL] using congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) eq.symm,
        by simpa [values,evalL,sub_eq_add_neg] using congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) eq.symm⟩
    · right; left
      exact ⟨u,v,by simpa [values,evalL] using congrArg Prod.fst eq.symm,
        by simpa [values,evalL] using congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) eq.symm,
        by simpa [values,evalL] using congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) eq.symm⟩
    · right; right
      exact ⟨u,v,w,t,by simpa [values,evalL] using congrArg Prod.fst eq.symm,
        by simpa [values,evalL] using congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) eq.symm,
        by simpa [values,evalL] using congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) eq.symm⟩

theorem normal_form (h : H2) (input : Coefficients) :
    Feasible input ↔ HasQuadraticRoot (input,forms) := by
  rcases input with ⟨constant,kW,rW,lW,rows⟩
  constructor
  · rintro ⟨a,r,l,k,le,good,eq⟩
    have ex (i : Fin rows.length) := (local_iff h _ _ _).mp (good i)
    choose s hs x hx using ex
    refine ⟨s,hs,x,(k-(List.ofFn a).sum).toNat,?_⟩
    simp only [hx,Int.toNat_of_nonneg (sub_nonneg.mpr le)]
    simpa only [add_sub_cancel] using eq
  · rintro ⟨s,hs,x,d,eq⟩
    let v := fun i => values (s i) (x i)
    let a := fun i => (v i).1
    let r := fun i => (v i).2.1
    let l := fun i => (v i).2.2
    refine ⟨a,r,l,(List.ofFn a).sum+d,by omega,?_,eq⟩
    intro i
    exact (local_iff h _ _ _).mpr ⟨s i,hs i,x i,rfl⟩


section PolynomialCertificate
open MvPolynomial

private abbrev Vars (n : ℕ) := (Fin n × Fin 4) ⊕ Unit
private abbrev Poly (n : ℕ) := MvPolynomial (Vars n) ℤ

private noncomputable def linearP {n : ℕ} (s : Linear) (i : Fin n) : Poly n :=
  C s.1 + C s.2.1 * X (.inl (i,0)) + C s.2.2.1 * X (.inl (i,1)) +
    C s.2.2.2.1 * X (.inl (i,2)) + C s.2.2.2.2 * X (.inl (i,3))

private noncomputable def dotP {n : ℕ} (ws : List SignedCoefficient)
    (v : Fin n → Poly n) : Poly n :=
  (List.zipWith (fun c p => C (decode c)*p) ws (List.ofFn v)).sum

private noncomputable def equation (c k : SignedCoefficient) (rW lW : List SignedCoefficient)
    (rows : List (SignedCoefficient × List SignedCoefficient))
    (s : Fin rows.length → Row) : Poly rows.length :=
  let a := fun i => linearP (s i).1 i
  let l := fun i => linearP (s i).2.1 i
  let r := fun i => a i * linearP (s i).2.2.1 i + linearP (s i).2.2.2 i
  C (decode c) + C (decode k) * ((∑ i, a i) + X (.inr ())) +
    dotP rW r + dotP lW l -
    ∑ i, a i * (C (decode (rows.get i).1) + dotP (rows.get i).2 l)

private theorem deg_add {σ : Type} {a b : MvPolynomial σ ℤ} {j : ℕ}
    (ha : a.totalDegree ≤ j) (hb : b.totalDegree ≤ j) : (a+b).totalDegree ≤ j :=
  (totalDegree_add _ _).trans (max_le ha hb)

private theorem deg_scaled {σ : Type} (c : ℤ) (p : MvPolynomial σ ℤ) :
    (C c*p).totalDegree ≤ p.totalDegree := by
  simpa only [totalDegree_C,zero_add] using totalDegree_mul (C c) p

private theorem linear_degree {n : ℕ} (s : Linear) (i : Fin n) :
    (linearP s i).totalDegree ≤ 1 := by
  have ct : (C (σ:=Vars n) s.1).totalDegree ≤ 1 := by rw [totalDegree_C]; decide
  have term (c : ℤ) (j : Fin 4) : ((C c : Poly n)*(X (Sum.inl (i,j) : Vars n) : Poly n)).totalDegree ≤ 1 :=
    (deg_scaled _ _).trans (le_of_eq (totalDegree_X _))
  exact deg_add (deg_add (deg_add (deg_add ct (term s.2.1 0)) (term s.2.2.1 1))
    (term s.2.2.2.1 2)) (term s.2.2.2.2 3)

private theorem dot_degree {n : ℕ} (ws : List SignedCoefficient) (v : Fin n → Poly n) {j : ℕ}
    (h : ∀ i, (v i).totalDegree ≤ j) : (dotP ws v).totalDegree ≤ j := by
  have aux (cs : List SignedCoefficient) (ps : List (Poly n)) (deg : ∀ p ∈ ps, p.totalDegree ≤ j) :
      ((List.zipWith (fun c p => C (decode c)*p) cs ps).sum).totalDegree ≤ j := by
    induction cs generalizing ps with
    | nil => simp
    | cons c cs ih =>
      cases ps with
      | nil => simp
      | cons p ps =>
        simp only [List.zipWith_cons_cons,List.sum_cons]
        apply deg_add ((deg_scaled _ _).trans (deg p List.mem_cons_self))
        exact ih ps (fun q mem => deg q (List.mem_cons_of_mem _ mem))
  apply aux
  intro p mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact h i

private theorem deg_sum {n j : ℕ} {v : Fin n → Poly n} (h : ∀ i, (v i).totalDegree ≤ j) :
    (∑ i, v i).totalDegree ≤ j :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le (fun i _ => h i))

/-- The explicitly constructed polynomial for every branch has degree at most two. -/
theorem equation_degree (c k : SignedCoefficient) (rW lW : List SignedCoefficient)
    (rows : List (SignedCoefficient × List SignedCoefficient)) (s : Fin rows.length → Row) :
    (equation c k rW lW rows s).totalDegree ≤ 2 := by
  unfold equation
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply deg_add
    · apply deg_add
      · apply deg_add (by rw [totalDegree_C]; decide)
        apply (deg_scaled _ _).trans
        apply deg_add ((deg_sum (fun i => linear_degree _ i)).trans (by decide)) (by simp)
      · apply dot_degree
        intro i
        apply deg_add _ ((linear_degree _ _).trans (by decide))
        exact (totalDegree_mul _ _).trans (Nat.add_le_add (linear_degree _ _) (linear_degree _ _))
    · exact (dot_degree _ _ (fun i => linear_degree _ i)).trans (by decide)
  · apply deg_sum
    intro i
    apply (totalDegree_mul _ _).trans (show _ + _ ≤ 1+1 from Nat.add_le_add (linear_degree _ _) ?_)
    exact deg_add (by rw [totalDegree_C]; decide) (dot_degree _ _ (fun j => linear_degree _ j))

private def inputsAt {n : ℕ} (z : Vars n → ℕ) (i : Fin n) : Inputs :=
  (z (.inl (i,0)),z (.inl (i,1)),z (.inl (i,2)),z (.inl (i,3)))

private theorem linear_eval {n : ℕ} (z : Vars n → ℕ) (s : Linear) (i : Fin n) :
    eval (fun v => (z v : ℤ)) (linearP s i) = evalL s (inputsAt z i) := by
  simp [linearP,evalL,inputsAt]

private theorem dot_eval {n : ℕ} (z : Vars n → ℕ) (ws : List SignedCoefficient) (v : Fin n → Poly n) :
    eval (fun v => (z v : ℤ)) (dotP ws v) =
      dot ws (fun i => eval (fun v => (z v : ℤ)) (v i)) := by
  unfold dotP dot
  rw [map_list_sum,List.map_zipWith]
  have e : List.ofFn (fun i => eval (fun v => (z v : ℤ)) (v i)) =
      (List.ofFn v).map (eval (fun v => (z v : ℤ))) := List.map_ofFn.symm
  rw [e,List.zipWith_map_right]
  simp only [map_mul,eval_C]

private def assign {n : ℕ} (xs : Fin n → Inputs) (d : ℕ) : Vars n → ℕ
  | .inl (i,j) => ![(xs i).1,(xs i).2.1,(xs i).2.2.1,(xs i).2.2.2] j
  | .inr _ => d

private theorem at_assign {n : ℕ} (xs : Fin n → Inputs) (d : ℕ) (i : Fin n) :
    inputsAt (assign xs d) i = xs i := rfl

/-- Each solution of a branch is exactly a root of its polynomial, with four
natural coordinates per row and one additional coordinate for the slack. -/
theorem standard_quadratics (input : Coefficients) (allowed : List Row) :
    HasQuadraticRoot (input,allowed) ↔
    let (c,k,rW,lW,rows) := input
    ∃ s : Fin rows.length → Row, (∀ i, s i ∈ allowed) ∧
      ∃ z : Vars rows.length → ℕ, eval (fun j => (z j : ℤ)) (equation c k rW lW rows s) = 0 := by
  rcases input with ⟨c,k,rW,lW,rows⟩
  dsimp only [HasQuadraticRoot]
  constructor
  · rintro ⟨s,hs,x,d,h⟩
    refine ⟨s,hs,assign x d,?_⟩
    simp only [equation,map_sub,map_add,map_mul,eval_C,eval_X,map_sum,dot_eval,linear_eval,
      at_assign,sub_eq_zero]
    simpa only [values,List.sum_ofFn,assign] using h
  · rintro ⟨s,hs,z,h⟩
    refine ⟨s,hs,inputsAt z,z (.inr ()),?_⟩
    simp only [equation,map_sub,map_add,map_mul,eval_C,eval_X,map_sum,dot_eval,linear_eval,
      sub_eq_zero] at h
    simpa only [values,List.sum_ofFn] using h

end PolynomialCertificate

theorem main : H1 → H2 → type_of% @OMA.S_mo_156457.main := by
  rintro ⟨dec,comp⟩ h
  have m := comp.comp (Computable.id.pair (Computable.const forms))
  let inst (i : Coefficients) : Decidable (Feasible i) :=
    decidable_of_iff (HasQuadraticRoot (i,forms)) (normal_form h i).symm
  refine ⟨inst,m.of_eq ?_⟩
  intro i
  change @decide (HasQuadraticRoot (i,forms)) _ = @decide (Feasible i) _
  by_cases yes : Feasible i <;> simp [yes,(normal_form h i).symm]

end OMA.R_mo_156457_R1

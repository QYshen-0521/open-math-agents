import PairCofactor
import DegreeSearch

namespace OMA.S_oeis_a340708.Tree

open Canonical

set_option maxSynthPendingDepth 64
set_option synthInstance.maxSize 4096

/-- An actual Boolean bounded graph search, including both the degree
sequence loop and all partial-adjacency pruning. -/
def everyOrder (m : ℕ) (test : (v : ℕ) → Bits v → Bool) : Bool :=
  checkOn (Finset.Icc 4 (2*m/3)) (fun v => scan v m (test v))

theorem everyOrder_covers {m v : ℕ} {A : Bits v} (hlo : 4 ≤ v) (hhi : v ≤ 2*m/3)
    (h : CanonicalCore m A) (test : (v : ℕ) → Bits v → Bool) (check : everyOrder m test = true) :
    test v A = true := by
  have hh := (checkOn_iff _ _).mp check v (Finset.mem_Icc.mpr ⟨hlo,hhi⟩)
  exact scan_covers h.2.1 h.2.2.1 h.1 h.2.2.2.1 h.2.2.2.2.1 _ hh

def checkTreeBound (m : ℕ) (bound : ℤ) : Bool :=
  everyOrder m (fun _ A => decide (treeNumber A ≤ bound))

theorem coreUpper_of_scan {m : ℕ} {bound : ℤ} (h : checkTreeBound m bound = true) :
    CoreUpperAt m bound := by
  intro V _ _ E hlen hc q
  subst m
  obtain ⟨e,he⟩ := exists_canonical_core E hc
  obtain ⟨hlo,hhi⟩ := core_vertex_interval E hc q
  have test := everyOrder_covers hlo hhi he _ h
  have ht : treeNumber (bitsFor E e) ≤ bound := of_decide_eq_true test
  rw [treeNumber_eq _ he.2.1 he.2.2.1 (e.symm q),cofactorBits_bitsFor _ _ hc.1 hc.2.1,
    e.apply_symm_apply] at ht
  exact ht

/-- The gcd/pair calculation is needed only on the few graphs whose
grounded determinant exceeds the target. -/
def checkPairs {v : ℕ} (bound : ℕ) (A : Bits v) : Bool :=
  let T := treeNumber A
  if T.natAbs ≤ bound then true else
    decide (∀ s t : Fin v, (hs : s ≠ t) → (Rat.divInt (pairNumber A s t hs) T).den ≤ bound)

def checkDenBound (m bound : ℕ) : Bool := everyOrder m (fun _ A => checkPairs bound A)

theorem greatest_of_denom_scan {m bound : ℕ} (hmem : bound ∈ Denominators (m+2))
    (ha : UpperAt (m+1) (uniformTable (m+1))) (hb : UpperAt m (uniformTable m))
    (hthresh : uniformTable (m+1) + uniformTable m ≤ (bound : ℤ))
    (checked : checkDenBound (m+2) bound = true) : IsGreatest (Denominators (m+2)) bound := by
  refine ⟨hmem, ?_⟩
  rintro z ⟨r, hr, rfl⟩
  obtain ⟨E,s,t,sint,hst,paths,hpos,hratio,_⟩ := resistance_den_by_minors hr
  let S : UsedVertex E := ⟨s,sint.2⟩
  let T : UsedVertex E := ⟨t,sink_used paths⟩
  have easy (htree : (reducedLap E t).det.natAbs ≤ bound) : r.den ≤ bound := by
    rw [hratio,Rat.den_divInt,if_neg hpos.ne']
    exact (Nat.div_le_self _ _).trans htree
  by_cases within : (reducedLap E t).det.natAbs ≤ bound
  · exact easy within
  obtain hsmall | hc := le_or_simpleCore (uniformTable_nonneg _) (uniformTable_nonneg _)
    ha hb (usedList E) (usedList_length E) T
  · have hx : (reducedLap E t).det ≤ (bound : ℤ) := by simpa [cofactor_usedList,T] using hsmall.trans hthresh
    exact easy (by omega)
  obtain ⟨e,hcanon⟩ := exists_canonical_core (usedList E) hc
  rw [usedList_length] at hcanon
  obtain ⟨hlo,hhi⟩ := core_vertex_interval (usedList E) hc T
  rw [usedList_length] at hhi
  have hpass := everyOrder_covers hlo hhi hcanon _ checked
  let A := bitsFor (usedList E) e
  have htree : treeNumber A = (reducedLap E t).det := by
    rw [treeNumber_eq _ hcanon.2.1 hcanon.2.2.1 (e.symm T),cofactorBits_bitsFor _ _ hc.1 hc.2.1,
      e.apply_symm_apply,cofactor_usedList]
  have hpairs : ∀ i j, (hne : i ≠ j) →
      (Rat.divInt (pairNumber A i j hne) (treeNumber A)).den ≤ bound := by
    change checkPairs bound A = true at hpass
    unfold checkPairs at hpass
    simp only [show ¬(treeNumber A).natAbs ≤ bound by rwa [htree],if_false,decide_eq_true_eq] at hpass
    exact hpass
  have hn : S.val ≠ T.val := hst
  have hd := hpairs (e.symm S) (e.symm T) (e.symm.injective.ne (fun hh => hn (congrArg Subtype.val hh)))
  rw [htree,show pairNumber A (e.symm S) (e.symm T) _ = twoTerminalMinor E t ⟨s,sint⟩ from
    pairNumber_on_support e hc.1 hc.2.1 S T hn,← hratio] at hd
  exact hd

theorem main_of_boolean_checks
    (hc : ∀ k, 6 ≤ k → k ≠ 7 → k ≤ 19 → checkTreeBound k (coreTable k) = true)
    (h19 : checkDenBound 19 22233 = true) (h20 : checkDenBound 20 39918 = true) :
    type_of% main := by
  have allCore (k : ℕ) (hk : k ≤ 19) : CoreUpperAt k (coreTable k) := by
    by_cases small : k ≤ 5 ∨ k = 7
    · have htab : coreTable k = 0 := by
        rcases small with hh | rfl
        · interval_cases k <;> rfl
        · rfl
      rw [htab]
      exact no_small_core small
    · exact coreUpper_of_scan (hc k (by omega) (by omega) hk)
  have U := upper_of_core_table allCore
  exact ⟨greatest_of_denom_scan (m := 17) LowerBounds.denominator19 (U 18 (by decide))
    (U 17 (by decide)) (by decide) h19,
    greatest_of_denom_scan (m := 18) LowerBounds.denominator20 (U 19 (by decide))
    (U 18 (by decide)) (by decide) h20⟩

end OMA.S_oeis_a340708.Tree

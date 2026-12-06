import A121571.Quotient

/-! The list-row update and its indexing rule are adapted from `A121571Search.updateRows`
in the merged upstream H1 proof. Here the recurrence is proved in both directions. -/

namespace DistinctFourth

open Finset

/-- The first 76 allowed primes already exceed the search bound. The total
deficit from 401^4 over every allowed prime is a finite certificate. -/
theorem max_card {s : Finset ℕ} (hs : s ⊆ large) (hm : (∑ p ∈ s, p^4) ≤ bound) :
    s.card ≤ 75 := by
  have deficit : (∑ p ∈ large, (401^4 - p^4 : ℕ)) = 1604296996800 := by decide +kernel
  have subset : (∑ p ∈ s, (401^4 - p^4 : ℕ)) ≤ ∑ p ∈ large, (401^4 - p^4 : ℕ) :=
    sum_le_sum_of_subset_of_nonneg hs (by intros; exact Nat.zero_le _)
  have total : s.card * 401^4 ≤ (∑ p ∈ s, p^4) + ∑ p ∈ s, (401^4 - p^4 : ℕ) := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _ ∈ s, 401^4 := by simp
      _ ≤ _ := sum_le_sum fun p _ => by omega
  rw [deficit] at subset
  norm_num [bound] at total hm subset
  omega

def appendWeight (cap w : ℕ) : List ℕ → List ℕ
  | [] => []
  | head :: tail => head :: tail.zipWith (fun current prev => current ||| (prev <<< w) % 2^(cap+1)) (head::tail)

@[simp] theorem appendWeight_length (cap w : ℕ) (rows : List ℕ) :
    (appendWeight cap w rows).length = rows.length := by
  cases rows <;> simp [appendWeight]

@[simp] theorem appendWeight_zero (cap w : ℕ) (rows : List ℕ) :
    (appendWeight cap w rows).getD 0 0 = rows.getD 0 0 := by
  cases rows <;> rfl

theorem appendWeight_succ (cap w : ℕ) (rows : List ℕ) (k : ℕ) (hk : k+1 < rows.length) :
    (appendWeight cap w rows).getD (k+1) 0 =
      rows.getD (k+1) 0 ||| (rows.getD k 0 <<< w) % 2^(cap+1) := by
  cases rows with
  | nil => simp at hk
  | cons head tail =>
    have ht : k < tail.length := by simp at hk; omega
    have hh : k < (head::tail).length := by simp; omega
    simp [appendWeight,List.getElem_zipWith,ht,List.getElem?_eq_getElem hh]

def packedRows (cap maxCard : ℕ) : List ℕ → List ℕ
  | [] => 1 :: List.replicate maxCard 0
  | p::ps => appendWeight cap (weight p) (packedRows cap maxCard ps)

@[simp] theorem packedRows_length (cap maxCard : ℕ) (ps : List ℕ) :
    (packedRows cap maxCard ps).length = maxCard+1 := by
  induction ps <;> simp_all [packedRows]

private theorem testBit_one (q : ℕ) : (1 : ℕ).testBit q = (q==0) := by
  cases q with
  | zero => rfl
  | succ q =>
    apply Bool.eq_false_iff.mpr
    intro yes
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp yes
    omega

theorem packedRows_spec (cap maxCard : ℕ) (ps : List ℕ) :
    ∀ k q, k ≤ maxCard → q ≤ cap →
      ((packedRows cap maxCard ps).getD k 0).testBit q = reachable ps k q := by
  induction ps with
  | nil =>
    intro k q hk _
    cases k with
    | zero => simp [packedRows,reachable,testBit_one]
    | succ k =>
      have small : k < maxCard := by omega
      simp [packedRows,reachable,small]
  | cons p ps ih =>
    intro k q hk hq
    cases k with
    | zero =>
      rw [packedRows, appendWeight_zero, ih 0 q (by omega) hq]
      cases ps <;> simp [reachable]
    | succ k =>
      rw [packedRows,appendWeight_succ _ _ _ _ (by simp; omega),Nat.testBit_or,
          Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
      have hlt : q < cap+1 := by omega
      simp only [reachable, hlt, decide_true, Bool.true_and]
      rw [ih (k+1) q hk hq, ih k (q-weight p) (by omega) (by omega)]

end DistinctFourth

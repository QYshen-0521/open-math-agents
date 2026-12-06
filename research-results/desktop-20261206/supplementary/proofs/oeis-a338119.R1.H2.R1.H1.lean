import OMAReductions.R_oeis_a338119_R1_H2_R1

/-!
OEIS A338119. For n ≤ 10839, Cauchy-Schwarz limits the linear form
to powers 4, 16 and 64. Form the bitmap of x²+y²+z² over these
three triangles by eliminating y, then take its union over shifts w².
Checking its complement on the allowed residue classes proves both
the endpoint and the entire bounded table. The last lemma shows that
the remaining tail in @josephabickel's reduction implies the count.
-/

namespace LastException
open OMA.S_oeis_a338119

def bitmap (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => f x ||| bitmap f xs

private theorem bitmap_iff (f : ℕ → ℕ) (xs : List ℕ) (n : ℕ) :
    (bitmap f xs).testBit n = true ↔ ∃ x ∈ xs, (f x).testBit n = true := by
  induction xs with
  | nil => simp [bitmap]
  | cons x xs ih => simp [bitmap,Nat.testBit_or,ih]

def triples := bitmap (fun t =>
  bitmap (fun z => bitmap (fun x => 2^(x^2+(t-x-2*z)^2+z^2))
    (List.range (t-2*z+1))) (List.range (t/2+1))) [4,16,64]

def represented := bitmap (fun w => triples <<< w^2) (List.range 105)

private theorem cauchy (x y z : ℕ) :
    (x+y+2*z)^2 ≤ 6*(x^2+y^2+z^2) := by
  have e (u v w : ℤ) : (u+v+2*w)^2 ≤ 6*(u^2+v^2+w^2) := by
    nlinarith [sq_nonneg (u-v),sq_nonneg (2*u-w),sq_nonneg (2*v-w)]
  exact_mod_cast e x y z

private theorem rep_iff (n : ℕ) (hn : n ≤ 10839) :
    represented.testBit n = true ↔ Rep n := by
  unfold represented
  rw [bitmap_iff]
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    triples,bitmap_iff,Nat.testBit_two_pow,List.mem_range]
  constructor
  · rintro ⟨w,hw,hw',t,ht,z,hz,x,hx,he⟩
    have hpow : ∃ k : ℕ, 0 < k ∧ t = 4^k := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨1,by decide,by decide⟩
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨3,by decide,by decide⟩
    obtain ⟨k,hk,hk'⟩ := hpow
    exact ⟨x,t-x-2*z,z,w,k,hk,by omega,by omega⟩
  · rintro ⟨x,y,z,w,k,hk,ht,he⟩
    have h := cauchy x y z
    have hle : k < 4 := by
      by_contra! hh
      have e : (4:ℕ)^4 ≤ 4^k := Nat.pow_le_pow_right (by decide) hh
      have f : 256 ≤ x+y+2*z := by omega
      have g := Nat.pow_le_pow_left f 2
      omega
    have hw : w < 105 := by
      by_contra! hh
      have f := Nat.pow_le_pow_left hh 2
      omega
    let t := x+y+2*z
    have hmem : t ∈ [4,16,64] := by
      unfold t
      rw [ht]
      interval_cases k <;> decide
    refine ⟨w,hw,by omega,t,hmem,z,by omega,x,by omega,?_⟩
    rw [show t-x-2*z=y by omega]
    omega

def stripe : ℕ → ℕ
  | 0 => 2^0 ||| 2^2
  | k+1 => stripe k ||| (stripe k <<< (8*2^k))

private theorem stripe_iff (k n : ℕ) :
    (stripe k).testBit n = true ↔ n < 8*2^k ∧ (n%8=0 ∨ n%8=2) := by
  induction k generalizing n with
  | zero =>
    simp only [stripe,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
    omega
  | succ k ih =>
    rw [stripe,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,ih,ih,pow_succ]
    omega

def exceptional : List ℕ :=
  [1,15,22,23,27,31,36,37,38,183,193,223,237,254,279,283,
   285,310,311,325,331,343,349,358,359,379,381,389,399,421,429,430,
   436,447,463,465,471,475,479,483,503,511,513,516,523,541,547,553,
   555,556,557,559,563,565,566,598,599,603,604,611,625,631,639,645,
   647,649,651,661,663,4823,5439,5693,6133,6197,6267,6543,6575,6589,6869,7033,
   7443,7753,7823,7839,8003,8181,8205,8299,8503,8559,8583,8629,8651,8759,8853,8861,
   8869,8899,9193,9255,9263,9411,9571,9589,9645,9651,9707,9787,9833,9893,9981,10193,
   10299,10301,10323,10333,10435,10476,10501,10573,10785,10801,10813,10839]

private theorem checked :
    bitmap (fun n => 2^n) exceptional =
      (2^10840-1) &&& ((represented ||| stripe 11) ^^^ (2^10840-1)) := by
  decide +kernel

private theorem complement (a b c : Bool) :
    (c && ((a || b) ^^ c)) = true ↔ c = true ∧ a ≠ true ∧ b ≠ true := by
  cases a <;> cases b <;> cases c <;> decide

theorem bounded_iff (n : ℕ) : n ∈ exceptional ↔ n ≤ 10839 ∧ n ∈ S := by
  have e : (bitmap (fun k => 2^k) exceptional).testBit n = true ↔ n ∈ exceptional := by
    simp [bitmap_iff,Nat.testBit_two_pow]
  rw [←e,checked,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,complement,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  by_cases h : n ≤ 10839
  · simp only [ne_eq,rep_iff n h,stripe_iff,S,Set.mem_ofPred_eq]
    by_cases hp : Rep n <;> simp only [hp,not_true_eq_false,not_false_eq_true,
      and_false,false_and,and_true,true_and]
    omega
  · omega

theorem count_bounded : {n | n ≤ 10839 ∧ n ∈ S}.ncard = 124 := by
  have e : {n | n ≤ 10839 ∧ n ∈ S} = ↑exceptional.toFinset := by
    ext n
    simpa only [Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset] using (bounded_iff n).symm
  rw [e,Set.ncard_coe_finset,List.toFinset_card_of_nodup (by decide +kernel)]
  decide +kernel

end LastException

theorem LastException.endpoint : 10839 ∈ OMA.S_oeis_a338119.S :=
  ((LastException.bounded_iff 10839).mp (by decide +kernel)).2

theorem LastException.count_of_greatest (h : OMA.R_oeis_a338119_R1.H2) :
    OMA.R_oeis_a338119_R1.H1 := by
  have he : {n | n ≤ 10839 ∧ n ∈ OMA.S_oeis_a338119.S} = OMA.S_oeis_a338119.S := by
    ext n
    exact ⟨fun h' => h'.2,fun h' => ⟨h.2 h',h'⟩⟩
  have e := LastException.count_bounded
  rw [he] at e
  exact e

theorem LastException.count_of_tail (h : OMA.R_oeis_a338119_R1_H2_R1.H2) :
    OMA.R_oeis_a338119_R1.H1 :=
  LastException.count_of_greatest (OMA.R_oeis_a338119_R1_H2_R1.main LastException.endpoint h)

theorem OMA.solution : OMA.R_oeis_a338119_R1_H2_R1.H1 :=
  LastException.endpoint


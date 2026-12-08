import OMAStatements.S_oeis_a395533

/-!
# Exact runs of symmetric sigma diagrams and balanced factors
The alternating row sum is a count of divisors in the half-open
interval (k/2,k]. At the diagonal this is positive precisely when the
integer has a factorisation a*b with a ≤ b ≤ 2*a.
Source: https://oeis.org/A249223 and https://oeis.org/A395533
-/

namespace SigmaRuns
open OMA.S_oeis_a395533

def countDiv (n t : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 t, if i ∣ n then 1 else 0

private theorem succ_count (n k : ℕ) : countDiv n (k+1) =
    countDiv n k + (if (k+1) ∣ n then 1 else 0) := by
  exact Finset.sum_Icc_succ_top (by omega) _

private theorem even_marker {n a : ℕ} (ha : 0 < a) (hn : a ≤ n) :
    2*a ∣ n-a ↔ a ∣ n ∧ ¬2*a ∣ n := by
  constructor
  · rintro ⟨d,hd⟩
    have he : n=a*(2*d+1) := by nlinarith only [Nat.sub_add_cancel hn,hd]
    refine ⟨he ▸ dvd_mul_right a _,?_⟩
    rintro ⟨q,hq⟩
    have : 2*d+1=2*q := Nat.eq_of_mul_eq_mul_left ha (by nlinarith only [he,hq])
    omega
  · rintro ⟨⟨m,rfl⟩,odd⟩
    have hm : ¬2 ∣ m := by
      rintro ⟨q,rfl⟩
      exact odd ⟨q,by ring⟩
    refine ⟨m/2,?_⟩
    have eq : m=2*(m/2)+1 := by omega
    nlinarith only [Nat.sub_add_cancel hn,congrArg (a*·) eq]

theorem row_width (n k : ℕ) (hk : k ≤ n) :
    T n k = countDiv n k - countDiv n (k/2) := by
  induction k with
  | zero => simp [T,countDiv]
  | succ k ih =>
    have inc : T n (k+1) = T n k + (-1:ℤ)^(k+1+1)*A237048 n (k+1) :=
      Finset.sum_Icc_succ_top (by omega) _
    rw [inc,ih (by omega),succ_count]
    by_cases odd : (k+1)%2=1
    · have e : (k+1)/2=k/2 := by omega
      have p : Even (k+1+1) := Nat.even_iff.mpr (by omega)
      rw [e,A237048,if_pos odd,p.neg_one_pow,one_mul]
      ring
    · let a := (k+1)/2
      have ha : 0<a := by dsimp [a]; omega
      have he : k+1=2*a := by dsimp [a];omega
      have pred : a=k/2+1 := by dsimp [a];omega
      have p : Odd (k+1+1) := Nat.odd_iff.mpr (by omega)
      rw [p.neg_one_pow,A237048,if_neg odd]
      change _ = _ - countDiv n a
      rw [show countDiv n a = countDiv n (k/2) + (if a ∣ n then 1 else 0) by
        conv_lhs => rw [pred]; rw [succ_count]; rw [← pred]]
      have marker : k+1 ∣ n-(k+1)/2 ↔ a ∣ n ∧ ¬(k+1) ∣ n := by
        change k+1 ∣ n-a ↔ _
        rw [he,even_marker ha (by omega)]
      rw [if_congr marker rfl rfl]
      by_cases ad : a ∣ n <;> by_cases kd : k+1 ∣ n
      · simp [ad,kd]
      · simp [ad,kd]; ring
      · exact (ad (dvd_trans (he ▸ dvd_mul_left a 2) kd)).elim
      · simp [ad,kd]

theorem row_test (n t : ℕ) (ht : t≤n) :
    T n t ≠ 0 ↔ ∃ d, t/2 < d ∧ d ≤ t ∧ d ∣ n := by
  rw [row_width _ _ ht]
  have eq : Finset.Icc 1 t = Finset.Icc 1 (t/2) ∪ Finset.Ioc (t/2) t := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_union,Finset.mem_Ioc]
    omega
  have dis : Disjoint (Finset.Icc 1 (t/2)) (Finset.Ioc (t/2) t) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Nat.not_lt.mpr (Finset.mem_Icc.mp hi).2) (Finset.mem_Ioc.mp hj).1
  unfold countDiv
  rw [eq,Finset.sum_union dis,add_sub_cancel_left,Finset.sum_boole]
  simp only [ne_eq,Int.natCast_eq_zero,Finset.card_ne_zero,Finset.Nonempty,Finset.mem_filter,
    Finset.mem_Ioc]
  aesop

theorem le_row (n k : ℕ) : k ≤ rowLen n ↔ k*(k+1) ≤ 2*n := by
  unfold rowLen
  have hs : 1 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by omega)
  have hh : k ≤ (Nat.sqrt (8*n+1)-1)/2 ↔ 2*k+1 ≤ Nat.sqrt (8*n+1) := by omega
  rw [hh,Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith only [h]

theorem diagonal (n : ℕ) (hn : 0 < n) :
    T n (rowLen n) ≠ 0 ↔ ∃ a b : ℕ, 0<a ∧ a≤b ∧ b≤2*a ∧ n=a*b := by
  have bound := (le_row n (rowLen n)).mp le_rfl
  have hle : rowLen n ≤ n := by nlinarith
  rw [row_test n _ hle]
  constructor
  · rintro ⟨d,hd,hr,⟨e,hn'⟩⟩
    have dp : 0<d := by omega
    have ep : 0<e := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn'; omega
    have hi : ¬2*d ≤ rowLen n := by omega
    rw [le_row] at hr hi
    have de : d < 2*e := by
      apply Nat.lt_of_mul_lt_mul_left (a:=d)
      nlinarith
    have ed : e ≤ 2*d := by
      apply Nat.le_of_lt_succ
      apply Nat.lt_of_mul_lt_mul_left (a:=d)
      push Not at hi
      nlinarith
    rcases le_total d e with le|le
    · exact ⟨d,e,dp,le,ed,hn'⟩
    · exact ⟨e,d,ep,le,by omega,by simpa [Nat.mul_comm] using hn'⟩
  · rintro ⟨a,b,ha,hab,hb,rfl⟩
    refine ⟨a,?_,(le_row _ _).mpr ?_,dvd_mul_right a _⟩
    · by_contra! h
      have e : 2*a ≤ rowLen (a*b) := by omega
      have q := (le_row _ _).mp e
      nlinarith only [q,Nat.mul_le_mul_left a hb,ha]
    · nlinarith only [Nat.mul_le_mul_left a hab,ha]

def Balanced (n : ℕ) : Prop := ∃ a b : ℕ, 0<a ∧ a≤b ∧ b≤2*a ∧ n=a*b

theorem parity (n : ℕ) (hn : 0<n) : Odd (parts n) ↔ Balanced n := by
  have hl : 1 ≤ rowLen n := (le_row _ _).mpr (by omega)
  have one : T n 1 = 1 := by simp [T,A237048]
  have hr : 0 < runs n := by
    unfold runs
    exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,hl⟩,
      by rw [one]; decide,Or.inl rfl⟩⟩
  unfold Balanced
  rw [← diagonal n hn]
  unfold parts
  split_ifs with h
  · simp only [Nat.odd_iff]; omega
  · simp [h]

private def candidates : List ℕ → List ℕ
  | [] => [1]
  | p::ps => let small := candidates ps; small ++ small.map (p*·)

private theorem divisor_mem {ps : List ℕ} (prime : ∀ p ∈ ps, Nat.Prime p)
    {d : ℕ} (hd : d ∣ ps.prod) : d ∈ candidates ps := by
  induction ps generalizing d with
  | nil => simpa [candidates] using Nat.dvd_one.mp hd
  | cons p ps ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
    have mem := ih (fun q hq => prime q (by simp [hq])) hb
    rcases (Nat.dvd_prime (prime p (by simp))).mp ha with eq|eq
    · subst a; simp [candidates,mem]
    · subst a; exact List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩)

private theorem excluded {n : ℕ} (ps : List ℕ) (prime : ∀ p ∈ ps, p.Prime)
    (prod : ps.prod=n) (cert : (candidates ps).all (fun a => decide (n<a*a ∨ 2*a*a<n))=true) :
    ¬Balanced n := by
  rintro ⟨a,b,ha,le,hi,eq⟩
  have mem := divisor_mem prime (d:=a) (show a ∣ ps.prod by rw [prod,eq]; exact dvd_mul_right _ _)
  have h := (List.all_eq_true.mp cert) a mem
  simp only [decide_eq_true_eq] at h
  rcases h with h|h <;> nlinarith only [h,eq,Nat.mul_le_mul_left a le,Nat.mul_le_mul_left a hi]
theorem witness14 : IsStart 14 5591723860 := by
  refine ⟨by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    apply (parity _ (by omega)).mpr
    interval_cases i
    · exact ⟨55402,100930,by decide⟩
    · exact ⟨54287,103003,by decide⟩
    · exact ⟨57853,96654,by decide⟩
    · exact ⟨60709,92107,by decide⟩
    · exact ⟨59866,93404,by decide⟩
    · exact ⟨59605,93813,by decide⟩
    · exact ⟨71303,78422,by decide⟩
    · exact ⟨58489,95603,by decide⟩
    · exact ⟨71118,78626,by decide⟩
    · exact ⟨71293,78433,by decide⟩
    · exact ⟨65710,85097,by decide⟩
    · exact ⟨68997,81043,by decide⟩
    · exact ⟨55597,100576,by decide⟩
    · exact ⟨60017,93169,by decide⟩
  · apply Nat.not_odd_iff_even.mp
    rw [parity _ (by decide)]
    apply excluded (n:=5591723859) [3,3,31,1259,15919]
    · intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num
    · decide
    · decide
  · apply Nat.not_odd_iff_even.mp
    rw [parity _ (by decide)]
    apply excluded (n:=5591723874) [2,3,11,11,7702099]
    · intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num
    · decide
    · decide

theorem witness13 : IsStart 13 11890646440 := by
  refine ⟨by decide, ?_, Or.inr ?_, ?_⟩
  · intro i hi
    apply (parity _ (by omega)).mpr
    interval_cases i
    · exact ⟨83932,141670,by decide⟩
    · exact ⟨78409,151649,by decide⟩
    · exact ⟨100917,117826,by decide⟩
    · exact ⟨83999,141557,by decide⟩
    · exact ⟨100556,118249,by decide⟩
    · exact ⟨80853,147065,by decide⟩
    · exact ⟨80458,147787,by decide⟩
    · exact ⟨90151,131897,by decide⟩
    · exact ⟨91956,129308,by decide⟩
    · exact ⟨78439,151591,by decide⟩
    · exact ⟨103450,114941,by decide⟩
    · exact ⟨91501,129951,by decide⟩
    · exact ⟨82868,143489,by decide⟩
  · apply Nat.not_odd_iff_even.mp
    rw [parity _ (by decide)]
    apply excluded (n:=11890646439) [3,7,29,19524871]
    · intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> norm_num
    · decide
    · decide
  · apply Nat.not_odd_iff_even.mp
    rw [parity _ (by decide)]
    apply excluded (n:=11890646453) [7,151,11249429]
    · intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl <;> norm_num
    · decide
    · decide

theorem sufficient_for_disproof
    (h : ∀ k, 0 < k → k < 5591723860 → ¬ IsStart 13 k) :
    ¬ (type_of% @OMA.S_oeis_a395533.main) := by
  intro increasing
  have pos : 0 < a 13 := lt_of_le_of_lt (Nat.zero_le _) (increasing 12 (by decide))
  have cmp := increasing 13 (by decide)
  have bound : a 14 ≤ 5591723860 := Nat.sInf_le (s:={k | IsStart 14 k}) witness14
  exact h (a 13) pos (lt_of_lt_of_le cmp bound)
    (Nat.sInf_mem (s:={k | IsStart 13 k}) ⟨11890646440,witness13⟩)

end SigmaRuns

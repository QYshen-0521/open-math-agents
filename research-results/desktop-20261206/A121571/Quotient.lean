import OMAReductions.R_oeis_a121571_R1

/-! Exact mathematical specification of the native page calculation in `count.cpp`. -/

namespace DistinctFourth

open Finset OMA.S_oeis_a121571

def bound : ℕ := 340250525752
def small : Finset ℕ := {2,3,5}
def large : Finset ℕ := (Icc 7 763).filter Nat.Prime
def weight (p : ℕ) : ℕ := p^4 / 240
def Reach (P : Finset ℕ) (k q : ℕ) : Prop :=
  ∃ s ⊆ P, s.card = k ∧ ∑ p ∈ s, weight p = q

private theorem small_prime {p : ℕ} (hp : p ∈ small) : p.Prime := by
  simp [small] at hp
  rcases hp with rfl | rfl | rfl <;> decide

set_option maxRecDepth 20000 in
private theorem prime_residues : ∀ r : Fin 240,
    (¬ 2 ∣ r.val) → (¬ 3 ∣ r.val) → (¬ 5 ∣ r.val) → r.val^4 % 240 = 1 := by decide +kernel

/-- Residue reduction follows `A121571Six.fourth_mod_240` from the merged H1 proof. -/
private theorem weight_exact {p : ℕ} (lo : 7 ≤ p) (prime : p.Prime) : p^4 = 240 * weight p + 1 := by
  have nodiv (d : ℕ) (hd : 2 ≤ d) (less : d < p) : ¬ d ∣ p :=
    fun h => (Nat.ne_of_lt less) ((Nat.dvd_prime_two_le prime hd).mp h)
  have modded : p^4 ≡ (p%240)^4 [MOD 240] := (Nat.mod_modEq p 240).symm.pow 4
  have residue := prime_residues ⟨p%240,Nat.mod_lt _ (by decide)⟩
    (fun h => nodiv 2 (by decide) (by omega) ((Nat.dvd_mod_iff (by decide : 2 ∣ 240)).1 h))
    (fun h => nodiv 3 (by decide) (by omega) ((Nat.dvd_mod_iff (by decide : 3 ∣ 240)).1 h))
    (fun h => nodiv 5 (by decide) (by omega) ((Nat.dvd_mod_iff (by decide : 5 ∣ 240)).1 h))
  change p^4 % 240 = (p%240)^4 % 240 at modded
  change (p%240)^4 % 240 = 1 at residue
  have eq := Nat.mod_add_div (p^4) 240
  rw [modded.trans residue] at eq
  dsimp [weight]
  omega

theorem large_sum {s : Finset ℕ} (hs : s ⊆ large) :
    ∑ p ∈ s, p^4 = 240 * (∑ p ∈ s, weight p) + s.card := by
  calc
    _ = ∑ p ∈ s, (240 * weight p + 1) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨range,prime⟩ := mem_filter.mp (hs hp)
      obtain ⟨lo,hi⟩ := mem_Icc.mp range
      exact weight_exact lo prime
    _ = _ := by rw [sum_add_distrib,←mul_sum]; simp

private theorem member_small_or_large {m : ℕ} {s : Finset ℕ}
    (prime : ∀ p ∈ s, p.Prime) (total : m = ∑ p ∈ s, p^4) (hm : m ≤ bound)
    {p : ℕ} (hp : p ∈ s) : p ∈ small ∨ p ∈ large := by
  have hpprime := prime p hp
  have hs : p^4 ≤ m := by
    rw [total]
    exact single_le_sum (f:=fun i : ℕ => i^4) (fun _ _ => Nat.zero_le _) hp
  have upper : p ≤ 763 := by
    by_contra! h
    have hbig := Nat.pow_le_pow_left (by omega : 764 ≤ p) 4
    norm_num [bound] at hm hbig
    omega
  by_cases hlo : 7 ≤ p
  · exact Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo,upper⟩,hpprime⟩)
  · left
    have : p ≤ 6 := by omega
    have hp2 := hpprime.two_le
    have n4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hpprime
    have n6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬ Nat.Prime 6) hpprime
    have choices : p = 2 ∨ p = 3 ∨ p = 5 := by omega
    rcases choices with rfl | rfl | rfl <;> decide

theorem rep_iff_rows {m : ℕ} (hm : m ≤ bound) :
    Rep m ↔ ∃ e ⊆ small, ∃ k q : ℕ, Reach large k q ∧ m = (∑ p ∈ e, p^4) + 240*q + k := by
  constructor
  · rintro ⟨s,pr,total⟩
    let e := s ∩ small
    let t := s \ small
    have es : e ⊆ small := inter_subset_right
    have ts : t ⊆ large := by
      intro p hp
      obtain ⟨ps,pn⟩ := mem_sdiff.mp hp
      exact (member_small_or_large pr total hm ps).resolve_left pn
    have both : e ∪ t = s := by
      ext i
      by_cases h : i ∈ small <;> simp [e,t,h]
    have dis : Disjoint e t := by
      apply disjoint_left.mpr
      intro p he ht
      exact (mem_sdiff.mp ht).2 (es he)
    refine ⟨e, es, t.card, ∑ p ∈ t, weight p, ⟨t,ts,rfl,rfl⟩, ?_⟩
    rw [total,←both,sum_union dis,large_sum ts]
    omega
  · rintro ⟨e,es,k,q,⟨t,ts,card,wt⟩,eq⟩
    have separated : Disjoint e t := by
      apply disjoint_left.mpr
      intro p he ht
      have lower := (mem_Icc.mp (mem_filter.mp (ts ht)).1).1
      have hs := es he
      simp [small] at hs
      omega
    refine ⟨e ∪ t, ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with lo|hi
      · exact small_prime (es lo)
      · exact (mem_filter.mp (ts hi)).2
    · rw [sum_union separated,large_sum ts,card,wt]
      omega

/-- The exact-cardinality subset recurrence used in the upstream H2 proof's
`FourthQuotientCount.reach_step`, specialized here to fourth-power weights. -/
theorem reach_insert {P : Finset ℕ} {p k q : ℕ} (fresh : p ∉ P) :
    Reach (insert p P) (k+1) q ↔ Reach P (k+1) q ∨ (weight p ≤ q ∧ Reach P k (q-weight p)) := by
  constructor
  · rintro ⟨s,hs,hk,hw⟩
    by_cases hp : p ∈ s
    · right
      have wt := Finset.add_sum_erase s weight hp
      refine ⟨by omega, s.erase p, ?_, ?_, by omega⟩
      · intro i hi
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
        exact (Finset.mem_insert.mp (hs mem)).resolve_left ne
      · rw [Finset.card_erase_of_mem hp,hk]; omega
    · left
      refine ⟨s, ?_, hk, hw⟩
      intro i hi
      rcases Finset.mem_insert.mp (hs hi) with eq | mem
      · exact (hp (eq ▸ hi)).elim
      · exact mem
  · rintro (⟨s,hs,hk,hw⟩ | ⟨le,s,hs,hk,hw⟩)
    · exact ⟨s, hs.trans (Finset.subset_insert _ _), hk, hw⟩
    · have no : p ∉ s := fun h => fresh (hs h)
      refine ⟨insert p s, Finset.insert_subset_insert p hs, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem no,hk]
      · rw [Finset.sum_insert no,hw]; omega

theorem reach_zero (P : Finset ℕ) (q : ℕ) : Reach P 0 q ↔ q=0 := by
  constructor
  · rintro ⟨s,_,hk,hw⟩
    rw [Finset.card_eq_zero.mp hk] at hw
    simpa using hw.symm
  · rintro rfl
    exact ⟨∅,empty_subset _,rfl,by simp⟩

def reachable : List ℕ → ℕ → ℕ → Bool
  | [], k, q => k == 0 && q == 0
  | _::_, 0, q => q == 0
  | p::ps, k+1, q => reachable ps (k+1) q || (decide (weight p ≤ q) && reachable ps k (q-weight p))

theorem reachable_spec (ps : List ℕ) : ps.Nodup → ∀ k q, reachable ps k q = true ↔ Reach ps.toFinset k q := by
  induction ps with
  | nil =>
    intro _ k q
    change (k == 0 && q == 0) = true ↔ ∃ s ⊆ (∅ : Finset ℕ), s.card=k ∧ (∑ p ∈ s, weight p)=q
    simp only [Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨∅,Subset.rfl,rfl,by simp⟩
    · rintro ⟨s,hs,hk,hq⟩
      have empty : s=∅ := Finset.subset_empty.mp hs
      subst s
      exact ⟨by simpa using hk.symm,by simpa using hq.symm⟩
  | cons p ps ih =>
    intro hn k q
    have h := List.nodup_cons.mp hn
    have fresh : p ∉ ps.toFinset := by simpa using h.1
    cases k with
    | zero => simp [reachable,reach_zero]
    | succ k => simp [reachable,reach_insert fresh,ih h.2]

def primeList : List ℕ := (List.range 764).filter fun p => decide (7 ≤ p ∧ p.Prime)

theorem primes_match : primeList.toFinset = large := by
  ext p
  simp only [primeList,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,
    large,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨upper,lower,prime⟩
    exact ⟨⟨lower,by omega⟩,prime⟩
  · rintro ⟨⟨lower,upper⟩,prime⟩
    exact ⟨by omega,lower,prime⟩

theorem primes_distinct : primeList.Nodup :=
  List.Nodup.filter _ List.nodup_range

def extras : List ℕ := [0,16,81,97,625,641,706,722]

private theorem extras_correct : small.powerset.image (fun e => ∑ p ∈ e, p^4) = extras.toFinset := by decide +kernel

theorem extravalue {t : ℕ} : t ∈ extras ↔ ∃ e ⊆ small, (∑ p ∈ e, p^4)=t := by
  rw [←List.mem_toFinset,←extras_correct,mem_image]
  simp only [mem_powerset]

def hit (m : ℕ) : Bool := extras.any fun e => (List.range (large.card+1)).any fun k =>
  let q := (m-e-k)/240
  (e+240*q+k == m) && reachable primeList k q

theorem hit_spec {m : ℕ} (hm : m≤bound) : hit m=true ↔ Rep m := by
  rw [rep_iff_rows hm]
  simp only [hit,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,
    reachable_spec _ primes_distinct,primes_match]
  constructor
  · rintro ⟨e,he,k,_,eq,reach⟩
    obtain ⟨s,sub,wt⟩ := extravalue.mp he
    exact ⟨s,sub,k,(m-e-k)/240,reach,by omega⟩
  · rintro ⟨s,sub,k,q,reach,eq⟩
    have hk : k≤large.card := by
      obtain ⟨t,ht,card,_⟩ := reach
      exact card ▸ Finset.card_le_card ht
    let e := ∑ p ∈ s, p^4
    have he : e ∈ extras := extravalue.mpr ⟨s,sub,rfl⟩
    have quotient : (m-e-k)/240=q := by dsimp [e]; omega
    exact ⟨e,he,k,by omega,by dsimp [e] at *; omega,by rwa [quotient]⟩

theorem count_reduction : OMA.R_oeis_a121571_R1.H3 ↔
    ((Finset.range (bound + 1)).filter (fun m => 0 < m ∧ hit m = false)).card = 31332338304 := by
  have same : {m : ℕ | 0 < m ∧ m ≤ bound ∧ ¬ Rep m} =
      (↑((Finset.range (bound + 1)).filter (fun m => 0 < m ∧ hit m = false)) : Set ℕ) := by
    ext m
    simp only [Set.mem_setOf_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
    by_cases hm : m≤bound
    · have equiv := hit_spec hm
      cases h : hit m <;> simp_all <;> omega
    · omega
  change {m : ℕ | 0 < m ∧ m ≤ bound ∧ ¬ Rep m}.ncard = 31332338304 ↔ _
  rw [same,Set.ncard_coe_finset]

end DistinctFourth

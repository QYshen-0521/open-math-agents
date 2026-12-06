import OMAStatements.S_oeis_a241927

namespace FDProgressions
open OMA.S_oeis_a241927

/-- Local obstruction for a prime plus a fixed power of another large prime. -/
def Allowed (m a e : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l ∣ m → l-1 ∣ e → (a : ZMod l) ≠ 1

private theorem local_choice (l a e : ℕ) (hl : l.Prime)
    (ha : l-1 ∣ e → (a : ZMod l) ≠ 1) :
    ∃ b : ℕ, (b : ZMod l) ≠ 0 ∧ (a : ZMod l) ≠ (b : ZMod l)^e := by
  letI : Fact l.Prime := ⟨hl⟩
  by_cases h : (a : ZMod l) = 1
  · obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod l)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
    refine ⟨(g : ZMod l).val, ?_, ?_⟩
    · rw [ZMod.natCast_zmod_val]
      exact g.ne_zero
    · rw [ZMod.natCast_zmod_val, h]
      intro eq
      have he : g^e = 1 := Units.ext (by simpa using eq.symm)
      exact ha (hg ▸ orderOf_dvd_of_pow_eq_one he) h
  · exact ⟨1, by simp, by simpa using h⟩

private theorem unit_of_local (m : ℕ) [NeZero m] (x : ZMod m)
    (h : ∀ l : ℕ, l.Prime → ∀ d : l ∣ m, ZMod.castHom d (ZMod l) x ≠ 0) :
    IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  by_contra bad
  obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd (show x.val.gcd m ≠ 1 from bad)
  have dx := dvd_trans hd (Nat.gcd_dvd_left x.val m)
  have dm := dvd_trans hd (Nat.gcd_dvd_right x.val m)
  apply h l hl dm
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr dx

theorem split_units (m a e : ℕ) [NeZero m] (ha : Allowed m a e) :
    ∃ b : ZMod m, IsUnit b ∧ IsUnit ((a : ZMod m) - b^e) := by
  classical
  have options (l : ℕ) : ∃ b : ℕ, l ∈ m.primeFactors →
      (b : ZMod l) ≠ 0 ∧ (a : ZMod l) ≠ (b : ZMod l)^e := by
    by_cases h : l ∈ m.primeFactors
    · obtain ⟨hl,hd,_⟩ := Nat.mem_primeFactors.mp h
      obtain ⟨u,hu⟩ := local_choice l a e hl (ha l hl hd)
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun hin => (h hin).elim⟩
  choose u hu using options
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset u id m.primeFactors
    (fun l hl => (Nat.mem_primeFactors.mp hl).1.ne_zero)
    (fun l hl t ht hn => (Nat.coprime_primes (Nat.mem_primeFactors.mp hl).1
      (Nat.mem_primeFactors.mp ht).1).mpr hn)
  have loc (l : ℕ) (hl : l.Prime) (d : l ∣ m) :
      (b : ZMod l) ≠ 0 ∧ (a : ZMod l) ≠ (b : ZMod l)^e := by
    have mem := Nat.mem_primeFactors.mpr ⟨hl,d,NeZero.ne m⟩
    rw [(ZMod.natCast_eq_natCast_iff b (u l) l).mpr (hb l mem)]
    exact hu l mem
  refine ⟨b,unit_of_local m _ ?_,unit_of_local m _ ?_⟩
  · intro l hl d
    rw [map_natCast]
    exact (loc l hl d).1
  · intro l hl d
    rw [map_sub,map_pow,map_natCast,map_natCast,sub_ne_zero]
    exact (loc l hl d).2

theorem progression_iff (m a e : ℕ) (hm : m ≠ 0) :
    (∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      (p + q^e) % m = a % m) ↔ Allowed m a e := by
  letI : NeZero m := ⟨hm⟩
  constructor
  · intro H l hl d he eq
    letI : Fact l.Prime := ⟨hl⟩
    obtain ⟨p,q,hp,hq,pp,pq,cong⟩ := H l
    have nonzero (r : ℕ) (hr : r.Prime) (lt : l < r) : (r : ZMod l) ≠ 0 := by
      intro h
      have := (Nat.dvd_prime hr).mp ((ZMod.natCast_eq_zero_iff r l).mp h)
      have := hl.two_le
      omega
    have pow1 : (q : ZMod l)^e = 1 := by
      obtain ⟨t,rfl⟩ := he
      rw [pow_mul,ZMod.pow_card_sub_one_eq_one (nonzero q pq (by omega)),one_pow]
    have hc := (ZMod.natCast_eq_natCast_iff' _ _ m).mpr cong
    have e' := congrArg (ZMod.castHom d (ZMod l)) hc
    simp only [map_natCast,Nat.cast_add,Nat.cast_pow,map_add,map_pow,eq,pow1] at e'
    exact nonzero p pp hp (by linear_combination e')
  · intro ha B
    obtain ⟨b,hb,hc⟩ := split_units m a e ha
    obtain ⟨p,hp,pp,ep⟩ := Nat.forall_exists_prime_gt_and_eq_mod hc B
    obtain ⟨q,hq,pq,eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hb p
    refine ⟨p,q,hp,hq,pp,pq,(ZMod.natCast_eq_natCast_iff' _ _ m).mp ?_⟩
    rw [Nat.cast_add,Nat.cast_pow,ep,eq,sub_add_cancel]

theorem fd_progression (m a k B : ℕ) (hm : m ≠ 0) (h : Allowed m a (2^k)) :
    ∃ n > B, Even n ∧ 4 ≤ n ∧ n % m = a % m ∧
      ∃ p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
        IsFermiDiracPrime p ∧ IsFermiDiracPrime (q^(2^k)) ∧ n = p+q^(2^k) := by
  obtain ⟨p,q,hp,hq,pp,pq,hc⟩ := (progression_iff m a (2^k) hm).mpr h (B+4)
  refine ⟨p+q^(2^k),by omega,?_,by omega,hc,p,q,by omega,hq,pp,pq,
    ⟨p,0,pp,by simp⟩,⟨q,k,pq,rfl⟩,rfl⟩
  exact (pp.odd_of_ne_two (by omega)).add_odd ((pq.odd_of_ne_two (by omega)).pow)

theorem even_class (m a : ℕ) (ha : Even a) : Allowed m a 1 := by
  intro l hl _ hd
  have := Nat.dvd_one.mp hd
  have := hl.two_le
  have eq : l = 2 := by omega
  subst l
  have zero : (a : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff a 2).mpr ha.two_dvd
  rw [zero]
  exact zero_ne_one

/-- The coefficient 6*t+2 is even and not divisible by 3. -/
theorem exact_three_order (v k B : ℕ) (hv : 0 < v) :
    ∃ t p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      IsFermiDiracPrime p ∧ IsFermiDiracPrime (q^(2^k)) ∧
      3^v*(6*t+2) = p+q^(2^k) := by
  have ha : Allowed (6*3^v) (2*3^v) (2^k) := by
    intro l hl d _
    letI : Fact l.Prime := ⟨hl⟩
    have h : l ∣ 2*3^v := by
      rcases hl.dvd_mul.mp d with h | h
      · have six : 6 ∣ 2*3^v := by
          obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
          exact ⟨3^w,by rw [pow_succ]; ring⟩
        exact dvd_trans h six
      · exact dvd_mul_of_dvd_right h _
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h]
    exact zero_ne_one
  obtain ⟨n,_,_,_,eq,p,q,hp,hq,pp,pq,fp,fq,form⟩ :=
    fd_progression (6*3^v) (2*3^v) k B (by positivity) ha
  have pos : 0 < 3^v := by positivity
  rw [Nat.mod_eq_of_lt (by omega : 2*3^v < 6*3^v)] at eq
  refine ⟨n/(6*3^v),p,q,hp,hq,pp,pq,fp,fq,?_⟩
  rw [← form]
  calc
    _ = 2*3^v+(6*3^v)*(n/(6*3^v)) := by ring
    _ = n := by rw [← eq, Nat.mod_add_div]

end FDProgressions
#print axioms FDProgressions.progression_iff
#print axioms FDProgressions.fd_progression
#print axioms FDProgressions.even_class
#print axioms FDProgressions.exact_three_order

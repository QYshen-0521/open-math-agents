import A241927.Progressions

namespace FDProgressions
open OMA.S_oeis_a241927

/-- One extra large prime can prescribe an arbitrary residue without
introducing a new obstruction at the fixed positive exponent. -/
private theorem extend_class {m a e : ℕ} (hm : 0 < m) (he : 0 < e)
    (ok : Allowed m a e) (s : ℕ) :
    ∃ l b : ℕ, l.Prime ∧ m < l ∧ Allowed (m*l) b e ∧
      b ≡ a [MOD m] ∧ b ≡ s [MOD l] := by
  obtain ⟨l,hh,hl⟩ := Nat.exists_infinite_primes (m+e+2)
  have cop : m.Coprime l := (Nat.coprime_of_lt_prime (n := m) (by omega) (by omega) hl).symm
  obtain ⟨b,hb,hs⟩ := Nat.chineseRemainder cop a s
  refine ⟨l,b,hl,by omega,?_,hb,hs⟩
  intro t ht hd small
  rcases ht.dvd_mul.mp hd with h | h
  · rw [(ZMod.natCast_eq_natCast_iff b a t).mpr (hb.of_dvd h)]
    exact ok t ht h small
  · have eq := ((Nat.dvd_prime hl).mp h).resolve_left ht.ne_one
    have le := Nat.le_of_dvd he small
    omega

private theorem single_factor {x l t : ℕ} (hx : IsFermiDiracPrime x)
    (hl : l.Prime) (ht : t.Prime) (dl : l ∣ x) (dt : t ∣ x) : l=t := by
  obtain ⟨p,k,hp,rfl⟩ := hx
  have a := ((Nat.dvd_prime hp).mp (hl.dvd_of_dvd_pow dl)).resolve_left hl.ne_one
  have b := ((Nat.dvd_prime hp).mp (ht.dvd_of_dvd_pow dt)).resolve_left ht.ne_one
  exact a.trans b.symm

private theorem sieve {m a e : ℕ} (hm : 0 < m) (he : 0 < e) (ok : Allowed m a e)
    (B : ℕ) :
    ∃ M b : ℕ, 0 < M ∧ Allowed M b e ∧
      ∀ n : ℕ, n ≡ b [MOD M] → n ≡ a [MOD m] ∧
        ∀ s x : ℕ, s < B → n = s+x → ¬ IsFermiDiracPrime x := by
  induction B with
  | zero => exact ⟨m,a,hm,ok,fun _ h => ⟨h,by intros; omega⟩⟩
  | succ B ih =>
    obtain ⟨M,b,hM,hb,old⟩ := ih
    obtain ⟨l,c,hl,_,hc,cm,cl⟩ := extend_class hM he hb B
    have ml : 0 < M*l := Nat.mul_pos hM hl.pos
    obtain ⟨t,d,ht,big,hd,dm,dt⟩ := extend_class ml he hc B
    refine ⟨M*l*t,d,Nat.mul_pos ml ht.pos,hd,?_⟩
    intro n hn
    have nm := (hn.of_dvd (dvd_mul_right (M*l) t)).trans dm
    obtain ⟨h,guard⟩ := old n ((nm.of_dvd (dvd_mul_right M l)).trans cm)
    refine ⟨h,?_⟩
    intro s x hs eq hx
    by_cases small : s < B
    · exact guard s x small eq hx
    have sb : s = B := by omega
    have factor (z : ℕ) (hz : n ≡ B [MOD z]) : z ∣ x := by
      rw [eq,sb] at hz
      have hh := (ZMod.natCast_eq_natCast_iff (B+x) B z).mpr hz
      rw [Nat.cast_add] at hh
      exact (ZMod.natCast_eq_zero_iff x z).mp (by linear_combination hh)
    have dl := factor l ((nm.of_dvd (dvd_mul_left l M)).trans cl)
    have dv := factor t ((hn.of_dvd (dvd_mul_left t (M*l))).trans dt)
    have same := single_factor hx hl ht dl dv
    have le : l ≤ M*l := Nat.le_mul_of_pos_left l hM
    omega

/-- A representation exists, and every representation in the original
problem has both summands above the prescribed bound. -/
theorem forced_large (m a k B N : ℕ) (hm : 0 < m) (ok : Allowed m a (2^k)) :
    ∃ n > N, Even n ∧ 4 ≤ n ∧ n % m = a % m ∧
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ p < q ∧
        IsFermiDiracPrime p ∧ IsFermiDiracPrime (q^(2^k)) ∧ n = p+q^(2^k)) ∧
      (∀ x y, IsFermiDiracPrime x → IsFermiDiracPrime y → n=x+y → B < x ∧ B < y) := by
  obtain ⟨M,b,hM,hb,guard⟩ := sieve hm (by positivity) ok (B+1)
  obtain ⟨n,hn,ev,lo,hc,p,q,hp,hq,pp,pq,fp,fq,eq⟩ :=
    fd_progression M b k (B+N) (by omega) hb
  obtain ⟨res,avoid⟩ := guard n hc
  refine ⟨n,by omega,ev,lo,res,⟨p,q,pp,pq,by omega,hq,fp,fq,eq⟩,?_⟩
  intro x y hx hy h
  constructor
  · by_contra le
    exact avoid x y (by omega) h hy
  · by_contra le
    exact avoid y x (by omega) (by omega) hx

theorem forced_in_even_class (m a B N : ℕ) (hm : 0 < m) (ha : Even a) :
    ∃ n > N, Even n ∧ 4 ≤ n ∧ n % m = a % m ∧
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∧
      (∀ x y, IsFermiDiracPrime x → IsFermiDiracPrime y → n=x+y → B < x ∧ B < y) := by
  obtain ⟨n,hn,ev,lo,hc,⟨p,q,pp,pq,_,_,_,_,eq⟩,h⟩ :=
    forced_large m a 0 B N hm (by simpa using even_class m a ha)
  exact ⟨n,hn,ev,lo,hc,⟨p,q,pp,pq,by simpa using eq⟩,h⟩

end FDProgressions
#print axioms FDProgressions.forced_large
#print axioms FDProgressions.forced_in_even_class

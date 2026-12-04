import OMAStatements.S_oeis_a241927

namespace MathResearch
open OMA.S_oeis_a241927

private theorem primeFD {p : ℕ} (h : p.Prime) : IsFermiDiracPrime p :=
  ⟨p, 0, h, by simp⟩

private theorem fdCases {a : ℕ} (h : IsFermiDiracPrime a) :
    a.Prime ∨ ∃ u : ℕ, a = u^2 := by
  obtain ⟨p,k,hp,rfl⟩ := h
  cases k with
  | zero => simpa using (Or.inl hp : p.Prime ∨ ∃ u : ℕ, p = u^2)
  | succ k =>
    right
    exact ⟨p^(2^k), by rw [pow_succ 2 k, pow_mul]⟩

private theorem noSquares {t u v : ℕ}
    (h : (6*t)^2 = u^2 + v^2) (hf : IsFermiDiracPrime (u^2)) : False := by
  have hm : (6*t)^2 % 12 = 0 := by
    rw [show (6*t)^2 = 12*(3*t^2) by ring]
    simp
  rw [h, Nat.add_mod, Nat.pow_mod u, Nat.pow_mod v] at hm
  have tab : ∀ i j : Fin 12,
      ((i.val^2 % 12) + (j.val^2 % 12)) % 12 = 0 →
      2 ∣ i.val ∧ 3 ∣ i.val := by decide
  obtain ⟨h2,h3⟩ := tab ⟨u%12, by omega⟩ ⟨v%12, by omega⟩ hm
  change 2 ∣ u%12 at h2
  change 3 ∣ u%12 at h3
  have d2 : 2 ∣ u := by omega
  have d3 : 3 ∣ u := by omega
  obtain ⟨p,k,hp,he⟩ := hf
  have aux (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : q = p := by
    have hh : q ∣ u^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hd _
    rw [he] at hh
    exact ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hh)).resolve_left hq.ne_one
  have := aux 2 Nat.prime_two d2
  have := aux 3 Nat.prime_three d3
  omega

private theorem mixed {m u p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (he : m^2 = p + u^2) : (2*m-1).Prime := by
  have hu : u ≤ m := by
    by_contra! hh
    nlinarith [Nat.mul_self_lt_mul_self hh]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  have fac : p = d * (u+d+u) := by nlinarith
  have hd : u+d+u ∣ p := ⟨d, by rw [fac, Nat.mul_comm]⟩
  have eq := ((Nat.dvd_prime hp).mp hd).resolve_left (by omega)
  have one : d = 1 := by
    by_contra hn
    rcases Nat.eq_zero_or_pos d with hz | hz
    · simp [hz] at fac
      omega
    · have : 2 ≤ d := by omega
      nlinarith [Nat.mul_le_mul_right (u+d+u) this]
  have : 2*(u+d)-1 = p := by omega
  rwa [this]

theorem s1 (t : ℕ) (ht : 0 < t) (hc : ¬ (2*(6*t)-1).Prime) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
      (6*t)^2 = a+b) ↔
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ (6*t)^2 = a+b := by
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    rcases fdCases ha with pa | ⟨u,rfl⟩ <;>
      rcases fdCases hb with pb | ⟨v,rfl⟩
    · exact ⟨a,b,pa,pb,he⟩
    · exact (hc (mixed (by omega) pa he)).elim
    · exact (hc (mixed (by omega) pb (he.trans (Nat.add_comm ..)))).elim
    · exact (noSquares he ha).elim
  · rintro ⟨a,b,pa,pb,he⟩
    exact ⟨a,b,primeFD pa,primeFD pb,he⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem base_of_divisor {r p e : ℕ} (hr : r.Prime)
    (hp : p.Prime) (h : r ∣ p^e) : r = p :=
  ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow h)).resolve_left hr.ne_one

theorem s2 (B : ℕ) :
    ∃ n : ℕ, Even n ∧ 4 ≤ n ∧
      ∀ a b : ℕ, 2 ≤ a → a ≤ B → n = a + b →
        ¬ IsFermiDiracPrime b := by
  let F := (B+2).factorial
  have hF : 0 < F := Nat.factorial_pos _
  refine ⟨4*F^2, ⟨2*F^2, by ring⟩, ?_, ?_⟩
  · have h : 0 < F^2 := pow_pos hF _
    omega
  · intro a b ha hab he hf
    have hdvd : a ∣ F := Nat.dvd_factorial (by omega) (by omega : a ≤ B+2)
    obtain ⟨d, hd⟩ := hdvd
    have hdpos : d ≠ 0 := by
      intro hz
      simp [hz] at hd
      omega
    let x := 4*a*d^2
    have hx : 4 ≤ x := by
      have hh : 0 < a*d^2 := Nat.mul_pos (by omega) (pow_pos (by omega) _)
      dsimp [x]
      nlinarith
    have hsucc : x - 1 + 1 = x := by omega
    have hb : b = a*(x-1) := by
      have hn : 4*F^2 = a*x := by rw [hd]; dsimp [x]; ring
      have hh := congrArg (fun z : ℕ => a*z) hsucc
      simp only [Nat.mul_add, Nat.mul_one] at hh
      omega
    obtain ⟨p,k,hp,hpow⟩ := hf
    let r := a.minFac
    let s := (x-1).minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hs : s.Prime := Nat.minFac_prime (by omega)
    have hra : r ∣ a := Nat.minFac_dvd _
    have hsc : s ∣ x-1 := Nat.minFac_dvd _
    have hrb : r ∣ b := hb ▸ dvd_mul_of_dvd_left hra _
    have hsb : s ∣ b := hb ▸ dvd_mul_of_dvd_right hsc _
    rw [hpow] at hrb hsb
    have hrs : r = s :=
      (base_of_divisor hr hp hrb).trans (base_of_divisor hs hp hsb).symm
    have hrx : r ∣ x := by
      have h : x = a*(4*d^2) := by dsimp [x]; ring
      rw [h]
      exact dvd_mul_of_dvd_left hra _
    have hrc : r ∣ x-1 := hrs ▸ hsc
    have hone := Nat.dvd_sub hrx hrc
    rw [show x - (x-1) = 1 by omega] at hone
    exact hr.ne_one (Nat.dvd_one.mp hone)

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem evenFDsqMod {u : ℕ} (hu : 2 ∣ u)
    (hf : IsFermiDiracPrime (u^2)) : u^2 % 3 = 1 := by
  obtain ⟨p,k,hp,he⟩ := hf
  have hd : 2 ∣ u^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left hu _
  rw [he] at hd
  have hbase := base_of_divisor Nat.prime_two hp hd
  subst p
  have hn : ¬ 3 ∣ u := by
    intro hh
    have h3 : 3 ∣ u^2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left hh _
    rw [he] at h3
    have := base_of_divisor Nat.prime_three Nat.prime_two h3
    omega
  rw [Nat.pow_mod]
  rcases (show u % 3 = 1 ∨ u % 3 = 2 by omega) with h | h <;>
    rw [h] <;> decide

private theorem noEvenTargetSquares {m u v : ℕ} (hm : Even m)
    (he : m^2 = u^2 + v^2)
    (hu : IsFermiDiracPrime (u^2)) (hv : IsFermiDiracPrime (v^2)) :
    False := by
  obtain ⟨t, rfl⟩ := hm
  have h4 : (t+t)^2 % 4 = 0 := by
    rw [show (t+t)^2 = 4*t^2 by ring]
    simp
  rw [he, Nat.add_mod, Nat.pow_mod u, Nat.pow_mod v] at h4
  have tab : ∀ i j : Fin 4,
      ((i.val^2 % 4) + (j.val^2 % 4)) % 4 = 0 →
      2 ∣ i.val ∧ 2 ∣ j.val := by decide
  obtain ⟨h1,h2⟩ := tab ⟨u%4, by omega⟩ ⟨v%4, by omega⟩ h4
  change 2 ∣ u%4 at h1
  change 2 ∣ v%4 at h2
  have eq := congrArg (fun z : ℕ => z % 3) he
  change (t+t)^2 % 3 = (u^2 + v^2) % 3 at eq
  rw [Nat.add_mod (u^2), evenFDsqMod (by omega) hu,
    evenFDsqMod (by omega) hv, Nat.pow_mod (t+t)] at eq
  have tab3 : ∀ i : Fin 3, i.val^2 % 3 ≠ (1+1)%3 := by decide
  exact tab3 ⟨(t+t)%3, by omega⟩ eq

private theorem mixedRoot {m u p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (he : m^2 = p + u^2) : u = m-1 := by
  have hlt : u < m := by
    by_contra! h
    have := Nat.mul_self_le_mul_self h
    nlinarith [hp.pos]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
  have fac : p = d*(m+u) := by rw [hd] at he ⊢; nlinarith
  have dv : m+u ∣ p := ⟨d, by rw [fac, Nat.mul_comm]⟩
  have eq := ((Nat.dvd_prime hp).mp dv).resolve_left (by omega)
  by_contra hn
  have hh : 2 ≤ d := by omega
  have := Nat.mul_le_mul_right (m+u) hh
  omega

theorem s3 (m : ℕ) (hm : Even m) (hl : 2 ≤ m) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ m^2 = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m^2 = p+q) ∨
      ((2*m-1).Prime ∧ IsFermiDiracPrime ((m-1)^2)) := by
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    rcases fdCases ha with pa | ⟨u,rfl⟩ <;>
      rcases fdCases hb with pb | ⟨v,rfl⟩
    · exact Or.inl ⟨a,b,pa,pb,he⟩
    · exact Or.inr ⟨mixed hl pa he, mixedRoot hl pa he ▸ hb⟩
    · have e := he.trans (Nat.add_comm ..)
      exact Or.inr ⟨mixed hl pb e, mixedRoot hl pb e ▸ ha⟩
    · exact (noEvenTargetSquares hm he ha hb).elim
  · rintro (⟨p,q,hp,hq,he⟩ | ⟨hp,hf⟩)
    · exact ⟨p,q,primeFD hp,primeFD hq,he⟩
    · refine ⟨2*m-1,(m-1)^2,primeFD hp,hf,?_⟩
      have h : m = (m-1)+1 := by omega
      have h' : 2*m-1 = 2*(m-1)+1 := by omega
      rw [h']
      conv_lhs => rw [h]
      ring

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem fdSquareIff (x : ℕ) (hx : 2 ≤ x) :
    IsFermiDiracPrime (x^2) ↔ IsFermiDiracPrime x := by
  constructor
  · rintro ⟨p,k,hp,he⟩
    cases k with
    | zero =>
      have eq : x*x = p := by simpa [pow_two] using he
      have dv : x ∣ p := ⟨x,eq.symm⟩
      have h := ((Nat.dvd_prime hp).mp dv).resolve_left (by omega)
      nlinarith
    | succ k =>
      rw [pow_succ 2 k, pow_mul] at he
      refine ⟨p,k,hp,?_⟩
      rcases lt_trichotomy x (p^(2^k)) with h | h | h
      · nlinarith [Nat.mul_self_lt_mul_self h]
      · exact h
      · nlinarith [Nat.mul_self_lt_mul_self h]
  · rintro ⟨p,k,hp,rfl⟩
    exact ⟨p,k+1,hp,by rw [pow_succ 2 k, pow_mul]⟩

theorem s4 (x : ℕ) (hx : 3 ≤ x) (hev : Even (x+1)) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
      (x+1)^2 = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (x+1)^2 = p+q) ∨
    ((2*x+1).Prime ∧ (x.Prime ∨ ∃ k : ℕ, x = 3^(2^k))) := by
  rw [s3 (x+1) hev (by omega), show 2*(x+1)-1 = 2*x+1 by omega,
    show x+1-1 = x by omega, fdSquareIff x (by omega)]
  constructor
  · rintro (h | ⟨hp,hf⟩)
    · exact Or.inl h
    refine Or.inr ⟨hp,?_⟩
    rcases fdCases hf with h | ⟨u,hu⟩
    · exact Or.inl h
    right
    have res : x % 3 = 0 ∨ x % 3 = 1 := by
      rw [hu, Nat.pow_mod]
      have tab : ∀ i : Fin 3, i.val^2 % 3 = 0 ∨ i.val^2 % 3 = 1 := by decide
      exact tab ⟨u%3,by omega⟩
    have hd : 3 ∣ x := by
      rcases res with h | h
      · omega
      · have dv : 3 ∣ 2*x+1 := by omega
        have := (Nat.dvd_prime hp).mp dv
        omega
    obtain ⟨p,k,hp',he⟩ := hf
    rw [he] at hd
    have eq := base_of_divisor Nat.prime_three hp' hd
    exact ⟨k,eq ▸ he⟩
  · rintro (h | ⟨hp,h | ⟨k,he⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hp,primeFD h⟩
    · exact Or.inr ⟨hp,3,k,Nat.prime_three,he⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem pow3Residues (j : ℕ) :
    3^(2^(j+1)) % 8 = 1 ∧ 3^(2^(j+2)) % 5 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    constructor
    · rw [pow_succ 2 (j+1), pow_mul, Nat.pow_mod, ih.1]
    · rw [pow_succ 2 (j+2), pow_mul, Nat.pow_mod, ih.2]

private theorem threeSide {t a b : ℕ} (ht : 0 < t)
    (he : 840*t+16 = a+b) (hd : 3 ∣ a)
    (ha : IsFermiDiracPrime a) (hb : IsFermiDiracPrime b) :
    a.Prime ∧ b.Prime := by
  obtain ⟨p,k,hp,eq⟩ := ha
  rw [eq] at hd
  have hbase := base_of_divisor Nat.prime_three hp hd
  subst p
  have residues : a % 8 = 3 ∨ a % 8 = 1 := by
    rw [eq]
    cases k with
    | zero => decide
    | succ j => exact Or.inr (pow3Residues j).1
  have pb : b.Prime := by
    rcases fdCases hb with pb | ⟨v,hv⟩
    · exact pb
    · have tab : ∀ i : Fin 8, i.val^2 % 8 = 0 ∨
          i.val^2 % 8 = 1 ∨ i.val^2 % 8 = 4 := by decide
      have h := tab ⟨v%8,by omega⟩
      change (v%8)^2 % 8 = 0 ∨ (v%8)^2 % 8 = 1 ∨
        (v%8)^2 % 8 = 4 at h
      rw [← Nat.pow_mod] at h
      omega
  refine ⟨?_,pb⟩
  cases k with
  | zero => simpa [eq] using Nat.prime_three
  | succ j =>
    cases j with
    | zero =>
      norm_num at eq
      have dv : 7 ∣ b := by omega
      have := (Nat.dvd_prime pb).mp dv
      omega
    | succ j =>
      have h5 : a % 5 = 1 := eq ▸ (pow3Residues j).2
      have h8 : a % 8 = 1 := eq ▸ (pow3Residues (j+1)).1
      have dv : 5 ∣ b := by omega
      have := (Nat.dvd_prime pb).mp dv
      omega

theorem s5 (t a b : ℕ) (ht : 0 < t) (he : 840*t+16 = a+b)
    (ha : IsFermiDiracPrime a) (hb : IsFermiDiracPrime b) :
    a.Prime ∧ b.Prime := by
  have splitSq (u : ℕ) : u^2 % 3 = 0 ∨ u^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have tab : ∀ i : Fin 3, i.val^2 % 3 = 0 ∨ i.val^2 % 3 = 1 := by decide
    exact tab ⟨u%3,by omega⟩
  by_cases h : 3 ∣ a
  · exact threeSide ht he h ha hb
  by_cases h' : 3 ∣ b
  · exact (threeSide ht (he.trans (Nat.add_comm ..)) h' hb ha).symm
  constructor
  · rcases fdCases ha with pa | ⟨u,hu⟩
    · exact pa
    · have := splitSq u
      omega
  · rcases fdCases hb with pb | ⟨v,hv⟩
    · exact pb
    · have := splitSq v
      omega

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem offsetNotPrime {K m p d : ℕ}
    (he : m * K.factorial = p + d)
    (hd : 2 ≤ d) (hk : d ≤ K) (hlt : d < p) : ¬ p.Prime := by
  intro hp
  have hF : d ∣ K.factorial := Nat.dvd_factorial (by omega) hk
  have hm : d ∣ m * K.factorial := dvd_mul_of_dvd_right hF m
  have hh := Nat.dvd_sub hm (dvd_refl d)
  rw [show m * K.factorial - d = p by omega] at hh
  have := (Nat.dvd_prime hp).mp hh
  omega

theorem s6 (B : ℕ) :
    ∃ T : ℕ, 0 < T ∧ ∀ j ≤ B, ∀ a b : ℕ,
      840*(T+j)+16 = a+b →
      IsFermiDiracPrime a → IsFermiDiracPrime b →
      a.Prime ∧ b.Prime ∧ B < a ∧ B < b ∧
        (a+B < b ∨ b+B < a) := by
  let K := 4000*(B+1)
  let F := K.factorial
  have hK : 0 < K := by dsimp [K]; omega
  have hF : K ≤ F :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial hK (le_refl K))
  have hKe : K = 4000*(B+1) := rfl
  let T := F-(2*B+1)
  have ht : T + (2*B+1) = F := by dsimp [T]; omega
  refine ⟨T, by omega, ?_⟩
  intro j hj a b he ha hb
  obtain ⟨pa,pb⟩ := s5 (T+j) a b (by omega) he ha hb
  have endGap (x y : ℕ) (hy : y.Prime) (hs : 840*(T+j)+16 = x+y) :
      B < x := by
    by_contra! hx
    let d := 840*F-y
    have eq : 840*F = y+d := by dsimp [d]; omega
    exact offsetNotPrime (K := K) (m := 840) eq
      (by omega) (by omega) (by omega) hy
  refine ⟨pa,pb,endGap a b pb he,endGap b a pa (by omega),?_⟩
  by_contra! hn
  let d := 420*F-a
  have eq : 420*F = a+d := by dsimp [d]; omega
  exact offsetNotPrime (K := K) (m := 420) eq
    (by omega) (by omega) (by omega) pa

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s7 (B : ℕ) :
    ∃ x : ℕ, B < x ∧ IsFermiDiracPrime x ∧
      ∀ a b : ℕ, IsFermiDiracPrime a → IsFermiDiracPrime b →
        2*x = a+b →
        (a = x ∧ b = x) ∨ a+B < x ∨ b+B < x := by
  classical
  obtain ⟨n, _, hn, gap⟩ := s2 (B+2)
  have hlarge : B+2 < n := by
    by_contra! h
    exact gap (n-2) 2 (by omega) (by omega) (by omega)
      (primeFD Nat.prime_two)
  let P := fun z : ℕ => n ≤ z+(B+2) ∧ IsFermiDiracPrime z
  have hex : ∃ z, P z := by
    obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes n
    exact ⟨p, by change n ≤ p+(B+2) ∧ IsFermiDiracPrime p
                 exact ⟨by omega, primeFD pp⟩⟩
  let x := Nat.find hex
  have hx : n ≤ x+(B+2) ∧ IsFermiDiracPrime x := Nat.find_spec hex
  have hright : n ≤ x+1 := by
    by_contra! h
    exact gap (n-x) x (by omega) (by omega) (by omega) hx.2
  have below (y : ℕ) (hy : IsFermiDiracPrime y) (hlt : y < x) :
      y+B < x := by
    by_contra! h
    have hP : P y := ⟨by omega, hy⟩
    have hmin : x ≤ y := Nat.find_min' hex hP
    omega
  refine ⟨x, by omega, hx.2, ?_⟩
  intro a b ha hb he
  rcases lt_trichotomy a x with h | h | h
  · exact Or.inr (Or.inl (below a ha h))
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr (Or.inr (below b hb (by omega)))

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem geomWitness9 (c j : ℕ) (hc : 1 ≤ c) :
    ∃ d : ℕ, c^j = (c-1)*d+1 := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d*c+1, ?_⟩
    rw [pow_succ, hd]
    have h : c-1+1 = c := by omega
    nlinarith

theorem s9 (c k a b : ℕ) (hc : 4 ≤ c) (hev : Even c)
    (he : (c^(k+2))^2 = a+b)
    (ha : IsFermiDiracPrime a) (hb : IsFermiDiracPrime b) :
    a.Prime ∧ b.Prime := by
  let m := c^(k+2)
  change m^2 = a+b at he
  obtain ⟨t, ht⟩ := hev
  have hm : m = 4*(c^k*t^2) := by
    dsimp [m]
    rw [pow_add]
    conv_lhs => rw [ht]
    rw [ht]
    ring
  have hpos : 0 < c^k := pow_pos (by omega) _
  have hbig : c < m := by
    change c < c^(k+2)
    rw [pow_add]
    have hh := Nat.mul_le_mul_right (c^2) (show 1 ≤ c^k by omega)
    nlinarith
  have hEven : Even m := ⟨2*(c^k*t^2), by omega⟩
  have hn : ¬ IsFermiDiracPrime (m-1) := by
    intro hf
    rcases fdCases hf with hp | ⟨v,hv⟩
    · obtain ⟨d,hd⟩ := geomWitness9 c (k+2) (by omega)
      change m = (c-1)*d+1 at hd
      have dv : c-1 ∣ m-1 := ⟨d, by omega⟩
      have := (Nat.dvd_prime hp).mp dv
      omega
    · have tab : ∀ i : Fin 4, i.val^2 % 4 ≠ 3 := by decide
      have hh : (v%4)^2 % 4 ≠ 3 := tab ⟨v%4, by omega⟩
      rw [← Nat.pow_mod] at hh
      omega
  have bad (u p : ℕ) (hp : p.Prime) (hf : IsFermiDiracPrime (u^2))
      (eq : m^2 = p+u^2) : False := by
    have hu := mixedRoot (by omega : 2 ≤ m) hp eq
    rw [hu] at hf
    exact hn ((fdSquareIff (m-1) (by omega)).mp hf)
  rcases fdCases ha with pa | ⟨u,rfl⟩ <;>
    rcases fdCases hb with pb | ⟨v,rfl⟩
  · exact ⟨pa,pb⟩
  · exact (bad v a pa hb he).elim
  · exact (bad u b pb ha (he.trans (Nat.add_comm ..))).elim
  · exact (noEvenTargetSquares hEven he ha hb).elim

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem side12 (t a b : ℕ) (he : 120*t+16 = a+b)
    (hd : 3 ∣ a) (ha : IsFermiDiracPrime a) (hb : IsFermiDiracPrime b) :
    (a.Prime ∧ b.Prime) ∨ (a = 9 ∧ b.Prime) := by
  obtain ⟨p,k,hp,eq⟩ := ha
  rw [eq] at hd
  have hbase := base_of_divisor Nat.prime_three hp hd
  subst p
  have res : a % 8 = 3 ∨ a % 8 = 1 := by
    rw [eq]
    cases k with
    | zero => decide
    | succ j => exact Or.inr (pow3Residues j).1
  have pb : b.Prime := by
    rcases fdCases hb with h | ⟨u,hu⟩
    · exact h
    · have tab : ∀ i : Fin 8, i.val^2 % 8 = 0 ∨
          i.val^2 % 8 = 1 ∨ i.val^2 % 8 = 4 := by decide
      have h := tab ⟨u%8,by omega⟩
      change (u%8)^2 % 8 = 0 ∨ (u%8)^2 % 8 = 1 ∨
        (u%8)^2 % 8 = 4 at h
      rw [← Nat.pow_mod] at h
      omega
  cases k with
  | zero => exact Or.inl ⟨by simpa [eq] using Nat.prime_three,pb⟩
  | succ j =>
    cases j with
    | zero => exact Or.inr ⟨by norm_num at eq; exact eq,pb⟩
    | succ j =>
      have h5 : a % 5 = 1 := eq ▸ (pow3Residues j).2
      have h8 : a % 8 = 1 := eq ▸ (pow3Residues (j+1)).1
      have dv : 5 ∣ b := by omega
      have := (Nat.dvd_prime pb).mp dv
      omega

theorem s12 (t : ℕ) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
      120*t+16 = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 120*t+16 = p+q) ∨
      (120*t+7).Prime := by
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    have finish (x y : ℕ) (hs : 120*t+16 = x+y)
        (h : (x.Prime ∧ y.Prime) ∨ (x = 9 ∧ y.Prime)) :
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 120*t+16 = p+q) ∨
          (120*t+7).Prime := by
      rcases h with ⟨px,py⟩ | ⟨hx,py⟩
      · exact Or.inl ⟨x,y,px,py,hs⟩
      · exact Or.inr ((show y = 120*t+7 by omega) ▸ py)
    by_cases da : 3 ∣ a
    · exact finish a b he (side12 t a b he da ha hb)
    by_cases db : 3 ∣ b
    · have hs := he.trans (Nat.add_comm a b)
      exact finish b a hs (side12 t b a hs db hb ha)
    have sq (u : ℕ) : u^2 % 3 = 0 ∨ u^2 % 3 = 1 := by
      rw [Nat.pow_mod]
      have tab : ∀ i : Fin 3, i.val^2 % 3 = 0 ∨ i.val^2 % 3 = 1 := by decide
      exact tab ⟨u%3,by omega⟩
    left
    refine ⟨a,b,?_,?_,he⟩
    · rcases fdCases ha with h | ⟨u,hu⟩
      · exact h
      · have := sq u
        omega
    · rcases fdCases hb with h | ⟨u,hu⟩
      · exact h
      · have := sq u
        omega
  · rintro (⟨p,q,hp,hq,he⟩ | h)
    · exact ⟨p,q,primeFD hp,primeFD hq,he⟩
    · exact ⟨9,120*t+7,⟨3,1,Nat.prime_three,by decide⟩,primeFD h,by omega⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s14 (t : ℕ) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
      120*t+46 = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 120*t+46 = p+q) ∨
      (120*t+37).Prime ∨ ∃ j : ℕ, 120*t+46 = 5+3^(2^(j+2)) := by
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    have side (x y : ℕ) (hx : IsFermiDiracPrime x)
        (hy : IsFermiDiracPrime y) (hd : 3 ∣ x)
        (hs : 120*t+46 = x+y) :
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 120*t+46 = p+q) ∨
          (120*t+37).Prime ∨ ∃ j : ℕ, 120*t+46 = 5+3^(2^(j+2)) := by
      obtain ⟨p,k,hp,eq⟩ := hx
      rw [eq] at hd
      have hbase := base_of_divisor Nat.prime_three hp hd
      subst p
      have res : x % 8 = 3 ∨ x % 8 = 1 := by
        rw [eq]
        cases k with
        | zero => decide
        | succ i => exact Or.inr (pow3Residues i).1
      have py : y.Prime := by
        rcases fdCases hy with h | ⟨v,hv⟩
        · exact h
        · have tab : ∀ i : Fin 8, i.val^2 % 8 = 0 ∨
              i.val^2 % 8 = 1 ∨ i.val^2 % 8 = 4 := by decide
          have hh := tab ⟨v%8,by omega⟩
          change (v%8)^2 % 8 = 0 ∨ (v%8)^2 % 8 = 1 ∨
            (v%8)^2 % 8 = 4 at hh
          rw [← Nat.pow_mod] at hh
          omega
      cases k with
      | zero =>
        exact Or.inl ⟨x,y,by simpa [eq] using Nat.prime_three,py,hs⟩
      | succ i =>
        cases i with
        | zero =>
          norm_num at eq
          exact Or.inr (Or.inl ((show y = 120*t+37 by omega) ▸ py))
        | succ j =>
          have h5 : x % 5 = 1 := eq ▸ (pow3Residues j).2
          have dv : 5 ∣ y := by omega
          have hh := (Nat.dvd_prime py).mp dv
          exact Or.inr (Or.inr ⟨j,by omega⟩)
    by_cases da : 3 ∣ a
    · exact side a b ha hb da he
    by_cases db : 3 ∣ b
    · exact side b a hb ha db (he.trans (Nat.add_comm ..))
    have sq (v : ℕ) : v^2 % 3 = 0 ∨ v^2 % 3 = 1 := by
      rw [Nat.pow_mod]
      have tab : ∀ i : Fin 3, i.val^2 % 3 = 0 ∨ i.val^2 % 3 = 1 := by decide
      exact tab ⟨v%3,by omega⟩
    left
    refine ⟨a,b,?_,?_,he⟩
    · rcases fdCases ha with h | ⟨v,hv⟩
      · exact h
      · have := sq v
        omega
    · rcases fdCases hb with h | ⟨v,hv⟩
      · exact h
      · have := sq v
        omega
  · rintro (⟨p,q,hp,hq,he⟩ | hp | ⟨j,he⟩)
    · exact ⟨p,q,primeFD hp,primeFD hq,he⟩
    · exact ⟨9,120*t+37,⟨3,1,Nat.prime_three,by decide⟩,primeFD hp,by omega⟩
    · exact ⟨5,3^(2^(j+2)),primeFD (by decide),⟨3,j+2,Nat.prime_three,rfl⟩,he⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s15 (n : ℕ) (hn : 16 ≤ n) (hr : n % 15 = 1) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∨
    IsFermiDiracPrime (n-3) ∨ IsFermiDiracPrime (n-9) ∨
    ∃ i j : ℕ, n = 3^(2^(i+2)) + 5^(2^(j+1)) := by
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    have side (x y : ℕ) (hx : IsFermiDiracPrime x)
        (hy : IsFermiDiracPrime y) (hd : 3 ∣ x) (hs : n = x+y) :
        IsFermiDiracPrime (n-3) ∨ IsFermiDiracPrime (n-9) ∨
        ∃ i j : ℕ, n = 3^(2^(i+2)) + 5^(2^(j+1)) := by
      obtain ⟨p,k,hp,eq⟩ := hx
      have dv := hd
      rw [eq] at dv
      have hbase := base_of_divisor Nat.prime_three hp dv
      subst p
      cases k with
      | zero =>
        norm_num at eq
        exact Or.inl ((show y = n-3 by omega) ▸ hy)
      | succ k =>
        cases k with
        | zero =>
          norm_num at eq
          exact Or.inr (Or.inl ((show y = n-9 by omega) ▸ hy))
        | succ i =>
          have h5 : x % 5 = 1 := eq ▸ (pow3Residues i).2
          have dy : 5 ∣ y := by omega
          obtain ⟨q,l,hq,ey⟩ := hy
          rw [ey] at dy
          have hq5 := base_of_divisor (by decide : Nat.Prime 5) hq dy
          subst q
          cases l with
          | zero =>
            norm_num at ey
            omega
          | succ j =>
            exact Or.inr (Or.inr ⟨i,j,by rw [hs,eq,ey]⟩)
    by_cases da : 3 ∣ a
    · exact Or.inr (side a b ha hb da he)
    by_cases db : 3 ∣ b
    · exact Or.inr (side b a hb ha db (he.trans (Nat.add_comm ..)))
    have sq (v : ℕ) : v^2 % 3 = 0 ∨ v^2 % 3 = 1 := by
      rw [Nat.pow_mod]
      have tab : ∀ i : Fin 3, i.val^2 % 3 = 0 ∨ i.val^2 % 3 = 1 := by decide
      exact tab ⟨v%3,by omega⟩
    left
    refine ⟨a,b,?_,?_,he⟩
    · rcases fdCases ha with h | ⟨v,hv⟩
      · exact h
      · have := sq v
        omega
    · rcases fdCases hb with h | ⟨v,hv⟩
      · exact h
      · have := sq v
        omega
  · rintro (⟨p,q,hp,hq,he⟩ | h | h | ⟨i,j,he⟩)
    · exact ⟨p,q,primeFD hp,primeFD hq,he⟩
    · exact ⟨3,n-3,primeFD Nat.prime_three,h,by omega⟩
    · exact ⟨9,n-9,⟨3,1,Nat.prime_three,by decide⟩,h,by omega⟩
    · exact ⟨_,_,⟨3,i+2,Nat.prime_three,rfl⟩,⟨5,j+1,by decide,rfl⟩,he⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s16 (m : ℕ) (hm : 4 < m) (hev : Even m) (h3 : ¬ 3 ∣ m) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ m^2 = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m^2 = p+q) ∨
      ((2*m-1).Prime ∧ ∃ j : ℕ, m = 3^(2^(j+1))+1) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  change Even (x+1) at hev
  change ¬ 3 ∣ x+1 at h3
  rw [s4 x (by omega) hev]
  have e : 2*(x+1)-1 = 2*x+1 := by omega
  simp only [Nat.succ_eq_add_one, e]
  constructor
  · rintro (g | ⟨hp, hx | ⟨k,hx⟩⟩)
    · exact Or.inl g
    · have r := Nat.mod_add_div x 3
      have lt := Nat.mod_lt x (by decide : 0 < 3)
      rcases (show x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 by omega) with h | h | h
      · have d : 3 ∣ x := ⟨x/3, by omega⟩
        have := (Nat.dvd_prime hx).mp d
        omega
      · have d : 3 ∣ 2*x+1 := ⟨2*(x/3)+1, by omega⟩
        have := (Nat.dvd_prime hp).mp d
        omega
      · exact (h3 ⟨x/3+1, by omega⟩).elim
    · cases k with
      | zero => norm_num at hx; omega
      | succ j => exact Or.inr ⟨hp,j,congrArg (· + 1) hx⟩
  · rintro (g | ⟨hp,j,hj⟩)
    · exact Or.inl g
    · exact Or.inr ⟨hp,Or.inr ⟨j+1,by omega⟩⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s17 (k a b : ℕ) (ha : IsFermiDiracPrime a)
    (hb : IsFermiDiracPrime b) (he : 2 * 3^(2^(k+1)) = a+b) :
    a.Prime ∨ b.Prime ∨
      (a = 3^(2^(k+1)) ∧ b = 3^(2^(k+1))) := by
  let N : ℕ := 3^(2^(k+1))
  change 2*N = a+b at he
  have ep : 0 < (2:ℕ)^(k+1) := pow_pos (by decide) _
  have big : 3 ≤ N := by
    change 3 ≤ 3^(2^(k+1))
    calc
      3 = (3:ℕ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)
  have dn : 3 ∣ N := by
    dsimp [N]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ep)
    rw [hj,pow_succ]
    exact dvd_mul_left _ _
  have mono (i j : ℕ) (h : i ≤ j) :
      (3:ℕ)^(2^i) ≤ 3^(2^j) :=
    pow_le_pow_right₀ (by decide)
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h)
  have cap (x : ℕ) (hx : IsFermiDiracPrime x) (hd : 3 ∣ x)
      (hle : x ≤ 2*N) : x ≤ N := by
    obtain ⟨p,l,hp,eq⟩ := hx
    rw [eq] at hd
    have base := base_of_divisor Nat.prime_three hp hd
    subst p
    by_cases hl : l ≤ k+1
    · rw [eq]
      exact mono _ _ hl
    · have h := mono ((k+1)+1) l (by omega)
      rw [pow_succ 2 (k+1), pow_mul, ← eq] at h
      change N^2 ≤ x at h
      nlinarith [Nat.mul_le_mul_right N big]
  rcases fdCases ha with pa | ⟨u,hu⟩
  · exact Or.inl pa
  rcases fdCases hb with pb | ⟨v,hv⟩
  · exact Or.inr (Or.inl pb)
  have sq (w : ℕ) : w^2 % 3 = 0 ∨ w^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have tab : ∀ i : Fin 3, i.val^2 % 3 = 0 ∨ i.val^2 % 3 = 1 := by decide
    exact tab ⟨w%3,by omega⟩
  have su := sq u
  have sv := sq v
  have la := cap a ha (by omega) (by omega)
  have lb := cap b hb (by omega) (by omega)
  exact Or.inr (Or.inr ⟨by change a = N; omega, by change b = N; omega⟩)

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem hole19 {M d y : ℕ} (hd : 2 ≤ d) (hy : d < y)
    (he : M = y+d) (dv : d^2 ∣ M) : ¬ IsFermiDiracPrime y := by
  rintro ⟨p,k,hp,ey⟩
  obtain ⟨c,hc⟩ := dv
  rw [pow_two, Nat.mul_assoc] at hc
  have pos : 1 ≤ d*c := by
    by_contra! h
    rw [show d*c = 0 by omega, Nat.mul_zero] at hc
    omega
  let z := d*c-1
  have hz : z+1 = d*c := by dsimp [z]; omega
  have hh := congrArg (d * ·) hz
  simp only [Nat.mul_add, Nat.mul_one] at hh
  have fac : y = d*z := by omega
  have hz2 : 2 ≤ z := by
    by_contra! h
    have le := Nat.mul_le_mul_left d (show z ≤ 1 by omega)
    rw [Nat.mul_one] at le
    omega
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (n := d) (by omega)
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd (n := z) (by omega)
  have qy : q ∣ y := fac ▸ dvd_mul_of_dvd_left dq z
  have ry : r ∣ y := fac ▸ dvd_mul_of_dvd_right dr d
  rw [ey] at qy ry
  have hq' := base_of_divisor hq hp qy
  have hr' := base_of_divisor hr hp ry
  have qz : q ∣ z := (show r = q by omega) ▸ dr
  have qs : q ∣ z+1 := hz ▸ dvd_mul_of_dvd_left dq c
  have q1 : q ∣ 1 := by simpa using Nat.dvd_sub qs qz
  have := Nat.le_of_dvd (by decide : 0 < 1) q1
  have := hq.two_le
  omega

theorem s19 (B : ℕ) :
    ∃ S : ℕ, B < S ∧ ∀ j ≤ B, ∀ a b : ℕ,
      2*(S+j) = a+b → IsFermiDiracPrime a → IsFermiDiracPrime b →
      ∀ i ≤ 6, 6*(a+B) < i*(2*(S+j)) ∨ i*(2*(S+j))+6*B < 6*a := by
  let K := 100*(B+1)
  let F := K.factorial
  let M := F^2
  have hk : K = 100*(B+1) := rfl
  have hf : K ≤ F := Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.dvd_factorial (by omega) (le_refl K))
  have hm : K ≤ M := by
    dsimp [M]
    nlinarith [Nat.mul_le_mul_left F (show 1 ≤ F by omega)]
  let T := M-6*(B+1)
  have ht : T+6*(B+1) = M := by dsimp [T]; omega
  refine ⟨3*T,by omega,?_⟩
  intro j hj a b he ha hb
  let n := 2*(3*T+j)
  have hn : n = 6*T+2*j := by dsimp [n]; omega
  change n = a+b at he
  have avoid (i y : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 6)
      (fy : IsFermiDiracPrime y) :
      6*(y+B) < i*n ∨ i*n+6*B < 6*y := by
    by_contra! near
    let d := i*M-y
    have bounds : i*M = y+d ∧ 2 ≤ d ∧ d ≤ K ∧ d < y := by
      dsimp [d]
      interval_cases i <;> omega
    have div : d^2 ∣ M :=
      pow_dvd_pow_of_dvd (Nat.dvd_factorial (by omega : 0 < d) bounds.2.2.1) 2
    exact hole19 bounds.2.1 bounds.2.2.2 bounds.1
      (dvd_mul_of_dvd_right div i) fy
  intro i hi
  change 6*(a+B) < i*n ∨ i*n+6*B < 6*a
  by_cases iz : i = 0
  · subst i
    have h := avoid 6 b (by decide) (by decide) hb
    omega
  · exact avoid i a (by omega) hi ha

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s20 {n a b c d : ℕ} (hn : 3 ∣ n)
    (hab : n = a+b) (hcd : n = c+d) (ho : a ≤ b) (ho' : c ≤ d)
    (ha : IsFermiDiracPrime a) (hb : IsFermiDiracPrime b)
    (hc : IsFermiDiracPrime c) (hd : IsFermiDiracPrime d)
    (na : ¬ a.Prime) (nb : ¬ b.Prime) (nc : ¬ c.Prime) (nd : ¬ d.Prime) :
    a = c ∧ b = d := by
  have sq (w : ℕ) : w^2 % 3 = 0 ∨ w^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have tab : ∀ i : Fin 3, i.val^2 % 3 = 0 ∨ i.val^2 % 3 = 1 := by decide
    exact tab ⟨w%3,by omega⟩
  have top (x y : ℕ) (he : n = x+y)
      (fx : IsFermiDiracPrime x) (fy : IsFermiDiracPrime y)
      (nx : ¬ x.Prime) (ny : ¬ y.Prime) : ∃ e : ℕ, y = 3^e := by
    obtain ⟨u,hu⟩ := (fdCases fx).resolve_left nx
    obtain ⟨v,hv⟩ := (fdCases fy).resolve_left ny
    have su := sq u
    have sv := sq v
    have dy : 3 ∣ y := by omega
    obtain ⟨p,k,hp,hy⟩ := fy
    rw [hy] at dy
    have eq := base_of_divisor Nat.prime_three hp dy
    subst p
    exact ⟨_,hy⟩
  obtain ⟨i,hi⟩ := top a b hab ha hb na nb
  obtain ⟨j,hj⟩ := top c d hcd hc hd nc nd
  have gap (s t : ℕ) (hlt : s < t) : 2*3^s < 3^t := by
    have h : (3:ℕ)^(s+1) ≤ 3^t := pow_le_pow_right₀ (by decide) hlt
    rw [pow_succ] at h
    have hp : 0 < (3:ℕ)^s := pow_pos (by decide) _
    omega
  rcases lt_trichotomy i j with h | h | h
  · have := gap i j
    omega
  · subst j
    omega
  · have := gap j i
    omega

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s22 {m r : ℕ} (hm : 4 < m) (hlt : m < r)
    (em : Even m) (er : Even r) (dm : ¬ 3 ∣ m) (dr : ¬ 3 ∣ r)
    (fm : ∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ m^2 = a+b)
    (fr : ∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ r^2 = a+b)
    (gm : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m^2 = p+q)
    (gr : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r^2 = p+q) :
    (m-1)^2 + 1 ≤ r := by
  obtain ⟨_, i, hi⟩ := ((s16 m hm em dm).mp fm).resolve_left gm
  obtain ⟨_, j, hj⟩ := ((s16 r (by omega) er dr).mp fr).resolve_left gr
  let f (k : ℕ) : ℕ := 3^(2^(k+1))
  change m = f i + 1 at hi
  change r = f j + 1 at hj
  have mono : Monotone f := by
    intro a b hab
    exact pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ))
      (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (Nat.add_le_add_right hab 1))
  have hij : i < j := by
    by_contra! h
    have := mono h
    omega
  have step : f (i+1) = (f i)^2 := by
    dsimp [f]
    rw [pow_succ 2 (i+1), pow_mul]
  have bound := mono (show i+1 ≤ j by omega)
  rw [step] at bound
  rw [show m-1 = f i by omega]
  omega

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem block24 {B K F d m a b : ℕ}
    (hF : 0 < F) (hd : B+3 ≤ d) (hk : d^2 ≤ K)
    (divs : ∀ s, 2 ≤ s → s ≤ K → s ∣ F)
    (hm : m = 2*F+d) (ev : Even m) (he : m^2 = a+b)
    (ha : IsFermiDiracPrime a) (hb : IsFermiDiracPrime b) :
    a.Prime ∧ b.Prime ∧ B < a ∧ B < b := by
  have bound : 2*d ≤ d^2 := by
    have h := Nat.mul_le_mul_right d (show 2 ≤ d by omega)
    nlinarith only [h]
  have reject (s c p : ℕ) (hs : 2 ≤ s) (hl : s ≤ K)
      (hc : 0 < c) (eq : p = F*c+s) (hp : p.Prime) : False := by
    have dv : s ∣ p := eq ▸ dvd_add (dvd_mul_of_dvd_left (divs s hs hl) c) dvd_rfl
    have := (Nat.dvd_prime hp).mp dv
    have := Nat.mul_pos hF hc
    omega
  have mixed (p u : ℕ) (hp : p.Prime) (eq : m^2 = p+u^2) : False := by
    have hu := mixedRoot (by omega : 2 ≤ m) hp eq
    have h : m = u+1 := by omega
    have ep : p+1 = 2*m := by rw [h] at eq ⊢; nlinarith only [eq]
    exact reject (2*d-1) 4 p (by omega) (by omega) (by decide) (by omega) hp
  have pp : a.Prime ∧ b.Prime := by
    rcases fdCases ha with pa | ⟨u,rfl⟩ <;>
      rcases fdCases hb with pb | ⟨v,rfl⟩
    · exact ⟨pa,pb⟩
    · exact (mixed a v pa he).elim
    · exact (mixed b u pb (he.trans (Nat.add_comm ..))).elim
    · exact (noEvenTargetSquares ev he ha hb).elim
  have large (x y : ℕ) (eq : m^2 = x+y) (py : y.Prime) : B < x := by
    by_contra! hx
    have ex : m^2 = F*(4*F+4*d)+d^2 := by rw [hm]; ring
    exact reject (d^2-x) (4*F+4*d) y (by omega) (by omega)
      (by omega) (by omega) py
  exact ⟨pp.1,pp.2,large a b he pp.2,large b a (he.trans (Nat.add_comm ..)) pp.1⟩

theorem s24 (B : ℕ) :
    ∃ P > 0, ∀ t j : ℕ, j ≤ B → ∀ a b : ℕ,
      (2*(P*(t+1)+B+2+j))^2 = a+b →
      IsFermiDiracPrime a → IsFermiDiracPrime b →
      a.Prime ∧ b.Prime ∧ B < a ∧ B < b := by
  let K := (4*(B+2))^2
  refine ⟨K.factorial,Nat.factorial_pos _,?_⟩
  intro t j hj a b he ha hb
  apply block24 (K := K) (F := K.factorial*(t+1)) (d := 2*(B+2+j))
    (m := 2*(K.factorial*(t+1)+B+2+j)) _ _ _ _ _ _ he ha hb
  · exact Nat.mul_pos (Nat.factorial_pos _) (by omega)
  · omega
  · exact pow_le_pow_left' (by omega : 2*(B+2+j) ≤ 4*(B+2)) 2
  · intro s hs hl
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega) hl) _
  · omega
  · exact ⟨_, (two_mul _ )⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s25 (n : ℕ) (en : Even n) (hn : n % 8 ≠ 2) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
      ¬ a.Prime ∧ ¬ b.Prime ∧ n = a+b) ↔
    ∃ i j : ℕ, n = 2^(2^(i+1)) + 2^(2^(j+1)) := by
  constructor
  · rintro ⟨a,b,ha,hb,na,nb,he⟩
    obtain ⟨u,hu⟩ := (fdCases ha).resolve_left na
    obtain ⟨v,hv⟩ := (fdCases hb).resolve_left nb
    have sq (w : ℕ) :
        w^2 % 8 = 0 ∨ w^2 % 8 = 1 ∨ w^2 % 8 = 4 := by
      rw [Nat.pow_mod]
      have tab : ∀ r : Fin 8, r.val^2 % 8 = 0 ∨
          r.val^2 % 8 = 1 ∨ r.val^2 % 8 = 4 := by decide
      exact tab ⟨w%8,by omega⟩
    have su := sq u
    have sv := sq v
    obtain ⟨z,hz⟩ := en
    have extract (x : ℕ) (fx : IsFermiDiracPrime x)
        (nx : ¬ x.Prime) (dx : 2 ∣ x) :
        ∃ i : ℕ, x = 2^(2^(i+1)) := by
      obtain ⟨p,k,hp,eq⟩ := fx
      rw [eq] at dx
      have base := base_of_divisor Nat.prime_two hp dx
      subst p
      cases k with
      | zero => exact (nx (by simpa [eq] using Nat.prime_two)).elim
      | succ i => exact ⟨i,eq⟩
    obtain ⟨i,hi⟩ := extract a ha na (by omega)
    obtain ⟨j,hj⟩ := extract b hb nb (by omega)
    exact ⟨i,j,by rw [he,hi,hj]⟩
  · rintro ⟨i,j,he⟩
    have term (k : ℕ) :
        IsFermiDiracPrime (2^(2^(k+1))) ∧
          ¬ Nat.Prime (2^(2^(k+1))) := by
      refine ⟨⟨2,k+1,Nat.prime_two,rfl⟩,?_⟩
      have e : 2 ≤ (2:ℕ)^(k+1) := by
        rw [pow_succ]
        have := pow_pos (by decide : 0 < (2:ℕ)) k
        omega
      have big : 4 ≤ (2:ℕ)^(2^(k+1)) :=
        pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) e
      intro hp
      have d : 2 ∣ (2:ℕ)^(2^(k+1)) := by
        obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero
          (show (2:ℕ)^(k+1) ≠ 0 by omega)
        rw [hr,pow_succ]
        exact dvd_mul_left _ _
      have := (Nat.dvd_prime hp).mp d
      omega
    exact ⟨_,_,(term i).1,(term j).1,(term i).2,(term j).2,he⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem reduce28 (n B : ℕ) (hn : 16 ≤ n)
    (h15 : n % 15 = 1) (h8 : n % 8 = 0)
    (hole : ∀ x ≤ B+9, ¬ IsFermiDiracPrime (n-x)) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ B < q ∧ n = p+q := by
  constructor
  · intro h
    rcases (s15 n hn h15).mp h with
      ⟨p,q,hp,hq,eq⟩ | h3 | h9 | ⟨i,j,eq⟩
    · have large (x y : ℕ) (e : n = x+y) (py : y.Prime) : B < x := by
        by_contra! hx
        exact hole x (by omega) ((show y = n-x by omega) ▸ primeFD py)
      exact ⟨p,q,hp,hq,large p q eq hq,large q p (eq.trans (Nat.add_comm ..)) hp,eq⟩
    · exact (hole 3 (by omega) h3).elim
    · exact (hole 9 (by omega) h9).elim
    · have five (k : ℕ) : (5:ℕ)^(2^(k+1)) % 8 = 1 := by
        induction k with
        | zero => decide
        | succ k ih =>
          rw [pow_succ 2 (k+1),pow_mul,Nat.pow_mod,ih] <;> decide
      have r : (3:ℕ)^(2^(i+2)) % 8 = 1 := (pow3Residues (i+1)).1
      have s := five j
      omega
  · rintro ⟨p,q,hp,hq,_,_,e⟩
    exact ⟨p,q,primeFD hp,primeFD hq,e⟩

set_option maxRecDepth 8192 in
theorem s28 (B : ℕ) :
    ∃ P > 0, ∀ t j : ℕ, j ≤ B →
      let n := P*(t+1) - (120*j+104)
      (∀ x ≤ B+9, ¬ IsFermiDiracPrime (n-x)) ∧
      ((∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
       ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ B < q ∧ n = p+q) := by
  let K := 500*(B+1)
  let F := K.factorial
  have hk : K = 500*(B+1) := rfl
  have hf : K ≤ F := Nat.le_of_dvd (Nat.factorial_pos _)
    (Nat.dvd_factorial (by omega) (le_refl K))
  refine ⟨120*F^2,by positivity,?_⟩
  intro t j hj
  let M := 120*F^2*(t+1)
  let n := M-(120*j+104)
  have hsq : F ≤ F^2 := by
    nlinarith only [Nat.mul_le_mul_right F (show 1 ≤ F by omega)]
  have hM : 120*F^2 ≤ M := by
    dsimp only [M]
    rw [Nat.mul_succ] <;> omega
  have hn : n+(120*j+104) = M := by dsimp only [n]; omega
  have mult : M = 120*(F^2*(t+1)) := Nat.mul_assoc .. 
  have hole : ∀ x ≤ B+9, ¬ IsFermiDiracPrime (n-x) := by
    intro x hx
    let e := 120*j+104+x
    have he : e = 120*j+104+x := rfl
    have dv : e^2 ∣ F^2 := pow_dvd_pow_of_dvd
      (Nat.dvd_factorial (by omega : 0 < e) (by omega : e ≤ K)) 2
    exact hole19 (M := M) (d := e) (by omega) (by omega) (by omega)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dv 120) (t+1))
  exact ⟨hole,reduce28 n B (by omega) (by omega) (by omega) hole⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private def u30 (j : ℕ) : ℕ := 3^(2^(j+1))

private theorem step30 (j : ℕ) :
    u30 (j+1) % 19 = (u30 j % 19)^2 % 19 := by
  have h : u30 (j+1) = (u30 j)^2 := by
    unfold u30
    rw [pow_succ 2 (j+1), pow_mul]
  rw [h]
  exact Nat.pow_mod ..

private theorem cycle30 (t : ℕ) : u30 (6*t) % 19 = 9 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.mul_succ]
    change u30 ((((((6*t+1)+1)+1)+1)+1)+1) % 19 = 9
    iterate 6 rw [step30]
    rw [ih]
    decide

theorem s30 (m : ℕ) (hm : 4 < m) (ev : Even m) (h3 : ¬ 3 ∣ m) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ m^2 = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m^2 = p+q) ∨
      ((2*m-1).Prime ∧ ∃ j : ℕ, ¬ 6 ∣ j ∧ m = 3^(2^(j+1))+1) := by
  rw [s16 m hm ev h3]
  constructor
  · rintro (g | ⟨hp,j,hj⟩)
    · exact Or.inl g
    by_cases d : 6 ∣ j
    · obtain ⟨t,rfl⟩ := d
      change m = u30 (6*t)+1 at hj
      cases t with
      | zero =>
        have e : u30 (6*0) = 9 := by decide
        have h : m = 10 := by omega
        subst m
        exact Or.inl ⟨3,97,by decide,by decide,by decide⟩
      | succ t =>
        have r := cycle30 (t+1)
        have dv : 19 ∣ 2*m-1 := by omega
        have h := (Nat.dvd_prime hp).mp dv
        have lo : 81 ≤ u30 (6*(t+1)) := by
          change (3:ℕ)^4 ≤ 3^(2^(6*(t+1)+1))
          apply pow_le_pow_right₀ (by decide)
          exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
            (by omega : 2 ≤ 6*(t+1)+1)
        omega
    · exact Or.inr ⟨hp,j,d,hj⟩
  · rintro (g | ⟨hp,j,_,hj⟩)
    · exact Or.inl g
    · exact Or.inr ⟨hp,j,hj⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s31 (n : ℕ) (hn : n % 120 = 16) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∨ (n-9).Prime := by
  have div := Nat.mod_add_div n 120
  have big : 16 ≤ n := by omega
  have mod8 : n % 8 = 0 := by omega
  have sq (u : ℕ) : u^2 % 8 = 0 ∨ u^2 % 8 = 1 ∨ u^2 % 8 = 4 := by
    rw [Nat.pow_mod]
    have tab : ∀ r : Fin 8, r.val^2 % 8 = 0 ∨
        r.val^2 % 8 = 1 ∨ r.val^2 % 8 = 4 := by decide
    exact tab ⟨u%8,by omega⟩
  constructor
  · intro h
    rcases (s15 n big (by omega)).mp h with g | h3 | h9 | ⟨i,j,he⟩
    · exact Or.inl g
    · rcases fdCases h3 with hp | ⟨u,hu⟩
      · exact Or.inl ⟨3,n-3,Nat.prime_three,hp,by omega⟩
      · have := sq u
        omega
    · rcases fdCases h9 with hp | ⟨u,hu⟩
      · exact Or.inr hp
      · have := sq u
        omega
    · have five (k : ℕ) : (5:ℕ)^(2^(k+1)) % 8 = 1 := by
        induction k with
        | zero => decide
        | succ k ih =>
          rw [pow_succ 2 (k+1),pow_mul,Nat.pow_mod,ih] <;> decide
      have r : (3:ℕ)^(2^(i+2)) % 8 = 1 := (pow3Residues (i+1)).1
      have s := five j
      omega
  · rintro (⟨p,q,hp,hq,he⟩ | h9)
    · exact ⟨p,q,primeFD hp,primeFD hq,he⟩
    · exact ⟨9,n-9,⟨3,1,Nat.prime_three,by decide⟩,primeFD h9,by omega⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s32 (m : ℕ) (hm : 4 < m) (ev : Even m) (dm : 3 ∣ m) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ m^2 = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m^2 = p+q) ∨
      ((m-1).Prime ∧ (2*m-1).Prime) := by
  have splitFD (x : ℕ) (hx : IsFermiDiracPrime x) :
      x.Prime ∨ ∃ u, IsFermiDiracPrime u ∧ x = u^2 := by
    obtain ⟨p,k,hp,he⟩ := hx
    cases k with
    | zero => exact Or.inl (by simpa [he] using hp)
    | succ i =>
      exact Or.inr ⟨p^(2^i), ⟨p,i,hp,rfl⟩, by
        rw [he,pow_succ 2 i,pow_mul]⟩
  have mixed (p u : ℕ) (hp : p.Prime) (fu : IsFermiDiracPrime u)
      (he : m^2 = p+u^2) : (m-1).Prime ∧ (2*m-1).Prime := by
    have h := mixedRoot (by omega : 2 ≤ m) hp he
    have e : m = u+1 := by omega
    rw [e] at he
    have ep : p = 2*u+1 := by nlinarith only [he]
    have pu : u.Prime := by
      rcases fdCases fu with hu | ⟨v,hv⟩
      · exact hu
      · have tab : ∀ r : Fin 3, r.val^2 % 3 ≠ 2 := by decide
        have hh : v^2 % 3 ≠ 2 := by
          rw [Nat.pow_mod]
          exact tab ⟨v%3,by omega⟩
        omega
    simpa only [show m-1 = u by omega, show 2*m-1 = p by omega] using
      And.intro pu hp
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    rcases splitFD a ha with pa | ⟨u,fu,eu⟩ <;>
      rcases splitFD b hb with pb | ⟨v,fv,ev'⟩
    · exact Or.inl ⟨a,b,pa,pb,he⟩
    · exact Or.inr (mixed a v pa fv (ev' ▸ he))
    · exact Or.inr (mixed b u pb fu (by rw [← eu,Nat.add_comm b]; exact he))
    · subst a
      subst b
      exact (noEvenTargetSquares ev he ha hb).elim
  · rintro (⟨p,q,hp,hq,he⟩ | ⟨hu,hp⟩)
    · exact ⟨p,q,primeFD hp,primeFD hq,he⟩
    · refine ⟨(m-1)^2,2*m-1,⟨m-1,1,hu,by norm_num⟩,primeFD hp,?_⟩
      have h : m = (m-1)+1 := by omega
      have e : 2*m-1 = 2*(m-1)+1 := by omega
      rw [e,h] <;> simp <;> ring

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem reject34 (m a b : ℕ) (hm : 4 ≤ m) (dm : 4 ∣ m)
    (cm : ¬ (m-1).Prime) (he : m^2 = a+b)
    (ha : IsFermiDiracPrime a) (hb : IsFermiDiracPrime b) :
    a.Prime ∧ b.Prime := by
  have mixed (p u : ℕ) (hp : p.Prime) (fu : IsFermiDiracPrime u)
      (e : m^2 = p+u^2) : False := by
    have h := mixedRoot (by omega : 2 ≤ m) hp e
    have eu : u = m-1 := by omega
    rcases fdCases fu with pu | ⟨v,hv⟩
    · exact cm (eu ▸ pu)
    · have tab : ∀ i : Fin 4, i.val^2 % 4 ≠ 3 := by decide
      have r : v^2 % 4 ≠ 3 := by
        rw [Nat.pow_mod]
        exact tab ⟨v%4,by omega⟩
      omega
  have split (x : ℕ) (fx : IsFermiDiracPrime x) :
      x.Prime ∨ ∃ u, IsFermiDiracPrime u ∧ x = u^2 := by
    obtain ⟨p,k,hp,hx⟩ := fx
    cases k with
    | zero => exact Or.inl (by simpa [hx] using hp)
    | succ i =>
      exact Or.inr ⟨p^(2^i),⟨p,i,hp,rfl⟩,by
        rw [hx,pow_succ 2 i,pow_mul]⟩
  have ev : Even m := ⟨m/2,by omega⟩
  rcases split a ha with pa | ⟨u,fu,rfl⟩ <;>
    rcases split b hb with pb | ⟨v,fv,rfl⟩
  · exact ⟨pa,pb⟩
  · exact (mixed a v pa fv he).elim
  · exact (mixed b u pb fu (he.trans (Nat.add_comm ..))).elim
  · exact (noEvenTargetSquares ev he ha hb).elim

theorem s34 (t k a b : ℕ) (ht : 4 ≤ t) (et : Even t)
    (he : t^(2*(k+2)) = a+b) (ha : IsFermiDiracPrime a)
    (hb : IsFermiDiracPrime b) : a.Prime ∧ b.Prime := by
  obtain ⟨w,hw⟩ := et
  let m := t^(k+2)
  have low : t^2 ≤ m := pow_le_pow_right₀ (by omega : 1 ≤ t) (by omega)
  have big : t < m := by nlinarith [Nat.mul_le_mul_left t ht]
  have dm : 4 ∣ m := by
    refine ⟨t^k*w^2,?_⟩
    dsimp [m]
    rw [pow_add,hw]
    ring
  have geom (i : ℕ) : ∃ c : ℕ, t^i = (t-1)*c+1 := by
    induction i with
    | zero => exact ⟨0,by simp⟩
    | succ i ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c*t+1,?_⟩
      rw [pow_succ,hc]
      have h : t-1+1 = t := by omega
      nlinarith only [h]
  obtain ⟨c,hc⟩ := geom (k+2)
  change m = (t-1)*c+1 at hc
  have cm : ¬ (m-1).Prime := by
    intro h
    have d : t-1 ∣ m-1 := ⟨c,by omega⟩
    have := (Nat.dvd_prime h).mp d
    omega
  apply reject34 m a b (by omega) dm cm _ ha hb
  change (t^(k+2))^2 = a+b
  rwa [← pow_mul,Nat.mul_comm (k+2) 2]

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s43 (B F k a b : ℕ) (hf : B+2 ≤ F)
    (hdiv : (B+2).factorial ∣ F)
    (he : (2*F^3)^(6*k+4) = a+b)
    (fa : IsFermiDiracPrime a) (fb : IsFermiDiracPrime b) (hab : a ≤ b) :
    a.Prime ∧ b.Prime ∧ B < a ∧ a+2*B < b := by
  let t := 2*F^3
  have gg : F ≤ F^3 := by
    calc
      F = F^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ (by omega : 1 ≤ F) (by decide : 1 ≤ 3)
  have ht : t = 2*F^3 := rfl
  have ev : Even t := ⟨_,two_mul _⟩
  change t^(6*k+4) = a+b at he
  have pp := s34 t (3*k) a b (by omega) ev
    (by rwa [show 2*(3*k+2) = 6*k+4 by omega]) fa fb
  let C := 2^(2*k+1)*F^(6*k+4)
  have fac : t^(6*k+4) = 2*C^3 := by
    dsimp only [t,C]
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
    rw [show 6*k+4 = (2*k+1)*3+1 by omega, pow_succ 2]
    ring_nf
  have hs : 2*C^3 = a+b := fac.symm.trans he
  have fc : F ∣ C := by
    change F ∣ 2^(2*k+1)*F^((6*k+3)+1)
    rw [pow_succ F]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have cp : 0 < C := Nat.mul_pos
    (pow_pos (by decide : 0 < (2:ℕ)) _) (pow_pos (by omega : 0 < F) _)
  have cle := Nat.le_of_dvd cp fc
  have cs : C+1 < C^3 := by
    have h := Nat.mul_le_mul_left C (show 2 ≤ C by omega)
    have h' := Nat.mul_le_mul_left (C*C) (show 2 ≤ C by omega)
    nlinarith only [h,h',show 2 ≤ C by omega]
  have reject (r : ℕ) (hr : 1 < r) (hl : r < b) (dv : r ∣ b) : False := by
    have := (Nat.dvd_prime pp.2).mp dv
    omega
  have cubeDiv : C ∣ C^3 := ⟨C^2,by ring⟩
  have smallDiv (x : ℕ) (hx : 0 < x) (hl : x ≤ B) : x ∣ C^3 :=
    (Nat.dvd_factorial hx (by omega : x ≤ B+2)).trans
      (hdiv.trans (fc.trans cubeDiv))
  have gap : a+2*B < b := by
    by_contra! small
    let d := b-C^3
    have eb : b = C^3+d := by dsimp only [d]; omega
    by_cases z : d = 0
    · exact reject C (by omega) (by omega) (by simpa [eb,z] using cubeDiv)
    by_cases o : d = 1
    · apply reject (C+1) (by omega) (by omega)
      let v := C-1
      have ce : C = v+1 := by dsimp [v]; omega
      refine ⟨v^2+v+1,?_⟩
      rw [eb,o,ce]
      ring
    exact reject d (by omega) (by omega)
      (eb ▸ dvd_add (smallDiv d (by omega) (by omega)) dvd_rfl)
  refine ⟨pp.1,pp.2,?_,gap⟩
  by_contra! small
  have lo := pp.1.two_le
  have div : a ∣ 2*C^3 := dvd_mul_of_dvd_right (smallDiv a (by omega) small) _
  obtain ⟨w,hw⟩ := div
  have pos : 0 < w := by
    by_contra! h
    have : w = 0 := by omega
    simp [this] at hw
    omega
  refine reject a (by omega) (by omega) ⟨w-1,?_⟩
  have e : w-1+1 = w := by omega
  have h := congrArg (fun j : ℕ => a*j) e
  simp only [Nat.mul_add,Nat.mul_one] at h
  omega

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem ternaryPair45 (i j r s : ℕ) (ij : i ≤ j) (rs : r ≤ s)
    (h : (3:ℕ)^i + 3^j = 3^r + 3^s) : i = r ∧ j = s := by
  have nz (v : ℕ) : (1 + (3:ℕ)^v) % 3 ≠ 0 := by
    cases v with
    | zero => decide
    | succ v => rw [pow_succ]; omega
  induction i generalizing j r s with
  | zero =>
    cases r with
    | zero =>
      have eq : (3:ℕ)^j = 3^s := by omega
      refine ⟨rfl,?_⟩
      rcases lt_trichotomy j s with lt | same | gt
      · have := pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) lt
        omega
      · exact same
      · have := pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) gt
        omega
    | succ r =>
      cases s with
      | zero => omega
      | succ s =>
        simp only [pow_zero, pow_succ] at h
        have := nz j
        omega
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases r with
      | zero =>
        simp only [pow_succ, pow_zero] at h
        have := nz s
        omega
      | succ r =>
        cases s with
        | zero => omega
        | succ s =>
          simp only [pow_succ] at h
          obtain ⟨e,f⟩ := ih j r s (by omega) (by omega) (by omega)
          exact ⟨congrArg Nat.succ e,congrArg Nat.succ f⟩

theorem s45 (n a b c d : ℕ) (hn : 3 ∣ n)
    (hab : n = a+b) (hcd : n = c+d) (ab : a ≤ b) (cd : c ≤ d)
    (fa : IsFermiDiracPrime a) (fb : IsFermiDiracPrime b)
    (fc : IsFermiDiracPrime c) (fd : IsFermiDiracPrime d)
    (na : ¬ a.Prime) (nb : ¬ b.Prime) (nc : ¬ c.Prime) (nd : ¬ d.Prime) :
    a = c ∧ b = d := by
  have sq (u : ℕ) : u^2 % 3 = 0 ∨ u^2 % 3 = 1 := by
    rw [Nat.pow_mod]
    exact (show ∀ t : Fin 3, t.val^2 % 3 = 0 ∨ t.val^2 % 3 = 1 by decide)
      ⟨u%3,by omega⟩
  have extract (x : ℕ) (fx : IsFermiDiracPrime x) (dx : 3 ∣ x) :
      ∃ i : ℕ, x = 3^i := by
    obtain ⟨p,k,hp,e⟩ := fx
    rw [e] at dx
    have base := base_of_divisor Nat.prime_three hp dx
    subst p
    exact ⟨_,e⟩
  have pair (x y : ℕ) (e : n = x+y) (xy : x ≤ y)
      (fx : IsFermiDiracPrime x) (fy : IsFermiDiracPrime y)
      (nx : ¬ x.Prime) (ny : ¬ y.Prime) :
      ∃ i j : ℕ, i ≤ j ∧ x = 3^i ∧ y = 3^j := by
    obtain ⟨u,eu⟩ := (fdCases fx).resolve_left nx
    obtain ⟨v,ev⟩ := (fdCases fy).resolve_left ny
    have ru := sq u
    have rv := sq v
    obtain ⟨i,hi⟩ := extract x fx (by omega)
    obtain ⟨j,hj⟩ := extract y fy (by omega)
    refine ⟨i,j,?_,hi,hj⟩
    by_contra! lt
    have := pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) lt
    omega
  obtain ⟨i,j,ij,hi,hj⟩ := pair a b hab ab fa fb na nb
  obtain ⟨r,s,rs,hr,hs⟩ := pair c d hcd cd fc fd nc nd
  obtain ⟨er,es⟩ := ternaryPair45 i j r s ij rs (by omega)
  exact ⟨by rw [hi,hr,er],by rw [hj,hs,es]⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s46 (m c d a b : ℕ) (em : Even m) (hc : 3 ≤ c) (hd : 2 ≤ d)
    (hm : 2*m = c^d) (he : m^2 = a+b)
    (fa : IsFermiDiracPrime a) (fb : IsFermiDiracPrime b) :
    a.Prime ∧ b.Prime := by
  have low : c^2 ≤ c^d := pow_le_pow_right₀ (by omega) hd
  have big : c < 2*m := by nlinarith only [low, hm, hc]
  have geom (i : ℕ) : ∃ w : ℕ, c^i = (c-1)*w+1 := by
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨w*c+1,?_⟩
      rw [pow_succ,hw]
      have h : c-1+1 = c := by omega
      nlinarith only [h]
  obtain ⟨w,hw⟩ := geom d
  have mixed (p u : ℕ) (hp : p.Prime) (eq : m^2 = p+u^2) : False := by
    have root := mixedRoot (by omega : 2 ≤ m) hp eq
    have eu : m = u+1 := by omega
    rw [eu] at eq
    have ep : p = 2*u+1 := by nlinarith only [eq]
    have dv : c-1 ∣ p := ⟨w, by omega⟩
    have := (Nat.dvd_prime hp).mp dv
    omega
  rcases fdCases fa with pa | ⟨u,hu⟩ <;>
    rcases fdCases fb with pb | ⟨v,hv⟩
  · exact ⟨pa,pb⟩
  · exact (mixed a v pa (hv ▸ he)).elim
  · exact (mixed b u pb (by rw [← hu,Nat.add_comm b]; exact he)).elim
  · subst a
    subst b
    exact (noEvenTargetSquares em he fa fb).elim

end MathResearch

namespace MathResearch

private theorem offset48 (B m : ℕ) :
    ∃ d : ℕ, d ∣ B.factorial ∧
      ∀ p ≤ B, p.Prime → (p ∣ d ↔ ¬ p ∣ m) := by
  induction B with
  | zero =>
    exact ⟨1, one_dvd _, fun p h hp => by have := hp.two_le; omega⟩
  | succ B ih =>
    obtain ⟨d, hd, H⟩ := ih
    by_cases ins : (B+1).Prime ∧ ¬ (B+1) ∣ m
    · refine ⟨(B+1)*d, ?_, ?_⟩
      · rw [Nat.factorial_succ]
        exact Nat.mul_dvd_mul_left _ hd
      · intro p h hp
        by_cases e : p = B+1
        · subst p
          exact iff_of_true (dvd_mul_right _ _) ins.2
        · have nd : ¬ p ∣ B+1 := by
            intro dv
            have := (Nat.dvd_prime ins.1).mp dv
            have := hp.two_le
            omega
          simpa only [hp.dvd_mul, nd, false_or] using H p (by omega) hp
    · refine ⟨d, hd.trans (by rw [Nat.factorial_succ]; exact dvd_mul_left _ _), ?_⟩
      intro p h hp
      by_cases e : p = B+1
      · subst p
        have dm : B+1 ∣ m := by by_contra z; exact ins ⟨hp,z⟩
        have nd : ¬ B+1 ∣ d := by
          intro dv
          have := (Nat.Prime.dvd_factorial hp).mp (dv.trans hd)
          omega
        simp [nd, dm]
      · exact H p (by omega) hp

theorem s48 (B m : ℕ) (hm : B.factorial+B < m) :
    ∃ a b : ℕ, B < a ∧ a ≤ m ∧ m ≤ b ∧ b ≤ m+B.factorial ∧
      2*m = a+b ∧ ∀ p ≤ B, p.Prime → ¬ p ∣ a ∧ ¬ p ∣ b := by
  obtain ⟨d,hd,H⟩ := offset48 B m
  have bound := Nat.le_of_dvd (Nat.factorial_pos B) hd
  refine ⟨m-d,m+d,by omega,by omega,by omega,by omega,by omega,?_⟩
  intro p hp pr
  have eq := H p hp pr
  constructor
  · intro da
    by_cases dm : p ∣ m
    · have dd := Nat.dvd_sub dm da
      rw [show m-(m-d) = d by omega] at dd
      exact eq.mp dd dm
    · have sum := dvd_add da (eq.mpr dm)
      rw [show m-d+d = m by omega] at sum
      exact dm sum
  · intro db
    by_cases dm : p ∣ m
    · have dd := Nat.dvd_sub db dm
      rw [show m+d-m = d by omega] at dd
      exact eq.mp dd dm
    · have dv := Nat.dvd_sub db (eq.mpr dm)
      rw [show m+d-d = m by omega] at dv
      exact dm dv

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s50 (B L : ℕ) :
    ∃ D : ℕ, 0 < D ∧ Even D ∧ ∀ t j : ℕ, j < L → ∀ a b : ℕ,
      (D*(t+1)+(2*(B+2)+2*j))^2 = a+b →
      IsFermiDiracPrime a → IsFermiDiracPrime b →
      a.Prime ∧ b.Prime ∧ B < a ∧ B < b := by
  let R := 2*(B+L+2)
  let D := (R^2).factorial
  have hR : R = 2*(B+L+2) := rfl
  have hR2 : 2 ≤ R^2 := by nlinarith [show 4 ≤ R by omega]
  have evenD : 2 ∣ D := Nat.dvd_factorial (by decide) hR2
  have posD : 0 < D := Nat.factorial_pos _
  refine ⟨D,posD,⟨D/2,by omega⟩,?_⟩
  intro t j hj a b he fa fb
  let F := D*(t+1)
  let r := 2*(B+2)+2*j
  let m := F+r
  have hr : r = 2*(B+2)+2*j := rfl
  have hm : m = F+r := rfl
  have liftD (d : ℕ) (hd : d ∣ D) : d ∣ F :=
    dvd_mul_of_dvd_left hd _
  have evenF := liftD 2 evenD
  have posF : 0 < F := Nat.mul_pos posD (by omega)
  have em : Even m := ⟨m/2,by omega⟩
  have rr : r^2 ≤ R^2 := Nat.pow_le_pow_left (by omega : r ≤ R) 2
  have large : 2*r ≤ r^2 := by
    nlinarith only [Nat.mul_le_mul_left r (show 2 ≤ r by omega)]
  change m^2 = a+b at he
  have reject (d p : ℕ) (hd : 1 < d) (lt : d < p) (dv : d ∣ p) :
      ¬ p.Prime := by
    intro pp
    have := (Nat.dvd_prime pp).mp dv
    omega
  have mixed (p u : ℕ) (pp : p.Prime) (e : m^2 = p+u^2) : False := by
    have root := mixedRoot (by omega : 2 ≤ m) pp e
    have eu : m = u+1 := by omega
    rw [eu] at e
    have ep : p = 2*u+1 := by nlinarith only [e]
    have dv : 2*r-1 ∣ F := liftD _ (Nat.dvd_factorial (by omega) (by omega))
    have v : 2*r-1 ∣ 2*F+(2*r-1) :=
      dvd_add (dvd_mul_of_dvd_right dv 2) dvd_rfl
    exact reject (2*r-1) p (by omega) (by omega)
      (by rwa [show p = 2*F+(2*r-1) by omega]) pp
  have primes : a.Prime ∧ b.Prime := by
    rcases fdCases fa with pa | ⟨u,hu⟩ <;>
      rcases fdCases fb with pb | ⟨v,hv⟩
    · exact ⟨pa,pb⟩
    · exact (mixed a v pa (hv ▸ he)).elim
    · exact (mixed b u pb (by rw [← hu,Nat.add_comm b]; exact he)).elim
    · subst a
      subst b
      exact (noEvenTargetSquares em he fa fb).elim
  have bound (x y : ℕ) (e : m^2 = x+y) (py : y.Prime) : B < x := by
    by_contra! small
    let d := r^2-x
    have de : d+x = r^2 := by dsimp [d]; omega
    have df : d ∣ F := liftD _ (Nat.dvd_factorial (by omega) (by omega))
    have ey : y = F*(F+2*r)+d := by
      rw [hm] at e
      nlinarith only [de,e]
    have positive := Nat.mul_pos posF (show 0 < F+2*r by omega)
    exact reject d y (by omega) (by omega)
      (ey ▸ dvd_add (dvd_mul_of_dvd_left df _) dvd_rfl) py
  exact ⟨primes.1,primes.2,bound a b he primes.2,
    bound b a (he.trans (Nat.add_comm ..)) primes.1⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s51 (B : ℕ) :
    ∃ D R : ℕ, 0 < D ∧ ∀ t : ℕ,
      let n := D*(t+1)+R
      (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q ∧ B < p ∧ p+2*B < q) := by
  let r := 60*(B+1)+8
  let K := 120*(2*r).factorial
  have kr : 0 < K := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  refine ⟨2*K,2*r,by omega,?_⟩
  intro t
  let F := K*(t+1)
  let n := 2*(F+r)
  have en : 2*K*(t+1)+2*r = n := by dsimp [n,F]; ring
  dsimp only
  rw [en]
  have ef : 0 < F := Nat.mul_pos kr (by omega)
  have hr : r = 60*(B+1)+8 := rfl
  have hn : n = 2*(F+r) := rfl
  have period : F = 120*((2*r).factorial*(t+1)) := by dsimp [F,K]; ring
  have liftF (d : ℕ) (lo : 0 < d) (hi : d ≤ 2*r) : d ∣ F :=
    dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Nat.dvd_factorial lo hi) 120) _
  have reject (d y : ℕ) (lo : 1 < d) (lt : d < y) (dv : d ∣ y) :
      ¬ y.Prime := by
    intro py
    have := (Nat.dvd_prime py).mp dv
    omega
  have edge (x : ℕ) (hx : x+2 ≤ 2*r) : ¬ (n-x).Prime := by
    let d := 2*r-x
    have ed : d = 2*r-x := rfl
    have ey : n-x = 2*F+d := by omega
    apply reject d _ (by omega) (by omega)
    rw [ey]
    exact dvd_add (dvd_mul_of_dvd_right (liftF d (by omega) (by omega)) 2) dvd_rfl
  have ordered (p q : ℕ) (pq : p ≤ q) (hp : p.Prime) (hq : q.Prime)
      (eq : n = p+q) : B < p ∧ p+2*B < q := by
    constructor
    · by_contra! small
      exact edge p (by omega) (by rwa [show n-p = q by omega])
    · by_contra! close
      let d := q-F
      have ed : d = q-F := rfl
      have ey : q = F+d := by omega
      apply reject d q (by omega) (by omega) _ hq
      rw [ey]
      exact dvd_add (liftF d (by omega) (by omega)) dvd_rfl
  constructor
  · intro h
    rcases (s31 n (by omega)).mp h with ⟨p,q,hp,hq,eq⟩ | bad
    · rcases le_total p q with le | le
      · exact ⟨p,q,hp,hq,eq,ordered p q le hp hq eq⟩
      · have rev := eq.trans (Nat.add_comm p q)
        exact ⟨q,p,hq,hp,rev,ordered q p le hq hp rev⟩
    · exact (edge 9 (by omega) bad).elim
  · rintro ⟨p,q,hp,hq,eq,_,_⟩
    exact ⟨p,q,primeFD hp,primeFD hq,eq⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem shape53 (m a b : ℕ) (hm : 6 ≤ m) (em : Even m)
    (dm : ¬ 3 ∣ m) (he : m^2 = a+b)
    (fa : IsFermiDiracPrime a) (fb : IsFermiDiracPrime b)
    (bad : ¬ (a.Prime ∧ b.Prime)) : ∃ k : ℕ, m = 3^(2^k)+1 := by
  have split (x : ℕ) (fx : IsFermiDiracPrime x) :
      x.Prime ∨ ∃ u, IsFermiDiracPrime u ∧ x = u^2 := by
    obtain ⟨p,k,hp,hx⟩ := fx
    cases k with
    | zero => exact Or.inl (by simpa [hx] using hp)
    | succ k =>
      exact Or.inr ⟨p^(2^k),⟨p,k,hp,rfl⟩,by
        rw [hx,pow_succ 2 k,pow_mul]⟩
  have mixed (p u : ℕ) (pp : p.Prime) (fu : IsFermiDiracPrime u)
      (eq : m^2 = p+u^2) : ∃ k : ℕ, m = 3^(2^k)+1 := by
    have root := mixedRoot (by omega : 2 ≤ m) pp eq
    have eu : m = u+1 := by omega
    rw [eu] at eq
    have ep : p = 2*u+1 := by nlinarith only [eq]
    have dp : ¬ 3 ∣ p := by
      intro d
      have := (Nat.dvd_prime pp).mp d
      omega
    have rem := Nat.mod_add_div u 3
    have r : u%3 = 0 ∨ u%3 = 1 ∨ u%3 = 2 := by omega
    have du : 3 ∣ u := by
      rcases r with h | h | h
      · exact ⟨u/3,by omega⟩
      · exact (dp ⟨2*(u/3)+1,by omega⟩).elim
      · exact (dm ⟨u/3+1,by omega⟩).elim
    obtain ⟨q,k,hq,ex⟩ := fu
    rw [ex] at du
    have base := base_of_divisor Nat.prime_three hq du
    subst q
    exact ⟨k,by rw [eu,ex]⟩
  rcases split a fa with pa | ⟨u,fu,hu⟩ <;>
    rcases split b fb with pb | ⟨v,fv,hv⟩
  · exact (bad ⟨pa,pb⟩).elim
  · exact mixed a v pa fv (hv ▸ he)
  · exact mixed b u pb fu (by rw [← hu,Nat.add_comm b]; exact he)
  · subst a
    subst b
    exact (noEvenTargetSquares em he fa fb).elim

theorem s53 (m n a b c d : ℕ) (hm : 6 ≤ m) (lt : m < n)
    (em : Even m) (en : Even n) (dm : ¬ 3 ∣ m) (dn : ¬ 3 ∣ n)
    (he : m^2 = a+b) (hf : n^2 = c+d)
    (fa : IsFermiDiracPrime a) (fb : IsFermiDiracPrime b)
    (fc : IsFermiDiracPrime c) (fd : IsFermiDiracPrime d)
    (bad : ¬ (a.Prime ∧ b.Prime)) (bad' : ¬ (c.Prime ∧ d.Prime)) :
    (m-1)^2+1 ≤ n := by
  obtain ⟨i,hi⟩ := shape53 m a b hm em dm he fa fb bad
  obtain ⟨j,hj⟩ := shape53 n c d (by omega) en dn hf fc fd bad'
  have ij : i < j := by
    by_contra! rev
    have e := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) rev
    have f := pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) e
    omega
  have e := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
    (show i+1 ≤ j by omega)
  rw [pow_succ] at e
  have f := pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) e
  rw [pow_mul] at f
  simpa [hi,hj] using Nat.add_le_add_right f 1

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s55 (n : ℕ) (hn : n % 30 = 16) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∨
    (n-9).Prime ∨ (∃ i j : ℕ, n = 3^(2^(i+2)) + 5^(2^j)) := by
  have hn3 : n % 3 = 1 := by omega
  have hn5 : n % 5 = 1 := by omega
  have sq5 (u : ℕ) : u^2 % 5 = 0 ∨ u^2 % 5 = 1 ∨ u^2 % 5 = 4 := by
    rw [Nat.pow_mod]
    exact (show ∀ t : Fin 5, t.val^2 % 5 = 0 ∨ t.val^2 % 5 = 1 ∨
      t.val^2 % 5 = 4 by decide) ⟨u%5,by omega⟩
  have high (k : ℕ) : (3:ℕ)^(2^(k+2)) % 5 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+2 = (k+2)+1 by omega, pow_succ 2, pow_mul, Nat.pow_mod, ih] <;>
        decide
  let G := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q
  let T := ∃ i j : ℕ, n = 3^(2^(i+2)) + 5^(2^j)
  have hit (x y : ℕ) (e : n = x+y) (dx : 3 ∣ x)
      (fx : IsFermiDiracPrime x) (fy : IsFermiDiracPrime y) :
      G ∨ (n-9).Prime ∨ T := by
    obtain ⟨p,k,hp,hx⟩ := fx
    rw [hx] at dx
    have base := base_of_divisor Nat.prime_three hp dx
    subst p
    cases k with
    | zero =>
      norm_num at hx
      rcases fdCases fy with py | ⟨u,hu⟩
      · exact Or.inl ⟨3,y,Nat.prime_three,py,by omega⟩
      · have := sq5 u
        omega
    | succ k =>
      cases k with
      | zero =>
        norm_num at hx
        rcases fdCases fy with py | ⟨u,hu⟩
        · exact Or.inr (Or.inl (by rwa [show n-9 = y by omega]))
        · have := sq5 u
          omega
      | succ k =>
        have rem : x % 5 = 1 := hx ▸ high k
        have dy : 5 ∣ y := by omega
        obtain ⟨q,j,hq,hy⟩ := fy
        rw [hy] at dy
        have base' := base_of_divisor (by decide : Nat.Prime 5) hq dy
        subst q
        exact Or.inr (Or.inr ⟨k,j,by rw [e,hx,hy]⟩)
  constructor
  · rintro ⟨a,b,fa,fb,e⟩
    by_cases da : 3 ∣ a
    · exact hit a b e da fa fb
    by_cases db : 3 ∣ b
    · exact hit b a (e.trans (Nat.add_comm ..)) db fb fa
    have prime (x : ℕ) (fx : IsFermiDiracPrime x) (r : x%3 = 2) : x.Prime := by
      rcases fdCases fx with px | ⟨u,hu⟩
      · exact px
      · rw [hu,Nat.pow_mod] at r
        exact False.elim ((show ∀ t : Fin 3, t.val^2 % 3 ≠ 2 by decide)
          ⟨u%3,by omega⟩ r)
    have ra : a%3 = 2 ∧ b%3 = 2 := by
      rw [e,Nat.add_mod] at hn3 <;> omega
    exact Or.inl ⟨a,b,prime a fa ra.1,prime b fb ra.2,e⟩
  · rintro (⟨p,q,hp,hq,e⟩ | hp | ⟨i,j,e⟩)
    · exact ⟨p,q,primeFD hp,primeFD hq,e⟩
    · exact ⟨9,n-9,⟨3,1,Nat.prime_three,by decide⟩,primeFD hp,by omega⟩
    · exact ⟨_,_,⟨3,i+2,Nat.prime_three,rfl⟩,⟨5,j,by decide,rfl⟩,e⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s57 (X k : ℕ) (hX : 5 ≤ X) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2*X ≤ n ∧ n < 4*X ∧ n < 2^(2^k) ∧
      n % 30 = 16 ∧
      (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ∧
      ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∧ ¬ (n-9).Prime) :
    S.card ≤ 2*k := by
  classical
  let f (b i : ℕ) : ℕ := b^(2^i)
  have jump (b i j : ℕ) (hb : 2 ≤ b) (lt : i < j)
      (lo : X ≤ f b i) : 4*X ≤ f b j := by
    have e := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ))
      (show i+1 ≤ j by omega)
    have h := pow_le_pow_right₀ (show 1 ≤ b by omega) e
    rw [pow_succ, pow_mul] at h
    change (f b i)^2 ≤ f b j at h
    have step := Nat.mul_le_mul_left (f b i) (show 4 ≤ f b i by omega)
    nlinarith only [step,h,lo]
  have anchor (b : ℕ) (hb : 2 ≤ b) :
      ∃ v : ℕ, ∀ i, X ≤ f b i → f b i < 4*X → f b i = v := by
    by_cases ex : ∃ i, X ≤ f b i ∧ f b i < 4*X
    · obtain ⟨j,hj,uj⟩ := ex
      refine ⟨f b j,?_⟩
      intro i hi ui
      rcases lt_trichotomy i j with l | rfl | l
      · exact False.elim ((Nat.not_lt_of_ge (jump b i j hb l hi)) uj)
      · rfl
      · exact False.elim ((Nat.not_lt_of_ge (jump b j i hb l hj)) ui)
    · exact ⟨0,fun i hi ui => (ex ⟨i,hi,ui⟩).elim⟩
  obtain ⟨u,U⟩ := anchor 3 (by decide)
  obtain ⟨v,V⟩ := anchor 5 (by decide)
  let A := (Finset.range k).image (fun j => u + f 5 j)
  let B := (Finset.range k).image (fun i => f 3 i + v)
  have idx (b i : ℕ) (hb : 2 ≤ b) (hi : f b i < 2^(2^k)) : i < k := by
    by_contra! le
    have e := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) le
    exact (Nat.not_lt_of_ge ((pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) e).trans
      (Nat.pow_le_pow_left hb _))) hi
  have sub : S ⊆ A ∪ B := by
    intro n hn
    obtain ⟨lo,up,cut,rem,fd,ng,np⟩ := hS n hn
    obtain ⟨i,j,eq⟩ := (((s55 n rem).mp fd).resolve_left ng).resolve_left np
    change n = f 3 (i+2) + f 5 j at eq
    apply Finset.mem_union.mpr
    by_cases hi : X ≤ f 3 (i+2)
    · left
      apply Finset.mem_image.mpr
      exact ⟨j,Finset.mem_range.mpr (idx 5 j (by decide) (by omega)),
        by rw [← U (i+2) hi (by omega), eq]⟩
    · right
      apply Finset.mem_image.mpr
      exact ⟨i+2,Finset.mem_range.mpr (idx 3 (i+2) (by decide) (by omega)),
        by rw [← V j (by omega) (by omega), eq]⟩
  have ha : A.card ≤ k := by simpa [A] using
    (Finset.card_image_le (s := Finset.range k) (f := fun j => u + f 5 j))
  have hb : B.card ≤ k := by simpa [B] using
    (Finset.card_image_le (s := Finset.range k) (f := fun i => f 3 i + v))
  have := (Finset.card_le_card sub).trans (Finset.card_union_le A B)
  omega

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem oddIndex58 (i j u v : ℕ)
    (e : 2^i*(2*u+1) = 2^j*(2*v+1)) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at e
      omega
  | succ i ih =>
    cases j with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at e
      omega
    | succ j =>
      simp only [pow_succ', mul_assoc] at e
      exact congrArg Nat.succ (ih j (by omega))

private theorem squareStep58 (x i u : ℕ)
    (e : x = 1+4*2^i*(2*u+1)) :
    ∃ v : ℕ, x^2 = 1+4*2^(i+1)*(2*v+1) := by
  refine ⟨u+2^i*(2*u+1)^2,?_⟩
  rw [e,pow_succ (2:ℕ) i]
  ring

theorem s58 (n h t : ℕ) (rem : n%30 = 16)
    (hn : n = 2+4*2^h*(2*t+1))
    (fd : ∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b)
    (ng : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q)
    (np : ¬ (n-9).Prime) :
    ∃ i j : ℕ, 2 ≤ i ∧ n = 3^(2^i)+5^(2^j) ∧
      (i = j ∨ min i j = h) := by
  obtain ⟨k,j,eq⟩ := (((s55 n rem).mp fd).resolve_left ng).resolve_left np
  have three (l : ℕ) : ∃ u : ℕ,
      (3:ℕ)^(2^(l+2)) = 1+4*2^(l+2)*(2*u+1) := by
    induction l with
    | zero => exact ⟨2,by decide⟩
    | succ l ih =>
      obtain ⟨u,hu⟩ := ih
      rw [show l+1+2 = (l+2)+1 by omega, pow_succ 2 (l+2), pow_mul]
      exact squareStep58 _ _ _ hu
  have five (l : ℕ) : ∃ u : ℕ,
      (5:ℕ)^(2^l) = 1+4*2^l*(2*u+1) := by
    induction l with
    | zero => exact ⟨0,by decide⟩
    | succ l ih =>
      obtain ⟨u,hu⟩ := ih
      rw [pow_succ 2 l,pow_mul]
      exact squareStep58 _ _ _ hu
  have low (i r u v : ℕ) (lt : i < r)
      (E : n = (1+4*2^i*(2*u+1))+(1+4*2^r*(2*v+1))) : i = h := by
    let d := r-i-1
    have er : r = i+(d+1) := by dsimp [d]; omega
    rw [er,pow_add,pow_succ (2:ℕ) d] at E
    apply oddIndex58 i h (u+2^d*(2*v+1)) t
    nlinarith only [E,hn]
  obtain ⟨u,hu⟩ := three k
  obtain ⟨v,hv⟩ := five j
  refine ⟨k+2,j,by omega,eq,?_⟩
  rw [hu,hv] at eq
  rcases lt_trichotomy (k+2) j with lt | same | gt
  · exact Or.inr ((min_eq_left lt.le).trans (low _ _ _ _ lt eq))
  · exact Or.inl same
  · exact Or.inr ((min_eq_right gt.le).trans
      (low _ _ _ _ gt (eq.trans (Nat.add_comm ..))))
end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

private theorem residues59 (b c k : ℕ)
    (base : ∃ u : ℕ, b^(2^2) = 1+16*(8*u+c)) :
    ∃ u : ℕ, b^(2^(k+2)) = 1+16*2^k*(8*u+c) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u+2^k*(8*u+c)^2,?_⟩
    rw [show k+1+2 = (k+2)+1 by omega, pow_succ 2 (k+2),
      pow_mul, hu, pow_succ (2:ℕ) k]
    ring

theorem s59 (n h t : ℕ) (rem : n%30 = 16)
    (hn : n = 2+4*2^h*(2*t+1))
    (fd : ∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b)
    (ng : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q)
    (np : ¬ (n-9).Prime) :
    ∃ i j : ℕ, 2 ≤ i ∧ n = 3^(2^i)+5^(2^j) ∧
      ((i = j ∧ h = i+2) ∨ (i ≠ j ∧ min i j = h)) := by
  obtain ⟨i,j,hi,e,alt⟩ := s58 n h t rem hn fd ng np
  refine ⟨i,j,hi,e,?_⟩
  by_cases same : i = j
  · subst j
    refine Or.inl ⟨rfl,?_⟩
    let k := i-2
    have ik : i = k+2 := by dsimp [k]; omega
    obtain ⟨u,hu⟩ := residues59 3 5 k ⟨0,by decide⟩
    obtain ⟨v,hv⟩ := residues59 5 7 k ⟨4,by decide⟩
    rw [ik,hu,hv] at e
    have ex : 2^(k+4)*(2*(u+v+1)+1) = 2^h*(2*t+1) := by
      rw [pow_add]
      nlinarith only [e,hn]
    have := oddIndex58 (k+4) h (u+v+1) t ex
    omega
  · exact Or.inr ⟨same,alt.resolve_left same⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s61 (n p d t : ℕ) (hn : n % 30 = 16) (hp : p.Prime)
    (oddp : p ≠ 2) (hd : p ∣ n) (ht : p-1 = 2^d*(2*t+1)) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a+b) ∨ (n-9).Prime ∨
    (∃ i j : ℕ, 0 < j ∧ min (i+2) j < d ∧
      n = 3^(2^(i+2)) + 5^(2^j)) := by
  rw [s55 n hn]
  constructor
  · rintro (g | q | ⟨i,j,e⟩)
    · exact Or.inl g
    · exact Or.inr (Or.inl q)
    have pos : 0 < j := by
      by_contra! z
      have zj : j = 0 := by omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
        (by positivity : (2:ℕ)^(i+2) ≠ 0)
      rw [zj,hk,pow_succ] at e
      norm_num at e
      omega
    refine Or.inr (Or.inr ⟨i,j,pos,?_,e⟩)
    by_contra! le
    have li := le_trans le (min_le_left (i+2) j)
    have lj := le_trans le (min_le_right (i+2) j)
    have h3 : p ≠ 3 := by rintro rfl; omega
    have lb := hp.two_le
    have big : 3 < p := by omega
    letI : Fact p.Prime := ⟨hp⟩
    have nz (a : ℕ) (lo : 0 < a) (hi : a < p) : (a : ZMod p) ≠ 0 := by
      intro h
      exact (Nat.not_le_of_gt hi)
        (Nat.le_of_dvd lo ((ZMod.natCast_eq_zero_iff ..).mp h))
    have zeroN : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
    let x : ZMod p := 3^(2^(i+2-d) : ℕ)
    let y : ZMod p := 5^(2^(j-d) : ℕ)
    have eq : (n : ZMod p) = x^(2^d : ℕ)+y^(2^d : ℕ) := by
      dsimp [x,y]
      simp only [← pow_mul, ← pow_add, Nat.sub_add_cancel li,
        Nat.sub_add_cancel lj]
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using
        congrArg (fun z : ℕ => (z : ZMod p)) e
    have nx : x ≠ 0 := pow_ne_zero _ (nz 3 (by decide) big)
    let r := y/x
    have sq : r^(2^d : ℕ) = -1 := by
      dsimp [r]
      rw [div_pow, div_eq_iff (pow_ne_zero _ nx)]
      linear_combination zeroN - eq
    have nr : r ≠ 0 := by
      intro h
      simpa [h, show (2:ℕ)^d ≠ 0 by positivity] using sq
    have ferm := ZMod.pow_card_sub_one_eq_one nr
    rw [ht,pow_mul,sq,pow_succ,pow_mul] at ferm
    norm_num at ferm
    have two : (2 : ZMod p) = 0 := by linear_combination -ferm
    exact nz 2 (by decide) (by omega) two
  · rintro (g | q | ⟨i,j,_,_,e⟩)
    · exact Or.inl g
    · exact Or.inr (Or.inl q)
    · exact Or.inr (Or.inr ⟨i,j,e⟩)

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s62 (L B : ℕ) :
    ∃ D R : ℕ, 0 < D ∧ ∀ t i : ℕ, i < L →
      let m := D*(t+1)+R+2*i
      Even m ∧ ∀ a b : ℕ, IsFermiDiracPrime a → IsFermiDiracPrime b →
        m^2 = a+b → a.Prime ∧ b.Prime ∧ B < a ∧ B < b := by
  let C := 2*(B+L+2)
  let K := (C^2).factorial
  refine ⟨2*K,2*(B+2),by have := Nat.factorial_pos (C^2); dsimp [K]; omega,?_⟩
  intro t i hi
  let F := 2*K*(t+1)
  let r := 2*(B+i+2)
  let m := F+r
  have em : Even m := ⟨K*(t+1)+(B+i+2),by dsimp [m,F,r]; ring⟩
  have align : 2*K*(t+1)+2*(B+2)+2*i = m := by dsimp [m,F,r]; ring
  dsimp only
  rw [align]
  refine ⟨em,?_⟩
  intro a b fa fb he
  have posF : 0 < F := by
    dsimp [F,K]
    positivity
  have er : r = 2*(B+i+2) := rfl
  have mr : m = F+r := rfl
  have rc : r ≤ C := by dsimp [C,r]; omega
  have cap : r^2 ≤ C^2 := Nat.pow_le_pow_left rc _
  have large : 2*r ≤ r^2 := by
    have h := Nat.mul_le_mul_right r (show 2 ≤ r by omega)
    simpa [pow_two] using h
  have liftD (d : ℕ) (lo : 0 < d) (up : d ≤ r^2) : d ∣ F :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Nat.dvd_factorial lo (up.trans cap)) 2) _
  have reject (d y : ℕ) (lo : 1 < d) (lt : d < y) (dv : d ∣ y)
      (py : y.Prime) : False := by
    have := (Nat.dvd_prime py).mp dv
    omega
  have mixed (p u : ℕ) (pp : p.Prime) (eq : m^2 = p+u^2) : False := by
    have root := mixedRoot (by omega : 2 ≤ m) pp eq
    have eu : m = u+1 := by omega
    rw [eu] at eq
    have ep : p = 2*u+1 := by nlinarith only [eq]
    let d := 2*r-1
    have ed : d = 2*r-1 := rfl
    have ey : p = 2*F+d := by omega
    apply reject d p (by omega) (by omega) _ pp
    rw [ey]
    exact dvd_add (dvd_mul_of_dvd_right (liftD d (by omega) (by omega)) 2) dvd_rfl
  have primes : a.Prime ∧ b.Prime := by
    rcases fdCases fa with pa | ⟨u,hu⟩ <;>
      rcases fdCases fb with pb | ⟨v,hv⟩
    · exact ⟨pa,pb⟩
    · exact (mixed a v pa (hv ▸ he)).elim
    · exact (mixed b u pb (by rw [← hu,Nat.add_comm b]; exact he)).elim
    · subst a
      subst b
      exact (noEvenTargetSquares em he fa fb).elim
  have bound (x y : ℕ) (eq : m^2 = x+y) (py : y.Prime) : B < x := by
    by_contra! small
    let d := r^2-x
    have ed : d+x = r^2 := by dsimp [d]; omega
    have ey : y = F*(F+2*r)+d := by
      rw [mr] at eq
      nlinarith only [ed,eq]
    have pos := Nat.mul_pos posF (show 0 < F+2*r by omega)
    apply reject d y (by omega) (by omega) _ py
    rw [ey]
    exact dvd_add (dvd_mul_of_dvd_left (liftD d (by omega) (by omega)) _) dvd_rfl
  exact ⟨primes.1,primes.2,bound a b he primes.2,
    bound b a (he.trans (Nat.add_comm ..)) primes.1⟩

end MathResearch

namespace MathResearch

theorem s66 (n i j k : ℕ) (e : n = 3^(2^i) + 5^(2^j)) :
    (3^(2^(k+2)) ≤ n ↔ k+2 ≤ i ∨ k+2 ≤ j) ∧
    (5^(2^(k+2)) ≤ n ↔ k+2 < i ∨ k+2 ≤ j) := by
  let f (b t : ℕ) := b^(2^t)
  change n = f 3 i + f 5 j at e
  change (f 3 (k+2) ≤ n ↔ _) ∧ (f 5 (k+2) ≤ n ↔ _)
  have mono (b u v : ℕ) (hb : 1 ≤ b) (h : u ≤ v) : f b u ≤ f b v :=
    pow_le_pow_right₀ hb (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h)
  have cross (u : ℕ) : f 3 u ≤ f 5 u :=
    Nat.pow_le_pow_left (by decide : 3 ≤ (5:ℕ)) _
  have step (b u : ℕ) : f b (u+1) = (f b u)^2 := by
    dsimp [f]
    rw [pow_succ 2 u, pow_mul]
  have liftGap (a b : ℕ) (h : 2*a < b) : 2*a^2 < b^2 := by
    have z := Nat.pow_le_pow_left (show 2*a+1 ≤ b by omega) 2
    calc
      2*a^2 ≤ 4*a^2 := Nat.mul_le_mul_right _ (by decide)
      _ < b^2 := by nlinarith only [z, Nat.zero_le a]
  have gaps (u : ℕ) :
      2*f 3 (u+1) < f 5 (u+1) ∧ 2*f 5 (u+1) < f 3 (u+2) := by
    induction u with
    | zero => decide
    | succ u ih =>
      exact ⟨by rw [step 3 (u+1), step 5 (u+1)]; exact liftGap _ _ ih.1,
        by rw [step 5 (u+1), step 3 (u+2)]; exact liftGap _ _ ih.2⟩
  have g := (gaps k).2
  have g' : 2*f 3 (k+2) < f 5 (k+2) := (gaps (k+1)).1
  have g'' : 2*f 5 (k+2) < f 3 (k+3) := (gaps (k+1)).2
  constructor
  · constructor
    · intro h
      by_contra! low
      have a := (mono 3 i (k+1) (by decide) (by omega)).trans (cross _)
      have b := mono 5 j (k+1) (by decide) (by omega)
      omega
    · rintro (hi | hj)
      · have a := mono 3 (k+2) i (by decide) hi
        omega
      · have b := (cross (k+2)).trans (mono 5 _ _ (by decide) hj)
        omega
  · constructor
    · intro h
      by_contra! low
      have a := mono 3 i (k+2) (by decide) (by omega)
      have b := mono 5 j (k+1) (by decide) (by omega)
      omega
    · rintro (hi | hj)
      · have a := mono 3 (k+3) i (by decide) (by omega)
        omega
      · have b := mono 5 (k+2) j (by decide) hj
        omega

end MathResearch

namespace MathResearch

private theorem inj67 (i j u v : ℕ)
    (e : (3:ℕ)^(2^(i+2)) + 5^(2^j) = 3^(2^(u+2)) + 5^(2^v)) :
    i = u ∧ j = v := by
  have strict (b s t : ℕ) (hb : 1 < b) (lt : s < t) :
      b^(2^s) < b^(2^t) :=
    pow_lt_pow_right₀ hb (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) lt)
  have exclude (a b c d : ℕ) (lt : a < c)
      (eq : (3:ℕ)^(2^(a+2)) + 5^(2^b) = 3^(2^(c+2)) + 5^(2^d)) :
      False := by
    let n := (3:ℕ)^(2^(a+2)) + 5^(2^b)
    have E : n = 3^(2^(c+2)) + 5^(2^d) := eq
    have hi := (s66 n (c+2) d c E).1.mpr (Or.inl le_rfl)
    have dis := (s66 n (a+2) b c rfl).1.mp hi
    have cb : c+2 ≤ b := by omega
    let t := b-2
    have tb : t+2 = b := by dsimp [t]; omega
    have hit := (s66 n (a+2) b t rfl).2.mpr (Or.inr tb.le)
    have dis' := (s66 n (c+2) d t E).2.mp hit
    have bd : b ≤ d := by omega
    have h₁ := strict 3 (a+2) (c+2) (by decide) (by omega)
    have h₂ : (5:ℕ)^(2^b) ≤ 5^(2^d) :=
      pow_le_pow_right₀ (by decide : 1 ≤ (5:ℕ))
        (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) bd)
    omega
  have same : i = u := by
    rcases lt_trichotomy i u with h | h | h
    · exact (exclude _ _ _ _ h e).elim
    · exact h
    · exact (exclude _ _ _ _ h e.symm).elim
  subst u
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy j v with h | h | h
  · have := strict 5 j v (by decide) h
    omega
  · exact h
  · have := strict 5 v j (by decide) h
    omega

theorem s67 (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k*(k+1) ∧ ∀ n : ℕ, n ∈ S ↔
      n < 3^(2^(k+2)) ∧ ∃ i j : ℕ, n = 3^(2^(i+2)) + 5^(2^(j+1)) := by
  classical
  let P := (Finset.range k) ×ˢ (Finset.range (k+1))
  let f := fun z : ℕ × ℕ => (3:ℕ)^(2^(z.1+2)) + 5^(2^(z.2+1))
  refine ⟨P.image f,?_,?_⟩
  · have inj : Function.Injective f := by
      rintro ⟨i,j⟩ ⟨u,v⟩ eq
      obtain ⟨h₁,h₂⟩ := inj67 i (j+1) u (v+1) eq
      exact Prod.ext h₁ (by change j = v; omega)
    rw [Finset.card_image_of_injOn inj.injOn]
    simp [P]
  · intro n
    constructor
    · intro hn
      obtain ⟨⟨i,j⟩,hp,rfl⟩ := Finset.mem_image.mp hn
      have bounds : i < k ∧ j < k+1 := by simpa [P] using hp
      refine ⟨?_,i,j,rfl⟩
      have test := (s66 (f (i,j)) (i+2) (j+1) k rfl).1
      omega
    · rintro ⟨hn,i,j,e⟩
      have test := (s66 n (i+2) (j+1) k e).1
      have bounds : i < k ∧ j < k+1 := by omega
      exact Finset.mem_image.mpr ⟨(i,j),by simpa [P] using bounds,e.symm⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s70 (Q B L : ℕ) (hQ : 0 < Q) :
    ∃ D R : ℕ, 0 < D ∧ ∀ t i : ℕ, i < L →
      let n := D*(t+1)+R+2*Q*i
      Even n ∧ Q ∣ n ∧ ∀ h x : ℕ, 0 < h → h ≤ Q →
        IsFermiDiracPrime x →
        x+B < h*(n/Q) ∨ h*(n/Q)+B < x := by
  let U := 2*(B+L+2)
  let C := Q*U+B
  let M := C.factorial
  have pm : 0 < M := Nat.factorial_pos _
  refine ⟨Q*(2*(M*M)),Q*(2*(B+2)),by positivity,?_⟩
  intro t i hi
  let F := 2*(M*M)*(t+1)
  let r := 2*(B+i+2)
  have align : Q*(2*(M*M))*(t+1)+Q*(2*(B+2))+2*Q*i = Q*(F+r) := by
    dsimp [F,r]; ring
  dsimp only
  rw [align]
  refine ⟨⟨Q*(M*M*(t+1)+(B+i+2)),by dsimp [F,r]; ring⟩,
    ⟨F+r,rfl⟩,?_⟩
  intro h x hh hle fx
  have divQ : Q*(F+r)/Q = F+r := by simp [hQ.ne']
  rw [divQ,Nat.mul_add]
  by_contra! near
  have rb : B+2 ≤ r := by dsimp [r]; omega
  have lr : r ≤ h*r := by
    simpa using Nat.mul_le_mul_right r (show 1 ≤ h from hh)
  have ur : h*r ≤ Q*U := (Nat.mul_le_mul_right r hle).trans
    (Nat.mul_le_mul_left Q (show r ≤ U by dsimp [r,U]; omega))
  let d := x-h*F
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hc : d ≤ C := by dsimp [d,C]; omega
  have ex : x = h*F+d := by dsimp [d]; omega
  obtain ⟨w,hw⟩ : d ∣ M := Nat.dvd_factorial (by omega) hc
  have pw : 0 < w := by
    by_contra! bad
    have z : w = 0 := by omega
    simp [z] at hw
    omega
  let s := 2*h*w*w*(t+1)
  have ps : 0 < s := by dsimp [s]; positivity
  have pd : 0 < d*s := Nat.mul_pos (by omega) ps
  have fac : x = d*(d*s+1) := by
    rw [ex]; dsimp [F,s]; rw [hw]; ring
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (by omega : d*s+1 ≠ 1)
  obtain ⟨v,k,hv,ev⟩ := fx
  have pv : p = v := by
    apply base_of_divisor hp hv
    rw [← ev,fac]
    exact dvd_mul_of_dvd_left dp _
  have qv : q = v := by
    apply base_of_divisor hq hv
    rw [← ev,fac]
    exact dvd_mul_of_dvd_right dq _
  have dp' : p ∣ d*s+1 := (pv.trans qv.symm) ▸ dq
  have bad := Nat.dvd_sub dp' (dvd_mul_of_dvd_left dp s)
  exact hp.not_dvd_one (by simpa using bad)

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s71 (k : ℕ) :
    ∃ S : Finset ℕ, S.card = k^2 ∧ ∀ n ∈ S,
      n < 3^(2^(4*k+2)) ∧ n % 30 = 16 ∧ ¬ (n-9).Prime ∧
      ∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b := by
  classical
  let f := fun z : ℕ × ℕ =>
    (3:ℕ)^(2^(4*z.1+2)) + 5^(2^(4*z.2+4))
  let P := Finset.range k ×ˢ Finset.range k
  have cycle (b c r : ℕ) (base : b^(2^c) % 330 = r)
      (fixr : r^16 % 330 = r) (u : ℕ) :
      b^(2^(4*u+c)) % 330 = r := by
    induction u with
    | zero => simpa using base
    | succ u ih =>
      rw [show 4*(u+1)+c = (4*u+c)+4 by omega, pow_add, pow_mul]
      calc
        _ = ((b^(2^(4*u+c))) % 330)^16 % 330 := Nat.pow_mod .. 
        _ = r := by rw [ih,fixr]
  refine ⟨P.image f,?_,?_⟩
  · have inj : Function.Injective f := by
      rintro ⟨i,j⟩ ⟨u,v⟩ e
      obtain ⟨h,g⟩ := inj67 (4*i) (4*j+4) (4*u) (4*v+4) e
      exact Prod.ext (by change i = u; omega) (by change j = v; omega)
    rw [Finset.card_image_of_injOn inj.injOn]
    simp [P,pow_two]
  · intro n hn
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := Finset.mem_image.mp hn
    have bounds : u < k ∧ v < k := by simpa [P] using hm
    have h := (s66 (f (u,v)) (4*u+2) (4*v+4) (4*k) rfl).1
    have a := cycle 3 2 81 (by decide) (by decide) u
    have b := cycle 5 4 115 (by decide) (by decide) v
    have remn : f (u,v) % 330 = 196 := by
      change ((3:ℕ)^(2^(4*u+2)) + 5^(2^(4*v+4))) % 330 = 196
      rw [Nat.add_mod,a,b]
    refine ⟨by omega,by omega,?_,_,_,⟨3,4*u+2,by decide,rfl⟩,
      ⟨5,4*v+4,by decide,rfl⟩,rfl⟩
    intro prime
    have dv : 11 ∣ f (u,v)-9 := by omega
    have := (Nat.dvd_prime prime).mp dv
    omega

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s72 (k n : ℕ) (hr : n % 330 = 196)
    (lo : 2 * 5^(2^(k+1)) < n)
    (hi : n ≤ 2^(2^k) * 5^(2^(k+1))) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q := by
  have regroup (b d : ℕ) :
      b^(2^(k+d)) = (b^(2^d))^(2^k) := by
    rw [Nat.add_comm k d, pow_add, pow_mul]
  have cap : n < 3^(2^(k+2)) := by
    apply lt_of_le_of_lt hi
    rw [regroup 5 1, regroup 3 2, ← mul_pow]
    exact pow_lt_pow_left₀ (by decide) (by positivity) (by positivity)
  have mono (b i : ℕ) (hb : 1 ≤ b) (h : i ≤ k+1) :
      b^(2^i) ≤ b^(2^(k+1)) :=
    pow_le_pow_right₀ hb (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h)
  rw [s55 n (by omega)]
  constructor
  · rintro (g | prime | ⟨i,j,e⟩)
    · exact g
    · have dv : 11 ∣ n-9 := by omega
      have := (Nat.dvd_prime prime).mp dv
      omega
    · have test := (s66 n (i+2) j k e).1
      have bi := mono 3 (i+2) (by decide) (by omega)
      have bj := mono 5 j (by decide) (by omega)
      have cross : (3:ℕ)^(2^(k+1)) ≤ 5^(2^(k+1)) :=
        Nat.pow_le_pow_left (by decide) _
      omega
  · exact Or.inl

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s73 (n : ℕ) (hr : n % 330 = 196) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∨
    (∃ u v : ℕ, n = 3^(2^(4*u+2)) + 5^(2^(4*v+4))) ∨
    (∃ u v : ℕ, n = 3^(2^(4*u+3)) + 5^(2^(4*v+3))) := by
  have cycle (b c r u : ℕ) (base : b^(2^c) % 330 = r)
      (fixr : r^16 % 330 = r) :
      b^(2^(4*u+c)) % 330 = r := by
    induction u with
    | zero => simpa using base
    | succ u ih =>
      rw [show 4*(u+1)+c = (4*u+c)+4 by omega, pow_add, pow_mul]
      calc
        _ = ((b^(2^(4*u+c))) % 330)^16 % 330 := Nat.pow_mod ..
        _ = r := by rw [ih,fixr]
  rw [s55 n (by omega)]
  constructor
  · rintro (g | pr | ⟨i,j,e⟩)
    · exact Or.inl g
    · have dv : 11 ∣ n-9 := by omega
      have := (Nat.dvd_prime pr).mp dv
      omega
    · have pos : j ≠ 0 := by
        rintro rfl
        obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero
          (by positivity : (2:ℕ)^(i+2) ≠ 0)
        rw [hl,pow_succ] at e
        norm_num at e
        omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
      let u := i/4
      let v := j/4
      have A : i = 4*u ∨ i = 4*u+1 ∨ i = 4*u+2 ∨ i = 4*u+3 := by
        dsimp [u]; omega
      have B : j = 4*v ∨ j = 4*v+1 ∨ j = 4*v+2 ∨ j = 4*v+3 := by
        dsimp [v]; omega
      have hm := hr
      rw [e,Nat.add_mod] at hm
      rcases A with h|h|h|h <;> rcases B with t|t|t|t <;>
        rw [h,t] at hm e <;>
        simp only [Nat.succ_eq_add_one,Nat.add_assoc] at hm e <;>
        first
        | exact Or.inr (Or.inl ⟨u,v,e⟩)
        | exact Or.inr (Or.inr ⟨u,v,e⟩)
        | (first
           | rw [cycle 3 2 81 u (by decide) (by decide)] at hm
           | rw [cycle 3 3 291 u (by decide) (by decide)] at hm
           | rw [cycle 3 4 201 u (by decide) (by decide)] at hm
           | rw [cycle 3 5 141 u (by decide) (by decide)] at hm)
          (first
           | rw [cycle 5 1 25 v (by decide) (by decide)] at hm
           | rw [cycle 5 2 295 v (by decide) (by decide)] at hm
           | rw [cycle 5 3 235 v (by decide) (by decide)] at hm
           | rw [cycle 5 4 115 v (by decide) (by decide)] at hm)
          norm_num at hm
  · rintro (g | ⟨u,v,e⟩ | ⟨u,v,e⟩)
    · exact Or.inl g
    · exact Or.inr (Or.inr ⟨4*u,4*v+4,e⟩)
    · exact Or.inr (Or.inr ⟨4*u+1,4*v+3,e⟩)

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s75 (k : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ 2*(k+1)^2 ∧ ∀ n : ℕ,
      n % 330 = 196 → n % (2^(4*k+2)) ∉ S →
      ((∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
       ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) := by
  classical
  let M := (2:ℕ)^(4*k+2)
  let P := Finset.range (k+1) ×ˢ Finset.range (k+1)
  let F (c d : ℕ) (z : ℕ × ℕ) :=
    ((3:ℕ)^(2^(4*z.1+c)) + 5^(2^(4*z.2+d))) % M
  have expansion (a i : ℕ) :
      ∃ w : ℕ, (2*a+1)^(2^i) = 2^(i+1)*w+1 := by
    induction i with
    | zero => exact ⟨a,by simp⟩
    | succ i ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨w+2^i*w*w,?_⟩
      rw [pow_succ 2 i, pow_mul, hw]
      simp only [Nat.succ_eq_add_one, pow_succ]
      ring
  have tail (a i : ℕ) (hi : 4*k+2 ≤ i+1) :
      (2*a+1)^(2^i) % M = 1 % M := by
    obtain ⟨w,hw⟩ := expansion a i
    obtain ⟨v,hv⟩ : M ∣ 2^(i+1) := pow_dvd_pow 2 hi
    rw [hw,hv,Nat.mul_assoc,Nat.add_mod]
    simp
  have clip (a u c : ℕ) (hc : 2 ≤ c) :
      (2*a+1)^(2^(4*u+c)) % M =
        (2*a+1)^(2^(4*min u k+c)) % M := by
    by_cases h : u ≤ k
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega : k ≤ u)]
      exact (tail a _ (by omega)).trans (tail a _ (by omega)).symm
  have hit (u v c d : ℕ) (hc : 2 ≤ c) (hd : 2 ≤ d) :
      F c d (u,v) ∈ P.image (F c d) := by
    apply Finset.mem_image.mpr
    refine ⟨(min u k,min v k),?_,?_⟩
    · have hu := min_le_right u k
      have hv := min_le_right v k
      simpa [P] using
        (show min u k < k+1 ∧ min v k < k+1 by omega)
    · change (_ + _) % M = (_ + _) % M
      rw [Nat.add_mod, Nat.add_mod ((3:ℕ)^(2^(4*u+c)))]
      exact congrArg₂ (fun x y : ℕ => (x+y)%M)
        (clip 1 u c hc).symm (clip 2 v d hd).symm
  refine ⟨P.image (F 2 4) ∪ P.image (F 3 3),?_,?_⟩
  · calc
      _ ≤ (P.image (F 2 4)).card + (P.image (F 3 3)).card :=
        Finset.card_union_le ..
      _ ≤ P.card + P.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = _ := by simp [P,pow_two]; ring
  · intro n hn miss
    rw [s73 n hn]
    constructor
    · rintro (g | ⟨u,v,e⟩ | ⟨u,v,e⟩)
      · exact g
      · subst n
        exact (miss (Finset.mem_union_left _ (hit u v 2 4 (by decide) (by decide)))).elim
      · subst n
        exact (miss (Finset.mem_union_right _ (hit u v 3 3 (by decide) (by decide)))).elim
    · exact Or.inl

end MathResearch

namespace MathResearch
open OMA.S_oeis_a241927

theorem s76 (k : ℕ) :
    ∃ S : Finset ℕ, S.card = 2*k^2 ∧
      (∀ n ∈ S, n % 330 = 196 ∧ n < 3^(2^(4*k+2))) ∧
      ∀ n : ℕ, n % 330 = 196 → n < 3^(2^(4*k+2)) →
        ((∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∨ n ∈ S) := by
  classical
  let P := Finset.range k ×ˢ Finset.range k
  let F (c d : ℕ) (z : ℕ × ℕ) :=
    (3:ℕ)^(2^(4*z.1+c+2)) + 5^(2^(4*z.2+d))
  let A := P.image (F 0 4)
  let B := P.image (F 1 3)
  have cardF (c d : ℕ) : (P.image (F c d)).card = k^2 := by
    have inj : Function.Injective (F c d) := by
      rintro ⟨i,j⟩ ⟨u,v⟩ eq
      obtain ⟨h,t⟩ := inj67 (4*i+c) (4*j+d) (4*u+c) (4*v+d) eq
      exact Prod.ext (by change i = u; omega) (by change j = v; omega)
    rw [Finset.card_image_of_injOn inj.injOn]
    simp [P,pow_two]
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro n ha hb
    obtain ⟨⟨i,j⟩,_,h⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨u,v⟩,_,t⟩ := Finset.mem_image.mp hb
    obtain ⟨z,_⟩ := inj67 (4*i+0) (4*j+4) (4*u+1) (4*v+3) (h.trans t.symm)
    omega
  have mem (c d n : ℕ) (hc : c ≤ 1) (hd : 3 ≤ d) (he : d ≤ 4) :
      n ∈ P.image (F c d) ↔
        n < 3^(2^(4*k+2)) ∧ ∃ u v, n = F c d (u,v) := by
    constructor
    · intro hn
      obtain ⟨⟨u,v⟩,hp,rfl⟩ := Finset.mem_image.mp hn
      have h : u < k ∧ v < k := by simpa [P] using hp
      have t := (s66 (F c d (u,v)) (4*u+c+2) (4*v+d) (4*k) rfl).1
      exact ⟨by omega,u,v,rfl⟩
    · rintro ⟨lo,u,v,rfl⟩
      have t := (s66 (F c d (u,v)) (4*u+c+2) (4*v+d) (4*k) rfl).1
      exact Finset.mem_image.mpr ⟨(u,v),by
        simpa [P] using (show u < k ∧ v < k by omega),rfl⟩
  have cycle (b c r u : ℕ) (base : b^(2^c) % 330 = r)
      (fixr : r^16 % 330 = r) : b^(2^(4*u+c)) % 330 = r := by
    induction u with
    | zero => simpa using base
    | succ u ih =>
      rw [show 4*(u+1)+c = (4*u+c)+4 by omega,pow_add,pow_mul]
      calc
        _ = ((b^(2^(4*u+c))) % 330)^16 % 330 := Nat.pow_mod ..
        _ = r := by rw [ih,fixr]
  refine ⟨A ∪ B,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis,show A.card = k^2 from cardF 0 4,
        show B.card = k^2 from cardF 1 3]
    ring
  · intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · obtain ⟨lo,u,v,rfl⟩ := (mem 0 4 n (by decide) (by decide) (by decide)).mp h
      refine ⟨?_,lo⟩
      change ((3:ℕ)^(2^(4*u+2)) + 5^(2^(4*v+4))) % 330 = 196
      rw [Nat.add_mod,cycle 3 2 81 u (by decide) (by decide),
        cycle 5 4 115 v (by decide) (by decide)]
    · obtain ⟨lo,u,v,rfl⟩ := (mem 1 3 n (by decide) (by decide) (by decide)).mp h
      refine ⟨?_,lo⟩
      change ((3:ℕ)^(2^(4*u+3)) + 5^(2^(4*v+3))) % 330 = 196
      rw [Nat.add_mod,cycle 3 3 291 u (by decide) (by decide),
        cycle 5 3 235 v (by decide) (by decide)]
  · intro n hr lo
    rw [s73 n hr,Finset.mem_union]
    change (_ ∨ _ ∨ _) ↔ _ ∨ n ∈ P.image (F 0 4) ∨ n ∈ P.image (F 1 3)
    rw [mem 0 4 n (by decide) (by decide) (by decide),
        mem 1 3 n (by decide) (by decide) (by decide)]
    simp only [lo,true_and,F,Nat.add_zero,Nat.add_assoc]
    <;> rfl

end MathResearch

namespace MathResearch

theorem s78 (m p q i j : ℕ) (hm : 0 < m) (h₃ : 3 ∣ m) (h₅ : 5 ∣ m)
    (hp : p.Prime) (hq : q.Prime)
    (e : m^3 = p^(2^i) + q^(2^j)) : ¬ p ∣ m ∧ ¬ q ∣ m := by
  have sameBad (r a b : ℕ) (hr : r.Prime)
      (eqn : m^3 = r^(2^a) + r^(2^b)) : False := by
    have unequal (u v : ℕ) (lt : u < v)
        (h : m^3 = r^(2^u) + r^(2^v)) : False := by
      let d := 2^v - 2^u
      have bigger : (2:ℕ)^u < 2^v :=
        pow_lt_pow_right₀ (by decide) lt
      have hd : 0 < d := by dsimp [d]; omega
      have split : 2^v = 2^u + d := by dsimp [d]; omega
      have fac : m^3 = r^(2^u) * (1+r^d) := by
        conv at h => rhs; arg 2; rw [split,pow_add]
        simpa [Nat.mul_add] using h
      have dr : r ∣ r^d := dvd_pow_self _ hd.ne'
      have nd : ¬ r ∣ 1+r^d := by
        intro hh
        have z := Nat.dvd_sub hh dr
        exact hr.not_dvd_one (by simpa using z)
      have val := congrArg (fun n : ℕ => n.factorization r) fac
      have vr : r.factorization r = 1 := hr.factorization_self
      have vz := Nat.factorization_eq_zero_of_not_dvd nd
      simp only [Nat.factorization_mul (pow_ne_zero _ hr.ne_zero)
          (by positivity : 1+r^d ≠ 0), Nat.factorization_pow,
          Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          vr,vz,mul_one,add_zero] at val
      have dv : 3 ∣ (2:ℕ)^u := by omega
      have no := (by decide : Nat.Prime 3).dvd_of_dvd_pow dv
      omega
    rcases lt_trichotomy a b with lt|eq|gt
    · exact unequal a b lt eqn
    · subst b
      rw [← two_mul] at eqn
      have force (s : ℕ) (hs : s.Prime) (ds : s ∣ m) (nt : ¬ s ∣ 2) :
          s = r := by
        have dv : s ∣ m^3 := ds.trans (dvd_pow_self m (by decide))
        rw [eqn] at dv
        exact base_of_divisor hs hr ((hs.dvd_mul.mp dv).resolve_left nt)
      have x := force 3 (by decide) h₃ (by decide)
      have y := force 5 (by decide) h₅ (by decide)
      omega
    · exact unequal b a gt (by simpa [Nat.add_comm] using eqn)
  have move (r s u v : ℕ) (hr : r.Prime) (hs : s.Prime)
      (h : m^3 = r^(2^u) + s^(2^v)) (dr : r ∣ m) : False := by
    have dv := dr.trans (dvd_pow_self m (by decide : 3 ≠ 0))
    rw [h] at dv
    have dp : r ∣ r^(2^u) := dvd_pow_self _ (by positivity)
    have sub := Nat.dvd_sub dv dp
    have ds : r ∣ s^(2^v) := by simpa using sub
    have id := base_of_divisor hr hs ds
    subst s
    exact sameBad r u v hr h
  exact ⟨move p q i j hp hq e, move q p j i hq hp
    (by simpa [Nat.add_comm] using e)⟩

end MathResearch

namespace MathResearch

theorem s80 (m p q i j : ℕ) (hm : 0 < m) (h : 30 ∣ m)
    (hp : p.Prime) (hq : q.Prime)
    (e : m^6 = p^(2^i) + q^(2^j)) : i = 0 ∧ j = 0 := by
  have dm : m ∣ m^2 := dvd_pow_self _ (by decide)
  have d3 := (by decide : 3 ∣ 30).trans h
  have E : (m^2)^3 = p^(2^i) + q^(2^j) := by
    rw [← pow_mul]; exact e
  obtain ⟨np,nq⟩ := s78 (m^2) p q i j (by positivity)
    (d3.trans dm) (((by decide : 5 ∣ 30).trans h).trans dm) hp hq E
  have forces (a b r k : ℕ) (hr : r.Prime) (ha : a ≠ 1) (hb : b ≠ 1)
      (fac : a*b = r^k) : r ∣ a ∧ r ∣ b := by
    obtain ⟨u,hu,du⟩ := Nat.exists_prime_and_dvd ha
    obtain ⟨v,hv,dv⟩ := Nat.exists_prime_and_dvd hb
    have ur := base_of_divisor hu hr
      (fac ▸ dvd_mul_of_dvd_left du b : u ∣ r^k)
    have vr := base_of_divisor hv hr
      (fac ▸ dvd_mul_of_dvd_right dv a : v ∣ r^k)
    exact ⟨ur ▸ du, vr ▸ dv⟩
  have zeroIdx (r s u v : ℕ) (hr : r.Prime) (hs : s.Prime)
      (nr : ¬ r ∣ m^2) (ns : ¬ s ∣ m^2)
      (eqn : m^6 = r^(2^u) + s^(2^v)) : u = 0 := by
    cases u with
    | zero => rfl
    | succ u =>
      let x := r^(2^u)
      have es : (m^3)^2 = x^2 + s^(2^v) := by
        calc
          (m^3)^2 = m^6 := by ring
          _ = _ := by simpa only [x,pow_succ 2 u,pow_mul] using eqn
      have ps := pow_pos hs.pos (2^v)
      have px : 0 < x := pow_pos hr.pos _
      have lt : x < m^3 := by
        by_contra! ge
        have := Nat.pow_le_pow_left ge 2
        omega
      have sub := Nat.sub_add_cancel lt.le
      have fac : (m^3-x)*(m^3+x) = s^(2^v) := by
        nlinarith [congrArg (fun z : ℕ => z*(m^3+x)) sub,
          congrArg (fun z : ℕ => z*x) sub]
      have gap : m^3-x = 1 := by
        by_contra ne
        obtain ⟨da,db⟩ := forces _ _ _ _ hs ne (by omega) fac
        have bad := dvd_add da db
        rw [show m^3-x+(m^3+x) = 2*m^3 by omega] at bad
        rcases hs.dvd_mul.mp bad with ds | ds
        · exact ns (((ds.trans (by decide : 2 ∣ 30)).trans h).trans dm)
        · exact ns ((hs.dvd_of_dvd_pow ds).trans dm)
      have lb := Nat.le_of_dvd hm h
      have ms : m-1+1 = m := by omega
      have prod : (m-1)*(m^2+m+1) = r^(2^u) := by
        change _ = x
        nlinarith [congrArg (fun z : ℕ => z*(m^2+m+1)) ms]
      obtain ⟨da,db⟩ := forces _ _ _ _ hr (by omega) (by omega) prod
      have id : m^2+m+1 = (m-1)*(m+2)+3 := by
        nlinarith [congrArg (fun z : ℕ => z*(m+2)) ms]
      rw [id] at db
      have diff := Nat.dvd_sub db (dvd_mul_of_dvd_left da (m+2))
      have dr : r ∣ 3 := by simpa using diff
      exact (nr ((dr.trans d3).trans dm)).elim
  exact ⟨zeroIdx p q i j hp hq np nq e,
    zeroIdx q p j i hq hp nq np (by simpa [Nat.add_comm] using e)⟩

end MathResearch

namespace MathResearch

theorem s82 (m p q i j : ℕ) (hm : 0 < m) (hd : 6 ∣ m)
    (hp : p.Prime) (hq : q.Prime)
    (e : m^2 = p^(2^(i+1)) + q^(2^j)) :
    j = 0 ∧ m = p^(2^i)+1 ∧ q+1 = 2*m := by
  let x := p^(2^i)
  have E : m^2 = x^2 + q^(2^j) := by
    simpa only [x,pow_succ 2 i,pow_mul] using e
  have jz : j = 0 := by
    by_contra nz
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
    let y := q^(2^v)
    have eqs : m^2 = x^2 + y^2 := by
      simpa only [y,pow_succ 2 v,pow_mul] using E
    obtain ⟨w,hw⟩ := hd
    have dm3 : 3 ∣ m^2 := ⟨12*w^2,by rw [hw]; ring⟩
    have dm4 : 4 ∣ m^2 := ⟨9*w^2,by rw [hw]; ring⟩
    have test (t : ℕ) (dv : t ∣ m^2) :
        ((x%t)^2 % t + (y%t)^2 % t) % t = 0 := by
      have h := Nat.mod_eq_zero_of_dvd dv
      rw [eqs,Nat.add_mod,Nat.pow_mod x,Nat.pow_mod y] at h
      exact h
    have a := test 3 dm3
    have b := test 4 dm4
    have r3 : x%3 = 0 := by
      have hx := Nat.mod_lt x (by decide : 0 < 3)
      have hy := Nat.mod_lt y (by decide : 0 < 3)
      interval_cases (x%3) <;> interval_cases (y%3) <;> norm_num at *
    have r4 : x%4 = 0 ∨ x%4 = 2 := by
      have hx := Nat.mod_lt x (by decide : 0 < 4)
      have hy := Nat.mod_lt y (by decide : 0 < 4)
      interval_cases (x%4) <;> interval_cases (y%4) <;> norm_num at *
    have d2 : 2 ∣ x := by omega
    have d3 : 3 ∣ x := by omega
    have h2 := base_of_divisor (by decide : Nat.Prime 2) hp
      (show 2 ∣ p^(2^i) from d2)
    have h3 := base_of_divisor (by decide : Nat.Prime 3) hp
      (show 3 ∣ p^(2^i) from d3)
    omega
  subst j
  simp only [pow_zero,pow_one] at E
  have lt : x < m := by
    by_contra! ge
    have := Nat.pow_le_pow_left ge 2
    have := hq.pos
    omega
  have sub := Nat.sub_add_cancel lt.le
  have fac : (m-x)*(m+x) = q := by
    nlinarith [congrArg (fun z : ℕ => z*(m+x)) sub,
      congrArg (fun z : ℕ => z*x) sub]
  have dv : m+x ∣ q := fac ▸ dvd_mul_left _ _
  have px : 0 < x := pow_pos hp.pos _
  have big : m+x = q := ((Nat.dvd_prime hq).mp dv).resolve_left (by omega)
  have one : m-x = 1 := by
    by_contra ne
    have lb : 2 ≤ m-x := by omega
    have := Nat.mul_le_mul_right (m+x) lb
    omega
  exact ⟨rfl,by change m = x+1; omega,by omega⟩

end MathResearch

namespace MathResearch

theorem s83 (m : ℕ) (hm : 0 < m) (hd : 6 ∣ m) :
    (∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧
      m^2 = p^(2^(i+1)) + q^(2^j)) ↔
    (m-1).Prime ∧ (2*m-1).Prime := by
  constructor
  · rintro ⟨p,q,i,j,hp,hq,e⟩
    obtain ⟨_,hx,hy⟩ := s82 m p q i j hm hd hp hq e
    have iz : i = 0 := by
      cases i with
      | zero => rfl
      | succ k =>
        let t := p^(2^k)
        have eqm : m = t^2 + 1 := by
          simpa only [t,pow_succ 2 k,pow_mul] using hx
        have modt : t^2 % 3 = 2 := by omega
        rw [Nat.pow_mod t] at modt
        have bound := Nat.mod_lt t (by decide : 0 < 3)
        interval_cases (t%3) <;> norm_num at modt
    subst i
    simp only [pow_zero,pow_one] at hx
    rwa [show m-1 = p by omega, show 2*m-1 = q by omega,
      and_iff_right hp]
  · rintro ⟨hp,hq⟩
    refine ⟨m-1,2*m-1,0,0,hp,hq,?_⟩
    simp only [zero_add,pow_one,pow_zero]
    have a : m-1+1 = m := by omega
    have b : 2*m-1+1 = 2*m := by omega
    nlinarith [congrArg (fun z : ℕ => z^2) a]

end MathResearch

namespace MathResearch

theorem s85 (m p q i j : ℕ) (hm : 0 < m) (hd : 2 ∣ m)
    (hp : p.Prime) (hq : q.Prime)
    (e : m^2 = p^(2^(i+1)) + q^(2^j)) :
    j = 0 ∧ m = p^(2^i)+1 ∧ q+1 = 2*m ∧ (i = 0 ∨ p = 3) := by
  let x := p^(2^i)
  have E : m^2 = x^2 + q^(2^j) := by
    simpa only [x,pow_succ 2 i,pow_mul] using e
  have sq (t : ℕ) (ht : ¬ 3 ∣ t) : t^2 % 3 = 1 := by
    have h : t%3 = 1 ∨ t%3 = 2 := by omega
    rw [Nat.pow_mod t]
    rcases h with h|h <;> rw [h] <;> decide
  have jz : j = 0 := by
    by_contra nz
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
    let y := q^(2^v)
    have eqs : m^2 = x^2 + y^2 := by
      simpa only [y,pow_succ 2 v,pow_mul] using E
    obtain ⟨w,hw⟩ := hd
    have dv : 4 ∣ m^2 := ⟨w^2,by rw [hw]; ring⟩
    have h := Nat.mod_eq_zero_of_dvd dv
    rw [eqs,Nat.add_mod,Nat.pow_mod x,Nat.pow_mod y] at h
    have residues : (x%4 = 0 ∨ x%4 = 2) ∧ (y%4 = 0 ∨ y%4 = 2) := by
      have hx := Nat.mod_lt x (by decide : 0 < 4)
      have hy := Nat.mod_lt y (by decide : 0 < 4)
      interval_cases (x%4) <;> interval_cases (y%4) <;> norm_num at *
    have dx : 2 ∣ x := by omega
    have dy : 2 ∣ y := by omega
    have pp := base_of_divisor (by decide : Nat.Prime 2) hp
      (show 2 ∣ p^(2^i) from dx)
    have qq := base_of_divisor (by decide : Nat.Prime 2) hq
      (show 2 ∣ q^(2^v) from dy)
    have nx : ¬ 3 ∣ x := by
      intro bad
      have := base_of_divisor (by decide : Nat.Prime 3) hp
        (show 3 ∣ p^(2^i) from bad)
      omega
    have ny : ¬ 3 ∣ y := by
      intro bad
      have := base_of_divisor (by decide : Nat.Prime 3) hq
        (show 3 ∣ q^(2^v) from bad)
      omega
    have z : m^2 % 3 = 2 := by
      rw [eqs,Nat.add_mod,sq x nx,sq y ny]
    rw [Nat.pow_mod m] at z
    have hb := Nat.mod_lt m (by decide : 0 < 3)
    interval_cases (m%3) <;> norm_num at z
  subst j
  simp only [pow_zero,pow_one] at E
  have lt : x < m := by
    by_contra! ge
    have := Nat.pow_le_pow_left ge 2
    have := hq.pos
    omega
  have sub := Nat.sub_add_cancel lt.le
  have fac : (m-x)*(m+x) = q := by
    nlinarith [congrArg (fun z : ℕ => z*(m+x)) sub,
      congrArg (fun z : ℕ => z*x) sub]
  have dv : m+x ∣ q := fac ▸ dvd_mul_left _ _
  have px : 0 < x := pow_pos hp.pos _
  have big := ((Nat.dvd_prime hq).mp dv).resolve_left (by omega)
  have one : m-x = 1 := by
    by_contra ne
    have lb : 2 ≤ m-x := by omega
    have := Nat.mul_le_mul_right (m+x) lb
    omega
  have mx : m = x+1 := by omega
  refine ⟨rfl,mx,by omega,?_⟩
  cases i with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    by_contra np
    let t := p^(2^k)
    have nt : ¬ 3 ∣ t := by
      intro d
      have := base_of_divisor (by decide : Nat.Prime 3) hp
        (show 3 ∣ p^(2^k) from d)
      omega
    have xt : x = t^2 := by
      simp only [x,t,pow_succ 2 k,pow_mul]
    have res := sq t nt
    rw [← xt] at res
    have dq : 3 ∣ q := by omega
    have z := (Nat.dvd_prime hq).mp dq
    have ht : 0 < t := pow_pos hp.pos _
    have ht2 : 1 < t := one_lt_pow₀ hp.one_lt (by positivity)
    nlinarith [show q = 3 by omega]

end MathResearch

namespace MathResearch

theorem s86 (t d p q i j : ℕ) (ht : 4 ≤ t) (he : 2 ∣ t)
    (hd : 2 ≤ d) (hp : p.Prime) (hq : q.Prime)
    (e : t^(2*d) = p^(2^i) + q^(2^j)) : i = 0 ∧ j = 0 := by
  have ht1 : t-1+1 = t := by omega
  have geom (k : ℕ) : ∃ b : ℕ, 1 < b ∧ t^(k+2) = (t-1)*b+1 := by
    induction k with
    | zero =>
      refine ⟨t+1, by omega, ?_⟩
      simp only [Nat.zero_add]
      nlinarith [congrArg (fun z : ℕ => z*(t+1)) ht1]
    | succ k ih =>
      obtain ⟨b,hb,h⟩ := ih
      refine ⟨b*t+1, by nlinarith, ?_⟩
      rw [show k+1+2 = (k+2)+1 by omega, pow_succ, h]
      nlinarith
  obtain ⟨b,hb,fac⟩ := geom (d-2)
  rw [Nat.sub_add_cancel hd] at fac
  have four : 4 ∣ t^d := by
    obtain ⟨w,hw⟩ := he
    refine ⟨w^2*t^(d-2), ?_⟩
    calc
      t^d = t^(2+(d-2)) := by congr 1 <;> omega
      _ = 4*(w^2*t^(d-2)) := by rw [pow_add,hw]; ring
  have pos : 0 < t^d := pow_pos (by omega) _
  have E : (t^d)^2 = p^(2^i) + q^(2^j) := by
    rwa [← pow_mul, Nat.mul_comm d 2]
  have exclude (r s u v : ℕ) (hr : r.Prime) (hs : s.Prime)
      (eqn : (t^d)^2 = r^(2^u) + s^(2^v)) : u = 0 := by
    cases u with
    | zero => rfl
    | succ k =>
      exfalso
      obtain ⟨_,hx,_,_⟩ := s85 (t^d) r s k v pos
        ((by decide : 2 ∣ 4).trans four) hr hs eqn
      cases k with
      | zero =>
        simp only [pow_zero,pow_one] at hx
        have eqr : r = (t-1)*b := by omega
        have dv : t-1 ∣ r := ⟨b,eqr⟩
        have same := ((Nat.dvd_prime hr).mp dv).resolve_left (by omega)
        have lb := Nat.mul_le_mul_left (t-1) (show 2 ≤ b by omega)
        omega
      | succ k =>
        let x := r^(2^k)
        have sq : t^d = x^2+1 := by
          simpa only [x,pow_succ 2 k,pow_mul] using hx
        have h : x^2 % 4 = 3 := by omega
        rw [Nat.pow_mod x] at h
        have bound := Nat.mod_lt x (by decide : 0 < 4)
        interval_cases (x%4) <;> norm_num at h
  exact ⟨exclude p q i j hp hq E,
    exclude q p j i hq hp (by simpa [Nat.add_comm] using E)⟩

end MathResearch

namespace MathResearch

theorem s88 (L : ℕ) :
    ∃ M : ℕ, 2 ∣ M ∧ 4 ≤ M ∧
      ∀ k : ℕ, k < L → ∀ p q i j : ℕ, p.Prime → q.Prime →
        (M + 2*k)^2 = p^(2^i) + q^(2^j) → i = 0 ∧ j = 0 := by
  let F := (4*L+3).factorial
  have pos : 0 < F := Nat.factorial_pos _
  refine ⟨2*F+2, ⟨F+1, by ring⟩, by omega, ?_⟩
  intro k hk p q i j hp hq e
  let m := 2*F+2+2*k
  change m^2 = _ at e
  have he : 2 ∣ m := ⟨F+1+k, by dsimp [m]; ring⟩
  have hm : 0 < m := by dsimp [m]; omega
  have dv : 4*k+3 ∣ F :=
    Nat.dvd_factorial (by omega) (by omega : 4*k+3 ≤ 4*L+3)
  have exclude (r s u v : ℕ) (hr : r.Prime) (hs : s.Prime)
      (eqn : m^2 = r^(2^u) + s^(2^v)) : u = 0 := by
    cases u with
    | zero => rfl
    | succ a =>
      obtain ⟨_,_,hy,_⟩ := s85 m r s a v hm he hr hs eqn
      have id : s = 4*F+(4*k+3) := by dsimp [m] at hy; omega
      have ds : 4*k+3 ∣ s := by
        rw [id]
        exact dvd_add (dvd_mul_of_dvd_right dv 4) (dvd_refl _)
      have h := (Nat.dvd_prime hs).mp ds
      omega
  exact ⟨exclude p q i j hp hq e,
    exclude q p j i hq hp (by simpa only [Nat.add_comm] using e)⟩

end MathResearch

namespace MathResearch

theorem s89 (m : ℕ) (hm : 4 < m) (he : 2 ∣ m) :
    (∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧
      m^2 = p^(2^(i+1)) + q^(2^j)) ↔
    (2*m-1).Prime ∧ ((3 ∣ m ∧ (m-1).Prime) ∨
      ∃ k : ℕ, m-1 = 3^(2^(k+1))) := by
  constructor
  · rintro ⟨p,q,i,j,hp,hq,e⟩
    obtain ⟨_,hx,hy,alt⟩ := s85 m p q i j (by omega) he hp hq e
    refine ⟨by rwa [show 2*m-1 = q by omega], ?_⟩
    cases i with
    | zero =>
      simp only [pow_zero,pow_one] at hx
      left
      refine ⟨?_, by rwa [show m-1 = p by omega]⟩
      have split : m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 := by omega
      rcases split with h|h|h
      · exact Nat.dvd_of_mod_eq_zero h
      · have d : 3 ∣ p := ⟨m/3, by omega⟩
        have := (Nat.dvd_prime hp).mp d
        omega
      · have d : 3 ∣ q := ⟨2*(m/3)+1, by omega⟩
        have := (Nat.dvd_prime hq).mp d
        omega
    | succ k =>
      have h : p = 3 := alt.resolve_left (by omega)
      subst p
      exact Or.inr ⟨k, by omega⟩
  · rintro ⟨hq,h⟩
    have build (p i : ℕ) (hp : p.Prime) (hi : m-1 = p^(2^i)) :
        m^2 = p^(2^(i+1)) + (2*m-1)^(2^0) := by
      rw [pow_succ 2 i,pow_mul,← hi]
      simp only [pow_zero,pow_one]
      have a : m-1+1 = m := by omega
      have b : 2*m-1+1 = 2*m := by omega
      nlinarith [congrArg (fun z : ℕ => z^2) a]
    rcases h with ⟨_,hp⟩|⟨k,hk⟩
    · exact ⟨m-1,2*m-1,0,0,hp,hq,build _ 0 hp (by simp)⟩
    · exact ⟨3,2*m-1,k+1,0,by decide,hq,build 3 (k+1) (by decide) hk⟩

end MathResearch

namespace MathResearch

theorem s90 (B : ℕ) : ∃ m : ℕ, 2 ∣ m ∧ 4 ≤ m ∧
    ∀ p q i j : ℕ, p.Prime → q.Prime → p ≤ q →
      m^2 = p^(2^i) + q^(2^j) →
      i = 0 ∧ j = 0 ∧ B < p ∧ p + 2*B < q := by
  let v := (B+2).factorial
  have hv : 0 < v := Nat.factorial_pos _
  let a := 2*v
  let m := 4*v^3
  let c := 8*v^6
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hm : 4 ≤ m := by
    have h := pow_pos hv 3
    dsimp [m]; omega
  have he : 2 ∣ m := ⟨2*v^3, by dsimp [m]; ring⟩
  have center : m^2 = c+c := by dsimp [m,c]; ring
  have hc : 2 < c := by
    have h := pow_pos hv 6
    dsimp [c]; omega
  have small (k : ℕ) (hk : 0 < k) (hb : k ≤ B) : k ∣ c := by
    have d : k ∣ v := Nat.dvd_factorial hk (by omega : k ≤ B+2)
    exact dvd_mul_of_dvd_right (d.trans (dvd_pow_self v (by decide : 6 ≠ 0))) 8
  have proper (r d : ℕ) (hr : r.Prime) (hd : d ∣ r)
      (h₁ : 1 < d) (h₂ : d < r) : False := by
    have h := (Nat.dvd_prime hr).mp hd
    omega
  refine ⟨m,he,hm,?_⟩
  intro p q i j hp hq hpq E
  have zeroIdx (r s u w : ℕ) (hr : r.Prime) (hs : s.Prime)
      (eqn : m^2 = r^(2^u) + s^(2^w)) : u = 0 := by
    cases u with
    | zero => rfl
    | succ u =>
      obtain ⟨_,_,hy,_⟩ := s85 m r s u w (by omega) he hr hs eqn
      have rel : 2*m = a^3 := by dsimp [m,a]; ring
      have hsub : a-1+1 = a := by omega
      have fac : s = (a-1)*(a^2+a+1) := by
        nlinarith [congrArg (fun z : ℕ => z*(a^2+a+1)) hsub]
      have dv : a^2+a+1 ∣ s := fac ▸ dvd_mul_left _ _
      have vbig : 2 ≤ v := by
        have d : 2 ∣ v := Nat.dvd_factorial (by decide) (by omega : 2 ≤ B+2)
        exact Nat.le_of_dvd hv d
      have abig : 4 ≤ a := by dsimp [a]; omega
      have lb := Nat.mul_le_mul_right (a^2+a+1) (show 2 ≤ a-1 by omega)
      exact (proper _ _ hs dv (by omega) (by omega)).elim
  have hi := zeroIdx p q i j hp hq E
  have hj := zeroIdx q p j i hq hp (by simpa only [Nat.add_comm] using E)
  subst i
  subst j
  simp only [pow_zero,pow_one] at E
  have neq : c ≠ q := by
    intro h
    have d : 2 ∣ c := ⟨4*v^6, by dsimp [c]; ring⟩
    exact proper q 2 hq (h ▸ d) (by decide) (by omega)
  refine ⟨rfl,rfl,?_,?_⟩
  · by_contra! h
    have d := small p hp.pos h
    have t := Nat.dvd_sub (dvd_add d d) (dvd_refl p)
    have dq : p ∣ q := by rwa [show c+c-p = q by omega] at t
    have h' := (Nat.dvd_prime hq).mp dq
    have := hp.one_lt
    omega
  · let k := q-c
    have hk : q = c+k := by dsimp [k]; omega
    by_contra! h
    have kb : k ≤ B := by omega
    by_cases one : k = 1
    · let x := 2*v^2
      have eq : q = (x+1)*(x^2+1-x) := by
        have hx : x ≤ x^2+1 := by nlinarith [Nat.zero_le ((x-1)^2)]
        have sub := Nat.sub_add_cancel hx
        have id : c = x^3 := by dsimp [c,x]; ring
        nlinarith [congrArg (fun z : ℕ => (x+1)*z) sub]
      have dx : x+1 ∣ q := ⟨_,eq⟩
      have xx : 2 ≤ x := by
        have hpos := pow_pos hv 2
        dsimp [x]; omega
      have id : c = x^3 := by dsimp [c,x]; ring
      exact proper _ _ hq dx (by omega)
        (by nlinarith [Nat.mul_le_mul_right (x^2) xx,
                       Nat.mul_le_mul_right x xx])
    · have dk := small k (by omega) kb
      exact proper q k hq (hk ▸ dvd_add dk (dvd_refl k)) (by omega) (by omega)

end MathResearch

namespace MathResearch

theorem s91 (t d : ℕ) (ht : 0 < t) (he : 2 ∣ t) (hd : 2 ≤ d) :
    (∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧
      t^(2*d) = p^(2^(i+1)) + q^(2^j)) ↔ t = 2 ∧ d = 2 := by
  constructor
  · rintro ⟨p,q,i,j,hp,hq,E⟩
    by_cases big : 4 ≤ t
    · have h := (s86 t d p q (i+1) j big he hd hp hq E).1
      omega
    have ht2 : t = 2 := by omega
    subst t
    refine ⟨rfl, ?_⟩
    by_contra ne
    let m := 2^d
    have hm8 : 8 ∣ m := by
      refine ⟨2^(d-3), ?_⟩
      change 2^d = 8 * 2^(d-3)
      calc
        2^d = 2^(3+(d-3)) := by congr 1 <;> omega
        _ = _ := by rw [pow_add]; norm_num
    have pos : 0 < m := by dsimp [m]; positivity
    have lb := Nat.le_of_dvd pos hm8
    have eqn : m^2 = p^(2^(i+1)) + q^(2^j) := by
      dsimp [m]
      rwa [← pow_mul, Nat.mul_comm d 2]
    have alt := ((s89 m (by omega) ((by decide : 2 ∣ 8).trans hm8)).1
      ⟨p,q,i,j,hp,hq,eqn⟩).2
    rcases alt with ⟨h,_⟩ | ⟨k,h⟩
    · have bad : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow
          (show 3 ∣ (2:ℕ)^d from h)
      omega
    · let x := 3^(2^k)
      have sq : m-1 = x^2 := by
        simpa only [x,pow_succ 2 k,pow_mul] using h
      have res : x^2 % 4 = 3 := by omega
      rw [Nat.pow_mod x] at res
      have bound := Nat.mod_lt x (by decide : 0 < 4)
      interval_cases (x%4) <;> norm_num at res
  · rintro ⟨rfl,rfl⟩
    exact ⟨3,7,0,0,by decide,by decide,by decide⟩

end MathResearch

namespace MathResearch

theorem s93 (k : ℕ) :
    (∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧
      120*k+16 = p^(2^(i+1)) + q^(2^j)) ↔ (120*k+7).Prime := by
  have sq8 (z : ℕ) : z^2 % 8 = 0 ∨ z^2 % 8 = 1 ∨ z^2 % 8 = 4 := by
    rw [Nat.pow_mod z]
    have h := Nat.mod_lt z (by decide : 0 < 8)
    interval_cases (z%8) <;> decide
  have three8 (a : ℕ) : 3^(2^(a+1)) % 8 = 1 := by
    induction a with
    | zero => decide
    | succ a ih =>
      rw [pow_succ 2 (a+1), pow_mul, Nat.pow_mod, ih] <;> decide
  have three5 (a : ℕ) : 3^(2^(a+2)) % 5 = 1 := by
    induction a with
    | zero => decide
    | succ a ih =>
      rw [show a+1+2 = (a+2)+1 by omega, pow_succ 2 (a+2),
        pow_mul, Nat.pow_mod, ih] <;> decide
  constructor
  · rintro ⟨p,q,i,j,hp,hq,E⟩
    let x := p^(2^i)
    have H : 120*k+16 = x^2 + q^(2^j) := by
      simpa only [x,pow_succ 2 i,pow_mul] using E
    have rx := sq8 x
    have pp : p = 3 := by
      by_contra ne
      have nx : ¬ 3 ∣ x := by
        intro d
        have := base_of_divisor Nat.prime_three hp
          (show 3 ∣ p^(2^i) from d)
        omega
      have r3 : x^2 % 3 = 1 := by
        rw [Nat.pow_mod x]
        have hx : x%3 = 1 ∨ x%3 = 2 := by omega
        rcases hx with h|h <;> rw [h] <;> decide
      have d : 3 ∣ q^(2^j) := by omega
      have qq := base_of_divisor Nat.prime_three hq d
      have hq3 : q = 3 := by omega
      subst q
      cases j with
      | zero =>
        simp only [pow_zero,pow_one] at H
        omega
      | succ j =>
        have := three8 j
        omega
    subst p
    have r8 := three8 i
    have comp : q^(2^j) % 8 = 7 := by omega
    cases j with
    | succ j =>
      rw [pow_succ 2 j,pow_mul] at comp
      have := sq8 (q^(2^j))
      omega
    | zero =>
      simp only [pow_zero,pow_one] at E comp
      cases i with
      | zero =>
        norm_num at E
        rwa [show 120*k+7 = q by omega]
      | succ i =>
        change 120*k+16 = 3^(2^(i+2)) + q at E
        have h := congrArg (fun z : ℕ => z % 5) E
        change (120*k+16)%5 = (3^(2^(i+2))+q)%5 at h
        rw [Nat.add_mod (3^(2^(i+2))) q, three5 i] at h
        have d : 5 ∣ q := by omega
        have := (Nat.dvd_prime hq).mp d
        omega
  · intro h
    refine ⟨3,120*k+7,0,0,by decide,h,?_⟩
    simp only [pow_zero,pow_one,zero_add]
    ring

end MathResearch

namespace MathResearch

theorem s95 (B L : ℕ) : ∃ D C : ℕ, 0 < D ∧
    ∀ t k p q i j : ℕ, 0 < t → k < L → p.Prime → q.Prime → p ≤ q →
      D*t+C+120*k = p^(2^i) + q^(2^j) →
      i = 0 ∧ j = 0 ∧ B < p ∧ p+2*B < q := by
  let N := 120*(B+1+L)+16+B
  let F := N.factorial
  have hF : 0 < F := Nat.factorial_pos _
  refine ⟨120*F, 120*(B+1)+16, by positivity, ?_⟩
  intro t k p q i j ht hk hp hq hpq E
  let A := F*t
  let c := 120*(B+1+k)+16
  have ha : 0 < A := Nat.mul_pos hF ht
  have bounds : B+10 < c ∧ c+B ≤ N := by dsimp [c,N]; omega
  have small (d : ℕ) (hd : 0 < d) (hb : d ≤ N) : d ∣ A :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial hd hb : d ∣ F) t
  have forbid (r d m : ℕ) (hr : r.Prime) (hm : 0 < m)
      (hd : 1 < d) (hb : d ≤ N) (eqn : r = m*A+d) : False := by
    have dv : d ∣ r := eqn ▸ dvd_add
      (dvd_mul_of_dvd_right (small d (by omega) hb) m) (dvd_refl d)
    have := (Nat.dvd_prime hr).mp dv
    have := Nat.mul_pos hm ha
    omega
  rw [Nat.mul_assoc] at E
  have H : 120*A+c = p^(2^i)+q^(2^j) := by
    change 120*A+120*(B+1)+16+120*k = _ at E
    dsimp [c]; omega
  have z (r s u v : ℕ) (hr : r.Prime) (hs : s.Prime)
      (e : 120*A+c = r^(2^u)+s^(2^v)) : u = 0 := by
    cases u with
    | zero => rfl
    | succ u =>
      have h := (s93 (A+B+1+k)).mp ⟨r,s,u,v,hr,hs,by
        dsimp [c] at e
        omega⟩
      exact (forbid _ (c-9) 120 h (by decide) (by dsimp [c]; omega)
        (by omega) (by dsimp [c]; omega)).elim
  have hi := z p q i j hp hq H
  have hj := z q p j i hq hp (by simpa only [Nat.add_comm] using H)
  subst i
  subst j
  simp only [pow_zero,pow_one] at H
  refine ⟨rfl,rfl,?_,?_⟩
  · by_contra! low
    exact forbid q (c-p) 120 hq (by decide) (by omega) (by omega) (by omega)
  · by_contra! near
    exact forbid q (q-60*A) 60 hq (by decide) (by omega) (by omega) (by omega)

end MathResearch

namespace MathResearch

theorem s101 (n : ℕ) (he : 2 ∣ n) :
    (∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ∃ x : ℕ, ∀ p ∈ S, ¬ p ∣ x ∧
        x^2 % p ≠ n % p ∧ x^4 % p ≠ n % p) ↔
    n % 3 ≠ 1 ∧ n % 5 ≠ 1 := by
  classical
  constructor
  · intro H
    obtain ⟨x,hx⟩ := H {3,5} (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide)
    obtain ⟨a,b,_⟩ := hx 3 (by simp)
    obtain ⟨c,_,d⟩ := hx 5 (by simp)
    constructor
    · intro h
      rw [Nat.pow_mod x,h] at b
      have z : x%3 ≠ 0 := fun e => a (Nat.dvd_of_mod_eq_zero e)
      have hb := Nat.mod_lt x (by decide : 0 < 3)
      interval_cases (x%3) <;> norm_num at *
    · intro h
      rw [Nat.pow_mod x,h] at d
      have z : x%5 ≠ 0 := fun e => c (Nat.dvd_of_mod_eq_zero e)
      have hb := Nat.mod_lt x (by decide : 0 < 5)
      interval_cases (x%5) <;> norm_num at *
  · rintro ⟨h3,h5⟩ S hS
    induction S using Finset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | @insert p S fresh ih =>
      have hp := hS p (Finset.mem_insert_self _ _)
      have hs : ∀ r ∈ S, Nat.Prime r := fun r hr =>
        hS r (Finset.mem_insert_of_mem hr)
      obtain ⟨y,hy⟩ := ih hs
      have avoid (T : Finset ℕ) (ht : ∀ r ∈ T, ¬ p ∣ r) :
          ¬ p ∣ ∏ r ∈ T, r := by
        induction T using Finset.induction_on with
        | empty => simpa using hp.not_dvd_one
        | @insert r T hr ihT =>
          rw [Finset.prod_insert hr]
          intro e
          rcases hp.dvd_mul.mp e with e | e
          · exact ht r (by simp) e
          · exact ihT (fun s h => ht s (Finset.mem_insert_of_mem h)) e
      let M := ∏ r ∈ S, r
      have cop : p.Coprime M := by
        apply hp.coprime_iff_not_dvd.mpr
        apply avoid S
        intro r hr e
        have h := (Nat.dvd_prime (hs r hr)).mp e
        have := hp.one_lt
        exact fresh ((show p = r by omega) ▸ hr)
      have loc : ∃ a : ℕ, ¬ p ∣ a ∧
          a^2 % p ≠ n % p ∧ a^4 % p ≠ n % p := by
        have lb := hp.two_le
        by_cases h : n % p = 1
        · have p2 : p ≠ 2 := by rintro rfl; omega
          have p3 : p ≠ 3 := by rintro rfl; contradiction
          have p5 : p ≠ 5 := by rintro rfl; contradiction
          refine ⟨2,fun e => p2 (by
            have := Nat.le_of_dvd (by decide : 0 < 2) e
            omega), ?_, ?_⟩
          · by_cases big : 4 < p
            · rw [show (2:ℕ)^2 = 4 by decide,Nat.mod_eq_of_lt big,h]
              decide
            · interval_cases p <;> norm_num at *
          · by_cases big : 16 < p
            · rw [show (2:ℕ)^4 = 16 by decide,Nat.mod_eq_of_lt big,h]
              decide
            · rw [h]
              interval_cases p <;> norm_num at *
        · have ne : 1 % p ≠ n % p := by
            rwa [Nat.mod_eq_of_lt hp.one_lt,ne_comm]
          exact ⟨1,hp.not_dvd_one,by simpa using ne,by simpa using ne⟩
      obtain ⟨a,ha⟩ := loc
      obtain ⟨x,hx,hm⟩ := Nat.chineseRemainder cop a y
      have transfer (r b : ℕ) (e : x ≡ b [MOD r])
          (g : ¬ r ∣ b ∧ b^2 % r ≠ n % r ∧ b^4 % r ≠ n % r) :
          ¬ r ∣ x ∧ x^2 % r ≠ n % r ∧ x^4 % r ≠ n % r := by
        have eq : x % r = b % r := e
        have s : x^2 % r = b^2 % r := e.pow 2
        have f : x^4 % r = b^4 % r := e.pow 4
        rw [s,f]
        exact ⟨fun d => g.1 (Nat.dvd_of_mod_eq_zero
          (eq.symm.trans (Nat.mod_eq_zero_of_dvd d))),g.2⟩
      refine ⟨x,?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact transfer _ _ hx ha
      · have d : r ∣ M := Finset.dvd_prod_of_mem (fun z : ℕ => z) hr
        exact transfer _ _ (hm.of_dvd d) (hy r hr)

end MathResearch

namespace MathResearch

theorem s103 (k n p q i j : ℕ) (hr : (4*k+3).Prime)
    (hd : 4*k+3 ∣ n) (hp : p.Prime) (hq : q.Prime)
    (E : n = p^(2^(i+1)) + q^(2^(j+1))) :
    p = 4*k+3 ∧ q = 4*k+3 := by
  let r := 4*k+3
  haveI : Fact (Nat.Prime r) := ⟨hr⟩
  let x := p^(2^i)
  let y := q^(2^j)
  have H : n = x^2+y^2 := by
    simpa only [x,y,pow_succ 2 i,pow_succ 2 j,pow_mul] using E
  have hn : (n : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff n r).2 hd
  rw [H] at hn
  push_cast at hn
  have hz : (x : ZMod r)^2 = -(y : ZMod r)^2 := by
    linear_combination hn
  have flt (z : ZMod r) (h : z ≠ 0) : z^(r-1) = 1 := by
    first
    | exact ZMod.pow_card_sub_one_eq_one h
    | simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one z h
    | exact?
  have zeroX : (x : ZMod r) = 0 := by
    by_contra hx
    have hy : (y : ZMod r) ≠ 0 := by
      intro h
      simp [h,hx] at hn
    have T := congrArg (fun a : ZMod r => a^(2*k+1)) hz
    change ((x : ZMod r)^2)^(2*k+1) =
      (-((y : ZMod r)^2))^(2*k+1) at T
    have oddExp : Odd (2*k+1) := ⟨k,by omega⟩
    rw [oddExp.neg_pow, ← pow_mul, ← pow_mul,
      show 2*(2*k+1) = r-1 by dsimp [r]; omega,
      flt _ hx, flt _ hy] at T
    have two : (2 : ZMod r) = 0 := by linear_combination T
    have d : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).1 two
    have small := Nat.le_of_dvd (by decide : 0 < 2) d
    dsimp [r] at small
    omega
  have zeroY : (y : ZMod r) = 0 := by
    simpa [zeroX] using hn
  have dp := hr.dvd_of_dvd_pow
    (show r ∣ p^(2^i) from (ZMod.natCast_eq_zero_iff x r).1 zeroX)
  have dq := hr.dvd_of_dvd_pow
    (show r ∣ q^(2^j) from (ZMod.natCast_eq_zero_iff y r).1 zeroY)
  exact ⟨(((Nat.dvd_prime hp).mp dp).resolve_left hr.ne_one).symm,
    (((Nat.dvd_prime hq).mp dq).resolve_left hr.ne_one).symm⟩

end MathResearch

namespace MathResearch

theorem s104 (r d k n p q i j : ℕ) (hr : r.Prime) (hodd : 2 < r)
    (hord : r-1 = 2^d * (2*k+1)) (hd : r ∣ n)
    (hp : p.Prime) (hq : q.Prime)
    (E : n = p^(2^i) + q^(2^j)) :
    i < d ∨ j < d ∨ (p = r ∧ q = r) := by
  by_cases hi : i < d
  · exact Or.inl hi
  by_cases hj : j < d
  · exact Or.inr (Or.inl hj)
  refine Or.inr (Or.inr ?_)
  let x := p^(2^(i-d))
  let y := q^(2^(j-d))
  have split (a b : ℕ) (hb : d ≤ b) :
      a^(2^b) = (a^(2^(b-d)))^(2^d) := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hb]
  have H : n = x^(2^d) + y^(2^d) := by
    rw [E, split p i (by omega), split q j (by omega)]
  haveI : Fact (Nat.Prime r) := ⟨hr⟩
  have hn := (ZMod.natCast_eq_zero_iff n r).2 hd
  rw [H] at hn
  push_cast at hn
  have hz : (x : ZMod r)^(2^d) = -(y : ZMod r)^(2^d) := by
    linear_combination hn
  have flt (z : ZMod r) (h : z ≠ 0) : z^(r-1) = 1 := by
    first
    | exact ZMod.pow_card_sub_one_eq_one h
    | simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one z h
  have zx : (x : ZMod r) = 0 := by
    by_contra hx
    have hy : (y : ZMod r) ≠ 0 := by
      intro h
      simpa [h, hx] using hn
    have T := congrArg (fun z : ZMod r => z^(2*k+1)) hz
    change ((x : ZMod r)^(2^d))^(2*k+1) =
      (-((y : ZMod r)^(2^d)))^(2*k+1) at T
    have hu : Odd (2*k+1) := ⟨k,by omega⟩
    rw [hu.neg_pow, ← pow_mul, ← pow_mul, ← hord,
      flt _ hx, flt _ hy] at T
    have two : (2 : ZMod r) = 0 := by linear_combination T
    have bad := Nat.le_of_dvd (by decide : 0 < 2)
      ((ZMod.natCast_eq_zero_iff 2 r).1 two)
    omega
  have zy : (y : ZMod r) = 0 := by simpa [zx] using hn
  have dp := hr.dvd_of_dvd_pow
    (show r ∣ p^(2^(i-d)) from (ZMod.natCast_eq_zero_iff x r).1 zx)
  have dq := hr.dvd_of_dvd_pow
    (show r ∣ q^(2^(j-d)) from (ZMod.natCast_eq_zero_iff y r).1 zy)
  exact ⟨(((Nat.dvd_prime hp).mp dp).resolve_left hr.ne_one).symm,
    (((Nat.dvd_prime hq).mp dq).resolve_left hr.ne_one).symm⟩

end MathResearch

namespace MathResearch

theorem s107 (n : ℕ) (h15 : n % 15 = 1) (h8 : n % 8 ≠ 2) :
    (∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧
      n = p^(2^(i+1)) + q^(2^j)) ↔
    ∃ q : ℕ, q.Prime ∧ n = 9+q := by
  have sq5 (p i : ℕ) :
      p^(2^(i+1)) % 5 = 0 ∨ p^(2^(i+1)) % 5 = 1 ∨
      p^(2^(i+1)) % 5 = 4 := by
    rw [pow_succ 2 i,pow_mul,Nat.pow_mod (p^(2^i))]
    have h := Nat.mod_lt (p^(2^i)) (by decide : 0 < 5)
    interval_cases (p^(2^i)%5) <;> decide
  have high (a : ℕ) : 3^(2^(a+2)) % 5 = 1 := by
    induction a with
    | zero => decide
    | succ a ih =>
      rw [show a+1+2 = (a+2)+1 by omega, pow_succ 2 (a+2),
        pow_mul,Nat.pow_mod,ih] <;> decide
  have mod8 (p : ℕ) (h : p^2 % 8 = 1) (i : ℕ) :
      p^(2^(i+1)) % 8 = 1 := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [pow_succ 2 (i+1),pow_mul,Nat.pow_mod,ih] <;> decide
  constructor
  · rintro ⟨p,q,i,j,hp,hq,E⟩
    have classify (s u v : ℕ) (hs : s.Prime) (pos : 0 < u ∨ 0 < v)
        (H : n = 3^(2^u) + s^(2^v)) :
        ∃ q : ℕ, q.Prime ∧ n = 9+q := by
      cases u with
      | zero =>
        norm_num at H
        cases v with
        | zero => omega
        | succ v => have := sq5 s v; omega
      | succ u =>
        cases u with
        | zero =>
          norm_num at H
          cases v with
          | zero => exact ⟨s,hs,by simpa using H⟩
          | succ v => have := sq5 s v; omega
        | succ a =>
          change n = 3^(2^(a+2)) + s^(2^v) at H
          have := high a
          have dv : 5 ∣ s^(2^v) := by omega
          have eq := base_of_divisor (by decide : Nat.Prime 5) hs dv
          have es : s = 5 := by omega
          subst s
          cases v with
          | zero =>
            simp only [pow_zero,pow_one] at H
            have d := dvd_pow_self 3 (show (2:ℕ)^(a+2) ≠ 0 by positivity)
            omega
          | succ v =>
            have r := mod8 3 (by decide) (a+1)
            have t := mod8 5 (by decide) v
            change 3^(2^(a+2)) % 8 = 1 at r
            omega
    by_cases h : p = 3
    · subst p
      exact classify q _ _ hq (Or.inl (by omega)) E
    · let x := p^(2^i)
      have nd : ¬ 3 ∣ x := by
        intro d
        have := base_of_divisor Nat.prime_three hp
          (show 3 ∣ p^(2^i) from d)
        omega
      have sq : x^2 % 3 = 1 := by
        rw [Nat.pow_mod x]
        have hh : x%3 = 1 ∨ x%3 = 2 := by omega
        rcases hh with hh|hh <;> rw [hh] <;> decide
      have H : n = x^2 + q^(2^j) := by
        simpa only [x,pow_succ 2 i,pow_mul] using E
      have dv : 3 ∣ q^(2^j) := by omega
      have := base_of_divisor Nat.prime_three hq dv
      have eq : q = 3 := by omega
      subst q
      exact classify p j (i+1) hp (Or.inr (by omega))
        (E.trans (Nat.add_comm _ _))
  · rintro ⟨q,hq,H⟩
    exact ⟨3,q,0,0,by decide,hq,by simpa using H⟩

end MathResearch

namespace MathResearch

theorem s108 (r c t d k p q i j : ℕ) (hr : r.Prime) (ho : 2 < r)
    (hc : c < r) (ht : 0 < t) (ord : r-1 = 2^d*(2*k+1))
    (hp : p.Prime) (hq : q.Prime) (hi : d ≤ i) (hj : d ≤ j)
    (E : c*r^t = p^(2^i)+q^(2^j)) :
    p = r ∧ q = r ∧ c = 2 ∧ 2^i = t ∧ 2^j = t := by
  have dv : r ∣ c*r^t :=
    dvd_mul_of_dvd_right (dvd_pow_self r (by omega : t ≠ 0)) c
  obtain ⟨ep,eq⟩ := ((s104 r d k _ p q i j hr ho ord dv hp hq E
    ).resolve_left (by omega)).resolve_left (by omega)
  subst p
  subst q
  have digits (v a b : ℕ) (H : c*r^v = r^a+r^b) :
      c = 2 ∧ a = v ∧ b = v := by
    induction v generalizing a b with
    | zero =>
      simp only [pow_zero,mul_one] at H
      have bound (z : ℕ) : r ≤ r^(z+1) := by
        rw [pow_succ]
        have pos := pow_pos hr.pos z
        nlinarith [Nat.mul_le_mul_right r (show 1 ≤ r^z by omega)]
      cases a <;> cases b
      · simpa using H
      all_goals first
        | rename_i z; have := bound z; omega
        | rename_i z w; have := bound z; omega
    | succ v ih =>
      rw [pow_succ, ← Nat.mul_assoc] at H
      have hmod := congrArg (fun x : ℕ => x % r) H
      change (c*r^v*r)%r = (r^a+r^b)%r at hmod
      have h1 : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : 2 % r = 2 := Nat.mod_eq_of_lt ho
      cases a <;> cases b
      · simp [h2] at hmod
      · simp [pow_succ,Nat.add_mod,h1] at hmod
      · simp [pow_succ,Nat.add_mod,h1] at hmod
      · rename_i a b
        rw [pow_succ r a,pow_succ r b, ← Nat.add_mul] at H
        have H' : c*r^v = r^a+r^b := by
          by_contra ne
          rcases lt_or_gt_of_ne ne with h|h <;>
            have := Nat.mul_lt_mul_of_pos_right h hr.pos <;> omega
        obtain ⟨h,ha,hb⟩ := ih a b H'
        exact ⟨h,by omega,by omega⟩
  exact ⟨rfl,rfl,digits t _ _ E⟩

end MathResearch

namespace MathResearch

theorem s110 (n p q i j : ℕ) (hp : p.Prime) (hq : q.Prime)
    (E : n = p^(2^i) + q^(2^j)) :
    ∀ r : ℕ, r.Prime → n ≡ 1 [MOD r] → r-1 ∣ 2^i →
      r = p ∨ r = q := by
  intro r hr hn he
  by_cases eq : r = p
  · exact Or.inl eq
  right
  haveI : Fact r.Prime := ⟨hr⟩
  have nz : (p : ZMod r) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff p r).1 h
    exact eq (((Nat.dvd_prime hp).mp d).resolve_left hr.ne_one)
  have firstTerm : (p : ZMod r)^(2^i) = 1 := by
    obtain ⟨k,hk⟩ := he
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]
  have H : (n : ZMod r) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff n 1 r).2 hn
  rw [E] at H
  push_cast at H
  rw [firstTerm] at H
  have zeroTerm : (q : ZMod r)^(2^j) = 0 := by
    linear_combination H
  have d : r ∣ q^(2^j) := (ZMod.natCast_eq_zero_iff _ _).1
    (by exact_mod_cast zeroTerm : ((q^(2^j) : ℕ) : ZMod r) = 0)
  exact ((Nat.dvd_prime hq).mp (hr.dvd_of_dvd_pow d)).resolve_left hr.ne_one

end MathResearch

namespace MathResearch

theorem s111 (n : ℕ) (hn : n % 15 = 1) :
    (∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧
      n = p^(2^(i+1)) + q^(2^j)) ↔
    (∃ q : ℕ, q.Prime ∧ n = 9+q) ∨
    (∃ a b : ℕ, n = 3^(2^(a+2)) + 5^(2^(b+1))) := by
  have sq5 (s v : ℕ) :
      s^(2^(v+1)) % 5 = 0 ∨ s^(2^(v+1)) % 5 = 1 ∨
      s^(2^(v+1)) % 5 = 4 := by
    rw [pow_succ 2 v, pow_mul, Nat.pow_mod (s^(2^v))]
    have := Nat.mod_lt (s^(2^v)) (by decide : 0 < 5)
    interval_cases (s^(2^v)%5) <;> decide
  have high (a : ℕ) : 3^(2^(a+2)) % 5 = 1 := by
    induction a with
    | zero => decide
    | succ a ih =>
      rw [show a+1+2 = (a+2)+1 by omega, pow_succ 2 (a+2),
        pow_mul, Nat.pow_mod, ih] <;> decide
  constructor
  · rintro ⟨p,q,i,j,hp,hq,E⟩
    have classify (s u v : ℕ) (hs : s.Prime) (pos : 0 < u ∨ 0 < v)
        (H : n = 3^(2^u) + s^(2^v)) :
        (∃ r : ℕ, r.Prime ∧ n = 9+r) ∨
        (∃ a b : ℕ, n = 3^(2^(a+2)) + 5^(2^(b+1))) := by
      cases u with
      | zero =>
        norm_num at H
        cases v with
        | zero => omega
        | succ v => have := sq5 s v; omega
      | succ u =>
        cases u with
        | zero =>
          norm_num at H
          cases v with
          | zero => exact Or.inl ⟨s,hs,by simpa using H⟩
          | succ v => have := sq5 s v; omega
        | succ a =>
          change n = 3^(2^(a+2)) + s^(2^v) at H
          have := high a
          have dv : 5 ∣ s^(2^v) := by omega
          have eq := base_of_divisor (by decide : Nat.Prime 5) hs dv
          have es : s = 5 := by omega
          subst s
          cases v with
          | zero =>
            simp only [pow_zero,pow_one] at H
            have := dvd_pow_self 3 (show (2:ℕ)^(a+2) ≠ 0 by positivity)
            omega
          | succ v => exact Or.inr ⟨a,v,H⟩
    by_cases h : p = 3
    · subst p
      exact classify q _ _ hq (Or.inl (by omega)) E
    · let x := p^(2^i)
      have nd : ¬ 3 ∣ x := by
        intro d
        have := base_of_divisor Nat.prime_three hp
          (show 3 ∣ p^(2^i) from d)
        omega
      have sq : x^2 % 3 = 1 := by
        rw [Nat.pow_mod x]
        have hh : x%3 = 1 ∨ x%3 = 2 := by omega
        rcases hh with hh|hh <;> rw [hh] <;> decide
      have H : n = x^2 + q^(2^j) := by
        simpa only [x,pow_succ 2 i,pow_mul] using E
      have dv : 3 ∣ q^(2^j) := by omega
      have := base_of_divisor Nat.prime_three hq dv
      have eq : q = 3 := by omega
      subst q
      exact classify p j (i+1) hp (Or.inr (by omega))
        (E.trans (Nat.add_comm _ _))
  · rintro (⟨q,hq,H⟩ | ⟨a,b,H⟩)
    · exact ⟨3,q,0,0,by decide,hq,by simpa using H⟩
    · exact ⟨3,5,a+1,b+1,by decide,by decide,H⟩

end MathResearch

namespace MathResearch

theorem s112 (m : ℕ) (hm : 4 ≤ m) (he : Even m) (ht : ¬ 3 ∣ m) :
    (∃ p q i j : ℕ, p.Prime ∧ q.Prime ∧
      m^2 = p^(2^(i+1)) + q^(2^j)) ↔
    (∃ i : ℕ, m = 3^(2^i) + 1) ∧ (2*m-1).Prime := by
  have h3 : m^2 ≡ 1 [MOD 3] := by
    change m^2 % 3 = 1
    rw [Nat.pow_mod m]
    have h : m%3 = 1 ∨ m%3 = 2 := by omega
    rcases h with h|h <;> rw [h] <;> decide
  obtain ⟨k,hk⟩ := he
  have h4 : m^2 % 4 = 0 := by
    have eq : m^2 = 4*k^2 := by rw [hk]; ring
    simp [eq]
  have squares (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
    rw [Nat.pow_mod x]
    have := Nat.mod_lt x (by decide : 0 < 4)
    interval_cases (x%4) <;> decide
  have odd3 (a : ℕ) : 3^(2^(a+1)) % 4 = 1 := by
    induction a with
    | zero => decide
    | succ a ih =>
      rw [pow_succ 2 (a+1),pow_mul,Nat.pow_mod,ih] <;> decide
  constructor
  · rintro ⟨p,q,i,j,hp,hq,E⟩
    have hd : 3-1 ∣ 2^(i+1) := by
      rw [pow_succ]
      exact dvd_mul_left _ _
    have base := s110 _ _ _ _ _ hp hq E 3 Nat.prime_three h3 hd
    let x := p^(2^i)
    have H : m^2 = x^2 + q^(2^j) := by
      simpa only [x,pow_succ 2 i,pow_mul] using E
    cases j with
    | succ j =>
      have sq := squares (q^(2^j))
      rw [← pow_mul, ← pow_succ] at sq
      rcases base with b|b
      · subst p
        have := odd3 i
        omega
      · subst q
        have := odd3 j
        have := squares x
        omega
    | zero =>
      simp only [pow_zero,pow_one] at H
      have pos := hq.pos
      have lt : x < m := by
        by_contra! bad
        have := Nat.mul_le_mul bad bad
        nlinarith
      have sub : m-x+x = m := by omega
      have fac : (m-x)*(m+x) = q := by
        nlinarith [congrArg (fun z : ℕ => z*(m+x)) sub]
      have d : m+x ∣ q := ⟨m-x,by rw [← fac,Nat.mul_comm]⟩
      have eq := ((Nat.dvd_prime hq).mp d).resolve_left (by omega)
      have one : m-x = 1 := by
        by_contra! ne
        have big : 2 ≤ m-x := by omega
        have := Nat.mul_le_mul_right (m+x) big
        omega
      have bp : 3 = p := base.resolve_right (by omega)
      subst p
      exact ⟨⟨i,show m = x+1 by omega⟩, (show 2*m-1 = q by omega) ▸ hq⟩
  · rintro ⟨⟨i,hi⟩,hq⟩
    refine ⟨3,2*m-1,i,0,Nat.prime_three,hq,?_⟩
    simp only [pow_zero,pow_one,pow_succ 2 i,pow_mul]
    have h : 2*m-1+1 = 2*m := by omega
    nlinarith [congrArg (fun z : ℕ => z^2) hi]

end MathResearch

namespace MathResearch

private theorem squareHigher116 (m p q i j : ℕ) (hm : 2 ≤ m) (he : Even m)
    (hp : p.Prime) (hq : q.Prime)
    (E : m^2 = p^(2^(i+1)) + q^(2^j)) :
    j = 0 ∧ m = p^(2^i) + 1 ∧ q+1 = 2*m := by
  let x := p^(2^i)
  have form : p^(2^(i+1)) = x^2 := by
    rw [pow_succ 2 i,pow_mul]
  rw [form] at E
  cases j with
  | succ j =>
    let y := q^(2^j)
    have H : m^2 = x^2 + y^2 := by
      simpa only [y,pow_succ 2 j,pow_mul] using E
    obtain ⟨k,hk⟩ := he
    have hm4 : m^2 % 4 = 0 := by
      have eq : m^2 = 4*k^2 := by rw [hk]; ring
      simp [eq]
    have sq4 (z : ℕ) : z^2 % 4 = 0 ∨ z^2 % 4 = 1 := by
      rw [Nat.pow_mod z]
      have := Nat.mod_lt z (by decide : 0 < 4)
      interval_cases (z%4) <;> decide
    have sx := sq4 x
    have sy := sq4 y
    have dx : 2 ∣ x^2 := by omega
    have dy : 2 ∣ y^2 := by omega
    have force (r a : ℕ) (hr : r.Prime) (d : 2 ∣ (r^(2^a))^2) :
        2 = r := by
      have dr := Nat.prime_two.dvd_of_dvd_pow
        (Nat.prime_two.dvd_of_dvd_pow d)
      exact ((Nat.dvd_prime hr).mp dr).resolve_left (by decide)
    have bp := force p i hp dx
    have bq := force q j hq dy
    have one (a : ℕ) : (2^(2^a))^2 % 3 = 1 := by
      induction a with
      | zero => decide
      | succ a ih =>
        rw [pow_succ 2 a,pow_mul,Nat.pow_mod,ih] <;> decide
    have sx3 : x^2 % 3 = 1 := by simpa only [x,← bp] using one i
    have sy3 : y^2 % 3 = 1 := by simpa only [y,← bq] using one j
    have sm : m^2 % 3 ≠ 2 := by
      rw [Nat.pow_mod m]
      have := Nat.mod_lt m (by decide : 0 < 3)
      interval_cases (m%3) <;> decide
    omega
  | zero =>
    simp only [pow_zero,pow_one] at E
    have pos := hq.pos
    have lt : x < m := by
      by_contra! bad
      have := Nat.mul_le_mul bad bad
      nlinarith
    have sub : m-x+x = m := by omega
    have fac : (m-x)*(m+x) = q := by
      nlinarith [congrArg (fun z : ℕ => z*(m+x)) sub]
    have d : m+x ∣ q := ⟨m-x,by rw [← fac,Nat.mul_comm]⟩
    have eq := ((Nat.dvd_prime hq).mp d).resolve_left (by omega)
    have one : m-x = 1 := by
      by_contra! ne
      have big : 2 ≤ m-x := by omega
      have := Nat.mul_le_mul_right (m+x) big
      omega
    exact ⟨rfl,show m = x+1 by omega,by omega⟩

open OMA.S_oeis_a241927 in
theorem s116 (m : ℕ) (hm : 2 ≤ m) (he : Even m) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ m^2 = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m^2 = p+q) ∨
      (IsFermiDiracPrime (m-1) ∧ (2*m-1).Prime) := by
  have ordinary (p : ℕ) (hp : p.Prime) : IsFermiDiracPrime p :=
    ⟨p,0,hp,by simp⟩
  constructor
  · rintro ⟨a,b,⟨p,i,hp,rfl⟩,⟨q,j,hq,rfl⟩,E⟩
    have higher (r s u v : ℕ) (hr : r.Prime) (hs : s.Prime)
        (H : m^2 = r^(2^(u+1)) + s^(2^v)) :
        IsFermiDiracPrime (m-1) ∧ (2*m-1).Prime := by
      obtain ⟨_,hx,hy⟩ := squareHigher116 m r s u v hm he hr hs H
      exact ⟨⟨r,u,hr,by omega⟩,(show 2*m-1 = s by omega) ▸ hs⟩
    cases i with
    | succ i => exact Or.inr (higher p q i j hp hq E)
    | zero =>
      cases j with
      | zero => exact Or.inl ⟨p,q,hp,hq,by simpa using E⟩
      | succ j => exact Or.inr (higher q p j 0 hq hp (E.trans (Nat.add_comm _ _)))
  · rintro (⟨p,q,hp,hq,E⟩ | ⟨⟨p,i,hp,hx⟩,hq⟩)
    · exact ⟨p,q,ordinary p hp,ordinary q hq,E⟩
    · refine ⟨(m-1)^2,2*m-1,⟨p,i+1,hp,?_⟩,ordinary _ hq,?_⟩
      · rw [hx,pow_succ 2 i,pow_mul]
      · have h : m-1+1 = m := by omega
        have h' : 2*m-1+1 = 2*m := by omega
        nlinarith [congrArg (fun z : ℕ => z^2) h]

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s118 (B : ℕ) :
    let t := (B+2) * (B+1).factorial
    let m := 2*t^2
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ m^2 = a+b) ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ B < q ∧ m^2 = p+q := by
  intro t m
  have ht : B+2 ≤ t := by
    have h := Nat.mul_le_mul_left (B+2)
      (show 1 ≤ (B+1).factorial from Nat.factorial_pos _)
    simpa [t] using h
  have ht2 : t ≤ t^2 := by
    nlinarith [Nat.mul_le_mul_left t (show 1 ≤ t by omega)]
  have hm : 2 ≤ m := by dsimp [m]; omega
  have big : 2*B < m^2 := by
    have h := Nat.mul_le_mul_left m (show 2 ≤ m from hm)
    dsimp [m] at *
    nlinarith
  have em : Even m := ⟨t^2,by dsimp [m]; ring⟩
  rw [s116 m hm em]
  have comp : ¬ (2*m-1).Prime := by
    intro h
    have e : 2*t-1+1 = 2*t := by omega
    have f : 2*m-1+1 = 2*m := by omega
    have fac : 2*m-1 = (2*t-1)*(2*t+1) := by
      dsimp [m] at f
      nlinarith [congrArg (fun z : ℕ => z*(2*t+1)) e]
    have d : 2*t+1 ∣ 2*m-1 := ⟨2*t-1,by rw [fac,Nat.mul_comm]⟩
    rcases (Nat.dvd_prime h).mp d with z|z
    · omega
    · dsimp [m] at z
      omega
  have large (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
      (E : m^2 = p+q) : B < p := by
    by_contra! small
    have df := Nat.dvd_factorial hp.pos (show p ≤ B+1 by omega)
    have dt : p ∣ t := dvd_mul_of_dvd_right df _
    have dm : p ∣ m := dvd_mul_of_dvd_right
      (show p ∣ t^2 by rw [pow_two]; exact dvd_mul_of_dvd_left dt _) _
    have dn : p ∣ p+q := by
      rw [← E,pow_two]
      exact dvd_mul_of_dvd_left dm _
    have dq : p ∣ q := Nat.dvd_of_mod_eq_zero (by
      simpa [Nat.add_mod] using Nat.mod_eq_zero_of_dvd dn)
    have eq := ((Nat.dvd_prime hq).mp dq).resolve_left hp.ne_one
    omega
  constructor
  · rintro (⟨p,q,hp,hq,E⟩ | ⟨_,h⟩)
    · exact ⟨p,q,hp,hq,large p q hp hq E,
        large q p hq hp (E.trans (Nat.add_comm _ _)),E⟩
    · exact (comp h).elim
  · rintro ⟨p,q,hp,hq,_,_,E⟩
    exact Or.inl ⟨p,q,hp,hq,E⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s119 (t k : ℕ) (he : Even t) (hm : 4 < t^(k+2)) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
      (t^(k+2))^2 = a+b) ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (t^(k+2))^2 = p+q := by
  let m := t^(k+2)
  change 4 < m at hm
  obtain ⟨u,hu⟩ := he
  have ht : 2 ≤ t := by
    by_contra! h
    have z : t = 0 := by omega
    simp [m,z] at hm
  have form : m = 4*(t^k*u^2) := by
    dsimp [m]
    rw [pow_add,hu]
    ring
  have em : Even m := ⟨2*(t^k*u^2),by omega⟩
  rw [s116 m (by omega) em]
  refine ⟨?_, Or.inl⟩
  rintro (gold | ⟨⟨p,i,hp,H⟩,hq⟩)
  · exact gold
  exfalso
  have hprime : (m-1).Prime := by
    cases i with
    | zero =>
      have e : m-1 = p := by simpa using H
      exact e.symm ▸ hp
    | succ i =>
      rw [pow_succ 2 i,pow_mul] at H
      have sq (x : ℕ) : x^2 % 4 ≠ 3 := by
        rw [Nat.pow_mod x]
        have := Nat.mod_lt x (by decide : 0 < 4)
        interval_cases (x%4) <;> decide
      have := sq (p^(2^i))
      omega
  have geom (j : ℕ) : ∃ c : ℕ, t^j = (t-1)*c+1 := by
    induction j with
    | zero => exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c*t+1,?_⟩
      rw [pow_succ,hc]
      have h : t-1+1 = t := by omega
      nlinarith
  obtain ⟨c,hc⟩ := geom (k+2)
  change m = (t-1)*c+1 at hc
  have d : t-1 ∣ m-1 := ⟨c,by omega⟩
  have big : t < m := by
    have pos : 1 ≤ t^k := pow_pos (by omega : 0 < t) k
    dsimp [m]
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_right (t^2) pos,
      Nat.mul_le_mul_right t ht]
  have two : t = 2 := by
    rcases (Nat.dvd_prime hprime).mp d with h|h <;> omega
  have nd : ¬ 3 ∣ m := by
    intro h
    have bad := Nat.prime_three.dvd_of_dvd_pow
      (show 3 ∣ t^(k+2) from h)
    omega
  have avoid (x : ℕ) (hx : x.Prime) (hb : 3 < x) : ¬ 3 ∣ x := by
    intro h
    rcases (Nat.dvd_prime hx).mp h with h|h <;> omega
  have split : m%3 = 1 ∨ m%3 = 2 := by omega
  have div := Nat.mod_add_div m 3
  rcases split with h|h
  · apply avoid _ hprime (by omega)
    exact ⟨m/3,by omega⟩
  · apply avoid _ hq (by omega)
    exact ⟨2*(m/3)+1,by omega⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s121 (n : ℕ) (h : n % 15 = 1) (t : n % 17 = 4) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∨
      (∃ q : ℕ, q.Prime ∧ n = 9+q) ∨ n = 106 := by
  have stable (r k : ℕ) (hk : r^(2^k) % 17 = 1) (v : ℕ) :
      r^(2^(v+k)) % 17 = 1 := by
    induction v with
    | zero => simpa using hk
    | succ v ih =>
      rw [show v+1+k = (v+k)+1 by omega, pow_succ 2 (v+k),
        pow_mul, Nat.pow_mod, ih] <;> decide
  have small (a b : ℕ) (E : n = 3^(2^(a+2)) + 5^(2^(b+1))) :
      n = 106 := by
    have R : (3^(2^(a+2)) % 17 + 5^(2^(b+1)) % 17) % 17 = 4 := by
      simpa only [← Nat.add_mod, ← E] using t
    cases a with
    | zero =>
      cases b with
      | zero => simpa using E
      | succ b =>
        cases b with
        | zero => norm_num at R
        | succ b =>
          cases b with
          | zero => norm_num at R
          | succ b =>
            rw [show b+1+1+1+1 = b+4 by omega,
              stable 5 4 (by decide) b] at R
            norm_num at R
    | succ a =>
      have leftR : 3^(2^(a+1+2)) % 17 = 16 ∨
          3^(2^(a+1+2)) % 17 = 1 := by
        cases a with
        | zero => decide
        | succ a => exact Or.inr (stable 3 4 (by decide) a)
      have rightR : 5^(2^(b+1)) % 17 = 8 ∨
          5^(2^(b+1)) % 17 = 13 ∨ 5^(2^(b+1)) % 17 = 16 ∨
          5^(2^(b+1)) % 17 = 1 := by
        cases b with
        | zero => decide
        | succ b =>
          cases b with
          | zero => decide
          | succ b =>
            cases b with
            | zero => decide
            | succ b => exact Or.inr (Or.inr (Or.inr (stable 5 4 (by decide) b)))
      omega
  have higher (p q i j : ℕ) (hp : p.Prime) (hq : q.Prime)
      (E : n = p^(2^(i+1)) + q^(2^j)) :
      (∃ q : ℕ, q.Prime ∧ n = 9+q) ∨ n = 106 := by
    rcases (s111 n h).mp ⟨p,q,i,j,hp,hq,E⟩ with z | ⟨a,b,e⟩
    · exact Or.inl z
    · exact Or.inr (small a b e)
  have plain (p : ℕ) (hp : p.Prime) : IsFermiDiracPrime p :=
    ⟨p,0,hp,by simp⟩
  constructor
  · rintro ⟨_,_,⟨p,i,hp,rfl⟩,⟨q,j,hq,rfl⟩,E⟩
    cases i with
    | succ i => exact Or.inr (higher p q i j hp hq E)
    | zero =>
      cases j with
      | zero => exact Or.inl ⟨p,q,hp,hq,by simpa using E⟩
      | succ j => exact Or.inr (higher q p j 0 hq hp (E.trans (Nat.add_comm _ _)))
  · rintro (⟨p,q,hp,hq,e⟩ | ⟨q,hq,e⟩ | e)
    · exact ⟨p,q,plain p hp,plain q hq,e⟩
    · exact ⟨9,q,⟨3,1,by decide,by decide⟩,plain q hq,e⟩
    · exact ⟨81,25,⟨3,2,by decide,by decide⟩,⟨5,1,by decide,by decide⟩,e⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s122 (n : ℕ) (hn : n % 105 = 16) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q := by
  have h15 : n % 15 = 1 := by omega
  have h7 : n % 7 = 2 := by omega
  have cycle (r k : ℕ) (hk : r^(2^k) % 7 = 4) (v : ℕ) :
      r^(2^(v+k)) % 7 = 4 ∨ r^(2^(v+k)) % 7 = 2 := by
    induction v with
    | zero => exact Or.inl (by simpa using hk)
    | succ v ih =>
      rw [show v+1+k = (v+k)+1 by omega, pow_succ 2 (v+k),
        pow_mul, Nat.pow_mod (r^(2^(v+k)))]
      rcases ih with h|h <;> rw [h] <;> decide
  have higher (p q i j : ℕ) (hp : p.Prime) (hq : q.Prime)
      (E : n = p^(2^(i+1)) + q^(2^j)) :
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ n = r+s := by
    rcases (s111 n h15).mp ⟨p,q,i,j,hp,hq,E⟩ with ⟨s,hs,H⟩ | ⟨a,b,H⟩
    · have d : 7 ∣ s := by omega
      have eq := ((Nat.dvd_prime hs).mp d).resolve_left (by decide)
      exact ⟨3,13,by decide,by decide,by omega⟩
    · have ha := cycle 3 2 (by decide) a
      have hb := cycle 5 1 (by decide) b
      omega
  constructor
  · rintro ⟨_,_,⟨p,i,hp,rfl⟩,⟨q,j,hq,rfl⟩,E⟩
    cases i with
    | succ i => exact higher p q i j hp hq E
    | zero =>
      cases j with
      | zero => exact ⟨p,q,hp,hq,by simpa using E⟩
      | succ j => exact higher q p j 0 hq hp (E.trans (Nat.add_comm _ _))
  · rintro ⟨p,q,hp,hq,E⟩
    exact ⟨p,q,⟨p,0,hp,by simp⟩,⟨q,0,hq,by simp⟩,E⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s123 (B K : ℕ) : ∃ t : ℕ, B < t ∧ ∀ j ≤ K,
    ∀ a b : ℕ, IsFermiDiracPrime a → IsFermiDiracPrime b →
      2*(t+j) = a+b → B < a ∧ B < b := by
  let L := 2*B + 2*K + 4
  let F := L.factorial
  have gap (i : ℕ) (hi : 2 ≤ i) (hl : i ≤ L) :
      ¬ IsFermiDiracPrime (F^2+i) := by
    obtain ⟨c,hc⟩ : i ∣ F := Nat.dvd_factorial (by omega) hl
    have pos : 0 < F := Nat.factorial_pos _
    have cp : 0 < c := by
      by_contra! bad
      have z : c = 0 := by omega
      simp [hc,z] at pos
    let v := i*c^2+1
    have hv : 1 < v := by
      dsimp [v]
      have h : 0 < i*c^2 := by positivity
      omega
    have fac : F^2+i = i*v := by rw [hc]; dsimp [v]; ring
    rintro ⟨p,k,hp,H⟩
    have force (d : ℕ) (hd : 1 < d) (dv : d ∣ F^2+i) : p ∣ d := by
      let r := d.minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have dr : r ∣ d := Nat.minFac_dvd _
      have dp := dr.trans dv
      rw [H] at dp
      have eq := ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow dp)).resolve_left hr.ne_one
      rwa [← eq]
    have di := force i hi (by rw [fac]; exact dvd_mul_right _ _)
    have dv := force v hv (by rw [fac]; exact dvd_mul_left _ _)
    have dm : p ∣ i*c^2 := dvd_mul_of_dvd_left di _
    have modv := Nat.mod_eq_zero_of_dvd dv
    have modm := Nat.mod_eq_zero_of_dvd dm
    dsimp [v] at modv
    rw [Nat.add_mod,modm,zero_add,Nat.mod_eq_of_lt hp.one_lt,
      Nat.mod_eq_of_lt hp.one_lt] at modv
    contradiction
  have d2 : 2 ∣ F := Nat.dvd_factorial (by decide) (by dsimp [L]; omega)
  obtain ⟨u,hu⟩ := d2
  refine ⟨2*u^2+B+1,by omega,?_⟩
  intro j hj a b ha hb E
  have form : F^2 = 4*u^2 := by rw [hu]; ring
  have bound (x y : ℕ) (hy : IsFermiDiracPrime y)
      (e : 2*(2*u^2+B+1+j) = x+y) : B < x := by
    by_contra! small
    have lo : 2 ≤ y-F^2 := by omega
    have hi : y-F^2 ≤ L := by dsimp [L]; omega
    apply gap (y-F^2) lo hi
    rwa [show F^2+(y-F^2) = y by omega]
  exact ⟨bound a b hb E,bound b a ha (E.trans (Nat.add_comm _ _))⟩

end MathResearch

namespace MathResearch

theorem s124 (n p q i j : ℕ) (hn : 28 ∣ n) (hp : p.Prime) (hq : q.Prime)
    (E : n = p^(2^i) + q^(2^j)) : ¬ p^2 ∣ n ∧ ¬ q^2 ∣ n := by
  have rule (r s u v : ℕ) (hr : r.Prime) (hs : s.Prime)
      (H : n = r^(2^u) + s^(2^v)) : ¬ r^2 ∣ n := by
    intro d
    have dr : r ∣ r^2 := dvd_pow_self _ (by decide)
    have dn := Nat.mod_eq_zero_of_dvd (dr.trans d)
    have da : r ∣ r^(2^u) := dvd_pow_self r (by positivity)
    rw [H,Nat.add_mod,Nat.mod_eq_zero_of_dvd da,zero_add,Nat.mod_mod] at dn
    have db : r ∣ s^(2^v) := Nat.dvd_of_mod_eq_zero dn
    have eq := ((Nat.dvd_prime hs).mp (hr.dvd_of_dvd_pow db)).resolve_left hr.ne_one
    subst s
    obtain ⟨k,hk⟩ := hn
    by_cases two : r = 2
    · subst r
      have residues (e : ℕ) :
          2^e % 7 = 1 ∨ 2^e % 7 = 2 ∨ 2^e % 7 = 4 := by
        induction e with
        | zero => decide
        | succ e ih =>
          rw [pow_succ,Nat.mul_mod]
          rcases ih with h|h|h <;> rw [h] <;> decide
      have := residues (2^u)
      have := residues (2^v)
      omega
    · have odd : r % 2 = 1 := by
        by_contra bad
        have dv : 2 ∣ r := by omega
        rcases (Nat.dvd_prime hr).mp dv with h|h <;> omega
      have sq : r^2 % 4 = 1 := by
        rw [Nat.pow_mod r]
        have rr : r%4 = 1 ∨ r%4 = 3 := by omega
        rcases rr with h|h <;> rw [h] <;> decide
      have high (a : ℕ) : r^(2^(a+1)) % 4 = 1 := by
        induction a with
        | zero => simpa using sq
        | succ a ih =>
          rw [pow_succ 2 (a+1),pow_mul,Nat.pow_mod,ih] <;> decide
      have mixed (a : ℕ) (M : n = r + r^(2^(a+1))) : False := by
        have le : 2 ≤ 2^(a+1) := by
          rw [pow_succ]
          have := pow_pos (by decide : 0 < (2:ℕ)) a
          omega
        have dh : r^2 ∣ r^(2^(a+1)) := pow_dvd_pow r le
        have lt : r < r^2 := by
          have := Nat.mul_le_mul_left r hr.two_le
          nlinarith [hr.two_le]
        have z := Nat.mod_eq_zero_of_dvd d
        rw [M,Nat.add_mod,Nat.mod_eq_zero_of_dvd dh,add_zero,
          Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt] at z
        exact hr.ne_zero z
      cases u with
      | zero =>
        cases v with
        | zero => simp only [pow_zero,pow_one] at H; omega
        | succ v => exact mixed v (by simpa using H)
      | succ u =>
        cases v with
        | zero => exact mixed u (by simpa [Nat.add_comm] using H)
        | succ v =>
          have := high u
          have := high v
          omega
  exact ⟨rule p q i j hp hq E, rule q p j i hq hp (E.trans (Nat.add_comm _ _))⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s125 (D B : ℕ) (hD : 2 ≤ D) (he : Even D) :
    ∃ T : ℕ, B < T ∧ Even (D*T) ∧
      ∀ a b : ℕ, IsFermiDiracPrime a → IsFermiDiracPrime b →
      D*T = a+b → ∀ j ≤ D, a+B < j*T ∨ j*T+B < a := by
  let C := B+2
  let L := D*C+B
  let F := L.factorial
  let T := F^2+C
  have gap (j i : ℕ) (hj : 0 < j) (hi : 2 ≤ i) (hl : i ≤ L) :
      ¬ IsFermiDiracPrime (j*F^2+i) := by
    obtain ⟨c,hc⟩ : i ∣ F := Nat.dvd_factorial (by omega) hl
    have hF : 0 < F := Nat.factorial_pos _
    have cp : 0 < c := by
      by_contra! bad
      have z : c = 0 := by omega
      simp [hc,z] at hF
    let w := j*i*c^2
    have hw : 0 < w := by dsimp [w]; positivity
    have fac : j*F^2+i = i*(w+1) := by rw [hc]; dsimp [w]; ring
    rintro ⟨p,k,hp,H⟩
    have force (v : ℕ) (hv : 1 < v) (d : v ∣ j*F^2+i) : p ∣ v := by
      have hr := Nat.minFac_prime (show v ≠ 1 by omega)
      have dr := Nat.minFac_dvd v
      have dp := dr.trans d
      rw [H] at dp
      have eq := ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow dp)).resolve_left hr.ne_one
      rwa [← eq]
    have di := force i hi (by rw [fac]; exact dvd_mul_right _ _)
    have ds := force (w+1) (by omega) (by rw [fac]; exact dvd_mul_left _ _)
    have dw : p ∣ w := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right di j) _
    have z := Nat.mod_eq_zero_of_dvd ds
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dw,zero_add,
      Nat.mod_eq_of_lt hp.one_lt,Nat.mod_eq_of_lt hp.one_lt] at z
    contradiction
  have avoid (x j : ℕ) (hx : IsFermiDiracPrime x) (hj : 1 ≤ j) (hd : j ≤ D) :
      x+B < j*T ∨ j*T+B < x := by
    by_contra! bad
    have form : j*T = j*F^2+j*C := by dsimp [T]; ring
    have lo := Nat.mul_le_mul_right C hj
    have up := Nat.mul_le_mul_right C hd
    simp only [one_mul] at lo
    let i := x-j*F^2
    have hi : 2 ≤ i := by dsimp [i,C] at *; omega
    have hl : i ≤ L := by dsimp [i,L]; omega
    apply gap j i hj hi hl
    rwa [show j*F^2+i = x by dsimp [i] at *; omega]
  refine ⟨T,by dsimp [T,C]; omega,?_,?_⟩
  · obtain ⟨d,hd⟩ := he
    exact ⟨d*T,by rw [hd,add_mul]⟩
  · intro a b ha hb H j hj
    cases j with
    | zero =>
      have := avoid b D hb (by omega) (le_refl _)
      simp only [zero_mul,zero_add]
      omega
    | succ j => exact avoid a _ ha (by omega) hj

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s130 (n : ℕ) (hn : 36 ∣ n) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∨
    (∃ p q i : ℕ, p.Prime ∧ q.Prime ∧ q % 12 = 11 ∧
      n = p^(2^(i+1)) + q) := by
  obtain ⟨t,ht⟩ := hn
  have residues (p i : ℕ) (hp : p.Prime) :
      let a := p^(2^(i+1))
      a % 12 = 1 ∨ a % 12 = 4 ∨ (a % 12 = 9 ∧ 9 ∣ a) := by
    let x := p^(2^i)
    have h : p^(2^(i+1)) = x^2 := by rw [pow_succ 2 i,pow_mul]
    dsimp only
    rw [h]
    have nonzero : x % 6 ≠ 0 := by
      intro hz
      have d2 : 2 ∣ x := by omega
      have d3 : 3 ∣ x := by omega
      have e2 := ((Nat.dvd_prime hp).mp
        (Nat.prime_two.dvd_of_dvd_pow d2)).resolve_left (by decide)
      have e3 := ((Nat.dvd_prime hp).mp
        (Nat.prime_three.dvd_of_dvd_pow d3)).resolve_left (by decide)
      omega
    have sq9 (hd : 3 ∣ x) : 9 ∣ x^2 := by
      obtain ⟨c,hc⟩ := hd
      exact ⟨c^2,by rw [hc]; ring⟩
    rw [Nat.pow_mod x 2 12]
    have bound := Nat.mod_lt x (by decide : 0 < 12)
    interval_cases r : x % 12 <;> norm_num <;> first
      | omega
      | exact sq9 (by omega)
  have mixed (p q i : ℕ) (hp : p.Prime) (hq : q.Prime)
      (H : n = p^(2^(i+1))+q) : q % 12 = 11 := by
    rcases residues p i hp with h|h|⟨_,hd⟩
    · omega
    · have d : 4 ∣ q := by omega
      rcases (Nat.dvd_prime hq).mp d with e|e
      · omega
      · subst q
        norm_num at hq
    · have d : 9 ∣ q := by omega
      rcases (Nat.dvd_prime hq).mp d with e|e
      · omega
      · subst q
        norm_num at hq
  constructor
  · rintro ⟨_,_,⟨p,i,hp,rfl⟩,⟨q,j,hq,rfl⟩,H⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact Or.inl ⟨p,q,hp,hq,by simpa using H⟩
      | succ j =>
        have E : n = q^(2^(j+1))+p := by simpa [Nat.add_comm] using H
        exact Or.inr ⟨q,p,j,hq,hp,mixed q p j hq hp E,E⟩
    | succ i =>
      cases j with
      | zero =>
        have E : n = p^(2^(i+1))+q := by simpa using H
        exact Or.inr ⟨p,q,i,hp,hq,mixed p q i hp hq E,E⟩
      | succ j =>
        have A := residues p i hp
        have B := residues q j hq
        dsimp only at A B
        omega
  · rintro (⟨p,q,hp,hq,E⟩ | ⟨p,q,i,hp,hq,_,E⟩)
    · exact ⟨p,q,⟨p,0,hp,by simp⟩,⟨q,0,hq,by simp⟩,E⟩
    · exact ⟨_,q,⟨p,i+1,hp,rfl⟩,⟨q,0,hq,by simp⟩,E⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s131 (B K : ℕ) :
    ∃ T : ℕ, B < T ∧ ∀ j ≤ K,
      let m := 2*(T+j)
      (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
        m^2 = a+b) ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ B < q ∧ m^2 = p+q := by
  let R := 2*(B+2+K)
  let L := R^2+2*R
  let F := L.factorial
  have pos : 0 < F := Nat.factorial_pos _
  have comp (d u : ℕ) (hd : 1 < d) (hl : d ≤ L) (hu : 0 < u) :
      ¬ (F*u+d).Prime := by
    intro hp
    have df : d ∣ F := Nat.dvd_factorial (by omega) hl
    have dv : d ∣ F*u+d := dvd_add (dvd_mul_of_dvd_left df _) (dvd_refl _)
    have h := ((Nat.dvd_prime hp).mp dv).resolve_left (by omega)
    have : 0 < F*u := Nat.mul_pos pos hu
    omega
  refine ⟨F+B+2, by omega, ?_⟩
  intro j hj
  let r := 2*(B+2+j)
  let m := 2*(F+B+2+j)
  change (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
      m^2 = a+b) ↔ _
  have form : m = 2*F+r := by dsimp [m,r]; ring
  have hr : B+4 ≤ r := by dsimp [r]; omega
  have hrR : r ≤ R := by dsimp [r,R]; omega
  have hs := Nat.mul_le_mul hrR hrR
  have sq : r^2 ≤ R^2 := by simpa only [pow_two] using hs
  have low : r ≤ r^2 := by
    simpa [pow_two] using Nat.mul_le_mul_left r (show 1 ≤ r by omega)
  have em : Even m := ⟨F+B+2+j, by dsimp [m]; omega⟩
  rw [s116 m (by omega) em]
  have bad : ¬ (2*m-1).Prime := by
    have h := comp (2*r-1) 4 (by omega) (by dsimp [L]; omega) (by decide)
    rwa [show 2*m-1 = F*4+(2*r-1) by omega]
  have large (p q : ℕ) (hq : q.Prime) (E : m^2 = p+q) : B < p := by
    by_contra! small
    have h := comp (r^2-p) (4*F+4*r) (by omega)
      (by dsimp [L]; omega) (by omega)
    have ex : m^2 = F*(4*F+4*r)+r^2 := by rw [form]; ring
    exact h (by rwa [show F*(4*F+4*r)+(r^2-p) = q by omega])
  constructor
  · rintro (⟨p,q,hp,hq,E⟩ | ⟨_,h⟩)
    · exact ⟨p,q,hp,hq,large p q hq E,
        large q p hp (E.trans (Nat.add_comm _ _)),E⟩
    · exact (bad h).elim
  · rintro ⟨p,q,hp,hq,_,_,E⟩
    exact Or.inl ⟨p,q,hp,hq,E⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s135 (B N : ℕ) : ∃ p > N, p.Prime ∧ IsFermiDiracPrime p ∧
    ∀ s ≤ B, IsFermiDiracPrime s →
      IsLeast {a : ℕ | IsFermiDiracPrime a ∧
        ∃ b : ℕ, IsFermiDiracPrime b ∧ p+s = a+b} s := by
  let F := (B+1).factorial
  let M := F^2
  have hf : 0 < F := Nat.factorial_pos _
  have hm : M ≠ 0 := by dsimp [M]; positivity
  obtain ⟨p,prime,hp,cong⟩ :=
    Nat.exists_prime_gt_modEq_one (N+B+M+2) hm
  have fd : IsFermiDiracPrime p := ⟨p,0,prime,by simp⟩
  refine ⟨p,by omega,prime,fd,?_⟩
  intro s hs hfd
  refine ⟨⟨hfd,p,fd,Nat.add_comm _ _⟩,?_⟩
  rintro a ⟨_,b,hb,E⟩
  by_contra! bad
  let i := s-a+1
  have hi : 1 < i := by dsimp [i]; omega
  have hib : i ≤ B+1 := by dsimp [i]; omega
  obtain ⟨v,hv⟩ : i ∣ F := Nat.dvd_factorial (by omega) hib
  have hM : 1 < M := by
    dsimp [M]
    rw [hv]
    have pos : 0 < v := by
      by_contra! h
      have : v = 0 := by omega
      simp [hv,this] at hf
    have big := Nat.mul_le_mul_left i (show 1 ≤ v by omega)
    simp only [mul_one] at big
    nlinarith [sq_nonneg (i*v : ℤ)]
  change p % M = 1 % M at cong
  rw [Nat.mod_eq_of_lt hM] at cong
  have de := Nat.mod_add_div p M
  let c := v^2*(p/M)
  have form : b = i*(i*c+1) := by
    have mul : M*(p/M) = i*(i*c) := by
      dsimp [M,c]
      rw [hv]
      ring
    rw [mul,cong] at de
    have step : b+1 = p+i := by dsimp [i]; omega
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have big : 1 < i*c+1 := by
    by_contra! h
    have z : i*c+1 = 1 := by omega
    rw [z,mul_one] at form
    omega
  obtain ⟨r,k,hr,H⟩ := hb
  have force (x : ℕ) (hx : 1 < x) (dx : x ∣ b) : r ∣ x := by
    have ht := Nat.minFac_prime (show x ≠ 1 by omega)
    have dt := Nat.minFac_dvd x
    have dv := dt.trans dx
    rw [H] at dv
    have eq := ((Nat.dvd_prime hr).mp (ht.dvd_of_dvd_pow dv)).resolve_left ht.ne_one
    rwa [← eq]
  have di := force i hi (by rw [form]; exact dvd_mul_right _ _)
  have dw := force (i*c+1) big (by rw [form]; exact dvd_mul_left _ _)
  have z := Nat.mod_eq_zero_of_dvd dw
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left di c),
    zero_add,Nat.mod_eq_of_lt hr.one_lt,Nat.mod_eq_of_lt hr.one_lt] at z
  contradiction

end MathResearch

namespace MathResearch

theorem s139 (x p q i j : ℕ) (hx : Even x) (hl : 4 ≤ x)
    (hp : p.Prime) (hq : q.Prime)
    (H : x^4 = p^(2^i) + q^(2^j)) : i = 0 ∧ j = 0 := by
  obtain ⟨t,ht⟩ := hx
  have h4 : 4 ∣ x^4 := ⟨4*t^4,by rw [ht]; ring⟩
  have mixed (r s k : ℕ) (hr : r.Prime) (hs : s.Prime)
      (E : x^4 = r^(2^(k+1)) + s) : False := by
    let y := r^(2^k)
    have e : (x^2)^2 = y^2+s := by
      simpa only [← pow_mul, Nat.reduceMul] using
        (show x^4 = y^2+s by simpa [y,pow_succ 2 k,pow_mul] using E)
    have sy := hs.pos
    have lt : y < x^2 := by
      by_contra! bad
      have h := Nat.mul_le_mul bad bad
      nlinarith
    let d := x^2-y
    have hd : y+d = x^2 := by dsimp [d]; omega
    have fac : s = d*(x^2+y) := by rw [← hd] at e ⊢; nlinarith
    have dv : x^2+y ∣ s := by rw [fac]; exact dvd_mul_left _ _
    have big : 1 < x^2+y := by nlinarith
    have eq := ((Nat.dvd_prime hs).mp dv).resolve_left (by omega)
    have one : d = 1 := by
      have pos : 0 < x^2+y := by omega
      apply Nat.eq_of_mul_eq_mul_left pos
      calc
        (x^2+y)*d = s := by rw [fac]; ring
        _ = (x^2+y)*1 := by omega
    have form : y = (x-1)*(x+1) := by
      have hh : x-1+1 = x := by omega
      nlinarith
    have force (a : ℕ) (ha : 1 < a) (da : a ∣ y) : r ∣ a := by
      have prime := Nat.minFac_prime (show a ≠ 1 by omega)
      have dv' := (Nat.minFac_dvd a).trans da
      have dr := prime.dvd_of_dvd_pow (show a.minFac ∣ r^(2^k) from dv')
      have er := ((Nat.dvd_prime hr).mp dr).resolve_left prime.ne_one
      rw [← er]
      exact Nat.minFac_dvd _
    have dl := force (x-1) (by omega) (by rw [form]; exact dvd_mul_right _ _)
    have du := force (x+1) (by omega) (by rw [form]; exact dvd_mul_left _ _)
    have dd := Nat.dvd_sub du dl
    rw [show x+1-(x-1) = 2 by omega] at dd
    have two := ((Nat.dvd_prime Nat.prime_two).mp dd).resolve_left hr.ne_one
    subst r
    omega
  cases i with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j => exact (mixed q p j hq hp (by simpa [Nat.add_comm] using H)).elim
  | succ i =>
    cases j with
    | zero => exact (mixed p q i hp hq (by simpa using H)).elim
    | succ j =>
      let a := p^(2^i)
      let b := q^(2^j)
      have E : x^4 = a^2+b^2 := by
        simpa only [a,b,pow_succ 2 i,pow_succ 2 j,pow_mul] using H
      have sq (u : ℕ) : (u^2%4 = 0 ∧ 2 ∣ u) ∨ u^2%4 = 1 := by
        rw [Nat.pow_mod u]
        have h := Nat.mod_lt u (by decide : 0 < 4)
        interval_cases z : u%4 <;> norm_num <;> omega
      have A := sq a
      have B := sq b
      have da : 2 ∣ a := by omega
      have db : 2 ∣ b := by omega
      have ep := ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow
        (show 2 ∣ p^(2^i) from da))).resolve_left (by decide)
      have eq := ((Nat.dvd_prime hq).mp (Nat.prime_two.dvd_of_dvd_pow
        (show 2 ∣ q^(2^j) from db))).resolve_left (by decide)
      have res (k : ℕ) : (2:ℕ)^(2^(k+1)) % 3 = 1 := by
        induction k with
        | zero => decide
        | succ k ih =>
          rw [pow_succ 2 (k+1),pow_mul,Nat.pow_mod,ih] <;> decide
      rw [← ep,← eq] at H
      have := res i
      have := res j
      have rx : x^4%3 = 0 ∨ x^4%3 = 1 := by
        rw [Nat.pow_mod x]
        have h := Nat.mod_lt x (by decide : 0 < 3)
        interval_cases z : x%3 <;> decide
      omega

end MathResearch

namespace MathResearch

theorem s144 (m : ℕ) (hm : 4 ∣ m) (hl : 4 ≤ m)
    (hc : ¬ (m-1).Prime) (p q i j : ℕ) (hp : p.Prime) (hq : q.Prime)
    (H : m^2 = p^(2^i) + q^(2^j)) : i = 0 ∧ j = 0 := by
  have sq (u : ℕ) : (u^2%4 = 0 ∧ 2 ∣ u) ∨ u^2%4 = 1 := by
    rw [Nat.pow_mod u]
    have h := Nat.mod_lt u (by decide : 0 < 4)
    interval_cases z : u%4 <;> norm_num <;> omega
  have mixed (r s k : ℕ) (hr : r.Prime) (hs : s.Prime)
      (E : m^2 = r^(2^(k+1)) + s) : False := by
    let y := r^(2^k)
    have e : m^2 = y^2+s := by
      simpa only [y,pow_succ 2 k,pow_mul] using E
    have pos := hs.pos
    have lt : y < m := by
      by_contra! h
      have hh := Nat.mul_le_mul h h
      nlinarith only [e,hh,pos]
    let d := m-y
    have hd : y+d = m := by dsimp [d]; omega
    have fac : s = d*(m+y) := by rw [← hd] at e ⊢; nlinarith only [e]
    have dv : m+y ∣ s := by rw [fac]; exact dvd_mul_left _ _
    have eq := ((Nat.dvd_prime hs).mp dv).resolve_left (by omega)
    have one : d = 1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < m+y by omega)
      calc
        (m+y)*d = s := by rw [fac]; ring
        _ = (m+y)*1 := by omega
    have yy : r^(2^k) = m-1 := (show y = m-1 by omega)
    cases k with
    | zero =>
      simp only [pow_zero,pow_one] at yy
      exact hc (yy ▸ hr)
    | succ k =>
      rw [pow_succ 2 k,pow_mul] at yy
      have := sq (r^(2^k))
      omega
  cases i with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j => exact (mixed q p j hq hp (by simpa [Nat.add_comm] using H)).elim
  | succ i =>
    cases j with
    | zero => exact (mixed p q i hp hq (by simpa using H)).elim
    | succ j =>
      let a := p^(2^i)
      let b := q^(2^j)
      have E : m^2 = a^2+b^2 := by
        simpa only [a,b,pow_succ 2 i,pow_succ 2 j,pow_mul] using H
      have dm : 4 ∣ m^2 := hm.trans (dvd_pow_self _ (by decide))
      have A := sq a
      have B := sq b
      have da : 2 ∣ a := by omega
      have db : 2 ∣ b := by omega
      have ep := ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow
        (show 2 ∣ p^(2^i) from da))).resolve_left (by decide)
      have eq := ((Nat.dvd_prime hq).mp (Nat.prime_two.dvd_of_dvd_pow
        (show 2 ∣ q^(2^j) from db))).resolve_left (by decide)
      rw [← ep,← eq] at H
      have res (k : ℕ) : (2:ℕ)^(2^(k+1)) % 3 = 1 := by
        induction k with
        | zero => decide
        | succ k ih =>
          rw [pow_succ 2 (k+1),pow_mul,Nat.pow_mod,ih] <;> decide
      have := res i
      have := res j
      have rm : m^2%3 = 0 ∨ m^2%3 = 1 := by
        rw [Nat.pow_mod m]
        have h := Nat.mod_lt m (by decide : 0 < 3)
        interval_cases z : m%3 <;> decide
      omega

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s147 (B : ℕ) :
    ∃ q > B, q.Prime ∧ ∀ s ≤ B, ∀ e a b : ℕ,
      a ≤ B → IsFermiDiracPrime b → q^(e+1)+s = a+b →
      s ≤ a ∧ a ≤ s+2 := by
  let F := (B+2).factorial
  let M := F^2
  have hf : 0 < F := Nat.factorial_pos _
  have htwo : 2 ∣ F := Nat.dvd_factorial (by decide) (by omega)
  have hf2 : 2 ≤ F := by omega
  have hm : 1 < M := by dsimp [M]; nlinarith
  obtain ⟨q,hq,hbig,hmod⟩ :=
    Nat.exists_prime_gt_modEq_one (M+2*B+10) (show M ≠ 0 by omega)
  change q % M = 1 % M at hmod
  rw [Nat.mod_eq_of_lt hm] at hmod
  have qform : q = M*(q/M)+1 := by
    have h := Nat.mod_add_div q M
    omega
  have power (n : ℕ) : ∃ u, q^n = M*u+1 := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      refine ⟨u*q+q/M,?_⟩
      rw [pow_succ,hu,add_mul,one_mul,mul_add]
      nlinarith only [qform]
  refine ⟨q,by omega,hq,?_⟩
  intro s hs e a b ha hb H
  obtain ⟨u,hu⟩ := power (e+1)
  change q^(e+1) = F^2*u+1 at hu
  have leq : q ≤ q^(e+1) := by
    rw [pow_succ]
    have pos := pow_pos hq.pos e
    simpa using Nat.mul_le_mul_right q (show 1 ≤ q^e by omega)
  have big : B+2 < b := by omega
  obtain ⟨p,k,hp,Hb⟩ := hb
  have force (v : ℕ) (hv : 1 < v) (dv : v ∣ b) : p ∣ v := by
    have hr := Nat.minFac_prime (show v ≠ 1 by omega)
    have dr := (Nat.minFac_dvd v).trans dv
    rw [Hb] at dr
    have eq := ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow dr)).resolve_left hr.ne_one
    rw [← eq]
    exact Nat.minFac_dvd _
  have exclude (d : ℕ) (hd : 1 < d) (hl : d ≤ B+2)
      (D : b = F^2*u+d ∨ b+d = F^2*u) : False := by
    obtain ⟨c,hc⟩ : d ∣ F := Nat.dvd_factorial (by omega) hl
    let w := d*(c^2*u)
    have eq : F^2*u = d*w := by rw [hc]; dsimp [w]; ring
    have dw : d ∣ w := dvd_mul_right _ _
    have bad (v : ℕ) (fac : b = d*v) (near : v = w+1 ∨ w = v+1) : False := by
      have hv : 1 < v := by
        by_contra! h
        have h' := Nat.mul_le_mul_left d h
        simp only [mul_one] at h'
        omega
      have pd := force d hd (by rw [fac]; exact dvd_mul_right _ _)
      have pv := force v hv (by rw [fac]; exact dvd_mul_left _ _)
      have pw := pd.trans dw
      have unit : p ∣ 1 := by
        rcases near with h|h
        · simpa [h] using Nat.dvd_sub pv pw
        · simpa [h] using Nat.dvd_sub pw pv
      exact hp.ne_one (Nat.dvd_one.mp unit)
    rw [eq] at D
    rcases D with h|h
    · exact bad (w+1) (by rw [h]; ring) (Or.inl rfl)
    · have pos : 0 < w := by
        by_contra! z
        have : w = 0 := by omega
        simp [this] at h
        omega
      have step : w = (w-1)+1 := by omega
      have mul : d*w = d*(w-1)+d := by
        calc
          d*w = d*((w-1)+1) := congrArg (d*·) step
          _ = _ := by ring
      exact bad (w-1) (by omega) (Or.inr step)
  constructor
  · by_contra! low
    exact exclude (s+1-a) (by omega) (by omega) (Or.inl (by omega))
  · by_contra! high
    exact exclude (a-(s+1)) (by omega) (by omega) (Or.inr (by omega))

end MathResearch

namespace MathResearch

theorem s150 (h c p q i j : ℕ) (hh : 0 < h) (hc : ¬ 3 ∣ c)
    (hp : p.Prime) (hq : q.Prime)
    (H : 3^h*c = p^(2^(i+1)) + q^(2^(j+1))) :
    p = 3 ∧ q = 3 ∧ (c = 2 ∨ c % 9 = 1) := by
  have div : 3 ∣ 3^h*c :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : h ≠ 0)) _
  have res (r k : ℕ) :
      r^(2^(k+1)) % 3 = 0 ∨ r^(2^(k+1)) % 3 = 1 := by
    rw [pow_succ 2 k, pow_mul, Nat.pow_mod (r^(2^k))]
    have ht := Nat.mod_lt (r^(2^k)) (by decide : 0 < 3)
    interval_cases z : r^(2^k) % 3 <;> decide
  have A := res p i
  have B := res q j
  have dp : 3 ∣ p^(2^(i+1)) := by omega
  have dq : 3 ∣ q^(2^(j+1)) := by omega
  have ep := ((Nat.dvd_prime hp).mp
    (Nat.prime_three.dvd_of_dvd_pow dp)).resolve_left (by decide)
  have eq := ((Nat.dvd_prime hq).mp
    (Nat.prime_three.dvd_of_dvd_pow dq)).resolve_left (by decide)
  refine ⟨ep.symm,eq.symm,?_⟩
  rw [← ep,← eq] at H
  have strip (u v x y : ℕ) (hu : u < v)
      (E : 3^u*x = 3^v*y) : 3 ∣ x := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show u+1 ≤ v by omega)
    rw [hd,pow_add,pow_succ] at E
    have ex : x = 3*(3^d*y) :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < (3:ℕ)) u)
        (by calc
          3^u*x = _ := E
          _ = 3^u*(3*(3^d*y)) := by ring)
    exact ⟨_,ex⟩
  have ordered (u v : ℕ) (hu : u ≤ v)
      (E : 3^h*c = 3^(u*2) + 3^(v*2)) : c = 2 ∨ c % 9 = 1 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
    let C := 1 + (3:ℕ)^(d*2)
    have form : 3^h*c = 3^(u*2)*C := by
      rw [E,Nat.add_mul,pow_add]
      dsimp [C]
      ring
    have remn : C = 2 ∨ C % 9 = 1 := by
      cases d with
      | zero => exact Or.inl (by simp [C])
      | succ d =>
        right
        have ex : C = 1 + 9*3^(d*2) := by
          dsimp [C]
          rw [Nat.succ_mul,pow_add]
          ring
        omega
    have hEq : h = u*2 := by
      rcases lt_trichotomy h (u*2) with lt|e|gt
      · exact (hc (strip _ _ _ _ lt form)).elim
      · exact e
      · have := strip _ _ _ _ gt form.symm
        omega
    rw [hEq] at form
    have same := Nat.eq_of_mul_eq_mul_left
      (pow_pos (by decide : 0 < (3:ℕ)) (u*2)) form
    rwa [same]
  simp only [pow_succ 2 i,pow_succ 2 j] at H
  rcases le_total (2^i : ℕ) (2^j) with le|le
  · exact ordered _ _ le H
  · exact ordered _ _ le (H.trans (Nat.add_comm _ _))

end MathResearch

namespace MathResearch

theorem s152 (n : ℕ) (hn : n % 120 = 16) :
    (∃ a b : ℕ, OMA.S_oeis_a241927.IsFermiDiracPrime a ∧
      OMA.S_oeis_a241927.IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∨ (n-9).Prime := by
  have n8 : n % 8 = 0 := by omega
  have n3 : n % 3 = 1 := by omega
  have n5 : n % 5 = 1 := by omega
  have sq8 (x : ℕ) :
      (x^2 % 8 = 0 ∧ 2 ∣ x) ∨ (x^2 % 8 = 4 ∧ 2 ∣ x) ∨ x^2 % 8 = 1 := by
    rw [Nat.pow_mod x]
    have := Nat.mod_lt x (by decide : 0 < 8)
    interval_cases z : x%8 <;> norm_num <;> omega
  have sq3 (x : ℕ) : (x^2 % 3 = 0 ∧ 3 ∣ x) ∨ x^2 % 3 = 1 := by
    rw [Nat.pow_mod x]
    have := Nat.mod_lt x (by decide : 0 < 3)
    interval_cases z : x%3 <;> norm_num <;> omega
  have five (k : ℕ) : (3:ℕ)^(2^(k+2)) % 5 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+2 = (k+2)+1 by omega, pow_succ 2 (k+2),
        pow_mul,Nat.pow_mod,ih] <;> decide
  have mixed (p q k : ℕ) (hp : p.Prime) (hq : q.Prime)
      (E : n = p^(2^(k+1))+q) : (n-9).Prime := by
    let x := p^(2^k)
    have e : n = x^2+q := by simpa only [x,pow_succ 2 k,pow_mul] using E
    have A := sq8 x
    rcases sq3 x with h|h
    · have d := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p^(2^k) from h.2)
      have eq := ((Nat.dvd_prime hp).mp d).resolve_left (by decide)
      rw [← eq] at E
      cases k with
      | zero =>
        norm_num at E
        rwa [show n-9 = q by omega]
      | succ k =>
        change n = 3^(2^(k+2))+q at E
        have remn := five k
        have dq : 5 ∣ q := by omega
        have := ((Nat.dvd_prime hq).mp dq).resolve_left (by decide)
        omega
    · have dq : 3 ∣ q := by omega
      have := ((Nat.dvd_prime hq).mp dq).resolve_left (by decide)
      omega
  constructor
  · rintro ⟨_,_,⟨p,i,hp,rfl⟩,⟨q,j,hq,rfl⟩,H⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact Or.inl ⟨p,q,hp,hq,by simpa using H⟩
      | succ j => exact Or.inr (mixed q p j hq hp (by simpa [Nat.add_comm] using H))
    | succ i =>
      cases j with
      | zero => exact Or.inr (mixed p q i hp hq (by simpa using H))
      | succ j =>
        let x := p^(2^i)
        let y := q^(2^j)
        have E : n = x^2+y^2 := by
          simpa only [x,y,pow_succ 2 i,pow_succ 2 j,pow_mul] using H
        have A := sq8 x
        have B := sq8 y
        have dx : 2 ∣ x := by omega
        have dy : 2 ∣ y := by omega
        have no3 (r k : ℕ) (hr : r.Prime) (d : 2 ∣ r^(2^k)) :
            ¬ 3 ∣ r^(2^k) := by
          intro t
          have eq := ((Nat.dvd_prime hr).mp
            (Nat.prime_two.dvd_of_dvd_pow d)).resolve_left (by decide)
          have eq' := ((Nat.dvd_prime hr).mp
            (Nat.prime_three.dvd_of_dvd_pow t)).resolve_left (by decide)
          omega
        have nx : ¬ 3 ∣ x := no3 p i hp dx
        have ny : ¬ 3 ∣ y := no3 q j hq dy
        have C := sq3 x
        have D := sq3 y
        omega
  · rintro (⟨p,q,hp,hq,E⟩|hp)
    · exact ⟨p,q,⟨p,0,hp,by simp⟩,⟨q,0,hq,by simp⟩,E⟩
    · exact ⟨9,n-9,⟨3,1,Nat.prime_three,by decide⟩,
        ⟨n-9,0,hp,by simp⟩,by omega⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s153 (B L : ℕ) :
    ∃ M > B, M % 120 = 16 ∧ ∀ t ≤ L,
      (∀ a ≤ B+9, ¬ IsFermiDiracPrime (M+t-a)) ∧
      (120 ∣ t →
        ((∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ M+t = a+b) ↔
         ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B < p ∧ B < q ∧ M+t = p+q)) := by
  let K := 120*(B+3)+L+136
  obtain ⟨q,hq,_,guard⟩ := s147 K
  let s := 120*(B+2)+136-q%120
  have r := Nat.mod_lt q (by decide : 0 < 120)
  have lo : B+9 < s := by dsimp [s]; omega
  have hi : s+L ≤ K := by dsimp [s,K]; omega
  have remn : (q+s)%120 = 16 := by dsimp [s]; omega
  refine ⟨q+s,by omega,remn,?_⟩
  intro t ht
  have avoid (a : ℕ) (ha : a ≤ B+9) :
      ¬ IsFermiDiracPrime (q+s+t-a) := by
    intro hb
    have bad := guard (s+t) (by omega) 0 a (q+s+t-a) (by omega) hb
      (by simp only [zero_add,pow_one]; omega)
    omega
  refine ⟨avoid,?_⟩
  intro dt
  have hn : (q+s+t)%120 = 16 := by omega
  have fd (p : ℕ) (hp : p.Prime) : IsFermiDiracPrime p :=
    ⟨p,0,hp,by simp⟩
  rw [s152 _ hn]
  constructor
  · rintro (⟨p,v,hp,hv,E⟩|h)
    · have large (a b : ℕ) (hb : b.Prime) (e : q+s+t = a+b) : B < a := by
        by_contra! small
        apply avoid a (by omega)
        rw [show q+s+t-a = b by omega]
        exact fd _ hb
      exact ⟨p,v,hp,hv,large p v hv E,large v p hp (by omega),E⟩
    · exact (avoid 9 (by omega) (fd _ h)).elim
  · rintro ⟨p,v,hp,hv,_,_,E⟩
    exact Or.inl ⟨p,v,hp,hv,E⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s154 (B : ℕ) :
    ∃ q > B, q.Prime ∧ ∀ s ≤ B, 1 < s → s % 12 = 1 →
      ∀ k a : ℕ, a ≤ B →
        ((∃ b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
            q^(2^k)+s = a+b) ↔ a = s ∧ IsFermiDiracPrime s) := by
  obtain ⟨q,hB,hq,guard⟩ := s147 (B+2)
  refine ⟨q,by omega,hq,?_⟩
  intro s hs hlow hmod k a ha
  constructor
  · rintro ⟨b,fa,fb,E⟩
    have pos : 0 < (2:ℕ)^k := pow_pos (by decide) _
    have range := guard s (by omega) (2^k-1) a b (by omega) fb
      (by rwa [show 2^k-1+1 = 2^k by omega])
    suffices eq : a = s by exact ⟨eq,eq ▸ fa⟩
    by_contra ne
    obtain ⟨p,i,hp,F⟩ := fa
    cases i with
    | zero =>
      simp only [pow_zero,pow_one] at F
      subst a
      rcases (show p = s+1 ∨ p = s+2 by omega) with h|h
      · have d : 2 ∣ p := by omega
        have := ((Nat.dvd_prime hp).mp d).resolve_left (by decide)
        omega
      · have d : 3 ∣ p := by omega
        have := ((Nat.dvd_prime hp).mp d).resolve_left (by decide)
        omega
    | succ i =>
      rw [pow_succ 2 i,pow_mul] at F
      have sq (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
        rw [Nat.pow_mod x]
        have := Nat.mod_lt x (by decide : 0 < 4)
        interval_cases z : x%4 <;> decide
      have := sq (p^(2^i))
      omega
  · rintro ⟨rfl,fs⟩
    exact ⟨q^(2^k),fs,⟨q,k,hq,rfl⟩,Nat.add_comm _ _⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s159 (D B : ℕ) (hD : 1 ≤ D) :
    ∃ m > B, 120 ∣ m ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ D → ∀ p : ℕ, p.Prime →
        p + B + 16 < j*m ∨ j*m + B + 16 < p) ∧
      ((∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
          D*m+16 = a+b) ↔
       ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ D*m+16 = p+q) := by
  let C := 120*(B+20)
  let K := D*C+B+16
  let F := 120*K.factorial
  let m := F+C
  have hC : B+18 ≤ C := by dsimp [C]; omega
  have hF : 0 < F := by
    dsimp [F]
    exact Nat.mul_pos (by decide) (Nat.factorial_pos _)
  have gap (j : ℕ) (hj : 1 ≤ j) (hJ : j ≤ D) (p : ℕ) (hp : p.Prime) :
      p+B+16 < j*m ∨ j*m+B+16 < p := by
    by_contra! h
    have form : j*m = j*F+j*C := Nat.mul_add _ _ _
    have lo : C ≤ j*C := by simpa using Nat.mul_le_mul_right C hj
    have hi := Nat.mul_le_mul_right C hJ
    let v := p-j*F
    have hv : 2 ≤ v := by dsimp [v]; omega
    have hK : v ≤ K := by dsimp [v,K]; omega
    have dvdF : v ∣ F := (Nat.dvd_factorial (by omega) hK).trans
      (show K.factorial ∣ 120*K.factorial from dvd_mul_left _ _)
    have fac : p = j*F+v := by dsimp [v]; omega
    have dv : v ∣ p := by
      rw [fac]
      exact dvd_add (dvd_mul_of_dvd_right dvdF j) (dvd_refl _)
    have eq := ((Nat.dvd_prime hp).mp dv).resolve_left (by omega)
    have pos := Nat.mul_pos (show 0 < j by omega) hF
    omega
  have dm : 120 ∣ m := ⟨K.factorial+(B+20),by dsimp [m,F,C]; ring⟩
  have dn : 120 ∣ D*m := dvd_mul_of_dvd_right dm D
  refine ⟨m,by dsimp [m]; omega,dm,gap,?_⟩
  rw [s152 _ (show (D*m+16)%120 = 16 by omega)]
  constructor
  · rintro (h|h)
    · exact h
    · have := gap D hD (le_refl _) (D*m+16-9) h
      omega
  · exact Or.inl

end MathResearch

namespace MathResearch

theorem s160 (B : ℕ) :
    ∃ q > B, q.Prime ∧ ∀ k : ℕ, 0 < k →
      ∀ a b i j : ℕ, a.Prime → b.Prime →
        (8*q^k)^2 = a^(2^i)+b^(2^j) →
          i = 0 ∧ j = 0 ∧ B < a ∧ B < b := by
  let F := (B+70).factorial
  have divides (d : ℕ) (hd : 0 < d) (hl : d ≤ B+70) : d ∣ F :=
    Nat.dvd_factorial hd hl
  have d7 := divides 7 (by decide) (by omega)
  have pos : 0 < F := Nat.factorial_pos _
  have bigF : 1 < F := by omega
  obtain ⟨q,hq,hbig,hm⟩ :=
    Nat.exists_prime_gt_modEq_one (B+100) (show F ≠ 0 by omega)
  change q % F = 1 % F at hm
  rw [Nat.mod_eq_of_lt bigF] at hm
  have form : q = F*(q/F)+1 := by
    have := Nat.mod_add_div q F
    omega
  have power (k : ℕ) : ∃ u, q^k = F*u+1 := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨u,hu⟩ := ih
      refine ⟨u*q+q/F,?_⟩
      rw [pow_succ,hu,add_mul,one_mul,mul_add]
      nlinarith only [form]
  refine ⟨q,by omega,hq,?_⟩
  intro k hk a b i j ha hb H
  obtain ⟨u,hu⟩ := power k
  have low : q ≤ q^k := by
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ]
      have h := pow_pos hq.pos k
      simpa using Nat.mul_le_mul_right q (show 1 ≤ q^k by omega)
  let m := 8*q^k
  have ml : B+100 < m := by dsimp [m]; omega
  have mm : 4 ∣ m := ⟨2*q^k,by dsimp [m]; ring⟩
  have hc : ¬ (m-1).Prime := by
    intro hp
    have e : m-1 = F*(8*u)+7 := by
      dsimp [m]
      rw [hu]
      have h : 8*(F*u+1) = F*(8*u)+8 := by ring
      omega
    have dv : 7 ∣ m-1 := by
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_left d7 _) (dvd_refl _)
    have := ((Nat.dvd_prime hp).mp dv).resolve_left (by decide)
    omega
  obtain ⟨rfl,rfl⟩ := s144 m mm (by omega) hc a b i j ha hb H
  change m^2 = a^(2^0)+b^(2^0) at H
  simp only [pow_zero,pow_one] at H
  let V := 64*u*(F*u+2)
  have E : m^2 = F*V+64 := by dsimp [m,V]; rw [hu]; ring
  have large (x y : ℕ) (hx : x.Prime) (hy : y.Prime)
      (S : m^2 = x+y) : B < x := by
    by_contra! small
    have far : B+70 < y := by
      have h : m ≤ m^2 := by nlinarith only [ml, Nat.zero_le B]
      nlinarith only [S,ml,small,h, Nat.zero_le B,
        Nat.mul_self_le_mul_self (show B+100 ≤ m by omega)]
    have n63 : x ≠ 63 := fun h => (by decide : ¬ Nat.Prime 63) (h ▸ hx)
    have n64 : x ≠ 64 := fun h => (by decide : ¬ Nat.Prime 64) (h ▸ hx)
    have n65 : x ≠ 65 := fun h => (by decide : ¬ Nat.Prime 65) (h ▸ hx)
    have bad (d : ℕ) (lo : 1 < d) (hi : d ≤ B+70)
        (eq : y = F*V+d ∨ y = F*V-d) : False := by
      have dv : d ∣ F*V := dvd_mul_of_dvd_left (divides d (by omega) hi) _
      have dy : d ∣ y := by
        rcases eq with h|h
        · rw [h]; exact dvd_add dv (dvd_refl _)
        · rw [h]; exact Nat.dvd_sub dv (dvd_refl _)
      have := ((Nat.dvd_prime hy).mp dy).resolve_left (by omega)
      omega
    by_cases lt : x < 64
    · exact bad (64-x) (by omega) (by omega) (Or.inl (by omega))
    · exact bad (x-64) (by omega) (by omega) (Or.inr (by omega))
  exact ⟨rfl,rfl,large a b ha hb H,large b a hb ha (H.trans (Nat.add_comm _ _))⟩

end MathResearch

namespace MathResearch

theorem s166 (B : ℕ) :
    ∃ t > B, ∀ d p q i j : ℕ, p.Prime → q.Prime →
      (t^(d+2))^2 = p^(2^i) + q^(2^j) →
      i = 0 ∧ j = 0 ∧ B < p ∧ B < q ∧ p ≠ q := by
  let F := (B+2).factorial
  let t := 4*F
  have pos : 0 < F := Nat.factorial_pos _
  have divF : B+2 ∣ F := Nat.dvd_factorial (by omega) (le_refl _)
  have bound := Nat.le_of_dvd pos divF
  have ht : 4 ≤ t := by dsimp [t]; omega
  refine ⟨t,by dsimp [t]; omega,?_⟩
  intro d p q i j hp hq H
  let m := t^(d+2)
  have fac : m = (t^d*t)*t := by simp only [m,pow_succ]
  have pw : 0 < t^d := pow_pos (by omega) _
  have base : t ≤ t^d*t := by
    simpa using Nat.mul_le_mul_right t (show 1 ≤ t^d by omega)
  have large : t < m := by rw [fac]; nlinarith only [base,ht]
  have dm : t ∣ m := ⟨t^d*t,fac.trans (Nat.mul_comm _ _)⟩
  have four : 4 ∣ m := (show 4 ∣ t from ⟨F,rfl⟩).trans dm
  have form (k : ℕ) : ∃ v, t^k = (t-1)*v+1 := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨v*t+1,?_⟩
      rw [pow_succ,hv]
      nlinarith only [show t-1+1 = t by omega]
  have composite : ¬ (m-1).Prime := by
    intro h
    obtain ⟨v,hv⟩ := form (d+2)
    change m = _ at hv
    have dv : t-1 ∣ m-1 := ⟨v,by omega⟩
    have := (Nat.dvd_prime h).mp dv
    omega
  obtain ⟨rfl,rfl⟩ := s144 m four (by omega) composite p q i j hp hq H
  change m^2 = p^(2^0)+q^(2^0) at H
  simp only [pow_zero,pow_one] at H
  have ds : 4 ∣ m^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left four _
  have ne : p ≠ q := by
    intro eq
    have ep : 2 ∣ p := by omega
    have := ((Nat.dvd_prime hp).mp ep).resolve_left (by decide)
    have hi : 4 < m^2 := by nlinarith only [large,ht]
    omega
  have big (x y : ℕ) (hx : x.Prime) (hy : y.Prime)
      (dif : x ≠ y) (E : m^2 = x+y) : B < x := by
    by_contra! small
    have dx : x ∣ F := Nat.dvd_factorial hx.pos (by omega)
    have dt : x ∣ t := dvd_mul_of_dvd_right dx 4
    have dn : x ∣ m^2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left (dt.trans dm) _
    rw [E] at dn
    have dy : x ∣ y := by simpa using Nat.dvd_sub dn (dvd_refl x)
    exact dif (((Nat.dvd_prime hy).mp dy).resolve_left hx.ne_one)
  exact ⟨rfl,rfl,big p q hp hq ne H,
    big q p hq hp (Ne.symm ne) (H.trans (Nat.add_comm _ _)),ne⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s170 (B : ℕ) :
    ∃ q > B, q.Prime ∧ ∀ e : ℕ, 0 < e → ∀ a b : ℕ,
      (IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
        2*q^e = a+b ∧ a ≤ b+B ∧ b ≤ a+B) ↔
      (a = q^e ∧ b = q^e ∧ ∃ k : ℕ, e = 2^k) := by
  obtain ⟨q,hbig,hq,guard⟩ := s147 (B+2)
  refine ⟨q,by omega,hq,?_⟩
  intro e he a b
  have gap (x : ℕ) (hx : IsFermiDiracPrime x)
      (lo : q^e < x) (hi : x ≤ q^e+B) : False := by
    let d := x-q^e
    have hd : 0 < d := by dsimp [d]; omega
    have hu : d ≤ B+2 := by dsimp [d]; omega
    have E : q^(e-1+1)+d = 0+x := by
      rw [show e-1+1 = e by omega]
      dsimp [d]
      omega
    have h := guard d hu (e-1) 0 x (by omega) hx E
    omega
  constructor
  · rintro ⟨fa,fb,E,ha,hb⟩
    have al : a ≤ q^e := by
      by_contra! h
      exact gap a fa h (by omega)
    have bl : b ≤ q^e := by
      by_contra! h
      exact gap b fb h (by omega)
    have A : a = q^e := by omega
    refine ⟨A,by omega,?_⟩
    obtain ⟨p,k,hp,H⟩ := fa
    have eq : q^e = p^(2^k) := A.symm.trans H
    have dv : q ∣ p^(2^k) := eq ▸ dvd_pow_self q (by omega : e ≠ 0)
    have same := ((Nat.dvd_prime hp).mp
      (hq.dvd_of_dvd_pow dv)).resolve_left hq.ne_one
    rw [← same] at eq
    refine ⟨k,?_⟩
    have strict : StrictMono (fun i : ℕ => q^i) := by
      apply strictMono_nat_of_lt_succ
      intro i
      rw [pow_succ]
      have pos := pow_pos hq.pos i
      have mul := Nat.mul_le_mul_left (q^i) hq.two_le
      omega
    exact strict.injective eq
  · rintro ⟨rfl,rfl,k,rfl⟩
    exact ⟨⟨q,k,hq,rfl⟩,⟨q,k,hq,rfl⟩,by omega,by omega,by omega⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s172 (e : ℕ) (he : 0 < e) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
      2*3^e = a+b) ↔
    (∃ k : ℕ, e = 2^k) ∨
    ∃ p b : ℕ, p.Prime ∧ p % 3 = 2 ∧ IsFermiDiracPrime b ∧
      2*3^e = p+b := by
  have diag (t u v : ℕ) (H : 2*3^t = 3^u+3^v) : u = t ∧ v = t := by
    induction t generalizing u v with
    | zero =>
      have low (j : ℕ) (hj : j ≠ 0) : 3 ≤ (3:ℕ)^j := by
        cases j with
        | zero => contradiction
        | succ j =>
          rw [pow_succ]
          have := pow_pos (by decide : 0 < (3:ℕ)) j
          omega
      simp only [pow_zero,mul_one] at H
      have A := pow_pos (by decide : 0 < (3:ℕ)) u
      have B := pow_pos (by decide : 0 < (3:ℕ)) v
      constructor <;> by_contra h
      · have := low u h
        omega
      · have := low v h
        omega
    | succ t ih =>
      cases u <;> cases v <;> simp only [pow_zero,pow_succ] at H
      · omega
      · omega
      · omega
      · rename_i u v
        obtain ⟨hu,hv⟩ := ih u v (by omega)
        exact ⟨congrArg Nat.succ hu,congrArg Nat.succ hv⟩
  have ordinary (x : ℕ) (hx : IsFermiDiracPrime x) (hr : x%3 = 2) :
      x.Prime := by
    obtain ⟨p,k,hp,rfl⟩ := hx
    cases k with
    | zero => simpa using hp
    | succ k =>
      rw [pow_succ 2 k,pow_mul,Nat.pow_mod (p^(2^k))] at hr
      have h := Nat.mod_lt (p^(2^k)) (by decide : 0 < 3)
      interval_cases z : p^(2^k)%3 <;> simp [z] at hr
  constructor
  · rintro ⟨a,b,ha,hb,E⟩
    by_cases A : a%3 = 2
    · exact Or.inr ⟨a,b,ordinary a ha A,A,hb,E⟩
    by_cases B : b%3 = 2
    · exact Or.inr ⟨b,a,ordinary b hb B,B,ha,E.trans (Nat.add_comm _ _)⟩
    have d : 3 ∣ 2*3^e :=
      dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : e ≠ 0)) _
    have da : 3 ∣ a := by omega
    have db : 3 ∣ b := by omega
    obtain ⟨p,i,hp,rfl⟩ := ha
    obtain ⟨q,j,hq,rfl⟩ := hb
    have P := ((Nat.dvd_prime hp).mp
      (Nat.prime_three.dvd_of_dvd_pow da)).resolve_left (by decide)
    have Q := ((Nat.dvd_prime hq).mp
      (Nat.prime_three.dvd_of_dvd_pow db)).resolve_left (by decide)
    rw [← P,← Q] at E
    exact Or.inl ⟨i,(diag e _ _ E).1.symm⟩
  · rintro (⟨k,rfl⟩|⟨p,b,hp,_,hb,E⟩)
    · have h : IsFermiDiracPrime (3^(2^k)) := ⟨3,k,Nat.prime_three,rfl⟩
      exact ⟨_,_,h,h,by omega⟩
    · exact ⟨p,b,⟨p,0,hp,by simp⟩,hb,E⟩

end MathResearch

namespace MathResearch

theorem s173 (n : ℕ) (hn : 28 ∣ n)
    (full : ∀ r : ℕ, r.Prime → r ∣ n → r^2 ∣ n)
    (p q i j : ℕ) (hp : p.Prime) (_hq : q.Prime)
    (E : n = p^(2^i) + q^(2^j)) : p ≠ q := by
  rintro rfl
  have cycle (k : ℕ) :
      2^k % 7 = 1 ∨ 2^k % 7 = 2 ∨ 2^k % 7 = 4 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h | h <;> rw [h] <;> decide
  have oddp : p % 2 = 1 := by
    apply hp.eq_two_or_odd.resolve_left
    intro h
    rw [h] at E
    have A := cycle (2^i)
    have B := cycle (2^j)
    omega
  have base (k : ℕ) : p ∣ p^(2^k) :=
    dvd_pow_self p (Nat.ne_of_gt (pow_pos (by decide) k))
  have dp : p ∣ n := E ▸ dvd_add (base i) (base j)
  have ds := full p hp dp
  have mixed (k : ℕ) (h : n = p + p^(2^(k+1))) : False := by
    have fac : p^2 ∣ p^(2^(k+1)) := by
      have pos : 0 < (2:ℕ)^k := pow_pos (by decide) _
      have ge : 2 ≤ 2^(k+1) := by rw [pow_succ]; omega
      exact pow_dvd_pow p ge
    have bad := Nat.dvd_sub ds fac
    rw [show n - p^(2^(k+1)) = p by omega] at bad
    have le := Nat.le_of_dvd hp.pos bad
    nlinarith only [le,hp.two_le]
  have sq (k : ℕ) : p^(2^(k+1)) % 4 = 1 := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (pow_pos (by decide : 0 < (2:ℕ)) k))
    have one : p^2 % 4 = 1 := by
      rw [Nat.pow_mod p]
      have r : p%4 = 1 ∨ p%4 = 3 := by omega
      rcases r with h | h <;> rw [h] <;> decide
    rw [pow_succ 2 k,Nat.mul_comm (2^k) 2,pow_mul,
      Nat.pow_mod (p^2),one,one_pow]
    decide
  cases i with
  | zero =>
    cases j with
    | zero =>
      simp only [pow_zero,pow_one] at E
      omega
    | succ j => exact mixed j (by simpa using E)
  | succ i =>
    cases j with
    | zero => exact mixed i (by simpa [Nat.add_comm] using E)
    | succ j =>
      have A := sq i
      have B := sq j
      omega

end MathResearch

namespace MathResearch

private theorem sieveSplit177 (m M : ℕ) (hM : 0 < M) :
    ∃ d : ℕ, d ∣ M ∧ ∀ p : ℕ, p.Prime → p ∣ M →
      (p ∣ d ↔ ¬ p ∣ m) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases one : M = 1
    · subst M
      refine ⟨1,dvd_refl _,?_⟩
      intro p hp h
      have := Nat.le_of_dvd (by decide : 0 < 1) h
      have := hp.two_le
      omega
    · let q := M.minFac
      have hq : q.Prime := Nat.minFac_prime one
      obtain ⟨v,hv⟩ := Nat.minFac_dvd M
      change M = q*v at hv
      have vpos : 0 < v := by
        by_contra! hz
        simp [show v = 0 by omega] at hv
        omega
      have lt : v < M := by
        have := Nat.mul_le_mul_right v hq.two_le
        omega
      obtain ⟨d,hd,H⟩ := ih v lt vpos
      have dvM : v ∣ M := hv ▸ dvd_mul_left _ _
      by_cases qm : q ∣ m
      · refine ⟨d,hd.trans dvM,?_⟩
        intro p hp h
        by_cases pv : p ∣ v
        · exact H p hp pv
        · rw [hv] at h
          have pq := (hp.dvd_mul.mp h).resolve_right pv
          have eq := ((Nat.dvd_prime hq).mp pq).resolve_left hp.ne_one
          subst p
          exact ⟨fun h => (pv (h.trans hd)).elim,
            fun h => (h qm).elim⟩
      · refine ⟨q*d,hv ▸ Nat.mul_dvd_mul_left q hd,?_⟩
        intro p hp h
        by_cases eq : p = q
        · subst p
          exact ⟨fun _ => qm,fun _ => dvd_mul_right _ _⟩
        · have nq : ¬ p ∣ q := fun z =>
            eq (((Nat.dvd_prime hq).mp z).resolve_left hp.ne_one)
          rw [hv] at h
          have pv := (hp.dvd_mul.mp h).resolve_left nq
          exact ⟨fun z => (H p hp pv).mp ((hp.dvd_mul.mp z).resolve_left nq),
            fun z => dvd_mul_of_dvd_right ((H p hp pv).mpr z) q⟩

theorem s177 (M m : ℕ) (hM : 0 < M) :
    ∃ d : ℕ, 0 < d ∧ d ∣ M ∧ ∀ t : ℕ, t.Coprime M → t*d ≤ m →
      ∀ p : ℕ, p.Prime → p ∣ M →
        ¬ p ∣ m-t*d ∧ ¬ p ∣ m+t*d := by
  obtain ⟨d,hd,H⟩ := sieveSplit177 m M hM
  have pos : 0 < d := by
    by_contra! hz
    simp [show d = 0 by omega] at hd
    omega
  refine ⟨d,pos,hd,?_⟩
  intro t ht le p hp h
  have nt : ¬ p ∣ t := by
    intro z
    have g := Nat.dvd_gcd z h
    rw [ht.gcd_eq_one] at g
    exact hp.ne_one (Nat.dvd_one.mp g)
  have sub : m-t*d+t*d = m := by omega
  by_cases pm : p ∣ m
  · have no : ¬ p ∣ t*d := fun z =>
      ((H p hp h).mp ((hp.dvd_mul.mp z).resolve_left nt)) pm
    constructor
    · intro z
      apply no
      simpa only [show m-(m-t*d) = t*d by omega] using Nat.dvd_sub pm z
    · intro z
      apply no
      simpa using Nat.dvd_sub z pm
  · have yes : p ∣ t*d := dvd_mul_of_dvd_right ((H p hp h).mpr pm) _
    constructor
    · intro z
      exact pm (sub ▸ dvd_add z yes)
    · intro z
      apply pm
      simpa using Nat.dvd_sub z yes

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s195 (L B : ℕ) :
    ∃ n > B, Even n ∧
      ((∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
       ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∧
      ∀ u v : ℕ, 1 ≤ u → u ≤ v → v ≤ L → ∀ p : ℕ, p.Prime →
        v*p+B < u*n ∨ u*n+B < v*p := by
  let D := L.factorial
  have hd : 1 ≤ D := Nat.factorial_pos _
  obtain ⟨m,hm,dm,gap,equiv⟩ := s159 D B hd
  have low : m ≤ D*m := by simpa using Nat.mul_le_mul_right m hd
  obtain ⟨w,hw⟩ := dm
  refine ⟨D*m+16,by omega,⟨D*(60*w)+8,by rw [hw]; ring⟩,equiv,?_⟩
  intro u v hu huv hv p hp
  have vp : 1 ≤ v := by omega
  obtain ⟨c,hc⟩ := Nat.dvd_factorial (by omega : 0 < v) hv
  change D = v*c at hc
  have cp : 0 < c := by
    by_contra! h
    simp [show c = 0 by omega] at hc
    omega
  have jl : 1 ≤ u*c := Nat.mul_pos hu cp
  have jh : u*c ≤ D := hc ▸ Nat.mul_le_mul_right c huv
  have iden : u*(D*m+16) = v*((u*c)*m)+16*u := by rw [hc]; ring
  have bh : B ≤ v*B := by simpa using Nat.mul_le_mul_right B vp
  have uh := Nat.mul_le_mul_left 16 huv
  rcases gap (u*c) jl jh p hp with h|h
  · left
    have H := Nat.mul_lt_mul_of_pos_left h (show 0 < v by omega)
    rw [iden]
    nlinarith only [H,bh]
  · right
    have H := Nat.mul_lt_mul_of_pos_left h (show 0 < v by omega)
    rw [iden]
    nlinarith only [H,bh,uh]

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927 in
theorem s197 (B : ℕ) :
    ∃ q > B+3, q.Prime ∧ ∀ c ≤ B, ∀ x ≤ B, ∀ y : ℕ,
      IsFermiDiracPrime y → q+c = x+y →
      x = c ∨ x = c+1 ∨ x = c+2 := by
  let F := (B+3).factorial
  have fp : 0 < F := Nat.factorial_pos _
  have two : 2 ∣ F := Nat.dvd_factorial (by decide) (by omega)
  have fl : 2 ≤ F := Nat.le_of_dvd fp two
  have fs : 1 < F*F := by nlinarith
  obtain ⟨q,hq,hbig,hm⟩ := Nat.exists_prime_gt_modEq_one (3*B+10)
    (show F*F ≠ 0 by omega)
  change q % (F*F) = 1 % (F*F) at hm
  rw [Nat.mod_eq_of_lt fs] at hm
  let A := F*F*(q/(F*F))
  have Q : q = A+1 := by
    have h := Nat.mod_add_div q (F*F)
    dsimp [A]
    omega
  refine ⟨q,by omega,hq,?_⟩
  intro c hc x hx y hy E
  obtain ⟨p,k,hp,H⟩ := hy
  have block (d : ℕ) (lo : 2 ≤ d) (hi : d ≤ B+1)
      (eq : y = A+d ∨ A = y+d) : False := by
    have df : d ∣ F := Nat.dvd_factorial (by omega) (by omega)
    have da : d ∣ A := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left df F) _
    have dy : d ∣ y := by
      rcases eq with z|z
      · rw [z]; exact dvd_add da (dvd_refl _)
      · simpa only [show A-d = y by omega] using Nat.dvd_sub da (dvd_refl d)
    obtain ⟨t,ht⟩ := dy
    have tl : 1 < t := by
      by_contra! h
      interval_cases t <;> simp_all <;> omega
    have force (r : ℕ) (hr : r.Prime) (dv : r ∣ y) : r = p := by
      rw [H] at dv
      exact ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow dv)).resolve_left hr.ne_one
    have pd : p ∣ d := by
      have h := force d.minFac (Nat.minFac_prime (by omega))
        ((Nat.minFac_dvd d).trans ⟨t,ht⟩)
      exact h ▸ Nat.minFac_dvd d
    have pt : p ∣ t := by
      have h := force t.minFac (Nat.minFac_prime (by omega))
        ((Nat.minFac_dvd t).trans (ht ▸ dvd_mul_left t d))
      exact h ▸ Nat.minFac_dvd t
    have za : d*p ∣ A :=
      dvd_mul_of_dvd_left (Nat.mul_dvd_mul df (pd.trans df)) _
    have zy : d*p ∣ y := ht ▸ Nat.mul_dvd_mul_left d pt
    have zd : d*p ∣ d := by
      rcases eq with z|z
      · simpa only [show y-A = d by omega] using Nat.dvd_sub zy za
      · simpa only [show A-y = d by omega] using Nat.dvd_sub za zy
    have le := Nat.le_of_dvd (show 0 < d by omega) zd
    have ge := Nat.mul_le_mul_left d hp.two_le
    omega
  by_contra! bad
  by_cases h : x < c
  · exact block (c+1-x) (by omega) (by omega) (Or.inl (by omega))
  · exact block (x-(c+1)) (by omega) (by omega) (Or.inr (by omega))

end MathResearch

namespace MathResearch

private theorem sqmod199 (x : ℕ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  rw [Nat.pow_mod x]
  have h := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases z : x%8 <;> decide

private theorem higher199 (n p q k j : ℕ) (hn : n%24 = 16)
    (hp : p.Prime) (hq : q.Prime)
    (E : n = p^(2^(k+1)) + q^(2^j)) :
    p = 3 ∧ j = 0 := by
  let x := p^(2^k)
  have S : n = x^2 + q^(2^j) := by
    simpa only [x,pow_succ 2 k,pow_mul] using E
  have A := sqmod199 x
  have P : p = 3 := by
    by_contra h
    have nd : ¬ 3 ∣ x := by
      intro d
      have e := ((Nat.dvd_prime hp).mp
        (Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p^(2^k) from d))).resolve_left
          (by decide)
      omega
    have r : x^2 % 3 = 1 := by
      rw [Nat.pow_mod x]
      have z : x%3 = 1 ∨ x%3 = 2 := by omega
      rcases z with z|z <;> rw [z] <;> decide
    have dq : 3 ∣ q^(2^j) := by omega
    have eq := ((Nat.dvd_prime hq).mp
      (Nat.prime_three.dvd_of_dvd_pow dq)).resolve_left (by decide)
    subst q
    cases j with
    | zero => simp only [pow_zero,pow_one] at S; omega
    | succ j =>
      rw [pow_succ 2 j,pow_mul] at S
      have odd : (3:ℕ)^(2^j) % 2 = 1 := by
        rw [Nat.pow_mod 3]; simp
      have b : ((3:ℕ)^(2^j))^2 % 8 = 1 := by
        rw [Nat.pow_mod ((3:ℕ)^(2^j))]
        have z : 3^(2^j)%8 = 1 ∨ 3^(2^j)%8 = 3 ∨
            3^(2^j)%8 = 5 ∨ 3^(2^j)%8 = 7 := by omega
        rcases z with z|z|z|z <;> rw [z] <;> decide
      omega
  refine ⟨P,?_⟩
  have odd : x%2 = 1 := by
    dsimp [x]; rw [P,Nat.pow_mod 3]; simp
  have one : x^2%8 = 1 := by
    rw [Nat.pow_mod x]
    have z : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
    rcases z with z|z|z|z <;> rw [z] <;> decide
  cases j with
  | zero => rfl
  | succ j =>
    rw [pow_succ 2 j,pow_mul] at S
    have := sqmod199 (q^(2^j))
    omega

open OMA.S_oeis_a241927 in
theorem s199 (n : ℕ) (hn : n%24 = 16) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q) ∨
    ∃ k q : ℕ, q.Prime ∧ n = 3^(2^(k+1))+q := by
  constructor
  · rintro ⟨_,_,⟨p,i,hp,rfl⟩,⟨q,j,hq,rfl⟩,E⟩
    cases i with
    | succ k =>
      obtain ⟨rfl,rfl⟩ := higher199 n p q k j hn hp hq E
      exact Or.inr ⟨k,q,hq,by simpa using E⟩
    | zero =>
      cases j with
      | zero => exact Or.inl ⟨p,q,hp,hq,by simpa using E⟩
      | succ k =>
        have H := E.trans (Nat.add_comm _ _)
        obtain ⟨rfl,_⟩ := higher199 n q p k 0 hn hq hp H
        exact Or.inr ⟨k,p,hp,by simpa using H⟩
  · rintro (⟨p,q,hp,hq,E⟩|⟨k,q,hq,E⟩)
    · exact ⟨p,q,⟨p,0,hp,by simp⟩,⟨q,0,hq,by simp⟩,E⟩
    · exact ⟨_,q,⟨3,k+1,Nat.prime_three,rfl⟩,⟨q,0,hq,by simp⟩,E⟩

end MathResearch

namespace MathResearch

private theorem cycle202 (k : ℕ) :
    let h := (3:ℕ)^(2^(k+1))
    (h%7 = 2 ∧ h%13 = 9) ∨ (h%7 = 4 ∧ h%13 = 3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let x := (3:ℕ)^(2^(k+1))
    change (x%7 = 2 ∧ x%13 = 9) ∨ (x%7 = 4 ∧ x%13 = 3) at ih
    have step : (3:ℕ)^(2^(k+1+1)) = x^2 := by
      rw [pow_succ 2 (k+1), pow_mul]
    dsimp only
    rw [step, Nat.pow_mod x 2 7, Nat.pow_mod x 2 13]
    rcases ih with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> decide

theorem s202 (n : ℕ) (A : n%24 = 16) (B : n%7 = 4) (C : n%13 = 9)
    (p q i j : ℕ) (hp : p.Prime) (hq : q.Prime)
    (E : n = p^(2^i) + q^(2^j)) : i = 0 ∧ j = 0 := by
  have block (k r : ℕ) (hr : r.Prime)
      (H : n = 3^(2^(k+1))+r) : False := by
    rcases cycle202 k with ⟨u,v⟩ | ⟨u,v⟩
    · have d : 13 ∣ r := by omega
      have := ((Nat.dvd_prime hr).mp d).resolve_left (by decide)
      omega
    · have d : 7 ∣ r := by omega
      have := ((Nat.dvd_prime hr).mp d).resolve_left (by decide)
      omega
  cases i with
  | succ k =>
    obtain ⟨rfl,rfl⟩ := higher199 n p q k j A hp hq E
    exact (block k q hq (by simpa using E)).elim
  | zero =>
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ k =>
      have H := E.trans (Nat.add_comm _ _)
      obtain ⟨rfl,_⟩ := higher199 n q p k 0 A hq hp H
      exact (block k p hp (by simpa using H)).elim

end MathResearch

namespace MathResearch

private theorem factor203 (a b q e : ℕ) (ha : 1 < a) (hq : q.Prime)
    (H : a*b = q^e) : q ∣ a := by
  let r := a.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have d : r ∣ a := Nat.minFac_dvd a
  have D : r ∣ q^e := H ▸ dvd_mul_of_dvd_left d b
  have eq := ((Nat.dvd_prime hq).mp (hr.dvd_of_dvd_pow D)).resolve_left hr.ne_one
  exact eq ▸ d

private theorem mers203 (u p e : ℕ) (hu : 2 ≤ u) (hp : p.Prime)
    (H : 2^(u+u) = p^e+1) : False := by
  let z := (2:ℕ)^u
  have hz : 4 ≤ z := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hu
    dsimp [z]
    rw [hv,pow_add]
    have := pow_pos (by decide : 0 < (2:ℕ)) v
    omega
  have evenz : 2 ∣ z := dvd_pow_self 2 (by omega : u ≠ 0)
  rw [pow_add] at H
  change z*z = p^e+1 at H
  have A : (z-1)*(z+1) = p^e := by
    have L : z-1+1 = z := by omega
    nlinarith only [H,congrArg (fun a : ℕ => a*(z+1)) L]
  have l := factor203 _ _ _ _ (by omega : 1 < z-1) hp A
  have r := factor203 _ _ _ _ (by omega : 1 < z+1) hp ((Nat.mul_comm ..).trans A)
  have d : p ∣ 2 := by
    simpa only [show z+1-(z-1) = 2 by omega] using Nat.dvd_sub r l
  have := Nat.le_of_dvd (by decide : 0 < 2) d
  have := hp.two_le
  have pe : p = 2 := by omega
  rw [pe] at r
  omega

private theorem higher203 (t p q k j : ℕ) (ht : 3 ≤ t)
    (hp : p.Prime) (hq : q.Prime)
    (E : 2^(t+t) = p^(2^(k+1))+q^(2^j)) : False := by
  let m := (2:ℕ)^t
  let x := p^(2^k)
  let y := q^(2^j)
  have S : m*m = x*x+y := by
    simpa only [m,x,y,pow_add,pow_succ 2 k,pow_mul,pow_two] using E
  have ym : 0 < y := pow_pos hq.pos _
  have lt : x < m := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have F : (m-x)*(m+x) = y := by
    have L : m-x+x = m := by omega
    nlinarith only [S,congrArg (fun a : ℕ => a*(m+x)) L]
  have dm : 2 ∣ m := dvd_pow_self 2 (by omega : t ≠ 0)
  have nq : q ≠ 2 := by
    rintro rfl
    have dy : 2 ∣ y := dvd_pow_self 2 (by positivity : 2^j ≠ 0)
    have mm := dvd_mul_of_dvd_left dm m
    have dx : 2 ∣ x*x := by omega
    have dp := Nat.prime_two.dvd_of_dvd_pow
      (show 2 ∣ p^(2^k) from (Nat.prime_two.dvd_mul.mp dx).elim id id)
    have P := ((Nat.dvd_prime hp).mp dp).resolve_left (by decide)
    subst p
    have sq (v : ℕ) : ((2:ℕ)^v)^2 % 3 = 1 := by
      rw [← pow_mul, Nat.mul_comm v 2,pow_mul,Nat.pow_mod (2^2)]
      norm_num
    have a := sq (2^k)
    have b := sq t
    change ((2:ℕ)^t)*2^t = (2^(2^k))*2^(2^k)+2^(2^j) at S
    rw [← pow_two,← pow_two] at S
    cases j with
    | zero => simp only [pow_zero,pow_one] at S; omega
    | succ j =>
      rw [pow_succ 2 j,pow_mul] at S
      have := sq (2^j)
      omega
  have one : m-x = 1 := by
    by_contra ne
    have l := factor203 _ _ q (2^j) (by omega : 1 < m-x) hq F
    have r := factor203 _ _ q (2^j) (by omega : 1 < m+x) hq
      ((Nat.mul_comm ..).trans F)
    have D := dvd_add l r
    rw [show m-x+(m+x) = 2*m by omega] at D
    have d : q ∣ 2 := (hq.dvd_mul.mp D).elim id (fun h => hq.dvd_of_dvd_pow
      (show q ∣ 2^t from h))
    exact nq (((Nat.dvd_prime Nat.prime_two).mp d).resolve_left hq.ne_one)
  rw [one,one_mul] at F
  by_cases h : t%2 = 0
  · apply mers203 (t/2) p (2^k) (by omega) hp
    rw [show t/2+t/2 = t by omega]
    change m = x+1
    omega
  · apply mers203 ((t+1)/2) q (2^j) (by omega) hq
    rw [show (t+1)/2+((t+1)/2) = t+1 by omega,pow_succ]
    change m*2 = y+1
    omega

theorem s203 (t p q i j : ℕ) (ht : 3 ≤ t) (hp : p.Prime) (hq : q.Prime)
    (E : 2^(t+t) = p^(2^i)+q^(2^j)) : i = 0 ∧ j = 0 := by
  cases i with
  | succ k => exact (higher203 t p q k j ht hp hq E).elim
  | zero =>
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ k => exact (higher203 t q p k 0 ht hq hp
        (E.trans (Nat.add_comm _ _))).elim

end MathResearch

namespace MathResearch

private theorem residues204 (x : ℕ) :
    (x^2 % 4 = 0 ∨ x^2 % 4 = 1) ∧
    (x^2 % 3 = 0 ∨ x^2 % 3 = 1) := by
  constructor
  · rw [Nat.pow_mod x]
    have := Nat.mod_lt x (by decide : 0 < 4)
    interval_cases r : x%4 <;> decide
  · rw [Nat.pow_mod x]
    have := Nat.mod_lt x (by decide : 0 < 3)
    interval_cases r : x%3 <;> decide

open OMA.S_oeis_a241927 in
theorem s204 (m : ℕ) (hm : Even m) (lo : 2 ≤ m) :
    (∃ p q k j : ℕ, p.Prime ∧ q.Prime ∧
      m^2 = p^(2^(k+1)) + q^(2^j)) ↔
    IsFermiDiracPrime (m-1) ∧ (2*m-1).Prime := by
  constructor
  · rintro ⟨p,q,k,j,hp,hq,E⟩
    let x := p^(2^k)
    have S : m^2 = x^2 + q^(2^j) := by
      simpa only [x,pow_succ 2 k,pow_mul] using E
    have J : j = 0 := by
      cases j with
      | zero => rfl
      | succ j =>
        rw [pow_succ 2 j,pow_mul] at S
        let y := q^(2^j)
        change m^2 = x^2 + y^2 at S
        obtain ⟨a,ha⟩ := hm
        have dm : 4 ∣ m^2 := ⟨a^2,by rw [ha]; ring⟩
        have A := (residues204 x).1
        have B := (residues204 y).1
        have force (b t : ℕ) (hb : b.Prime) (h : 2 ∣ (b^t)^2) : 2 = b :=
          ((Nat.dvd_prime hb).mp (Nat.prime_two.dvd_of_dvd_pow
            (Nat.prime_two.dvd_of_dvd_pow h))).resolve_left (by decide)
        have dx : 2 ∣ x^2 := by omega
        have dy : 2 ∣ y^2 := by omega
        have P := force p (2^k) hp dx
        have Q := force q (2^j) hq dy
        have sq (v : ℕ) : ((2:ℕ)^v)^2 % 3 = 1 := by
          rw [← pow_mul,Nat.mul_comm v 2,pow_mul,Nat.pow_mod (2^2)]
          norm_num
        have X : x^2%3 = 1 := by dsimp [x]; rw [← P]; exact sq _
        have Y : y^2%3 = 1 := by dsimp [y]; rw [← Q]; exact sq _
        have := (residues204 m).2
        omega
    subst j
    simp only [pow_zero,pow_one] at S
    have lt : x < m := by
      by_contra! h
      have := Nat.mul_le_mul h h
      rw [pow_two,pow_two] at S
      have := hq.pos
      omega
    have L : m-x+x = m := by omega
    have F : (m-x)*(m+x) = q := by
      nlinarith only [S,congrArg (fun z : ℕ => z*(m+x)) L]
    have d : m+x ∣ q := F ▸ dvd_mul_left _ _
    have eq := ((Nat.dvd_prime hq).mp d).resolve_left (by omega)
    have one : m-x = 1 := by
      by_contra ne
      have ge : 2 ≤ m-x := by omega
      have := Nat.mul_le_mul_right (m+x) ge
      omega
    exact ⟨⟨p,k,hp,show m-1 = x by omega⟩,by rwa [show 2*m-1 = q by omega]⟩
  · rintro ⟨⟨p,k,hp,H⟩,hq⟩
    refine ⟨p,2*m-1,k,0,hp,hq,?_⟩
    simp only [pow_zero,pow_one,pow_succ 2 k,pow_mul,← H]
    have L : m-1+1 = m := by omega
    have R : 2*m-1+1 = 2*m := by omega
    nlinarith only [congrArg (fun z : ℕ => z^2) L,L,R]

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927

private theorem geom216 (t : ℕ) (ht : 4 ≤ t) (k : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ t^(k+2) = (t-1)*a+1 := by
  have h : t-1+1 = t := by omega
  induction k with
  | zero =>
    refine ⟨t+1,by omega,?_⟩
    change t^2 = (t-1)*(t+1)+1
    nlinarith only [congrArg (fun z : ℕ => z*(t+1)) h]
  | succ k ih =>
    obtain ⟨a,ha,H⟩ := ih
    refine ⟨a*t+1,by nlinarith,?_⟩
    change t^((k+2)+1) = _
    rw [pow_succ,H]
    nlinarith only [h]

theorem s216 (t k : ℕ) (ht : 4 ≤ t) (he : Even t) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧
      (t^(k+2))^2 = a+b) ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (t^(k+2))^2 = p+q := by
  let m := t^(k+2)
  obtain ⟨a,ha,H⟩ := geom216 t ht k
  change m = (t-1)*a+1 at H
  have hd : 1 < t-1 := by omega
  have big := Nat.mul_le_mul_left (t-1) ha
  have lt : t-1 < m-1 := by omega
  obtain ⟨v,hv⟩ := he
  have four : 4 ∣ m := by
    refine ⟨t^k*v^2,?_⟩
    dsimp [m]
    rw [pow_add,hv]
    ring
  have ev : Even m := by
    obtain ⟨w,hw⟩ := four
    exact ⟨2*w,by omega⟩
  have no : ¬ IsFermiDiracPrime (m-1) := by
    rintro ⟨r,i,hr,E⟩
    cases i with
    | zero =>
      simp only [pow_zero,pow_one] at E
      have d : t-1 ∣ r := ⟨a,by omega⟩
      rcases (Nat.dvd_prime hr).mp d with z|z <;> omega
    | succ i =>
      rw [pow_succ 2 i,pow_mul] at E
      have sq := (residues204 (r^(2^i))).1
      omega
  have block := (s204 m ev (by omega)).mp
  constructor
  · rintro ⟨_,_,⟨p,i,hp,rfl⟩,⟨q,j,hq,rfl⟩,S⟩
    change m^2 = _ at S
    cases i with
    | succ i => exact (no (block ⟨p,q,i,j,hp,hq,S⟩).1).elim
    | zero =>
      cases j with
      | zero => exact ⟨p,q,hp,hq,by simpa [m] using S⟩
      | succ j =>
        exact (no (block ⟨q,p,j,0,hq,hp,S.trans (Nat.add_comm ..)⟩).1).elim
  · rintro ⟨p,q,hp,hq,S⟩
    exact ⟨p,q,⟨p,0,hp,by simp⟩,⟨q,0,hq,by simp⟩,S⟩

end MathResearch

namespace MathResearch

theorem s225 (B T : ℕ) :
    ∃ t > T, Even t ∧ ∃ c : ℕ, t^4 = c+c ∧
      ∀ d ≤ B, ∀ p e : ℕ, p.Prime → c+d ≠ p^e := by
  let F := (B+8).factorial
  let A := F*F*(T+1)
  let U := 8*(T+1)*(A^3+4*A^2+6*A+4)
  let c := 8*(A+1)^4
  have fp : 0 < F := Nat.factorial_pos _
  have big : T+1 ≤ A := by
    have h : 1 ≤ F*F := Nat.mul_pos fp fp
    simpa [A] using Nat.mul_le_mul_right (T+1) h
  have S : c = F*F*U+8 := by
    dsimp [c,U,A]
    ring
  refine ⟨2*(A+1),by omega,⟨A+1,by omega⟩,c,by dsimp [c]; ring,?_⟩
  intro d hd p e hp H
  let h := 8+d
  have hl : 2 ≤ h := by dsimp [h]; omega
  have df : h ∣ F := Nat.dvd_factorial (by omega) (by dsimp [h]; omega)
  obtain ⟨w,W⟩ := df
  have wp : 0 < w := by
    by_contra! hz
    simp [show w = 0 by omega] at W
    omega
  let v := w*w*U
  have vp : 0 < v := by dsimp [v,U]; positivity
  have hv : 0 < h*v := Nat.mul_pos (by omega) vp
  have fac : h*(h*v+1) = p^e := by
    calc
      h*(h*v+1) = F*F*U+h := by rw [W]; dsimp [v]; ring
      _ = c+d := by rw [S]; dsimp [h]; omega
      _ = p^e := H
  have l := factor203 h (h*v+1) p e (by omega) hp fac
  have r := factor203 (h*v+1) h p e (by omega) hp
    ((Nat.mul_comm ..).trans fac)
  have diff := Nat.dvd_sub r (dvd_mul_of_dvd_left l v)
  have one : p ∣ 1 := by simpa using diff
  exact hp.ne_one (Nat.dvd_one.mp one)

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927

theorem s227 (n : ℕ) (hn : 3 ∣ n) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b) ↔
    (∃ p b : ℕ, p.Prime ∧ p%3 = 2 ∧ IsFermiDiracPrime b ∧ n = p+b) ∨
    (∃ i j : ℕ, n = 3^(2^i) + 3^(2^j)) := by
  have prime_of_two (a : ℕ) (D : IsFermiDiracPrime a) (r : a%3 = 2) :
      a.Prime := by
    obtain ⟨p,k,hp,H⟩ := D
    cases k with
    | zero =>
      simpa only [H,pow_zero,pow_one] using hp
    | succ k =>
      rw [pow_succ 2 k,pow_mul] at H
      have := (residues204 (p^(2^k))).2
      omega
  have tower (a : ℕ) (D : IsFermiDiracPrime a) (r : 3 ∣ a) :
      ∃ k : ℕ, a = 3^(2^k) := by
    obtain ⟨p,k,hp,H⟩ := D
    rw [H] at r
    have e := ((Nat.dvd_prime hp).mp
      (Nat.prime_three.dvd_of_dvd_pow r)).resolve_left (by decide)
    exact ⟨k,by simpa only [e] using H⟩
  constructor
  · rintro ⟨a,b,A,B,E⟩
    by_cases ha : a%3 = 2
    · exact Or.inl ⟨a,b,prime_of_two a A ha,ha,B,E⟩
    by_cases hb : b%3 = 2
    · exact Or.inl ⟨b,a,prime_of_two b B hb,hb,A,E.trans (Nat.add_comm ..)⟩
    obtain ⟨i,I⟩ := tower a A (by omega)
    obtain ⟨j,J⟩ := tower b B (by omega)
    exact Or.inr ⟨i,j,by simpa only [I,J] using E⟩
  · rintro (⟨p,b,P,_,B,E⟩ | ⟨i,j,E⟩)
    · exact ⟨p,b,⟨p,0,P,by simp⟩,B,E⟩
    · exact ⟨_,_,⟨3,i,Nat.prime_three,rfl⟩,⟨3,j,Nat.prime_three,rfl⟩,E⟩

end MathResearch

namespace MathResearch

open OMA.S_oeis_a241927

private theorem strip235 (v e u w : ℕ) (hu : ¬ 3 ∣ u)
    (H : 3^v*u = 3^e*w) : e ≤ v := by
  by_contra! lt
  obtain ⟨d, D⟩ := Nat.exists_eq_add_of_le (show v+1 ≤ e by omega)
  have E : 3^v*u = 3^v*(3*(3^d*w)) := by
    calc
      _ = 3^e*w := H
      _ = _ := by rw [D,pow_add,pow_succ]; ring
  exact hu ⟨_,Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^v) E⟩

private theorem min235 (v u e f : ℕ) (hu : ¬ 3 ∣ u) (ef : e ≤ f)
    (H : 3^v*u = 3^e+3^f) : v = e := by
  obtain ⟨d,D⟩ := Nat.exists_eq_add_of_le ef
  let w := 1+(3:ℕ)^d
  have E : 3^v*u = 3^e*w := by
    rw [H,D,pow_add]
    dsimp [w]
    ring
  have hw : ¬ 3 ∣ w := by
    cases d with
    | zero => decide
    | succ d =>
      change ¬ 3 ∣ 1+3^(d+1)
      rw [pow_succ]
      omega
  exact Nat.le_antisymm (strip235 e v w u hw E.symm) (strip235 v e u w hu E)

theorem s235 (v u : ℕ) (hv : 0 < v) (hu : ¬ 3 ∣ u)
    (nonTower : ∀ i : ℕ, v ≠ 2^i) :
    (∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ 3^v*u = a+b) ↔
    ∃ p b : ℕ, p.Prime ∧ p%3 = 2 ∧ IsFermiDiracPrime b ∧ 3^v*u = p+b := by
  have dv : 3 ∣ 3^v*u :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : v ≠ 0)) _
  rw [s227 _ dv]
  constructor
  · rintro (good | ⟨i,j,H⟩)
    · exact good
    · rcases le_total (2^i : ℕ) (2^j) with h|h
      · exact (nonTower i (min235 _ _ _ _ hu h H)).elim
      · exact (nonTower j (min235 _ _ _ _ hu h (H.trans (Nat.add_comm ..)))).elim
  · exact Or.inl

end MathResearch

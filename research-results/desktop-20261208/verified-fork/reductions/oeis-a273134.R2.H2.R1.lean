import OMAReductions.R_oeis_a273134_R2

/-!
# A273134: only twice a splitting prime remains among even binary norms

If squarefree n=pq is a sum of two squares and p,q>2, then p and q are
each sums of two distinct positive squares. Composing their Gaussian
representations once with each sign gives two different unordered pairs
for n. Ordering each pair as y<z and taking x=w=0 gives two representations
counted by a(n). Thus every even squarefree binary-norm case of H2 is
settled except n=2p with p prime congruent to 1 modulo 4. The same argument
settles odd composite squarefree indices with no prime factor 3 modulo 4.
-/
namespace SunBinary
open OMA.S_oeis_a273134

lemma nonsquare {n t : ℕ} (sf : Squarefree n) (dv : t^2∣n) : t=1 :=
  Nat.isUnit_iff.mp (sf t (by simpa [pow_two] using dv))

lemma divisor_binary {n q : ℕ} (sf : Squarefree n) (hq : q∣n)
    (rep : ∃ a b : ℕ, n=a^2+b^2) : ∃ c d : ℕ, q=c^2+d^2 := by
  obtain ⟨a,b,he,hs⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mp rep
  have one := nonsquare sf (show a^2∣n from ⟨b,he⟩)
  rw [one] at he
  simp only [one_pow,one_mul] at he
  subst b
  exact Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (ZMod.isSquare_neg_one_of_dvd hq hs)

lemma nondegenerate {r a b : ℕ} (sf : Squarefree r) (big : 2<r) (h : r=a^2+b^2) :
    0<a ∧ 0<b ∧ a≠b := by
  refine ⟨?_,?_,?_⟩
  · by_contra! ha
    have e : a=0 := by omega
    have hc : r=b^2 := by simpa [e] using h
    have := nonsquare sf (show b^2∣r by rw [hc])
    subst b; omega
  · by_contra! hb
    have e : b=0 := by omega
    have hc : r=a^2 := by simpa [e] using h
    have := nonsquare sf (show a^2∣r by rw [hc])
    subst a; omega
  · rintro rfl
    have := nonsquare sf (show a^2∣r from ⟨2,by omega⟩)
    subst a; omega

lemma order_pair (u v : ℕ) {n : ℕ} (eqn : n=u^2+v^2) (ne : u≠v) :
    P n 0 (min u v) (max u v) 0 := by
  have run (s t : ℕ) (h : s<t) (he : n=s^2+t^2) : P n 0 s t 0 := by
    exact ⟨h,⟨10*(s+t),by ring⟩,by simpa using he.symm⟩
  rcases le_total u v with e|e
  · rw [min_eq_left e,max_eq_right e]
    exact run _ _ (by omega) eqn
  · rw [min_eq_right e,max_eq_left e]
    exact run _ _ (by omega) (by omega)

lemma bounded (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have b := Set.finite_Iic n
  refine (b.prod (b.prod (b.prod b))).subset ?_
  rintro ⟨x,y,z,w⟩ ⟨_,_,he⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  change x^2+y^2+z^2+w^2=n at he
  have h (t : ℕ) := Nat.le_self_pow (by decide : 2 ≠ 0) t
  have := h x; have := h y; have := h z; have := h w
  omega

lemma distinct_pairs (u v r s n : ℕ) (uv : n=u^2+v^2) (rs : n=r^2+s^2)
    (sf : Squarefree n) (big : 2<n) (ne₁ : r≠u) (ne₂ : r≠v) : 1<a n := by
  have p := order_pair u v uv (nondegenerate sf big uv).2.2
  have q := order_pair r s rs (nondegenerate sf big rs).2.2
  refine (Set.one_lt_ncard (bounded n)).mpr ⟨(0,min u v,max u v,0),p,(0,min r s,max r s,0),q,?_⟩
  intro eqn
  simp only [Prod.mk.injEq,true_and,and_true] at eqn
  rcases le_total u v with e|e <;> rcases le_total r s with f|f <;>
    omega

lemma compose {p q n : ℕ} (eqn : n=p*q) (sf : Squarefree n) (hp : 2<p) (hq : 2<q)
    (rep : ∃ a b : ℕ, n=a^2+b^2) : 1<a n := by
  have big : 2<n := by rw [eqn]; nlinarith
  have sf' : Squarefree (p*q) := eqn ▸ sf
  obtain ⟨a,b,ab⟩ := divisor_binary sf (eqn ▸ dvd_mul_right p q) rep
  obtain ⟨c,d,cd⟩ := divisor_binary sf (eqn ▸ dvd_mul_left q p) rep
  obtain ⟨ha,hb,ne⟩ := nondegenerate sf'.of_mul_left hp ab
  obtain ⟨hc,hd,nd⟩ := nondegenerate sf'.of_mul_right hq cd
  let U : ℤ := (a:ℤ)*c-b*d
  let V : ℤ := (a:ℤ)*d+b*c
  let R : ℤ := (a:ℤ)*c+b*d
  let S : ℤ := (a:ℤ)*d-b*c
  have norm₁ : (n:ℤ)=U^2+V^2 := by rw [eqn,ab,cd]; dsimp [U,V]; ring
  have norm₂ : (n:ℤ)=R^2+S^2 := by rw [eqn,ab,cd]; dsimp [R,S]; ring
  have transfer (i j : ℤ) (h : (n:ℤ)=i^2+j^2) : n=i.natAbs^2+j.natAbs^2 := by
    have e : (n:ℤ)=((i.natAbs^2+j.natAbs^2:ℕ):ℤ) := by push_cast; rwa [sq_abs,sq_abs]
    exact_mod_cast e
  apply distinct_pairs _ _ _ _ _ (transfer _ _ norm₁) (transfer _ _ norm₂) sf big
  · intro e
    have ea := congrArg (fun t : ℕ => (t:ℤ)^2) e
    push_cast at ea
    rw [sq_abs,sq_abs] at ea
    have hit : ((a:ℤ)*b)*(c*d)=0 := by dsimp [R,U] at ea; nlinarith only [ea]
    have : (0:ℤ)<((a:ℤ)*b)*(c*d) := by positivity
    omega
  · intro e
    have ra : 0≤R := by dsimp [R]; positivity
    have va : 0≤V := by dsimp [V]; positivity
    have ea := congrArg (fun t : ℕ => (t:ℤ)) e
    push_cast at ea
    rw [abs_of_nonneg ra,abs_of_nonneg va] at ea
    have hit : ((a:ℤ)-b)*(c-d)=0 := by dsimp [R,V] at ea; nlinarith only [ea]
    rcases mul_eq_zero.mp hit with h|h
    · exact ne (by exact_mod_cast sub_eq_zero.mp h)
    · exact nd (by exact_mod_cast sub_eq_zero.mp h)
end SunBinary

namespace OMA.R_oeis_a273134_R2_H2_R1
open OMA.S_oeis_a273134 SunBinary

def H1 : Prop := ∀ n : ℕ, 1024 ≤ n → n%2=1 → Squarefree n →
    (n.Prime ∨ ∃ p : ℕ, p.Prime ∧ p∣n ∧ p%4=3) → a n ≠ 1

def H2 : Prop := ∀ p : ℕ, 512 ≤ p → p.Prime → p%4=1 → a (2*p) ≠ 1

lemma split_composite {m : ℕ} (hm : 1 < m) (ho : m%2=1) (np : ¬m.Prime) :
    ∃ p q : ℕ, m=p*q ∧ 2<p ∧ 2<q := by
  obtain ⟨p,hp,q,eqn⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
  have gt : 2<p := by
    rcases hp.eq_two_or_odd with h|h
    · rw [h] at eqn; omega
    · have := hp.two_le; omega
  have q0 : q ≠ 0 := by intro eq; simp [eq] at eqn; omega
  have q1 : q ≠ 1 := by intro eq; simp [eq] at eqn; exact np (eqn ▸ hp)
  have q2 : q ≠ 2 := by intro eq; rw [eq] at eqn; omega
  exact ⟨p,q,eqn,gt,by omega⟩

theorem necessary (orig : OMA.R_oeis_a273134_R2.H2) : H1 ∧ H2 := by
  refine ⟨fun n big ho sf _ => orig n big (Or.inl ho) sf,?_⟩
  intro p big hp md
  have cp : Nat.Coprime 2 p := Nat.coprime_two_left.mpr ⟨p/2,by omega⟩
  have sf : Squarefree (2*p) := (Nat.squarefree_mul cp).mpr ⟨Nat.prime_two.prime.squarefree,hp.prime.squarefree⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,h⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  exact orig (2*p) (by omega) (Or.inr ⟨by omega,u,v,by omega⟩) sf

theorem main : H1 → H2 → OMA.R_oeis_a273134_R2.H2 := by
  intro h₁ h₂ n big dom sf
  rcases dom with odd|⟨even,u,v,uv⟩
  · by_cases branch : n.Prime ∨ ∃ p : ℕ, p.Prime ∧ p∣n ∧ p%4=3
    · exact h₁ n big odd sf branch
    obtain ⟨p,q,eqn,hp,hq⟩ := split_composite (by omega) odd (fun e => branch (Or.inl e))
    have binary : ∃ i j : ℕ, n=i^2+j^2 := by
      apply Nat.eq_sq_add_sq_iff.mpr
      intro r hr md
      have := Nat.mem_primeFactors.mp hr
      exact False.elim (branch (Or.inr ⟨r,this.1,this.2.1,md⟩))
    have := compose eqn sf hp hq binary
    omega
  · let m := n/2
    have eqn : n=2*m := by dsimp [m]; omega
    have odd : m%2=1 := by omega
    have binary : m=u^2+v^2 := uv.symm
    by_cases isprime : m.Prime
    · have qmod (t : ℕ) : t^2%4=0 ∨ t^2%4=1 := by
        rw [Nat.pow_mod]
        have : t%4<4 := Nat.mod_lt _ (by decide)
        interval_cases t%4 <;> decide
      have := qmod u; have := qmod v
      simpa only [eqn] using h₂ m (by omega) isprime (by omega)
    · obtain ⟨p,q,hp,pp,qq⟩ := split_composite (by omega) odd isprime
      have h : n=p*(2*q) := by rw [eqn,hp]; ring
      have full : ∃ i j : ℕ, n=i^2+j^2 := by
        rw [eqn]
        exact Nat.sq_add_sq_mul (by decide : 2=1^2+1^2) binary
      have := compose h sf pp (by omega) full
      omega
end OMA.R_oeis_a273134_R2_H2_R1

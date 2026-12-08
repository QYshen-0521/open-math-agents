import OMAReductions.R_oeis_a273134_R2_H2_R1
/-!
# Conditional transfer of the published Gauss–Watkins bound to A273134

Gauss's three-square formula and Watkins's Table 4 imply that squarefree
m congruent to 1 or 2 modulo 4 with 4m > 1555 has over 48 ordered signed
representations by three squares. This file proves the entire transfer from
that numerical hypothesis to the remaining nonexceptional branch R2.H2.
The numerical hypothesis is a parameter. See the accompanying proof note.
-/
namespace SunRep
open OMA.S_oeis_a273134
lemma bounded (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have b := Set.finite_Iic n
  refine (b.prod (b.prod (b.prod b))).subset ?_
  rintro ⟨x,y,z,w⟩ ⟨_,_,he⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  change x^2+y^2+z^2+w^2=n at he
  have h (t : ℕ) := Nat.le_self_pow (by decide : 2 ≠ 0) t
  have := h x
  have := h y
  have := h z
  have := h w
  omega

lemma diag {n x y z : ℕ} (hy : y<z) (he : 2*x^2+y^2+z^2=n) : P n x y z x := by
  refine ⟨hy,⟨10*(x+y+z+x),by ring⟩,by omega⟩

lemma from_three (r s t : ℕ) (hs : 0<s) (ht : 0<t) :
    ∃ y z, P (2*(r^2+s^2+t^2)) r y z r := by
  by_cases e : s≤t
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le e
    exact ⟨j,s+(s+j),diag (by omega) (by ring)⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ s by omega)
    exact ⟨j,t+(t+j),diag (by omega) (by ring)⟩

lemma two_diagonal {r s t m : ℕ} (h : r^2+s^2+t^2=m) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (hne : r≠s ∨ r≠t ∨ s≠t) : 1<a (2*m) := by
  have first (i j k : ℕ) (hv : i^2+j^2+k^2=m) (hj : 0<j) (hk : 0<k) :
      ∃ y z, P (2*m) i y z i := hv ▸ from_three i j k hj hk
  have pair (i j : ℕ) (e : i≠j) (pi : ∃ y z, P (2*m) i y z i)
      (pj : ∃ y z, P (2*m) j y z j) : 1<a (2*m) := by
    obtain ⟨b,c,pa⟩ := pi
    obtain ⟨d,f,pb⟩ := pj
    exact (Set.one_lt_ncard (bounded _)).mpr ⟨(i,b,c,i),pa,(j,d,f,j),pb,fun h => e (congrArg Prod.fst h)⟩
  have p := first r s t h hs ht
  have q := first s r t (by omega) hr ht
  have w := first t r s (by omega) hr hs
  rcases hne with e|e|e
  · exact pair _ _ e p q
  · exact pair _ _ e p w
  · exact pair _ _ e q w

lemma odd_layout (m a b c : ℕ) (hm : m%2=1) (h : a^2+b^2+c^2=2*m) :
    (a%2=0 ∧ b%2=1 ∧ c%2=1) ∨ (b%2=0 ∧ a%2=1 ∧ c%2=1) ∨
    (c%2=0 ∧ a%2=1 ∧ b%2=1) := by
  have par (t : ℕ) : (t%2=0 ∧ t^2%4=0) ∨ (t%2=1 ∧ t^2%4=1) := by
    rw [Nat.pow_mod]
    have : t%4<4 := Nat.mod_lt _ (by decide)
    interval_cases e : t%4 <;> omega
  rcases par a with ha|ha <;> rcases par b with hb|hb <;> rcases par c with hc|hc <;> omega


end SunRep
namespace SunOrbit
abbrev Triple := ℤ × ℤ × ℤ
noncomputable def r3 (m : ℕ) : ℕ := Set.ncard {v : Triple | v.1^2+v.2.1^2+v.2.2^2=(m:ℤ)}
def box (a b c : ℕ) : List Triple :=
  [(a:ℤ),-a].flatMap fun x => [(b:ℤ),-b].flatMap fun y => [(c:ℤ),-c].map fun z => (x,y,z)
def signed (v : List ℕ) : List Triple := match v with
  | [a,b,c] => box a b c
  | _ => []
def orb (a b c : ℕ) : List Triple := [a,b,c].permutations.flatMap signed
lemma size (a b c : ℕ) : (orb a b c).length=48 := by
  have sz (v : List ℕ) (hv : v∈[a,b,c].permutations) : (signed v).length=8 := by
    have e := (List.mem_permutations.mp hv).length_eq
    rcases v with _|⟨i,v⟩ <;> try simp at e
    rcases v with _|⟨j,v⟩ <;> try simp at e
    rcases v with _|⟨k,v⟩ <;> try simp at e
    rcases v with _|⟨l,v⟩
    · rfl
    · simp at e
  rw [orb,List.length_flatMap]
  have eqn : ([a,b,c].permutations.map fun v => (signed v).length) =
      ([a,b,c].permutations.map fun _ => 8) := List.map_congr_left sz
  rw [eqn]
  simp [List.length_permutations,Nat.factorial]
 
lemma member {x y z : ℤ} {a b c : ℕ}
    (hp : [x.natAbs,y.natAbs,z.natAbs].Perm [a,b,c]) : (x,y,z) ∈ orb a b c := by
  apply List.mem_flatMap.mpr
  refine ⟨[x.natAbs,y.natAbs,z.natAbs],List.mem_permutations.mpr hp,?_⟩
  have sig (q : ℤ) : q∈[(q.natAbs:ℤ),-q.natAbs] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Int.natCast_natAbs]
    rcases le_total 0 q with h|h
    · exact Or.inl (abs_of_nonneg h).symm
    · exact Or.inr (by rw [abs_of_nonpos h,neg_neg])
  exact List.mem_flatMap.mpr ⟨x,sig x,List.mem_flatMap.mpr ⟨y,sig y,List.mem_map.mpr ⟨z,sig z,rfl⟩⟩⟩

lemma at_most {m a b c : ℕ}
    (h : ∀ i j k : ℕ, i^2+j^2+k^2=m → [i,j,k].Perm [a,b,c]) : r3 m ≤ 48 := by
  let S := (orb a b c).toFinset
  have sub : {v : Triple | v.1^2+v.2.1^2+v.2.2^2=(m:ℤ)} ⊆ (↑S : Set Triple) := by
    rintro ⟨x,y,z⟩ hp
    change x^2+y^2+z^2=(m:ℤ) at hp
    have q : ((x.natAbs^2+y.natAbs^2+z.natAbs^2:ℕ):ℤ)=m := by push_cast; rwa [sq_abs,sq_abs,sq_abs]
    exact List.mem_toFinset.mpr (member (h _ _ _ (by exact_mod_cast q)))
  calc r3 m ≤ (↑S : Set Triple).ncard := Set.ncard_le_ncard sub
       _ = S.card := Set.ncard_coe_finset S
       _ ≤ _ := List.toFinset_card_le _
       _ = 48 := size a b c
end SunOrbit
namespace SunOrbit
open SunRep OMA.S_oeis_a273134

lemma unique_tuple {n : ℕ} (single : a n=1) :
    ∃ X Y Z : ℕ, ∀ x y z : ℕ, P n x y z x → x=X ∧ y=Y ∧ z=Z := by
  obtain ⟨⟨X,Y,Z,W⟩,he⟩ := Set.ncard_eq_one.mp single
  refine ⟨X,Y,Z,?_⟩
  intro x y z h
  have mem : (x,y,z,x)∈{u : ℕ × ℕ × ℕ × ℕ | P n u.1 u.2.1 u.2.2.1 u.2.2.2} := h
  rw [he,Set.mem_singleton_iff] at mem
  simp only [Prod.mk.injEq] at mem
  tauto

lemma cycle (i j k : ℕ) : [i,j,k].Perm [k,i,j] :=
  ((List.Perm.swap k j []).cons i).trans (List.Perm.swap k i [j])

lemma odd_bound {n : ℕ} (odd : n%2=1) (single : a n=1) : r3 (2*n) ≤ 48 := by
  obtain ⟨X,Y,Z,uniq⟩ := unique_tuple single
  apply at_most (a:=2*X) (b:=Z-Y) (c:=Z+Y)
  intro a b c he
  have make (i j k : ℕ) (h : i^2+j^2+k^2=2*n) (hi : i%2=0) (hj : j%2=1) (hk : k%2=1) :
      [i,j,k].Perm [2*X,Z-Y,Z+Y] := by
    obtain ⟨r,rfl⟩ : ∃ r, i=2*r := ⟨i/2,by omega⟩
    obtain ⟨s,rfl⟩ : ∃ s, j=2*s+1 := ⟨j/2,by omega⟩
    obtain ⟨t,rfl⟩ : ∃ t, k=2*t+1 := ⟨k/2,by omega⟩
    by_cases e : s≤t
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le e
      obtain ⟨er,ey,ez⟩ := uniq r v (s+(s+v)+1) (diag (by omega) (by nlinarith only [h]))
      have e₁ : Z-Y=2*s+1 := by omega
      have e₂ : Z+Y=2*(s+v)+1 := by omega
      rw [←er,e₁,e₂]
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ s by omega)
      obtain ⟨er,ey,ez⟩ := uniq r v (t+(t+v)+1) (diag (by omega) (by nlinarith only [h]))
      have e₁ : Z-Y=2*t+1 := by omega
      have e₂ : Z+Y=2*(t+v)+1 := by omega
      rw [←er,e₁,e₂]
      exact (List.Perm.swap _ _ []).cons _
  rcases odd_layout _ _ _ _ odd he with ⟨j,k,l⟩ | ⟨j,k,l⟩ | ⟨j,k,l⟩
  · exact make a b c he j k l
  · exact (List.Perm.swap _ _ _).trans (make b a c (by omega) j k l)
  · exact (cycle a b c).trans (make c a b (by omega) j k l)

lemma even_bound {p : ℕ} (hp : p.Prime) (big : 3<p) (single : a (2*p)=1) : r3 p ≤ 48 := by
  obtain ⟨X,Y,Z,uniq⟩ := unique_tuple single
  apply at_most (a:=0) (b:=(Z-Y)/2) (c:=(Z+Y)/2)
  intro a b c he
  have ns (t : ℕ) : t^2≠p := by
    intro ht
    have dv : t∣p := ⟨t,by rw [←ht,pow_two]⟩
    rcases (Nat.dvd_prime hp).mp dv with e | e
    · subst t; simp [hp.ne_one.symm] at ht
    · subst t; nlinarith [hp.two_le]
  have make (j k : ℕ) (h : j^2+k^2=p) : [0,j,k].Perm [0,(Z-Y)/2,(Z+Y)/2] := by
    have hj : 0<j := by
      by_contra! ba
      have e : j=0 := by omega
      exact ns k (by simpa [e] using h)
    have hk : 0<k := by
      by_contra! ba
      have e : k=0 := by omega
      exact ns j (by simpa [e] using h)
    by_cases e : j≤k
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le e
      obtain ⟨_,ey,ez⟩ := uniq 0 v (j+(j+v)) (diag (by omega) (by rw [←h]; ring))
      rw [show (Z-Y)/2=j by omega,show (Z+Y)/2=j+v by omega]
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
      obtain ⟨_,ey,ez⟩ := uniq 0 v (k+(k+v)) (diag (by omega) (by rw [←h]; ring))
      rw [show (Z-Y)/2=k by omega,show (Z+Y)/2=k+v by omega]
      exact (List.Perm.swap _ _ []).cons _
  by_cases ha : a=0
  · subst a; exact make b c (by simpa using he)
  by_cases hb : b=0
  · subst b; exact (List.Perm.swap _ _ _).trans (make a c (by simpa using he))
  by_cases hc : c=0
  · subst c; exact (cycle a b 0).trans (make a b (by simpa using he))
  have neq : a≠b ∨ a≠c ∨ b≠c := by
    by_contra! h
    have eqn : 3∣p := ⟨a^2,by obtain ⟨e,f,g⟩ := h; rw [←e,←f] at he; omega⟩
    rcases (Nat.dvd_prime hp).mp eqn with e|e <;> omega
  have := two_diagonal he (by omega) (by omega) (by omega) neq
  omega

theorem large_odd {n : ℕ} (odd : n%2=1) (bound : 48<r3 (2*n)) : a n≠1 := by
  intro eqn; have := odd_bound odd eqn; omega

theorem twice_prime {p : ℕ} (hp : p.Prime) (big : 3<p) (bound : 48<r3 p) : a (2*p)≠1 := by
  intro eqn; have := even_bound hp big eqn; omega
end SunOrbit
namespace SunOrbit
/-- The numerical consequence of Gauss's primitive three-square formula and
Watkins's classification (Table 4). This parameter remains external to Lean. -/
theorem class_number_bound_suffices
    (published : ∀ m : ℕ, Squarefree m → (m%4=1 ∨ m%4=2) → 1555 < 4*m → 48<r3 m) :
    OMA.R_oeis_a273134_R2.H2 := by
  apply OMA.R_oeis_a273134_R2_H2_R1.main
  · intro n big odd squarefree _
    have cop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr ⟨n/2,by omega⟩
    have sf : Squarefree (2*n) := (Nat.squarefree_mul cop).mpr ⟨Nat.prime_two.prime.squarefree,squarefree⟩
    exact large_odd odd (published (2*n) sf (Or.inr (by omega)) (by omega))
  · intro p big prime residue
    exact twice_prime prime (by omega) (published p prime.prime.squarefree (Or.inl residue) (by omega))
end SunOrbit
#print axioms SunOrbit.class_number_bound_suffices

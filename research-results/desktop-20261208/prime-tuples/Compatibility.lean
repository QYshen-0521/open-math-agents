import OMAStatements.S_oeis_a387385
import OMAStatements.S_oeis_a354499

/-! A consequence relating the two current site statements. An admissible prime
tuple can be shifted arbitrarily far if every admissible tuple occurs once.
The translated odd-square patterns then give unbounded initial prime runs. -/
namespace TupleCompatibility
open OMA.S_oeis_a387385

private theorem omitted {s : List ℕ} {q : ℕ} (hs : s.length < q) :
    ∃ r < q, ∀ x ∈ s, x % q ≠ r := by
  classical
  by_contra! bad
  have sub : Finset.range q ⊆ (s.map (· % q)).toFinset := by
    intro r hr
    obtain ⟨x,hx,eq⟩ := bad r (Finset.mem_range.mp hr)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,eq⟩)
  have card := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  simp at card
  omega

private theorem zeroMem (xs : List ℕ) : 0 ∈ cumSums xs := by cases xs <;> simp [cumSums]

theorem arbitrarily_far (all : type_of% @OMA.S_oeis_a387385.main) (xs : List ℕ)
    (pos : ∀ x ∈ xs, 0 < x) (adm : Admissible (cumSums xs)) (B : ℕ) :
    ∃ p > B, p.Prime ∧ ∀ x ∈ cumSums xs, (p+x).Prime := by
  let m := (cumSums xs).length+1
  let y := m.factorial*(B+1)
  have yl : B < y := by
    have one := Nat.factorial_pos m
    have l := Nat.mul_le_mul_right (B+1) one
    dsimp only [y]
    omega
  have ad : Admissible (cumSums (y::xs)) := by
    intro q qp
    by_cases small : q ≤ m
    · obtain ⟨r,hr,miss⟩ := adm q qp
      have dvd : q ∣ y := dvd_mul_of_dvd_left (Nat.dvd_factorial qp.pos small) _
      refine ⟨r,hr,?_⟩
      intro x hx
      simp only [cumSums, List.mem_cons,List.mem_map] at hx
      rcases hx with rfl | ⟨s,hs,rfl⟩
      · exact miss 0 (zeroMem xs)
      · simpa [Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd] using miss s hs
    · apply omitted
      simpa [cumSums,m] using (Nat.lt_of_not_ge small)
  obtain ⟨p,_,hp⟩ := all (y::xs) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · omega
    · exact pos _ h) ad
  have prime (x) (hx : x ∈ cumSums xs) : (p+(x+y)).Prime := by
    apply hp
    simp only [cumSums,List.mem_cons,List.mem_map]
    exact .inr ⟨x,hx,rfl⟩
  refine ⟨p+y,by omega,by simpa using prime 0 (zeroMem xs),?_⟩
  intro x hx
  simpa only [Nat.add_assoc,Nat.add_comm y x] using prime x hx

private def f (i : ℕ) := 4*i*(i+1)

private def gaps : ℕ → List ℕ
  | 0 => []
  | n+1 => gaps n ++ [8*(n+1)]

private theorem gap_sum (n : ℕ) : (gaps n).sum = f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gaps,List.sum_append,List.sum_singleton,ih]; unfold f; ring

private theorem accum_append (xs : List ℕ) (b : ℕ) :
    cumSums (xs ++ [b]) = cumSums xs ++ [xs.sum+b] := by
  induction xs with
  | nil => simp [cumSums]
  | cons a xs ih =>
    simp only [List.cons_append,cumSums,ih,List.map_append,List.map_cons,List.map_nil,
      List.sum_cons]
    congr 3 <;> omega

private theorem offset (n s : ℕ) :
    s ∈ cumSums (gaps n) ↔ ∃ i ≤ n, s = f i := by
  induction n with
  | zero => simp [gaps,cumSums,f]
  | succ n ih =>
    simp only [gaps,accum_append,List.mem_append,List.mem_singleton,ih,gap_sum]
    have e : f n+8*(n+1)=f (n+1) := by unfold f;ring
    rw [e]
    constructor
    · rintro (⟨i,hi,rfl⟩|rfl)
      · exact ⟨_,by omega,rfl⟩
      · exact ⟨_,le_rfl,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      by_cases eq : i=n+1
      · exact .inr (congrArg f eq)
      · exact .inl ⟨_,by omega,rfl⟩

private theorem gaps_pos (n : ℕ) : ∀ x ∈ gaps n, 0 < x := by
  induction n with
  | zero => simp [gaps]
  | succ n ih =>
    intro x hx
    simp only [gaps,List.mem_append,List.mem_singleton] at hx
    rcases hx with hx|rfl
    · exact ih x hx
    · omega

private theorem odd_squares_admissible (n : ℕ) : Admissible (cumSums (gaps n)) := by
  classical
  intro q qp
  by_cases two : q=2
  · subst q
    refine ⟨1,by decide,?_⟩
    intro s hs
    obtain ⟨i,_,rfl⟩ := (offset n s).mp hs
    simp [f,Nat.mul_mod]
  have gt : 2 < q := lt_of_le_of_ne qp.two_le (Ne.symm two)
  have : NeZero q := ⟨qp.ne_zero⟩
  let ψ : ZMod q → ZMod q := fun x => x^2-1
  have ni : ¬ Function.Injective ψ := by
    intro hinj
    have eq : (1 : ZMod q) = -1 := hinj (show ψ 1 = ψ (-1) by simp [ψ])
    have eq' : (2 : ZMod q) = 0 := by linear_combination eq
    have eqn : ((2 : ℕ) : ZMod q) = 0 := by simpa using eq'
    have hv := congrArg ZMod.val eqn
    rw [ZMod.val_natCast_of_lt gt,ZMod.val_zero] at hv
    omega
  have ns : ¬ Function.Surjective ψ := fun sur => ni (Finite.injective_iff_surjective.mpr sur)
  unfold Function.Surjective at ns
  push Not at ns
  obtain ⟨y,hy⟩ := ns
  refine ⟨y.val,ZMod.val_lt y,?_⟩
  intro s hs he
  obtain ⟨i,_,rfl⟩ := (offset n s).mp hs
  apply hy (2*(i:ZMod q)+1)
  have eq : ((f i : ℕ) : ZMod q) = y := by
    apply ZMod.val_injective
    simpa only [ZMod.val_natCast] using he
  calc
    ψ (2*(i:ZMod q)+1) = ((f i : ℕ) : ZMod q) := by simp [ψ,f];ring
    _ = y := eq

theorem unbounded_runs (all : type_of% @OMA.S_oeis_a387385.main) :
    ∀ B K : ℕ, ∃ n > B, K < OMA.S_oeis_a354499.a n := by
  intro B K
  obtain ⟨p,plt,pp,hit⟩ := arbitrarily_far all (gaps K) (gaps_pos K)
    (odd_squares_admissible K) (2*B+2)
  obtain ⟨n,hn⟩ := pp.odd_of_ne_two (by omega)
  have eq : p=2*n+1 := by omega
  have prime (i : ℕ) (hi : i≤K) : ((2*i+1)^2+2*n).Prime := by
    have h := hit (f i) ((offset K _).mpr ⟨i,hi,rfl⟩)
    convert h using 1
    rw [eq];unfold f;ring
  have nonempty : ({k : ℕ | ¬ ((2*k+1)^2+2*n).Prime} : Set ℕ).Nonempty := by
    refine ⟨p,?_⟩
    have e : (2*p+1)^2+2*n = p*(4*p+5) := by rw [eq];ring
    change ¬ ((2*p+1)^2+2*n).Prime
    rw [e]
    exact Nat.not_prime_mul (by omega) (by omega)
  refine ⟨n,by omega,?_⟩
  by_contra! bad
  exact (Nat.sInf_mem nonempty) (prime _ bad)

theorem incompatible :
    ¬ ((type_of% @OMA.S_oeis_a387385.main) ∧ (type_of% @OMA.S_oeis_a354499.main)) := by
  rintro ⟨tuples,runs⟩
  obtain ⟨n,hn,large⟩ := unbounded_runs tuples 0 18
  have := runs.1 n (by omega)
  omega

end TupleCompatibility

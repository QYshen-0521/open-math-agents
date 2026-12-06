import OMAStatements.S_mo_495426
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Independent distances and uniform reconstruction

Source: https://mathoverflow.net/questions/495426 (Manfred Weis)
Credit: @QYshen-0521
The construction uses elementary trilateration and the reflection
obstruction noted by Jack Edward Tisdell in the source comments.
-/

namespace PlanarFree
open OMA.S_mo_495426
open Set
variable {n r : ℕ} {α : Type}

private theorem flip (p q : Pt) : dsq p q = dsq q p := by unfold dsq; ring

private theorem positive {p q : Pt} (h : p ≠ q) : 0 < dsq p q := by
  unfold dsq
  by_cases he : p.1 = q.1
  · have hd : p.2 - q.2 ≠ 0 := fun h' => h (Prod.ext he (sub_eq_zero.mp h'))
    positivity
  · have hd := sub_ne_zero.mpr he
    positivity

private abbrev Parameters (r : ℕ) := ℝ × (Fin r → ℝ) × (Fin r → ℝ)

private def frame {r} (z : Parameters r) : Fin (r + 2) → Pt :=
  Fin.cons (0, 0) (Fin.cons (z.1, 0) (fun i => (z.2.1 i, z.2.2 i)))

private theorem normalized (p : Fin (r + 2) → Pt) (hp : Function.Injective p) :
    ∃ z : Parameters r, 0 < z.1 ∧
      ∀ i j, dsq (frame z i) (frame z j) = dsq (p i) (p j) := by
  let u := (p 1).1 - (p 0).1
  let v := (p 1).2 - (p 0).2
  have h : 0 < u ^ 2 + v ^ 2 := positive (hp.ne (by simp : (1 : Fin (r + 2)) ≠ 0))
  let c := Real.sqrt (u ^ 2 + v ^ 2)
  have hc : 0 < c := Real.sqrt_pos.mpr h
  have hc' : c ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt h.le
  let g := fun a : Pt =>
    ((u * (a.1 - (p 0).1) + v * (a.2 - (p 0).2)) / c,
     (u * (a.2 - (p 0).2) - v * (a.1 - (p 0).1)) / c)
  have he (a b : Pt) : dsq (g a) (g b) = dsq a b := by
    dsimp [dsq, g]
    field_simp
    linear_combination -((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * hc'
  let z : Parameters r := (c, fun i => (g (p i.succ.succ)).1, fun i => (g (p i.succ.succ)).2)
  have hf : ∀ i, frame z i = g (p i) := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => ?_))
    · simp [frame, g]
    · change (c, 0) = ((u * u + v * v) / c, (u * v - v * u) / c)
      apply Prod.ext <;> dsimp
      · apply (eq_div_iff hc.ne').mpr
        nlinarith only [hc']
      · ring
    · simp [frame, z]
  exact ⟨z, hc, fun i j => by rw [hf, hf, he]⟩

private theorem smoothAt (i : Fin (r + 2)) :
    ContDiff ℝ 1 (fun z : Parameters r => frame z i) := by
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => ?_)) <;>
    simp only [frame, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

-- The normalized polynomial distance map has image of Hausdorff dimension
-- at most that of its parameter space. An open set has full dimension.
private theorem dimension [Fintype α] (e : α → Fin (r + 2) × Fin (r + 2))
    (hf : Free e) : Fintype.card α ≤ 2 * (r + 2) - 3 := by
  let f := fun z : Parameters r => lengths e (frame z)
  have hs : ContDiff ℝ 1 f := by
    apply contDiff_pi.mpr
    intro i
    have h := smoothAt (e i).1
    have h' := smoothAt (e i).2
    unfold f lengths dsq
    fun_prop
  have hi : (interior (range f)).Nonempty := by
    apply Set.Nonempty.mono _ hf
    apply interior_mono
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, _, hz⟩ := normalized p hp
    exact ⟨z, funext fun i => hz _ _⟩
  have hb := hs.dimH_range_le
  rw [Real.dimH_of_nonempty_interior hi] at hb
  have hd : Module.finrank ℝ (α → ℝ) ≤ Module.finrank ℝ (Parameters r) := by
    exact_mod_cast hb
  simp [Parameters, Module.finrank_prod] at hd
  omega

private theorem dim_small [Fintype α] (e : α → Fin n × Fin n) (hn : n ≤ 1)
    (hf : Free e) : Fintype.card α ≤ 2 * n - 3 := by
  have hz : (interior ({0} : Set (α → ℝ))).Nonempty := by
    apply Set.Nonempty.mono _ hf
    apply interior_mono
    rintro _ ⟨p, _, rfl⟩
    rw [mem_singleton_iff]
    funext i
    have he : (e i).1 = (e i).2 := by apply Fin.ext; omega
    simp [lengths, he, dsq]
  have h := Real.dimH_of_nonempty_interior hz
  simp at h
  have hh : 0 = Fintype.card α := by exact_mod_cast h
  omega

private theorem dimension_all [Fintype α] (e : α → Fin n × Fin n)
    (hf : Free e) : Fintype.card α ≤ 2 * n - 3 := by
  rcases n with _|_|n
  · exact dim_small e (by omega) hf
  · exact dim_small e (by omega) hf
  · exact dimension e hf

-- Put all points except the two endpoints of a missing edge on a line.
-- Reflect one endpoint. Distinct abscissas rule out collisions.
private theorem all_edges (e : α → Fin n × Fin n) : Determines e ↔ Covers e := by
  constructor
  · intro h i j hij
    by_contra! he
    let p : ℝ → Fin n → Pt :=
      fun t k => ((k.val : ℝ), if k = i then t else if k = j then 1 else 0)
    have hp (t) : Function.Injective (p t) := by
      intro a b hab
      have hd := congrArg Prod.fst hab
      change (a.val : ℝ) = b.val at hd
      apply Fin.ext
      exact_mod_cast hd
    have H : lengths e (p 1) = lengths e (p (-1)) := by
      funext k
      obtain ⟨ha, hb⟩ := he k
      have ha' : (e k).1 = i → (e k).2 ≠ j := fun h₁ h₂ => ha (Prod.ext h₁ h₂)
      have hb' : (e k).2 = i → (e k).1 ≠ j := fun h₁ h₂ => hb (Prod.ext h₂ h₁)
      by_cases h₁ : (e k).1 = i
      · by_cases h₂ : (e k).2 = i
        · simp [lengths, p, dsq, h₁, h₂]
        · simp [lengths, p, dsq, h₁, h₂, ha' h₁]
      by_cases h₂ : (e k).2 = i
      · simp [lengths, p, dsq, h₁, h₂, hb' h₂]
      · simp [lengths, p, dsq, h₁, h₂]
    have hh := h (p 1) (p (-1)) (hp _) (hp _) H i j
    norm_num [dsq, p, hij.symm] at hh
  · intro h p q _ _ he i j
    by_cases hi : i = j
    · simp [dsq, hi]
    obtain ⟨k, hk | hk⟩ := h i j hi
    · simpa [lengths, hk] using congrFun he k
    · rw [flip (p i), flip (q i)]
      simpa [lengths, hk] using congrFun he k

private theorem edges_lower [Fintype α] (e : α → Fin n × Fin n) (h : Covers e) :
    n.choose 2 ≤ Fintype.card α := by
  let U := (Finset.univ : Finset (Fin n)).powersetCard 2
  let f := fun k => ({(e k).1, (e k).2} : Finset (Fin n))
  have hi : U ⊆ Finset.univ.image f := by
    intro s hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    obtain ⟨k, hk⟩ := h a b hab
    refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
    rcases hk with hk | hk
    · simp [f, hk]
    · simp [f, hk, Finset.pair_comm]
  simpa [U] using (Finset.card_le_card hi).trans Finset.card_image_le

private theorem count_strict {n : ℕ} (hn : 4 ≤ n) : 2 * n - 3 < n.choose 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    change 2 * (n + 1) - 3 < n + n.choose 2
    omega

private abbrev Values (r : ℕ) := Option (Bool × Fin r) → ℝ
private def leftD (d : Values r) (i : Fin r) := d (some (false, i))
private def rightD (d : Values r) (i : Fin r) := d (some (true, i))

-- Strict triangle inequalities give positive heights. Distinct distances
-- to the first anchor keep the reconstructed points apart.
private def domain (r : ℕ) : Set (Values r) :=
  {d | 0 < d none ∧
    (∀ i, (d none + leftD d i - rightD d i) ^ 2 < 4 * d none * leftD d i) ∧
    (∀ i j, i ≠ j → leftD d i ≠ leftD d j)}

private theorem domain_open (r : ℕ) : IsOpen (domain r) := by
  unfold domain leftD rightD
  simp only [ofPred_and, ofPred_forall]
  refine (isOpen_lt continuous_const (continuous_apply _)).inter
    ((isOpen_iInter_of_finite fun i => ?_).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => ?_))
  · apply isOpen_lt <;> fun_prop
  · exact isOpen_ne_fun (continuous_apply _) (continuous_apply _)

private theorem domain_nonempty (r : ℕ) : (domain r).Nonempty := by
  let d : Values r := fun k => match k with
    | none => 1
    | some (b, i) => (i.val : ℝ) + if b then 2 else 1
  refine ⟨d, zero_lt_one, fun i => ?_, fun i j hij => ?_⟩
  · change (1 + (i.val + 1 : ℝ) - (i.val + 2 : ℝ)) ^ 2 < 4 * 1 * ((i.val : ℝ) + 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
  · intro he
    change (i.val : ℝ) + 1 = (j.val : ℝ) + 1 at he
    exact hij (Fin.ext (Nat.cast_injective (add_right_cancel he)))

private theorem realize (d : Values r) (hd : d ∈ domain r) :
    ∃ p, Function.Injective p ∧ lengths (fan r) p = d := by
  let c := Real.sqrt (d none)
  have hc : 0 < c := Real.sqrt_pos.mpr hd.1
  have hc' : c ^ 2 = d none := Real.sq_sqrt hd.1.le
  let x := fun i => (d none + leftD d i - rightD d i) / (2 * c)
  have hx (i) : x i * (2 * c) = d none + leftD d i - rightD d i :=
    div_mul_cancel₀ _ (by positivity)
  have hy (i) : 0 < leftD d i - (x i) ^ 2 := by
    have h := hd.2.1 i
    rw [← hx, mul_pow, mul_pow, hc'] at h
    apply sub_pos.mpr
    apply lt_of_mul_lt_mul_left _ hd.1.le
    linarith
  let y := fun i => Real.sqrt (leftD d i - (x i) ^ 2)
  have hypos (i) : 0 < y i := Real.sqrt_pos.mpr (hy i)
  have hysq (i) : (y i) ^ 2 = leftD d i - (x i) ^ 2 := Real.sq_sqrt (hy i).le
  let p := frame (c, x, y)
  have H : lengths (fan r) p = d := by
    funext k
    cases k with
    | none =>
      change (0 - c) ^ 2 + (0 - 0) ^ 2 = _
      linarith
    | some z =>
      obtain ⟨b, i⟩ := z
      cases b
      · simp only [lengths, fan, Bool.false_eq_true, ↓reduceIte, p, frame, Fin.cons_succ,
          Fin.cons_zero]
        change (0 - x i) ^ 2 + (0 - y i) ^ 2 = leftD d i
        linarith [hysq i]
      · simp only [lengths, fan, ↓reduceIte, p, frame, Fin.cons_succ]
        change (c - x i) ^ 2 + (0 - y i) ^ 2 = rightD d i
        linarith [hysq i, hx i]
  refine ⟨p, ?_, H⟩
  have hi : Function.Injective (fun i => (x i, y i)) := by
    intro i j he
    by_contra hn
    apply hd.2.2 i j hn
    have h₁ := hysq i
    have h₂ := hysq j
    have h₃ : x i = x j := congrArg Prod.fst he
    have h₄ : y i = y j := congrArg Prod.snd he
    rw [h₃, h₄] at h₁
    linarith
  unfold p frame
  apply Fin.cons_injective_of_injective
  · rintro ⟨i, he⟩
    revert he
    refine Fin.cases ?_ (fun j => ?_) i
    · intro he; exact hc.ne' (congrArg Prod.fst he)
    · intro he; exact (hypos j).ne' (by simpa using congrArg Prod.snd he)
  · exact Fin.cons_injective_of_injective
      (by rintro ⟨j, hj⟩; exact (hypos j).ne' (congrArg Prod.snd hj)) hi

private theorem free_fan (r : ℕ) : Free (fan r) := by
  refine (domain_nonempty r).mono ?_
  exact interior_maximal (fun d hd => realize d hd) (domain_open r)

private theorem recovery (p : Fin (r + 2) → Pt) (hp : Function.Injective p) :
    ∃ s, ∀ i j, dsq (p i) (p j) = dsq (rebuild (lengths (fan r) p) s i)
      (rebuild (lengths (fan r) p) s j) := by
  obtain ⟨⟨c, x, y⟩, hc, h⟩ := normalized p hp
  change 0 < c at hc
  let d := lengths (fan r) p
  have hc' : d none = c ^ 2 := by
    change dsq (p 0) (p 1) = _
    rw [← h]
    change (0 - c) ^ 2 + (0 - 0) ^ 2 = _
    ring
  have hu (i) : d (some (false, i)) = (x i) ^ 2 + (y i) ^ 2 := by
    change dsq (p 0) (p i.succ.succ) = _
    rw [← h]
    simp [frame, dsq]
  have hv (i) : d (some (true, i)) = (c - x i) ^ 2 + (y i) ^ 2 := by
    change dsq (p 1) (p i.succ.succ) = _
    rw [← h]
    simp [frame, dsq]
  let s := fun i => decide (0 ≤ y i)
  have he : rebuild d s = frame (c, x, y) := by
    unfold rebuild frame
    rw [hc', Real.sqrt_sq hc.le]
    funext i
    revert i
    refine Fin.cases rfl (Fin.cases rfl (fun i => ?_))
    simp only [Fin.cons_succ]
    rw [hu, hv]
    have hx : (c ^ 2 + ((x i) ^ 2 + (y i) ^ 2) - ((c - x i) ^ 2 + (y i) ^ 2)) / (2 * c) = x i := by
      field_simp
      ring
    rw [hx, add_sub_cancel_left, Real.sqrt_sq_eq_abs]
    by_cases hy : 0 ≤ y i
    · simp [s, hy, abs_of_nonneg hy]
    · simp [s, hy, abs_of_neg (lt_of_not_ge hy)]
  refine ⟨s, fun i j => ?_⟩
  change dsq (p i) (p j) = dsq (rebuild d s i) (rebuild d s j)
  rw [he, h]

-- The fan fixes every abscissa and every squared ordinate.
private theorem coords (d : Values r) (s t : Fin r → Bool) (i : Fin (r + 2)) :
    (rebuild d s i).1 = (rebuild d t i).1 ∧ (rebuild d s i).2 ^ 2 = (rebuild d t i).2 ^ 2 := by
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => ?_))
  · simp [rebuild]
  · simp [rebuild]
  · simp only [rebuild, Fin.cons_succ, ite_pow, neg_sq, ite_self, and_self]

private theorem adaptive (hr : 0 < r) (d : Values r) :
    ∃ k : Fin r, ∀ p q : Fin (r + 2) → Pt, Function.Injective p → Function.Injective q →
      lengths (fan r) p = d → lengths (fan r) q = d →
      (∀ i, dsq (p k.succ.succ) (p i) = dsq (q k.succ.succ) (q i)) →
      ∀ i j, dsq (p i) (p j) = dsq (q i) (q j) := by
  -- Choose the third anchor using only the measured fan data.
  let s₀ : Fin r → Bool := fun _ => true
  let z := fun i => (rebuild d s₀ i).2
  have choose_anchor : ∃ k : Fin r, z k.succ.succ = 0 → ∀ i, z i = 0 := by
    by_cases h : ∃ k : Fin r, z k.succ.succ ≠ 0
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, fun he => (hk he).elim⟩
    · push Not at h
      exact ⟨⟨0, hr⟩, fun _ => Fin.cases rfl (Fin.cases rfl h)⟩
  obtain ⟨k, hk₀⟩ := choose_anchor
  refine ⟨k, fun p q hp hq he₁ he₂ hc => ?_⟩
  obtain ⟨s, hs⟩ := recovery p hp
  obtain ⟨t, ht⟩ := recovery q hq
  rw [he₁] at hs
  rw [he₂] at ht
  let x := fun i => (rebuild d s i).2
  have hxz (i) : x i = 0 ↔ z i = 0 := by
    have h : x i ^ 2 = z i ^ 2 := (coords d s s₀ i).2
    constructor <;> intro h' <;> rw [h'] at h <;> nlinarith only [h]
  have hk (h : x k.succ.succ = 0) (i) : x i = 0 :=
    (hxz i).mpr (hk₀ ((hxz _).mp h) i)
  let y := fun i => (rebuild d t i).2
  have hsq (i) : x i ^ 2 = y i ^ 2 := (coords d s t i).2
  have hiff (i j) : dsq (p i) (p j) = dsq (q i) (q j) ↔ x i * x j = y i * y j := by
    rw [hs, ht]
    unfold dsq
    rw [(coords d s t i).1, (coords d s t j).1, add_right_inj]
    change (x i - x j) ^ 2 = (y i - y j) ^ 2 ↔ _
    constructor <;> intro hh <;> linarith only [hsq i, hsq j, hh]
  intro i j
  apply (hiff i j).mpr
  let a := k.succ.succ
  by_cases hz : x a = 0
  · have hy : y i = 0 := by have h := hsq i; rw [hk hz i] at h; nlinarith
    simp [hk hz i, hy]
  have hm (u) : x a * x u = y a * y u := (hiff a u).mp (hc u)
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  calc
    x a ^ 2 * (x i * x j) = (x a * x i) * (x a * x j) := by ring
    _ = (y a * y i) * (y a * y j) := by rw [hm, hm]
    _ = x a ^ 2 * (y i * y j) := by rw [hsq]; ring

end PlanarFree

open PlanarFree
theorem OMA.solution : type_of% @OMA.S_mo_495426.main := by
  refine ⟨?_, ?_, ?_, fun _ p hp => recovery p hp, fun _ hr d => adaptive hr d⟩
  · intro n α _ e
    have lower := fun h => edges_lower e ((all_edges e).mp h)
    refine ⟨dimension_all e, all_edges e, lower, ?_⟩
    rintro hn ⟨hf, hd⟩
    exact (count_strict hn).not_ge ((lower hd).trans (dimension_all e hf))
  · intro r
    refine ⟨free_fan r, ?_⟩
    simp
    omega
  · constructor <;> apply (all_edges _).mpr <;> unfold OMA.S_mo_495426.Covers <;> decide

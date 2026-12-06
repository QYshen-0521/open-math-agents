import OMAStatements.S_mo_311641

/-!
# Counting and recognizing halfplane incidence structures

Source: https://mathoverflow.net/questions/311641 (Mikhail Tikhomirov)

Related literature on recovering the arrangement from the strict signs
includes Kang and Müller, Sphere and dot product representations of graphs,
Lemma 13 (https://www.math.rug.nl/~tobias/Papers/KM2010.pdf). We give a
self-contained proof for the crossing data used in the counting formula.

Every nonempty region has a crossing on its boundary when n ≥ 2. Approach
a boundary line, then move along it to the next tight constraint. Conversely
each crossing yields four strict sign vectors by a small perturbation.

To recover the bit for k at the crossing of i and j, project the columns
onto i, j, k. Exactly one k-sign occurs with all four i, j sign pairs. Indeed,
write the k-form as its value at the crossing plus a linear combination of
the i- and j-forms. In some quadrant both terms reinforce the constant.
This proves injectivity of the encoding by crossing bits.

On a fixed line i, order the crossings by a linear coordinate along i.
Every other line k changes sign only at its own crossing with i, so its
sign at j is determined by a rank comparison and one direction bit.
Finally, passing to least-index tables counts graph classes exactly once.
-/

namespace PairArrangement
open OMA.S_mo_311641
variable {n : ℕ}

private theorem solvePair (l m : Line)
    (hd : l.1 * m.2.1 - m.1 * l.2.1 ≠ 0) (x y : ℝ) :
    ∃ p : Pt, val l p = x ∧ val m p = y := by
  let D := l.1 * m.2.1 - m.1 * l.2.1
  have hD : D ≠ 0 := hd
  refine ⟨(((x - l.2.2) * m.2.1 - (y - m.2.2) * l.2.1)/D,
    (l.1 * (y - m.2.2) - m.1 * (x - l.2.2))/D), ?_, ?_⟩ <;>
    dsimp only [val] <;> field_simp <;> dsimp [D] <;> ring

private theorem linearCombo (l m k : Line)
    (hd : l.1 * m.2.1 - m.1 * l.2.1 ≠ 0) (p : Pt)
    (hl : val l p = 0) (hm : val m p = 0) :
    ∃ a b : ℝ, ∀ q : Pt, val k q = val k p + a * val l q + b * val m q := by
  obtain ⟨⟨a, b⟩, h₁, h₂⟩ := solvePair (l.1, m.1, 0) (l.2.1, m.2.1, 0)
    (by dsimp; rwa [mul_comm l.2.1]) k.1 k.2.1
  refine ⟨a, b, fun q => ?_⟩
  dsimp [val] at *
  linear_combination (p.1 - q.1) * h₁ + (p.2 - q.2) * h₂ - a * hl - b * hm

private def score (s : Bool) (z : ℝ) := if s then z else -z
private theorem positive (s : Bool) (z : ℝ) : signOK s z ↔ 0 < score s z := by
  cases s <;> simp [signOK, score]
private theorem score_zero (s : Bool) (z : ℝ) : score s z = 0 ↔ z = 0 := by
  cases s <;> simp [score]

private theorem ok_ne {s : Bool} {z : ℝ} (h : signOK s z) : z ≠ 0 := by
  intro e
  exact (positive s z).mp h |>.ne' ((score_zero _ _).mpr e)

private theorem agree {s t : Bool} {z : ℝ} (h : signOK s z)
    (h' : 0 ≤ score t z) : t = s := by
  cases s <;> cases t <;> simp [signOK, score] at * <;> linarith

private theorem generic_of_test {L : Lines n} {T : Table n} (h : test L T) :
    generic L := by
  refine ⟨h.1, fun i j k hij hki hkj p hi hj => ?_⟩
  obtain ⟨r, h₁, h₂, h₃⟩ := h.2.2 i j hij
  obtain ⟨a, b, hab⟩ := linearCombo _ _ (L k) (h.1.2 i j hij) r h₁ h₂
  rw [hab p, hi, hj, mul_zero, mul_zero, add_zero, add_zero]
  exact ok_ne (h₃ k hki hkj)

private theorem exists_test {L : Lines n} (h : generic L) : ∃ T, test L T := by
  classical
  have hx : ∀ i j : Fin n, ∃ p : Pt, i ≠ j → val (L i) p = 0 ∧ val (L j) p = 0 := by
    intro i j
    by_cases hh : i = j
    · exact ⟨0, fun h' => (h' hh).elim⟩
    · obtain ⟨p, hp⟩ := solvePair _ _ (h.1.2 i j hh) 0 0
      exact ⟨p, fun _ => hp⟩
  choose p hp using hx
  let T : Table n := fun i j k =>
    if i = j ∨ k = i ∨ k = j then false else decide (0 < val (L k) (p i j))
  refine ⟨T, h.1, fun i j k he => by simp only [T, if_pos he], ?_⟩
  intro i j hij
  obtain ⟨h₁, h₂⟩ := hp i j hij
  refine ⟨p i j, h₁, h₂, fun k hki hkj => ?_⟩
  have hn := h.2 i j k hij hki hkj (p i j) h₁ h₂
  rcases lt_or_gt_of_ne hn with hl|hr
  · simp [T, hij, hki, hkj, signOK, hl, not_lt_of_ge hl.le]
  · simp [T, hij, hki, hkj, signOK, hr]

private def move (p q : Pt) (t : ℝ) : Pt :=
  (p.1 + (q.1 - p.1) * t, p.2 + (q.2 - p.2) * t)

private theorem affine (s : Bool) (l : Line) (p q : Pt) (t : ℝ) :
    score s (val l (move p q t)) =
    score s (val l p) - (score s (val l p) - score s (val l q)) * t := by
  cases s <;> simp [score, val, move] <;> ring

-- Along the ray from p through q, choose the first vanishing constraint.
private theorem hit (L : Lines n) (v : Column n) (S : Finset (Fin n)) (p q : Pt)
    (hp : ∀ i ∈ S, 0 < score (v i) (val (L i) p))
    (hq : ∃ i ∈ S, val (L i) q = 0) :
    ∃ t : ℝ, (∀ i ∈ S, 0 ≤ score (v i) (val (L i) (move p q t))) ∧
      ∃ i ∈ S, val (L i) (move p q t) = 0 := by
  let a := fun i => score (v i) (val (L i) p)
  let d := fun i => a i - score (v i) (val (L i) q)
  let F := S.filter (fun i => 0 < d i)
  have hn : F.Nonempty := by
    obtain ⟨i, hi, hz⟩ := hq
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
    simpa only [d, (score_zero (v i) _).mpr hz, sub_zero] using hp i hi
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image F (fun j => a j / d j) hn
  obtain ⟨his, hi⟩ := Finset.mem_filter.mp hi
  let t := a i / d i
  have ht : 0 < t := div_pos (hp i his) hi
  refine ⟨t, ?_, i, his, ?_⟩
  · intro j hj
    rw [affine, sub_nonneg]
    change d j * t ≤ a j
    by_cases hjd : 0 < d j
    · rw [mul_comm]
      exact (le_div_iff₀ hjd).mp (hmin j (Finset.mem_filter.mpr ⟨hj, hjd⟩))
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hjd) ht.le) (hp j hj).le
  · apply (score_zero (v i) _).mp
    rw [affine]
    change a i - d i * (a i / d i) = 0
    field_simp
    ring

private theorem from_crossing {L : Lines n} {T : Table n} (h : test L T) (v : Column n)
    (i j : Fin n) (hij : i ≠ j) (p : Pt) (hi : val (L i) p = 0) (hj : val (L j) p = 0)
    (hp : ∀ k, 0 ≤ score (v k) (val (L k) p)) : v ∈ corners T := by
  right
  refine ⟨i, j, hij, fun k hki hkj => ?_⟩
  obtain ⟨q, h₁, h₂, h₃⟩ := h.2.2 i j hij
  obtain ⟨a, b, hab⟩ := linearCombo _ _ (L k) (h.1.2 i j hij) q h₁ h₂
  apply agree (h₃ k hki hkj)
  have H := hp k
  rw [hab p, hi, hj, mul_zero, mul_zero, add_zero, add_zero] at H
  exact H

-- First reach an edge, then move along it until reaching a vertex.
private theorem reaches {L : Lines n} {T : Table n} (h : test L T) :
    regions L ⊆ corners T := by
  classical
  rintro v ⟨p, hp⟩
  by_cases hs : n < 2
  · exact Or.inl hs
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  obtain ⟨q, hq, _, _⟩ := h.2.2 i j hij
  obtain ⟨t, ht, k, _, hk⟩ := hit L v Finset.univ p q
    (fun u _ => (positive _ _).mp (hp u)) ⟨i, Finset.mem_univ i, hq⟩
  let r := move p q t
  have hr : ∀ u, 0 ≤ score (v u) (val (L u) r) := fun u => ht u (Finset.mem_univ _)
  by_cases hsec : ∃ u, u ≠ k ∧ val (L u) r = 0
  · obtain ⟨u, hu, hz⟩ := hsec
    exact from_crossing h v u k hu r hz hk hr
  have hother : ∃ m, k ≠ m := by
    by_cases he : k = i
    · exact ⟨j, he ▸ hij⟩
    · exact ⟨i, he⟩
  obtain ⟨m, hm⟩ := hother
  obtain ⟨s, hs, hm', _⟩ := h.2.2 k m hm
  have hk' : val (L k) r = 0 := hk
  obtain ⟨z, hz, u, hu, hu'⟩ := hit L v (Finset.univ.erase k) r s (by
    intro u hu
    refine lt_of_le_of_ne (hr u) ?_
    intro he
    exact hsec ⟨u,(Finset.mem_erase.mp hu).1,(score_zero _ _).mp he.symm⟩)
    ⟨m, by simp [hm.symm], hm'⟩
  have hrk : score (v k) (val (L k) (move r s z)) = 0 := by
    rw [affine,(score_zero _ _).mpr hk',(score_zero _ _).mpr hs]
    ring
  refine from_crossing h v u k (Finset.mem_erase.mp hu).1 _ hu' ((score_zero _ _).mp hrk) ?_
  intro w
  by_cases he : w = k
  · rw [he, hrk]
  · exact hz w (by simp [he])

private def side (s : Bool) : ℝ := if s then 1 else -1

private theorem side_pos (s : Bool) : 0 < score s (side s) := by
  cases s <;> simp [score, side]

private theorem perturb (L : Lines n) (v : Column n) (p q : Pt)
    (hp : ∀ k, 0 < score (v k) (val (L k) p) ∨
      score (v k) (val (L k) p) = 0 ∧ 0 < score (v k) (val (L k) q)) :
    v ∈ regions L := by
  have small : ∀ k, ∃ d : ℝ, 0 < d ∧ ∀ t, 0 < t → t ≤ d →
      0 < score (v k) (val (L k) (move p q t)) := by
    intro k
    let a := score (v k) (val (L k) p)
    let b := score (v k) (val (L k) q)
    rcases hp k with ha | ⟨hz, hb⟩
    · refine ⟨a / (|a - b| + 1), div_pos ha (by positivity), fun t ht htd => ?_⟩
      rw [affine, sub_pos]
      change (a - b) * t < a
      have hh := (le_div_iff₀ (show 0 < |a - b| + 1 by positivity)).mp htd
      have hh' := mul_le_mul_of_nonneg_right (le_abs_self (a - b)) ht.le
      linarith
    · refine ⟨1, zero_lt_one, fun t ht _ => ?_⟩
      rw [affine, hz, zero_sub, zero_sub, neg_mul, neg_neg]
      exact mul_pos hb ht
  choose d hd hl using small
  by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ d hn
    exact ⟨move p q (d k), fun i => (positive _ _).mpr (hl i _ (hd k) (hk i (by simp)))⟩
  · exact ⟨p, fun i => (hn ⟨i, by simp⟩).elim⟩

private theorem solveOne (l : Line) (h : l.1 ≠ 0 ∨ l.2.1 ≠ 0) (z : ℝ) :
    ∃ p : Pt, val l p = z := by
  rcases h with h | h
  · exact ⟨((z - l.2.2)/l.1, 0), by dsimp [val]; field_simp; ring⟩
  · exact ⟨(0,(z - l.2.2)/l.2.1), by dsimp [val]; field_simp; ring⟩

private theorem fill {L : Lines n} {T : Table n} (h : test L T) :
    corners T ⊆ regions L := by
  rintro v (hs | ⟨i, j, hij, hv⟩)
  · by_cases he : n = 0
    · subst n; exact ⟨0, fun i => Fin.elim0 i⟩
    have e : n = 1 := by omega
    subst n
    obtain ⟨p, hp⟩ := solveOne _ (h.1.1 0) (side (v 0))
    refine ⟨p, fun i => ?_⟩
    rw [Subsingleton.elim i 0, hp, positive]
    exact side_pos _
  obtain ⟨p, hi, hj, hk⟩ := h.2.2 i j hij
  obtain ⟨q, hi', hj'⟩ := solvePair _ _ (h.1.2 i j hij) (side (v i)) (side (v j))
  apply perturb L v p q
  intro k
  by_cases e : k = i
  · rw [e, hi']
    exact Or.inr ⟨(score_zero _ _).mpr hi, side_pos _⟩
  by_cases e' : k = j
  · rw [e', hj']
    exact Or.inr ⟨(score_zero _ _).mpr hj, side_pos _⟩
  rw [hv k e e']
  exact Or.inl ((positive _ _).mp (hk k e e'))

private theorem columns {L : Lines n} {T : Table n} (h : test L T) :
    regions L = corners T := Set.Subset.antisymm (reaches h) (fill h)

-- Choose the quadrant in which an additional line keeps its sign everywhere.
private theorem choose_side (s : Bool) (a : ℝ) :
    ∃ b : Bool, ∀ x, signOK b x → 0 ≤ score s (a * x) := by
  cases s
  · by_cases h : 0 ≤ a
    · exact ⟨false, fun x hx => neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos h (show x < 0 from hx).le)⟩
    · exact ⟨true, fun x hx => neg_nonneg.mpr
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (show 0 < x from hx).le)⟩
  · by_cases h : 0 ≤ a
    · exact ⟨true, fun x hx => mul_nonneg h (show 0 < x from hx).le⟩
    · exact ⟨false, fun x hx =>
        mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (show x < 0 from hx).le⟩

private theorem score_add (s : Bool) (x y : ℝ) :
    score s (x + y) = score s x + score s y := by
  cases s <;> simp [score, add_comm]

private theorem unique_table {L L' : Lines n} {T U : Table n}
    (h : test L T) (h' : test L' U) (heq : corners T = corners U) : T = U := by
  funext i j k
  by_cases he : i = j ∨ k = i ∨ k = j
  · rw [h.2.1 _ _ _ he, h'.2.1 _ _ _ he]
  push Not at he
  obtain ⟨hij, hki, hkj⟩ := he
  obtain ⟨p, hp, hp', hp''⟩ := h.2.2 i j hij
  obtain ⟨a, b, hab⟩ := linearCombo _ _ (L k) (h.1.2 i j hij) p hp hp'
  obtain ⟨s, hs⟩ := choose_side (T i j k) a
  obtain ⟨t, ht⟩ := choose_side (T i j k) b
  let v : Column n := fun u => if u = i then s else if u = j then t else U i j u
  have hv : v ∈ corners U := Or.inr ⟨i, j, hij, by
    intro u hui huj
    simp [v, hui, huj]⟩
  rw [← heq, ← columns h] at hv
  obtain ⟨q, hq⟩ := hv
  have h₁ := hs _ (show signOK s (val (L i) q) by simpa [v] using hq i)
  have h₂ := ht _ (show signOK t (val (L j) q) by simpa [v, hij.symm] using hq j)
  have h₃ := (positive _ _).mp (hp'' k hki hkj)
  apply agree (show signOK (U i j k) (val (L k) q) by simpa [v, hki, hkj] using hq k)
  rw [hab q, score_add, score_add]
  linarith

private theorem recognize (m : ℕ) (G : Fin m → Column n) (L : Lines n) :
    (generic L ∧ Function.Injective G ∧ Set.range G = regions L) ↔
    (Function.Injective G ∧ ∃ T, test L T ∧ Set.range G = corners T) := by
  constructor
  · rintro ⟨h, hi, he⟩
    obtain ⟨T, hT⟩ := exists_test h
    exact ⟨hi, T, hT, he.trans (columns hT)⟩
  · rintro ⟨hi, T, hT, he⟩
    exact ⟨generic_of_test hT, hi, he.trans (columns hT).symm⟩

private theorem test_perm {L : Lines n} {T : Table n} (h : test L T)
    (σ : Equiv.Perm (Fin n)) : test (L ∘ σ) (permute T σ) := by
  refine ⟨⟨fun i => h.1.1 (σ i), fun i j hij => h.1.2 _ _ (σ.injective.ne hij)⟩, ?_, ?_⟩
  · intro i j k he
    exact h.2.1 _ _ _ (by simpa using he)
  · intro i j hij
    obtain ⟨p, hp, hp', hk⟩ := h.2.2 _ _ (σ.injective.ne hij)
    exact ⟨p, hp, hp', fun k hki hkj => hk _ (σ.injective.ne hki) (σ.injective.ne hkj)⟩

private theorem cols_perm {L : Lines n} {T : Table n} (h : test L T)
    (σ : Equiv.Perm (Fin n)) (v : Column n) :
    v ∈ corners T ↔ v ∘ σ ∈ corners (permute T σ) := by
  rw [← columns h,← columns (test_perm h σ)]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, fun i => hp (σ i)⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, fun i => by simpa using hp (σ.symm i)⟩

private theorem cancel (v : Column n) (σ : Equiv.Perm (Fin n)) :
    (v ∘ σ.symm) ∘ σ = v := by funext i; simp

private theorem iso_refl (S : Set (Column n)) : S ∈ isoClass S :=
  ⟨Equiv.refl _, fun _ => Iff.rfl⟩

private theorem iso_symm {S R : Set (Column n)} (h : R ∈ isoClass S) :
    S ∈ isoClass R := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ.symm, fun v => by simpa only [cancel] using (hσ (v ∘ σ.symm)).symm⟩

private theorem iso_trans {S R U : Set (Column n)} (h : R ∈ isoClass S)
    (h' : U ∈ isoClass R) : U ∈ isoClass S := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  exact ⟨τ.trans σ, fun v => (hσ v).trans (hτ (v ∘ σ))⟩

private theorem iso_eq {S R : Set (Column n)} (h : R ∈ isoClass S) :
    isoClass R = isoClass S :=
  Set.ext fun _ => ⟨iso_trans h, iso_trans (iso_symm h)⟩

private theorem table_iso {L M : Lines n} {T U : Table n}
    (h : test L T) (h' : test M U) (he : isoClass (corners T) = isoClass (corners U)) :
    ∃ σ, permute T σ = U := by
  have hc : corners U ∈ isoClass (corners T) := by rw [he]; apply iso_refl
  obtain ⟨σ, hσ⟩ := hc
  refine ⟨σ, unique_table (test_perm h σ) h' ?_⟩
  apply Set.ext
  intro v
  simpa only [cancel] using ((cols_perm h σ (v ∘ σ.symm)).symm.trans (hσ (v ∘ σ.symm)))


private def turn (l : Line) : Line := (-l.2.1, l.1, 0)

private theorem coordinate {L : Lines n} (h : independent L) (i k : Fin n) :
    ∃ b : ℝ, ∀ p q : Pt, val (L i) p = 0 → val (L i) q = 0 → val (L k) q = 0 →
      val (L k) p = b * (val (turn (L i)) p - val (turn (L i)) q) := by
  let l := L i
  have hd : l.1 * (turn l).2.1 - (turn l).1 * l.2.1 ≠ 0 := by
    change l.1 * l.1 - -l.2.1 * l.2.1 ≠ 0
    rcases (show l.1 ≠ 0 ∨ l.2.1 ≠ 0 from h.1 i) with h₁ | h₂
    · nlinarith [sq_pos_of_ne_zero h₁, sq_nonneg l.2.1]
    · nlinarith [sq_pos_of_ne_zero h₂, sq_nonneg l.1]
  obtain ⟨r, h₁, h₂⟩ := solvePair _ _ hd 0 0
  obtain ⟨a, b, hab⟩ := linearCombo _ _ (L k) hd r h₁ h₂
  refine ⟨b, fun p q hp hq hq' => ?_⟩
  dsimp only [l] at hab
  have ep := hab p
  have eq := hab q
  rw [hp] at ep
  rw [hq, hq'] at eq
  linarith

-- Order statistics turn real crossing coordinates into indices.
private theorem ranks (x : Fin n → ℝ) :
    ∃ r : Fin n → Fin n, ∀ j k, r j < r k ↔ x j < x k := by
  let S := fun j => Finset.univ.filter (fun i => x i < x j)
  have small (j) : (S j).card < n := by
    have ss : S j ⊂ Finset.univ :=
      (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr ⟨j, by simp, by simp [S]⟩
    simpa using Finset.card_lt_card ss
  have incl (i j) (h : x i ≤ x j) : S i ⊆ S j := by
    intro k hk
    simpa [S] using lt_of_lt_of_le (show x k < x i by simpa [S] using hk) h
  refine ⟨fun j => ⟨(S j).card, small j⟩, fun i j => ?_⟩
  change (S i).card < (S j).card ↔ x i < x j
  constructor
  · intro hi
    by_contra! he
    exact hi.not_ge (Finset.card_le_card (incl j i he))
  · intro hi
    apply Finset.card_lt_card
    exact (Finset.ssubset_iff_of_subset (incl i j hi.le)).mpr ⟨i, by simp [S, hi], by simp [S]⟩

private theorem sign_decode (s : Bool) (a x y : ℝ) (h : signOK s (a * (x - y))) :
    (if decide (0 < a) then decide (y < x) else decide (x < y)) = s := by
  cases s
  · change a * (x - y) < 0 at h
    rcases mul_neg_iff.mp h with ⟨ha, hx⟩ | ⟨ha, hx⟩
    · simp [ha, not_lt_of_ge (sub_neg.mp hx).le]
    · simp [not_lt_of_ge ha.le, not_lt_of_ge (sub_pos.mp hx).le]
  · change 0 < a * (x - y) at h
    rcases mul_pos_iff.mp h with ⟨ha, hx⟩ | ⟨ha, hx⟩
    · simp [ha, sub_pos.mp hx]
    · simp [not_lt_of_ge ha.le, sub_neg.mp hx]

private theorem compressed {L : Lines n} {T : Table n} (h : test L T) :
    T ∈ Set.range decode := by
  classical
  have hc : ∀ i j : Fin n, ∃ p : Pt, i ≠ j →
      val (L i) p = 0 ∧ val (L j) p = 0 ∧
      ∀ k, k ≠ i → k ≠ j → signOK (T i j k) (val (L k) p) := by
    intro i j
    by_cases he : i = j
    · exact ⟨0, fun h' => (h' he).elim⟩
    · obtain ⟨p, hp⟩ := h.2.2 i j he
      exact ⟨p, fun _ => hp⟩
  choose p hp using hc
  choose b hb using coordinate h.1
  let x := fun i j => val (turn (L i)) (p i j)
  choose r hr using fun i => ranks (x i)
  refine ⟨fun i j => (r i j, decide (0 < b i j)), ?_⟩
  funext i j k
  by_cases he : i = j ∨ k = i ∨ k = j
  · simp only [decode, if_pos he, h.2.1 _ _ _ he]
  rw [decode, if_neg he]
  push Not at he
  obtain ⟨hij, hki, hkj⟩ := he
  have h₁ := hp i j hij
  have h₂ := hp i k hki.symm
  have hh := h₁.2.2 k hki hkj
  rw [hb i k _ _ h₁.1 h₂.1 h₂.2.1] at hh
  simpa only [hr] using sign_decode (T i j k) (b i k) (x i j) (x i k) hh

private theorem count (index : Table n → ℕ) (hi : Function.Injective index) :
    I n = countTables n index := by
  classical
  let F : Table n → Set (Set (Column n)) := fun T => isoClass (corners T)
  let S : Set (Table n) :=
    {T | T ∈ Set.range decode ∧ (∃ L, test L T) ∧ ∀ σ, index T ≤ index (permute T σ)}
  let R : Set (Set (Set (Column n))) :=
    {C | ∃ L : Lines n, generic L ∧ isoClass (regions L) = C}
  have inj : Set.InjOn F S := by
    rintro T ⟨_,⟨L, hL⟩, hT⟩ U ⟨_,⟨M, hM⟩, hU⟩ he
    obtain ⟨σ, hσ⟩ := table_iso hL hM he
    obtain ⟨τ, hτ⟩ := table_iso hM hL he.symm
    apply hi
    exact le_antisymm (by simpa only [hσ] using hT σ) (by simpa only [hτ] using hU τ)
  have im : F '' S = R := by
    apply Set.ext
    intro C
    constructor
    · rintro ⟨T,⟨_,⟨L, hL⟩, _⟩, rfl⟩
      exact ⟨L, generic_of_test hL, congrArg isoClass (columns hL)⟩
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨T, hT⟩ := exists_test hL
      obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image Finset.univ
        (fun τ : Equiv.Perm (Fin n) => index (permute T τ)) Finset.univ_nonempty
      refine ⟨permute T σ,⟨compressed (test_perm hT σ),⟨L ∘ σ, test_perm hT σ⟩, ?_⟩, ?_⟩
      · intro τ
        exact hσ (τ.trans σ) (Finset.mem_univ _)
      · rw [columns hT]
        exact iso_eq ⟨σ, cols_perm hT σ⟩
  change R.ncard = S.ncard
  rw [← im, inj.ncard_image]

private theorem bound (n : ℕ) : I n ≤ (2 * n)^(n^2) := by
  classical
  let f := Fintype.equivFin (Table n)
  let index := fun t => (f t).val
  rw [count index (show Function.Injective index from Fin.val_injective.comp f.injective)]
  calc
    countTables n index ≤ (Set.range (@decode n)).ncard :=
      Set.ncard_le_ncard (fun _ h => h.1)
    _ ≤ (Set.univ : Set (Code n)).ncard := by
      rw [← Set.image_univ]
      exact Set.ncard_image_le
    _ = _ := by
      simp [Code, Nat.card_eq_fintype_card, ← pow_mul, pow_two, mul_comm]

end PairArrangement

open PairArrangement
theorem OMA.solution : type_of% @OMA.S_mo_311641.main := by
  exact ⟨bound, fun n index hi => count index hi, fun n m G L => recognize m G L,
    fun n L L' T T' h h' he => unique_table h h' he⟩


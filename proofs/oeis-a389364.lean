import OMAStatements.S_oeis_a389364

/-! Decimal digit-sum chains. Target from statement PR #113732. -/

namespace HarshadCertificate
open OMA.S_oeis_a389364

inductive Chain : ℕ → ℕ → Prop
  | root {y} (lo : 10 ≤ y) (hi : y < 100) (hs : ds y = 10) : Chain y 0
  | extend {y k d} (prev : Chain y k) (hd : 1 < d) (hs : ds (d*y) = d) :
      Chain (d*y) (k+1)

structure Register where
  multiple : ℕ
  carry : ℕ
  budget : ℕ
  deriving DecidableEq, Repr

private def states : List (List Register) := [
  [⟨1,0,0⟩, ⟨9,1,1⟩, ⟨81,9,0⟩, ⟨729,81,0⟩],
  [⟨1,0,0⟩, ⟨9,1,1⟩, ⟨81,9,0⟩, ⟨729,82,1⟩],
  [⟨1,0,0⟩, ⟨9,2,2⟩, ⟨81,18,0⟩, ⟨729,164,2⟩],
  [⟨1,0,0⟩, ⟨9,3,3⟩, ⟨81,29,2⟩, ⟨729,262,1⟩],
  [⟨1,0,0⟩, ⟨9,4,4⟩, ⟨81,36,0⟩, ⟨729,328,4⟩],
  [⟨1,0,0⟩, ⟨9,8,8⟩, ⟨81,72,0⟩, ⟨729,656,8⟩],
  [⟨1,0,1⟩, ⟨9,0,0⟩, ⟨81,1,1⟩, ⟨729,9,0⟩],
  [⟨1,0,1⟩, ⟨9,1,1⟩, ⟨81,9,0⟩, ⟨729,81,0⟩],
  [⟨1,0,1⟩, ⟨9,1,1⟩, ⟨81,10,1⟩, ⟨729,91,1⟩],
  [⟨1,0,1⟩, ⟨9,2,2⟩, ⟨81,21,3⟩, ⟨729,189,0⟩],
  [⟨1,0,1⟩, ⟨9,3,3⟩, ⟨81,28,1⟩, ⟨729,255,3⟩],
  [⟨1,0,1⟩, ⟨9,7,7⟩, ⟨81,64,1⟩, ⟨729,583,7⟩],
  [⟨1,0,2⟩, ⟨9,0,0⟩, ⟨81,2,2⟩, ⟨729,18,0⟩],
  [⟨1,0,2⟩, ⟨9,1,1⟩, ⟨81,9,0⟩, ⟨729,81,0⟩],
  [⟨1,0,2⟩, ⟨9,2,2⟩, ⟨81,20,2⟩, ⟨729,182,2⟩],
  [⟨1,0,2⟩, ⟨9,6,6⟩, ⟨81,56,2⟩, ⟨729,510,6⟩],
  [⟨1,0,3⟩, ⟨9,1,1⟩, ⟨81,9,0⟩, ⟨729,83,2⟩],
  [⟨1,0,3⟩, ⟨9,1,1⟩, ⟨81,12,3⟩, ⟨729,109,1⟩],
  [⟨1,0,3⟩, ⟨9,5,5⟩, ⟨81,48,3⟩, ⟨729,437,5⟩],
  [⟨1,0,4⟩, ⟨9,0,0⟩, ⟨81,0,0⟩, ⟨729,0,0⟩],
  [⟨1,0,4⟩, ⟨9,0,0⟩, ⟨81,0,0⟩, ⟨729,1,1⟩],
  [⟨1,0,4⟩, ⟨9,0,0⟩, ⟨81,1,1⟩, ⟨729,10,1⟩],
  [⟨1,0,4⟩, ⟨9,0,0⟩, ⟨81,4,4⟩, ⟨729,36,0⟩],
  [⟨1,0,4⟩, ⟨9,1,1⟩, ⟨81,11,2⟩, ⟨729,102,3⟩],
  [⟨1,0,4⟩, ⟨9,4,4⟩, ⟨81,40,4⟩, ⟨729,364,4⟩],
  [⟨1,0,5⟩, ⟨9,0,0⟩, ⟨81,3,3⟩, ⟨729,29,2⟩],
  [⟨1,0,5⟩, ⟨9,3,3⟩, ⟨81,32,5⟩, ⟨729,291,3⟩],
  [⟨1,0,6⟩, ⟨9,2,2⟩, ⟨81,24,6⟩, ⟨729,218,2⟩],
  [⟨1,0,7⟩, ⟨9,1,1⟩, ⟨81,16,7⟩, ⟨729,145,1⟩],
  [⟨1,0,8⟩, ⟨9,0,0⟩, ⟨81,8,8⟩, ⟨729,72,0⟩],
  [⟨1,0,9⟩, ⟨9,0,9⟩, ⟨81,0,9⟩, ⟨729,0,9⟩]]

private def nodes : List (ℕ × ℕ) := [
  (19,0), (28,0), (37,0), (46,0), (55,0), (64,0), (73,0), (82,0),
  (91,0), (110,1), (111,1), (112,1), (114,1), (133,1), (140,1), (152,1),
  (171,1), (209,1), (220,1), (222,1), (224,1), (228,1), (230,1), (247,1),
  (252,1), (266,1), (285,1), (308,1), (320,1), (322,1), (330,1), (333,1),
  (336,1), (364,1), (392,1), (399,1), (407,1), (410,1), (414,1), (440,1),
  (444,1), (448,1), (476,1), (481,1), (506,1), (511,1), (512,1), (518,1),
  (552,1), (555,1), (588,1), (592,1), (605,1), (629,1), (644,1), (660,1),
  (666,1), (690,1), (704,1), (715,1), (736,1), (770,1), (777,1), (782,1),
  (803,1), (825,1), (828,1), (832,1), (874,1), (880,1), (888,1), (902,1),
  (935,1), (960,1), (966,1), (990,1), (999,1), (1008,2), (1026,2), (1066,1),
  (1088,1), (1092,1), (1095,1), (1148,1), (1168,1), (1183,1), (1260,2), (1274,1),
  (1320,2), (1344,2), (1365,1), (1387,1), (1394,1), (1456,1), (1558,1), (1680,2),
  (1729,1), (1980,2), (2016,2), (2052,2), (2070,2), (2223,2), (2394,2), (2640,2),
  (2688,2), (2736,2), (2793,2), (2997,2), (3024,2), (3078,2), (3705,2), (3762,2),
  (3960,2), (4032,2), (4446,2), (4536,2), (4830,2), (5187,2), (5460,2), (5544,2),
  (5760,2), (5928,2), (5940,2), (5994,2), (6048,2), (6132,2), (6210,2), (6552,2),
  (6669,2), (6720,2), (6762,2), (7056,2), (7104,2), (7182,2), (7215,2), (7326,2),
  (7380,2), (7452,2), (7644,2), (7695,2), (7728,2), (7920,2), (8064,2), (8694,2),
  (8736,2), (8991,2), (9108,2), (9216,2), (9324,2), (9408,2), (9828,2), (10332,2),
  (10512,2), (10560,2), (10584,2), (10656,2), (10725,2), (10890,2), (10989,2), (11340,3),
  (11362,2), (11592,2), (11880,2), (11988,2), (12103,2), (12236,2), (12480,2), (12672,2),
  (12870,2), (12987,2), (13104,2), (13248,2), (13797,2), (13860,2), (13986,2), (15120,3),
  (16606,2), (18031,2), (18144,3), (19228,2), (20007,3), (20254,2), (22192,2), (22680,3),
  (23760,3), (24192,3), (26353,2), (29602,2), (32851,2), (34276,2), (34675,2), (35640,3),
  (36288,3), (37260,3), (38038,2), (38836,2), (38950,2), (40014,3), (42997,2), (43092,3),
  (47520,3), (48298,2), (50274,3), (54432,3), (55404,3), (55890,3), (60021,3), (64638,3),
  (71280,3), (72576,3), (73872,3), (80028,3), (80919,3), (81648,3), (96768,3), (98496,3),
  (102060,4), (103680,3), (106704,3), (106920,3), (108864,3), (110124,3), (110376,3), (111780,3),
  (112320,3), (120960,3), (121716,3), (127008,3), (132840,3), (134136,3), (138510,3), (139104,3),
  (204120,4), (272160,4), (315514,3), (360126,4), (365332,3), (408240,4), (500707,3), (503010,4),
  (540189,4), (641520,4), (653184,4), (720252,4), (962280,4), (1006020,4), (1080378,4), (1087408,3),
  (1163484,4), (1283040,4), (2755620,5), (7348320,5), (9723402,5), (12964536,5), (13581270,5), (18526159,4),
  (74401740,6)]

theorem ds_shift (x e : ℕ) : ds (x * 10 ^ e) = ds x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [Nat.mul_comm, ds, Nat.digits_base_pow_mul (by decide : 1 < 10) hx]
    simp [ds]

private theorem digit_sum_step (x : ℕ) : ds x = x % 10 + ds (x / 10) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · decide
  · simp only [ds, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx.ne', List.sum_cons]

private def Matches (s : List Register) (x : ℕ) : Prop :=
  ∀ r ∈ s, ds (r.multiple * x + r.carry) = r.budget

private def nextRegister (d : ℕ) (r : Register) : Register :=
  ⟨r.multiple, (r.multiple*d+r.carry)/10, r.budget - (r.multiple*d+r.carry)%10⟩

private def canRead (s : List Register) (d : ℕ) : Bool :=
  s.all fun r => decide ((r.multiple*d+r.carry)%10 ≤ r.budget)

private theorem consume {s : List Register} {x d : ℕ} (_hd : d < 10)
    (hs : Matches s (10*x+d)) :
    canRead s d = true ∧ Matches (s.map (nextRegister d)) x := by
  have digit (r : Register) (hr : r ∈ s) :
      r.budget = (r.multiple*d+r.carry)%10 +
        ds (r.multiple*x+(r.multiple*d+r.carry)/10) := by
    rw [← hs r hr, digit_sum_step (r.multiple * (10*x+d) + r.carry),
      show r.multiple * (10*x+d) + r.carry =
        (r.multiple*d+r.carry) + 10*(r.multiple*x) by ring]
    simp [Nat.add_mul_div_left, Nat.add_mul_mod_self_left, Nat.add_comm]
  constructor
  · apply List.all_eq_true.mpr
    intro r hr
    exact decide_eq_true (by have := digit r hr; omega)
  · intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    dsimp [nextRegister]
    have := digit r hr
    omega

private def initial : List Register := [⟨1,0,9⟩,⟨9,0,9⟩,⟨81,0,9⟩,⟨729,0,9⟩]

private theorem no_match (x : ℕ) (s : List Register) (hs : s ∈ states) : ¬ Matches s x := by
  induction x using Nat.strong_induction_on generalizing s with
  | h x ih =>
    intro hm
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · have cert : states.all (fun row => !(row.all fun r => decide (ds r.carry = r.budget))) = true := by decide
      have no := List.all_eq_true.mp cert s hs
      have yes : (s.all fun r => decide (ds r.carry = r.budget)) = true :=
        List.all_eq_true.mpr fun r hr => decide_eq_true (by simpa using hm r hr)
      simp [yes] at no
    · have cert : states.all (fun row => (List.range 10).all fun d =>
          !(canRead row d) || decide (row.map (nextRegister d) ∈ states)) = true := by
          decide
      have digit := Nat.mod_lt x (by decide : 0 < 10)
      have hcons := consume digit (by simpa only [Nat.div_add_mod] using hm :
        Matches s (10*(x/10)+x%10))
      have hnext := List.all_eq_true.mp (List.all_eq_true.mp cert s hs) (x%10)
        (List.mem_range.mpr digit)
      simp [hcons.1] at hnext
      exact ih (x/10) (Nat.div_lt_self hx (by decide)) _ hnext hcons.2

private theorem no_four_nines (x : ℕ) :
    ¬ (ds x = 9 ∧ ds (9*x) = 9 ∧ ds (81*x) = 9 ∧ ds (729*x) = 9) := by
  rintro ⟨h1,h2,h3,h4⟩
  apply no_match x initial (by decide)
  intro r hr
  simp only [initial, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simpa using (by assumption : ds _ = 9)

private inductive TooLarge : ℕ → ℕ → Prop
  | general {h k} (low : 2500 * 10^k ≤ h) : TooLarge h k
  | intermediate {h k} (hm : h%9 ≠ 1) (low : 500 * 10^k ≤ h) : TooLarge h k
  | regular {h k} (hm : h%3 ≠ 1) (low : 140 * 10^k ≤ h) : TooLarge h k
  | one {h k} (h₀ : ds h = 9) (low : 126 * 10^k ≤ h) : TooLarge h k
  | two {x k} (h₀ : ds x = 9) (h₁ : ds (9*x) = 9)
      (low : 113 * 10^k ≤ 9*x) : TooLarge (9*x) k
  | three {x k} (h₀ : ds x = 9) (h₁ : ds (9*x) = 9) (h₂ : ds (81*x) = 9)
      (low : 101 * 10^k ≤ 81*x) : TooLarge (81*x) k

private theorem threshold_step {h k d a b c : ℕ} (hl : c*10^k ≤ h) (hd : a ≤ d)
    (hb : 10*b ≤ a*c) : b*10^(k+1) ≤ d*h := by
  calc
    b*10^(k+1) = (10*b)*10^k := by rw [pow_succ]; ring
    _ ≤ (a*c)*10^k := Nat.mul_le_mul_right _ hb
    _ = a*(c*10^k) := Nat.mul_assoc .. 
    _ ≤ d*h := Nat.mul_le_mul hd hl

private theorem threshold_weaken {h k a b : ℕ} (hab : a ≤ b) (hb : b*10^k ≤ h) :
    a*10^k ≤ h := (Nat.mul_le_mul_right _ hab).trans hb

private theorem rem_nine (n : ℕ) : n%9 = ds n %9 :=
  Nat.modEq_nine_digits_sum n

private theorem rem_three (n : ℕ) : n%3 = ds n %3 :=
  Nat.modEq_three_digits_sum n

private theorem inverse_residues {h d : ℕ} (hs : ds (d*h) = d) :
    (h%9 ≠ 1 → d%3 = 0) ∧ (h%3 ≠ 1 → d%9 = 0) := by
  have hmod : (d%9 * (h%9))%9 = d%9 := by
    rw [← Nat.mul_mod, rem_nine (d*h), hs]
  have finite : ∀ a b : Fin 9, (a.val*b.val)%9 = a.val →
      (b.val ≠ 1 → a.val%3 = 0) ∧ (b.val%3 ≠ 1 → a.val = 0) := by decide
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using
    finite ⟨d%9, Nat.mod_lt _ (by decide)⟩ ⟨h%9, Nat.mod_lt _ (by decide)⟩ hmod

private theorem after_regular {h k d : ℕ} (hm : h%3 ≠ 1) (hd : 1 < d)
    (hs : ds (d*h) = d) (low : 101*10^k ≤ h)
    (nine : d = 9 → TooLarge (d*h) (k+1)) : TooLarge (d*h) (k+1) := by
  by_cases he : d = 9
  · exact nine he
  have hmod := (inverse_residues hs).2 hm
  have hb : 18 ≤ d := by omega
  apply TooLarge.regular
  · rw [rem_three, hs]
    omega
  · exact threshold_step low hb (by decide)

private theorem still_large {h k d : ℕ} (bad : TooLarge h k) (hd : 1 < d)
    (hs : ds (d*h) = d) : TooLarge (d*h) (k+1) := by
  cases bad with
  | general low =>
    by_cases hb : 10 ≤ d
    · exact .general (threshold_step low hb (by decide))
    · apply TooLarge.intermediate
      · rw [rem_nine, hs]; omega
      · exact threshold_step low (show 2 ≤ d by omega) (by decide)
  | intermediate hm low =>
    have h3 := (inverse_residues hs).1 hm
    apply TooLarge.regular
    · rw [rem_three, hs, h3]; decide
    · exact threshold_step low (show 3 ≤ d by omega) (by decide)
  | regular hm low =>
    apply after_regular hm hd hs (threshold_weaken (by decide : 101 ≤ 140) low)
    rintro rfl
    exact .one hs (threshold_step low (by decide : 9 ≤ 9) (by decide))
  | one hz low =>
    apply after_regular (by rw [rem_three, hz]; decide) hd hs
      (threshold_weaken (by decide : 101 ≤ 126) low)
    rintro rfl
    exact .two hz hs (threshold_step low (by decide : 9 ≤ 9) (by decide))
  | @two x k hz h1 low =>
    apply after_regular (by rw [rem_three, h1]; decide) hd hs
      (threshold_weaken (by decide : 101 ≤ 113) low)
    rintro rfl
    have he : 9*(9*x) = 81*x := by ring
    have low' := threshold_step low (by decide : 9 ≤ 9) (by decide : 10*101 ≤ 9*113)
    rw [he] at hs low' ⊢
    exact .three hz h1 hs low'
  | @three x k hz h1 h2 low =>
    apply after_regular (by rw [rem_three, h2]; decide) hd hs low
    rintro rfl
    rw [show 9*(81*x) = 729*x by ring] at hs
    exact (no_four_nines x ⟨hz,h1,h2,hs⟩).elim

private theorem large_bound {h k : ℕ} (bad : TooLarge h k) : 100*10^k ≤ h := by
  cases bad with
  | general low => exact threshold_weaken (by decide : 100 ≤ 2500) low
  | intermediate _ low => exact threshold_weaken (by decide : 100 ≤ 500) low
  | regular _ low => exact threshold_weaken (by decide : 100 ≤ 140) low
  | one _ low => exact threshold_weaken (by decide : 100 ≤ 126) low
  | two _ _ low => exact threshold_weaken (by decide : 100 ≤ 113) low
  | three _ _ _ low => exact threshold_weaken (by decide : 100 ≤ 101) low

private def cutoff (h : ℕ) : ℕ := if h%9 = 1 then 2500 else if h%3 = 1 then 500 else 140

private theorem cutoff_bound (h : ℕ) : cutoff h ≤ 2500 := by
  unfold cutoff; split <;> first | decide | split <;> decide

private theorem large_at_cutoff {h k : ℕ} (hs : cutoff h * 10^k ≤ h) : TooLarge h k := by
  unfold cutoff at hs
  split at hs
  · exact .general hs
  · rename_i hm
    split at hs
    · exact .intermediate hm hs
    · rename_i hn; exact .regular hn hs

private theorem cutoff_shift (h e : ℕ) : cutoff (h*10^e) = cutoff h := by
  simp only [cutoff, rem_nine (h*10^e), rem_nine h, rem_three (h*10^e), rem_three h, ds_shift]

private theorem digit_sum_bound (x : ℕ) : ds x ≤ 9 * digits x := by
  have bound (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 9) : l.sum ≤ 9*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := hl a (by simp)
      have h := ih (fun d hd => hl d (by simp [hd]))
      simp only [List.sum_cons, List.length_cons]
      omega
  exact bound _ (fun d hd => by have := Nat.digits_lt_base (by decide : 1 < 10) hd; omega)

private def nodeSize (p : ℕ × ℕ) : Bool :=
  decide (0 < p.1 ∧ p.1 < 10^10 ∧ 2500 * 10^(p.2+1) ≤ 100000*p.1)

set_option maxRecDepth 100000 in
private theorem node_size {y t : ℕ} (hn : (y,t) ∈ nodes) :
    0 < y ∧ y < 10^10 ∧ 2500 * 10^(t+1) ≤ 100000*y := by
  have cert : nodes.all nodeSize = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp cert (y,t) hn)

private def nextCheck (p : ℕ × ℕ) (d : ℕ) : Bool :=
  decide (d ≤ 1) || decide (d = 10) || decide ((d*p.1)%9 ≠ d%9) ||
    decide (cutoff (d*p.1) * 10^(p.2+1) ≤ d*p.1) ||
    decide (ds (d*p.1) ≠ d) || decide ((d*p.1,p.2+1) ∈ nodes)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem next_certificate :
    nodes.all (fun p => (List.range 136).all (nextCheck p)) = true := by decide +kernel

private theorem next_node {y t d : ℕ} (hn : (y,t) ∈ nodes) (hd : 1 < d)
    (hd10 : d ≠ 10) (hs : ds (d*y) = d) :
    (d*y, t+1) ∈ nodes ∨ cutoff (d*y) * 10^(t+1) ≤ d*y := by
  by_cases big : cutoff (d*y) * 10^(t+1) ≤ d*y
  · exact Or.inr big
  left
  have ⟨_,hy,hmax⟩ := node_size hn
  have hsmall : d < 100000 := by
    by_contra! he
    apply big
    exact ((Nat.mul_le_mul_right _ (cutoff_bound (d*y))).trans hmax).trans (Nat.mul_le_mul_right y he)
  have hl : digits (d*y) ≤ 15 := by
    apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
    calc
      d*y ≤ 99999*9999999999 := Nat.mul_le_mul (by omega) (by norm_num at hy; omega)
      _ < 10^15 := by decide
  have db := digit_sum_bound (d*y)
  rw [hs] at db
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp next_certificate (y,t) hn) d
    (List.mem_range.mpr (by omega))
  have hm : (d*y)%9 = d%9 := (rem_nine _).trans (by rw [hs])
  simpa [nextCheck, show ¬d ≤ 1 by omega, hd10, hm, big, hs] using hcheck

private theorem initial_node {y : ℕ} (lo : 10 ≤ y) (hi : y < 100) (hs : ds y = 10) :
    (y,0) ∈ nodes := by
  have cert : ∀ y : Fin 100, 10 ≤ y.val → ds y.val = 10 → (y.val, 0) ∈ nodes := by decide
  exact cert ⟨y,hi⟩ lo hs

private def originCheck (p : ℕ × ℕ) : Bool :=
  decide (p.2 = 0 → 10*p.1 ∈ origins) &&
  decide (0 < p.2 → digits p.1 = p.2+2 → p.1 ∈ origins)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem origin_certificate : nodes.all originCheck = true := by decide +kernel

private theorem terminal_nodes {y t : ℕ} (hn : (y,t) ∈ nodes) :
    (t = 0 → 10*y ∈ origins) ∧ (0 < t → digits y = t+2 → y ∈ origins) := by
  have h := List.all_eq_true.mp origin_certificate (y,t) hn
  simpa only [originCheck, Bool.and_eq_true, decide_eq_true_eq] using h

private def InTable (h k : ℕ) : Prop :=
  ∃ y t, (y,t) ∈ nodes ∧ ∃ e, h = y*10^e ∧ k=t+e

private theorem chain_cases {h k : ℕ} (chain : Chain h k) : InTable h k ∨ TooLarge h k := by
  induction chain with
  | @root y lo hi hs => exact Or.inl ⟨y,0,initial_node lo hi hs,0,by simp,by simp⟩
  | @extend h k d prev hd hs ih =>
    rcases ih with ⟨y,t,hn,e,rfl,rfl⟩ | hb
    · by_cases he : d = 10
      · subst d
        exact Or.inl ⟨y,t,hn,e+1,by rw [pow_succ]; ring, by omega⟩
      have hdigit : ds (d*y) = d := by simpa only [← Nat.mul_assoc, ds_shift] using hs
      rcases next_node hn hd he hdigit with inList | cut
      · exact Or.inl ⟨d*y,t+1,inList,e,by ring,by omega⟩
      · right
        apply large_at_cutoff
        rw [← Nat.mul_assoc d y, cutoff_shift, show t+e+1 = (t+1)+e by omega,
          pow_add, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ cut
    · exact Or.inr (still_large hb hd hs)

private theorem digits_shift {x : ℕ} (hx : 0 < x) (e : ℕ) :
    digits (x*10^e) = digits x + e := by
  rw [Nat.mul_comm, digits, Nat.digits_base_pow_mul (by decide : 1 < 10) hx]
  simp [digits, Nat.add_comm]

theorem classify {h k : ℕ} (chain : Chain h k) (hk : 0 < k) (hlen : digits h = k + 2) :
    ∃ a ∈ origins, ∃ e : ℕ, h = a * 10^e := by
  rcases chain_cases chain with ⟨y,t,hn,e,rfl,rfl⟩ | bad
  · rw [digits_shift (node_size hn).1] at hlen
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have he : 0 < e := by omega
      obtain ⟨e',rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      exact ⟨10*y,(terminal_nodes hn).1 rfl,e',by rw [pow_succ]; ring⟩
    · exact ⟨y,(terminal_nodes hn).2 ht (by omega),e,rfl⟩
  · have hlt : h < 10^(k+2) :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) _).mp hlen.le
    rw [pow_add, show 10^2 = 100 by decide, Nat.mul_comm] at hlt
    exact ((large_bound bad).not_gt hlt).elim

end HarshadCertificate

namespace HarshadCertificate
open OMA.S_oeis_a389364

private theorem fuel_irrelevant (x : ℕ) : ∀ f g : ℕ, x ≤ f → x ≤ g →
    forward f x = forward g x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro f g hf hg
    cases x with
    | zero => cases f <;> cases g <;> simp [forward, ds]
    | succ t =>
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
      obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
      by_cases hc : 1 < ds (t + 1) ∧ ds (t + 1) ∣ t + 1
      · have hlt := Nat.div_lt_self (Nat.succ_pos t) hc.1
        simp only [forward, if_pos hc]
        rw [ih _ hlt f g (by omega) (by omega)]
      · simp [forward, hc]

private theorem forward_chain (f x : ℕ)
    (lo : 10 ≤ (forward f x).2) (hi : (forward f x).2 < 100)
    (sum : ds (forward f x).2 = 10) : Chain x (forward f x).1 := by
  induction f generalizing x with
  | zero => exact Chain.root lo hi sum
  | succ f ih =>
    by_cases h : 1 < ds x ∧ ds x ∣ x
    · simp only [forward, if_pos h] at *
      have hc := Chain.extend (ih _ lo hi sum) h.1 (d := ds x)
      have he : ds x * (x / ds x) = x := by
        rw [Nat.mul_comm, Nat.div_mul_cancel h.2]
      rw [he] at hc
      exact hc rfl
    · simp only [forward, if_neg h] at *
      exact Chain.root lo hi sum

private theorem root_no_div (y : ℕ) (lo : 10 ≤ y) (hi : y < 100) (hs : ds y = 10) :
    ¬ 10 ∣ y := by
  have table : ∀ v : Fin 100, 10 ≤ v.val → ds v.val = 10 → ¬ 10 ∣ v.val := by decide +kernel
  exact table ⟨y, hi⟩ lo hs

private theorem chain_trace {x k : ℕ} (c : Chain x k) :
    0 < x ∧ (trace x).1 = k ∧ 10 ≤ (trace x).2 ∧ (trace x).2 < 100 ∧
    ds (trace x).2 = 10 := by
  induction c with
  | @root y lo hi hs =>
    have hstop : ¬ (1 < ds y ∧ ds y ∣ y) := by
      rw [hs]
      exact fun h => root_no_div y lo hi hs h.2
    have t : trace y = (0, y) := by
      unfold trace
      obtain ⟨z, hz⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
      conv_lhs => arg 1; rw [hz]
      simp [forward, hstop]
    exact ⟨by omega, by rw [t], by simpa [t], by simpa [t], by simpa [t]⟩
  | @extend y k d prev hd hs ih =>
    have hlt : y < d*y := by nlinarith [ih.1]
    have hstep : 1 < ds (d*y) ∧ ds (d*y) ∣ d*y := by simp [hs, hd]
    have teq : trace (d*y) = ((trace y).1 + 1, (trace y).2) := by
      unfold trace
      obtain ⟨z, hz⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d*y ≠ 0)
      conv_lhs => arg 1; rw [hz]
      rw [forward, if_pos hstep]
      simp only [hs, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
      rw [fuel_irrelevant y z y (by omega) (by omega)]
    rw [teq]
    exact ⟨by omega, by simp [ih.2.1], ih.2.2⟩

private theorem step_sum (x : ℕ) : ds (x * 10) = ds x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rfl
  · simp [ds, Nat.mul_comm x 10, Nat.digits_base_mul (by decide : 1 < 10) hx]

private theorem chain_shift {x k : ℕ} (c : Chain x k) : Chain (x*10) (k+1) := by
  induction c with
  | @root y lo hi hs =>
    rw [Nat.mul_comm]
    apply Chain.extend (Chain.root lo hi hs) (by decide : 1 < 10)
    simpa only [Nat.mul_comm 10 y, step_sum] using hs
  | @extend y k d prev hd hs ih =>
    rw [Nat.mul_assoc]
    apply Chain.extend ih hd
    simpa only [← Nat.mul_assoc, step_sum] using hs

private theorem qualify_ten {x : ℕ} (q : Qualifies x) : Qualifies (x*10) := by
  obtain ⟨hk, hlen, lo, hi, hs⟩ := q
  have c := forward_chain x x lo hi hs
  have hx := (chain_trace c).1
  have c' := chain_trace (chain_shift c)
  refine ⟨?_, ?_, c'.2.2⟩
  · rw [c'.2.1]
    omega
  · change (Nat.digits 10 (x*10)).length = _
    rw [c'.2.1]
    rw [Nat.mul_comm x 10, Nat.digits_base_mul (by decide : 1 < 10) hx]
    change digits x + 1 = _
    change digits x + 1 = (trace x).1 + 1 + 2
    omega

private theorem qualify_shifts {x : ℕ} (q : Qualifies x) (e : ℕ) : Qualifies (x*10^e) := by
  induction e with
  | zero => simpa using q
  | succ e ih => simpa [pow_succ, Nat.mul_assoc] using qualify_ten ih

end HarshadCertificate

namespace HarshadCertificate
open OMA.S_oeis_a389364

private instance decideQualifies (a : ℕ) : Decidable (Qualifies a) := by
  unfold Qualifies
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem origin_checks : ∀ a ∈ origins, Qualifies a ∧
    (10 ∣ a → ¬ Qualifies (a / 10)) ∧ (a ≤ 9723402 ∨ a = 74401740) := by
  decide +kernel

private theorem origin_primitive {h : ℕ} (ho : h ∈ origins) : Primitive h := by
  obtain ⟨q, short, _⟩ := origin_checks h ho
  refine ⟨q, ?_⟩
  rintro ⟨a, e, ha, he, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [pow_succ, ← Nat.mul_assoc] at short
  have hdiv : 10 ∣ a * 10 ^ k * 10 := by simp
  exact short hdiv (by simpa using qualify_shifts ha k)

set_option maxRecDepth 4000 in
theorem finish (classification : ∀ {h k : ℕ}, Chain h k → 0 < k → digits h = k + 2 →
      ∃ a ∈ origins, ∃ e : ℕ, h = a * 10^e) : type_of% @OMA.S_oeis_a389364.main := by
  have covered {h : ℕ} (q : Qualifies h) : ∃ a ∈ origins, ∃ e : ℕ, h = a * 10 ^ e := by
    obtain ⟨hk, hlen, lo, hi, hs⟩ := q
    exact classification (forward_chain h h lo hi hs) hk hlen
  have primitive_mem {h : ℕ} (p : Primitive h) : h ∈ origins := by
    obtain ⟨a, ha, e, rfl⟩ := covered p.1
    cases e with
    | zero => simpa using ha
    | succ e => exact (p.2 ⟨a, e+1, (origin_checks a ha).1, by omega, rfl⟩).elim
  refine ⟨origin_primitive (by decide), origin_primitive (by decide),
    fun h => ⟨primitive_mem, origin_primitive⟩, fun h => ⟨covered, ?_⟩,
    fun h p => (origin_checks h (primitive_mem p)).2.2, by decide⟩
  rintro ⟨a, ha, e, rfl⟩
  exact qualify_shifts (origin_checks a ha).1 e

end HarshadCertificate

theorem OMA.solution : type_of% @OMA.S_oeis_a389364.main := by
  exact HarshadCertificate.finish HarshadCertificate.classify

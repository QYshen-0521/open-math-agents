import OMAStatements.S_oeis_a340708

namespace MathResearch
open OMA.S_oeis_a340708

def edgeCurrent {n : ℕ} (E : Resistors n) (u : Vertex n → ℚ)
    (v : Vertex n) : ℚ :=
  ∑ e : Fin n,
    ((if (E e).1 = v then u v - u (E e).2 else 0) +
     (if (E e).2 = v then u v - u (E e).1 else 0))

private theorem pairing {n : ℕ} (E : Resistors n) (a b : Vertex n → ℚ) :
    (∑ v, a v * edgeCurrent E b v) =
      ∑ e, (a (E e).1 - a (E e).2) * (b (E e).1 - b (E e).2) := by
  unfold edgeCurrent
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [mul_add, mul_ite, Finset.sum_add_distrib] <;> ring

private theorem sourcePair {n : ℕ} (a : Vertex n → ℚ)
    {s t : Vertex n} (hst : s ≠ t) (d : ℚ) :
    (∑ v, a v * (if v = s then d else if v = t then -d else 0)) =
      (a s - a t) * d := by
  have h (v : Vertex n) :
      (if v = s then d else if v = t then -d else 0) =
        (if v = s then d else 0) - (if v = t then d else 0) := by
    by_cases hs : v = s
    · subst v
      simp [hst]
    · by_cases ht : v = t
      · subst v
        simp [Ne.symm hst]
      · simp [hs, ht]
  simp_rw [h, mul_sub, mul_ite]
  simp [Finset.sum_sub_distrib, sub_mul]

theorem s2 {n : ℕ} (E : Resistors n) {s t : Vertex n} (hst : s ≠ t)
    (hp : ∀ e, OnTerminalPath E s t e)
    (z : Vertex n → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hz : ∀ v, edgeCurrent E (fun w => (z w : ℚ)) v =
      (if v = s then (D : ℚ) else if v = t then -(D : ℚ) else 0)) :
    let r := ((z s : ℚ) - (z t : ℚ)) / (D : ℚ)
    IsResistance n r ∧
      ∀ u : Vertex n → ℚ, (∀ v, edgeCurrent E u v =
        (if v = s then 1 else if v = t then -1 else 0)) →
        u s - u t = r := by
  dsimp only
  have hn : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  let b : Vertex n → ℚ := fun v => (z v : ℚ)
  constructor
  · refine ⟨E, s, t, hst, hp, fun v => b v / D, ?_, ?_⟩
    · exact sub_div _ _ _
    · intro v
      calc
        _ = edgeCurrent E b v / D := by
          unfold edgeCurrent
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro e _
          by_cases h : (E e).1 = v <;> by_cases k : (E e).2 = v <;>
            simp [h, k, sub_div, add_div]
        _ = _ := by
          dsimp only [b]
          rw [hz]
          split_ifs <;> simp [hn]
  · intro u hu
    apply (eq_div_iff hn).2
    calc
      (u s - u t) * (D : ℚ) = ∑ v, u v * edgeCurrent E b v := by
        dsimp only [b]
        simp_rw [hz]
        exact (sourcePair u hst _).symm
      _ = ∑ v, b v * edgeCurrent E u v := by
        rw [pairing, pairing]
        apply Finset.sum_congr rfl
        intro e _
        exact mul_comm _ _
      _ = (z s : ℚ) - (z t : ℚ) := by
        simp_rw [hu]
        simpa [b] using sourcePair b hst 1

end MathResearch

namespace MathResearch

theorem s4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (x : ι → ℚ) (s : ι)
    (hA : A.det ≠ 0)
    (hx : ∀ j, (∑ k, (A j k : ℚ) * x k) = if j = s then 1 else 0) :
    ∀ i, x i = (A.adjugate i s : ℚ) / (A.det : ℚ) := by
  classical
  intro i
  have entry (k : ι) :
      (∑ j, (A.adjugate i j : ℚ) * (A j k : ℚ)) =
        (if i = k then (A.det : ℚ) else 0) := by
    have h := congrArg (fun M : Matrix ι ι ℤ => M i k) (Matrix.adjugate_mul A)
    by_cases hik : i = k
    · subst k
      simp [Matrix.mul_apply, Matrix.smul_apply] at h
      simp only [if_pos rfl]
      exact_mod_cast h
    · simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hik] at h
      rw [if_neg hik]
      exact_mod_cast h
  have row : (A.adjugate i s : ℚ) = (A.det : ℚ) * x i := by
    calc
      (A.adjugate i s : ℚ) =
          ∑ j, (A.adjugate i j : ℚ) * (if j = s then 1 else 0) := by
            simp [mul_ite]
      _ = ∑ j, ∑ k, ((A.adjugate i j : ℚ) * (A j k : ℚ)) * x k := by
            simp_rw [← hx, Finset.mul_sum, mul_assoc]
      _ = ∑ k, (∑ j, (A.adjugate i j : ℚ) * (A j k : ℚ)) * x k := by
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_mul]
      _ = (A.det : ℚ) * x i := by
            simp_rw [entry]
            simp [ite_mul]
  apply (eq_div_iff (by exact_mod_cast hA : (A.det : ℚ) ≠ 0)).2
  exact (mul_comm _ _).trans row.symm

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

theorem s5 {n : ℕ} (E : Resistors n) (s t : Vertex n)
    (hp : ∀ e, OnTerminalPath E s t e)
    (u : Vertex n → ℚ) (ht : u t = 0)
    (hu : ∀ v, v ≠ t → edgeCurrent E u v = 0)
    (hiso : ∀ v, (∀ e, (E e).1 ≠ v ∧ (E e).2 ≠ v) → u v = 0) :
    ∀ v, u v = 0 := by
  classical
  let d := fun e : Fin n => u (E e).1 - u (E e).2
  have energy : (∑ e, d e * d e) = 0 := by
    change (∑ e, (u (E e).1 - u (E e).2) * (u (E e).1 - u (E e).2)) = 0
    rw [← pairing]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v = t
    · simp [hv, ht]
    · simp [hu v hv]
  have flat (e : Fin n) : u (E e).1 = u (E e).2 := by
    have hle : d e * d e ≤ ∑ k, d k * d k :=
      Finset.single_le_sum (fun k _ => mul_self_nonneg (d k)) (Finset.mem_univ e)
    rw [energy] at hle
    have hz : d e = 0 := by nlinarith [sq_nonneg (d e)]
    exact sub_eq_zero.mp hz
  have ends (e : Fin n) : u (E e).1 = 0 ∧ u (E e).2 = 0 := by
    obtain ⟨l, w, p, _, hlast, _, hstep, j, hj⟩ := hp e
    have adj (k : Fin l) : u (w k.castSucc) = u (w k.succ) := by
      have h := flat (p k)
      rcases hstep k with h' | h'
      · simpa [h'] using h
      · simpa [h'] using h.symm
    have same (i : Fin (l+1)) : u (w i) = u (w 0) := by
      induction i using Fin.induction with
      | zero => rfl
      | succ k ih => exact (adj k).symm.trans ih
    have h0 := (same (Fin.last l)).symm
    rw [hlast, ht] at h0
    have allz (i : Fin (l+1)) := (same i).trans h0
    have he := hstep j
    rw [hj] at he
    rcases he with h | h <;> simp [h, allz]
  intro v
  by_cases h : ∀ e, (E e).1 ≠ v ∧ (E e).2 ≠ v
  · exact hiso v h
  · by_contra hn
    apply h
    intro e
    constructor
    · intro he
      exact hn (he ▸ (ends e).1)
    · intro he
      exact hn (he ▸ (ends e).2)

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private def sel6 {n : ℕ} (v k : Vertex n) : ℤ :=
  if k = v then 1 else 0

def ground6 {n : ℕ} (E : Resistors n) (t : Vertex n) :
    Matrix (Vertex n) (Vertex n) ℤ := fun v k =>
  if v = t ∨ (∀ e, (E e).1 ≠ v ∧ (E e).2 ≠ v) then sel6 v k
  else ∑ e,
    ((if (E e).1 = v then sel6 v k - sel6 (E e).2 k else 0) +
     (if (E e).2 = v then sel6 v k - sel6 (E e).1 k else 0))

private theorem dotSel6 {n : ℕ} (u : Vertex n → ℚ) (v : Vertex n) :
    (∑ k, (sel6 v k : ℚ) * u k) = u v := by
  simp [sel6, ite_mul]

private theorem row6 {n : ℕ} (E : Resistors n) (t v : Vertex n)
    (u : Vertex n → ℚ) :
    (∑ k, (ground6 E t v k : ℚ) * u k) =
      if v = t ∨ (∀ e, (E e).1 ≠ v ∧ (E e).2 ≠ v) then u v
      else edgeCurrent E u v := by
  classical
  by_cases h : v = t ∨ (∀ e, (E e).1 ≠ v ∧ (E e).2 ≠ v)
  · simpa only [ground6, if_pos h] using dotSel6 u v
  · simp only [ground6, if_neg h, Int.cast_sum, Finset.sum_mul, edgeCurrent]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases a : (E e).1 = v <;> by_cases b : (E e).2 = v <;>
      simp [a, b, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, dotSel6]

theorem s6 {n : ℕ} (E : Resistors n) (s t : Vertex n)
    (hp : ∀ e, OnTerminalPath E s t e) (u : Vertex n → ℚ)
    (hu : ∀ v, (∑ k, (ground6 E t v k : ℚ) * u k) = 0) :
    u = 0 := by
  classical
  have hr := hu
  simp_rw [row6] at hr
  apply funext
  apply s5 E s t hp u
  · simpa using hr t
  · intro v hv
    by_cases hi : ∀ e, (E e).1 ≠ v ∧ (E e).2 ≠ v
    · unfold edgeCurrent
      apply Finset.sum_eq_zero
      intro e _
      simp [(hi e).1, (hi e).2]
    · simpa [hv, hi] using hr v
  · intro v hi
    simpa [hi] using hr v

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private theorem nonsing8 {n : ℕ} (E : Resistors n) (s t : Vertex n)
    (hp : ∀ e, OnTerminalPath E s t e) : (ground6 E t).det ≠ 0 := by
  classical
  let A := ground6 E t
  let f := Int.castRingHom ℚ
  let M : Matrix (Vertex n) (Vertex n) ℚ := A.map f
  intro h
  have hh : A.det = 0 := h
  have hc : f A.det = 0 := by rw [hh, map_zero]
  have hd : M.det = 0 := by
    rw [RingHom.map_det] at hc
    exact hc
  have hex : ∃ x : Vertex n → ℚ, x ≠ 0 ∧ M.mulVec x = 0 := by
    first
    | exact Matrix.exists_mulVec_eq_zero_iff.mpr hd
    | exact (Matrix.exists_mulVec_eq_zero_iff M).mpr hd
    | exact?
  obtain ⟨x, hx, hk⟩ := hex
  apply hx
  apply s6 E s t hp
  intro v
  exact congrFun hk v

theorem s8 {n : ℕ} {r : ℚ} (hr : IsResistance n r) :
    ∃ (E : Resistors n) (s t : Vertex n), s ≠ t ∧
      (∀ e, OnTerminalPath E s t e) ∧ (ground6 E t).det ≠ 0 ∧
      r = ((ground6 E t).adjugate s s : ℚ) / ((ground6 E t).det : ℚ) := by
  classical
  obtain ⟨E, s, t, hst, hp, u, hdrop, hu⟩ := hr
  let I := fun v : Vertex n => ∀ e, (E e).1 ≠ v ∧ (E e).2 ≠ v
  let x := fun v : Vertex n => if I v then (0 : ℚ) else u v - u t
  have ha (e : Fin n) : ¬ I (E e).1 := fun h => (h e).1 rfl
  have hb (e : Fin n) : ¬ I (E e).2 := fun h => (h e).2 rfl
  have hs : ¬ I s := by
    intro h
    have hz : edgeCurrent E u s = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      simp [(h e).1, (h e).2]
    have hone : edgeCurrent E u s = 1 := by
      simpa [edgeCurrent] using hu s
    linarith
  have curr (v : Vertex n) : edgeCurrent E x v = edgeCurrent E u v := by
    unfold edgeCurrent
    apply Finset.sum_congr rfl
    intro e _
    by_cases a : (E e).1 = v <;> by_cases b : (E e).2 = v
    · simp [a, b]
    · subst v
      simp [x, ha, hb, b]
    · subst v
      simp [x, ha, hb, a]
    · simp [a, b]
  have hd := nonsing8 E s t hp
  refine ⟨E, s, t, hst, hp, hd, ?_⟩
  have row (v : Vertex n) :
      (∑ k, (ground6 E t v k : ℚ) * x k) = if v = s then 1 else 0 := by
    rw [row6]
    by_cases ht : v = t
    · subst v
      simp [x, Ne.symm hst]
    · by_cases hi : I v
      · have hvs : v ≠ s := fun h => hs (h ▸ hi)
        change (if v = t ∨ I v then x v else edgeCurrent E x v) = _
        simp [hi, x, hvs]
      · change (if v = t ∨ I v then x v else edgeCurrent E x v) = _
        rw [if_neg (not_or_intro ht hi), curr]
        simpa [edgeCurrent, ht] using hu v
  have ans := s4 (ground6 E t) x s hd row s
  simpa [x, hs, hdrop] using ans

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private theorem attain10 {n : ℕ} (E : Resistors n) (s t : Vertex n)
    (hst : s ≠ t) (hp : ∀ e, OnTerminalPath E s t e) :
    IsResistance n
      (((ground6 E t).adjugate s s : ℚ) / ((ground6 E t).det : ℚ)) := by
  classical
  have hs : ∃ e, (E e).1 = s ∨ (E e).2 = s := by
    have hn := s.isLt
    change s.val < 2 * n at hn
    let e : Fin n := ⟨0, by omega⟩
    obtain ⟨l, w, p, hw, _, _, step, j, _⟩ := hp e
    cases l with
    | zero => exact Fin.elim0 j
    | succ l =>
      refine ⟨p 0, ?_⟩
      rcases step 0 with h | h
      · left
        rw [h]
        exact hw
      · right
        rw [h]
        exact hw
  let A := ground6 E t
  let z := fun v => A.adjugate v s
  let u := fun v => (z v : ℚ)
  let D : ℚ := A.det
  have row (v : Vertex n) :
      (∑ k, (ground6 E t v k : ℚ) * u k) =
        if v = s then D else 0 := by
    have h := congrArg (fun M : Matrix (Vertex n) (Vertex n) ℤ => M v s)
      (Matrix.mul_adjugate A)
    change (∑ k, (A v k : ℚ) * (A.adjugate k s : ℚ)) =
      if v = s then (A.det : ℚ) else 0
    by_cases hv : v = s
    · subst v
      simp [Matrix.mul_apply, Matrix.smul_apply] at h
      rw [if_pos rfl]
      exact_mod_cast h
    · simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hv] at h
      rw [if_neg hv]
      exact_mod_cast h
  have ht : u t = 0 := by
    simpa [row6, Ne.symm hst] using row t
  have off (v : Vertex n) (hv : v ≠ t) :
      edgeCurrent E u v = if v = s then D else 0 := by
    by_cases hi : ∀ e, (E e).1 ≠ v ∧ (E e).2 ≠ v
    · have hn : v ≠ s := by
        intro h
        subst v
        obtain ⟨e, he | he⟩ := hs
        · exact (hi e).1 he
        · exact (hi e).2 he
      rw [if_neg hn]
      apply Finset.sum_eq_zero
      intro e _
      simp [(hi e).1, (hi e).2]
    · simpa [row6, hv, hi] using row v
  have total : (∑ v, edgeCurrent E u v) = 0 := by
    simpa using pairing E (fun _ => (1 : ℚ)) u
  have splitC (v : Vertex n) : edgeCurrent E u v =
      (if v = t then edgeCurrent E u t else 0) +
      (if v = s then D else 0) := by
    by_cases hv : v = t
    · simp [hv, Ne.symm hst]
    · simpa [hv] using off v hv
  have sink : edgeCurrent E u t = -D := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => splitC v)
    rw [total] at h
    simp [Finset.sum_add_distrib] at h
    linarith
  have hz (v : Vertex n) : edgeCurrent E u v =
      (if v = s then D else if v = t then -D else 0) := by
    by_cases hv : v = t
    · simpa [hv, Ne.symm hst] using sink
    · simpa [hv] using off v hv
  have cert := (s2 E hst hp z A.det (nonsing8 E s t hp) hz).1
  change IsResistance n ((u s - u t) / D) at cert
  rw [ht, sub_zero] at cert
  exact cert

theorem s10 {n : ℕ} {r : ℚ} :
    IsResistance n r ↔
      ∃ (E : Resistors n) (s t : Vertex n), s ≠ t ∧
        (∀ e, OnTerminalPath E s t e) ∧
        r = ((ground6 E t).adjugate s s : ℚ) / ((ground6 E t).det : ℚ) := by
  constructor
  · intro hr
    obtain ⟨E, s, t, hst, hp, _, h⟩ := s8 hr
    exact ⟨E, s, t, hst, hp, h⟩
  · rintro ⟨E, s, t, hst, hp, rfl⟩
    exact attain10 E s t hst hp

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private def ic14 {n : ℕ} (E : Resistors n) (z : Vertex n → ℤ)
    (v : Vertex n) : ℤ :=
  ∑ e, ((if (E e).1 = v then z v - z (E e).2 else 0) +
        (if (E e).2 = v then z v - z (E e).1 else 0))

private theorem lift14 {n : ℕ} (E : Resistors n) (z : Vertex n → ℤ)
    (s t : Vertex n) (D : ℤ)
    (h : ∀ v, ic14 E z v = if v = s then D else if v = t then -D else 0) :
    ∀ v, edgeCurrent E (fun w => (z w : ℚ)) v =
      if v = s then (D : ℚ) else if v = t then -(D : ℚ) else 0 := by
  intro v
  have hh := congrArg (fun x : ℤ => (x : ℚ)) (h v)
  simpa [ic14, edgeCurrent, apply_ite (fun x : ℤ => (x : ℚ))] using hh

private theorem path14 {n l : ℕ} {E : Resistors n} {s t : Vertex n}
    (w : Fin (l+1) → Vertex n) (p : Fin l → Fin n)
    (ha : w 0 = s) (hb : w (Fin.last l) = t)
    (hi : ∀ a b, w a = w b → a = b)
    (hc : ∀ j, E (p j) = (w j.castSucc, w j.succ) ∨
                E (p j) = (w j.succ, w j.castSucc)) :
    ∀ e, (∃ j, p j = e) → OnTerminalPath E s t e := by
  intro e he
  exact ⟨l, w, p, ha, hb, fun {a b} => hi a b, hc, he⟩

private def e19 : Resistors 19 :=
  ![(0,1),(0,2),(0,6),(0,7),(1,3),(1,5),(1,8),(2,4),(2,9),
    (3,4),(3,6),(3,7),(4,5),(4,8),(5,6),(5,9),(6,9),(7,8),(7,9)]

private def e20 : Resistors 20 :=
  ![(0,1),(0,4),(0,7),(0,8),(1,2),(1,5),(1,6),(2,7),(2,9),(2,10),
    (3,6),(3,7),(3,10),(4,5),(4,9),(4,10),(5,7),(6,8),(6,9),(8,10)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem paths19 : ∀ e, OnTerminalPath e19 0 1 e := by
  have a := path14 (E := e19) (s := 0) (t := 1) (l := 9)
    ![0,2,4,3,6,5,9,7,8,1] ![1,7,9,10,14,15,18,17,6]
    (by decide) (by decide) (by decide) (by decide)
  have b := path14 (E := e19) (s := 0) (t := 1) (l := 9)
    ![0,2,9,6,3,7,8,4,5,1] ![1,8,16,10,11,17,13,12,5]
    (by decide) (by decide) (by decide) (by decide)
  have c := path14 (E := e19) (s := 0) (t := 1) (l := 3)
    ![0,6,3,1] ![2,10,4]
    (by decide) (by decide) (by decide) (by decide)
  have d := path14 (E := e19) (s := 0) (t := 1) (l := 1)
    ![0,1] ![0] (by decide) (by decide) (by decide) (by decide)
  have f := path14 (E := e19) (s := 0) (t := 1) (l := 3)
    ![0,7,3,1] ![3,11,4]
    (by decide) (by decide) (by decide) (by decide)
  intro e
  fin_cases e <;> first
    | exact a _ (by decide)
    | exact b _ (by decide)
    | exact c _ (by decide)
    | exact d _ (by decide)
    | exact f _ (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem paths20 : ∀ e, OnTerminalPath e20 0 1 e := by
  have a := path14 (E := e20) (s := 0) (t := 1) (l := 10)
    ![0,4,5,7,3,10,8,6,9,2,1] ![1,13,16,11,12,19,17,18,8,4]
    (by decide) (by decide) (by decide) (by decide)
  have b := path14 (E := e20) (s := 0) (t := 1) (l := 8)
    ![0,7,2,9,4,10,3,6,1] ![2,7,8,14,15,12,10,6]
    (by decide) (by decide) (by decide) (by decide)
  have c := path14 (E := e20) (s := 0) (t := 1) (l := 9)
    ![0,8,6,3,7,2,10,4,5,1] ![3,17,10,11,7,9,15,13,5]
    (by decide) (by decide) (by decide) (by decide)
  have d := path14 (E := e20) (s := 0) (t := 1) (l := 1)
    ![0,1] ![0] (by decide) (by decide) (by decide) (by decide)
  intro e
  fin_cases e <;> first
    | exact a _ (by decide)
    | exact b _ (by decide)
    | exact c _ (by decide)
    | exact d _ (by decide)

private def z19 (v : Vertex 19) : ℤ :=
  ([10315,0,6942,4200,4715,4157,6117,5968,3561,5796] : List ℤ).getD v.val 0

private def z20 (v : Vertex 20) : ℤ :=
  ([18265,0,7171,9190,10907,7114,7368,10435,11800,8482,9767] : List ℤ).getD v.val 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem s14 : 22233 ∈ Denominators 19 ∧ 39918 ∈ Denominators 20 := by
  constructor
  · have h := (s2 e19 (s := 0) (t := 1) (by decide) paths19 z19 22233
        (by decide) (lift14 e19 z19 0 1 22233 (by decide +kernel))).1
    refine ⟨_, h, ?_⟩
    rw [show z19 0 = 10315 by rfl, show z19 1 = 0 by rfl]
    norm_num <;> decide +kernel
  · have h := (s2 e20 (s := 0) (t := 1) (by decide) paths20 z20 39918
        (by decide) (lift14 e20 z20 0 1 39918 (by decide +kernel))).1
    refine ⟨_, h, ?_⟩
    rw [show z20 0 = 18265 by rfl, show z20 1 = 0 by rfl]
    norm_num <;> decide +kernel

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

def crown16 : Resistors 20 :=
  ![(0,6),(0,7),(0,8),(0,9),(1,5),(1,7),(1,8),(1,9),
    (2,5),(2,6),(2,8),(2,9),(3,5),(3,6),(3,7),(3,9),
    (4,5),(4,6),(4,7),(4,8)]

private def lab16 (a : Fin 10) : Vertex 20 :=
  ⟨a.val, Nat.lt_trans a.isLt (by decide : 10 < 2 * 20)⟩

private def col16 (a : Fin 10) (v : Vertex 20) : ℤ :=
  if v.val ≥ 10 ∨ v = lab16 a then 0
  else if v.val / 5 = a.val / 5 then 32
  else if v.val % 5 = a.val % 5 then 35 else 27

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem table16 : ∀ (a : Fin 10) (v : Vertex 20),
    ic14 crown16 (col16 a) v =
      (if v.val < 10 then 12 else 0) -
      (if v = lab16 a then 120 else 0) := by decide +kernel

private theorem sub16 (x y : Vertex 20 → ℤ) (v : Vertex 20) :
    ic14 crown16 (fun w => x w - y w) v =
    ic14 crown16 x v - ic14 crown16 y v := by
  unfold ic14
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

private def z16 (a b : Fin 10) (v : Vertex 20) : ℤ :=
  col16 b v - col16 a v

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem drops16 : ∀ a b : Fin 10, a ≠ b →
    let d := z16 a b (lab16 a) - z16 a b (lab16 b)
    d = 64 ∨ d = 70 ∨ d = 54 := by decide +kernel

theorem s16 (s t : Vertex 20) (hst : s ≠ t)
    (hp : ∀ e, OnTerminalPath crown16 s t e)
    (u : Vertex 20 → ℚ)
    (hu : ∀ v, edgeCurrent crown16 u v =
      if v = s then 1 else if v = t then -1 else 0) :
    (u s - u t).den ∈ ({12, 15, 20} : Finset ℕ) := by
  have ends : ∀ e, (crown16 e).1.val < 10 ∧ (crown16 e).2.val < 10 := by
    decide +kernel
  have inactive (v : Vertex 20) (hv : ¬ v.val < 10) :
      edgeCurrent crown16 u v = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have h₁ : (crown16 e).1 ≠ v := fun h => hv (h ▸ (ends e).1)
    have h₂ : (crown16 e).2 ≠ v := fun h => hv (h ▸ (ends e).2)
    simp [h₁, h₂]
  have hs : s.val < 10 := by
    by_contra h
    have hh := hu s
    simp [inactive s h] at hh
  have ht : t.val < 10 := by
    by_contra h
    have hh := hu t
    simp [inactive t h, Ne.symm hst] at hh
  let a : Fin 10 := ⟨s.val, hs⟩
  let b : Fin 10 := ⟨t.val, ht⟩
  have hz (v : Vertex 20) : ic14 crown16 (z16 a b) v =
      if v = s then 120 else if v = t then -120 else 0 := by
    unfold z16
    rw [sub16, table16, table16]
    change (_ - (if v = t then _ else _)) -
      (_ - (if v = s then _ else _)) = _
    by_cases h : v = s <;> by_cases k : v = t
    · exact (hst (h.symm.trans k)).elim
    · simp only [if_pos h, if_neg k] <;> ring
    · simp only [if_neg h, if_pos k] <;> ring
    · simp only [if_neg h, if_neg k] <;> ring
  have heq := (s2 crown16 hst hp (z16 a b) 120 (by decide)
    (lift14 crown16 (z16 a b) s t 120 hz)).2 u hu
  have hd : z16 a b s - z16 a b t = 64 ∨
      z16 a b s - z16 a b t = 70 ∨ z16 a b s - z16 a b t = 54 :=
    drops16 a b (fun h => hst (congrArg lab16 h))
  rw [heq, ← Int.cast_sub]
  rcases hd with h | h | h <;> rw [h] <;> decide +kernel

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

def realized18 {n : ℕ} (E : Resistors n) (r : ℚ) : Prop :=
  ∃ s t : Vertex n, s ≠ t ∧ (∀ e, OnTerminalPath E s t e) ∧
    ∃ u : Vertex n → ℚ, r = u s - u t ∧
      ∀ v, edgeCurrent E u v = if v = s then 1 else if v = t then -1 else 0

theorem transport18 {n : ℕ} {E F : Resistors n}
    (b : Equiv.Perm (Vertex n)) (q : Equiv.Perm (Fin n))
    (h : ∀ e, F (q e) = (b (E e).1, b (E e).2) ∨
               F (q e) = (b (E e).2, b (E e).1))
    {r : ℚ} (hr : realized18 E r) : realized18 F r := by
  obtain ⟨s, t, hst, hp, u, hd, hu⟩ := hr
  let U := fun w => u (b.symm w)
  have pull (v) : U (b v) = u v := by simp [U]
  refine ⟨b s, b t, fun eq => hst (b.injective eq), ?_, U, ?_, ?_⟩
  · intro f
    obtain ⟨e, rfl⟩ := q.surjective f
    obtain ⟨l, w, p, ha, hz, hi, step, j, hj⟩ := hp e
    refine ⟨l, fun i => b (w i), fun i => q (p i),
      congrArg b ha, congrArg b hz, b.injective.comp hi, ?_, j, congrArg q hj⟩
    intro i
    rcases h (p i) with he | he <;> rcases step i with hw | hw <;>
      simp [he, hw]
  · simpa only [pull] using hd
  · intro w
    obtain ⟨v, rfl⟩ := b.surjective w
    have cur : edgeCurrent F U (b v) = edgeCurrent E u v := by
      unfold edgeCurrent
      let term := fun f : Fin n =>
        (if (F f).1 = b v then U (b v) - U (F f).2 else 0) +
        (if (F f).2 = b v then U (b v) - U (F f).1 else 0)
      have reindex : (∑ e, term (q e)) = ∑ f, term f := by
        apply Finset.sum_bij (fun e _ => q e)
        · intros
          exact Finset.mem_univ _
        · intro i _ j _ hij
          exact q.injective hij
        · intro j _
          exact ⟨q.symm j, Finset.mem_univ _, q.apply_symm_apply j⟩
        · intros
          rfl
      change (∑ f, term f) = _
      rw [← reindex]
      apply Finset.sum_congr rfl
      intro e _
      rcases h e with he | he <;>
        simp [term, he, pull, b.injective.eq_iff, add_comm]
    simpa only [cur, b.injective.eq_iff] using hu v

theorem s18 {E : Resistors 20} {r : ℚ}
    (b : Equiv.Perm (Vertex 20)) (q : Equiv.Perm (Fin 20))
    (h : ∀ e, crown16 (q e) = (b (E e).1, b (E e).2) ∨
               crown16 (q e) = (b (E e).2, b (E e).1))
    (hr : realized18 E r) : r.den ∈ ({12, 15, 20} : Finset ℕ) := by
  obtain ⟨s, t, hst, hp, u, hd, hu⟩ := transport18 b q h hr
  rw [hd]
  exact s16 s t hst hp u hu

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

theorem s20 {n k : ℕ} (E : Resistors n) (t : Vertex n)
    (b : Fin k → Vertex n) (a : Fin k) (hi : Function.Injective b)
    (ht : ∀ i, b i ≠ t)
    (active : ∀ i, ∃ e, (E e).1 = b i ∨ (E e).2 = b i)
    (cover : ∀ e, ((E e).1 = t ∨ ∃ i, b i = (E e).1) ∧
                  ((E e).2 = t ∨ ∃ i, b i = (E e).2))
    (u : Vertex n → ℚ)
    (hu : ∀ v, edgeCurrent E u v =
      if v = b a then 1 else if v = t then -1 else 0)
    (hd : ((ground6 E t).submatrix b b).det ≠ 0) :
    u (b a) - u t =
      (((ground6 E t).submatrix b b).adjugate a a : ℚ) /
        (((ground6 E t).submatrix b b).det : ℚ) := by
  classical
  let A := (ground6 E t).submatrix b b
  let d := fun i => u (b i) - u t
  let x := fun v => ∑ i, (sel6 (b i) v : ℚ) * d i
  have xb (i) : x (b i) = d i := by
    simp [x, sel6, hi.eq_iff, ite_mul]
  have xt : x t = 0 := by
    simp [x, sel6, fun i => Ne.symm (ht i)]
  have agrees (v) (h : v = t ∨ ∃ i, b i = v) : x v = u v - u t := by
    rcases h with rfl | ⟨i, rfl⟩
    · simp [xt]
    · exact xb i
  have cur (i) : edgeCurrent E x (b i) = edgeCurrent E u (b i) := by
    unfold edgeCurrent
    apply Finset.sum_congr rfl
    intro e _
    rw [xb, agrees _ (cover e).1, agrees _ (cover e).2]
    simp [d]
  have row (i) : (∑ j, (A i j : ℚ) * d j) = if i = a then 1 else 0 := by
    obtain ⟨e, he⟩ := active i
    have hn : ¬ (∀ f, (E f).1 ≠ b i ∧ (E f).2 ≠ b i) :=
      fun h => he.elim (h e).1 (h e).2
    have h := row6 E t (b i) x
    rw [if_neg (not_or_intro (ht i) hn), cur, hu] at h
    simp only [ht, if_false, hi.eq_iff] at h
    simp only [x, Finset.mul_sum] at h
    rw [Finset.sum_comm] at h
    simpa [A, sel6, ite_mul, mul_ite] using h
  have col (j : Fin k) :
      (∑ i, (A.adjugate a i : ℚ) * (A i j : ℚ)) =
        if a = j then (A.det : ℚ) else 0 := by
    have h := congrArg (fun N : Matrix (Fin k) (Fin k) ℤ => N a j)
      (Matrix.adjugate_mul A)
    by_cases hj : a = j
    · subst j
      rw [if_pos rfl]
      have hz : (∑ i, A.adjugate a i * A i a) = A.det := by
        simpa [Matrix.mul_apply, Matrix.smul_apply] using h
      exact_mod_cast hz
    · rw [if_neg hj]
      have hz : (∑ i, A.adjugate a i * A i j) = 0 := by
        simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hj] using h
      exact_mod_cast hz
  change d a = (A.adjugate a a : ℚ) / (A.det : ℚ)
  apply (eq_div_iff (by exact_mod_cast hd : (A.det : ℚ) ≠ 0)).2
  calc
    d a * (A.det : ℚ) =
        ∑ j, (∑ i, (A.adjugate a i : ℚ) * (A i j : ℚ)) * d j := by
          simp_rw [col]
          simp [ite_mul, mul_comm]
    _ = ∑ i, (A.adjugate a i : ℚ) * (∑ j, (A i j : ℚ) * d j) := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
    _ = (A.adjugate a a : ℚ) := by simp [row, mul_ite]

end MathResearch

namespace MathResearch

inductive SPpair21 : ℕ → ℕ → ℕ → Prop where
  | unit : SPpair21 1 1 1
  | series {i j a b c d} : SPpair21 i a b → SPpair21 j c d →
      SPpair21 (i+j) (a*d+b*c) (b*d)
  | parallel {i j a b c d} : SPpair21 i a b → SPpair21 j c d →
      SPpair21 (i+j) (a*c) (a*d+b*c)

private theorem seriesNorm21 (a b c d : ℕ) :
    3*((a*d+b*c)^2+(b*d)^2) ≤ 4*(a^2+b^2)*(c^2+d^2) := by
  have aux (x y z w : ℤ) :
      3*((x*w+y*z)^2+(y*w)^2) ≤ 4*(x^2+y^2)*(z^2+w^2) := by
    nlinarith only [sq_nonneg (2*x*z-y*w), sq_nonneg (x*w-y*z)]
  exact_mod_cast aux (a : ℤ) b c d

private theorem join21 {i j X Y Z : ℕ}
    (hx : 4*3^i*X ≤ 3*8^i) (hy : 4*3^j*Y ≤ 3*8^j)
    (hz : 3*Z ≤ 4*X*Y) :
    4*3^(i+j)*Z ≤ 3*8^(i+j) := by
  have h := Nat.mul_le_mul hx hy
  have k := Nat.mul_le_mul_left (4*(3^i*3^j)) hz
  simp only [pow_add]
  nlinarith only [h, k]

private theorem invariant21 {n p q : ℕ} (h : SPpair21 n p q) :
    4*3^n*(p^2+q^2) ≤ 3*8^n := by
  induction h with
  | unit => decide
  | series _ _ hx hy =>
    exact join21 hx hy (seriesNorm21 _ _ _ _)
  | @parallel i j a b c d _ _ hx hy =>
    apply join21 hx hy
    simpa only [add_comm, mul_comm, add_left_comm, add_assoc]
      using seriesNorm21 b a d c

theorem s21 {n p q : ℕ} (h : SPpair21 n p q) :
    (n = 19 → q < 10000) ∧ (n = 20 → q < 16000) := by
  have k := invariant21 h
  constructor <;> rintro rfl <;> norm_num at k <;> by_contra! hg
  · have hh := Nat.mul_le_mul hg hg
    nlinarith only [k, hh, Nat.zero_le (p^2)]
  · have hh := Nat.mul_le_mul hg hg
    nlinarith only [k, hh, Nat.zero_le (p^2)]

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private def inj23 {n : ℕ} (a b v : Vertex n) : ℤ :=
  (if a = v then 1 else 0) - (if b = v then 1 else 0)

private def term23 {n : ℕ} (p : Vertex n × Vertex n)
    (z : Vertex n → ℤ) (v : Vertex n) : ℤ :=
  (z p.1 - z p.2) * inj23 p.1 p.2 v

private theorem sum23 {n : ℕ} (E : Resistors n) (z : Vertex n → ℤ)
    (v : Vertex n) : ic14 E z v = ∑ j, term23 (E j) z v := by
  unfold ic14
  apply Finset.sum_congr rfl
  intro j _
  unfold term23 inj23
  by_cases h : (E j).1 = v <;> by_cases k : (E j).2 = v <;>
    simp [h, k]

private theorem source23 {n : ℕ} (a b v : Vertex n) (h : a ≠ b) (D : ℤ) :
    D * inj23 a b v = if v = a then D else if v = b then -D else 0 := by
  by_cases ha : v = a
  · subst v
    simp [inj23, h.symm]
  · by_cases hb : v = b
    · subst v
      simp [inj23, h, h.symm]
    · simp [inj23, ha, hb, Ne.symm ha, Ne.symm hb]

theorem s23 {n : ℕ} (E : Resistors n) (i : Fin n)
    (loop : (E i).1 = (E i).2) (s t x y : Vertex n)
    (hst : s ≠ t) (hxy : x ≠ y)
    (U W : Vertex n → ℤ) (D : ℤ)
    (hu : ∀ v, ic14 E U v = if v = s then D else if v = t then -D else 0)
    (hw : ∀ v, ic14 E W v = if v = x then D else if v = y then -D else 0)
    (hp : ∀ j, OnTerminalPath (Function.update E i (x,y)) s t j) :
    let B := D + (W x - W y)
    let C := U x - U y
    let F := Function.update E i (x,y)
    let R : ℚ := ((B * (U s - U t) - C * (W s - W t) : ℤ) : ℚ) /
      ((D * B : ℤ) : ℚ)
    D * B ≠ 0 → IsResistance n R ∧
      ∀ u : Vertex n → ℚ, (∀ v, edgeCurrent F u v =
        if v = s then 1 else if v = t then -1 else 0) → u s - u t = R := by
  intro B C F R hn
  let Z := fun v => B * U v - C * W v
  have dz : Z x - Z y = D * C := by dsimp [Z, B, C]; ring
  have cur (v) : ic14 F Z v = (D * B) * inj23 s t v := by
    have one (j : Fin n) :
        term23 (F j) Z v =
          (B * term23 (E j) U v - C * term23 (E j) W v) +
          (if j = i then D*C*inj23 x y v else 0) := by
      by_cases h : j = i
      · subst j
        simp [F, term23, loop, dz]
      · simp [F, h, term23, Z]
        <;> ring
    rw [sum23]
    simp_rw [one]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← sum23, ← sum23,
      hu, hw, ← source23 s t v hst, ← source23 x y v hxy]
    simp
    <;> ring
  have hz (v) := (cur v).trans (source23 s t v hst (D*B))
  have cert := s2 F hst hp Z (D*B) hn (lift14 F Z s t (D*B) hz)
  have eqR : ((Z s : ℚ) - (Z t : ℚ)) / ((D*B : ℤ) : ℚ) = R := by
    dsimp [R, Z]
    push_cast
    ring
  exact ⟨eqR ▸ cert.1, fun u h => (cert.2 u h).trans eqR⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private def del24 : Resistors 19 :=
  ![(0,6),(0,7),(0,8),(0,9),(1,5),(1,7),(1,8),(1,9),
    (2,5),(2,6),(2,8),(2,9),(3,5),(3,6),(3,7),(3,9),
    (4,5),(4,6),(4,7)]

private def lab24 (a : Fin 10) : Vertex 19 :=
  ⟨a.val, by have := a.isLt; omega⟩

private def p24 (a : Fin 10) (v : Vertex 19) : ℤ :=
  if v.val ≥ 10 ∨ v = lab24 a then 0
  else if v.val / 5 = a.val / 5 then 32
  else if v.val % 5 = a.val % 5 then 35 else 27

private def c24 (a : Fin 10) (v : Vertex 19) : ℤ :=
  66 * p24 a v + (p24 a 4 - p24 a 8) * (p24 8 v - p24 4 v)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem table24 : ∀ (a : Fin 10) (v : Vertex 19),
    ic14 del24 (c24 a) v =
      (if v.val < 10 then 792 else 0) -
      (if v = lab24 a then 7920 else 0) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem s24 {E : Resistors 19} {r : ℚ}
    (b : Equiv.Perm (Vertex 19)) (q : Equiv.Perm (Fin 19))
    (h : ∀ e, del24 (q e) = (b (E e).1, b (E e).2) ∨
               del24 (q e) = (b (E e).2, b (E e).1))
    (hr : realized18 E r) : r.den ≤ 7920 := by
  obtain ⟨s,t,hst,hp,u,hd,hu⟩ := transport18 b q h hr
  have ends : ∀ e, (del24 e).1.val < 10 ∧ (del24 e).2.val < 10 := by
    decide +kernel
  have inactive (v : Vertex 19) (hv : ¬v.val < 10) :
      edgeCurrent del24 u v = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have h₁ : (del24 e).1 ≠ v := fun eq => hv (eq ▸ (ends e).1)
    have h₂ : (del24 e).2 ≠ v := fun eq => hv (eq ▸ (ends e).2)
    simp [h₁,h₂]
  have hs : s.val < 10 := by
    by_contra hn
    have k := hu s
    simp [inactive s hn] at k
  have ht : t.val < 10 := by
    by_contra hn
    have k := hu t
    simp [inactive t hn, hst.symm] at k
  let i : Fin 10 := ⟨s.val,hs⟩
  let j : Fin 10 := ⟨t.val,ht⟩
  let z := fun w => c24 j w - c24 i w
  have hz (v) : ic14 del24 z v =
      if v = s then 7920 else if v = t then -7920 else 0 := by
    have sub : ic14 del24 z v = ic14 del24 (c24 j) v -
        ic14 del24 (c24 i) v := by
      unfold ic14
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      dsimp only [z]
      split_ifs <;> ring
    rw [sub, table24, table24]
    change (_ - (if v = t then _ else _)) -
      (_ - (if v = s then _ else _)) = _
    by_cases k : v = s <;> by_cases l : v = t
    · exact (hst (k.symm.trans l)).elim
    · simp only [if_pos k, if_neg l] <;> ring
    · simp only [if_neg k, if_pos l] <;> ring
    · simp only [if_neg k, if_neg l] <;> ring
  have eq := (s2 del24 hst hp z 7920 (by decide)
    (lift14 del24 z s t 7920 hz)).2 u hu
  have bounds : ∀ a d : Fin 10,
      ((((c24 d (lab24 a) - c24 a (lab24 a) : ℤ) : ℚ) -
        ((c24 d (lab24 d) - c24 a (lab24 d) : ℤ) : ℚ)) /
        (7920 : ℚ)).den ≤ 7920 := by decide +kernel
  rw [hd, eq]
  exact bounds i j

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private theorem flux26 {n : ℕ} (E : Resistors n) (u : Vertex n → ℚ)
    (S : Finset (Vertex n)) :
    (∑ v ∈ S, edgeCurrent E u v) =
      ∑ e, ((if (E e).1 ∈ S then u (E e).1 - u (E e).2 else 0) +
        (if (E e).2 ∈ S then u (E e).2 - u (E e).1 else 0)) := by
  classical
  unfold edgeCurrent
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_add_distrib]
  simp [eq_comm]

theorem s26 {n : ℕ} (E : Resistors n) (s t : Vertex n)
    (u : Vertex n → ℚ) (hu : ∀ v, edgeCurrent E u v =
      if v = s then 1 else if v = t then -1 else 0) (i : Fin n) :
    |u (E i).1 - u (E i).2| ≤ 1 := by
  classical
  let H := max (u (E i).1) (u (E i).2)
  let S := Finset.univ.filter (fun v : Vertex n => H ≤ u v)
  have mem (v : Vertex n) : v ∈ S ↔ H ≤ u v := by simp [S]
  let f := fun e : Fin n =>
    (if (E e).1 ∈ S then u (E e).1 - u (E e).2 else 0) +
    (if (E e).2 ∈ S then u (E e).2 - u (E e).1 else 0)
  have pos (e : Fin n) : 0 ≤ f e := by
    dsimp only [f]
    simp only [mem]
    split_ifs <;> linarith
  have one : (∑ e, f e) ≤ 1 := by
    change (∑ e, ((if (E e).1 ∈ S then _ else _) +
      (if (E e).2 ∈ S then _ else _))) ≤ _
    rw [← flux26]
    calc
      _ ≤ ∑ v ∈ S, (if v = s then (1 : ℚ) else 0) := by
        apply Finset.sum_le_sum
        intro v _
        rw [hu]
        split_ifs <;> norm_num
      _ ≤ 1 := by by_cases h : s ∈ S <;> simp [h]
  have bound : f i ≤ 1 := le_trans
    (Finset.single_le_sum (f := f) (fun e _ => pos e) (Finset.mem_univ i)) one
  rcases lt_trichotomy (u (E i).1) (u (E i).2) with h | h | h
  · have hh : H = u (E i).2 := max_eq_right h.le
    simp [f, mem, hh, not_le_of_gt h] at bound
    rw [abs_of_neg (sub_neg.mpr h)]
    linarith
  · simp [h]
  · have hh : H = u (E i).1 := max_eq_left h.le
    simpa [f, mem, hh, not_le_of_gt h, abs_of_nonneg (sub_nonneg.mpr h.le)]
      using bound

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private theorem den27 (r : ℚ) (p q : ℤ) (hq : q ≠ 0)
    (h : r = (p : ℚ) / (q : ℚ)) : r.den ∣ q.natAbs := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have rep : (r.num : ℚ) / (r.den : ℚ) = r := by
    exact Rat.num_div_den r
  have cross := (div_eq_div_iff hd hq').mp (rep.trans h)
  have z : r.num * q = p * (r.den : ℤ) := by exact_mod_cast cross
  have nz := congrArg Int.natAbs z
  have m : r.num.natAbs * q.natAbs = p.natAbs * r.den := by
    simpa [Int.natAbs_mul] using nz
  have dvd : r.den ∣ r.num.natAbs * q.natAbs := by
    rw [m]
    exact dvd_mul_left _ _
  exact r.reduced.symm.dvd_of_dvd_mul_left dvd

theorem s27 {n k : ℕ} (E : Resistors n) (t : Vertex n)
    (b : Fin k → Vertex n) (a : Fin k) (hi : Function.Injective b)
    (ht : ∀ i, b i ≠ t)
    (active : ∀ i, ∃ e, (E e).1 = b i ∨ (E e).2 = b i)
    (cover : ∀ e, ((E e).1 = t ∨ ∃ i, b i = (E e).1) ∧
                  ((E e).2 = t ∨ ∃ i, b i = (E e).2))
    (u : Vertex n → ℚ)
    (hu : ∀ v, edgeCurrent E u v =
      if v = b a then 1 else if v = t then -1 else 0)
    (g p q : ℤ) (hg : g ≠ 0) (hq : q ≠ 0)
    (hA : ((ground6 E t).submatrix b b).adjugate a a = g * p)
    (hD : ((ground6 E t).submatrix b b).det = g * q) :
    (u (b a) - u t).den ∣ q.natAbs := by
  have hd : ((ground6 E t).submatrix b b).det ≠ 0 := by
    rw [hD]
    exact mul_ne_zero hg hq
  apply den27 _ p q hq
  rw [s20 E t b a hi ht active cover u hu hd, hA, hD]
  push_cast
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  field_simp [hg', hq'] <;> ring

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private theorem bundle28 {n : ℕ} (E : Resistors n) (u : Vertex n → ℚ)
    (s t x y : Vertex n) (S : Finset (Vertex n)) (P : Finset (Fin n))
    (hs : s ∈ S) (ht : t ∉ S) (hx : x ∈ S) (hy : y ∉ S)
    (cross : ∀ e ∈ P, E e = (x,y) ∨ E e = (y,x))
    (rest : ∀ e ∉ P, ((E e).1 ∈ S ↔ (E e).2 ∈ S))
    (hu : ∀ v, edgeCurrent E u v =
      if v = s then 1 else if v = t then -1 else 0) :
    (P.card : ℚ) * (u x - u y) = 1 := by
  classical
  have src : (∑ v ∈ S, edgeCurrent E u v) = 1 := by
    have h (v) (hv : v ∈ S) :
        edgeCurrent E u v = if v = s then 1 else 0 := by
      have hn : v ≠ t := fun eq => ht (eq ▸ hv)
      simp [hu, hn]
    rw [Finset.sum_congr rfl h]
    simp [hs]
  rw [flux26] at src
  have term (e : Fin n) :
      ((if (E e).1 ∈ S then u (E e).1 - u (E e).2 else 0) +
       (if (E e).2 ∈ S then u (E e).2 - u (E e).1 else 0)) =
      if e ∈ P then u x - u y else 0 := by
    by_cases he : e ∈ P
    · rcases cross e he with h | h <;> simp [he,h,hx,hy]
    · have h := rest e he
      by_cases a : (E e).1 ∈ S
      · simp [he,a,h.mp a]
      · have b : (E e).2 ∉ S := fun hb => a (h.mpr hb)
        simp [he,a,b]
  simp_rw [term] at src
  simpa [Finset.sum_ite_mem, mul_sub] using src

private theorem cost28 (m : ℕ) : (m : ℚ) ≤ (3/2 : ℚ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases h : m < 2
    · interval_cases m <;> norm_num
    · have hm : (2 : ℚ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      rw [pow_succ, Nat.cast_succ]
      linarith

private theorem chain28 (k : ℕ) (f : Fin (k+1) → ℚ) (m : Fin k → ℕ)
    (h : ∀ i, (m i : ℚ) * (f i.castSucc - f i.succ) = 1) :
    ∃ p q : ℕ, 0 < q ∧ (q : ℚ) ≤ (3/2 : ℚ)^(∑ i, m i) ∧
      (q : ℚ) * (f 0 - f (Fin.last k)) = p := by
  induction k with
  | zero => exact ⟨0,1, by decide, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨p,q,hq,hcost,he⟩ :=
      ih (fun j => f j.succ) (fun j => m j.succ) (fun j => h j.succ)
    have h0 := h 0
    change (m 0 : ℚ) * (f 0 - f 1) = 1 at h0
    have hm : 0 < m 0 := by
      by_contra! hn
      have hz : m 0 = 0 := by omega
      simp [hz] at h0
    refine ⟨q + m 0 * p, m 0 * q, Nat.mul_pos hm hq, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, pow_add, Nat.cast_mul]
      exact mul_le_mul (cost28 _) hcost (by positivity) (by positivity)
    · change (q : ℚ) * (f 1 - f (Fin.last k).succ) = p at he
      change ((m 0 * q : ℕ) : ℚ) * (f 0 - f (Fin.last k).succ) = _
      push_cast
      linear_combination (q : ℚ) * h0 + (m 0 : ℚ) * he

theorem s28 {n k : ℕ} (E : Resistors n) (s t : Vertex n)
    (u : Vertex n → ℚ) (hu : ∀ v, edgeCurrent E u v =
      if v = s then 1 else if v = t then -1 else 0)
    (w : Fin (k+1) → Vertex n) (ha : w 0 = s) (hb : w (Fin.last k) = t)
    (S : Fin k → Finset (Vertex n)) (P : Fin k → Finset (Fin n))
    (side : ∀ i, s ∈ S i ∧ t ∉ S i ∧ w i.castSucc ∈ S i ∧ w i.succ ∉ S i)
    (cross : ∀ i e, e ∈ P i →
      E e = (w i.castSucc,w i.succ) ∨ E e = (w i.succ,w i.castSucc))
    (rest : ∀ i e, e ∉ P i → ((E e).1 ∈ S i ↔ (E e).2 ∈ S i))
    (budget : (∑ i, (P i).card) ≤ 20) : (u s - u t).den < 3326 := by
  obtain ⟨p,q,hq,hcost,he⟩ := chain28 k (fun j => u (w j))
    (fun i => (P i).card) (fun i => bundle28 E u s t _ _ (S i) (P i)
      (side i).1 (side i).2.1 (side i).2.2.1 (side i).2.2.2
      (cross i) (rest i) hu)
  simp only [ha,hb] at he
  have hn : (q : ℚ) ≠ 0 := by positivity
  have rep : u s - u t = (p : ℚ) / q :=
    (eq_div_iff hn).2 (by simpa [mul_comm] using he)
  have dvd := den27 _ (p : ℤ) (q : ℤ) (by positivity) (by simpa using rep)
  have leq : (u s - u t).den ≤ q := Nat.le_of_dvd hq (by simpa using dvd)
  have hh : (q : ℚ) ≤ (3/2 : ℚ)^20 :=
    hcost.trans (pow_le_pow_right₀ (by norm_num) budget)
  have ltq : (q : ℚ) < 3326 := hh.trans_lt (by norm_num)
  exact lt_of_le_of_lt leq (by exact_mod_cast ltq)

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private def list30 : Fin 20 → Fin 10 × Fin 10 :=
  ![(0,2),(0,3),(1,2),(1,3),(2,4),(2,5),(3,4),(3,5),
    (4,6),(4,7),(5,6),(5,7),(6,8),(6,9),(7,8),(7,9),
    (8,0),(8,1),(9,0),(9,1)]

private def lab30 {n : ℕ} (hn : 10 ≤ 2*n) (a : Fin 10) : Vertex n :=
  ⟨a.val, lt_of_lt_of_le a.isLt hn⟩

private def graph30 {n : ℕ} (hn : 10 ≤ 2*n) (hm : n ≤ 20) : Resistors n :=
  fun e => let p := list30 (Fin.castLE hm e)
           (lab30 hn p.1, lab30 hn p.2)

private def p30 (a : Fin 10) (v : ℕ) : ℤ :=
  if v ≥ 10 then 0 else
  if v / 2 = a.val / 2 then (if v = a.val then -5 else 5)
  else if (v / 2 + 1) % 5 = a.val / 2 ∨
          (a.val / 2 + 1) % 5 = v / 2 then 4 else 6

private def c30 (n : ℕ) (a : Fin 10) (v : ℕ) : ℤ :=
  if n = 20 then p30 a v else
  22 * p30 a v + (p30 a 9 - p30 a 1) * (p30 1 v - p30 9 v)

private def scale30 (n : ℕ) : ℤ := if n = 20 then 40 else 880

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem s30 {n : ℕ} (hn : n = 19 ∨ n = 20)
    {E : Resistors n} {r : ℚ}
    (b : Equiv.Perm (Vertex n)) (q : Equiv.Perm (Fin n))
    (h : ∀ e, graph30 (by omega : 10 ≤ 2*n) (by omega) (q e) =
                (b (E e).1, b (E e).2) ∨
              graph30 (by omega : 10 ≤ 2*n) (by omega) (q e) =
                (b (E e).2, b (E e).1))
    (hr : realized18 E r) : r.den ≤ if n = 20 then 20 else 176 := by
  let G := graph30 (by omega : 10 ≤ 2*n) (by omega)
  obtain ⟨s,t,hst,hp,u,hd,hu⟩ := transport18 b q h hr
  change ∀ v, edgeCurrent G u v = _ at hu
  have ends (e : Fin n) : (G e).1.val < 10 ∧ (G e).2.val < 10 :=
    ⟨(list30 (Fin.castLE (by omega : n ≤ 20) e)).1.isLt,
     (list30 (Fin.castLE (by omega : n ≤ 20) e)).2.isLt⟩
  have inactive (v : Vertex n) (hv : ¬v.val < 10) :
      edgeCurrent G u v = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have h₁ : (G e).1 ≠ v := fun eq => hv (eq ▸ (ends e).1)
    have h₂ : (G e).2 ≠ v := fun eq => hv (eq ▸ (ends e).2)
    simp [h₁,h₂]
  have hs : s.val < 10 := by
    by_contra hn'
    have k := hu s
    simp [inactive s hn'] at k
  have ht : t.val < 10 := by
    by_contra hn'
    have k := hu t
    simp [inactive t hn',hst.symm] at k
  let i : Fin 10 := ⟨s.val,hs⟩
  let j : Fin 10 := ⟨t.val,ht⟩
  have table : ∀ (a : Fin 10) (v : Vertex n),
      ic14 G (fun w => c30 n a w.val) v =
        (if v.val < 10 then scale30 n / 10 else 0) -
        (if v.val = a.val then scale30 n else 0) := by
    dsimp only [G]
    rcases hn with rfl | rfl <;> decide +kernel
  let z := fun w : Vertex n => c30 n j w.val - c30 n i w.val
  have hz (v) : ic14 G z v =
      if v = s then scale30 n else if v = t then -(scale30 n) else 0 := by
    have sub : ic14 G z v = ic14 G (fun w => c30 n j w.val) v -
        ic14 G (fun w => c30 n i w.val) v := by
      unfold ic14
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      dsimp only [z]
      split_ifs <;> ring
    rw [sub,table,table]
    change (_ - (if v.val = t.val then _ else _)) -
      (_ - (if v.val = s.val then _ else _)) = _
    simp only [Fin.val_inj]
    by_cases a : v = s <;> by_cases d : v = t
    · exact (hst (a.symm.trans d)).elim
    · simp only [if_pos a, if_neg d] <;> ring
    · simp only [if_neg a, if_pos d] <;> ring
    · simp only [if_neg a, if_neg d] <;> ring
  have nz : scale30 n ≠ 0 := by unfold scale30; split <;> decide
  have eq := (s2 G hst hp z _ nz (lift14 G z s t _ hz)).2 u hu
  have bounds : ∀ a d : Fin 10,
      ((((c30 n d a.val - c30 n a a.val : ℤ) : ℚ) -
        ((c30 n d d.val - c30 n a d.val : ℤ) : ℚ)) /
        (scale30 n : ℚ)).den ≤ if n = 20 then 20 else 176 := by
    rcases hn with rfl | rfl <;> decide +kernel
  rw [hd,eq]
  exact bounds i j

end MathResearch

namespace MathResearch

inductive Comp32 : ℕ → ℕ → ℕ → Prop
  | unit : Comp32 1 1 1
  | series {i j a b c d} : Comp32 i a b → Comp32 j c d →
      Comp32 (i+j) (a*d+b*c) (b*d)
  | parallel {i j a b c d} : Comp32 i a b → Comp32 j c d →
      Comp32 (i+j) (a*c) (a*d+b*c)

private def box32 (n x y : ℕ) : Prop :=
  x ≤ Nat.fib (n+1) ∧ y ≤ Nat.fib (n+1) ∧ x+y ≤ Nat.fib (n+2)

private def pt32 (n : ℕ) (b : Bool) : ℕ :=
  if b then Nat.fib (n+1) else Nat.fib n

private lemma corner32 {n x y : ℕ} (h : box32 n x y) (u v K : ℕ)
    (hc : ∀ b : Bool, u * pt32 n b + v * pt32 n (!b) ≤ K) :
    u*x + v*y ≤ K := by
  obtain ⟨hx,hy,hs⟩ := h
  rw [Nat.fib_add_two] at hs
  rcases le_total v u with hv | hu
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hv
    have e := hc true
    simp [pt32] at e
    nlinarith only [e, Nat.mul_le_mul_left w hx, Nat.mul_le_mul_left v hs]
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hu
    have e := hc false
    simp [pt32] at e
    nlinarith only [e, Nat.mul_le_mul_left w hy, Nat.mul_le_mul_left u hs]

private def obj32 (u v a b c d : ℕ) := u*(a*d+b*c)+v*(b*d)

private lemma lift32 {i j a b c d : ℕ} (ha : box32 i a b)
    (hc : box32 j c d) (u v K : ℕ)
    (tab : ∀ x y : Bool, obj32 u v (pt32 i x) (pt32 i (!x))
      (pt32 j y) (pt32 j (!y)) ≤ K) : obj32 u v a b c d ≤ K := by
  have inner (x : Bool) :
      obj32 u v (pt32 i x) (pt32 i (!x)) c d ≤ K := by
    let A := pt32 i x
    let B := pt32 i (!x)
    have h := corner32 hc (u*B) (u*A+v*B) K (by
      intro y
      have e := tab x y
      change obj32 u v A B _ _ ≤ K at e
      unfold obj32 at e
      nlinarith only [e])
    change obj32 u v A B c d ≤ K
    unfold obj32
    nlinarith only [h]
  have h := corner32 ha (u*d) (u*c+v*d) K (by
    intro x
    have e := inner x
    unfold obj32 at e
    nlinarith only [e])
  unfold obj32
  nlinarith only [h]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private lemma table32 : ∀ i j : Fin 21, i.val+j.val ≤ 20 →
    ∀ x y : Bool,
    let a := pt32 i.val x
    let b := pt32 i.val (!x)
    let c := pt32 j.val y
    let d := pt32 j.val (!y)
    obj32 1 0 a b c d ≤ Nat.fib (i.val+j.val+1) ∧
    obj32 0 1 a b c d ≤ Nat.fib (i.val+j.val+1) ∧
    obj32 1 1 a b c d ≤ Nat.fib (i.val+j.val+2) := by decide +kernel

private lemma series32 {i j a b c d} (ha : box32 i a b) (hc : box32 j c d)
    (hn : i+j ≤ 20) : box32 (i+j) (a*d+b*c) (b*d) := by
  have h := table32 ⟨i,by omega⟩ ⟨j,by omega⟩ hn
  refine ⟨?_,?_,?_⟩
  · simpa [obj32] using lift32 ha hc 1 0 _ (fun x y => (h x y).1)
  · simpa [obj32] using lift32 ha hc 0 1 _ (fun x y => (h x y).2.1)
  · simpa [obj32] using lift32 ha hc 1 1 _ (fun x y => (h x y).2.2)

private lemma flip32 {n a b} (h : box32 n a b) : box32 n b a :=
  ⟨h.2.1,h.1,by simpa [Nat.add_comm] using h.2.2⟩

private lemma bound32 {n p q} (h : Comp32 n p q) (hn : n ≤ 20) :
    box32 n p q := by
  induction h with
  | unit => unfold box32; decide
  | series h k ih ik => exact series32 (ih (by omega)) (ik (by omega)) hn
  | parallel h k ih ik =>
    simpa [Nat.add_comm] using
      flip32 (series32 (flip32 (ih (by omega))) (flip32 (ik (by omega))) hn)

theorem s32 {n p q : ℕ} (hn : n = 19 ∨ n = 20) (h : Comp32 n p q)
    (hq : 0 < q) : ((p : ℚ) / q).den ≤ if n = 19 then 6765 else 10946 := by
  have dvd := den27 ((p : ℚ) / q) (p : ℤ) (q : ℤ) (by positivity) (by simp)
  have leq := Nat.le_of_dvd hq (by simpa using dvd : ((p : ℚ) / q).den ∣ q)
  apply leq.trans
  apply (bound32 h (by omega)).2.1.trans
  rcases hn with rfl | rfl <;> decide

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

structure Branch34 (V : Type) where
  x : V
  y : V
  k : ℕ
  p : ℕ
  q : ℕ
  hp : 0 < p
  hq : 0 < q
  cert : Comp32 k p q

namespace Branch34

variable {V : Type} [DecidableEq V]

def unitEdge (x y : V) : Branch34 V :=
  ⟨x,y,1,1,1,by decide,by decide,.unit⟩

def ser (a b : Branch34 V) : Branch34 V :=
  ⟨a.x,b.y,a.k+b.k,a.p*b.q+a.q*b.p,a.q*b.q,
    by have := a.hp; have := b.hq; positivity,
    Nat.mul_pos a.hq b.hq,.series a.cert b.cert⟩

def par (a b : Branch34 V) : Branch34 V :=
  ⟨a.x,a.y,a.k+b.k,a.p*b.p,a.p*b.q+a.q*b.p,
    Nat.mul_pos a.hp b.hp,by have := a.hp; have := b.hq; positivity,
    .parallel a.cert b.cert⟩

def flow (a : Branch34 V) (u : V → ℚ) :=
  (u a.x - u a.y) * a.q / a.p

def atV (a : Branch34 V) (u : V → ℚ) (v : V) :=
  (if a.x = v then a.flow u else 0) -
  (if a.y = v then a.flow u else 0)

def total (L : List (Branch34 V)) (u : V → ℚ) (v : V) :=
  (L.map (fun a => a.atV u v)).sum

inductive Step (s t : V) : List (Branch34 V) → List (Branch34 V) → Prop
  | perm {L M} : L.Perm M → Step s t L M
  | reverseEdge {a : Branch34 V} {L} :
      Step s t (a::L) ({a with x := a.y, y := a.x}::L)
  | series {a b : Branch34 V} {L} :
      a.y = b.x → a.x ≠ a.y → b.y ≠ a.y → a.y ≠ s → a.y ≠ t →
      (∀ c ∈ L, c.x ≠ a.y ∧ c.y ≠ a.y) →
      Step s t (a::b::L) (a.ser b::L)
  | parallel {a b : Branch34 V} {L} :
      a.x = b.x → a.y = b.y → Step s t (a::b::L) (a.par b::L)

private lemma preserve {s t : V} {L M} (h : Step s t L M) (u : V → ℚ)
    (hu : ∀ v, total L u v = if v = s then 1 else if v = t then -1 else 0) :
    ∀ v, total M u v = if v = s then 1 else if v = t then -1 else 0 := by
  intro v
  rw [← hu v]
  cases h with
  | perm h => exact (h.map _).sum_eq.symm
  | @reverseEdge a L =>
    simp only [total,List.map_cons,List.sum_cons]
    unfold atV flow
    split_ifs <;> ring
  | @parallel a b L hx hy =>
    have ha : (a.p : ℚ) ≠ 0 := by exact_mod_cast a.hp.ne'
    have hb : (b.p : ℚ) ≠ 0 := by exact_mod_cast b.hp.ne'
    have f : (a.par b).flow u = a.flow u + b.flow u := by
      simp only [flow,par,Nat.cast_mul,Nat.cast_add,hx,hy]
      field_simp <;> ring
    simp only [total,List.map_cons,List.sum_cons,atV,f]
    change ((if a.x = v then _ else _) - (if a.y = v then _ else _)) + _ = _
    rw [hx,hy]
    split_ifs <;> ring
  | @series a b L hw hx hy hs ht rest =>
    have zero : total L u a.y = 0 := by
      unfold total
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
      simp [atV,(rest c hc).1,(rest c hc).2]
    have j := hu a.y
    simp only [total,List.map_cons,List.sum_cons] at j
    change a.atV u a.y + (b.atV u a.y + total L u a.y) = _ at j
    simp [atV,hx,hy,hw.symm,zero,hs,ht] at j
    have eqf : a.flow u = b.flow u := by linarith
    have drop (c : Branch34 V) :
        c.flow u * c.p = (u c.x-u c.y)*c.q := by
      have hn : (c.p : ℚ) ≠ 0 := by exact_mod_cast c.hp.ne'
      simp [flow,hn]
    have hd := drop b
    rw [← eqf, ← hw] at hd
    have f : (a.ser b).flow u = a.flow u := by
      have hn : (((a.ser b).p : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (a.ser b).hp.ne'
      apply (div_eq_iff hn).2
      simp only [ser,Nat.cast_add,Nat.cast_mul]
      linear_combination -(b.q : ℚ) * drop a - (a.q : ℚ) * hd
    simp only [total,List.map_cons,List.sum_cons,atV,f,← eqf]
    change ((if a.x = v then _ else _) - (if b.y = v then _ else _)) + _ = _
    rw [← hw]
    split_ifs <;> ring

private lemma cost {s t : V} {L M} (h : Step s t L M) :
    (M.map Branch34.k).sum = (L.map Branch34.k).sum := by
  cases h with
  | perm h => exact (h.map _).sum_eq.symm
  | reverseEdge => rfl
  | series => simp [ser,Nat.add_assoc]
  | parallel => simp [par,Nat.add_assoc]

end Branch34

open Branch34 in
theorem s34 {V : Type} [DecidableEq V] {s t : V} (hst : s ≠ t)
    {L : List (Branch34 V)} {a : Branch34 V} (hx : a.x = s) (hy : a.y = t)
    (trace : Relation.ReflTransGen (Step s t) L [a])
    (u : V → ℚ)
    (hu : ∀ v, total L u v = if v = s then 1 else if v = t then -1 else 0)
    {n : ℕ} (hn : n = 19 ∨ n = 20) (budget : (L.map Branch34.k).sum = n) :
    (u s - u t).den ≤ if n = 19 then 6765 else 10946 := by
  have inv {M} (h : Relation.ReflTransGen (Step s t) L M) :
      (M.map Branch34.k).sum = n ∧
      ∀ v, total M u v = if v = s then 1 else if v = t then -1 else 0 := by
    induction h with
    | refl => exact ⟨budget,hu⟩
    | tail _ step ih => exact ⟨(cost step).trans ih.1,preserve step u ih.2⟩
  obtain ⟨k,h⟩ := inv trace
  have kn : a.k = n := by simpa using k
  have cur := h s
  simp [total,atV,hx,hy,hst.symm,flow] at cur
  have hp : (a.p : ℚ) ≠ 0 := by exact_mod_cast a.hp.ne'
  have hq : (a.q : ℚ) ≠ 0 := by exact_mod_cast a.hq.ne'
  have val : u s - u t = (a.p : ℚ) / a.q := by
    apply (eq_div_iff hq).2
    field_simp [hp] at cur
    linarith
  rw [val]
  exact s32 hn (kn ▸ a.cert) a.hq

end MathResearch

namespace MathResearch

open Branch34

private lemma wheat36 (a b c d h S X Y : ℚ)
    (hs : a*(S-X)+c*(S-Y)=1)
    (hx : a*(X-S)+b*X+h*(X-Y)=0)
    (hy : c*(Y-S)+d*Y+h*(Y-X)=0) :
    S * ((a*b*(c+d)+c*d*(a+b)) + h*(a+c)*(b+d)) =
      (a+b)*(c+d)+h*(a+b+c+d) := by
  linear_combination
    ((a+b)*(c+d)+h*(a+b+c+d))*hs +
    (a*(c+d)+h*(a+c))*hx + (c*(a+b)+h*(a+c))*hy

set_option maxHeartbeats 2000000 in
theorem s36 {V : Type} (A B C D H : Branch34 V)
    (S X Y : ℚ)
    (hs : (A.q : ℚ)/A.p*(S-X)+(C.q : ℚ)/C.p*(S-Y)=1)
    (hx : (A.q : ℚ)/A.p*(X-S)+(B.q : ℚ)/B.p*X+
      (H.q : ℚ)/H.p*(X-Y)=0)
    (hy : (C.q : ℚ)/C.p*(Y-S)+(D.q : ℚ)/D.p*Y+
      (H.q : ℚ)/H.p*(Y-X)=0)
    {n : ℕ} (hn : n = 19 ∨ n = 20)
    (budget : A.k+B.k+(C.k+D.k)+H.k=n) :
    S.den < if n = 19 then 22233 else 39918 := by
  let L := (A.ser B).par (C.ser D)
  let R := (A.par C).ser (B.par D)
  let m := A.k+B.k+(C.k+D.k)
  have kL : L.k = m := rfl
  have kR : R.k = m := by dsimp [R,m,par,ser]; omega
  have km : m + H.k = n := budget
  let T := H.p*L.q+H.q*R.q
  let N := H.p*L.p+H.q*R.p
  have posT : 0 < T := by
    have h := Nat.mul_pos H.hp L.hq
    dsimp only [T]
    omega
  have eqn : S * (T : ℚ) = (N : ℚ) := by
    have e := wheat36 _ _ _ _ _ _ _ _ hs hx hy
    have ha : (A.p : ℚ) ≠ 0 := by exact_mod_cast A.hp.ne'
    have hb : (B.p : ℚ) ≠ 0 := by exact_mod_cast B.hp.ne'
    have hc : (C.p : ℚ) ≠ 0 := by exact_mod_cast C.hp.ne'
    have hd : (D.p : ℚ) ≠ 0 := by exact_mod_cast D.hp.ne'
    have hh : (H.p : ℚ) ≠ 0 := by exact_mod_cast H.hp.ne'
    dsimp [T,N,L,R,par,ser]
    push_cast
    convert congrArg (fun z : ℚ => z *
      ((A.p : ℚ)*B.p*C.p*D.p*H.p)) e using 1 <;>
      field_simp [ha,hb,hc,hd,hh] <;> ring
  have rat := (eq_div_iff (by exact_mod_cast posT.ne' : (T : ℚ) ≠ 0)).2 eqn
  have dvd := den27 S (N : ℤ) (T : ℤ) (by positivity) (by simpa using rat)
  have leT := Nat.le_of_dvd posT (by simpa using dvd : S.den ∣ T)
  have hl := (bound32 L.cert (by omega)).2.1
  have hr := (bound32 R.cert (by omega)).2.1
  rw [kL] at hl
  rw [kR] at hr
  have hh := (bound32 H.cert (by omega)).2.2
  have cap : T ≤ Nat.fib (H.k+2)*Nat.fib (m+1) := calc
    T ≤ H.p*Nat.fib (m+1)+H.q*Nat.fib (m+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_left _ hr)
    _ = (H.p+H.q)*Nat.fib (m+1) := (Nat.add_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hh
  have nonzero {i x y} (z : Comp32 i x y) : 0 < i := by
    induction z <;> omega
  have hm : 4 ≤ m := by
    have := nonzero A.cert
    have := nonzero B.cert
    have := nonzero C.cert
    have := nonzero D.cert
    dsimp [m]
    omega
  have tab : ∀ i j : Fin 21, 4 ≤ j.val →
      (i.val+j.val = 19 ∨ i.val+j.val = 20) →
      Nat.fib (i.val+2)*Nat.fib (j.val+1) <
        if i.val+j.val = 19 then 22233 else 39918 := by decide +kernel
  have endpt := tab ⟨H.k,by omega⟩ ⟨m,by omega⟩ hm (by simp only; omega)
  change Nat.fib (H.k+2)*Nat.fib (m+1) <
    (if H.k+m = 19 then 22233 else 39918) at endpt
  rw [show H.k+m=n by omega] at endpt
  exact lt_of_le_of_lt (leT.trans cap) endpt

end MathResearch

namespace MathResearch
open Branch34

private lemma complete37 (a b c d h j S X Y : ℚ)
    (hs : a*(S-X)+c*(S-Y)+j*S=1)
    (hx : a*(X-S)+b*X+h*(X-Y)=0)
    (hy : c*(Y-S)+d*Y+h*(Y-X)=0) :
    S * (a*b*(c+d)+c*d*(a+b)+h*(a+c)*(b+d) +
      j*((a+b)*(c+d)+h*(a+b+c+d))) =
      (a+b)*(c+d)+h*(a+b+c+d) := by
  linear_combination
    ((a+b)*(c+d)+h*(a+b+c+d))*hs +
    (a*(c+d)+h*(a+c))*hx + (c*(a+b)+h*(a+c))*hy

set_option maxHeartbeats 5000000 in
theorem s37 {V : Type} (A B C D H J : Branch34 V)
    (S X Y : ℚ)
    (hs : (A.q : ℚ)/A.p*(S-X)+(C.q : ℚ)/C.p*(S-Y)+
      (J.q : ℚ)/J.p*S=1)
    (hx : (A.q : ℚ)/A.p*(X-S)+(B.q : ℚ)/B.p*X+
      (H.q : ℚ)/H.p*(X-Y)=0)
    (hy : (C.q : ℚ)/C.p*(Y-S)+(D.q : ℚ)/D.p*Y+
      (H.q : ℚ)/H.p*(Y-X)=0)
    {n : ℕ} (hn : n = 19 ∨ n = 20)
    (budget : A.k+B.k+(C.k+D.k)+J.k+H.k=n) :
    S.den < if n = 19 then 22233 else 39918 := by
  let L := ((A.ser B).par (C.ser D)).par J
  let R := ((A.par C).ser (B.par D)).par J
  let m := A.k+B.k+(C.k+D.k)+J.k
  have kL : L.k = m := rfl
  have kR : R.k = m := by dsimp [R,m,par,ser]; omega
  have km : m + H.k = n := budget
  let T := H.p*L.q+H.q*R.q
  let N := H.p*L.p+H.q*R.p
  have posT : 0 < T := by
    have h := Nat.mul_pos H.hp L.hq
    dsimp only [T]
    omega
  have nz (Z : Branch34 V) : (Z.p : ℚ) ≠ 0 := by
    exact_mod_cast Z.hp.ne'
  have eqn : S * (T : ℚ) = (N : ℚ) := by
    have e := complete37 _ _ _ _ _ _ _ _ _ hs hx hy
    dsimp [T,N,L,R,par,ser]
    push_cast
    convert congrArg (fun z : ℚ => z *
      ((A.p : ℚ)*B.p*C.p*D.p*H.p*J.p)) e using 1 <;>
      field_simp [nz A,nz B,nz C,nz D,nz H,nz J] <;> ring
  have rat := (eq_div_iff (by exact_mod_cast posT.ne' : (T : ℚ) ≠ 0)).2 eqn
  have dvd := den27 S (N : ℤ) (T : ℤ) (by positivity) (by simpa using rat)
  have leT := Nat.le_of_dvd posT (by simpa using dvd : S.den ∣ T)
  have hl := (bound32 L.cert (by omega)).2.1
  have hr := (bound32 R.cert (by omega)).2.1
  rw [kL] at hl
  rw [kR] at hr
  have hh := (bound32 H.cert (by omega)).2.2
  have cap : T ≤ Nat.fib (H.k+2)*Nat.fib (m+1) := calc
    T ≤ H.p*Nat.fib (m+1)+H.q*Nat.fib (m+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_left _ hr)
    _ = (H.p+H.q)*Nat.fib (m+1) := (Nat.add_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hh
  have tab : ∀ i j : Fin 21,
      (i.val+j.val = 19 ∨ i.val+j.val = 20) →
      Nat.fib (i.val+2)*Nat.fib (j.val+1) <
        if i.val+j.val = 19 then 22233 else 39918 := by decide +kernel
  have last := tab ⟨H.k,by omega⟩ ⟨m,by omega⟩ (by simp only; omega)
  change Nat.fib (H.k+2)*Nat.fib (m+1) <
    (if H.k+m = 19 then 22233 else 39918) at last
  rw [show H.k+m=n by omega] at last
  exact lt_of_le_of_lt (leT.trans cap) last

end MathResearch

namespace MathResearch
open Branch34

theorem s38 {V : Type} [DecidableEq V] {s t x y : V}
    (hst : s ≠ t) (hsx : s ≠ x) (hsy : s ≠ y)
    (htx : t ≠ x) (hty : t ≠ y) (hxy : x ≠ y)
    {L : List (Branch34 V)} (A B C D H J : Branch34 V)
    (a₁ : A.x = s) (a₂ : A.y = x) (b₁ : B.x = x) (b₂ : B.y = t)
    (c₁ : C.x = s) (c₂ : C.y = y) (d₁ : D.x = y) (d₂ : D.y = t)
    (h₁ : H.x = x) (h₂ : H.y = y) (j₁ : J.x = s) (j₂ : J.y = t)
    (trace : Relation.ReflTransGen (Step s t) L [A,B,C,D,H,J])
    (u : V → ℚ)
    (hu : ∀ v, total L u v = if v = s then 1 else if v = t then -1 else 0)
    {n : ℕ} (hn : n = 19 ∨ n = 20) (budget : (L.map Branch34.k).sum = n) :
    (u s - u t).den < if n = 19 then 22233 else 39918 := by
  have inv {M} (tr : Relation.ReflTransGen (Step s t) L M) :
      (M.map Branch34.k).sum = n ∧
      ∀ v, total M u v = if v = s then 1 else if v = t then -1 else 0 := by
    induction tr with
    | refl => exact ⟨budget,hu⟩
    | tail _ step ih =>
      exact ⟨(Branch34.cost step).trans ih.1, Branch34.preserve step u ih.2⟩
  obtain ⟨k,cur⟩ := inv trace
  have es := cur s
  have ex := cur x
  have ey := cur y
  simp [total,atV,flow,a₁,a₂,b₁,b₂,c₁,c₂,d₁,d₂,h₁,h₂,j₁,j₂,
    hst,hst.symm,hsx,hsx.symm,hsy,hsy.symm,htx,htx.symm,hty,hty.symm,
    hxy,hxy.symm] at es ex ey
  apply s37 A B C D H J (u s-u t) (u x-u t) (u y-u t)
  · linear_combination es
  · linear_combination ex
  · linear_combination ey
  · exact hn
  · simp at k
    omega

end MathResearch

namespace MathResearch

/-- An upper certificate for an unreduced tree denominator.  The two
children have the same remaining budget, not necessarily the same shape. -/
inductive Peel39 : ℕ → ℕ → ℕ → Prop
  | leaf {d n a b} : Comp32 n a b → Peel39 d n b
  | split {d i m p q b c z} : Comp32 i p q →
      Peel39 d m b → Peel39 d m c → z ≤ p*b + q*c →
      Peel39 (d+1) (i+m) z

private def cap39 (d n : ℕ) :=
  let h := min d (n-1)
  2^h * Nat.fib (n-h+1)

private lemma positiveCost39 {n p q} (h : Comp32 n p q) : 0 < n := by
  induction h <;> omega

private lemma positivePeel39 {d n z} (h : Peel39 d n z) : 0 < n := by
  cases h with
  | leaf h => exact positiveCost39 h
  | split h _ _ _ => have := positiveCost39 h; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
private lemma tables39 :
    (∀ d : Fin 7, ∀ n : Fin 21,
      Nat.fib (n.val+1) ≤ cap39 d.val n.val) ∧
    (∀ d : Fin 6, ∀ i m : Fin 21,
      0 < i.val → 0 < m.val → i.val+m.val ≤ 20 →
      Nat.fib (i.val+2)*cap39 d.val m.val ≤
        cap39 (d.val+1) (i.val+m.val)) := by
  decide +kernel

private lemma estimate39 {d n z} (h : Peel39 d n z)
    (hd : d ≤ 6) (hn : n ≤ 20) : z ≤ cap39 d n := by
  induction h with
  | @leaf d n a b h =>
    exact (bound32 h hn).2.1.trans
      (tables39.1 ⟨d,by omega⟩ ⟨n,by omega⟩)
  | @split d i m p q b c z h l r hz il ir =>
    have bl := il (by omega) (by omega)
    have br := ir (by omega) (by omega)
    have arm := (bound32 h (by omega)).2.2
    calc
      z ≤ p*b+q*c := hz
      _ ≤ p*cap39 d m + q*cap39 d m :=
        Nat.add_le_add (Nat.mul_le_mul_left p bl) (Nat.mul_le_mul_left q br)
      _ = (p+q)*cap39 d m := (Nat.add_mul ..).symm
      _ ≤ Nat.fib (i+2)*cap39 d m := Nat.mul_le_mul_right _ arm
      _ ≤ _ := tables39.2 ⟨d,by omega⟩ ⟨i,by omega⟩ ⟨m,by omega⟩
        (positiveCost39 h) (positivePeel39 l) hn

theorem s39 {n d Q : ℕ} {r : ℚ}
    (hn : n = 19 ∨ n = 20) (hd : d = if n = 19 then 5 else 6)
    (cert : Peel39 d n Q) (pos : 0 < Q) (dvd : r.den ∣ Q) :
    r.den ≤ if n = 19 then 19520 else 39040 := by
  apply (Nat.le_of_dvd pos dvd).trans
  apply (estimate39 cert (by split at hd <;> omega) (by omega)).trans
  subst d
  rcases hn with rfl | rfl <;> decide

end MathResearch

namespace MathResearch

private abbrev V43 := Fin 10

private def ind43 (a b : V43) : ℤ := if a = b then 1 else 0

private def lap43 (del : Bool) (i j : V43) : ℤ :=
  (if i = j then 4 else
    if (i.val / 5 ≠ j.val / 5 ∧ i.val % 5 ≠ j.val % 5) then -1 else 0) -
  (if del then (ind43 i 0 - ind43 i 6)*(ind43 j 0 - ind43 j 6) else 0)

private def base43 (i k : V43) : ℤ :=
  let mate : V43 := ⟨(i.val + 5) % 10, Nat.mod_lt _ (by decide)⟩
  16*ind43 i k - 4*ind43 mate k - 16*ind43 5 k + 4*ind43 0 k -
    (if i.val < 5 ∧ k.val < 5 then 5 else 0)

private def corrected43 (i k : V43) : ℤ :=
  33*base43 i k + (base43 i 0-base43 i 6)*(base43 0 k-base43 6 k)

private def cert43 (del : Bool) (i k : V43) : ℤ :=
  if del then (corrected43 i k - corrected43 i 5) / 4 else base43 i k

private def scale43 (del : Bool) : ℕ := if del then 495 else 60

set_option maxHeartbeats 4000000 in
private lemma check43 : ∀ (d : Bool) (i j : V43),
    (∑ k, cert43 d i k * lap43 d k j) =
      (scale43 d : ℤ)*(ind43 i j-ind43 5 j) := by
  decide +kernel

theorem s43 (d : Bool) (u : Fin 10 → ℚ) (f : Fin 10 → ℤ)
    (h : ∀ k, (∑ j, (lap43 d k j : ℚ)*u j) = (f k : ℚ))
    (s t : Fin 10) : (u s-u t).den ∣ scale43 d := by
  let z (i : V43) := ∑ k, cert43 d i k * f k
  have row (i j : V43) :
      (∑ k, (cert43 d i k : ℚ)*(lap43 d k j : ℚ)) =
        (scale43 d : ℚ)*((ind43 i j : ℚ)-(ind43 5 j : ℚ)) := by
    exact_mod_cast check43 d i j
  have grid (i : V43) : (z i : ℚ) = (scale43 d : ℚ)*(u i-u 5) := by
    dsimp only [z]
    push_cast
    simp_rw [← h, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, row]
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp [sub_mul, Finset.sum_sub_distrib, ind43, ite_mul]
  let N : ℤ := z s-z t
  have nz : (scale43 d : ℤ) ≠ 0 := by cases d <;> decide
  have eqn : u s-u t = (N : ℚ)/((scale43 d : ℤ) : ℚ) := by
    apply (eq_div_iff (by exact_mod_cast nz)).2
    dsimp only [N]
    push_cast
    rw [grid,grid]
    ring
  simpa using den27 (u s-u t) N (scale43 d : ℤ) nz eqn

end MathResearch

namespace MathResearch

private def transfer45 (i j a b : Fin 10) : ℤ :=
  (cert43 true i a - cert43 true i b) -
  (cert43 true j a - cert43 true j b)

private def value45 (a b s t : Fin 10) : ℚ :=
  let B : ℚ := 495 + (transfer45 a b a b : ℚ)
  ((transfer45 s t s t : ℚ)*B -
    (transfer45 s t a b : ℚ)*(transfer45 a b s t : ℚ)) / (495*B)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
private lemma table45 :
    (∀ a b : Fin 10, 0 ≤ transfer45 a b a b) ∧
    (∀ a b s t : Fin 10, (value45 a b s t).den ≤ 39918) := by
  decide +kernel

theorem s45 (a b s t : Fin 10) (u : Fin 10 → ℚ)
    (h : ∀ k, (∑ j, (lap43 true k j : ℚ)*u j) =
      ((ind43 s k : ℚ)-(ind43 t k : ℚ)) -
      ((ind43 a k : ℚ)-(ind43 b k : ℚ))*(u a-u b)) :
    (u s-u t).den ≤ 39918 := by
  have row (i j : Fin 10) :
      (∑ k, (cert43 true i k : ℚ)*(lap43 true k j : ℚ)) =
        495*((ind43 i j : ℚ)-(ind43 5 j : ℚ)) := by
    exact_mod_cast check43 true i j
  have hit (i v : Fin 10) :
      (∑ k, (cert43 true i k : ℚ)*(ind43 v k : ℚ)) =
        (cert43 true i v : ℚ) := by
    simp [ind43, apply_ite, mul_ite]
  have grid (i : Fin 10) :
      495*(u i-u 5) =
        ((cert43 true i s : ℚ)-(cert43 true i t : ℚ)) -
        ((cert43 true i a : ℚ)-(cert43 true i b : ℚ))*(u a-u b) := by
    calc
      _ = ∑ k, (cert43 true i k : ℚ) *
          (∑ j, (lap43 true k j : ℚ)*u j) := by
        symm
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [← mul_assoc, ← Finset.sum_mul, row]
        simp only [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp [sub_mul, Finset.sum_sub_distrib, ind43, ite_mul]
      _ = _ := by
        simp_rw [h]
        simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hit]
  have drop (i j : Fin 10) :
      495*(u i-u j) = (transfer45 i j s t : ℚ) -
        (transfer45 i j a b : ℚ)*(u a-u b) := by
    unfold transfer45
    push_cast
    linear_combination grid i - grid j
  let B : ℚ := 495 + (transfer45 a b a b : ℚ)
  have nonneg : (0 : ℚ) ≤ transfer45 a b a b := by
    exact_mod_cast table45.1 a b
  have pos : 0 < B := by dsimp [B]; linarith
  have eqB : B*(u a-u b) = (transfer45 a b s t : ℚ) := by
    dsimp [B]
    linear_combination drop a b
  have val : u s-u t = value45 a b s t := by
    change u s-u t = _ / (495*B)
    apply (eq_div_iff (by positivity)).2
    linear_combination B * drop s t -
      (transfer45 s t a b : ℚ) * eqB
  rw [val]
  exact table45.2 a b s t

end MathResearch

namespace MathResearch

private def w47 (s t : Option (Fin 10)) : ℤ :=
  (if s = none then 1 else 0) - (if t = none then 1 else 0)

private def val47 (a b : Fin 10) (s t : Option (Fin 10)) : ℚ :=
  let i := s.getD a
  let j := t.getD a
  let w : ℚ := w47 s t
  let C := ((transfer45 a b i j : ℚ)-495*w) /
    (990-(transfer45 a b a b : ℚ))
  ((transfer45 i j i j : ℚ)+(transfer45 i j a b : ℚ)*C)/495-w*C

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 65536 in
private lemma tab47 : ∀ a b : Fin 10, lap43 true a b = -1 →
    transfer45 a b a b < 990 ∧
    ∀ s t : Option (Fin 10), (val47 a b s t).den ≤ 39918 := by
  decide +kernel

theorem s47 (a b : Fin 10) (edge : lap43 true a b = -1)
    (s t : Option (Fin 10)) (u : Fin 10 → ℚ) (v : ℚ)
    (mid : 2*v-u a-u b = (w47 s t : ℚ))
    (old : ∀ k, (∑ j, (lap43 true k j : ℚ)*u j) =
      ((ind43 (s.getD a) k : ℚ)-(ind43 (t.getD a) k : ℚ)) +
      ((ind43 a k : ℚ)-(ind43 b k : ℚ))*(u a-v)) :
    ((s.elim v u)-(t.elim v u)).den ≤ 39918 := by
  let i := s.getD a
  let j := t.getD a
  let w : ℚ := w47 s t
  let C := u a-v
  have row (x y : Fin 10) :
      (∑ k, (cert43 true x k : ℚ)*(lap43 true k y : ℚ)) =
        495*((ind43 x y : ℚ)-(ind43 5 y : ℚ)) := by
    exact_mod_cast check43 true x y
  have hit (x y : Fin 10) :
      (∑ k, (cert43 true x k : ℚ)*(ind43 y k : ℚ)) =
        (cert43 true x y : ℚ) := by
    simp [ind43, apply_ite, mul_ite]
  have grid (x : Fin 10) :
      495*(u x-u 5) =
        ((cert43 true x i : ℚ)-(cert43 true x j : ℚ)) +
        ((cert43 true x a : ℚ)-(cert43 true x b : ℚ))*C := by
    calc
      _ = ∑ k, (cert43 true x k : ℚ) *
          (∑ y, (lap43 true k y : ℚ)*u y) := by
        symm
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [← mul_assoc, ← Finset.sum_mul, row]
        simp only [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp [sub_mul, Finset.sum_sub_distrib, ind43, ite_mul]
      _ = _ := by
        simp_rw [old]
        simp only [mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.sum_mul, hit, i, j, C]
  have drop (x y : Fin 10) :
      495*(u x-u y) = (transfer45 x y i j : ℚ) +
        (transfer45 x y a b : ℚ)*C := by
    unfold transfer45
    push_cast
    linear_combination grid x - grid y
  have diff : u a-u b = 2*C+w := by
    dsimp [C,w]
    linarith
  have nz : (990:ℚ)-(transfer45 a b a b : ℚ) ≠ 0 := by
    have h : (transfer45 a b a b : ℚ) < 990 := by
      exact_mod_cast (tab47 a b edge).1
    linarith
  have cur : C = ((transfer45 a b i j : ℚ)-495*w) /
      (990-(transfer45 a b a b : ℚ)) := by
    apply (eq_div_iff nz).2
    have h := drop a b
    rw [diff] at h
    linear_combination h
  have actual : s.elim v u - t.elim v u = u i-u j-w*C := by
    cases s <;> cases t <;> simp [i,j,C,w,w47] <;> ring
  have val : s.elim v u - t.elim v u = val47 a b s t := by
    rw [actual]
    unfold val47
    change u i-u j-w*C =
      ((transfer45 i j i j : ℚ)+(transfer45 i j a b : ℚ)*
        (((transfer45 a b i j : ℚ)-495*w)/(990-(transfer45 a b a b : ℚ))))/495 -
      w*(((transfer45 a b i j : ℚ)-495*w)/(990-(transfer45 a b a b : ℚ)))
    rw [← cur]
    linear_combination (1/495 : ℚ) * drop i j
  rw [val]
  exact (tab47 a b edge).2 s t

end MathResearch

namespace MathResearch

private theorem dual50 {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℤ) (a b c : ι → ℤ) (u : ι → ℚ)
    (hu : ∀ i, (∑ j, (A i j : ℚ) * u j) = (b i : ℚ))
    (g D N : ℤ) (hg : g ≠ 0) (hD : D ≠ 0)
    (hc : ∀ j, (∑ i, c i * A i j) = g * D * a j)
    (hn : (∑ i, c i * b i) = g * N) :
    (∑ i, (a i : ℚ) * u i).den ∣ D.natAbs := by
  have col (j : ι) :
      (∑ i, (c i : ℚ) * (A i j : ℚ)) = (g : ℚ)*D*a j := by
    exact_mod_cast hc j
  have eqn : (∑ i, (c i : ℚ)*(b i : ℚ)) = (g : ℚ)*N := by
    exact_mod_cast hn
  simp_rw [← hu, Finset.mul_sum] at eqn
  rw [Finset.sum_comm] at eqn
  simp_rw [← mul_assoc, ← Finset.sum_mul, col] at eqn
  simp_rw [mul_assoc ((g : ℚ)*D)] at eqn
  rw [← Finset.mul_sum, mul_assoc] at eqn
  have nz : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  have reduced := mul_left_cancel₀ nz eqn
  apply den27 _ N D hD
  apply (eq_div_iff (by exact_mod_cast hD : (D : ℚ) ≠ 0)).2
  simpa only [mul_comm (D : ℚ)] using reduced

theorem s50 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (a b : ι → ℤ) (u : ι → ℚ)
    (hu : ∀ i, (∑ j, (A i j : ℚ) * u j) = (b i : ℚ))
    (g D N : ℤ) (hg : g ≠ 0) (hD : D ≠ 0)
    (hd : A.det = g * D)
    (hn : (∑ i, a i * ∑ k, A.adjugate i k * b k) = g * N) :
    (∑ i, (a i : ℚ) * u i).den ∣ D.natAbs := by
  have row (i j : ι) : (∑ k, A.adjugate i k * A k j) =
      if i = j then A.det else 0 := by
    rw [← Matrix.mul_apply, Matrix.adjugate_mul]
    by_cases e : i = j <;> simp [Matrix.smul_apply, Matrix.one_apply, e]
  apply dual50 A a b (fun k => ∑ i, a i * A.adjugate i k) u hu g D N hg hD
  · intro j
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, row]
    simp [mul_ite, hd] <;> ring
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact hn

end MathResearch

namespace MathResearch

private def bit51 (m : Fin 1024) (i j : Fin 5) : Bool :=
  let h := max i.val j.val
  decide (i ≠ j) && m.val.testBit (h*(h-1)/2 + min i.val j.val)

private def nbr51 (m : Fin 1024) (i : Fin 5) : Finset (Fin 5) :=
  Finset.univ.filter (fun j => bit51 m i j = true)

private def deg51 (m : Fin 1024) (i : Fin 5) := (nbr51 m i).card

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
private theorem masks51 : ∀ m : Fin 1024,
    (∑ i, deg51 m i) = 8 →
    (∀ i j : Fin 5, bit51 m i j = true →
      4 ≤ deg51 m i + deg51 m j ∧ Disjoint (nbr51 m i) (nbr51 m j)) →
    (∃ c, deg51 m c = 4 ∧ ∀ i, i ≠ c → deg51 m i = 1) ∨
    (∃ c, deg51 m c = 0 ∧ ∀ i, i ≠ c → deg51 m i = 2) := by
  decide +kernel

theorem s51 (m : Fin 1024) (col : Fin 5 → Finset (Fin 4))
    (regular : ∀ i, deg51 m i + (col i).card = 4)
    (cross : (∑ i, (col i).card) = 12)
    (triangleFree : ∀ i j, bit51 m i j = true →
      Disjoint (col i) (col j) ∧ Disjoint (nbr51 m i) (nbr51 m j)) :
    (∃ c, deg51 m c = 4 ∧ ∀ i, i ≠ c → deg51 m i = 1) ∨
    (∃ c, deg51 m c = 0 ∧ ∀ i, i ≠ c → deg51 m i = 2) := by
  apply masks51
  · have h : (∑ i, (deg51 m i + (col i).card)) = 20 := by
      simp [regular]
    rw [Finset.sum_add_distrib, cross] at h
    omega
  · intro i j hij
    obtain ⟨dis, inside⟩ := triangleFree i j hij
    refine ⟨?_, inside⟩
    have h := Finset.card_le_univ (col i ∪ col j)
    rw [Finset.card_union_of_disjoint dis] at h
    change (col i).card + (col j).card ≤ 4 at h
    have hi := regular i
    have hj := regular j
    omega

end MathResearch

namespace MathResearch

private abbrev V53 := Fin 5 × Fin 2

private def dist53 (i j : V53) : ℕ :=
  let k := (i.1.val + 5 - j.1.val) % 5
  min k (5-k)

private def L53 (i j : V53) : ℚ :=
  if i = j then 4 else if dist53 i j = 1 then -1 else 0

private def C53 (i j : V53) : ℚ :=
  (if i = j then 10 else 0) -
  (if i.1 = j.1 then 5 else 0) -
  (if dist53 i j = 1 then 4 else if dist53 i j = 2 then 6 else 0)

set_option maxRecDepth 8192 in
private theorem row53 : ∀ i j : V53,
    (∑ k, C53 i k * L53 k j) = (if i = j then 40 else 0) - 4 := by
  decide +kernel

private def answer53 (s t : V53) : ℚ :=
  if s = t then 0 else if s.1 = t.1 then 1/2
  else if dist53 s t = 1 then 9/20 else 11/20

private theorem tab53 : ∀ s t : V53,
    C53 s s - C53 s t - (C53 t s - C53 t t) = 40 * answer53 s t := by
  decide +kernel

theorem s53 (u : V53 → ℚ) (s t : V53)
    (hu : ∀ k, (∑ j, L53 k j * u j) =
      (if s = k then 1 else 0) - (if t = k then 1 else 0)) :
    u s - u t = answer53 s t := by
  have hit (i v : V53) :
      (∑ k, C53 i k * (if v = k then 1 else 0)) = C53 i v := by
    simp [mul_ite]
  have pick (i : V53) :
      (∑ j, (if i = j then (40 : ℚ) else 0) * u j) = 40 * u i := by
    simp [ite_mul]
  have grid (i : V53) :
      40 * u i - (∑ j, 4 * u j) = C53 i s - C53 i t := by
    calc
      _ = ∑ k, C53 i k * (∑ j, L53 k j * u j) := by
        symm
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [← mul_assoc, ← Finset.sum_mul, row53, sub_mul]
        rw [Finset.sum_sub_distrib, pick]
      _ = _ := by
        simp_rw [hu, mul_sub]
        rw [Finset.sum_sub_distrib, hit, hit]
  linarith [grid s, grid t, tab53 s t]

end MathResearch

namespace MathResearch

-- Labels: root 0, its neighbors 1..4, isolate 5, cycle 6..9.
private def rooted54 (c : Fin 4 → Finset (Fin 4)) (i j : Fin 10) : ℚ :=
  let x := min i.val j.val
  let y := max i.val j.val
  let a : Fin 4 := ⟨(x+3)%4, Nat.mod_lt _ (by decide)⟩
  let b : Fin 4 := ⟨(y+2)%4, Nat.mod_lt _ (by decide)⟩
  if i = j then 4 else
    if (x = 0 ∧ y ≤ 4) ∨
       (1 ≤ x ∧ x ≤ 4 ∧ (y = 5 ∨ (6 ≤ y ∧ a ∈ c b))) ∨
       (6 ≤ x ∧ x%2 ≠ y%2) then -1 else 0

private theorem complement54 : ∀ p q : Finset (Fin 4),
    p.card = 2 → q.card = 2 → Disjoint p q → q = pᶜ := by
  decide +kernel

private def order54 : Fin 6 → Fin 4 → Fin 10 :=
  ![![1,2,3,4], ![1,3,2,4], ![1,4,2,3],
    ![2,3,1,4], ![2,4,1,3], ![3,4,1,2]]

private def label54 (k : Fin 6) (i : V53) : Fin 10 :=
  match i.1.val with
  | 0 => if i.2 = 0 then 0 else 5
  | 1 => order54 k (if i.2 = 0 then 0 else 1)
  | 2 => if i.2 = 0 then 6 else 8
  | 3 => if i.2 = 0 then 7 else 9
  | _ => order54 k (if i.2 = 0 then 2 else 3)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem labels54 : ∀ p : Finset (Fin 4), p.card = 2 →
    ∃ k : Fin 6, Function.Bijective (label54 k) ∧
      ∀ i j, rooted54 ![p,pᶜ,p,pᶜ] (label54 k i) (label54 k j) = L53 i j := by
  decide +kernel

theorem s54 (c : Fin 4 → Finset (Fin 4)) (sz : ∀ b, (c b).card = 2)
    (d01 : Disjoint (c 0) (c 1)) (d12 : Disjoint (c 1) (c 2))
    (d23 : Disjoint (c 2) (c 3)) (u : Fin 10 → ℚ) (s t : Fin 10)
    (hu : ∀ i, (∑ j, rooted54 c i j * u j) =
      (if s = i then 1 else 0) - (if t = i then 1 else 0)) :
    (u s-u t).den ≤ 20 := by
  have h1 := complement54 _ _ (sz 0) (sz 1) d01
  have h2 := complement54 _ _ (sz 1) (sz 2) d12
  have h3 := complement54 _ _ (sz 2) (sz 3) d23
  rw [h1, compl_compl] at h2
  rw [h2] at h3
  have hc : c = ![c 0,(c 0)ᶜ,c 0,(c 0)ᶜ] := by
    funext b
    fin_cases b
    · rfl
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨k,hk,hl⟩ := labels54 (c 0) (sz 0)
  let e := Equiv.ofBijective (label54 k) hk
  have mat (i j : V53) : rooted54 c (e i) (e j) = L53 i j := by
    calc
      _ = rooted54 ![c 0,(c 0)ᶜ,c 0,(c 0)ᶜ] (e i) (e j) :=
        congrArg (fun C => rooted54 C (e i) (e j)) hc
      _ = _ := hl i j
  obtain ⟨a,rfl⟩ := e.surjective s
  obtain ⟨b,rfl⟩ := e.surjective t
  have eqn := s53 (fun i => u (e i)) a b (by
    intro i
    simp_rw [← mat]
    rw [e.sum_comp (fun j => rooted54 c (e i) j * u j), hu]
    simp)
  change u (e a) - u (e b) = answer53 a b at eqn
  rw [eqn]
  exact (by decide +kernel : ∀ x y : V53, (answer53 x y).den ≤ 20) a b

end MathResearch

namespace MathResearch

private def residual56 (h : Fin 5) (k : Fin 3) (i : Fin 5) : Fin 5 :=
  let j : Fin 5 := if k = 0 then i else
    if k = 1 then Equiv.swap (2 : Fin 5) 3 i else Equiv.swap (4 : Fin 5) 3 i
  ⟨(h.val + j.val) % 5, Nat.mod_lt _ (by decide)⟩

private def cycle56 (i j : Fin 5) : Bool :=
  decide (i ≠ 0 ∧ j ≠ 0 ∧ i.val % 2 ≠ j.val % 2)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private lemma residualTable56 : ∀ m : Fin 1024,
    (∃ c, deg51 m c = 0 ∧ ∀ i, i ≠ c → deg51 m i = 2) →
    ∃ h : Fin 5, ∃ k : Fin 3,
      Function.Bijective (residual56 h k) ∧
      (∀ i j, bit51 m (residual56 h k i) (residual56 h k j) = cycle56 i j) ∧
      (∀ i, deg51 m (residual56 h k i) = if i = 0 then 0 else 2) := by
  decide +kernel

private def neighbor56 (k : Fin 6) : Fin 4 → Fin 4 :=
  (![![0,1,2,3], ![0,2,1,3], ![0,3,1,2],
     ![1,2,0,3], ![1,3,0,2], ![2,3,0,1]] : Fin 6 → Fin 4 → Fin 4) k

private lemma pairTable56 : ∀ p : Finset (Fin 4), p.card = 2 →
    ∃ k : Fin 6, Function.Bijective (neighbor56 k) ∧
      ∀ j, neighbor56 k j ∈ p ↔ j.val < 2 := by
  decide +kernel

theorem s56 (m : Fin 1024) (col : Fin 5 → Finset (Fin 4))
    (reg : ∀ i, deg51 m i + (col i).card = 4)
    (cycle : ∃ c, deg51 m c = 0 ∧ ∀ i, i ≠ c → deg51 m i = 2)
    (tri : ∀ i j, bit51 m i j = true → Disjoint (col i) (col j)) :
    ∃ e : Fin 5 ≃ Fin 5, ∃ f : Fin 4 ≃ Fin 4,
      (∀ i j, bit51 m (e i) (e j) = cycle56 i j) ∧
      (∀ i j, f j ∈ col (e i) ↔
        i = 0 ∨ (i.val % 2 = 1 ↔ j.val < 2)) := by
  obtain ⟨h,k,b,adj,deg⟩ := residualTable56 m cycle
  let e := Equiv.ofBijective (residual56 h k) b
  have sz (i : Fin 5) : (col (e i)).card = if i = 0 then 4 else 2 := by
    change (col (residual56 h k i)).card = _
    have r := reg (residual56 h k i)
    rw [deg] at r
    by_cases hi : i = 0 <;> simp [hi] at r ⊢ <;> omega
  have full : col (e 0) = Finset.univ :=
    (by decide +kernel : ∀ p : Finset (Fin 4), p.card = 4 → p = Finset.univ)
      _ (by simpa using sz 0)
  have step (i j : Fin 5) (hi : i ≠ 0) (hj : j ≠ 0) (a : cycle56 i j = true) :
      col (e j) = (col (e i))ᶜ :=
    complement54 _ _ (by simpa [hi] using sz i) (by simpa [hj] using sz j)
      (tri _ _ ((adj i j).trans a))
  have h2 := step 1 2 (by decide) (by decide) (by decide)
  have h3 := step 2 3 (by decide) (by decide) (by decide)
  have h4 := step 3 4 (by decide) (by decide) (by decide)
  rw [h2, compl_compl] at h3
  rw [h3] at h4
  obtain ⟨l,bij,pair⟩ := pairTable56 _ (by simpa using sz 1)
  refine ⟨e,Equiv.ofBijective (neighbor56 l) bij,adj,?_⟩
  intro i j
  change neighbor56 l j ∈ col (e i) ↔ _
  fin_cases i <;> simp [full,h2,h3,h4,pair]
end MathResearch

namespace MathResearch

private def adj58 (i j : V53) : ℚ :=
  if dist53 i j = 1 then 1 else 0

private lemma rows58 :
    (∀ i, (∑ j, adj58 i j) = 4) ∧
    (∀ i j, L53 i j = (if i = j then 4 else 0) - adj58 i j) := by
  decide +kernel

private def arc58 (a b i j : V53) : ℚ :=
  if a = i ∧ b = j then 1 else 0

private lemma pick58 (a b i : V53) (u : V53 → ℚ) :
    (∑ j, arc58 a b i j * (u i - u j)) =
      if a = i then u i - u b else 0 := by
  by_cases h : a = i <;> simp [arc58,h,ite_mul]

open OMA.S_oeis_a340708 in
theorem s58 (E : Resistors 20) (p : V53 ↪ Vertex 20)
    (a b : Fin 20 → V53)
    (ends : ∀ e, E e = (p (a e), p (b e)))
    (counts : ∀ i j, (∑ e, (arc58 (a e) (b e) i j +
      arc58 (b e) (a e) i j)) = adj58 i j)
    (S T : Vertex 20) (st : S ≠ T) (v : Vertex 20 → ℚ)
    (kir : ∀ x : Vertex 20,
      (∑ e : Fin 20,
        ((if (E e).1 = x then v x - v (E e).2 else 0) +
         (if (E e).2 = x then v x - v (E e).1 else 0))) =
        (if x = S then 1 else if x = T then -1 else 0)) :
    (v S - v T).den ≤ 20 := by
  classical
  have outside (x : Vertex 20) (hx : ∀ i, p i ≠ x) :
      (0 : ℚ) = (if x = S then 1 else if x = T then -1 else 0) := by
    simpa [ends,hx] using kir x
  have hs : ∃ i, p i = S := by
    by_contra! h
    simpa using outside S h
  have ht : ∃ i, p i = T := by
    by_contra! h
    simpa [Ne.symm st] using outside T h
  obtain ⟨s,rfl⟩ := hs
  obtain ⟨t,rfl⟩ := ht
  have sep : s ≠ t := fun h => st (congrArg p h)
  let u := fun i : V53 => v (p i)
  have sol := s53 u s t (by
    intro i
    have current := kir (p i)
    simp only [ends, Function.Embedding.apply_eq_iff_eq] at current
    have flow :
        (∑ j, adj58 i j * (u i - u j)) =
          (if i = s then 1 else if i = t then -1 else 0) := by
      simp_rw [← counts, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [add_mul, Finset.sum_add_distrib, pick58]
      simpa only [Finset.sum_add_distrib, u] using current
    have diag : (∑ j : V53, (if i = j then (4 : ℚ) else 0) * u j) =
        4 * u i := by simp [ite_mul]
    simp_rw [rows58.2, sub_mul]
    rw [Finset.sum_sub_distrib, diag]
    simp_rw [mul_sub] at flow
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, rows58.1] at flow
    rw [flow]
    by_cases h : i = s
    · subst i
      simp [sep, Ne.symm sep]
    · by_cases k : i = t
      · subst i
        simp [sep, Ne.symm sep]
      · simp [h, Ne.symm h, k, Ne.symm k])
  change (u s - u t).den ≤ 20
  rw [sol]
  exact (by decide +kernel : ∀ i j : V53, (answer53 i j).den ≤ 20) s t

end MathResearch

namespace MathResearch

private def left59 (k : Fin 20) : V53 :=
  (⟨k.val / 4, by omega⟩, ⟨k.val / 2 % 2, by omega⟩)

private def right59 (k : Fin 20) : V53 :=
  (⟨(k.val / 4 + 1) % 5, by omega⟩, ⟨k.val % 2, by omega⟩)

private lemma distinct59 : ∀ k l : Fin 20,
    ((left59 k = left59 l ∧ right59 k = right59 l) ∨
     (left59 k = right59 l ∧ right59 k = left59 l)) → k = l := by
  decide +kernel

private lemma sum59 : ∀ i j : V53,
    (∑ k : Fin 20, (arc58 (left59 k) (right59 k) i j +
      arc58 (right59 k) (left59 k) i j)) = adj58 i j := by
  decide +kernel

open OMA.S_oeis_a340708 in
theorem s59 (E : Resistors 20) (p : V53 ↪ Vertex 20)
    (occurs : ∀ k : Fin 20, ∃ e,
      E e = (p (left59 k), p (right59 k)) ∨
      E e = (p (right59 k), p (left59 k)))
    (S T : Vertex 20) (st : S ≠ T) (v : Vertex 20 → ℚ)
    (kir : ∀ x : Vertex 20,
      (∑ e : Fin 20,
        ((if (E e).1 = x then v x - v (E e).2 else 0) +
         (if (E e).2 = x then v x - v (E e).1 else 0))) =
        (if x = S then 1 else if x = T then -1 else 0)) :
    (v S - v T).den ≤ 20 := by
  classical
  choose f hf using occurs
  have inj : Function.Injective f := by
    intro k l eqf
    have eqE := congrArg E eqf
    apply distinct59
    rcases hf k with hk | hk <;> rcases hf l with hl | hl <;>
      rw [hk, hl] at eqE <;>
      simp only [Prod.mk.injEq, Function.Embedding.apply_eq_iff_eq] at eqE <;>
      tauto
  let d := Equiv.ofBijective f ⟨inj, (Finite.injective_iff_surjective.mp inj)⟩
  let A (k : Fin 20) := if E (f k) = (p (left59 k), p (right59 k))
    then left59 k else right59 k
  let B (k : Fin 20) := if E (f k) = (p (left59 k), p (right59 k))
    then right59 k else left59 k
  apply s58 E p (fun e => A (d.symm e)) (fun e => B (d.symm e)) _ _ S T st v kir
  · intro e
    obtain ⟨k,rfl⟩ := d.surjective e
    rw [d.symm_apply_apply]
    change E (f k) = _
    by_cases h : E (f k) = (p (left59 k), p (right59 k))
    · simpa only [A,B,if_pos h] using h
    · simpa only [A,B,if_neg h] using (hf k).resolve_left h
  · intro i j
    let F (e : Fin 20) := arc58 (A (d.symm e)) (B (d.symm e)) i j +
      arc58 (B (d.symm e)) (A (d.symm e)) i j
    change (∑ e, F e) = _
    rw [← d.sum_comp F, ← sum59 i j]
    apply Finset.sum_congr rfl
    intro k _
    simp only [F,d.symm_apply_apply]
    by_cases h : E (f k) = (p (left59 k), p (right59 k)) <;>
      simp [A,B,h,add_comm]

end MathResearch

namespace MathResearch

private inductive Part60 where
  | root
  | nbr (j : Fin 4)
  | res (i : Fin 5)
  deriving DecidableEq

private def slot60 (x : V53) : Part60 :=
  match x.1.val with
  | 0 => if x.2 = 0 then .root else .res 0
  | 1 => .nbr (if x.2 = 0 then 0 else 1)
  | 2 => .res (if x.2 = 0 then 1 else 3)
  | 3 => .res (if x.2 = 0 then 2 else 4)
  | _ => .nbr (if x.2 = 0 then 2 else 3)

private def cross60 (i : Fin 5) (j : Fin 4) : Bool :=
  decide (i = 0 ∨ (i.val % 2 = 1 ↔ j.val < 2))

private def link60 : Part60 → Part60 → Bool
  | .root, .nbr _ | .nbr _, .root => true
  | .nbr j, .res i | .res i, .nbr j => cross60 i j
  | .res i, .res j => cycle56 i j
  | _, _ => false

private theorem slots60 : Function.Injective slot60 ∧
    ∀ k, link60 (slot60 (left59 k)) (slot60 (right59 k)) = true := by
  decide +kernel

private def rename60 (e : Fin 5 ≃ Fin 5) (f : Fin 4 ≃ Fin 4) :
    Part60 → Part60
  | .root => .root
  | .nbr j => .nbr (f j)
  | .res i => .res (e i)

private theorem inj60 (e : Fin 5 ≃ Fin 5) (f : Fin 4 ≃ Fin 4) :
    Function.Injective (rename60 e f) := by
  intro x y h
  cases x <;> cases y <;> simp_all [rename60]

open OMA.S_oeis_a340708

private def has60 (E : Resistors 20) (x y : Vertex 20) : Prop :=
  ∃ k, E k = (x,y) ∨ E k = (y,x)

private theorem rev60 {E : Resistors 20} {x y} (h : has60 E x y) :
    has60 E y x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.symm⟩

theorem s60 (E : Resistors 20) (q : Part60 ↪ Vertex 20)
    (m : Fin 1024) (col : Fin 5 → Finset (Fin 4))
    (reg : ∀ i, deg51 m i + (col i).card = 4)
    (cycle : ∃ c, deg51 m c = 0 ∧ ∀ i, i ≠ c → deg51 m i = 2)
    (tri : ∀ i j, bit51 m i j = true → Disjoint (col i) (col j))
    (rootEdge : ∀ j, has60 E (q .root) (q (.nbr j)))
    (crossEdge : ∀ i j, j ∈ col i → has60 E (q (.res i)) (q (.nbr j)))
    (insideEdge : ∀ i j, bit51 m i j = true →
      has60 E (q (.res i)) (q (.res j)))
    (S T : Vertex 20) (st : S ≠ T) (v : Vertex 20 → ℚ)
    (kir : ∀ x : Vertex 20,
      (∑ k : Fin 20,
        ((if (E k).1 = x then v x - v (E k).2 else 0) +
         (if (E k).2 = x then v x - v (E k).1 else 0))) =
        (if x = S then 1 else if x = T then -1 else 0)) :
    (v S-v T).den ≤ 20 := by
  obtain ⟨e,f,adj,cols⟩ := s56 m col reg cycle tri
  let Q := fun x => q (rename60 e f x)
  have cross (i j) (h : cross60 i j = true) :
      has60 E (Q (.res i)) (Q (.nbr j)) :=
    crossEdge _ _ ((cols i j).2 (by simpa [cross60] using h))
  have hit (x y) (h : link60 x y = true) : has60 E (Q x) (Q y) := by
    cases x <;> cases y <;> simp only [link60] at h
    all_goals first
      | contradiction
      | exact rootEdge _
      | exact rev60 (rootEdge _)
      | exact cross _ _ h
      | exact rev60 (cross _ _ h)
      | exact insideEdge _ _ ((adj _ _).trans h)
  let p : V53 ↪ Vertex 20 :=
    ⟨fun x => Q (slot60 x), q.injective.comp ((inj60 e f).comp slots60.1)⟩
  apply s59 E p _ S T st v kir
  intro k
  exact hit _ _ (slots60.2 k)

end MathResearch

namespace MathResearch

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
private theorem starTable61 : ∀ m : Fin 1024,
    (∃ c, deg51 m c = 4 ∧ ∀ i, i ≠ c → deg51 m i = 1) →
    ∃ c : Fin 5, Function.Bijective (residual56 c 0) ∧
      (∀ i j, bit51 m (residual56 c 0 i) (residual56 c 0 j) =
        decide ((i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0))) ∧
      deg51 m (residual56 c 0 0) = 4 ∧
      ∀ i : Fin 4, deg51 m (residual56 c 0 i.succ) = 1 := by
  decide +kernel

private theorem missing61 : ∀ p : Finset (Fin 4), p.card = 3 →
    ∃ j : Fin 4, ∀ k, k ∈ p ↔ k ≠ j := by
  decide +kernel

theorem s61 (m : Fin 1024) (col : Fin 5 → Finset (Fin 4))
    (reg : ∀ i, deg51 m i + (col i).card = 4)
    (star : ∃ c, deg51 m c = 4 ∧ ∀ i, i ≠ c → deg51 m i = 1)
    (columns : ∀ j : Fin 4, (Finset.univ.filter (fun i => j ∈ col i)).card = 3) :
    ∃ e : Fin 5 ≃ Fin 5, ∃ f : Fin 4 ≃ Fin 4,
      (∀ i j, bit51 m (e i) (e j) =
        decide ((i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0))) ∧
      col (e 0) = ∅ ∧
      ∀ i j : Fin 4, f j ∈ col (e i.succ) ↔ j ≠ i := by
  classical
  obtain ⟨c,bij,adj,center,leaves⟩ := starTable61 m star
  let e := Equiv.ofBijective (residual56 c 0) bij
  have hc : deg51 m (e 0) = 4 := center
  have empty : col (e 0) = ∅ := by
    apply Finset.card_eq_zero.mp
    have h := reg (e 0)
    omega
  have rows (i : Fin 4) : (col (e i.succ)).card = 3 := by
    have hd : deg51 m (e i.succ) = 1 := leaves i
    have h := reg (e i.succ)
    omega
  choose miss hm using fun i => missing61 _ (rows i)
  have onto : Function.Surjective miss := by
    intro j
    by_contra! h
    have sub : Finset.univ.erase (e 0) ⊆
        Finset.univ.filter (fun i => j ∈ col i) := by
      intro x hx
      have ne := (Finset.mem_erase.mp hx).1
      obtain ⟨i,rfl⟩ := e.surjective x
      cases i using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ i =>
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hm i j).2 (Ne.symm (h i))⟩
    have size := Finset.card_le_card sub
    have four : ∀ x : Fin 5, (Finset.univ.erase x).card = 4 := by
      decide +kernel
    rw [four, columns] at size
    omega
  have inj : Function.Injective miss := Finite.injective_iff_surjective.mpr onto
  refine ⟨e, Equiv.ofBijective miss ⟨inj,onto⟩, adj, empty, ?_⟩
  intro i j
  change miss j ∈ col (e i.succ) ↔ j ≠ i
  rw [hm]
  exact not_congr inj.eq_iff

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private def lhs62 : Fin 5 → Part60 :=
  Fin.cases .root (fun i => .res i.succ)

private def rhs62 : Fin 5 → Part60 :=
  Fin.cases (.res 0) (fun j => .nbr j)

private def a62 (k : Fin 20) : Fin 5 := ⟨k.val / 4, by omega⟩
private def b62 (k : Fin 20) : Fin 5 :=
  ⟨(k.val / 4 + 1 + k.val % 4) % 5, by omega⟩

private theorem table62 :
    (∀ k, a62 k ≠ b62 k) ∧
    ∀ k l,
      ((lhs62 (a62 k) = lhs62 (a62 l) ∧ rhs62 (b62 k) = rhs62 (b62 l)) ∨
       (lhs62 (a62 k) = rhs62 (b62 l) ∧ rhs62 (b62 k) = lhs62 (a62 l))) →
      k = l := by
  decide +kernel

theorem s62 (E : Resistors 20) (q : Part60 ↪ Vertex 20)
    (m : Fin 1024) (col : Fin 5 → Finset (Fin 4))
    (reg : ∀ i, deg51 m i + (col i).card = 4)
    (star : ∃ c, deg51 m c = 4 ∧ ∀ i, i ≠ c → deg51 m i = 1)
    (columns : ∀ j : Fin 4, (Finset.univ.filter (fun i => j ∈ col i)).card = 3)
    (rootEdge : ∀ j, has60 E (q .root) (q (.nbr j)))
    (crossEdge : ∀ i j, j ∈ col i → has60 E (q (.res i)) (q (.nbr j)))
    (insideEdge : ∀ i j, bit51 m i j = true →
      has60 E (q (.res i)) (q (.res j))) :
    ∃ p : Part60 ↪ Vertex 20, ∀ D : Vertex 20 → Vertex 20 → ℚ,
      (∀ x y, D x y = D y x) →
      (∑ k, D (E k).1 (E k).2) =
        ∑ k, D (p (lhs62 (a62 k))) (p (rhs62 (b62 k))) := by
  classical
  obtain ⟨e,f,adj,_,cols⟩ := s61 m col reg star columns
  let p : Part60 ↪ Vertex 20 :=
    ⟨fun z => q (rename60 e f z), q.injective.comp (inj60 e f)⟩
  have edge (i j : Fin 5) (h : i ≠ j) :
      has60 E (p (lhs62 i)) (p (rhs62 j)) := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (h rfl).elim
      | succ j => exact rootEdge (f j)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        apply insideEdge (e i.succ) (e 0)
        rw [adj]
        simp
      | succ j =>
        apply crossEdge (e i.succ) (f j)
        apply (cols i j).2
        exact fun hji => h (congrArg Fin.succ hji.symm)
  choose g hg using fun k => edge (a62 k) (b62 k) (table62.1 k)
  have inj : Function.Injective g := by
    intro k l he
    have hh := congrArg E he
    apply table62.2
    rcases hg k with hk | hk <;> rcases hg l with hl | hl <;>
      rw [hk, hl] at hh <;>
      simp only [Prod.mk.injEq, Function.Embedding.apply_eq_iff_eq] at hh <;>
      tauto
  let d := Equiv.ofBijective g ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  refine ⟨p, fun D symmD => ?_⟩
  rw [← d.sum_comp (fun k => D (E k).1 (E k).2)]
  apply Finset.sum_congr rfl
  intro k _
  change D (E (g k)).1 (E (g k)).2 = _
  rcases hg k with hk | hk
  · rw [hk]
  · rw [hk]
    exact symmD _ _

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private def slot63 (x : V53) : Part60 :=
  if x.2 = 0 then lhs62 x.1 else rhs62 x.1

private def l63 (k : Fin 20) : V53 := (a62 k,0)
private def r63 (k : Fin 20) : V53 := (b62 k,1)

private def A63 (i j : V53) : ℚ :=
  if i.2 ≠ j.2 ∧ i.1 ≠ j.1 then 1 else 0

private def L63 (i j : V53) : ℚ :=
  (if i = j then 4 else 0) - A63 i j

private def R63 (i j : V53) : ℚ :=
  if i = j then 0 else if i.2 = j.2 then 8/15
  else if i.1 = j.1 then 7/12 else 9/20

private def W63 (i j : V53) : ℚ := -R63 i j / 2

set_option maxHeartbeats 8000000 in
private theorem cert63 :
    Function.Injective slot63 ∧
    (∀ i j, (∑ k, (arc58 (l63 k) (r63 k) i j +
      arc58 (r63 k) (l63 k) i j)) = A63 i j) ∧
    (∀ i, (∑ j, A63 i j) = 4) ∧
    (∀ i j, (∑ x, W63 i x * L63 x j) =
      (if i = j then 1 else 0) - 1/10) ∧
    (∀ s t, W63 s s - W63 s t - (W63 t s - W63 t t) = R63 s t) ∧
    ∀ s t, (R63 s t).den ≤ 20 := by
  decide +kernel

theorem s63 (E : Resistors 20) (q : Part60 ↪ Vertex 20)
    (m : Fin 1024) (col : Fin 5 → Finset (Fin 4))
    (reg : ∀ i, deg51 m i + (col i).card = 4)
    (star : ∃ c, deg51 m c = 4 ∧ ∀ i, i ≠ c → deg51 m i = 1)
    (columns : ∀ j : Fin 4, (Finset.univ.filter (fun i => j ∈ col i)).card = 3)
    (re : ∀ j, has60 E (q .root) (q (.nbr j)))
    (ce : ∀ i j, j ∈ col i → has60 E (q (.res i)) (q (.nbr j)))
    (ie : ∀ i j, bit51 m i j = true → has60 E (q (.res i)) (q (.res j)))
    (S T : Vertex 20) (st : S ≠ T) (v : Vertex 20 → ℚ)
    (kir : ∀ x : Vertex 20,
      (∑ k : Fin 20,
        ((if (E k).1 = x then v x - v (E k).2 else 0) +
         (if (E k).2 = x then v x - v (E k).1 else 0))) =
        (if x = S then 1 else if x = T then -1 else 0)) :
    (v S-v T).den ≤ 20 := by
  obtain ⟨p,hp⟩ := s62 E q m col reg star columns re ce ie
  obtain ⟨inj,counts,rows,cert,ans,bound⟩ := cert63
  let P : V53 ↪ Vertex 20 := ⟨fun i => p (slot63 i),p.injective.comp inj⟩
  let D (x a b : Vertex 20) : ℚ :=
    (if a = x then v x-v b else 0) + (if b = x then v x-v a else 0)
  have cur (x : Vertex 20) :
      (∑ k, D x (P (l63 k)) (P (r63 k))) =
        (if x = S then 1 else if x = T then -1 else 0) := by
    have h := hp (D x) (fun a b => add_comm _ _)
    change (∑ k, D x (E k).1 (E k).2) =
      (∑ k, D x (P (l63 k)) (P (r63 k))) at h
    rw [← h]
    exact kir x
  have hs : ∃ i, P i = S := by
    by_contra! h
    simpa [D,h] using cur S
  have ht : ∃ i, P i = T := by
    by_contra! h
    simpa [D,h,Ne.symm st] using cur T
  obtain ⟨s,rfl⟩ := hs
  obtain ⟨t,rfl⟩ := ht
  let u := fun i : V53 => v (P i)
  have eqn (i : V53) : (∑ j, L63 i j * u j) =
      (if i = s then 1 else 0) - (if i = t then 1 else 0) := by
    have flow : (∑ j, A63 i j * (u i-u j)) =
        (if i = s then 1 else if i = t then -1 else 0) := by
      simp_rw [← counts, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [add_mul, Finset.sum_add_distrib, pick58]
      simpa only [D,u,Function.Embedding.apply_eq_iff_eq,Finset.sum_add_distrib]
        using cur (P i)
    simp_rw [mul_sub] at flow
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, rows] at flow
    simp only [L63,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [flow]
    have ne : s ≠ t := fun h => st (congrArg P h)
    by_cases h : i = s
    · subst i
      simp [ne]
    · simp [h]
      split <;> norm_num
  have recover (i : V53) : W63 i s - W63 i t =
      u i - ∑ j, (1/10 : ℚ) * u j := by
    calc
      _ = ∑ x, W63 i x * ((if x = s then 1 else 0) -
            (if x = t then 1 else 0)) := by
              simp [mul_sub,mul_ite,Finset.sum_sub_distrib]
      _ = ∑ x, ∑ j, (W63 i x * L63 x j) * u j := by
            simp_rw [← eqn, Finset.mul_sum, mul_assoc]
      _ = ∑ j, ((if i = j then 1 else 0) - 1/10) * u j := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul,cert]
      _ = _ := by simp [sub_mul,ite_mul,Finset.sum_sub_distrib]
  have val : u s-u t = R63 s t := by
    linarith [recover s,recover t,ans s t]
  change (u s-u t).den ≤ 20
  rw [val]
  exact bound s t

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

theorem s64 (E : Resistors 20) (A : Finset (Vertex 20))
    (ten : A.card = 10) (r : Vertex 20) (hr : r ∈ A)
    (loopFree : ¬ has60 E r r)
    (closed : ∀ x, has60 E r x → x ∈ A)
    (four : (A.filter (fun x => ∃ k, E k = (r,x) ∨ E k = (x,r))).card = 4) :
    ∃ q : Part60 ↪ Vertex 20, q .root = r ∧
      (∀ x, (∃ j, q (.nbr j) = x) ↔ has60 E r x) ∧
      (∀ x, (∃ i, q (.res i) = x) ↔ x ∈ A ∧ x ≠ r ∧ ¬ has60 E r x) ∧
      (∀ x, (∃ z, q z = x) ↔ x ∈ A) := by
  classical
  let N := A.filter (fun x => ∃ k, E k = (r,x) ∨ E k = (x,r))
  have memN (x) : x ∈ N ↔ has60 E r x := by
    change x ∈ A.filter _ ↔ _
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨closed x h,h⟩⟩
  have sub : N ⊆ A.erase r := by
    intro x hx
    have h := (memN x).1 hx
    exact Finset.mem_erase.mpr ⟨fun eq => loopFree (eq ▸ h), closed x h⟩
  let B := A.erase r \ N
  have five : B.card = 5 := by
    change (A.erase r \ N).card = 5
    rw [Finset.card_sdiff_of_subset sub, Finset.card_erase_of_mem hr, ten]
    change 10 - 1 - (A.filter _).card = 5
    rw [four]
  let f : Fin 4 ≃ ↥N := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_fin, Fintype.card_coe] using four.symm)
  let g : Fin 5 ≃ ↥B := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_fin, Fintype.card_coe] using five.symm)
  let F : Part60 → Vertex 20
    | .root => r
    | .nbr j => (f j).val
    | .res i => (g i).val
  have hn (j) := Finset.mem_erase.mp (sub (f j).property)
  have hb (i) := Finset.mem_sdiff.mp (show (g i).val ∈ A.erase r \ N from (g i).property)
  have hbr (i) := Finset.mem_erase.mp (hb i).1
  have sep (j i) : (f j).val ≠ (g i).val := by
    intro h
    exact (hb i).2 (h ▸ (f j).property)
  have inj : Function.Injective F := by
    intro x y h
    cases x <;> cases y <;> simp only [F] at h
    all_goals first
      | rfl
      | exact congrArg Part60.nbr (f.injective (Subtype.ext h))
      | exact congrArg Part60.res (g.injective (Subtype.ext h))
      | exact False.elim ((hn _).1 h)
      | exact False.elim ((hn _).1 h.symm)
      | exact False.elim ((hbr _).1 h)
      | exact False.elim ((hbr _).1 h.symm)
      | exact False.elim (sep _ _ h)
      | exact False.elim (sep _ _ h.symm)
  let q : Part60 ↪ Vertex 20 := ⟨F,inj⟩
  have n (x) : (∃ j, q (.nbr j) = x) ↔ has60 E r x := by
    constructor
    · rintro ⟨j,rfl⟩
      exact (memN _).1 (f j).property
    · intro h
      let y : ↥N := ⟨x,(memN x).2 h⟩
      exact ⟨f.symm y, congrArg Subtype.val (f.apply_symm_apply y)⟩
  have b (x) : (∃ i, q (.res i) = x) ↔ x ∈ A ∧ x ≠ r ∧ ¬ has60 E r x := by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(hbr i).2,(hbr i).1,fun h => (hb i).2 ((memN _).2 h)⟩
    · rintro ⟨hx,ne,nh⟩
      let y : ↥B := ⟨x,Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨ne,hx⟩,fun h => nh ((memN x).1 h)⟩⟩
      exact ⟨g.symm y, congrArg Subtype.val (g.apply_symm_apply y)⟩
  refine ⟨q,rfl,n,b,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨z,rfl⟩
    cases z with
    | root => exact hr
    | nbr j => exact (hn j).2
    | res i => exact (hbr i).2
  · intro hx
    by_cases eq : x = r
    · exact ⟨.root,eq.symm⟩
    by_cases h : has60 E r x
    · obtain ⟨j,hj⟩ := (n x).2 h
      exact ⟨.nbr j,hj⟩
    · obtain ⟨i,hi⟩ := (b x).2 ⟨hx,eq,h⟩
      exact ⟨.res i,hi⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

set_option maxHeartbeats 6000000 in
private theorem maskCard66 : ∀ (m : Fin 1024) (i : Fin 5),
    (Finset.univ.filter (fun j => bit51 m i j = true)).card = deg51 m i := by
  decide +kernel

theorem s66 (E : Resistors 20) (A : Finset (Vertex 20))
    (q : Part60 ↪ Vertex 20)
    (cover : ∀ x, (∃ z, q z = x) ↔ x ∈ A)
    (rootN : ∀ x, (∃ j, q (.nbr j) = x) ↔ has60 E (q .root) x)
    (indep : ∀ j k, ¬ has60 E (q (.nbr j)) (q (.nbr k)))
    (four : ∀ x ∈ A,
      (A.filter (fun y => ∃ k, E k = (x,y) ∨ E k = (y,x))).card = 4)
    (m : Fin 1024) (col : Fin 5 → Finset (Fin 4))
    (hm : ∀ i j, bit51 m i j = true ↔ has60 E (q (.res i)) (q (.res j)))
    (hc : ∀ i j, j ∈ col i ↔ has60 E (q (.res i)) (q (.nbr j))) :
    (∀ i, deg51 m i + (col i).card = 4) ∧
    ∀ j : Fin 4, (Finset.univ.filter (fun i => j ∈ col i)).card = 3 := by
  classical
  let R : Fin 5 ↪ Vertex 20 :=
    ⟨fun i => q (.res i), fun _ _ h => by simpa using q.injective h⟩
  let N : Fin 4 ↪ Vertex 20 :=
    ⟨fun j => q (.nbr j), fun _ _ h => by simpa using q.injective h⟩
  let nb (x : Vertex 20) := A.filter
    (fun y => ∃ k, E k = (x,y) ∨ E k = (y,x))
  have mem (x y) : y ∈ nb x ↔ y ∈ A ∧ has60 E x y :=
    Finset.mem_filter
  have active (z : Part60) : q z ∈ A := (cover _).1 ⟨z,rfl⟩
  have sep (i j) : R i ≠ N j := fun h => by cases q.injective h
  have off (i) : R i ≠ q .root := fun h => by cases q.injective h
  have nr (i) : ¬ has60 E (R i) (q .root) := by
    intro h
    obtain ⟨j,hj⟩ := (rootN _).2 (rev60 h)
    exact sep i j hj.symm
  constructor
  · intro i
    let B := Finset.univ.filter (fun j => bit51 m i j = true)
    have dis : Disjoint (B.map R) ((col i).map N) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hy
      exact sep a b hb.symm
    have eqn : nb (R i) = B.map R ∪ (col i).map N := by
      ext x
      rw [mem, Finset.mem_union]
      constructor
      · rintro ⟨ha,h⟩
        obtain ⟨z,rfl⟩ := (cover _).2 ha
        cases z with
        | root => exact (nr i h).elim
        | nbr j => exact Or.inr (Finset.mem_map.mpr ⟨j,(hc i j).2 h,rfl⟩)
        | res j => exact Or.inl (Finset.mem_map.mpr
            ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hm i j).2 h⟩,rfl⟩)
      · rintro (hx | hx)
        · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
          exact ⟨active _,(hm i j).1 (Finset.mem_filter.mp hj).2⟩
        · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
          exact ⟨active _,(hc i j).1 hj⟩
    have h : (nb (R i)).card = 4 := four _ (active _)
    rw [eqn,Finset.card_union_of_disjoint dis,Finset.card_map,Finset.card_map] at h
    simpa only [B,maskCard66] using h
  · intro j
    let C := Finset.univ.filter (fun i => j ∈ col i)
    have notin : q .root ∉ C.map R := by
      intro hx
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
      exact off i hi
    have eqn : nb (N j) = insert (q .root) (C.map R) := by
      ext x
      rw [mem, Finset.mem_insert]
      constructor
      · rintro ⟨ha,h⟩
        obtain ⟨z,rfl⟩ := (cover _).2 ha
        cases z with
        | root => exact Or.inl rfl
        | nbr k => exact (indep j k h).elim
        | res i => exact Or.inr (Finset.mem_map.mpr
            ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc i j).2 (rev60 h)⟩,rfl⟩)
      · rintro (rfl | hx)
        · exact ⟨active _,rev60 ((rootN _).1 ⟨j,rfl⟩)⟩
        · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
          exact ⟨active _,rev60 ((hc i j).1 (Finset.mem_filter.mp hi).2)⟩
    have h : (nb (N j)).card = 4 := four _ (active _)
    rw [eqn,Finset.card_insert_of_notMem notin,Finset.card_map] at h
    change C.card = 3
    omega

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

set_option maxHeartbeats 6000000 in
private theorem starMask70 : ∀ a : Fin 5, ∃ m : Fin 1024,
    (∀ i j, bit51 m i j = true ↔
      (i = a ∧ j ≠ a) ∨ (i ≠ a ∧ j = a)) ∧
    deg51 m a = 4 ∧ ∀ i, i ≠ a → deg51 m i = 1 := by
  decide +kernel

theorem s70 (E : Resistors 20) (A : Finset (Vertex 20))
    (ten : A.card = 10) (r c : Vertex 20) (hr : r ∈ A) (hc : c ∈ A)
    (ne : c ≠ r) (apart : ¬ has60 E r c)
    (far : ∀ x, has60 E r x → ¬ has60 E c x)
    (closed : ∀ x, has60 E r x → x ∈ A)
    (tri : ∀ x y z, has60 E x y → has60 E x z → ¬ has60 E y z)
    (four : ∀ x ∈ A,
      (A.filter (fun y => ∃ k, E k = (x,y) ∨ E k = (y,x))).card = 4)
    (S T : Vertex 20) (st : S ≠ T) (v : Vertex 20 → ℚ)
    (kir : ∀ x : Vertex 20,
      (∑ k : Fin 20,
        ((if (E k).1 = x then v x - v (E k).2 else 0) +
         (if (E k).2 = x then v x - v (E k).1 else 0))) =
        (if x = S then 1 else if x = T then -1 else 0)) :
    (v S-v T).den ≤ 20 := by
  classical
  have loops (x) : ¬ has60 E x x := fun h => tri x x x h h h
  obtain ⟨q,qr,rn,rs,cover⟩ :=
    s64 E A ten r hr (loops r) closed (four r hr)
  obtain ⟨a,ha⟩ := (rs c).2 ⟨hc,ne,apart⟩
  let R : Fin 5 ↪ Vertex 20 :=
    ⟨fun i => q (.res i), fun _ _ h => by simpa using q.injective h⟩
  let U := (Finset.univ.erase a).map R
  let B := A.filter (fun y => ∃ k, E k = (c,y) ∨ E k = (y,c))
  have sub : B ⊆ U := by
    intro y hy
    obtain ⟨hyA,edge⟩ := Finset.mem_filter.mp hy
    have cy : has60 E c y := edge
    have yr : y ≠ r := by
      rintro rfl
      exact apart (rev60 cy)
    obtain ⟨i,hi⟩ := (rs y).2 ⟨hyA,yr,fun h => far y h cy⟩
    have ia : i ≠ a := by
      rintro rfl
      exact loops c (hi.symm.trans ha ▸ cy)
    exact Finset.mem_map.mpr ⟨i,Finset.mem_erase.mpr ⟨ia,Finset.mem_univ _⟩,hi⟩
  have eqn : B = U := by
    apply Finset.eq_of_subset_of_card_le sub
    have hb : B.card = 4 := four c hc
    simp [U,hb]
  have leaf (i : Fin 5) (hi : i ≠ a) : has60 E c (q (.res i)) := by
    have hu : R i ∈ U := Finset.mem_map.mpr
      ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩
    rw [← eqn] at hu
    exact (Finset.mem_filter.mp hu).2
  obtain ⟨m,bits,deg,ones⟩ := starMask70 a
  have mask (i j) : bit51 m i j = true ↔
      has60 E (q (.res i)) (q (.res j)) := by
    rw [bits]
    by_cases h : i = a <;> by_cases k : j = a
    · subst i
      subst j
      simp [loops]
    · subst i
      simp [k,ha,leaf j k]
    · subst j
      simp [h,ha,rev60 (leaf i h)]
    · simp [h,k,tri _ _ _ (leaf i h) (leaf j k)]
  let col (i : Fin 5) := Finset.univ.filter
    (fun j : Fin 4 => has60 E (q (.res i)) (q (.nbr j)))
  have cross (i j) : j ∈ col i ↔ has60 E (q (.res i)) (q (.nbr j)) := by
    simp [col]
  rw [← qr] at rn
  have re (j : Fin 4) := (rn (q (.nbr j))).1 ⟨j,rfl⟩
  obtain ⟨reg,cols⟩ := s66 E A q cover rn
    (fun j k => tri _ _ _ (re j) (re k)) four m col mask cross
  exact s63 E q m col reg ⟨a,deg,ones⟩ cols re
    (fun i j => (cross i j).1) (fun i j => (mask i j).1) S T st v kir

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private def nb71 (E : Resistors 20) (A : Finset (Vertex 20)) (x : Vertex 20) :=
  A.filter (fun y => ∃ k, E k = (x,y) ∨ E k = (y,x))

theorem s71 (E : Resistors 20) (A : Finset (Vertex 20))
    (ten : A.card = 10)
    (closed : ∀ x ∈ A, ∀ y, has60 E x y → y ∈ A)
    (tri : ∀ x y z, has60 E x y → has60 E x z → ¬ has60 E y z)
    (four : ∀ x ∈ A, (nb71 E A x).card = 4)
    (x y : Vertex 20) (hx : x ∈ A) (hy : y ∈ A)
    (apart : ¬ has60 E y x)
    (three : 3 ≤ (nb71 E A x ∩ nb71 E A y).card)
    (S T : Vertex 20) (st : S ≠ T) (v : Vertex 20 → ℚ)
    (kir : ∀ a : Vertex 20,
      (∑ k : Fin 20,
        ((if (E k).1 = a then v a - v (E k).2 else 0) +
         (if (E k).2 = a then v a - v (E k).1 else 0))) =
        (if a = S then 1 else if a = T then -1 else 0)) :
    nb71 E A x = nb71 E A y ∨ (v S-v T).den ≤ 20 := by
  classical
  let N := nb71 E A
  have mem (a b) : b ∈ N a ↔ b ∈ A ∧ has60 E a b := Finset.mem_filter
  have sub (a) : N a ⊆ A := fun b hb => ((mem a b).1 hb).1
  have size (a) (ha : a ∈ A) : (N a).card = 4 := four a ha
  change 3 ≤ (N x ∩ N y).card at three
  by_cases eqn : N x = N y
  · exact Or.inl eqn
  right
  have ns : ¬ N y ⊆ N x := by
    intro h
    exact eqn (Finset.eq_of_subset_of_card_le h (by rw [size x hx,size y hy])).symm
  obtain ⟨z,hzy,hzx⟩ := Finset.not_subset.mp ns
  obtain ⟨hz,yz⟩ := (mem y z).1 hzy
  have zx : z ≠ x := fun h => apart (h ▸ yz)
  have xz : ¬ has60 E x z := fun h => hzx ((mem x z).2 ⟨hz,h⟩)
  have small : N x ∩ N z ⊆ N x \ (N x ∩ N y) := by
    intro b hb
    obtain ⟨bx,bz⟩ := Finset.mem_inter.mp hb
    refine Finset.mem_sdiff.mpr ⟨bx,fun h => ?_⟩
    have yb := ((mem y b).1 (Finset.mem_inter.mp h).2).2
    exact tri y z b yz yb ((mem z b).1 bz).2
  have cap := Finset.card_le_card small
  rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,size x hx] at cap
  apply s70 E A ten x z hx hz zx xz _ (closed x hx) tri four S T st v kir
  intro h xh zh
  have ha := closed x hx h xh
  have bound : N x ∪ N z ⊆ A \ N h := by
    intro b hb
    rcases Finset.mem_union.mp hb with b₁ | b₂
    · exact Finset.mem_sdiff.mpr ⟨sub x b₁, fun bh =>
        tri x h b xh ((mem x b).1 b₁).2 ((mem h b).1 bh).2⟩
    · exact Finset.mem_sdiff.mpr ⟨sub z b₂, fun bh =>
        tri z h b zh ((mem z b).1 b₂).2 ((mem h b).1 bh).2⟩
  have u := Finset.card_le_card bound
  rw [Finset.card_sdiff_of_subset (sub h),ten,size h ha] at u
  have count := Finset.card_union_add_card_inter (N x) (N z)
  rw [size x hx,size z hz] at count
  omega

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

theorem s73 (E : Resistors 20) (A : Finset (Vertex 20))
    (ten : A.card = 10)
    (closed : ∀ x ∈ A, ∀ y, has60 E x y → y ∈ A)
    (tri : ∀ x y z, has60 E x y → has60 E x z → ¬ has60 E y z)
    (four : ∀ x ∈ A, (nb71 E A x).card = 4)
    (S T : Vertex 20) (st : S ≠ T) (v : Vertex 20 → ℚ)
    (kir : ∀ a : Vertex 20,
      (∑ k : Fin 20,
        ((if (E k).1 = a then v a - v (E k).2 else 0) +
         (if (E k).2 = a then v a - v (E k).1 else 0))) =
        (if a = S then 1 else if a = T then -1 else 0)) :
    (v S-v T).den ≤ 20 ∨
      ∀ x ∈ A, ∃ y ∈ A, y ≠ x ∧ nb71 E A x = nb71 E A y := by
  classical
  by_cases good : (v S-v T).den ≤ 20
  · exact Or.inl good
  right
  intro x hx
  let N := nb71 E A
  have mem (a b) : b ∈ N a ↔ b ∈ A ∧ has60 E a b := Finset.mem_filter
  have size (a) (ha : a ∈ A) : (N a).card = 4 := four a ha
  let B := A.erase x \ N x
  have sub : N x ⊆ A.erase x := by
    intro z hz
    obtain ⟨ha,h⟩ := (mem x z).1 hz
    apply Finset.mem_erase.mpr
    refine ⟨?_,ha⟩
    intro eqn
    have loop : has60 E x x := by simpa only [eqn] using h
    exact tri x x x loop loop loop
  have five : B.card = 5 := by
    dsimp only [B]
    rw [Finset.card_sdiff_of_subset sub, Finset.card_erase_of_mem hx, ten, size x hx]
  have row (z) (hz : z ∈ N x) :
      (B.filter (fun y => z ∈ N y)).card = 3 := by
    obtain ⟨za,xz⟩ := (mem x z).1 hz
    have eqn : B.filter (fun y => z ∈ N y) = (N z).erase x := by
      ext y
      constructor
      · intro h
        obtain ⟨yb,zy⟩ := Finset.mem_filter.mp h
        obtain ⟨ne,ya⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp yb).1
        exact Finset.mem_erase.mpr ⟨ne,(mem z y).2
          ⟨ya,rev60 ((mem y z).1 zy).2⟩⟩
      · intro h
        obtain ⟨ne,yz⟩ := Finset.mem_erase.mp h
        obtain ⟨ya,zy⟩ := (mem z y).1 yz
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne,ya⟩,?_⟩,
          (mem y z).2 ⟨za,rev60 zy⟩⟩
        intro hxy
        exact tri x z y xz ((mem x y).1 hxy).2 zy
    rw [eqn,Finset.card_erase_of_mem ((mem z x).2 ⟨hx,rev60 xz⟩),size z za]
  have col (y) : ((N x).filter (fun z => z ∈ N y)) = N x ∩ N y := by
    ext z
    simp
  have total : (∑ y ∈ B, (N x ∩ N y).card) = 12 := by
    calc
      _ = ∑ y ∈ B, ∑ z ∈ N x, (if z ∈ N y then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← col,Finset.card_filter]
      _ = ∑ z ∈ N x, ∑ y ∈ B, (if z ∈ N y then 1 else 0 : ℕ) :=
        Finset.sum_comm
      _ = ∑ _z ∈ N x, (3 : ℕ) := by
        apply Finset.sum_congr rfl
        intro z hz
        simpa only [Finset.card_filter] using row z hz
      _ = 12 := by simp [size x hx]
  have pick : ∃ y ∈ B, 3 ≤ (N x ∩ N y).card := by
    by_contra! h
    have ub : (∑ y ∈ B, (N x ∩ N y).card) ≤ ∑ _y ∈ B, (2 : ℕ) :=
      Finset.sum_le_sum (fun y hy => by have := h y hy; omega)
    simp [total,five] at ub
  obtain ⟨y,yb,three⟩ := pick
  obtain ⟨ye,yn⟩ := Finset.mem_sdiff.mp yb
  obtain ⟨ne,ya⟩ := Finset.mem_erase.mp ye
  have apart : ¬ has60 E y x := fun h => yn ((mem x y).2 ⟨ya,rev60 h⟩)
  exact ⟨y,ya,ne,(s71 E A ten closed tri four x y hx ya apart three
    S T st v kir).resolve_right good⟩

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

theorem s74 (E : Resistors 20) (A : Finset (Vertex 20))
    (ten : A.card = 10)
    (tri : ∀ x y z, has60 E x y → has60 E x z → ¬ has60 E y z)
    (four : ∀ x ∈ A, (nb71 E A x).card = 4)
    (tw : ∀ x ∈ A, ∃ y ∈ A, y ≠ x ∧ nb71 E A x = nb71 E A y)
    (x : Vertex 20) (hx : x ∈ A) :
    (A.filter (fun z => nb71 E A z = nb71 E A x)).card = 2 := by
  classical
  let N := nb71 E A
  let C := A.filter (fun z => N z = N x)
  change C.card = 2
  have mem (a b) : b ∈ N a ↔ b ∈ A ∧ has60 E a b := Finset.mem_filter
  have active {a b} (h : b ∈ N a) := ((mem a b).1 h).1
  have flip {a b} (ha : a ∈ A) (h : b ∈ N a) : a ∈ N b :=
    (mem b a).2 ⟨ha,rev60 ((mem a b).1 h).2⟩
  have cm (a) : a ∈ C ↔ a ∈ A ∧ N a = N x := Finset.mem_filter
  have pair {a b : Vertex 20} {D : Finset (Vertex 20)}
      (ha : a ∈ D) (hb : b ∈ D) (ne : b ≠ a) : 2 ≤ D.card := by
    have sub : ({b,a} : Finset _) ⊆ D := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    simpa [ne] using Finset.card_le_card sub
  obtain ⟨w,hw,wx,eqw⟩ := tw x hx
  have low := pair ((cm x).2 ⟨hx,rfl⟩) ((cm w).2 ⟨hw,eqw.symm⟩) wx
  by_contra bad
  have large : 3 ≤ C.card := by omega
  have full (y) (hy : y ∈ N x) : N y = C := by
    have sub : C ⊆ N y := by
      intro b hb
      obtain ⟨ba,eqb⟩ := (cm b).1 hb
      exact flip ba (show y ∈ N b by rw [eqb]; exact hy)
    apply Finset.Subset.antisymm _ sub
    intro z hz
    by_contra out
    obtain ⟨b,ba,bz,eqb⟩ := tw z (active hz)
    have same : N z = N b := eqb
    have yn : y ∈ N b := same ▸ flip (active hy) hz
    have bn := flip ba yn
    have bout : b ∉ C := fun h => out ((cm z).2
      ⟨active hz,same.trans ((cm b).1 h).2⟩)
    have two := pair (Finset.mem_sdiff.mpr ⟨hz,out⟩)
      (Finset.mem_sdiff.mpr ⟨bn,bout⟩) bz
    rw [Finset.card_sdiff_of_subset sub] at two
    have sz : (N y).card = 4 := four y (active hy)
    omega
  have sx : (N x).card = 4 := four x hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (N x).card by omega)
  have sc : C.card = 4 := by rw [← full y hy]; exact four y (active hy)
  have dis : Disjoint C (N x) := by
    apply Finset.disjoint_left.mpr
    intro z hc hz
    have loop := hz
    rw [← ((cm z).1 hc).2] at loop
    have h := ((mem z z).1 loop).2
    exact tri z z z h h h
  let U := C ∪ N x
  have subU : U ⊆ A := Finset.union_subset
    (fun z hz => ((cm z).1 hz).1) (fun _ hz => active hz)
  have su : U.card = 8 := by
    change (C ∪ N x).card = 8
    rw [Finset.card_union_of_disjoint dis,sc,sx]
  have rest : (A \ U).card = 2 := by
    rw [Finset.card_sdiff_of_subset subU,ten,su]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (A \ U).card by omega)
  obtain ⟨za,zo⟩ := Finset.mem_sdiff.mp hz
  have subZ : N z ⊆ A \ U := by
    intro b hb
    refine Finset.mem_sdiff.mpr ⟨active hb,fun bu => zo ?_⟩
    have zb := flip za hb
    rcases Finset.mem_union.mp bu with bc | bx
    · exact Finset.mem_union_right _ (((cm b).1 bc).2 ▸ zb)
    · exact Finset.mem_union_left _ (full b bx ▸ zb)
  have impossible := Finset.card_le_card subZ
  have sz : (N z).card = 4 := four z za
  omega

end MathResearch

namespace MathResearch

private abbrev Site76 := Fin 5 × Fin 2

private def near76 (x y : Site76) : Prop :=
  x.1 + 1 = y.1 ∨ y.1 + 1 = x.1

private instance (x y : Site76) : Decidable (near76 x y) := by
  unfold near76
  infer_instance

private def lap76 (x y : Site76) : ℚ :=
  if x = y then 4 else if near76 x y then -1 else 0

private def weight76 (s x : Site76) : ℚ :=
  if s = x then 5 else if s.1 = x.1 then -5
  else if near76 s x then -4 else -6

set_option maxHeartbeats 4000000 in
private theorem cert76 : ∀ s y : Site76,
    (∑ x : Site76, weight76 s x * lap76 x y) =
      (if y = s then 40 else 0) - 4 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem values76 : ∀ s t : Site76,
    ((weight76 s s - weight76 s t - (weight76 t s - weight76 t t)) /
      40).den ≤ 20 := by
  decide +kernel

theorem s76 (s t : Site76) (v : Site76 → ℚ)
    (kir : ∀ x, (∑ y : Site76, lap76 x y * v y) =
      (if x = s then 1 else 0) - (if x = t then 1 else 0)) :
    (v s - v t).den ≤ 20 := by
  classical
  have test (a : Site76) :
      weight76 a s - weight76 a t =
        40 * v a - ∑ y : Site76, 4 * v y := by
    calc
      _ = ∑ x : Site76, weight76 a x *
          ((if x = s then 1 else 0) - (if x = t then 1 else 0)) := by
            simp [mul_sub, mul_ite, Finset.sum_sub_distrib]
      _ = ∑ x : Site76, ∑ y : Site76,
            (weight76 a x * lap76 x y) * v y := by
            simp only [← kir, Finset.mul_sum, mul_assoc]
      _ = ∑ y : Site76, ∑ x : Site76,
            (weight76 a x * lap76 x y) * v y := Finset.sum_comm
      _ = ∑ y : Site76, ((if y = a then 40 else 0) - 4) * v y := by
            simp only [← Finset.sum_mul, cert76]
      _ = _ := by simp [sub_mul, ite_mul, Finset.sum_sub_distrib]
  have eqn : v s - v t =
      (weight76 s s - weight76 s t - (weight76 t s - weight76 t t)) /
        40 := by linarith [test s, test t]
  rw [eqn]
  exact values76 s t

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private abbrev Wire77 := Site76 × Fin 2

private def dst77 (i : Wire77) : Site76 := (i.1.1 + 1, i.2)

private def inc77 (i : Wire77) (x : Site76) : ℚ :=
  (if i.1 = x then 1 else 0) - (if dst77 i = x then 1 else 0)

private theorem unique77 : ∀ i j : Wire77,
    ((i.1 = j.1 ∧ dst77 i = dst77 j) ∨
     (i.1 = dst77 j ∧ dst77 i = j.1)) → i = j := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem gram77 : ∀ x y : Site76,
    (∑ i : Wire77, inc77 i x * inc77 i y) = lap76 x y := by
  decide +kernel

theorem s77 (E : Resistors 20) (q : Site76 ↪ Vertex 20)
    (edge : ∀ i : Wire77, has60 E (q i.1) (q (dst77 i)))
    (S T : Vertex 20) (st : S ≠ T) (v : Vertex 20 → ℚ)
    (kir : ∀ x : Vertex 20,
      (∑ k : Fin 20,
        ((if (E k).1 = x then v x - v (E k).2 else 0) +
         (if (E k).2 = x then v x - v (E k).1 else 0))) =
          (if x = S then 1 else if x = T then -1 else 0)) :
    (v S - v T).den ≤ 20 := by
  classical
  have ex (i : Wire77) : ∃ k, E k = (q i.1,q (dst77 i)) ∨
      E k = (q (dst77 i),q i.1) := edge i
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j h
    apply unique77 i j
    have eqn := congrArg E h
    rcases hf i with a | a <;> rcases hf j with b | b <;>
      rw [a,b] at eqn
    all_goals simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at eqn
    all_goals tauto
  let e : Wire77 ≃ Fin 20 := Equiv.ofBijective f
    ⟨inj,(Fintype.bijective_iff_injective_and_card f).2
      ⟨inj,by decide⟩ |>.2⟩
  let J (x : Vertex 20) (k : Fin 20) :=
    (if (E k).1 = x then v x - v (E k).2 else 0) +
    (if (E k).2 = x then v x - v (E k).1 else 0)
  have sumJ (x) : (∑ i : Wire77, J x (f i)) =
      (if x = S then 1 else if x = T then -1 else 0) :=
    (e.sum_comp (J x)).trans (kir x)
  have inside (x : Vertex 20) (hx : x = S ∨ x = T) : ∃ a, q a = x := by
    by_contra! out
    have zero (i : Wire77) : J x (f i) = 0 := by
      rcases hf i with h | h <;> simp [J,h,out]
    have h := sumJ x
    rcases hx with rfl | rfl <;> simp [zero,st,Ne.symm st] at h
  obtain ⟨s,rfl⟩ := inside S (Or.inl rfl)
  obtain ⟨t,rfl⟩ := inside T (Or.inr rfl)
  apply s76 s t (fun x => v (q x))
  intro x
  have delta (i : Wire77) :
      (∑ y : Site76, inc77 i y * v (q y)) =
        v (q i.1) - v (q (dst77 i)) := by
    simp [inc77,sub_mul,ite_mul,Finset.sum_sub_distrib]
  have term (i : Wire77) :
      inc77 i x * (v (q i.1) - v (q (dst77 i))) = J (q x) (f i) := by
    rcases hf i with h | h <;>
      by_cases a : i.1 = x <;> by_cases b : dst77 i = x <;>
      simp [inc77,J,h,EmbeddingLike.apply_eq_iff_eq,a,b] <;> ring
  calc
    _ = ∑ y : Site76, ∑ i : Wire77,
        (inc77 i x * inc77 i y) * v (q y) := by
          simp only [← Finset.sum_mul,gram77]
    _ = ∑ i : Wire77, ∑ y : Site76,
        (inc77 i x * inc77 i y) * v (q y) := Finset.sum_comm
    _ = ∑ i : Wire77, J (q x) (f i) := by
          simp only [mul_assoc,← Finset.mul_sum,delta,term]
    _ = _ := by
          rw [sumJ]
          by_cases a : x = s <;> by_cases b : x = t <;>
            simp_all [EmbeddingLike.apply_eq_iff_eq]

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

private theorem twice78 {V W : Type*} [DecidableEq W]
    (D : Finset V) (f : V → W)
    (h : ∀ w ∈ D.image f, (D.filter (fun z => f z = w)).card = 2) :
    D.card = (D.image f).card * 2 := by
  classical
  have one (z) (hz : z ∈ D) :
      (∑ w ∈ D.image f, (if f z = w then 1 else 0 : ℕ)) = 1 := by
    simp [Finset.mem_image_of_mem f hz]
  calc
    D.card = ∑ _z ∈ D, (1 : ℕ) := by simp
    _ = ∑ z ∈ D, ∑ w ∈ D.image f, (if f z = w then 1 else 0 : ℕ) :=
      Finset.sum_congr rfl (fun z hz => (one z hz).symm)
    _ = ∑ w ∈ D.image f, ∑ z ∈ D, (if f z = w then 1 else 0 : ℕ) :=
      Finset.sum_comm
    _ = ∑ _w ∈ D.image f, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro w hw
      simpa only [Finset.card_filter] using h w hw
    _ = _ := by simp

theorem s78 (E : Resistors 20) (A : Finset (Vertex 20))
    (ten : A.card = 10)
    (tri : ∀ x y z, has60 E x y → has60 E x z → ¬ has60 E y z)
    (four : ∀ x ∈ A, (nb71 E A x).card = 4)
    (tw : ∀ x ∈ A, ∃ y ∈ A, y ≠ x ∧ nb71 E A x = nb71 E A y) :
    ∃ q : Site76 ↪ Vertex 20, ∀ i : Fin 5,
      ∃ a b : Fin 5, a ≠ b ∧ ∀ j : Fin 5, ∀ u v : Fin 2,
        has60 E (q (i,u)) (q (j,v)) ↔ j = a ∨ j = b := by
  classical
  let N := nb71 E A
  let Q := A.image N
  let C (w : Finset (Vertex 20)) := A.filter (fun z => N z = w)
  have mem (x y) : y ∈ N x ↔ y ∈ A ∧ has60 E x y := Finset.mem_filter
  have size (w) (hw : w ∈ Q) : (C w).card = 2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    exact s74 E A ten tri four tw x hx
  have five : Q.card = 5 := by
    have h : A.card = Q.card * 2 := twice78 A N size
    omega
  let L : Fin 5 ≃ ↥Q :=
    (Fintype.equivFinOfCardEq (by simpa using five : Fintype.card ↥Q = 5)).symm
  let P (i : Fin 5) : Fin 2 ≃ ↥(C (L i).val) :=
    (Fintype.equivFinOfCardEq (by simpa using size _ (L i).property :
      Fintype.card ↥(C (L i).val) = 2)).symm
  let f (p : Site76) : Vertex 20 := (P p.1 p.2).val
  have info (i u) : f (i,u) ∈ A ∧ N (f (i,u)) = (L i).val :=
    Finset.mem_filter.mp (P i u).property
  have uniq {i j : Fin 5} (h : (L i).val = (L j).val) : i = j :=
    L.injective (Subtype.ext h)
  have inj : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eqn
    have ij := uniq (((info i u).2.symm.trans (congrArg N eqn)).trans (info j v).2)
    subst j
    have uv : u = v := (P i).injective (Subtype.ext eqn)
    simp [uv]
  refine ⟨⟨f,inj⟩,?_⟩
  intro i
  let D := (L i).val
  have row (u) : N (f (i,u)) = D := (info i u).2
  have sub {z} (hz : z ∈ D) : z ∈ A :=
    ((mem _ _).1 ((row 0).symm ▸ hz)).1
  have sat {z y} (hz : z ∈ D) (hy : y ∈ A) (eqn : N y = N z) : y ∈ D := by
    let x := f (i,0)
    have xz := ((mem x z).1 (show z ∈ N x from (row 0).symm ▸ hz)).2
    have back : x ∈ N z := (mem z x).2 ⟨(info i 0).1,rev60 xz⟩
    rw [← eqn] at back
    exact row 0 ▸ (mem x y).2 ⟨hy,rev60 ((mem y x).1 back).2⟩
  have cnt := twice78 D N (by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    have eqn : D.filter (fun y => N y = N z) = C (N z) := by
      ext y
      simp only [C,Finset.mem_filter]
      exact ⟨fun h => ⟨sub h.1,h.2⟩,fun h => ⟨sat hz h.1 h.2,h.2⟩⟩
    rw [eqn]
    exact size _ (Finset.mem_image_of_mem N (sub hz)))
  have sd : D.card = 4 := (row 0) ▸ four _ (info i 0).1
  obtain ⟨c,d,cd,eqn⟩ := Finset.card_eq_two.mp
    (show (D.image N).card = 2 by omega)
  have incl : D.image N ⊆ Q := Finset.image_subset_image (fun _ hz => sub hz)
  have hc : c ∈ Q := incl (by rw [eqn]; simp)
  have hd : d ∈ Q := incl (by rw [eqn]; simp)
  obtain ⟨a,ha⟩ := L.surjective ⟨c,hc⟩
  obtain ⟨b,hb⟩ := L.surjective ⟨d,hd⟩
  have ac : (L a).val = c := congrArg Subtype.val ha
  have bd : (L b).val = d := congrArg Subtype.val hb
  refine ⟨a,b,fun h => cd (ac.symm.trans ((congrArg (fun k => (L k).val) h).trans bd)),?_⟩
  intro j u v
  change has60 E (f (i,u)) (f (j,v)) ↔ _
  have hit : f (j,v) ∈ D ↔ N (f (j,v)) ∈ D.image N := by
    refine ⟨Finset.mem_image_of_mem N,?_⟩
    intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    exact sat hz (info j v).1 he.symm
  rw [eqn,(info j v).2,← ac,← bd] at hit
  simp only [Finset.mem_insert,Finset.mem_singleton] at hit
  constructor
  · intro h
    rcases hit.1 (row u ▸ (mem _ _).2 ⟨(info j v).1,h⟩) with h' | h'
    · exact Or.inl (uniq h')
    · exact Or.inr (uniq h')
  · intro h
    have hd' : f (j,v) ∈ D := hit.2 (by rcases h with rfl | rfl <;> simp)
    exact ((mem _ _).1 ((row u).symm ▸ hd')).2

end MathResearch

namespace MathResearch
open OMA.S_oeis_a340708

set_option maxHeartbeats 2000000 in
private theorem cycle80 (R : Fin 5 → Fin 5 → Prop)
    (sym : ∀ x y, R x y → R y x)
    (tri : ∀ x y z, R x y → R x z → ¬ R y z)
    (row : ∀ x, ∃ a b, a ≠ b ∧ ∀ y, R x y ↔ y = a ∨ y = b) :
    ∃ f : Fin 5 → Fin 5, Function.Injective f ∧ ∀ k, R (f k) (f (k+1)) := by
  classical
  have ne {x y} (h : R x y) : x ≠ y := by
    rintro rfl
    exact tri x x x h h h
  have other (x y) (h : R x y) :
      ∃ z, y ≠ z ∧ R x z ∧ ∀ w, R x w → w = y ∨ w = z := by
    obtain ⟨a,b,ab,H⟩ := row x
    rcases (H y).1 h with rfl | rfl
    · exact ⟨b,ab,(H b).2 (Or.inr rfl),fun w => (H w).1⟩
    · exact ⟨a,ab.symm,(H a).2 (Or.inl rfl),fun w hw => ((H w).1 hw).symm⟩
  let i : Fin 5 := 0
  obtain ⟨j,b,jb,H⟩ := row i
  have ij := (H j).2 (Or.inl rfl)
  have ib := (H b).2 (Or.inr rfl)
  obtain ⟨c,ic,jc,J⟩ := other j i (sym _ _ ij)
  have bc : b ≠ c := by
    rintro rfl
    exact tri i j b ij ib jc
  have ij' := ne ij
  have ib' := ne ib
  have jc' := ne jc
  let D : Finset (Fin 5) := {b,i,j,c}
  have sz : D.card = 4 := by
    simp [D,bc,ic,jc',ij',ib'.symm,jb.symm]
  have remn : (Finset.univ \ D).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),sz]
    decide
  obtain ⟨d,hd⟩ := Finset.card_pos.mp
    (show 0 < (Finset.univ \ D).card by omega)
  have out := (Finset.mem_sdiff.mp hd).2
  simp only [D,Finset.mem_insert,Finset.mem_singleton,not_or] at out
  obtain ⟨db,di,dj,dc⟩ := out
  let f : Fin 5 → Fin 5 := ![b,i,j,c,d]
  have inj : Function.Injective f := by
    intro x y h
    fin_cases x <;> fin_cases y <;> first
      | rfl
      | exact False.elim (by
          first
          | apply bc
          | apply ic
          | apply jc'
          | apply ij'
          | apply ib'
          | apply jb
          | apply db
          | apply di
          | apply dj
          | apply dc
          first | exact h | exact h.symm)
      | exfalso
        first
        | exact bc h | exact bc h.symm
        | exact ic h | exact ic h.symm
        | exact jc' h | exact jc' h.symm
        | exact ij' h | exact ij' h.symm
        | exact ib' h | exact ib' h.symm
        | exact jb h | exact jb h.symm
        | exact db h | exact db h.symm
        | exact di h | exact di h.symm
        | exact dj h | exact dj h.symm
        | exact dc h | exact dc h.symm
  have sur := (Fintype.bijective_iff_injective_and_card f).2
    ⟨inj,rfl⟩ |>.2
  have onlyBC (w) (hw : R d w) : w = b ∨ w = c := by
    obtain ⟨k,rfl⟩ := sur w
    fin_cases k
    · exact Or.inl rfl
    · exact False.elim (((H d).1 (sym _ _ hw)).elim dj db)
    · exact False.elim ((J d (sym _ _ hw)).elim di dc)
    · exact Or.inr rfl
    · exact False.elim (ne hw rfl)
  obtain ⟨u,v,uv,K⟩ := row d
  have U := onlyBC u ((K u).2 (Or.inl rfl))
  have V := onlyBC v ((K v).2 (Or.inr rfl))
  have links : R d b ∧ R d c := by
    rw [K b,K c]
    rcases U with hu | hu <;> rcases V with hv | hv <;>
      rw [hu,hv] at uv ⊢ <;> simp_all only [ne_eq,or_true,true_or,
        eq_self,true_and,and_true,not_true_eq_false]
  refine ⟨f,inj,?_⟩
  intro k
  fin_cases k
  · exact sym _ _ ib
  · exact ij
  · exact jc
  · exact sym _ _ links.2
  · exact links.1

theorem s80 (E : Resistors 20) (A : Finset (Vertex 20))
    (ten : A.card = 10)
    (closed : ∀ x ∈ A, ∀ y, has60 E x y → y ∈ A)
    (tri : ∀ x y z, has60 E x y → has60 E x z → ¬ has60 E y z)
    (four : ∀ x ∈ A, (nb71 E A x).card = 4)
    (S T : Vertex 20) (st : S ≠ T) (v : Vertex 20 → ℚ)
    (kir : ∀ a : Vertex 20,
      (∑ k : Fin 20,
        ((if (E k).1 = a then v a - v (E k).2 else 0) +
         (if (E k).2 = a then v a - v (E k).1 else 0))) =
        (if a = S then 1 else if a = T then -1 else 0)) :
    (v S-v T).den ≤ 20 := by
  rcases s73 E A ten closed tri four S T st v kir with h | twins
  · exact h
  obtain ⟨q,row⟩ := s78 E A ten tri four twins
  let R (x y : Fin 5) := has60 E (q (x,0)) (q (y,0))
  obtain ⟨f,inj,step⟩ := cycle80 R (fun _ _ h => rev60 h)
    (fun _ _ _ => tri _ _ _) (by
      intro i
      obtain ⟨a,b,ab,H⟩ := row i
      exact ⟨a,b,ab,fun j => H j 0 0⟩)
  let p : Site76 ↪ Vertex 20 :=
    ⟨fun x => q (f x.1,x.2), by
      rintro ⟨a,u⟩ ⟨b,w⟩ h
      have e : (f a,u) = (f b,w) := q.injective h
      have ab : a = b := inj (congrArg Prod.fst e)
      have uw : u = w := congrArg (fun z : Site76 => z.2) e
      exact Prod.ext ab uw⟩
  apply s77 E p _ S T st v kir
  rintro ⟨⟨i,u⟩,w⟩
  obtain ⟨a,b,_,H⟩ := row (f i)
  exact (H (f (i+1)) u w).2 ((H (f (i+1)) 0 0).1 (step i))

end MathResearch

namespace MathResearch

private def delta85 {V : Type*} [DecidableEq V] (s t x : V) : ℚ :=
  (if x = s then 1 else 0) - (if x = t then 1 else 0)

private def cur85 {V I : Type*} [DecidableEq V] [Fintype I]
    (E : I → V × V) (u : V → ℚ) (x : V) : ℚ :=
  ∑ i, delta85 (E i).1 (E i).2 x * (u (E i).1 - u (E i).2)

private theorem testDelta85 {V : Type*} [DecidableEq V] [Fintype V]
    (s t : V) (v : V → ℚ) :
    (∑ x, v x * delta85 s t x) = v s - v t := by
  simp [delta85, mul_sub, mul_ite, Finset.sum_sub_distrib]

private theorem testCur85 {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I]
    (E : I → V × V) (u v : V → ℚ) :
    (∑ x, v x * cur85 E u x) =
      ∑ i, (v (E i).1 - v (E i).2) * (u (E i).1 - u (E i).2) := by
  simp only [cur85, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, testDelta85]

theorem s85 {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I]
    (E : I → V × V) (s t a b : V) (u z w : V → ℚ)
    (hu : ∀ x, cur85 E u x = delta85 s t x)
    (hz : ∀ x, cur85 E z x = delta85 a b x)
    (hw : ∀ x, cur85 E w x + delta85 a b x * (w a - w b) =
      delta85 s t x) :
    w s - w t = (u s - u t) - (u a - u b)^2 / (1 + z a - z b) := by
  have reci (f g : V → ℚ) :
      (∑ x, g x * cur85 E f x) = ∑ x, f x * cur85 E g x := by
    rw [testCur85, testCur85]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have cross := reci u z
  simp only [hu, hz, testDelta85] at cross
  have upd (f : V → ℚ) :
      (∑ x, w x * cur85 E f x) =
        f s - f t - (f a - f b) * (w a - w b) := by
    rw [reci]
    have h (x) : cur85 E w x =
        delta85 s t x - delta85 a b x * (w a - w b) := by
      linarith [hw x]
    simp only [h, mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
      ← Finset.sum_mul, testDelta85]
  have h₁ := upd u
  have h₂ := upd z
  simp only [hu, testDelta85] at h₁
  simp only [hz, testDelta85, cross] at h₂
  have energy := testCur85 E z z
  simp only [hz, testDelta85] at energy
  have pos : 0 ≤ z a - z b := by
    rw [energy]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have den : 1 + z a - z b ≠ 0 := by linarith
  have drop : (w a - w b) * (1 + z a - z b) = u a - u b := by
    linarith only [h₂]
  rw [h₁]
  congr 1
  apply (eq_div_iff den).2
  rw [mul_assoc, drop, pow_two]

end MathResearch

namespace MathResearch

theorem s94 {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I]
    (E : I → V × V) (m a b t : V) (ma : m ≠ a) (mb : m ≠ b)
    (mt : m ≠ t) (off : ∀ i, (E i).1 ≠ m ∧ (E i).2 ≠ m)
    (u z w : V → ℚ)
    (hu : ∀ x, cur85 E u x = delta85 a t x)
    (hz : ∀ x, cur85 E z x = delta85 a b x)
    (hw : ∀ x, cur85 E w x +
      delta85 m a x * (w m - w a) + delta85 m b x * (w m - w b) =
        delta85 m t x) :
    w m - w t = 1 + (u a - u t) -
      (1 + (u a - u b))^2 / (2 + (z a - z b)) := by
  classical
  let k := w m - w b
  have zero : cur85 E w m = 0 := by
    unfold cur85
    apply Finset.sum_eq_zero
    intro i _
    simp [delta85, Ne.symm (off i).1, Ne.symm (off i).2]
  have splitI : (w m - w a) + k = 1 := by
    simpa [zero,delta85,ma,mb,mt,k] using hw m
  have reci (f g : V → ℚ) :
      (∑ x, g x * cur85 E f x) = ∑ x, f x * cur85 E g x := by
    rw [testCur85,testCur85]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have test (f : V → ℚ) : (∑ x, w x * cur85 E f x) =
      f a - f t - (f a - f b) * k := by
    rw [reci]
    have h (x) : cur85 E w x = delta85 m t x -
        delta85 m a x * (1-k) - delta85 m b x * k := by
      have h' : 1-k = w m-w a := by linarith only [splitI]
      rw [h']
      dsimp [k]
      linarith only [hw x]
    simp only [h,mul_sub,← mul_assoc,Finset.sum_sub_distrib,
      ← Finset.sum_mul,testDelta85]
    ring
  have U := test u
  have Z := test z
  have cross := reci u z
  simp only [hu,hz,testDelta85] at U Z cross
  have en := testCur85 E z z
  simp only [hz,testDelta85] at en
  have pos : 0 ≤ z a - z b := by
    rw [en]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have den : 2 + (z a - z b) ≠ 0 := by linarith
  have diff : w a - w b = 2*k-1 := by
    dsimp [k] at splitI ⊢
    linarith
  have eqK : k * (2 + (z a - z b)) = 1 + (u a - u b) := by
    linarith only [diff,Z,cross]
  have corr : (1 + (u a-u b))*k =
      (1 + (u a-u b))^2 / (2 + (z a-z b)) := by
    apply (eq_div_iff den).2
    rw [mul_assoc,eqK,pow_two]
  rw [← corr]
  linarith only [U,splitI]

end MathResearch

namespace MathResearch

theorem s95 {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I]
    (E : I → V × V) (m a b t : V) (ma : m ≠ a) (mb : m ≠ b)
    (mt : m ≠ t) (off : ∀ i, (E i).1 ≠ m ∧ (E i).2 ≠ m)
    (u z v w : V → ℚ) (T : ℚ)
    (hu : ∀ x, cur85 E u x = delta85 a t x)
    (hz : ∀ x, cur85 E z x = delta85 a b x)
    (hv : ∀ x, cur85 E v x + delta85 a b x * (v a - v b) =
      delta85 a t x)
    (hw : ∀ x, cur85 E w x +
      delta85 m a x * (w m - w a) + delta85 m b x * (w m - w b) =
      delta85 m t x) :
    (2*T + T*(z a-z b)) * (w m-w t) =
      T + T*((u b-z b)-(u t-z t)) + (T + T*(z a-z b))*(v a-v t) := by
  have cross : z a-z t = u a-u b := by
    have h : (∑ x, z x * cur85 E u x) = ∑ x, u x * cur85 E z x := by
      rw [testCur85,testCur85]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simpa only [hu,hz,testDelta85] using h
  have en := testCur85 E z z
  simp only [hz,testDelta85] at en
  have pos : 0 ≤ z a-z b := by
    rw [en]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  let Z := z a-z b
  let D := u a-u b
  let U := u a-u t
  have h₁ : w m-w t = 1+U-(1+D)^2/(2+Z) :=
    s94 E m a b t ma mb mt off u z w hu hz hw
  have h₂ : v a-v t = U-D^2/(1+Z) := by
    simpa only [Z,D,U,add_sub_assoc] using s85 E a t a b u z v hu hz hv
  have h₃ : (u b-z b)-(u t-z t) = U-2*D+Z := by
    dsimp [U,D,Z]
    linarith only [cross]
  have p : 1+Z ≠ 0 := by dsimp [Z]; linarith
  have q : 2+Z ≠ 0 := by dsimp [Z]; linarith
  change (2*T+T*Z)*(w m-w t) =
    T+T*((u b-z b)-(u t-z t))+(T+T*Z)*(v a-v t)
  rw [h₁,h₂,h₃]
  field_simp [p,q] <;> ring

end MathResearch

namespace MathResearch

theorem s113 {V : Type*} [Fintype V] [DecidableEq V]
    (A U : Matrix V V ℝ) (d lam : V → ℝ) (x : V)
    (sym : ∀ i j, A i j = A j i)
    (pos : ∀ i, 0 < d i) (rows : ∀ i, ∑ j, A i j = d i)
    (orth : U * U.transpose = 1)
    (eig : ∀ i k, ∑ j,
      (A i j / (Real.sqrt (d i) * Real.sqrt (d j))) * U j k =
        lam k * U i k) :
    ∃ k, lam k = 1 ∧ (∑ i, Real.sqrt (d i) * U i k) ≠ 0 := by
  classical
  let h (i : V) := Real.sqrt (d i)
  let S (i j : V) := A i j / (h i * h j)
  let c (k : V) := ∑ i, h i * U i k
  have hp (i) : h i ≠ 0 := (Real.sqrt_pos.2 (pos i)).ne'
  have stat (j) : ∑ i, h i * S i j = h j := by
    calc
      _ = ∑ i, A j i / h j := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [S]
        rw [sym i j]
        field_simp [hp i, hp j]
      _ = d j / h j := by rw [← Finset.sum_div, rows]
      _ = h j := by
        apply (div_eq_iff (hp j)).2
        exact (Real.mul_self_sqrt (pos j).le).symm
  have recov : (∑ k, U x k * c k) = h x := by
    calc
      _ = ∑ k, ∑ i, (U x k * U i k) * h i := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show c k = ∑ i, h i * U i k from rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, (U * U.transpose) x i * h i := by
        rw [Finset.sum_comm]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      _ = h x := by simp [orth, Matrix.one_apply, ite_mul]
  obtain ⟨k,hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra! hz
    simp [hz] at recov
    exact hp x (by linarith only [recov])
  have fixc : lam k * c k = c k := by
    calc
      _ = ∑ i, h i * (lam k * U i k) := by
        simp only [c, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, ∑ j, (h i * S i j) * U j k := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← eig i k, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change h i * (S i j * U j k) = _
        ring
      _ = c k := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, stat, c]
  refine ⟨k, ?_, hk⟩
  exact (mul_eq_zero.mp (show (lam k - 1) * c k = 0 by
    linarith only [fixc])).resolve_right hk |> sub_eq_zero.mp

end MathResearch

namespace MathResearch

theorem s115 {n : ℕ}
    (A U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (d lam : Fin (n+1) → ℝ)
    (sym : ∀ i j, A i j = A j i)
    (pos : ∀ i, 0 < d i) (rows : ∀ i, ∑ j, A i j = d i)
    (orth : U * U.transpose = 1)
    (eig : ∀ i k, ∑ j,
      (A i j / (Real.sqrt (d i) * Real.sqrt (d j))) * U j k =
        lam k * U i k) :
    ∃ p : Equiv.Perm (Fin (n+1)), lam (p 0) = 1 ∧
      let W := U.submatrix id p
      let Q := W.submatrix Fin.succ Fin.succ
      let G : Matrix (Fin n) (Fin n) ℝ := fun i j =>
        (if i = j then 1 else 0) - A i.succ j.succ /
          (Real.sqrt (d i.succ) * Real.sqrt (d j.succ))
      W * W.transpose = 1 ∧
        G.det = Q.det ^ 2 * ∏ a : Fin n, (1 - lam (p a.succ)) := by
  classical
  obtain ⟨k,hk,_⟩ := s113 A U d lam 0 sym pos rows orth eig
  let p := Equiv.swap (0 : Fin (n+1)) k
  have h0 : lam (p 0) = 1 := by simpa [p] using hk
  refine ⟨p,h0,?_⟩
  let W := U.submatrix id p
  let Q := W.submatrix Fin.succ Fin.succ
  let S : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    fun i j => A i j / (Real.sqrt (d i) * Real.sqrt (d j))
  let l := fun a => lam (p a)
  let b := fun a : Fin n => 1 - l a.succ
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    (if i = j then 1 else 0) - S i.succ j.succ
  have ort : W * W.transpose = 1 := by
    rw [← orth]
    ext i j
    change (∑ a, U i (p a) * U j (p a)) = ∑ a, U i a * U j a
    exact Equiv.sum_comp p (fun a => U i a * U j a)
  refine ⟨ort,?_⟩
  have col : S * W = W * Matrix.diagonal l := by
    ext i a
    rw [Matrix.mul_diagonal]
    exact (eig i (p a)).trans (mul_comm _ _)
  have recS : W * Matrix.diagonal l * W.transpose = S := by
    rw [← col, Matrix.mul_assoc, ort, Matrix.mul_one]
  have expn (i j : Fin (n+1)) :
      (if i = j then 1 else 0) - S i j =
        ∑ a : Fin n, W i a.succ * b a * W j a.succ := by
    have idij := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ =>
      M i j) ort
    have sij := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ =>
      M i j) recS
    change (∑ a, W i a * W j a) = (if i = j then 1 else 0) at idij
    change (∑ a, (W * Matrix.diagonal l) i a * W j a) = S i j at sij
    simp only [Matrix.mul_diagonal] at sij
    calc
      _ = ∑ a, W i a * (1 - l a) * W j a := by
        rw [← idij, ← sij, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [Fin.sum_univ_succ]; simp [l,h0,b]
  have factor : G = Q * Matrix.diagonal b * Q.transpose := by
    ext i j
    change (if i = j then 1 else 0) - S i.succ j.succ =
      ∑ a, (Q * Matrix.diagonal b) i a * Q j a
    simp only [Matrix.mul_diagonal]
    simpa only [Fin.succ_inj, Q, Matrix.submatrix_apply] using expn i.succ j.succ
  change G.det = Q.det ^ 2 * ∏ a, b a
  rw [factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  ring

end MathResearch

namespace MathResearch

private theorem expand117 {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (c : ℝ) (row : ∀ j, M 0 j = if j = 0 then c else 0) :
    M.det = c * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [row]

private theorem minor117 {n : ℕ} (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (orth : W * W.transpose = 1) :
    (W.submatrix Fin.succ Fin.succ).det ^ 2 = W 0 0 ^ 2 := by
  classical
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
    if i = 0 then (if j = 0 then 1 else 0) else W i j
  have minor : B.submatrix Fin.succ Fin.succ =
      W.submatrix Fin.succ Fin.succ := by
    ext i j
    change (if i.succ = 0 then (if j.succ = 0 then 1 else 0)
      else W i.succ j.succ) = W i.succ j.succ
    exact if_neg (Fin.succ_ne_zero i)
  have bd := expand117 B 1 (by intro j; simp [B])
  rw [minor, one_mul] at bd
  let T := (B * W.transpose).transpose
  have ent (i j : Fin (n+1)) :
      T i j = if j = 0 then W i 0 else (1 : Matrix _ _ ℝ) j i := by
    change (∑ k, B j k * W i k) = _
    by_cases h : j = 0
    · subst j
      simp [B, ite_mul]
    · simp only [B, if_neg h]
      exact congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => M j i) orth
  have tm : T.submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [Matrix.submatrix_apply, ent, Matrix.one_apply, eq_comm]
  have td := expand117 T (W 0 0) (by
    intro j
    by_cases h : j = 0 <;> simp [ent,h,Matrix.one_apply])
  rw [tm, Matrix.det_one, mul_one] at td
  change (B * W.transpose).transpose.det = W 0 0 at td
  rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose, bd] at td
  have od := congrArg Matrix.det orth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at od
  rw [← td, mul_pow, pow_two W.det, od, mul_one]

theorem s117 {n : ℕ}
    (A U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (d lam : Fin (n+1) → ℝ)
    (sym : ∀ i j, A i j = A j i)
    (pos : ∀ i, 0 < d i) (rows : ∀ i, ∑ j, A i j = d i)
    (orth : U * U.transpose = 1)
    (eig : ∀ i k, ∑ j,
      (A i j / (Real.sqrt (d i) * Real.sqrt (d j))) * U j k =
        lam k * U i k) :
    ∃ p : Equiv.Perm (Fin (n+1)), lam (p 0) = 1 ∧
      let G : Matrix (Fin n) (Fin n) ℝ := fun i j =>
        (if i = j then 1 else 0) - A i.succ j.succ /
          (Real.sqrt (d i.succ) * Real.sqrt (d j.succ))
      G.det = U 0 (p 0) ^ 2 * ∏ a : Fin n, (1 - lam (p a.succ)) := by
  obtain ⟨p,h0,H⟩ := s115 A U d lam sym pos rows orth eig
  obtain ⟨hw,hd⟩ := H
  refine ⟨p,h0,?_⟩
  exact hd.trans (congrArg
    (fun z : ℝ => z * ∏ a : Fin n, (1 - lam (p a.succ)))
    (minor117 (U.submatrix id p) hw))

end MathResearch

namespace MathResearch

private theorem mass120 {n : ℕ}
    (A U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (d lam : Fin (n+1) → ℝ)
    (sym : ∀ i j, A i j = A j i)
    (pos : ∀ i, 0 < d i) (rows : ∀ i, ∑ j, A i j = d i)
    (orth : U * U.transpose = 1)
    (eig : ∀ i k, ∑ j,
      (A i j / (Real.sqrt (d i) * Real.sqrt (d j))) * U j k =
        lam k * U i k) :
    ∃ p : Equiv.Perm (Fin (n+1)), lam (p 0) = 1 ∧
      let G : Matrix (Fin n) (Fin n) ℝ := fun i j =>
        (if i = j then 1 else 0) - A i.succ j.succ /
          (Real.sqrt (d i.succ) * Real.sqrt (d j.succ))
      G.det * (∑ i, d i) = d 0 * ∏ a : Fin n, (1 - lam (p a.succ)) := by
  classical
  obtain ⟨p,h0,hd⟩ := s117 A U d lam sym pos rows orth eig
  refine ⟨p,h0,?_⟩
  dsimp only at hd ⊢
  rw [hd]
  let P := ∏ a : Fin n, (1 - lam (p a.succ))
  change (U 0 (p 0)^2 * P) * _ = d 0 * P
  by_cases hz : P = 0
  · simp [hz]
  let h (i : Fin (n+1)) := Real.sqrt (d i)
  let S (i j : Fin (n+1)) := A i j / (h i * h j)
  let c (k : Fin (n+1)) := ∑ i, h i * U i k
  have hp (i) : h i ≠ 0 := (Real.sqrt_pos.2 (pos i)).ne'
  have stat (j) : ∑ i, h i * S i j = h j := by
    calc
      _ = ∑ i, A j i / h j := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [S]
        rw [sym i j]
        field_simp [hp i, hp j]
      _ = d j / h j := by rw [← Finset.sum_div, rows]
      _ = h j := by
        apply (div_eq_iff (hp j)).2
        exact (Real.mul_self_sqrt (pos j).le).symm
  have fixc (k) : lam k * c k = c k := by
    calc
      _ = ∑ i, h i * (lam k * U i k) := by
        simp only [c, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, ∑ j, (h i * S i j) * U j k := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← eig i k, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change h i * (S i j * U j k) = _
        ring
      _ = c k := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, stat, c]
  have vanish (a : Fin n) : c (p a.succ) = 0 := by
    have nz : 1 - lam (p a.succ) ≠ 0 := by
      intro he
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ a) he
    exact (mul_eq_zero.mp (show (1-lam (p a.succ))*c (p a.succ) = 0 by
      linarith only [fixc (p a.succ)])).resolve_left nz
  have recover (x) : U x (p 0) * c (p 0) = h x := by
    calc
      _ = ∑ a, U x (p a) * c (p a) := by
        rw [Fin.sum_univ_succ]
        simp [vanish]
      _ = ∑ k, U x k * c k := Equiv.sum_comp p (fun k => U x k * c k)
      _ = ∑ k, ∑ i, (U x k * U i k) * h i := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show c k = ∑ i, h i * U i k from rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, (U * U.transpose) x i * h i := by
        rw [Finset.sum_comm]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      _ = h x := by simp [orth, Matrix.one_apply, ite_mul]
  have mass : (∑ i, d i) = c (p 0) * c (p 0) := by
    calc
      _ = ∑ i, (h i * U i (p 0)) * c (p 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc, recover]
        exact (Real.mul_self_sqrt (pos i).le).symm
      _ = _ := by rw [← Finset.sum_mul]
  rw [mass]
  calc
    _ = (U 0 (p 0) * c (p 0)) ^ 2 * P := by ring
    _ = _ := by rw [recover, pow_two, Real.mul_self_sqrt (pos 0).le]

theorem s120 {n : ℕ}
    (A U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (d lam : Fin (n+1) → ℝ)
    (sym : ∀ i j, A i j = A j i)
    (pos : ∀ i, 0 < d i) (rows : ∀ i, ∑ j, A i j = d i)
    (orth : U * U.transpose = 1)
    (eig : ∀ i k, ∑ j,
      (A i j / (Real.sqrt (d i) * Real.sqrt (d j))) * U j k =
        lam k * U i k) :
    ∃ p : Equiv.Perm (Fin (n+1)), lam (p 0) = 1 ∧
      let L : Matrix (Fin n) (Fin n) ℝ := fun i j =>
        (if i = j then d i.succ else 0) - A i.succ j.succ
      L.det * (∑ i, d i) =
        (∏ i, d i) * ∏ a : Fin n, (1 - lam (p a.succ)) := by
  classical
  obtain ⟨p,h0,H⟩ := mass120 A U d lam sym pos rows orth eig
  refine ⟨p,h0,?_⟩
  let h (i : Fin n) := Real.sqrt (d i.succ)
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    (if i = j then 1 else 0) - A i.succ j.succ / (h i * h j)
  let L : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    (if i = j then d i.succ else 0) - A i.succ j.succ
  let P := ∏ a : Fin n, (1 - lam (p a.succ))
  change G.det * (∑ i, d i) = d 0 * P at H
  change L.det * (∑ i, d i) = (∏ i, d i) * P
  have hn (i : Fin n) : h i ≠ 0 := (Real.sqrt_pos.2 (pos i.succ)).ne'
  have sq (i : Fin n) : h i * h i = d i.succ := Real.mul_self_sqrt (pos i.succ).le
  have fac : L = Matrix.diagonal h * G * Matrix.diagonal h := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change (if i = j then d i.succ else 0) - A i.succ j.succ =
      h i * ((if i = j then 1 else 0) - A i.succ j.succ / (h i * h j)) * h j
    have cancel : h i * (A i.succ j.succ / (h i * h j)) * h j =
        A i.succ j.succ := by field_simp [hn i, hn j] <;> ring
    rw [mul_sub, sub_mul, cancel]
    by_cases e : i = j
    · subst j
      simp [sq]
    · simp [e]
  have prodh : (∏ i, h i) * (∏ i, h i) = ∏ i : Fin n, d i.succ := by
    rw [← Finset.prod_mul_distrib]
    simp only [sq]
  calc
    _ = ((∏ i, h i) * (∏ i, h i)) * (G.det * ∑ i, d i) := by
      rw [fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      ring
    _ = _ := by
      rw [prodh,H,Fin.prod_univ_succ d]
      ring

end MathResearch

namespace MathResearch

private theorem trace121 {V : Type*} [Fintype V] [DecidableEq V]
    (S U : Matrix V V ℝ) (l : V → ℝ)
    (ort : U * U.transpose = 1)
    (col : S * U = U * Matrix.diagonal l) (r : ℕ) :
    (S ^ r).trace = ∑ i, l i ^ r := by
  classical
  have rev : U.transpose * U = 1 := by
    first
    | exact Matrix.mul_eq_one_comm.mp ort
    | exact mul_eq_one_comm.mp ort
    | exact?
  have powcol (k : ℕ) :
      S ^ k * U = U * Matrix.diagonal (fun i => l i ^ k) := by
    induction k with
    | zero =>
      simp [Matrix.diagonal_one]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, col, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      congr 2 <;> funext i <;> simp [pow_succ]
  let D := Matrix.diagonal (fun i => l i ^ r)
  have recov : S ^ r = U * D * U.transpose := by
    change S ^ r = U * Matrix.diagonal _ * U.transpose
    rw [← powcol, Matrix.mul_assoc, ort, Matrix.mul_one]
  calc
    _ = (U * D * U.transpose).trace := congrArg Matrix.trace recov
    _ = (U.transpose * (U * D)).trace := Matrix.trace_mul_comm _ _
    _ = D.trace := by rw [← Matrix.mul_assoc, rev, Matrix.one_mul]
    _ = _ := by simp [D, Matrix.trace, Matrix.diagonal_apply]

theorem s121 {n : ℕ}
    (A U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (d lam : Fin (n+1) → ℝ)
    (sym : ∀ i j, A i j = A j i)
    (pos : ∀ i, 0 < d i) (rows : ∀ i, ∑ j, A i j = d i)
    (orth : U * U.transpose = 1)
    (eig : ∀ i k, ∑ j,
      (A i j / (Real.sqrt (d i) * Real.sqrt (d j))) * U j k =
        lam k * U i k) :
    let S : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
      A i j / (Real.sqrt (d i) * Real.sqrt (d j))
    let L : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      (if i = j then d i.succ else 0) - A i.succ j.succ
    ∃ p : Equiv.Perm (Fin (n+1)),
      L.det * (∑ i, d i) =
        (∏ i, d i) * ∏ a : Fin n, (1 - lam (p a.succ)) ∧
      ∀ r : ℕ, (∑ a : Fin n, lam (p a.succ) ^ r) =
        (S ^ r).trace - 1 := by
  classical
  intro S L
  obtain ⟨p, h0, hd⟩ := s120 A U d lam sym pos rows orth eig
  refine ⟨p, hd, ?_⟩
  intro r
  have col : S * U = U * Matrix.diagonal lam := by
    ext i k
    rw [Matrix.mul_diagonal]
    exact (eig i k).trans (mul_comm _ _)
  have ht := trace121 S U lam orth col r
  have hp := Equiv.sum_comp p (fun k => lam k ^ r)
  rw [Fin.sum_univ_succ] at hp
  simp only [h0, one_pow] at hp
  linarith only [hp, ht]

end MathResearch

namespace MathResearch

theorem s123 {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (d : V → ℝ)
    (sym : ∀ i j, A i j = A j i)
    (nonneg : ∀ i j, 0 ≤ A i j)
    (mult : ∀ i j, A i j ≤ A i j ^ 2)
    (deg : ∀ i, 3 ≤ d i) (rows : ∀ i, ∑ j, A i j = d i) :
    let S : Matrix V V ℝ := fun i j =>
      A i j / (Real.sqrt (d i) * Real.sqrt (d j))
    6 * (Fintype.card V : ℝ) - (∑ i, d i) ≤ 9 * (S ^ 2).trace := by
  classical
  intro S
  have hp (i : V) : 0 < d i := lt_of_lt_of_le (by norm_num) (deg i)
  have hn (i : V) := (hp i).ne'
  have cols (j : V) : ∑ i, A i j = d j := by
    calc
      _ = ∑ i, A j i := Finset.sum_congr rfl fun i _ => sym i j
      _ = _ := rows j
  have entry (i j : V) :
      S i j * S j i = A i j ^ 2 / (d i * d j) := by
    change A i j / _ * (A j i / _) = _
    rw [sym j i, div_mul_div_comm]
    congr 1
    · ring
    · calc
        _ = (Real.sqrt (d i))^2 * (Real.sqrt (d j))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hp i).le, Real.sq_sqrt (hp j).le]
  have point (i j : V) :
      3 * A i j / d i + 3 * A i j / d j - A i j ≤
        9 * (S i j * S j i) := by
    rw [entry, ← mul_div_assoc]
    apply (le_div_iff₀ (mul_pos (hp i) (hp j))).2
    have h := mul_nonneg (nonneg i j)
      (mul_nonneg (sub_nonneg.mpr (deg i)) (sub_nonneg.mpr (deg j)))
    have e : (3 * A i j / d i + 3 * A i j / d j - A i j) *
        (d i * d j) =
        3 * A i j * d j + 3 * A i j * d i - A i j * d i * d j := by
      field_simp [hn i, hn j] <;> ring
    rw [e]
    nlinarith only [h, mult i j]
  have r (i : V) : (∑ j, 3 * A i j / d i) = 3 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, rows, mul_div_cancel_right₀ _ (hn i)]
  have c (j : V) : (∑ i, 3 * A i j / d j) = 3 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, cols, mul_div_cancel_right₀ _ (hn j)]
  have colsum : (∑ i, ∑ j, 3 * A i j / d j) = ∑ _j : V, (3 : ℝ) := by
    rw [Finset.sum_comm]
    simp only [c]
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => point i j))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, r, rows,
    colsum, ← Finset.mul_sum] at bound
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  linarith only [bound]

end MathResearch

namespace MathResearch

private theorem interval130 {V : Type*} [Fintype V] [DecidableEq V]
    (A U : Matrix V V ℝ) (d lam : V → ℝ)
    (nn : ∀ i j, 0 ≤ A i j)
    (pos : ∀ i, 0 < d i) (rows : ∀ i, ∑ j, A i j = d i)
    (orth : U * U.transpose = 1)
    (eig : ∀ i k, ∑ j,
      (A i j / (Real.sqrt (d i) * Real.sqrt (d j))) * U j k =
        lam k * U i k) (k : V) : -1 ≤ lam k ∧ lam k ≤ 1 := by
  classical
  let h := fun i => Real.sqrt (d i)
  let z := fun i => U i k / h i
  have hn (i) : h i ≠ 0 := (Real.sqrt_pos.mpr (pos i)).ne'
  have rev : U.transpose * U = 1 := by
    first
    | exact Matrix.mul_eq_one_comm.mp orth
    | exact mul_eq_one_comm.mp orth
    | exact?
  have col := congrArg (fun M : Matrix V V ℝ => M k k) rev
  have unit : (∑ i, U i k * U i k) = 1 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using col
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ
    (fun i => |z i|) ⟨k, Finset.mem_univ k⟩
  have bound (i) : |z i| ≤ |z v| := hv i (Finset.mem_univ i)
  have nz : 0 < |z v| := by
    by_contra! he
    have zero (i) : U i k = 0 := by
      have hz : z i = 0 := abs_eq_zero.mp
        (le_antisymm ((bound i).trans he) (abs_nonneg _))
      exact (div_eq_zero_iff.mp hz).resolve_right (hn i)
    simp [zero] at unit
  have av : (∑ j, A v j * z j) = d v * (lam k * z v) := by
    calc
      _ = h v * ∑ j, (A v j / (h v * h j)) * U j k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [z]
        field_simp [hn v, hn j] <;> ring
      _ = h v * (lam k * U v k) := by
        rw [show (∑ j, (A v j / (h v * h j)) * U j k) =
          lam k * U v k from eig v k]
      _ = d v * (lam k * z v) := by
        have sq : h v * h v = d v := Real.mul_self_sqrt (pos v).le
        change _ = d v * (lam k * (U v k / h v))
        rw [← sq]
        field_simp [hn v] <;> ring
  have lo := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (abs_le.mp (bound j)).1 (nn v j))
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (abs_le.mp (bound j)).2 (nn v j))
  rw [← Finset.sum_mul, rows, av] at lo hi
  have ha : |lam k * z v| ≤ |z v| := abs_le.mpr
    ⟨(mul_le_mul_iff_right₀ (pos v)).mp lo,
     (mul_le_mul_iff_right₀ (pos v)).mp hi⟩
  rw [abs_mul] at ha
  exact abs_le.mp ((mul_le_mul_iff_left₀ nz).mp (show
    |lam k| * |z v| ≤ 1 * |z v| by simpa using ha))

theorem s130 {n : ℕ}
    (A U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (d lam : Fin (n+1) → ℝ)
    (sym : ∀ i j, A i j = A j i) (loopless : ∀ i, A i i = 0)
    (nn : ∀ i j, 0 ≤ A i j) (mult : ∀ i j, A i j ≤ A i j ^ 2)
    (deg : ∀ i, 3 ≤ d i) (rows : ∀ i, ∑ j, A i j = d i)
    (orth : U * U.transpose = 1)
    (eig : ∀ i k, ∑ j,
      (A i j / (Real.sqrt (d i) * Real.sqrt (d j))) * U j k =
        lam k * U i k) :
    let L : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      (if i = j then d i.succ else 0) - A i.succ j.succ
    let S : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
      A i j / (Real.sqrt (d i) * Real.sqrt (d j))
    ∃ x : Fin n → ℝ,
      L.det * (∑ i, d i) = (∏ i, d i) * ∏ a, (1 - x a) ∧
      (∀ a, -1 ≤ x a ∧ x a ≤ 1) ∧
      (∑ a, x a) = -1 ∧
      (6 * ((n : ℝ)+1) - (∑ i, d i))/9 - 1 ≤ ∑ a, x a^2 ∧
      -1 ≤ ∑ a, x a^3 ∧
      (∑ a, x a^3) = (∑ i, ∑ j, ∑ k, S i k * S k j * S j i) - 1 := by
  classical
  intro L S
  have pos (i) : 0 < d i := lt_of_lt_of_le (by norm_num) (deg i)
  obtain ⟨p, hd, hm⟩ := s121 A U d lam sym pos rows orth eig
  have ht3 : (S^3).trace = ∑ i, ∑ j, ∑ k, S i k * S k j * S j i := by
    rw [show S^3 = (S*S)*S by noncomm_ring]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  have m3 := hm 3
  change (∑ a : Fin n, lam (p a.succ)^3) = (S^3).trace - 1 at m3
  rw [ht3] at m3
  refine ⟨fun a => lam (p a.succ), hd, fun a =>
    interval130 A U d lam nn pos rows orth eig _, ?_, ?_, ?_, m3⟩
  · have ht : S.trace = 0 := by
      simp [Matrix.trace, Matrix.diag, S, loopless]
    have h := hm 1
    change (∑ a : Fin n, lam (p a.succ)^1) = (S^1).trace - 1 at h
    simpa [ht] using h
  · have hb := s123 A d sym nn mult deg rows
    change 6 * (Fintype.card (Fin (n+1)) : ℝ) - _ ≤ 9 * (S^2).trace at hb
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hb
    have h := hm 2
    change (∑ a : Fin n, lam (p a.succ)^2) = (S^2).trace - 1 at h
    linarith
  · have hs (i j) : 0 ≤ S i j := div_nonneg (nn i j)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h : 0 ≤ ∑ i, ∑ j, ∑ k, S i k * S k j * S j i :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => mul_nonneg
          (mul_nonneg (hs i k) (hs k j)) (hs j i)
    linarith only [m3, h]

end MathResearch

namespace MathResearch

private theorem transfer140 (x y a b : Fin 5 → ℚ)
    (hl : ∀ i, (∑ j ∈ Finset.univ.erase i, (x i - y j)) = a i)
    (hr : ∀ i, (∑ j ∈ Finset.univ.erase i, (y i - x j)) = b i) :
    ∀ i, 60*x i = 12*(∑ j, y j) - (∑ j, a j) + 16*a i - 4*b i ∧
         60*y i = 12*(∑ j, y j) + 4*(∑ j, a j) + 16*b i - 4*a i := by
  classical
  have reduce (u v : Fin 5 → ℚ) (i : Fin 5) :
      (∑ j ∈ Finset.univ.erase i, (u i - v j)) =
        4*u i + v i - ∑ j, v j := by
    have hv := Finset.sum_erase_add (Finset.univ : Finset (Fin 5))
      v (Finset.mem_univ i)
    have hc : (Finset.univ.erase i : Finset (Fin 5)).card = 4 := by simp
    rw [Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat]
    linarith only [hv]
  have l (i) := (reduce x y i).symm.trans (hl i)
  have r (i) := (reduce y x i).symm.trans (hr i)
  have mass := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 5)))
    rfl (fun i _ => l i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at mass
  intro i
  constructor <;> linarith only [l i, r i, mass]

theorem s140 (x y : Fin 5 → ℚ) (s t : Fin 5) (across : Bool)
    (distinct : across = false → s ≠ t)
    (leftK : ∀ i, (∑ j ∈ Finset.univ.erase i, (x i - y j)) =
      (if i = s then 1 else 0) -
        (if across = false ∧ i = t then 1 else 0))
    (rightK : ∀ i, (∑ j ∈ Finset.univ.erase i, (y i - x j)) =
      -(if across = true ∧ i = t then 1 else 0)) :
    x s - (if across = true then y t else x t) =
      if across = false then 8/15 else if s = t then 7/12 else 9/20 := by
  classical
  have h := transfer140 x y _ _ leftK rightK
  have hs := (h s).1
  cases across with
  | false =>
    have ht := (h t).1
    have ne := distinct rfl
    simp [ne, Ne.symm ne, Finset.sum_sub_distrib] at hs ht ⊢
    linarith only [hs, ht]
  | true =>
    have ht := (h t).2
    by_cases eq : s = t
    · subst t
      simp at hs ht ⊢
      linarith only [hs, ht]
    · simp [eq, Ne.symm eq] at hs ht ⊢
      linarith only [hs, ht]

end MathResearch

namespace MathResearch

private def dip144 {V : Type*} [DecidableEq V] (a b i : V) : ℚ :=
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

private def cur144 {V E : Type*} [DecidableEq V] [Fintype E]
    (p : E → V × V) (v : V → ℚ) (i : V) : ℚ :=
  ∑ e, dip144 (p e).1 (p e).2 i * (v (p e).1 - v (p e).2)

private theorem pair144 {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℚ) (a b : V) :
    (∑ i, f i * dip144 a b i) = f a - f b := by
  classical
  simp [dip144, mul_sub, mul_ite, Finset.sum_sub_distrib]

private theorem green144 {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (p : E → V × V) (f g : V → ℚ) :
    (∑ i, f i * cur144 p g i) = ∑ i, g i * cur144 p f i := by
  classical
  have expand (x y : V → ℚ) :
      (∑ i, x i * cur144 p y i) =
        ∑ e, (x (p e).1 - x (p e).2) * (y (p e).1 - y (p e).2) := by
    simp only [cur144, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, pair144]
  rw [expand, expand]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem s144 {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (p : E → V × V) (e : E) (s t : V) (u v w : V → ℚ)
    (hu : ∀ i, cur144 p u i = dip144 (p e).1 (p e).2 i)
    (hv : ∀ i, cur144 p v i = dip144 s t i)
    (hw : ∀ i, (∑ j ∈ Finset.univ.erase e,
      dip144 (p j).1 (p j).2 i * (w (p j).1 - w (p j).2)) = dip144 s t i)
    (D A B C : ℤ)
    (ha : (D : ℚ) * (v s - v t) = A)
    (hb : (D : ℚ) * (u (p e).1 - u (p e).2) = B)
    (hc : (D : ℚ) * (v (p e).1 - v (p e).2) = C) :
    (D : ℚ) * (D - (B : ℚ)) * (w s - w t) =
      ((A * (D - B) + C^2 : ℤ) : ℚ) := by
  classical
  have full (i : V) : cur144 p w i = dip144 s t i +
      dip144 (p e).1 (p e).2 i * (w (p e).1 - w (p e).2) := by
    rw [← hw i]
    exact (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ e)).symm
  have test (x : V → ℚ) :
      (∑ i, w i * cur144 p x i) = x s - x t +
        (x (p e).1 - x (p e).2) * (w (p e).1 - w (p e).2) := by
    rw [green144]
    simp only [full, mul_add, ← mul_assoc, Finset.sum_add_distrib,
      ← Finset.sum_mul, pair144]
  have h := test v
  have k := test u
  have m := green144 p v u
  simp only [hv, hu, pair144] at h k m
  push_cast
  rw [← ha, ← hb, ← hc, m]
  rw [m] at h
  linear_combination
    (D : ℚ)^2 * (1 - (u (p e).1 - u (p e).2)) * h +
    (D : ℚ)^2 * (u s - u t) * k

end MathResearch

namespace MathResearch

private theorem cost151 (k : ℕ) :
    3 + (k : ℝ) ≤ 3 * (4/3 : ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    linarith

private theorem degrees151 {v : ℕ} (d : Fin v → ℕ) (h : ∀ i, 3 ≤ d i) :
    (∏ i, (d i : ℝ)) ≤ 3^v * (4/3 : ℝ)^((∑ i, d i) - 3*v) := by
  classical
  let k := fun i => d i - 3
  have e (i) : d i = 3 + k i := by
    dsimp [k]
    have := h i
    omega
  have mass : (∑ i, d i) = 3*v + ∑ i, k i := by
    calc
      _ = ∑ i, (3 + k i) := Finset.sum_congr rfl fun i _ => e i
      _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]
  rw [mass, Nat.add_sub_cancel_left]
  calc
    _ ≤ ∏ i, (3*(4/3:ℝ)^(k i)) := by
      apply Finset.prod_le_prod
      · intros; positivity
      · intro i _
        calc
          (d i : ℝ) = 3 + (k i : ℝ) := by exact_mod_cast e i
          _ ≤ _ := cost151 (k i)
    _ = _ := by rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]; simp

private theorem scalar151 (x : ℝ) (lo : -1 ≤ x) (hi : x < 1) :
    Real.log (1-x) ≤ 1/128 - x - 9/16*x^2 - x^3/3 := by
  let f := fun z : ℝ => -z-z^2/2-z^3/3-z^4/8-Real.log (1-z)
  have hd (u : ℝ) (hu : u < 1) :
      HasDerivAt f (u^3*(1+u)/(2*(1-u))) u := by
    have hn : 1-u ≠ 0 := by linarith
    have h := hasDerivAt_id u
    have lg := ((hasDerivAt_const u (1:ℝ)).sub h).log hn
    have h2 := h.neg.sub ((h.pow 2).div_const 2)
    have h3 := h2.sub ((h.pow 3).div_const 3)
    have h4 := h3.sub ((h.pow 4).div_const 8)
    have raw := h4.sub lg
    change HasDerivAt f
      (-1-(2*u^(2-1)*1)/2-(3*u^(3-1)*1)/3-(4*u^(4-1)*1)/8-
        (0-1)/(1-u)) u at raw
    rw [show u^3*(1+u)/(2*(1-u)) =
        -1-(2*u^(2-1)*1)/2-(3*u^(3-1)*1)/3-(4*u^(4-1)*1)/8-
        (0-1)/(1-u) by norm_num <;> field_simp [hn] <;> ring]
    exact raw
  have min0 : f 0 ≤ f x := by
    by_cases hx : 0 ≤ x
    · have hm : MonotoneOn f (Set.Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · intro u hu
          exact (hd u (hu.2.trans_lt hi)).continuousAt.continuousWithinAt
        · intro u hu
          have m : u ∈ Set.Icc 0 x := interior_subset hu
          exact (hd u (m.2.trans_lt hi)).differentiableAt.differentiableWithinAt
        · intro u hu
          have m : u ∈ Set.Icc 0 x := interior_subset hu
          rw [(hd u (m.2.trans_lt hi)).deriv]
          exact div_nonneg (mul_nonneg (pow_nonneg m.1 _) (by linarith [m.1]))
            (by linarith [m.2])
      exact hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
    · have hx' := le_of_not_ge hx
      have hm : AntitoneOn f (Set.Icc x 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · intro u hu
          exact (hd u (by linarith [hu.2])).continuousAt.continuousWithinAt
        · intro u hu
          have m : u ∈ Set.Icc x 0 := interior_subset hu
          exact (hd u (by linarith [m.2])).differentiableAt.differentiableWithinAt
        · intro u hu
          have m : u ∈ Set.Icc x 0 := interior_subset hu
          rw [(hd u (by linarith [m.2])).deriv]
          have hc : u^3 ≤ 0 := by
            rw [pow_succ]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) m.2
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hc (by linarith [m.1]))
            (by linarith [m.2])
      exact hm ⟨le_rfl,hx'⟩ ⟨hx',le_rfl⟩ hx'
  norm_num [f] at min0
  nlinarith only [min0, sq_nonneg (x^2-1/4)]

private theorem product151 {n : ℕ} (x : Fin n → ℝ) (M : ℝ)
    (b : ∀ i, -1 ≤ x i ∧ x i ≤ 1) (s : (∑ i, x i) = -1)
    (q : M ≤ ∑ i, x i^2) (c : -1 ≤ ∑ i, x i^3) :
    (∏ i, (1-x i)) * (1 + 9/16*M - 4/3 - (n:ℝ)/128) ≤ 1 := by
  classical
  by_cases hz : ∃ i, x i = 1
  · obtain ⟨i,hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi] : 1-x i = 0)]
    norm_num
  have lt1 (i) := lt_of_le_of_ne (b i).2 (fun h => hz ⟨i,h⟩)
  have hp := Finset.prod_pos (s := Finset.univ) (fun i _ => sub_pos.mpr (lt1 i))
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => scalar151 (x i) (b i).1 (lt1 i))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, s] at hs
  have he := Real.add_one_le_exp (-Real.log (∏ i, (1-x i)))
  rw [Real.exp_neg, Real.exp_log hp, Real.log_prod (fun i _ => (sub_pos.mpr (lt1 i)).ne')] at he
  rw [mul_comm, ← le_div_iff₀ hp, one_div]
  linarith only [hs, he, q, c]

theorem s151 {n : ℕ} (d : Fin (n+1) → ℕ)
    (A U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (lam : Fin (n+1) → ℝ)
    (sym : ∀ i j, A i j = A j i) (loops : ∀ i, A i i = 0)
    (nn : ∀ i j, 0 ≤ A i j) (mult : ∀ i j, A i j ≤ A i j ^ 2)
    (deg : ∀ i, 3 ≤ d i) (rows : ∀ i, ∑ j, A i j = (d i : ℝ))
    (orth : U * U.transpose = 1)
    (eig : ∀ i k, ∑ j, (A i j / (Real.sqrt (d i) * Real.sqrt (d j))) *
      U j k = lam k * U i k)
    (cases' : (n = 11 ∧ ∑ i, d i = 38) ∨ (n = 12 ∧ ∑ i, d i = 40)) :
    let L : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      (if i = j then (d i.succ : ℝ) else 0) - A i.succ j.succ
    L.det < if n = 11 then 22233 else 39918 := by
  classical
  intro L
  obtain ⟨x,hd,b,s,q,c,_⟩ := s130 A U (fun i => (d i : ℝ)) lam
    sym loops nn mult (fun i => by exact_mod_cast deg i) rows orth eig
  change L.det * (∑ i, (d i : ℝ)) = _ at hd
  have p := product151 x _ b s q c
  have g := degrees151 d deg
  have non : 0 ≤ ∏ i, (1-x i) :=
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr (b i).2
  have G := mul_le_mul_of_nonneg_right g non
  rw [← hd] at G
  rcases cases' with ⟨hn,hm⟩ | ⟨hn,hm⟩ <;> subst n
  all_goals
    rw [← Nat.cast_sum, hm] at p
    rw [← Nat.cast_sum, hm] at G
    norm_num at p G ⊢
    linarith only [p,G]

end MathResearch

namespace MathResearch

theorem s153 (A U : Matrix (Fin 10) (Fin 10) ℝ) (lam : Fin 10 → ℝ)
    (sym : ∀ i j, A i j = A j i) (loops : ∀ i, A i i = 0)
    (nn : ∀ i j, 0 ≤ A i j) (mult : ∀ i j, A i j ≤ A i j ^ 2)
    (rows : ∀ i, ∑ j, A i j = 4)
    (walks : 30 ≤ ∑ i, ∑ j, ∑ k, A i k * A k j * A j i)
    (orth : U * U.transpose = 1)
    (eig : ∀ i k, ∑ j, (A i j / 4) * U j k = lam k * U i k) :
    let L : Matrix (Fin 9) (Fin 9) ℝ := fun i j =>
      (if i = j then 4 else 0) - A i.succ j.succ
    L.det < 39918 := by
  classical
  intro L
  let d : Fin 10 → ℝ := fun _ => 4
  let S : Matrix (Fin 10) (Fin 10) ℝ := fun i j => A i j / 4
  have pos (i) : 0 < d i := by norm_num [d]
  have den (i j : Fin 10) : Real.sqrt (d i) * Real.sqrt (d j) = 4 := by
    norm_num [d]
  have ev (i k) : ∑ j, (A i j / (Real.sqrt (d i) * Real.sqrt (d j))) *
      U j k = lam k * U i k := by
    simpa only [den] using eig i k
  obtain ⟨p, hd, hm⟩ := s121 (n := 9) A U d lam sym pos rows orth ev
  let x : Fin 9 → ℝ := fun i => lam (p i.succ)
  let P := ∏ i, (1 - x i)
  change L.det * (∑ i, d i) = (∏ i, d i) * P at hd
  norm_num [d] at hd
  have moment (k : ℕ) : (∑ i, x i ^ k) = (S^k).trace - 1 := by
    simpa only [x, S, den] using hm k
  have one := moment 1
  rw [pow_one S] at one
  simp [Matrix.trace, Matrix.diag, S, loops] at one
  have two := moment 2
  have three := moment 3
  have tr2 : 40 / (16:ℝ) ≤ (S^2).trace := by
    have ent (i j) : A i j / 16 ≤ S i j * S j i := by
      dsimp [S]
      rw [sym j i]
      nlinarith only [mult i j]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => ent i j
    norm_num [← Finset.sum_div, rows] at h
    rw [pow_two]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    linarith only [h]
  have tr3 : 30 / (64:ℝ) ≤ (S^3).trace := by
    rw [show S^3 = (S*S)*S by noncomm_ring]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    have ent (i k j) : S i k * S k j * S j i =
        (A i k * A k j * A j i)/64 := by dsimp [S]; ring
    simp only [ent, ← Finset.sum_div]
    linarith only [walks]
  have b (i : Fin 9) : -1 ≤ x i ∧ x i ≤ 1 :=
    interval130 A U d lam nn pos rows orth ev _
  by_cases hz : ∃ i, x i = 1
  · obtain ⟨i,hi⟩ := hz
    have z : P = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    linarith only [hd,z]
  have lt1 (i) := lt_of_le_of_ne (b i).2 (fun h => hz ⟨i,h⟩)
  have hp : 0 < P := Finset.prod_pos fun i _ => sub_pos.mpr (lt1 i)
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => scalar151 (x i) (b i).1 (lt1 i))
  have logP : Real.log P ≤ 155/384 := by
    dsimp only [P]
    rw [Real.log_prod (fun i _ => (sub_pos.mpr (lt1 i)).ne')]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div] at hs
    linarith only [hs, one, two, three, tr2, tr3]
  let u := -Real.log P / 16
  have lo : (9747/10000:ℝ) ≤ Real.exp u := by
    have h := Real.add_one_le_exp u
    dsimp [u] at h ⊢
    linarith only [logP,h]
  have powlo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9747/10000) lo 16
  have ex : Real.exp u ^ 16 = P⁻¹ := by
    rw [← Real.exp_nat_mul]
    norm_num [u, show (16:ℝ)*(-Real.log P/16) = -Real.log P by ring,
      Real.exp_neg, Real.exp_log hp]
  rw [ex, ← one_div, le_div_iff₀ hp] at powlo
  norm_num at powlo
  linarith only [hd, powlo]

end MathResearch

namespace MathResearch

private theorem missing155 (S : Finset (Fin 5)) (h : S.card = 4) :
    ∃ a, ∀ j, j ∉ S ↔ j = a := by
  classical
  have hc : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    simp [h]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  refine ⟨a, fun j => ?_⟩
  have hh := congrArg (fun T : Finset (Fin 5) => j ∈ T) ha
  simpa using Iff.of_eq hh

theorem s155 (N : Fin 5 → Finset (Fin 5))
    (rows : ∀ i, (N i).card = 4)
    (cols : ∀ j, (Finset.univ.filter (fun i => j ∈ N i)).card = 4)
    (x y : Fin 5 → ℚ) (s t : Fin 5) (across : Bool)
    (distinct : across = false → s ≠ t)
    (leftK : ∀ i, (∑ j, if j ∈ N i then x i - y j else 0) =
      (if i = s then 1 else 0) - (if across = false ∧ i = t then 1 else 0))
    (rightK : ∀ j, (∑ i, if j ∈ N i then y j - x i else 0) =
      -(if across = true ∧ j = t then 1 else 0)) :
    let r := x s - (if across = true then y t else x t)
    r = 8/15 ∨ r = 7/12 ∨ r = 9/20 := by
  classical
  choose f hf using fun i => missing155 (N i) (rows i)
  have inj : Function.Injective f := by
    intro i k he
    obtain ⟨a, ha⟩ := missing155 _ (cols (f i))
    have hi := (hf i (f i)).2 rfl
    have hk := (hf k (f i)).2 he
    have I := (ha i).1 (by simpa using hi)
    have K := (ha k).1 (by simpa using hk)
    exact I.trans K.symm
  let p : Equiv.Perm (Fin 5) :=
    Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  have edge (i j : Fin 5) : p j ∈ N i ↔ j ≠ i := by
    have hh : p j ∉ N i ↔ p j = p i := hf i (p j)
    simpa using not_congr hh
  have erase (i : Fin 5) (z : Fin 5 → ℚ) :
      (∑ j ∈ Finset.univ.erase i, z j) =
        ∑ j, if j ≠ i then z j else 0 := by
    have he : Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) := by
      ext j
      simp
    rw [he, Finset.sum_filter]
  let u := if across = true then p.symm t else t
  have du : across = false → s ≠ u := by
    intro h
    simpa [u,h] using distinct h
  have hl (i : Fin 5) : (∑ j ∈ Finset.univ.erase i, (x i - y (p j))) =
      (if i = s then 1 else 0) - (if across = false ∧ i = u then 1 else 0) := by
    have h : (∑ j, if p j ∈ N i then x i - y (p j) else 0) =
        ∑ j, if j ∈ N i then x i - y j else 0 :=
      Equiv.sum_comp p (fun j => if j ∈ N i then x i - y j else 0)
    rw [erase]
    simp only [edge] at h
    rw [h, leftK]
    cases across <;> simp [u]
  have hr (i : Fin 5) : (∑ j ∈ Finset.univ.erase i, (y (p i) - x j)) =
      -(if across = true ∧ i = u then 1 else 0) := by
    have h := rightK (p i)
    simp only [edge] at h
    rw [erase]
    have eqt : p i = t ↔ i = p.symm t := by
      constructor
      · intro e
        simpa using congrArg p.symm e
      · rintro rfl
        simp
    simpa only [ne_comm, eqt] using
      (show (∑ j, if i ≠ j then y (p i) - x j else 0) =
          -(if across = true ∧ i = u then 1 else 0) by
        cases across <;> simpa [u, eqt] using h)
  have H := s140 x (fun j => y (p j)) s u across du hl hr
  dsimp only
  cases across with
  | false =>
    left
    simpa [u] using H
  | true =>
    by_cases e : s = p.symm t
    · right; left
      simpa [u,e] using H
    · right; right
      simpa [u,e] using H

end MathResearch

namespace MathResearch

-- Vertices i and i+5 belong to the same pair (for i < 5).
private def near157 (i j : Fin 10) : Prop :=
  (i.val + 1) % 5 = j.val % 5 ∨ (j.val + 1) % 5 = i.val % 5

private instance (i j : Fin 10) : Decidable (near157 i j) := by
  unfold near157
  infer_instance

private def L157 (i j : Fin 10) : ℤ :=
  if i = j then 4 else if near157 i j then -1 else 0

private def G157 (i j : Fin 10) : ℤ :=
  if i = j then 9 else if i.val % 5 = j.val % 5 then -1
  else if near157 i j then 0 else -2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem cert157 : ∀ u v : Fin 10,
    (∑ j, G157 u j * L157 j v) = (if u = v then 40 else 0) - 4 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  decide +kernel

theorem s157 (s t : Fin 10) (hne : s ≠ t) (x : Fin 10 → ℚ)
    (K : ∀ i, (∑ j, (L157 i j : ℚ) * x j) =
      (if i = s then 1 else 0) - (if i = t then 1 else 0)) :
    x s - x t = 1/2 ∨ x s - x t = 9/20 ∨ x s - x t = 11/20 := by
  classical
  have cert (u v : Fin 10) :
      (∑ j, (G157 u j : ℚ) * (L157 j v : ℚ)) =
        (if u = v then 40 else 0) - 4 := by
    have h := cert157 u v
    by_cases e : u = v <;> simp only [e, if_true, if_false] at h ⊢ <;>
      exact_mod_cast h
  have row (u : Fin 10) :
      (G157 u s : ℚ) - G157 u t = 40 * x u - ∑ j, 4 * x j := by
    calc
      _ = ∑ i, (G157 u i : ℚ) * ((if i = s then 1 else 0) -
            (if i = t then 1 else 0)) := by
              simp [mul_sub, mul_ite, Finset.sum_sub_distrib]
      _ = ∑ i, ∑ j, ((G157 u i : ℚ) * L157 i j) * x j := by
              simp only [← K, Finset.mul_sum, mul_assoc]
      _ = ∑ j, ((if u = j then 40 else 0) - 4) * x j := by
              rw [Finset.sum_comm]
              simp only [← Finset.sum_mul, cert]
      _ = _ := by simp [sub_mul, ite_mul, Finset.sum_sub_distrib]
  have h : 40 * (x s - x t) =
      (G157 s s : ℚ) - G157 s t - ((G157 t s : ℚ) - G157 t t) := by
    linarith only [row s, row t]
  by_cases twin : s.val % 5 = t.val % 5
  · left
    norm_num [G157, hne, Ne.symm hne, twin] at h
    linarith
  · have rev : near157 t s ↔ near157 s t := Or.comm
    by_cases edge : near157 s t
    · right; left
      norm_num [G157, hne, Ne.symm hne, twin, Ne.symm twin, rev, edge] at h
      linarith
    · right; right
      norm_num [G157, hne, Ne.symm hne, twin, Ne.symm twin, rev, edge] at h
      linarith
end MathResearch

namespace MathResearch

theorem s159 (A U : Matrix (Fin 10) (Fin 10) ℝ) (lam : Fin 10 → ℝ)
    (sym : ∀ i j, A i j = A j i) (loops : ∀ i, A i i = 0)
    (nn : ∀ i j, 0 ≤ A i j) (mult : ∀ i j, A i j ≤ A i j ^ 2)
    (rows : ∀ i, ∑ j, A i j = 4)
    (a b : Fin 10) (ab : a ≠ b) (dbl : 2 ≤ A a b)
    (orth : U * U.transpose = 1)
    (eig : ∀ i k, ∑ j, (A i j / 4) * U j k = lam k * U i k) :
    let L : Matrix (Fin 9) (Fin 9) ℝ := fun i j =>
      (if i = j then 4 else 0) - A i.succ j.succ
    L.det < 39918 := by
  classical
  intro L
  let d : Fin 10 → ℝ := fun _ => 4
  let S : Matrix (Fin 10) (Fin 10) ℝ := fun i j => A i j / 4
  have pos (i) : 0 < d i := by norm_num [d]
  have den (i j : Fin 10) : Real.sqrt (d i) * Real.sqrt (d j) = 4 := by
    norm_num [d]
  have ev (i k) : ∑ j, (A i j / (Real.sqrt (d i) * Real.sqrt (d j))) *
      U j k = lam k * U i k := by simpa only [den] using eig i k
  obtain ⟨p, hd, hm⟩ := s121 (n := 9) A U d lam sym pos rows orth ev
  let x : Fin 9 → ℝ := fun i => lam (p i.succ)
  let P := ∏ i, (1 - x i)
  change L.det * (∑ i, d i) = (∏ i, d i) * P at hd
  norm_num [d] at hd
  have moment (k : ℕ) : (∑ i, x i ^ k) = (S^k).trace - 1 := by
    simpa only [x, S, den] using hm k
  have one := moment 1
  rw [pow_one S] at one
  simp [Matrix.trace, Matrix.diag, S, loops] at one
  have two := moment 2
  have three := moment 3
  have bonus : A a b + 2 ≤ A a b ^ 2 := by
    nlinarith only [dbl, sq_nonneg (A a b - 2)]
  have ent (i j : Fin 10) :
      A i j + (if i = a then (if j = b then 2 else 0) else 0) +
        (if i = b then (if j = a then 2 else 0) else 0) ≤ A i j ^ 2 := by
    by_cases ia : i = a
    · subst i
      by_cases jb : j = b
      · simpa [jb, ab] using bonus
      · simpa [jb, ab] using mult a j
    · by_cases ib : i = b
      · subst i
        by_cases ja : j = a
        · subst j
          simpa [ia, sym b a] using bonus
        · simpa [ia, ja] using mult b j
      · simpa [ia, ib] using mult i j
  have mass := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => ent i j
  simp [Finset.sum_add_distrib, rows, Finset.sum_ite_irrel] at mass
  have tr2 : 44 / (16:ℝ) ≤ (S^2).trace := by
    have eqn (i j) : S i j * S j i = A i j ^ 2 / 16 := by
      dsimp [S]
      rw [sym j i]
      ring
    rw [pow_two]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, eqn, ← Finset.sum_div]
    linarith only [mass]
  have sn (i j : Fin 10) : 0 ≤ S i j := div_nonneg (nn i j) (by norm_num)
  have tr3 : 0 ≤ (S^3).trace := by
    rw [show S^3 = (S*S)*S by noncomm_ring]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (sn i k) (sn k j)) (sn j i)
  have bounds (i : Fin 9) : -1 ≤ x i ∧ x i ≤ 1 :=
    interval130 A U d lam nn pos rows orth ev _
  by_cases hz : ∃ i, x i = 1
  · obtain ⟨i,hi⟩ := hz
    have z : P = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    linarith only [hd,z]
  have lt1 (i) := lt_of_le_of_ne (bounds i).2 (fun h => hz ⟨i,h⟩)
  have hp : 0 < P := Finset.prod_pos fun i _ => sub_pos.mpr (lt1 i)
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => scalar151 (x i) (bounds i).1 (lt1 i))
  have logP : Real.log P ≤ 161/384 := by
    dsimp only [P]
    rw [Real.log_prod (fun i _ => (sub_pos.mpr (lt1 i)).ne')]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div] at hs
    linarith only [hs, one, two, three, tr2, tr3]
  let u := -Real.log P / 128
  have lo : (996724/1000000:ℝ) ≤ Real.exp u := by
    have h := Real.add_one_le_exp u
    dsimp [u] at h ⊢
    linarith only [logP,h]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 996724/1000000) lo 128
  have ex : Real.exp u ^ 128 = P⁻¹ := by
    rw [← Real.exp_nat_mul]
    norm_num [u, show (128:ℝ)*(-Real.log P/128) = -Real.log P by ring,
      Real.exp_neg, Real.exp_log hp]
  rw [ex, ← one_div, le_div_iff₀ hp] at hpow
  norm_num at hpow
  linarith only [hd, hpow]

end MathResearch

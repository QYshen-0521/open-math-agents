import RowSearch

namespace OMA.S_oeis_a340708.Canonical

variable {n : ℕ}

set_option maxSynthPendingDepth 64
set_option synthInstance.maxSize 4096

/-- Scan just the finite set of actual choices, including when their
ambient type is infinite. -/
def checkOn {α : Type} (S : Finset α) (p : α → Bool) : Bool :=
  @decide (∀ a ∈ S, p a = true)
    (Finset.decidableDforallFinset (s := S) (p := fun a _ => p a = true))

theorem checkOn_iff {α : Type} (S : Finset α) (p : α → Bool) :
    checkOn S p = true ↔ ∀ a ∈ S, p a = true := by simp [checkOn]

def suffix (d : Fin n → ℕ) (done : ℕ) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => done ≤ k.val), d k

theorem suffix_zero (d : Fin n → ℕ) : suffix d 0 = ∑ k, d k := by simp [suffix]
theorem suffix_end (d : Fin n → ℕ) : suffix d n = 0 := by
  have h (k : Fin n) : ¬ n ≤ k.val := not_le.mpr k.isLt
  simp [suffix,h]

theorem suffix_eq_Ici (d : Fin n → ℕ) (i : Fin n) : suffix d i.val = ∑ k ∈ Finset.Ici i, d k := by
  have he : Finset.univ.filter (fun k : Fin n => i.val ≤ k.val) = Finset.Ici i := by
    ext k; simp
  rw [suffix, he]

theorem suffix_succ (d : Fin n → ℕ) (i : Fin n) : suffix d i.val = d i + suffix d (i.val+1) := by
  have he : Finset.univ.filter (fun k : Fin n => i.val+1 ≤ k.val) = Finset.Ioi i := by
    ext k; simp
  rw [suffix_eq_Ici,Finset.Ici_eq_cons_Ioi,Finset.sum_cons,suffix,he]

/-- Enumerate exactly the interval and product guards in sequences().
The order of visiting choices does not affect a universal check. -/
def scanDegrees (test : (Fin n → ℕ) → Bool) :
    ℕ → ℕ → ℕ → ℕ → (Fin n → ℕ) → Bool
  | 0, _, rem, _, D => if rem = 0 then test D else true
  | fuel+1, done, rem, upper, D =>
    if hi : done < n then
      let i : Fin n := ⟨done,hi⟩
      checkOn (Finset.Icc 3 (min upper (rem - 3*(n-1-done)))) (fun z =>
        if rem ≤ z*(n-done) then scanDegrees test fuel (done+1) (rem-z) z (Function.update D i z) else true)
    else true

theorem scanDegrees_covers (d : Fin n → ℕ) (hs : Antitone d) (hm : ∀ i, 3 ≤ d i)
    (test : (Fin n → ℕ) → Bool) (fuel done upper : ℕ) (D : Fin n → ℕ)
    (hsize : done+fuel = n) (hp : ∀ i, i.val < done → D i = d i)
    (hupper : ∀ i, done ≤ i.val → d i ≤ upper)
    (hcheck : scanDegrees test fuel done (suffix d done) upper D = true) : test d = true := by
  induction fuel generalizing done upper D with
  | zero =>
    have he : done = n := by omega
    have hD : D = d := funext (fun i => hp i (he ▸ i.isLt))
    simpa [scanDegrees,he,suffix_end,hD] using hcheck
  | succ fuel ih =>
    have hi : done < n := by omega
    let i : Fin n := ⟨done,hi⟩
    have ⟨hlo,hhi⟩ := sequence_window hs hm i
    rw [← suffix_eq_Ici] at hlo hhi
    have hsuf : suffix d done = d i + suffix d (done+1) := suffix_succ d i
    have hstep : ∀ z ∈ Finset.Icc 3 (min upper (suffix d done - 3*(n-1-done))),
        suffix d done ≤ z*(n-done) →
        scanDegrees test fuel (done+1) (suffix d done-z) z (Function.update D i z) = true := by
      rw [scanDegrees,dif_pos hi,checkOn_iff] at hcheck
      intro z hz hguard
      simpa only [if_pos hguard] using hcheck z hz
    have hmemb : d i ∈ Finset.Icc 3 (min upper (suffix d done - 3*(n-1-done))) := by
      apply Finset.mem_Icc.mpr
      refine ⟨hm i, le_min (hupper i le_rfl) ?_⟩
      change d i + 3*(n-1-done) ≤ suffix d done at hlo
      omega
    have ht := hstep (d i) hmemb hhi
    rw [show suffix d done-d i = suffix d (done+1) from by omega] at ht
    apply ih (done+1) (d i) (Function.update D i (d i)) (by omega) _ _ ht
    · intro j hj
      by_cases he : j = i
      · subst j; simp
      · have hne : j.val ≠ done := fun hh => he (Fin.ext hh)
        simp [Function.update_of_ne he,hp _ (show j.val < done by omega)]
    · intro j hj
      exact hs (show i ≤ j by change done ≤ j.val; omega)

def scan (n m : ℕ) (test : Bits n → Bool) : Bool :=
  scanDegrees (fun d => scanRows d test n 0 (fun _ _ => false) d) n 0 (2*m) (n-1) (fun _ => 0)

theorem scan_covers {m : ℕ} {A : Bits n} (hs : ∀ a b, A a b = A b a) (hl : ∀ i, A i i = false)
    (hm : IsMaximal A) (hd : ∀ i, 3 ≤ degree A i) (hdegree : (∑ i, degree A i) = 2*m)
    (test : Bits n → Bool) (h : scan n m test = true) : test A = true := by
  apply scanRows_initial hs hl hm test
  apply scanDegrees_covers (degree A) hm.1 hd (fun d => scanRows d test n 0 (fun _ _ => false) d)
    n 0 (n-1) (fun _ => 0) (by omega)
  · simp
  · intro i _
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    have hb := pending_capacity hl (⟨0,hn⟩ : Fin n) i (Nat.zero_le _)
    simpa [pending_zero] using hb
  · simpa [scan,suffix_zero,hdegree] using h

end OMA.S_oeis_a340708.Canonical

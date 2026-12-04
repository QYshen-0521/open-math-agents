import GeneratorBounds
import PrefixPruning

namespace OMA.S_oeis_a340708.Canonical

set_option maxSynthPendingDepth 64

variable {n : ℕ}

def allowed (i : Fin n) (need : Fin n → ℕ) := (Finset.Ioi i).filter (fun j => 0 < need j)
def mandatory (i : Fin n) (need : Fin n → ℕ) :=
  (Finset.Ioi i).filter (fun j => n-1-i.val-1 < need j)

/-- Masks of the required cardinality contained in the allowed positions
and containing all mandatory positions. Choosing the optional part in the
C++ submask loop generates exactly this same family of masks. -/
def choices (i : Fin n) (need : Fin n → ℕ) : Finset (Finset (Fin n)) :=
  ((allowed i need).powersetCard (need i)).filter (fun M => mandatory i need ⊆ M)

def addMask (P : Bits n) (i : Fin n) (M : Finset (Fin n)) : Bits n :=
  fun a b => P a b || decide (a = i ∧ b ∈ M ∨ b = i ∧ a ∈ M)

def decNeed (need : Fin n → ℕ) (M : Finset (Fin n)) (j : Fin n) : ℕ :=
  if j ∈ M then need j-1 else need j

theorem addMask_prefix {A : Bits n} (hs : ∀ i j, A i j = A j i) (hl : ∀ i, A i i = false)
    (i : Fin n) : addMask (visibleBits A i.val) i (mask A i) = visibleBits A (i.val+1) := by
  funext a b
  by_cases ha : a < i
  · simp [addMask,visibleBits,ha,ha.le,ha.ne,not_lt.mpr ha.le]
  by_cases hb : b < i
  · simp [addMask,visibleBits,hb,hb.le,hb.ne,not_lt.mpr hb.le]
  by_cases hia : a = i <;> by_cases hib : b = i
  · subst a; subst b; simp [addMask,visibleBits,hl]
  · subst a
    have hib' : i < b := lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm hib)
    simp [addMask,visibleBits,hb,hib,hib']
  · subst b
    have hia' : i < a := lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm hia)
    simp [addMask,visibleBits,ha,hia,hia',hs i a]
  · have ha' : i < a := lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm hia)
    have hb' : i < b := lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm hib)
    simp [addMask,visibleBits,ha,hb,not_le.mpr ha',not_le.mpr hb',hia,hib]

theorem real_choice {A : Bits n} (hs : ∀ i j, A i j = A j i) (hl : ∀ i, A i i = false)
    (i : Fin n) (need : Fin n → ℕ) (hn : ∀ j, i ≤ j → need j = (pending A i.val j).card) :
    mask A i ∈ choices i need := by
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro j hj
      have hi := (mem_mask.mp hj).1
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_Ioi.mpr hi, (hn _ hi.le).symm ▸ mask_allowed hs hj⟩
    · rw [hn _ le_rfl,pending_self hl]
  · intro j hj
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hj
    have hlt := Finset.mem_Ioi.mp hi
    apply mask_mandatory hs hl hlt
    simpa [← hn _ hlt.le] using hr

theorem real_ordered {A : Bits n} (hm : IsMaximal A) (i : Fin n) :
    OrderedMask (degree A) (visibleBits A i.val) i (mask A i) := by
  intro p q hip hpq hd ht hq
  apply mem_mask.mpr
  apply And.intro hip
  apply ordered_neighbor hm hip hpq hd _ (mem_mask.mp hq).2
  intro a ha
  simpa [visibleBits,ha] using ht a ha

theorem real_decNeed {A : Bits n} (hs : ∀ i j, A i j = A j i) (i : Fin n) (need : Fin n → ℕ)
    (hn : ∀ j, i ≤ j → need j = (pending A i.val j).card) (j : Fin n) (hij : i < j) :
    decNeed need (mask A i) j = (pending A (i.val+1) j).card := by
  have h := pending_succ hs i j
  cases he : A i j <;> simp [decNeed, hij, he, hn j hij.le, h]

/-- The row search as a Boolean universal check. Entries of old degree
slots below the current row are immaterial. The possible masks, ordering
test, capacity test, and partial swap test coincide with the generator. -/
def scanRows (d : Fin n → ℕ) (test : Bits n → Bool) :
    ℕ → ℕ → Bits n → (Fin n → ℕ) → Bool
  | 0, _, P, _ => test P
  | fuel+1, done, P, need =>
    if hi : done < n then
      let i : Fin n := ⟨done,hi⟩
      if ∀ j, i ≤ j → need j ≤ n-1-i.val then
        decide (∀ M ∈ choices i need, OrderedMask d P i M → Passes d (addMask P i M) (done+1) →
          scanRows d test fuel (done+1) (addMask P i M) (decNeed need M) = true)
      else true
    else true

theorem scanRows_covers {A : Bits n} (hs : ∀ a b, A a b = A b a) (hl : ∀ i, A i i = false)
    (hm : IsMaximal A) (test : Bits n → Bool) (fuel done : ℕ) (hsize : done+fuel = n)
    (need : Fin n → ℕ) (hn : ∀ j, done ≤ j.val → need j = (pending A done j).card)
    (hcheck : scanRows (degree A) test fuel done (visibleBits A done) need = true) : test A = true := by
  induction fuel generalizing done need with
  | zero =>
    have he : done = n := by omega
    simpa [scanRows,he,prefix_complete] using hcheck
  | succ fuel ih =>
    have hlt : done < n := by omega
    let i : Fin n := ⟨done,hlt⟩
    have capacity : ∀ j, i ≤ j → need j ≤ n-1-i.val := by
      intro j hij
      rw [hn j hij]
      exact pending_capacity hl i j hij
    have hstep : ∀ M ∈ choices i need, OrderedMask (degree A) (visibleBits A done) i M →
        Passes (degree A) (addMask (visibleBits A done) i M) (done+1) →
        scanRows (degree A) test fuel (done+1) (addMask (visibleBits A done) i M) (decNeed need M) = true := by
      dsimp [i] at capacity
      simpa only [scanRows, dif_pos hlt, if_pos capacity, decide_eq_true_eq] using hcheck
    have hnext := hstep (mask A i) (real_choice hs hl i need hn) (real_ordered hm i)
      (by rw [show addMask (visibleBits A done) i (mask A i) = visibleBits A (done+1) from addMask_prefix hs hl i]
          exact passes_prefix hs hm _)
    rw [show addMask (visibleBits A done) i (mask A i) = visibleBits A (done+1) from addMask_prefix hs hl i] at hnext
    exact ih (done+1) (by omega) (decNeed need (mask A i)) (fun j hj => real_decNeed hs i need hn j hj) hnext

theorem scanRows_initial {A : Bits n} (hs : ∀ a b, A a b = A b a) (hl : ∀ i, A i i = false)
    (hm : IsMaximal A) (test : Bits n → Bool)
    (h : scanRows (degree A) test n 0 (fun _ _ => false) (degree A) = true) : test A = true :=
  scanRows_covers hs hl hm test n 0 (by omega) (degree A) (fun j _ => (pending_zero A j).symm)
    (by simpa [prefix_empty] using h)

end OMA.S_oeis_a340708.Canonical

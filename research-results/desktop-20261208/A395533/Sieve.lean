import Sigma
import SieveCore

/-! A block sieve for the balanced-factor formulation of A395533.
All ranges are half-open. Adjacent blocks overlap by twelve places when
checking the nonexistence of thirteen consecutive balanced numbers. -/
namespace SigmaSieve
open SigmaRuns



theorem mark_size (a c j : ℕ) (f : Array Bool) :
    (mark a c j f).size = f.size := by
  induction c generalizing j f with
  | zero => rfl
  | succ c ih => simp [mark,ih]

theorem mark_exact (a c j x : ℕ) (f : Array Bool) (hx : x<f.size) :
    (mark a c j f)[x]? = some true ↔ f[x]? = some true ∨ ∃ i<c, x=j+i*a := by
  induction c generalizing j f with
  | zero => simp [mark]
  | succ c ih =>
    rw [mark,ih _ _ (by simpa using hx),Array.getElem?_setIfInBounds]
    by_cases hit : j=x
    · subst x; simp [hx]; exact Or.inr ⟨0, by omega, Or.inl rfl⟩
    · simp only [hit,if_false]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨i,hi,he⟩
        exact ⟨i+1,by omega,by rw [he]; ring⟩
      · rintro ⟨i,hi,he⟩
        cases i with
        | zero => simp_all
        | succ i => exact ⟨i,by omega,by rw [he]; ring⟩



theorem row_size (lo hi a : ℕ) (f : Array Bool) :
    (addRow lo hi a f).size=f.size := mark_size _ _ _ _

theorem row_covers {lo hi a b : ℕ} (f : Array Bool) (ha : 0<a)
    (ab : a ≤ b) (ba : b ≤ 2*a) (low : lo ≤ a*b) (high : a*b<hi)
    (size : f.size=hi-lo) :
    (addRow lo hi a f)[a*b-lo]? = some true := by
  unfold addRow
  let start := max a ((lo+a-1)/a)
  let stop := min (2*a) ((hi-1)/a)
  have s : start ≤ b := by
    refine max_le ab ?_
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul ha]
    rw [Nat.succ_mul,Nat.mul_comm b]; omega
  have e : b ≤ stop := le_min ba ((Nat.le_div_iff_mul_le ha).mpr (by rw [Nat.mul_comm]; omega))
  have left : lo ≤ a*start := by
    have h : (lo+a-1)/a  ≤  start := le_max_right _ _
    have h' := Nat.mod_lt (lo+a-1) ha
    have h'' := Nat.div_add_mod (lo+a-1) a
    have mul := Nat.mul_le_mul_left a h
    omega
  apply (mark_exact _ _ _ _ f (by omega)).mpr
  refine Or.inr ⟨b-start,by omega,?_⟩
  change a*b-lo = a*start-lo+(b-start)*a
  have dis := Nat.sub_mul b start a
  rw [Nat.mul_comm b a,Nat.mul_comm start a] at dis
  have bound := Nat.mul_le_mul_left a s
  omega



theorem rows_size (lo hi c a : ℕ) (f : Array Bool) :
    (rows lo hi c a f).size=f.size := by
  induction c generalizing a f with
  | zero => rfl
  | succ c ih => simp [rows,ih,row_size]

theorem rows_keep (lo hi c a i : ℕ) (f : Array Bool) (hi' : i < f.size)
    (h : f[i]? = some true) : (rows lo hi c a f)[i]? = some true := by
  induction c generalizing a f with
  | zero => exact h
  | succ c ih =>
    apply ih (a+1) (addRow lo hi a f) (by rwa [row_size])
    exact (mark_exact _ _ _ _ f hi').mpr (Or.inl h)

theorem rows_cover {lo hi c start a b : ℕ} (f : Array Bool) (size : f.size=hi-lo)
    (hs : start ≤ a) (he : a<start+c) (ha : 0<a) (ab : a ≤ b) (ba : b ≤ 2*a)
    (low : lo ≤ a*b) (high : a*b<hi) : (rows lo hi c start f)[a*b-lo]?=some true := by
  induction c generalizing start f with
  | zero => omega
  | succ c ih =>
    rw [rows]
    rcases eq_or_lt_of_le hs with rfl|lt
    · apply rows_keep _ _ _ _ _ _ (by rw [row_size,size]; omega)
      exact row_covers _ ha ab ba low high size
    · exact ih _ (by rwa [row_size]) (by omega) (by omega)



theorem table_covers (lo hi n : ℕ) (low : lo ≤ n) (high : n<hi) (h : Balanced n) :
    (table lo hi)[n-lo]? = some true := by
  rcases h with ⟨a,b,ha,ab,ba,rfl⟩
  have endrow : a ≤ Nat.sqrt (hi-1) := Nat.le_sqrt.mpr (by
    have e:=Nat.mul_le_mul_left a ab; omega)
  exact rows_cover _ (Array.size_replicate) ha (by omega) ha ab ba low high



private theorem front (f : Array Bool) (free i c : ℕ) (room : free<c)
    (bits : ∀ k ≤ free, f[i+k]?=some true) : clean f c i free=false := by
  induction free generalizing i c with
  | zero => cases c <;> simp_all [clean]
  | succ q ih =>
    cases c with
    | zero => omega
    | succ c =>
      have h0 := bits 0 (by omega)
      simp only [Nat.add_zero] at h0
      simp only [clean,h0,if_true,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      apply ih _ _ (by omega)
      intro k hk
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bits (k+1) (by omega)

theorem clean_excludes (f : Array Bool) (c i free j : ℕ) (hc : clean f c i free = true)
    (fbound : free ≤ 12) (lo : i ≤ j) (hi : j+13 ≤ i+c) :
    ¬ (∀ k < 13, f[j+k]? = some true) := by
  intro hits
  induction c generalizing i free with
  | zero => omega
  | succ c ih =>
    rcases eq_or_lt_of_le lo with rfl|lt
    · have no := front f free i (c+1) (by omega) (fun k hk => hits k (by omega))
      simp_all
    · by_cases bit : f[i]? = some true
      · by_cases z : free=0
        · simp [clean,bit,z] at hc
        · apply ih (i+1) (free-1) (by simpa [clean,bit,z] using hc) <;> omega
      · apply ih (i+1) 12 (by simpa [clean,bit] using hc) <;> omega



theorem block_sound {lo hi n : ℕ} (a : lo ≤ n) (b : n<hi) (v : blockOK lo hi = true) :
    ¬ (∀ i < 13, Balanced (n+i)) := by
  intro h
  apply clean_excludes _ _ _ _ (n-lo) v (by decide) (by omega) (by omega)
  intro k hk
  have e : n-lo+k=n+k-lo := by omega
  rw [e]
  apply table_covers _ _ _ (by omega) (by omega) (h k hk)



theorem blocks_sound (stop width count lo n : ℕ) (v : blocks stop width count lo = true)
    (hlo : lo ≤ n) (hhi : n<stop) (cover : n<lo+count*width) :
    ¬ (∀ i < 13, Balanced (n+i)) := by
  induction count generalizing lo with
  | zero => simp only [Nat.zero_mul,Nat.add_zero] at cover; omega
  | succ c ih =>
    have ne : ¬lo ≥ stop := by omega
    simp only [blocks,ne,if_false] at v
    split at v
    next h =>
      by_cases e : n<lo+width
      · exact block_sound hlo (lt_min hhi e) h
      · apply ih (lo+width) v (by omega)
        rw [Nat.succ_mul] at cover
        omega
    next => contradiction

theorem reflection
    (cert : blocks 5591723860 1048576 5333 1 = true) :
    ¬ (type_of% @OMA.S_oeis_a395533.main) := by
  apply SigmaRuns.sufficient_for_disproof
  intro k hk lt st
  have exclude := blocks_sound 5591723860 1048576 5333 1 k cert hk lt (by omega)
  apply exclude
  intro i hi
  exact (parity _ (by omega)).mp (st.2.1 i hi)

end SigmaSieve

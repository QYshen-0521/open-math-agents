import A121571.H4Packed

namespace DistinctFourth

/-- Only the lower 4096 bits of each input word are significant. -/
def shiftPage (row : ℕ → ℕ) (w n : ℕ) : ℕ :=
  let a := w / 4096
  let b := w % 4096
  if a ≤ n then
    (row (n-a) <<< b) % 2^4096 |||
      (if a < n then ((row (n-a-1) % 2^4096) >>> (4096-b)) else 0)
  else 0

def atBit (row : ℕ → ℕ) (q : ℕ) : Bool :=
  (row (q/4096)).testBit (q%4096)

theorem shiftPage_spec (row : ℕ → ℕ) (w q : ℕ) :
    atBit (shiftPage row w) q = (decide (w ≤ q) && atBit row (q-w)) := by
  have hq : q%4096 < 4096 := by omega
  simp only [atBit,shiftPage]
  split
  · rw [Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    simp only [hq,decide_true,Bool.true_and]
    split
    · rw [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]
      by_cases h : w%4096 ≤ q%4096
      · have e : (q-w)/4096 = q/4096-w/4096 := by omega
        have f : (q-w)%4096 = q%4096-w%4096 := by omega
        simp [h,e,f,show w ≤ q by omega,show ¬4096-w%4096+q%4096 < 4096 by omega]
      · have e : (q-w)/4096 = q/4096-w/4096-1 := by omega
        have f : (q-w)%4096 = 4096-w%4096+q%4096 := by omega
        simp [h,e,f,show w ≤ q by omega,show 4096-w%4096+q%4096 < 4096 by omega]
    · by_cases h : w%4096 ≤ q%4096
      · have e : (q-w)/4096 = q/4096-w/4096 := by omega
        have f : (q-w)%4096 = q%4096-w%4096 := by omega
        simp [h,e,f,show w ≤ q by omega]
      · simp [h,show ¬w ≤ q by omega]
  · simp [show ¬w ≤ q by omega]

def pageRows : List ℕ → ℕ → ℕ → ℕ
  | [], k, n => if k = 0 ∧ n = 0 then 1 else 0
  | _::_, 0, n => if n = 0 then 1 else 0
  | p::ps, k+1, n => pageRows ps (k+1) n ||| shiftPage (pageRows ps k) (weight p) n

private theorem onePage (q : ℕ) :
    (if q/4096 = 0 then 1 else 0 : ℕ).testBit (q%4096) = (q==0) := by
  apply Bool.eq_iff_iff.mpr
  split <;> simp [Nat.testBit_one_eq_true_iff_self_eq_zero] <;> omega

theorem pageRows_spec (ps : List ℕ) (k q : ℕ) :
    atBit (pageRows ps k) q = reachable ps k q := by
  induction ps generalizing k q with
  | nil =>
    cases k with
    | zero => simpa [pageRows,atBit,reachable] using onePage q
    | succ k => simp [pageRows,atBit,reachable]
  | cons p ps ih =>
    cases k with
    | zero => exact onePage q
    | succ k =>
      rw [atBit,pageRows,Nat.testBit_or]
      change (atBit (pageRows ps (k+1)) q || atBit (shiftPage (pageRows ps k) (weight p)) q) = _
      rw [shiftPage_spec,ih,ih,reachable]

def pageMask (ps : List ℕ) (j n : ℕ) : ℕ :=
  pageRows ps (64+j) n ||| (pageRows ps (48+j) n ||| shiftPage (pageRows ps j) 2 n)

theorem pageMask_eq (cap j q : ℕ) (hj : j ≤ 7) (hq : q ≤ cap) :
    atBit (pageMask primeList j) q = (mask cap j).testBit q := by
  rw [atBit,pageMask,Nat.testBit_or,Nat.testBit_or]
  change (atBit (pageRows _ _) q || (atBit (pageRows _ _) q ||
    atBit (shiftPage _ _) q)) = _
  simp only [shiftPage_spec,pageRows_spec,mask,Nat.testBit_or,Nat.testBit_shiftLeft]
  rw [packedRows_spec _ _ _ _ _ (by omega) hq,
      packedRows_spec _ _ _ _ _ (by omega) hq,
      packedRows_spec _ _ _ _ _ (by omega) (by omega)]

theorem pageMask_spec (j q : ℕ) (hj : j ≤ 7) (hb : 240*q+145+j ≤ bound) :
    atBit (pageMask primeList j) q = true ↔ OMA.S_oeis_a121571.Rep (240*q+145+j) := by
  rw [pageMask_eq q j q hj le_rfl, mask_spec q j q hj le_rfl hb]

end DistinctFourth
#print axioms DistinctFourth.pageMask_spec


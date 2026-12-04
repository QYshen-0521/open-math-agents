import GuardedScan
import CertifiedCoreBounds

namespace OMA.S_oeis_a340708.Canonical

variable {n : ℕ}

/-- Replace each leaf of a verified degree enumeration by a consequence.
    This allows every feasible degree sequence to be checked separately. -/
theorem scanDegrees_mono {p q : (Fin n → ℕ) → Bool}
    (step : ∀ d, p d = true → q d = true) (fuel done rem upper : ℕ) (d : Fin n → ℕ) :
    scanDegrees p fuel done rem upper d = true → scanDegrees q fuel done rem upper d = true := by
  induction fuel generalizing done rem upper d with
  | zero =>
    simp only [scanDegrees]
    split <;> simp_all
  | succ f ih =>
    rw [scanDegrees, scanDegrees]
    split
    · rw [checkOn_iff, checkOn_iff]
      intro h z hz
      specialize h z hz
      split at h <;> rename_i hh
      · split
        · exact ih _ _ _ _ h
        · contradiction
      · simp only [hh, if_false]
    · exact id

theorem guardedScan_of_degrees (m : ℕ) (test : Bits n → Bool) (ds : List (Fin n → ℕ))
    (cover : scanDegrees (fun d => decide (d ∈ ds)) n 0 (2*m) (n-1) (fun _ => 0) = true)
    (checked : ∀ d ∈ ds, guardedRows d test n 0 (fun _ _ => false) d = true) :
    guardedScan n m test = true := by
  exact scanDegrees_mono (fun d pd => checked d (of_decide_eq_true pd)) _ _ _ _ _ cover

end OMA.S_oeis_a340708.Canonical

namespace OMA.S_oeis_a340708.Tree

open Canonical

def treeRows {v : ℕ} (bound : ℤ) (d : Fin v → ℕ) :=
  guardedRows d (fun A => decide (storedTree A ≤ bound)) v 0 (fun _ _ => false) d

theorem checkTreeBound_of_orders {m : ℕ} {b : ℤ}
    (perOrder : ∀ v, 4 ≤ v → v ≤ 2*m/3 →
      guardedScan v m (fun A => decide (storedTree A ≤ b)) = true) :
    checkTreeBound m b = true := by
  rw [← storedTreeBound_eq, storedTreeBound, guardedOrders, checkOn_iff]
  intro v hv
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hv
  exact perOrder v lo hi

end OMA.S_oeis_a340708.Tree

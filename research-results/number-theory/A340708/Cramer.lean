import OMAStatements.S_oeis_a340708

namespace OMA.S_oeis_a340708

open Matrix

/-- Applying the integral adjugate to the right hand side computes the
determinant times the rational solution. -/
theorem integral_adjugate_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (b : ι → ℤ) (x : ι → ℚ)
    (hx : A.map (Int.castRingHom ℚ) *ᵥ x = (Int.castRingHom ℚ) ∘ b) (i : ι) :
    (((A.adjugate *ᵥ b) i : ℤ) : ℚ) = (A.det : ℚ) * x i := by
  let φ := Int.castRingHom ℚ
  change A.map φ *ᵥ x = φ ∘ b at hx
  have adj : A.adjugate.map φ = (A.map φ).adjugate := φ.map_adjugate _
  have det : φ A.det = (A.map φ).det := φ.map_det _
  change φ ((A.adjugate *ᵥ b) i) = φ A.det * x i
  rw [RingHom.map_mulVec, ← hx, adj, Matrix.mulVec_mulVec, Matrix.adjugate_mul, det]
  simp [Matrix.smul_mulVec]

/-- An integral square system with integral right hand side controls the
reduced denominator of each coordinate of every rational solution. -/
theorem cramer_den_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (b : ι → ℤ) (x : ι → ℚ)
    (hx : A.map (Int.castRingHom ℚ) *ᵥ x = (Int.castRingHom ℚ) ∘ b) (i : ι) :
    ((x i).den : ℤ) ∣ A.det := by
  by_cases hz : A.det = 0
  · simp [hz]
  have hx' : x i = Rat.divInt ((A.adjugate *ᵥ b) i) A.det := by
    rw [Rat.divInt_eq_div]
    apply (eq_div_iff (by exact_mod_cast hz)).2
    simpa [mul_comm] using (integral_adjugate_coordinate A b x hx i).symm
  rw [hx']
  exact Rat.den_dvd _ _

end OMA.S_oeis_a340708

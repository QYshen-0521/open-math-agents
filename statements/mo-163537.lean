import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Lagrange

/-!
# Recycling a retained Lanczos subspace after sparse edits

Source: Hubert, https://mathoverflow.net/questions/163537 .

For a symmetric edit written as a thin product U V, retain an old orthonormal
block Q together with its projected matrix and residual. Correct both using the
action U(VQ) of the edit. The corrected residual is orthogonal to Q and applies
to arbitrary Ritz coordinates. This directly supplies fresh expansion directions.

To recover even eigenvalues whose invariant directions the retained block
misses, an exact alternative reuses old shifted solves. At each of n+1 distinct
nonspectral nodes, only the determinant of a matrix of size equal to the update
width is newly needed after those solves. Interpolation recovers the complete
updated characteristic polynomial, including common or repeated old eigenvalues.
Taking its two largest roots counts multiplicity. This is an exact reference
method with stored factorizations, not a runtime claim for huge floating-point problems.
-/

namespace OMA.S_mo_163537

abbrev Mat (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ

noncomputable def projected {n k : ℕ} (A : Mat n n) (Q : Mat n k) :=
  Q.transpose * (A * Q)

noncomputable def residual {n k : ℕ} (A : Mat n n) (Q : Mat n k) :=
  A * Q - Q * projected A Q

noncomputable def shift {n : ℕ} (A : Mat n n) (t : ℝ) :=
  Matrix.scalar (Fin n) t - A

noncomputable def updatedPoly {n r : ℕ} (nodes : Finset ℝ)
    (oldDet : ℝ → ℝ) (V : Mat r n) (W : ℝ → Mat n r) : Polynomial ℝ :=
  Lagrange.interpolate nodes id (fun t => oldDet t * (1 - V * W t).det)

theorem main :
    (∀ n k r (A : Mat n n) (Q : Mat n k) (U : Mat n r) (V : Mat r n),
      Q.transpose * Q = 1 →
      let B := A + U * V
      let D := U * (V * Q)
      let H := Q.transpose * D
      projected B Q = projected A Q + H ∧
      residual B Q = residual A Q + D - Q * H ∧
      Q.transpose * residual B Q = 0 ∧
      ∀ (c : Fin k → ℝ) (θ : ℝ), (projected B Q).mulVec c = θ • c →
        B.mulVec (Q.mulVec c) - θ • Q.mulVec c = (residual B Q).mulVec c) ∧
    (∀ n (A : Mat n n), ∃ nodes : Finset ℝ,
      nodes.card = n+1 ∧ ∀ t ∈ nodes, IsUnit (shift A t).det) ∧
    (∀ n r (A : Mat n n) (U : Mat n r) (V : Mat r n)
      (h : (A + U * V).IsHermitian) (nodes : Finset ℝ) (oldDet : ℝ → ℝ)
      (W : ℝ → Mat n r), n < nodes.card →
      (∀ t ∈ nodes, IsUnit (shift A t).det ∧ oldDet t = (shift A t).det ∧
        shift A t * W t = U) →
      let p := updatedPoly nodes oldDet V W
      p = (A + U * V).charpoly ∧
      ((p.roots.map RCLike.re).sort (· ≥ ·)).take 2 = (List.ofFn h.eigenvalues₀).take 2) := by
  sorry

end OMA.S_mo_163537

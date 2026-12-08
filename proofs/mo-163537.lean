import OMAStatements.S_mo_163537

-- Source: Hubert, MathOverflow 163537. Credit: @QYshen-0521.

open OMA.S_mo_163537

theorem OMA.solution : type_of% @OMA.S_mo_163537.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro n k r A Q U V hQ
    dsimp only
    have act : (A + U * V) * Q = A * Q + U * (V * Q) := by
      rw [Matrix.add_mul, Matrix.mul_assoc]
    have H : projected (A + U * V) Q =
        projected A Q + Q.transpose * (U * (V * Q)) := by
      simp only [projected, act, Matrix.mul_add]
    refine ⟨H, ?_, ?_, ?_⟩
    · simp only [OMA.S_mo_163537.residual, act, H, Matrix.mul_add]
      abel
    · simp only [OMA.S_mo_163537.residual, Matrix.mul_sub, ← Matrix.mul_assoc Q.transpose Q,
        hQ, Matrix.one_mul, projected, sub_self]
    · intro c θ hc
      rw [OMA.S_mo_163537.residual, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hc, Matrix.mulVec_smul]
  · intro n A
    let bad := A.charpoly.roots.toFinset
    obtain ⟨s,hs,card⟩ := bad.finite_toSet.infinite_compl.exists_subset_card_eq (n+1)
    refine ⟨s, card, fun t ht => isUnit_iff_ne_zero.mpr ?_⟩
    intro zero
    have eval : A.charpoly.eval t = 0 := by simpa [Matrix.eval_charpoly, shift] using zero
    exact hs ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr eval))
  · intro n r A U V h nodes oldDet W many ready
    dsimp only
    have value (t : ℝ) (ht : t ∈ nodes) :
        (A + U * V).charpoly.eval t = oldDet t * (1 - V * W t).det := by
      obtain ⟨hu,old,solve⟩ := ready t ht
      have W_eq : (shift A t)⁻¹ * U = W t := by
        rw [← solve, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
      have lhs : Matrix.scalar (Fin n) t - (A + U * V) = shift A t + (-U) * V := by
        rw [shift, Matrix.neg_mul]
        abel
      rw [Matrix.eval_charpoly,lhs,Matrix.det_add_mul (-U) V hu,old,Matrix.mul_neg,
        Matrix.mul_assoc,W_eq,sub_eq_add_neg]
    have poly : (A + U * V).charpoly = updatedPoly nodes oldDet V W := by
      apply Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _)
      · rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
        exact_mod_cast many
      · exact value
    rw [← poly]
    exact ⟨rfl, congrArg (List.take 2) h.sort_roots_charpoly_eq_eigenvalues₀⟩

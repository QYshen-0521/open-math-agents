import LapCofactorProduct
import LapMoments

namespace NineSpectrum

open Finset Matrix
open OMA.S_oeis_a340708.Tree

private theorem prod_le_mean_pow {V : Type*} (s : Finset V) (f : V → ℝ)
    (hs : 0 < s.card) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ≤ ((∑ i ∈ s, f i) / s.card) ^ s.card := by
  have hmean : (∏ i ∈ s, f i) ^ (s.card : ℝ)⁻¹ ≤ (∑ i ∈ s, f i) / s.card := by
    simpa using Real.geom_mean_le_arith_mean s (fun _ => 1) f
      (by simp) (by simpa using (Nat.cast_pos (α := ℝ)).mpr hs) hf
  have hpos := Finset.prod_nonneg hf
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hpos _) hmean s.card
  simpa only [Real.rpow_inv_natCast_pow hpos hs.ne'] using h

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- AM–GM for the product of the eigenvalues left after removing one zero eigenvalue. -/
theorem adjugate_trace_amgm (A : Matrix V V ℝ) (hA : A.PosSemidef)
    (hv : 1 < Fintype.card V) (z : V) (hz : hA.1.eigenvalues z = 0) :
    A.adjugate.trace ≤ (A.trace / ((Fintype.card V - 1 : ℕ) : ℝ)) ^ (Fintype.card V - 1) := by
  let s : Finset V := univ.erase z
  have hc : s.card = Fintype.card V - 1 := by simp [s]
  have hs : ∑ i ∈ s, hA.1.eigenvalues i = A.trace := by
    have ht := hA.1.trace_eq_sum_eigenvalues
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z)] at ht
    simpa [s, hz] using ht.symm
  rw [trace_adj_eq_prod_except_zero A hA.1 z hz]
  have he := prod_le_mean_pow s hA.1.eigenvalues (by rw [hc]; omega)
    (fun i _ => hA.eigenvalues_nonneg i)
  rwa [hc, hs] at he

theorem simple_graph_amgm (G : SimpleGraph V) [DecidableRel G.Adj] (hv : 1 < Fintype.card V) :
    (G.lapMatrix ℝ).adjugate.trace ≤
      ((∑ i, (G.degree i : ℝ)) / ((Fintype.card V - 1 : ℕ) : ℝ)) ^ (Fintype.card V - 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hA := G.posSemidef_lapMatrix ℝ
  have hprod : ∏ i, hA.1.eigenvalues i = 0 := by
    simpa using (hA.1.det_eq_prod_eigenvalues.symm.trans G.det_lapMatrix_eq_zero)
  obtain ⟨z, _, hz⟩ := Finset.prod_eq_zero_iff.mp hprod
  simpa only [lap_trace G] using adjugate_trace_amgm _ hA hv z hz

private theorem small_graph_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 1 < n) {d t : ℕ} (hd : ∑ i, G.degree i = d)
    (ht : ((d : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) < n * t) :
    (G.lapMatrix ℝ).adjugate.trace < n * t := by
  have h := simple_graph_amgm G (by simpa using hn)
  have hs : ∑ i, (G.degree i : ℝ) = d := by exact_mod_cast hd
  apply lt_of_le_of_lt _ ht
  simpa [hs] using h

theorem seven_graph_bound_38 (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hd : ∑ i, G.degree i = 38) : (G.lapMatrix ℝ).adjugate.trace < 7 * 22233 :=
  small_graph_bound G (by decide) hd (t := 22233) (by norm_num)

theorem seven_graph_bound_40 (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hd : ∑ i, G.degree i = 40) : (G.lapMatrix ℝ).adjugate.trace < 7 * 39918 :=
  small_graph_bound G (by decide) hd (t := 39918) (by norm_num)

theorem eight_graph_bound_38 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hd : ∑ i, G.degree i = 38) : (G.lapMatrix ℝ).adjugate.trace < 8 * 22233 :=
  small_graph_bound G (by decide) hd (t := 22233) (by norm_num)

theorem eight_graph_bound_40 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hd : ∑ i, G.degree i = 40) : (G.lapMatrix ℝ).adjugate.trace < 8 * 39918 :=
  small_graph_bound G (by decide) hd (t := 39918) (by norm_num)

end NineSpectrum

#print axioms NineSpectrum.adjugate_trace_amgm
#print axioms NineSpectrum.seven_graph_bound_38
#print axioms NineSpectrum.seven_graph_bound_40
#print axioms NineSpectrum.eight_graph_bound_38
#print axioms NineSpectrum.eight_graph_bound_40

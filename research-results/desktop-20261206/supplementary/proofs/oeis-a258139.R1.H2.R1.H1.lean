import OMAReductions.R_oeis_a258139_R1_H2_R1

-- The small prime candidates cover the entire interval except the
-- three listed indices. Primality and exact subtraction are checked
-- before accepting any candidate.
private def candidates : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 41]

private theorem all_prime : ∀ p ∈ candidates, p.Prime := by decide +kernel

-- A composite q below 2500 has a prime divisor below 50.
-- A single gcd with 50! therefore replaces trial division.
private theorem prime_of_gcd (q : ℕ) (lo : 2 ≤ q) (hi : q < 2500)
    (hc : Nat.gcd q (Nat.factorial 50) = 1) : q.Prime := by
  by_contra h
  have hs := Nat.minFac_sq_le_self (by omega : 0 < q) h
  have hl := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
  have hq : q.minFac ≤ 50 := by nlinarith
  have hh := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (by omega) hq)
  rw [hc] at hh
  have := Nat.dvd_one.mp hh
  omega

private def hits (n : ℕ) : Bool :=
  candidates.any fun p => decide (p ^ 2 ≤ 6 * n ∧ (6 * n + 2 - p ^ 2).gcd (Nat.factorial 50) = 1)

private def check (n : ℕ) : Bool :=
  n == 102 || n == 117 || n == 168 || hits n

set_option maxRecDepth 6000 in
private theorem covered : (List.range 360).all (fun i => check (i + 41)) = true := by
  decide +kernel

private theorem finite_range258 : OMA.R_oeis_a258139_R1_H2_R1.H1 := by
  intro n hex lo hi
  have h := List.all_eq_true.mp covered (n - 41) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel (by omega : 41 ≤ n)] at h
  simp only [check, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with e | e
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hex
    tauto
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp e
  obtain ⟨h₂, h₃⟩ := of_decide_eq_true hq
  refine ⟨p, 6 * n + 2 - p ^ 2, all_prime p hp, prime_of_gcd _ (by omega) (by omega) h₃, by omega⟩

-- Every six-term window contains a unique integer of the form 6k+2.
-- At the eight exclusions two explicit nearby representations suffice.
namespace WindowBridge
open OMA.R_oeis_a258139_R1

private theorem one {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : n ≤ p ^ 2 + q) (hi : p ^ 2 + q ≤ n + 5) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r :=
  ⟨p ^ 2 + q - n, p, q, by omega, hp, hq, by omega⟩

theorem coverage (h : H2) : H1 := by
  intro n hn
  let k := (n + 3) / 6
  have lo : n ≤ 6 * k + 2 := by dsimp [k]; omega
  have hi : 6 * k + 2 ≤ n + 5 := by dsimp [k]; omega
  by_cases hx : k ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)
  · obtain ⟨p, q, hp, hq, he⟩ := h k hx
    exact one hp hq (he.symm ▸ lo) (he.symm ▸ hi)
  simp only [not_not, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with e | e | e | e | e | e | e | e <;> rw [e] at lo hi
  · exact one (p := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
  · by_cases hn' : n ≤ 7
    · exact one (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
    · exact one (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
  · by_cases hn' : n ≤ 72
    · exact one (p := 5) (q := 47) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
    · exact one (p := 2) (q := 71) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
  · by_cases hn' : n ≤ 168
    · exact one (p := 11) (q := 47) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
    · exact one (p := 2) (q := 167) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
  · by_cases hn' : n ≤ 612
    · exact one (p := 5) (q := 587) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
    · exact one (p := 3) (q := 607) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
  · by_cases hn' : n ≤ 702
    · exact one (p := 5) (q := 677) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
    · exact one (p := 2) (q := 701) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
  · by_cases hn' : n ≤ 1008
    · exact one (p := 5) (q := 983) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
    · exact one (p := 2) (q := 1009) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
  · by_cases hn' : n ≤ 24474
    · exact one (p := 19) (q := 24113) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
    · exact one (p := 2) (q := 24473) (by norm_num) (by norm_num) (by norm_num; omega) (by norm_num; omega)
-- The shift-window condition therefore needs no independent tail hypothesis.
theorem finish (tail : OMA.R_oeis_a258139_R1_H2_R1.H2) (excluded : H3) :
    type_of% @OMA.S_oeis_a258139.main := by
  have h := OMA.R_oeis_a258139_R1_H2_R1.main finite_range258 tail
  exact OMA.R_oeis_a258139_R1.main (coverage h) h excluded

end WindowBridge

theorem OMA.solution : OMA.R_oeis_a258139_R1_H2_R1.H1 := finite_range258

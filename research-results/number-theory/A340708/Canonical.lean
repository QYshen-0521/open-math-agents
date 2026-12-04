import Mathlib

namespace OMA.S_oeis_a340708.Canonical

abbrev Bits (n : ℕ) := Fin n → Fin n → Bool

def degree {n : ℕ} (A : Bits n) (i : Fin n) : ℕ :=
  ∑ j, (A i j).toNat

def relabel {n : ℕ} (A : Bits n) (σ : Equiv.Perm (Fin n)) : Bits n :=
  fun i j => A (σ i) (σ j)

theorem degree_relabel {n : ℕ} (A : Bits n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    degree (relabel A σ) i = degree A (σ i) :=
  Equiv.sum_comp σ (fun j => (A (σ i) j).toNat)

/-- Row-major lexicographic order on the strict upper triangle. Filling
the unused diagonal and lower triangle with zero preserves this order. -/
def key {n : ℕ} (A : Bits n) : Lex ((Fin n ×ₗ Fin n) → Bool) :=
  toLex (fun w => if (ofLex w).1 < (ofLex w).2 then A (ofLex w).1 (ofLex w).2 else false)

def IsMaximal {n : ℕ} (A : Bits n) : Prop :=
  Antitone (degree A) ∧
    ∀ σ : Equiv.Perm (Fin n), Antitone (fun i => degree A (σ i)) → key (relabel A σ) ≤ key A

/-- Every labeled binary graph has a degree-nonincreasing labeling whose
row-major upper triangle is lexicographically maximal among all such
labelings. No choice of a canonical representative by the program is assumed. -/
theorem exists_maximal {n : ℕ} (A : Bits n) :
    ∃ σ : Equiv.Perm (Fin n), IsMaximal (relabel A σ) := by
  classical
  let good := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Antitone (fun i => degree A (σ i)))
  have present : good.Nonempty := by
    let d (i : Fin n) := OrderDual.toDual (degree A i)
    refine ⟨Tuple.sort d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Tuple.monotone_sort d
  obtain ⟨σ,hσ,hmax⟩ := good.exists_max_image (fun τ => key (relabel A τ)) present
  refine ⟨σ, ?_, ?_⟩
  · intro i j hij
    simpa only [degree_relabel] using (Finset.mem_filter.mp hσ).2 hij
  · intro τ hτ
    have hgood : τ.trans σ ∈ good := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa only [degree_relabel, Equiv.trans_apply] using hτ⟩
    exact hmax (τ.trans σ) hgood

private theorem swap_fixes {n : ℕ} {p q x : Fin n} (hp : x ≠ p) (hq : x ≠ q) :
    Equiv.swap p q x = x := Equiv.swap_apply_of_ne_of_ne hp hq

private theorem no_better_swap {n : ℕ} {A : Bits n} (hmax : IsMaximal A)
    {p q : Fin n} (hd : degree A p = degree A q) :
    key (relabel A (Equiv.swap p q)) ≤ key A := by
  apply hmax.2
  have h (i : Fin n) : degree A (Equiv.swap p q i) = degree A i := by
    by_cases hp : i = p
    · subst i; simpa using hd.symm
    by_cases hq : i = q
    · subst i; simpa using hd
    rw [swap_fixes hp hq]
  simpa only [h] using hmax.1

/-- If a swap has equal entries in all earlier upper-triangle cells, it
cannot replace a zero by a one at its first changed cell. -/
private theorem first_bit {n : ℕ} {A : Bits n} {p q i j : Fin n} (hmax : IsMaximal A)
    (hd : degree A p = degree A q) (hij : i < j)
    (hbefore : ∀ a b : Fin n, a < b → (a < i ∨ a = i ∧ b < j) →
      A a b = relabel A (Equiv.swap p q) a b)
    (hchange : A i j ≠ relabel A (Equiv.swap p q) i j) : A i j = true := by
  by_contra hzero
  have ho : A i j = false := Bool.eq_false_iff.mpr hzero
  have hn : relabel A (Equiv.swap p q) i j = true := by
    cases he : relabel A (Equiv.swap p q) i j <;> simp_all
  apply (not_lt_of_ge (no_better_swap hmax hd))
  change Pi.Lex (· < ·) (· < ·) (ofLex (key A)) (ofLex (key (relabel A (Equiv.swap p q))))
  refine ⟨toLex (i,j), ?_, ?_⟩
  · intro w hw
    let a := (ofLex w).1
    let b := (ofLex w).2
    change (if a < b then A a b else false) = (if a < b then _ else false)
    by_cases hab : a < b
    · simp only [hab, if_true]
      exact hbefore a b hab (Prod.Lex.toLex_lt_toLex.mp hw)
    · simp [hab]
  · simp [key, hij, ho, hn]

private theorem row_before_swap {n : ℕ} {A : Bits n} {a p q : Fin n} (hpq : p < q) (ha : a < p)
    (h : A a p = A a q) (b : Fin n) : A a b = relabel A (Equiv.swap p q) a b := by
  unfold relabel
  rw [swap_fixes ha.ne (ha.trans hpq).ne]
  by_cases hb : b = p
  · subst b
    simpa using h
  by_cases hc : b = q
  · subst b
    simpa using h.symm
  rw [swap_fixes hb hc]

/-- The earlier-row branch of `maximal_so_far`: the first preceding
vertex which distinguishes an equal-degree pair must favor its smaller label. -/
theorem earlier_prune {n : ℕ} {A : Bits n} (hmax : IsMaximal A) {p q k : Fin n}
    (hpq : p < q) (hd : degree A p = degree A q) (hk : k < p)
    (hfirst : ∀ a, a < k → A a p = A a q) (hchange : A k p ≠ A k q) : A k p = true := by
  apply first_bit (p := p) (q := q) hmax hd hk
  · intro a b hab h
    rcases h with ha | ⟨ha,hb⟩
    · exact row_before_swap hpq (ha.trans hk) (hfirst _ ha) _
    · subst a
      simp [relabel, swap_fixes hk.ne (hk.trans hpq).ne, swap_fixes hb.ne (hb.trans hpq).ne]
  · simpa [relabel, swap_fixes hk.ne (hk.trans hpq).ne] using hchange

/-- The later-row branch of `maximal_so_far`. For a partial graph with
`done` fully assigned rows, the second comparison only uses positions
known in both affected rows. -/
theorem later_prune {n : ℕ} {A : Bits n} (hSym : ∀ a b, A a b = A b a)
    (hmax : IsMaximal A) {p q k : Fin n} {done : ℕ}
    (hpq : p < q) (hd : degree A p = degree A q) (hk : p < k) (hkq : k ≠ q)
    (hknown : q.val < done ∨ k.val < done)
    (hearlier : ∀ a, a < p → A a p = A a q)
    (hfirst : ∀ b : Fin n, p < b → b < k → b ≠ q → (q.val < done ∨ b.val < done) → A p b = A q b)
    (hchange : A p k ≠ A q k) : A p k = true := by
  apply first_bit (p := p) (q := q) hmax hd hk
  · intro a b hab h
    rcases h with ha | ⟨ha,hb⟩
    · exact row_before_swap hpq ha (hearlier _ ha) _
    · subst a
      by_cases heq : b = q
      · subst b
        simpa [relabel] using hSym p q
      · have hkb : q.val < done ∨ b.val < done := hknown.imp_right (fun hh => lt_trans hb hh)
        simpa [relabel, swap_fixes hab.ne' heq] using hfirst b hab hb heq hkb
  · simpa [relabel, swap_fixes hk.ne' hkq] using hchange

/-- The `previous[j]` test in the row-mask loop. Among later vertices with
identical already-filled columns and equal degrees, selecting a later
label forces selection of its earlier twin. -/
theorem ordered_neighbor {n : ℕ} {A : Bits n} (hmax : IsMaximal A) {i p q : Fin n}
    (hip : i < p) (hpq : p < q) (hd : degree A p = degree A q)
    (htwin : ∀ a, a < i → A a p = A a q) (hselected : A i q = true) : A i p = true := by
  by_contra hno
  exact hno (earlier_prune hmax hpq hd hip htwin (fun h => hno (h.trans hselected)))

end OMA.S_oeis_a340708.Canonical

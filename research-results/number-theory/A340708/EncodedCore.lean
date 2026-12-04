import GraphModel
import Canonical

namespace OMA.S_oeis_a340708.Tree

open Matrix Canonical

variable {V : Type} [DecidableEq V] [Fintype V] {n : ℕ}

def bitsFor (E : List (V × V)) (e : Fin n ≃ V) : Bits n :=
  fun i j => adjBit E (e i) (e j)

theorem degree_bitsFor (E : List (V × V)) (e : Fin n ≃ V) (hl : Loopless E)
    (hp : ¬HasParallel E) (i : Fin n) : degree (bitsFor E e) i = (neighbors (e i) E).length :=
  (Equiv.sum_comp e (fun j => (adjBit E (e i) j).toNat)).trans (bit_degree E hl hp (e i))

def lapBits (A : Bits n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then (degree A i : ℤ) else if A i j then -1 else 0

def cofactorBits (A : Bits n) (q : Fin n) : ℤ :=
  ((lapBits A).submatrix (fun j : {i : Fin n // i ≠ q} => j.val) Subtype.val).det

theorem lapBits_bitsFor (E : List (V × V)) (e : Fin n ≃ V) (hl : Loopless E) (hp : ¬HasParallel E) :
    lapBits (bitsFor E e) = (lap E).submatrix e e := by
  ext i j
  by_cases hij : i = j <;> by_cases ha : adjBit E (e i) (e j) = true <;>
    simp [lapBits, degree_bitsFor E e hl hp, lap_entry_simple E hl hp, bitsFor, hij, ha]

theorem cofactorBits_bitsFor (E : List (V × V)) (e : Fin n ≃ V) (hl : Loopless E)
    (hp : ¬HasParallel E) (i : Fin n) : cofactorBits (bitsFor E e) i = cofactor E (e i) := by
  unfold cofactorBits cofactor
  rw [lapBits_bitsFor E e hl hp, ← adjugate_diagonal_minor, adjugate_submatrix_equiv_self,
    ← adjugate_diagonal_minor]
  rfl

/-- A proper cut in the labeled bit matrix must have a crossing one. -/
def CutConnected (A : Bits n) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, A i j = true

theorem cutConnected_bitsFor (E : List (V × V)) (e : Fin n ≃ V) (hc : ¬Disconnected E) :
    CutConnected (bitsFor E e) := by
  intro S hne hproper
  by_contra! h
  apply hc
  let C := S.map e.toEmbedding
  have memC (v : V) : v ∈ C ↔ e.symm v ∈ S := by simp [C, Finset.mem_map_equiv]
  refine ⟨C, hne.map, ?_, ?_⟩
  · intro hall
    apply hproper
    apply Finset.eq_univ_of_forall
    intro i
    have hm : e i ∈ C := hall ▸ Finset.mem_univ _
    simpa using (memC _).mp hm
  · rintro ⟨a,b⟩ hab
    change a ∈ C ↔ b ∈ C
    have ab : bitsFor E e (e.symm a) (e.symm b) = true := by
      simp [bitsFor, adjBit, mem_neighbors_iff, hab]
    have ba : bitsFor E e (e.symm b) (e.symm a) = true := by
      simp [bitsFor, adjBit, mem_neighbors_iff, hab]
    constructor
    · intro ha
      by_contra hb
      have hn := h (e.symm a) ((memC _).mp ha) (e.symm b) (fun hh => hb ((memC _).mpr hh))
      simp_all
    · intro hb
      by_contra ha
      have hn := h (e.symm b) ((memC _).mp hb) (e.symm a) (fun hh => ha ((memC _).mpr hh))
      simp_all

/-- All hypotheses on an adjacency matrix that the finite checker may use,
with labels chosen to pass the swap pruning. -/
def CanonicalCore (m : ℕ) (A : Bits n) : Prop :=
  IsMaximal A ∧ (∀ i j, A i j = A j i) ∧ (∀ i, A i i = false) ∧
  (∀ i, 3 ≤ degree A i) ∧ (∑ i, degree A i) = 2*m ∧ CutConnected A

theorem exists_canonical_core (E : List (V × V)) (h : SimpleCore E) :
    ∃ e : Fin (Fintype.card V) ≃ V, CanonicalCore E.length (bitsFor E e) := by
  classical
  let e₀ := (Fintype.equivFin V).symm
  obtain ⟨σ,hσ⟩ := exists_maximal (bitsFor E e₀)
  let e := σ.trans e₀
  refine ⟨e,hσ,fun i j => adjBit_symm _ _ _,fun i => adjBit_diag _ h.1 _,?_,?_,
    cutConnected_bitsFor E e h.2.2.1⟩
  · intro i
    rw [degree_bitsFor E e h.1 h.2.1]
    exact h.2.2.2 _
  · simp_rw [degree_bitsFor E e h.1 h.2.1]
    exact (Equiv.sum_comp e (fun v => (neighbors v E).length)).trans (sum_degrees E h.1)

end OMA.S_oeis_a340708.Tree

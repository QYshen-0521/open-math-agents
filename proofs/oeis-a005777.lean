import OMAStatements.S_oeis_a005777

/-!
# The generating function of OEIS A005777

Each placement has one empty row. Once that row is fixed, the four possible
column offsets describe a closed walk that remembers occupied columns for
three steps. We count the walks by a transfer matrix and apply its polynomial
identities coefficientwise in the ring of integer formal power series.
The board and generating function are the definitions in the statement by agi2029.
-/

namespace FourRooks.Board

open OMA.S_oeis_a005777

abbrev Cell (k : ℕ) := Fin (k+1) × Fin (k+1)
def placements (k : ℕ) := ((board (k+1)).powersetCard k).filter IsRookPlacement
def fixed (k : ℕ) (r : Fin (k+1)) :=
  (placements k).filter fun S => r ∉ S.image Prod.fst

theorem mem_placements {k : ℕ} {S : Finset (Cell k)} :
    S ∈ placements k ↔ (S ⊆ board (k+1) ∧ S.card = k) ∧ IsRookPlacement S := by
  simp only [placements, Finset.mem_filter, Finset.mem_powersetCard]

theorem unique_empty {k : ℕ} {S : Finset (Cell k)} (hS : S ∈ placements k) :
    ∃! r : Fin (k+1), r ∉ S.image Prod.fst := by
  obtain ⟨⟨_, hc⟩, hr, _⟩ := mem_placements.mp hS
  simpa using Finset.existsUnique_notMem_image_of_injOn_of_card_eq_add_one
    (s := S) (t := Finset.univ) (f := Prod.fst) (fun _ hp _ hq he => hr _ hp _ hq he)
    (fun _ _ => Finset.mem_univ _) (by simp [hc])

private def move {k : ℕ} (d : Fin (k+1)) (p : Cell k) : Cell k :=
  (p.1 + d, p.2 + d)

theorem board_iff {k : ℕ} (p : Cell k) :
    p ∈ board (k+1) ↔ (p.2 - p.1).val < 4 := by
  simp only [board, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sub_def]
  have hi := p.1.isLt
  rw [show p.2.val + (k+1) - p.1.val = k+1 - p.1.val + p.2.val by omega]

private theorem move_board {k : ℕ} (d : Fin (k+1)) (p : Cell k) :
    move d p ∈ board (k+1) ↔ p ∈ board (k+1) := by
  simp only [board_iff, move, add_sub_add_right_eq_sub]

private def shift {k : ℕ} (d : Fin (k+1)) (S : Finset (Cell k)) :=
  S.image (move d)

private theorem shift_undo {k : ℕ} (d : Fin (k+1)) (S : Finset (Cell k)) :
    shift (-d) (shift d S) = S := by
  have undo : move (-d) ∘ move d = id := by
    funext p
    simp [Function.comp, move]
  simp [shift, Finset.image_image, undo]

private theorem shift_mem {k : ℕ} {S : Finset (Cell k)} (hS : S ∈ placements k)
    (d : Fin (k+1)) : shift d S ∈ placements k := by
  obtain ⟨⟨hb, hc⟩, hr, hh⟩ := mem_placements.mp hS
  apply mem_placements.mpr
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (move_board _ _).mpr (hb hq)
  · rw [shift, Finset.card_image_of_injective, hc]
    intro p q he
    exact Prod.ext (add_right_cancel (congrArg Prod.fst he))
      (add_right_cancel (congrArg Prod.snd he))
  · intro x hx y hy he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg (move d) (hr p hp q hq (add_right_cancel he))
  · intro x hx y hy he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg (move d) (hh p hp q hq (add_right_cancel he))

private theorem shift_fixed {k : ℕ} {S : Finset (Cell k)} {r : Fin (k+1)}
    (hS : S ∈ fixed k r) (d : Fin (k+1)) : shift d S ∈ fixed k (r+d) := by
  obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hS
  refine Finset.mem_filter.mpr ⟨shift_mem hp d, ?_⟩
  intro t
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp t
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
  exact hm (Finset.mem_image.mpr ⟨q,hq,add_right_cancel he⟩)

theorem fixed_card {k : ℕ} (r : Fin (k+1)) : (fixed k r).card = (fixed k 0).card := by
  apply Finset.card_bij' (fun S _ => shift (-r) S) (fun S _ => shift r S)
  · intro S hS; simpa using shift_fixed hS (-r)
  · intro S hS; simpa using shift_fixed hS r
  · intro S _; simpa using shift_undo (-r) S
  · intro S _; exact shift_undo r S

theorem a_eq_fixed (k : ℕ) : a (k+1) = (k+1) * (fixed k 0).card := by
  classical
  let missing (S : Finset (Cell k)) : Fin (k+1) :=
    if h : S ∈ placements k then (unique_empty h).choose else 0
  have hf (r : Fin (k+1)) : (placements k).filter (fun S => missing S = r) = fixed k r := by
    ext S
    simp only [fixed, Finset.mem_filter]
    refine and_congr_right fun hS => ?_
    simp only [missing, dif_pos hS]
    exact ⟨fun he => he ▸ (unique_empty hS).choose_spec.1,
      fun h => ((unique_empty hS).choose_spec.2 _ h).symm⟩
  change (placements k).card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := missing) (t := Finset.univ)
    (s := placements k) (fun _ _ => Finset.mem_univ _)]
  simp only [hf, fixed_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end FourRooks.Board

namespace OMA.S_oeis_a005777

noncomputable def rowAssignmentEquiv (k : ℕ) (r : Fin (k + 1)) :
    {f : {i : Fin (k + 1) // i ≠ r} → Fin (k + 1) //
      Function.Injective f ∧ ∀ i, (i.1, f i) ∈ board (k + 1)} ≃
    {S : Finset (Fin (k + 1) × Fin (k + 1)) //
      S ⊆ board (k + 1) ∧ S.card = k ∧ IsRookPlacement S ∧
        r ∉ S.image Prod.fst} := by
  classical
  let R := {i : Fin (k + 1) // i ≠ r}
  let A := {f : R → Fin (k + 1) //
    Function.Injective f ∧ ∀ i : R, (i.1, f i) ∈ board (k + 1)}
  let P := {S : Finset (Fin (k + 1) × Fin (k + 1)) //
    S ⊆ board (k + 1) ∧ S.card = k ∧ IsRookPlacement S ∧
      r ∉ S.image Prod.fst}
  let emb (f : A) : R ↪ Fin (k + 1) × Fin (k + 1) :=
    ⟨fun i => (i.1, f.1 i), fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩
  let G (f : A) := Finset.univ.map (emb f)
  have memG (f : A) (p) :
      p ∈ G f ↔ ∃ i : R, (i.1, f.1 i) = p := by
    simp only [G, Finset.mem_map, Finset.mem_univ, true_and]
    rfl
  have cardR : Fintype.card R = k := by
    simpa [R] using (Fintype.card_congr (finSuccAboveEquiv r)).symm
  let pack (f : A) : P := by
    refine ⟨G f, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨i, rfl⟩ := (memG f p).1 hp
      exact f.2.2 i
    · simpa [G] using cardR
    · intro p hp q hq h
      obtain ⟨i, rfl⟩ := (memG f p).1 hp
      obtain ⟨j, rfl⟩ := (memG f q).1 hq
      exact congrArg (emb f) (Subtype.ext h)
    · intro p hp q hq h
      obtain ⟨i, rfl⟩ := (memG f p).1 hp
      obtain ⟨j, rfl⟩ := (memG f q).1 hq
      exact congrArg (emb f) (f.2.1 h)
    · intro hr
      obtain ⟨p, hp, h⟩ := Finset.mem_image.mp hr
      obtain ⟨i, rfl⟩ := (memG f p).1 hp
      exact i.2 h
  have occurs (s : P) (i : R) : ∃ c, (i.1, c) ∈ s.1 := by
    have hs : s.1 ∈ FourRooks.Board.placements k :=
      FourRooks.Board.mem_placements.mpr ⟨⟨s.2.1,s.2.2.1⟩,s.2.2.2.1⟩
    have hi : i.1 ∈ s.1.image Prod.fst := by
      by_contra hn
      exact i.2 ((FourRooks.Board.unique_empty hs).unique hn s.2.2.2.2)
    obtain ⟨⟨x, c⟩, hp, hx⟩ := Finset.mem_image.mp hi
    exact ⟨c, (show x = i.1 from hx) ▸ hp⟩
  let col (s : P) (i : R) := Classical.choose (occurs s i)
  have hc (s : P) (i : R) : (i.1, col s i) ∈ s.1 :=
    Classical.choose_spec (occurs s i)
  let unpack (s : P) : A :=
    ⟨col s, fun i j h => Subtype.ext (congrArg Prod.fst
      (s.2.2.2.1.2 _ (hc s i) _ (hc s j) h)),
      fun i => s.2.1 (hc s i)⟩
  refine ⟨pack, unpack, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    funext i
    obtain ⟨j, h⟩ := (memG f _).1 (hc (pack f) i)
    have hji : j = i := Subtype.ext (congrArg Prod.fst h)
    subst j
    exact (congrArg Prod.snd h).symm
  · intro s
    apply Subtype.ext
    ext p
    change p ∈ G (unpack s) ↔ p ∈ s.1
    rw [memG]
    constructor
    · rintro ⟨i, rfl⟩
      exact hc s i
    · intro hp
      have hn : p.1 ≠ r := fun h =>
        s.2.2.2.2 (Finset.mem_image.mpr ⟨p, hp, h⟩)
      let i : R := ⟨p.1, hn⟩
      exact ⟨i, s.2.2.2.1.1 _ (hc s i) _ hp rfl⟩

end OMA.S_oeis_a005777

namespace FourRooks.Cycle

abbrev Label := Option (Fin 4)

/-- Occupation of columns i, i+1, i+2 immediately before row i. -/
structure State where
  low : Bool
  mid : Bool
  high : Bool
  deriving DecidableEq, Fintype

def empty : State := ⟨false, false, false⟩

def advance (s : State) (l : Label) : State :=
  ⟨s.mid || decide (l = some 1), s.high || decide (l = some 2), decide (l = some 3)⟩

def free (s : State) : Label → Prop
  | none => True
  | some d => (![s.low, s.mid, s.high, false] : Fin 4 → Bool) d = false

instance (s : State) (l : Label) : Decidable (free s l) := by
  cases l <;> unfold free <;> infer_instance

variable {n : ℕ}

def memory (l : ZMod n → Label) (i : ZMod n) : State :=
  advance (advance (advance empty (l (i-3))) (l (i-2))) (l (i-1))

theorem forget_three (s t : State) (a b c : Label) :
    advance (advance (advance s a) b) c = advance (advance (advance t a) b) c := rfl

theorem memory_step (l : ZMod n → Label) (i : ZMod n) :
    memory l (i+1) = advance (memory l i) (l i) := by
  simp only [memory, show i+1-3=i-2 by ring, show i+1-2=i-1 by ring, add_sub_cancel_right]
  apply forget_three

theorem memory_unique (l : ZMod n → Label) (p : ZMod n → State)
    (step : ∀ i, p (i+1) = advance (p i) (l i)) (i : ZMod n) : p i = memory l i := by
  have a := step (i-3)
  have b := step (i-2)
  have c := step (i-1)
  rw [show i-3+1=i-2 by ring] at a
  rw [show i-2+1=i-1 by ring] at b
  rw [sub_add_cancel, b, a] at c
  exact c.trans (forget_three _ _ _ _ _)

/-- A larger earlier offset is the only possible conflict at a current position. -/
theorem free_memory_iff (l : ZMod n → Label) (i : ZMod n) (d : Fin 4) :
    free (memory l i) (some d) ↔
      ∀ e : Fin 4, d.val < e.val → l (i + (d.val : ZMod n) - (e.val : ZMod n)) ≠ some e := by
  fin_cases d <;>
    norm_num [free, memory, advance, empty, Fin.forall_fin_succ, Fin.succ,
      show i+1-2=i-1 by ring, show i+1-3=i-2 by ring, show i+2-3=i-1 by ring] <;> tauto

def Columns (l : ZMod n → Label) : Prop :=
  ∀ (i j : ZMod n) (d e : Fin 4), l i = some d → l j = some e →
    i + (d.val : ZMod n) = j + (e.val : ZMod n) → i = j

theorem columns_iff_free (l : ZMod n → Label) :
    Columns l ↔ ∀ i, free (memory l i) (l i) := by
  constructor
  · intro h i
    cases hd : l i with
    | none => trivial
    | some d =>
      apply (free_memory_iff _ _ _).2
      intro e lt he
      have eq := h i _ d e hd he (by ring)
      rw [←eq, hd] at he
      exact (ne_of_lt lt) (congrArg Fin.val (Option.some.inj he))
  · intro h
    have exclude (i j : ZMod n) (d e : Fin 4) (lt : d.val < e.val)
        (hi : l i = some d) (hj : l j = some e)
        (eq : i + (d.val : ZMod n) = j + (e.val : ZMod n)) : False := by
      have valid := h i
      rw [hi] at valid
      have coord : j = i + (d.val : ZMod n) - (e.val : ZMod n) := eq_sub_of_add_eq eq.symm
      exact (free_memory_iff _ _ _).1 valid e lt (coord ▸ hj)
    intro i j d e hi hj eq
    rcases lt_trichotomy d.val e.val with lt | same | gt
    · exact (exclude i j d e lt hi hj eq).elim
    · rw [same] at eq
      exact add_right_cancel eq
    · exact (exclude j i e d gt hj hi eq.symm).elim

def Walk (l : ZMod n → Label) (p : ZMod n → State) : Prop :=
  ∀ i, free (p i) (l i) ∧ p (i+1) = advance (p i) (l i)

/-- An anchored, labeled cyclic walk has exactly the cyclic placements as labels.
    The seam between the last row and row zero is included in both conditions. -/
theorem columns_iff_unique_walk (l : ZMod n → Label) : Columns l ↔ ∃! p, Walk l p := by
  constructor
  · intro h
    refine ⟨memory l, fun i => ⟨(columns_iff_free _).1 h i, memory_step _ _⟩, ?_⟩
    intro p hp
    exact funext (memory_unique l p fun i => (hp i).2)
  · rintro ⟨p,hp,_⟩
    apply (columns_iff_free _).2
    intro i
    rw [←memory_unique l p (fun j => (hp j).2) i]
    exact (hp i).1

/-- Run a finite ordered list of labels with the indicated initial and final masks. -/
def Run : {k : ℕ} → State → (Fin k → Label) → State → Prop
  | 0, s, _, t => s = t
  | _+1, s, f, t => free s (f 0) ∧ Run (advance s (f 0)) (fun i => f i.succ) t

theorem run_zero (s t : State) (f : Fin 0 → Label) : Run s f t ↔ s = t := Iff.rfl

theorem run_succ {k : ℕ} (s t : State) (f : Fin (k+1) → Label) :
    Run s f t ↔ free s (f 0) ∧ Run (advance s (f 0)) (fun i => f i.succ) t := Iff.rfl

theorem run_iff_path {k : ℕ} (s t : State) (f : Fin k → Label) :
    Run s f t ↔ ∃ v : Fin (k+1) → State, v 0 = s ∧ v (Fin.last k) = t ∧
      ∀ i : Fin k, free (v i.castSucc) (f i) ∧
        v i.succ = advance (v i.castSucc) (f i) := by
  induction k generalizing s t with
  | zero =>
    constructor
    · intro e
      exact ⟨fun _ => s, rfl, e, fun i => Fin.elim0 i⟩
    · rintro ⟨v,a,b,_⟩
      exact a.symm.trans b
  | succ k ih =>
    rw [run_succ]
    constructor
    · rintro ⟨legal,rest⟩
      obtain ⟨v,a,b,c⟩ := (ih _ _ _).1 rest
      refine ⟨Fin.cons s v, rfl, ?_, ?_⟩
      · simpa [←Fin.succ_last] using b
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using And.intro legal a
        · change free (v j.castSucc) (f j.succ) ∧
              v j.succ = advance (v j.castSucc) (f j.succ)
          exact c j
    · rintro ⟨v,a,b,c⟩
      have h := c 0
      simp [a] at h
      refine ⟨h.1, (ih _ _ _).2 ⟨fun j => v j.succ, ?_, ?_, ?_⟩⟩
      · exact h.2
      · simpa using b
      · intro j
        exact c j.succ

private theorem closed_next {m : ℕ} (v : Fin (m+2) → State)
    (closed : v (Fin.last (m+1)) = v 0) (i : Fin (m+1)) :
    v i.succ = v (i+1).castSucc := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.last_add_one, Fin.succ_last]
    exact closed
  · rw [Fin.coeSucc_eq_succ]
    rfl

/-- Gluing the two endpoints of a linear run produces exactly an anchored cyclic walk. -/
theorem run_cycle_iff {k : ℕ} (s : State) (l : ZMod (k+1) → Label) :
    Run s (fun i : Fin (k+1) => l i) s ↔
      ∃ p : ZMod (k+1) → State, Walk l p ∧ p 0 = s := by
  rw [run_iff_path]
  constructor
  · rintro ⟨v,a,b,c⟩
    refine ⟨fun i : Fin (k+1) => v i.castSucc, ?_, a⟩
    intro i
    obtain ⟨legal,step⟩ := c i
    refine ⟨legal, ?_⟩
    exact (closed_next v (b.trans a.symm) i).symm.trans step
  · rintro ⟨p,hp,hs⟩
    let pp : Fin (k+1) → State := fun i => p i
    let v : Fin (k+2) → State := Fin.lastCases (motive := fun _ => State) (pp 0) pp
    have pre (i : Fin (k+1)) : v i.castSucc = pp i := Fin.lastCases_castSucc i
    have a : v 0 = s := (pre 0).trans hs
    have b : v (Fin.last (k+1)) = s := (Fin.lastCases_last (motive := fun _ => State)
      (last := pp 0) (cast := pp)).trans hs
    refine ⟨v,a,b,fun i => ?_⟩
    rw [closed_next v (b.trans a.symm), pre, pre]
    exact hp i

theorem run_cycle_memory {k : ℕ} (s : State) (l : ZMod (k+1) → Label) :
    Run s (fun i : Fin (k+1) => l i) s ↔ Columns l ∧ memory l 0 = s := by
  rw [run_cycle_iff]
  constructor
  · rintro ⟨p, hp, hs⟩
    have eq : p = memory l := funext (memory_unique _ _ fun j => (hp j).2)
    subst p
    exact ⟨(columns_iff_free _).2 (fun i => (hp i).1), hs⟩
  · rintro ⟨h,hs⟩
    exact ⟨memory l, fun j => ⟨(columns_iff_free _).1 h j, memory_step _ j⟩,hs⟩

end FourRooks.Cycle

namespace FourRooks.Board

/-- A cyclic row word with its only empty row at zero and distinct occupied columns. -/
abbrev Word (k : ℕ) := {l : ZMod (k+1) → FourRooks.Cycle.Label //
  (∀ i, l i = none ↔ i = 0) ∧ FourRooks.Cycle.Columns l}

end FourRooks.Board

namespace FourRooks.Board

open OMA.S_oeis_a005777 FourRooks.Cycle

abbrev Index (k : ℕ) := ZMod (k+1)
abbrev Filled (k : ℕ) := {i : Index k // i ≠ 0}
abbrev Assignment (k : ℕ) := {f : Filled k → Index k //
  Function.Injective f ∧ ∀ i, (i.1, f i) ∈ board (k+1)}

def target {k : ℕ} (i : Index k) (d : Fin 4) : Index k := i + (d.val : Index k)
abbrev Offsets (k : ℕ) := {g : Filled k → Fin 4 //
  Function.Injective (fun i => target i.1 (g i))}

private def offset {k : ℕ} (i c : Index k) (h : (i,c) ∈ board (k+1)) : Fin 4 :=
  ⟨(c-i).val, (board_iff _).mp h⟩

private theorem target_offset {k : ℕ} (i c : Index k) (h : (i,c) ∈ board (k+1)) :
    target i (offset i c h) = c := by
  simp [target, offset]

private theorem small_val {k : ℕ} (hn : 4 ≤ k+1) (d : Fin 4) :
    ((d.val : Index k)).val = d.val := by
  exact Nat.mod_eq_of_lt (d.isLt.trans_le hn)

private theorem target_board {k : ℕ} (hn : 4 ≤ k+1) (i : Index k) (d : Fin 4) :
    (i, target i d) ∈ board (k+1) := by
  apply (board_iff (k := k) (i,target i d)).mpr
  change (target i d - i).val < 4
  rw [target, add_sub_cancel_left, small_val hn]
  exact d.isLt

def assignmentOffsets {k : ℕ} (hn : 4 ≤ k+1) : Assignment k ≃ Offsets k where
  toFun f := ⟨fun i => offset i.1 (f.1 i) (f.2.2 i), by
    intro i j he
    apply f.2.1
    exact (target_offset i.1 (f.1 i) (f.2.2 i)).symm.trans
      (he.trans (target_offset j.1 (f.1 j) (f.2.2 j)))⟩
  invFun g := ⟨fun i => target i.1 (g.1 i), g.2, fun i => target_board hn _ _⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    exact target_offset i.1 (f.1 i) (f.2.2 i)
  right_inv g := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (target i.1 (g.1 i) - i.1).val = _
    simp only [target, add_sub_cancel_left, small_val hn]

private def extend {k : ℕ} (g : Filled k → Fin 4) (i : Index k) : Label :=
  if h : i = 0 then none else some (g ⟨i,h⟩)

private theorem extend_at {k : ℕ} (g : Filled k → Fin 4) (i : Filled k) :
    extend g i.val = some (g i) := by simp [extend,i.property]

private theorem extend_none {k : ℕ} (g : Filled k → Fin 4) (i : Index k) :
    extend g i = none ↔ i = 0 := by by_cases h : i = 0 <;> simp [extend,h]

private theorem extend_columns {k : ℕ} (g : Offsets k) :
    @Columns (k+1) (extend g.1) := by
  intro i j d e hi hj ht
  have ni : i ≠ 0 := by rintro rfl; simp [extend] at hi
  have nj : j ≠ 0 := by rintro rfl; simp [extend] at hj
  have hd : g.1 ⟨i,ni⟩ = d := by simpa only [extend, dif_neg ni, Option.some.injEq] using hi
  have he : g.1 ⟨j,nj⟩ = e := by simpa only [extend, dif_neg nj, Option.some.injEq] using hj
  exact congrArg Subtype.val (g.2 (a₁ := ⟨i,ni⟩) (a₂ := ⟨j,nj⟩)
    (by simpa only [target,hd,he] using ht))

private theorem word_some {k : ℕ} (w : Word k) (i : Filled k) :
    ∃ d, w.1 i.1 = some d := by
  cases hv : w.1 i.1 with
  | none => exact (i.2 ((w.2.1 _).mp hv)).elim
  | some d => exact ⟨d,rfl⟩

noncomputable def offsetsWord (k : ℕ) : Offsets k ≃ Word k where
  toFun g := ⟨extend g.1, extend_none g.1, extend_columns g⟩
  invFun w := ⟨fun i => (word_some w i).choose, by
    intro i j he
    apply Subtype.ext
    exact w.2.2 _ _ _ _ (word_some w i).choose_spec (word_some w j).choose_spec he⟩
  left_inv g := by
    apply Subtype.ext
    funext i
    apply Option.some.inj
    exact (word_some (⟨extend g.1, extend_none g.1, extend_columns g⟩ : Word k) i).choose_spec.symm.trans (extend_at g.1 i)
  right_inv w := by
    apply Subtype.ext
    funext i
    by_cases h : i = 0
    · simpa [extend,h] using ((w.2.1 i).mpr h).symm
    · exact (extend_at _ (⟨i,h⟩ : Filled k)).trans (word_some w ⟨i,h⟩).choose_spec.symm

noncomputable def fixedEquivWord (k : ℕ) (hn : 4 ≤ k+1) : ↥(fixed k 0) ≃ Word k := by
  let repackage : ↥(fixed k 0) ≃ {S : Finset (Cell k) //
      S ⊆ board (k+1) ∧ S.card = k ∧ IsRookPlacement S ∧ (0 : Index k) ∉ S.image Prod.fst} :=
    Equiv.subtypeEquivRight (fun S => by
      simp only [fixed,Finset.mem_filter,mem_placements]; tauto)
  exact repackage.trans ((rowAssignmentEquiv k 0).symm.trans ((assignmentOffsets hn).trans (offsetsWord k)))

theorem a_eq_word_card (k : ℕ) (hn : 4 ≤ k+1) :
    a (k+1) = (k+1) * Nat.card (Word k) := by
  rw [a_eq_fixed]
  congr 1
  simpa using Nat.card_congr (fixedEquivWord k hn)

end FourRooks.Board

namespace FourRooks
abbrev M := Matrix (Fin 8) (Fin 8) ℤ


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def P : M := ![![1, 1, 1, 0, 1, 0, 0, 0],
  ![0, 1, 1, 0, 1, 0, 0, 0],
  ![0, 1, 0, 1, 0, 1, 0, 0],
  ![0, 0, 0, 1, 0, 1, 0, 0],
  ![0, 0, 1, 1, 0, 0, 1, 0],
  ![0, 0, 0, 1, 0, 0, 1, 0],
  ![0, 0, 0, 1, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def B : M := ![![1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def p0 : M := ![![1, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pow0 : P^0 = p0 := by rw [pow_zero]; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def p1 : M := ![![1, 1, 1, 0, 1, 0, 0, 0],
  ![0, 1, 1, 0, 1, 0, 0, 0],
  ![0, 1, 0, 1, 0, 1, 0, 0],
  ![0, 0, 0, 1, 0, 1, 0, 0],
  ![0, 0, 1, 1, 0, 0, 1, 0],
  ![0, 0, 0, 1, 0, 0, 1, 0],
  ![0, 0, 0, 1, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pow1 : P^1 = p1 := by
  change P^(0+1) = p1
  rw [pow_succ, pow0]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def p2 : M := ![![1, 3, 3, 2, 2, 1, 1, 0],
  ![0, 2, 2, 2, 1, 1, 1, 0],
  ![0, 1, 1, 2, 1, 1, 1, 0],
  ![0, 0, 0, 2, 0, 1, 1, 0],
  ![0, 1, 0, 3, 0, 2, 0, 1],
  ![0, 0, 0, 2, 0, 1, 0, 1],
  ![0, 0, 0, 1, 0, 1, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pow2 : P^2 = p2 := by
  change P^(1+1) = p2
  rw [pow_succ, pow1]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def p3 : M := ![![1, 7, 6, 9, 4, 5, 3, 1],
  ![0, 4, 3, 7, 2, 4, 2, 1],
  ![0, 2, 2, 6, 1, 3, 2, 1],
  ![0, 0, 0, 4, 0, 2, 1, 1],
  ![0, 1, 1, 5, 1, 3, 2, 1],
  ![0, 0, 0, 3, 0, 2, 1, 1],
  ![0, 0, 0, 2, 0, 1, 1, 1],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pow3 : P^3 = p3 := by
  change P^(2+1) = p3
  rw [pow_succ, pow2]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def p4 : M := ![![1, 14, 12, 27, 8, 15, 9, 4],
  ![0, 7, 6, 18, 4, 10, 6, 3],
  ![0, 4, 3, 14, 2, 8, 4, 3],
  ![0, 0, 0, 7, 0, 4, 2, 2],
  ![0, 2, 2, 12, 1, 6, 4, 3],
  ![0, 0, 0, 6, 0, 3, 2, 2],
  ![0, 0, 0, 4, 0, 2, 1, 2],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pow4 : P^4 = p4 := by
  change P^(3+1) = p4
  rw [pow_succ, pow3]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def p5 : M := ![![1, 27, 23, 71, 15, 39, 23, 13],
  ![0, 13, 11, 44, 7, 24, 14, 9],
  ![0, 7, 6, 31, 4, 17, 10, 7],
  ![0, 0, 0, 13, 0, 7, 4, 4],
  ![0, 4, 3, 25, 2, 14, 7, 7],
  ![0, 0, 0, 11, 0, 6, 3, 4],
  ![0, 0, 0, 7, 0, 4, 2, 3],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pow5 : P^5 = p5 := by
  change P^(4+1) = p5
  rw [pow_succ, pow4]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def p6 : M := ![![1, 51, 43, 171, 28, 94, 54, 36],
  ![0, 24, 20, 100, 13, 55, 31, 23],
  ![0, 13, 11, 68, 7, 37, 21, 17],
  ![0, 0, 0, 24, 0, 13, 7, 8],
  ![0, 7, 6, 51, 4, 28, 16, 14],
  ![0, 0, 0, 20, 0, 11, 6, 7],
  ![0, 0, 0, 13, 0, 7, 4, 5],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pow6 : P^6 = p6 := by
  change P^(5+1) = p6
  rw [pow_succ, pow5]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def p7 : M := ![![1, 95, 80, 390, 52, 214, 122, 90],
  ![0, 44, 37, 219, 24, 120, 68, 54],
  ![0, 24, 20, 144, 13, 79, 44, 38],
  ![0, 0, 0, 44, 0, 24, 13, 15],
  ![0, 13, 11, 105, 7, 57, 32, 30],
  ![0, 0, 0, 37, 0, 20, 11, 13],
  ![0, 0, 0, 24, 0, 13, 7, 9],
  ![0, 0, 0, 0, 0, 0, 0, 1]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pow7 : P^7 = p7 := by
  change P^(6+1) = p7
  rw [pow_succ, pow6]
  decide +kernel



set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def t (n : ℕ) : ℤ := Matrix.trace (B * P ^ n)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t0 : t 0 = 1 := by
  rw [t, pow0]; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t1 : t 1 = 4 := by
  rw [t, pow1]; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t2 : t 2 = 11 := by
  rw [t, pow2]; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t3 : t 3 = 24 := by
  rw [t, pow3]; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t4 : t 4 = 53 := by
  rw [t, pow4]; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t5 : t 5 = 112 := by
  rw [t, pow5]; decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t6 : t 6 = 231 := by
  rw [t, pow6]; decide +kernel



set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def shortResidual : M := (-1 : ℤ) • (P ^ 0) + (-1 : ℤ) • (P ^ 1) + (-1 : ℤ) • (P ^ 2) + (3 : ℤ) • (P ^ 3) + (1 : ℤ) • (P ^ 4) + (1 : ℤ) • (P ^ 5) + (-3 : ℤ) • (P ^ 6) + (1 : ℤ) • (P ^ 7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def computedResidual : M := ![![0, 0, 0, 0, 0, 0, 0, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem shortResidual_eq : shortResidual = computedResidual := by
  simp only [shortResidual, pow0, pow1, pow2, pow3, pow4, pow5, pow6, pow7]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem shortResidual_fixed : P * shortResidual = shortResidual := by
  rw [shortResidual_eq]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem shortResidual_trace : Matrix.trace (B * shortResidual) = 0 := by
  rw [shortResidual_eq]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem pow_shortResidual (n : ℕ) : P ^ n * shortResidual = shortResidual := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, shortResidual_fixed, ih]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem read_power (n i : ℕ) :
    Matrix.trace ((B * P ^ n) * P ^ i) = t (n+i) := by
  rw [mul_assoc, ← pow_add]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem shortRec (n : ℕ) :
    (-1 : ℤ) • (t (n+0)) + (-1 : ℤ) • (t (n+1)) + (-1 : ℤ) • (t (n+2)) + (3 : ℤ) • (t (n+3)) + (1 : ℤ) • (t (n+4)) + (1 : ℤ) • (t (n+5)) + (-3 : ℤ) • (t (n+6)) + (1 : ℤ) • (t (n+7)) = 0 := by
  have h : Matrix.trace ((B * P ^ n) * shortResidual) = 0 := by
    rw [mul_assoc, pow_shortResidual, shortResidual_trace]
  simpa only [shortResidual, mul_add, mul_smul_comm, Matrix.trace_add,
    Matrix.trace_smul, read_power] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t7 : t 7 = 472 := by
  have h := shortRec 0
  norm_num only [Nat.reduceAdd, t0, t1, t2, t3, t4, t5, t6, zsmul_eq_mul] at h
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t8 : t 8 = 953 := by
  have h := shortRec 1
  norm_num only [Nat.reduceAdd, t1, t2, t3, t4, t5, t6, t7, zsmul_eq_mul] at h
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t9 : t 9 = 1908 := by
  have h := shortRec 2
  norm_num only [Nat.reduceAdd, t2, t3, t4, t5, t6, t7, t8, zsmul_eq_mul] at h
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t10 : t 10 = 3795 := by
  have h := shortRec 3
  norm_num only [Nat.reduceAdd, t3, t4, t5, t6, t7, t8, t9, zsmul_eq_mul] at h
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t11 : t 11 = 7504 := by
  have h := shortRec 4
  norm_num only [Nat.reduceAdd, t4, t5, t6, t7, t8, t9, t10, zsmul_eq_mul] at h
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t12 : t 12 = 14765 := by
  have h := shortRec 5
  norm_num only [Nat.reduceAdd, t5, t6, t7, t8, t9, t10, t11, zsmul_eq_mul] at h
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t13 : t 13 = 28928 := by
  have h := shortRec 6
  norm_num only [Nat.reduceAdd, t6, t7, t8, t9, t10, t11, t12, zsmul_eq_mul] at h
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t14 : t 14 = 56463 := by
  have h := shortRec 7
  norm_num only [Nat.reduceAdd, t7, t8, t9, t10, t11, t12, t13, zsmul_eq_mul] at h
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem unweighted (n : ℕ) :
    (-1 : ℤ) • (t (n+0)) + (-1 : ℤ) • (t (n+1)) + (-1 : ℤ) • (t (n+2)) + (5 : ℤ) • (t (n+3)) + (2 : ℤ) • (t (n+4)) + (2 : ℤ) • (t (n+5)) + (-10 : ℤ) • (t (n+6)) + (2 : ℤ) • (t (n+7)) + (-1 : ℤ) • (t (n+8)) + (7 : ℤ) • (t (n+9)) + (-5 : ℤ) • (t (n+10)) + (1 : ℤ) • (t (n+11)) = 0 := by
  have h0 := shortRec (n+0)
  have h3 := shortRec (n+3)
  have h4 := shortRec (n+4)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, zsmul_eq_mul] at h0 h3 h4 ⊢
  linear_combination (1) * h0 + (-2) * h3 + (1) * h4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem weighted (n : ℕ) :
    (-1 : ℤ) • (t (n+1)) + (-2 : ℤ) • (t (n+2)) + (15 : ℤ) • (t (n+3)) + (8 : ℤ) • (t (n+4)) + (10 : ℤ) • (t (n+5)) + (-60 : ℤ) • (t (n+6)) + (14 : ℤ) • (t (n+7)) + (-8 : ℤ) • (t (n+8)) + (63 : ℤ) • (t (n+9)) + (-50 : ℤ) • (t (n+10)) + (11 : ℤ) • (t (n+11)) = 0 := by
  have h1 := shortRec (n+1)
  have h2 := shortRec (n+2)
  have h3 := shortRec (n+3)
  have h4 := shortRec (n+4)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, zsmul_eq_mul] at h1 h2 h3 h4 ⊢
  linear_combination (1) * h1 + (1) * h2 + (-17) * h3 + (11) * h4

end FourRooks

namespace FourRooks.Cycle

def encode : State → Fin 8
  | ⟨false,false,false⟩ => 0
  | ⟨true,false,false⟩ => 1
  | ⟨false,true,false⟩ => 2
  | ⟨true,true,false⟩ => 3
  | ⟨false,false,true⟩ => 4
  | ⟨true,false,true⟩ => 5
  | ⟨false,true,true⟩ => 6
  | ⟨true,true,true⟩ => 7

def decode : Fin 8 → State :=
  ![⟨false,false,false⟩, ⟨true,false,false⟩, ⟨false,true,false⟩, ⟨true,true,false⟩,
    ⟨false,false,true⟩, ⟨true,false,true⟩, ⟨false,true,true⟩, ⟨true,true,true⟩]

def maskEquiv : State ≃ Fin 8 where
  toFun := encode
  invFun := decode
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem place_entry : ∀ (s : State) (j : Fin 8),
    P (encode s) j = ∑ d : Fin 4,
      if free s (some d) ∧ encode (advance s (some d)) = j then (1 : ℤ) else 0 := by
  decide +kernel

private theorem skip_entry : ∀ (s : State) (j : Fin 8),
    B (encode s) j = if encode (advance s none) = j then (1 : ℤ) else 0 := by
  decide +kernel

private theorem place_sum (s : State) (f : Fin 8 → ℤ) :
    (∑ j : Fin 8, P (encode s) j * f j) =
      ∑ d : Fin 4, if free s (some d) then f (encode (advance s (some d))) else 0 := by
  simp_rw [place_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : free s (some d) <;> simp [h, ite_mul]

private noncomputable def runs (k : ℕ) (s t : State) : ℤ := by
  classical
  exact ∑ w : Fin k → Fin 4, if Run s (fun i => some (w i)) t then 1 else 0

private theorem runs_zero (s t : State) : runs 0 s t = if s=t then 1 else 0 := by
  classical
  simp [runs, run_zero]

private theorem runs_succ (k : ℕ) (s t : State) :
    runs (k+1) s t =
      ∑ d : Fin 4, if free s (some d) then runs k (advance s (some d)) t else 0 := by
  classical
  let v (w : Fin (k+1) → Fin 4) : ℤ := if Run s (fun i => some (w i)) t then 1 else 0
  change (∑ w, v w) = _
  rw [←(Fin.consEquiv (fun _ : Fin (k+1) => Fin 4)).sum_comp v, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : free s (some d) <;> simp [v, Fin.consEquiv, run_succ, h, runs]

private theorem matrix_runs (k : ℕ) (s t : State) :
    (P ^ k) (encode s) (encode t) = runs k s t := by
  induction k generalizing s with
  | zero =>
    have hs : encode s = encode t ↔ s=t := maskEquiv.injective.eq_iff
    simp [runs_zero, Matrix.one_apply, hs]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, place_sum, runs_succ]
    exact Finset.sum_congr rfl fun d _ => if_congr Iff.rfl (ih _) rfl

private theorem runs_card (k : ℕ) (s t : State) :
    (Nat.card {w : Fin k → Fin 4 // Run s (fun j => some (w j)) t} : ℤ) = runs k s t := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [runs, Finset.sum_boole]

theorem anchored_run_count (k : ℕ) :
    (Nat.card (Σ s : State, {w : Fin k → Fin 4 //
      Run (advance s none) (fun j => some (w j)) s}) : ℤ) = t k := by
  classical
  rw [Nat.card_sigma, Nat.cast_sum]
  unfold t Matrix.trace
  rw [←maskEquiv.sum_comp (fun i => (B * P ^ k).diag i)]
  apply Finset.sum_congr rfl
  intro s _
  change _ = ∑ j : Fin 8, B (encode s) j * (P ^ k) j (encode s)
  simp only [skip_entry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [matrix_runs, runs_card]

end FourRooks.Cycle

namespace FourRooks.Cycle

open FourRooks.Board (Word)

/-- State before the unique empty row and labels on all subsequent rows. -/
abbrev Anchored (k : ℕ) :=
  (s : State) × {w : Fin k → Fin 4 // Run (advance s none) (fun j => some (w j)) s}

def labels {k : ℕ} (w : Fin k → Fin 4) : ZMod (k+1) → Label :=
  (Fin.cons none (fun j => some (w j)) : Fin (k+1) → Label)

@[simp] theorem labels_zero {k : ℕ} (w : Fin k → Fin 4) : labels w 0 = none := rfl

@[simp] theorem labels_succ {k : ℕ} (w : Fin k → Fin 4) (j : Fin k) :
    labels w j.succ = some (w j) := Fin.cons_succ _ _ _

theorem labels_none_iff {k : ℕ} (w : Fin k → Fin 4) (i : ZMod (k+1)) :
    labels w i = none ↔ i = 0 := by
  refine Fin.cases (motive := fun h : Fin (k+1) => labels w h = none ↔ h = 0)
    ?_ (fun j => ?_) i
  · exact iff_of_true rfl rfl
  · rw [labels_succ]
    simp

def digits {k : ℕ} (l : Word k) (j : Fin k) : Fin 4 :=
  (l.val j.succ).get (by
    apply Option.isSome_iff_ne_none.2
    intro e
    exact Fin.succ_ne_zero j ((l.property.1 j.succ).1 e))

theorem labels_digits {k : ℕ} (l : Word k) : labels (digits l) = l.val := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) (show Fin (k+1) from i)
  · exact ((l.property.1 0).2 rfl).symm
  · rw [labels_succ]
    exact Option.some_get _

theorem labels_run {k : ℕ} (s : State) (w : Fin k → Fin 4) :
    Run s (fun i : Fin (k+1) => labels w i) s ↔
      Run (advance s none) (fun j => some (w j)) s := by
  rw [run_succ]
  change (True ∧ Run (advance s none) (fun i => labels w i.succ) s) ↔ _
  simp only [labels_succ, true_and]

def toAnchored {k : ℕ} (l : Word k) : Anchored k :=
  ⟨memory l.val 0, digits l, by
    apply (labels_run _ _).1
    rw [labels_digits]
    exact (run_cycle_memory _ _).2 ⟨l.property.2,rfl⟩⟩

def fromAnchored {k : ℕ} (a : Anchored k) : Word k :=
  ⟨labels a.2.val, labels_none_iff _, ((run_cycle_memory _ _).1
      ((labels_run _ _).2 a.2.property)).1⟩

theorem digits_fromAnchored {k : ℕ} (a : Anchored k) : digits (fromAnchored a) = a.2.val := by
  funext j
  apply Option.some.inj
  calc
    some (digits (fromAnchored a) j) = (fromAnchored a).val j.succ := Option.some_get _
    _ = some (a.2.val j) := labels_succ _ _

/-- Count labeled cyclic paths with the seam at row zero, so each placement
    has a unique initial mask even when the zero row receives occupied bits. -/
def anchoredEquiv (k : ℕ) : Word k ≃ Anchored k where
  toFun := toAnchored
  invFun := fromAnchored
  left_inv l := Subtype.ext (labels_digits l)
  right_inv := by
    rintro ⟨s,w,hw⟩
    have hs : memory (labels w) 0 = s :=
      ((run_cycle_memory _ _).1 ((labels_run _ _).2 hw)).2
    subst s
    exact congrArg (Sigma.mk _) (Subtype.ext
      (digits_fromAnchored (k := k) ⟨memory (labels w) 0, ⟨w,hw⟩⟩))


theorem word_card_trace (k : ℕ) : (Nat.card (Word k) : ℤ) = FourRooks.t k := by
  rw [Nat.card_congr (anchoredEquiv k)]
  exact anchored_run_count k


end FourRooks.Cycle

namespace FourRooks
open OMA.S_oeis_a005777 PowerSeries


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
def TransferCount : Prop := ∀ n : ℕ, 4 ≤ n → (a n : ℤ) = n * t (n-1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a0 : a 0 = 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a1 : a 1 = 1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a2 : a 2 = 4 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a3 : a 3 = 18 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a4 (h : TransferCount) : (a 4 : ℤ) = 96 := by
  rw [h 4 (by decide)]; change 4 * t 3 = _; rw [t3]; decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a5 (h : TransferCount) : (a 5 : ℤ) = 265 := by
  rw [h 5 (by decide)]; change 5 * t 4 = _; rw [t4]; decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a6 (h : TransferCount) : (a 6 : ℤ) = 672 := by
  rw [h 6 (by decide)]; change 6 * t 5 = _; rw [t5]; decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a7 (h : TransferCount) : (a 7 : ℤ) = 1617 := by
  rw [h 7 (by decide)]; change 7 * t 6 = _; rw [t6]; decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a8 (h : TransferCount) : (a 8 : ℤ) = 3776 := by
  rw [h 8 (by decide)]; change 8 * t 7 = _; rw [t7]; decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a9 (h : TransferCount) : (a 9 : ℤ) = 8577 := by
  rw [h 9 (by decide)]; change 9 * t 8 = _; rw [t8]; decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a10 (h : TransferCount) : (a 10 : ℤ) = 19080 := by
  rw [h 10 (by decide)]; change 10 * t 9 = _; rw [t9]; decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a11 (h : TransferCount) : (a 11 : ℤ) = 41745 := by
  rw [h 11 (by decide)]; change 11 * t 10 = _; rw [t10]; decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a12 (h : TransferCount) : (a 12 : ℤ) = 90048 := by
  rw [h 12 (by decide)]; change 12 * t 11 = _; rw [t11]; decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a13 (h : TransferCount) : (a 13 : ℤ) = 191945 := by
  rw [h 13 (by decide)]; change 13 * t 12 = _; rw [t12]; decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem a14 (h : TransferCount) : (a 14 : ℤ) = 404992 := by
  rw [h 14 (by decide)]; change 14 * t 13 = _; rw [t13]; decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem shifted (h : TransferCount) (k : ℕ) :
  (1 : ℤ) • ((a (k+15) : ℤ)) + (-5 : ℤ) • ((a (k+14) : ℤ)) + (7 : ℤ) • ((a (k+13) : ℤ)) + (-1 : ℤ) • ((a (k+12) : ℤ)) + (2 : ℤ) • ((a (k+11) : ℤ)) + (-10 : ℤ) • ((a (k+10) : ℤ)) + (2 : ℤ) • ((a (k+9) : ℤ)) + (2 : ℤ) • ((a (k+8) : ℤ)) + (5 : ℤ) • ((a (k+7) : ℤ)) + (-1 : ℤ) • ((a (k+6) : ℤ)) + (-1 : ℤ) • ((a (k+5) : ℤ)) + (-1 : ℤ) • ((a (k+4) : ℤ)) = 0 := by
  rw [h (k+4) (by omega), h (k+5) (by omega), h (k+6) (by omega), h (k+7) (by omega), h (k+8) (by omega), h (k+9) (by omega), h (k+10) (by omega), h (k+11) (by omega), h (k+12) (by omega), h (k+13) (by omega), h (k+14) (by omega), h (k+15) (by omega)]
  have u := unweighted (k+3)
  have v := weighted (k+3)
  have d0 : k+4-1 = k+3 := by omega
  have d1 : k+5-1 = k+4 := by omega
  have d2 : k+6-1 = k+5 := by omega
  have d3 : k+7-1 = k+6 := by omega
  have d4 : k+8-1 = k+7 := by omega
  have d5 : k+9-1 = k+8 := by omega
  have d6 : k+10-1 = k+9 := by omega
  have d7 : k+11-1 = k+10 := by omega
  have d8 : k+12-1 = k+11 := by omega
  have d9 : k+13-1 = k+12 := by omega
  have d10 : k+14-1 = k+13 := by omega
  have d11 : k+15-1 = k+14 := by omega
  simp only [zsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11]
  simp only [zsmul_eq_mul, Nat.add_assoc] at u v
  norm_num1 at u v ⊢
  linear_combination ((k : ℤ) + 4)*u + v
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private def denAt (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  (1 : ℤ) • (if 0 ≤ n then f (n-0) else 0) + (-5 : ℤ) • (if 1 ≤ n then f (n-1) else 0) + (7 : ℤ) • (if 2 ≤ n then f (n-2) else 0) + (-1 : ℤ) • (if 3 ≤ n then f (n-3) else 0) + (2 : ℤ) • (if 4 ≤ n then f (n-4) else 0) + (-10 : ℤ) • (if 5 ≤ n then f (n-5) else 0) + (2 : ℤ) • (if 6 ≤ n then f (n-6) else 0) + (2 : ℤ) • (if 7 ≤ n then f (n-7) else 0) + (5 : ℤ) • (if 8 ≤ n then f (n-8) else 0) + (-1 : ℤ) • (if 9 ≤ n then f (n-9) else 0) + (-1 : ℤ) • (if 10 ≤ n then f (n-10) else 0) + (-1 : ℤ) • (if 11 ≤ n then f (n-11) else 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private def numAt (n : ℕ) : ℤ :=
  (1 : ℤ) • (if n = 1 then (1 : ℤ) else 0) + (-1 : ℤ) • (if n = 2 then (1 : ℤ) else 0) + (5 : ℤ) • (if n = 3 then (1 : ℤ) else 0) + (33 : ℤ) • (if n = 4 then (1 : ℤ) else 0) + (-91 : ℤ) • (if n = 5 then (1 : ℤ) else 0) + (-1 : ℤ) • (if n = 6 then (1 : ℤ) else 0) + (14 : ℤ) • (if n = 7 then (1 : ℤ) else 0) + (152 : ℤ) • (if n = 8 then (1 : ℤ) else 0) + (-37 : ℤ) • (if n = 9 then (1 : ℤ) else 0) + (-49 : ℤ) • (if n = 10 then (1 : ℤ) else 0) + (-71 : ℤ) • (if n = 11 then (1 : ℤ) else 0) + (19 : ℤ) • (if n = 12 then (1 : ℤ) else 0) + (19 : ℤ) • (if n = 13 then (1 : ℤ) else 0) + (15 : ℤ) • (if n = 14 then (1 : ℤ) else 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private def table : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 18
  | 4 => 96
  | 5 => 265
  | 6 => 672
  | 7 => 1617
  | 8 => 3776
  | 9 => 8577
  | 10 => 19080
  | 11 => 41745
  | 12 => 90048
  | 13 => 191945
  | 14 => 404992
  | _ => 0
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem small_eq (h : TransferCount) (n : ℕ) (hn : n < 15) :
    (a n : ℤ) = table n := by
  interval_cases n
  · rw [a0]; rfl
  · rw [a1]; rfl
  · rw [a2]; rfl
  · rw [a3]; rfl
  · exact a4 h
  · exact a5 h
  · exact a6 h
  · exact a7 h
  · exact a8 h
  · exact a9 h
  · exact a10 h
  · exact a11 h
  · exact a12 h
  · exact a13 h
  · exact a14 h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem table_verified :
    ∀ n : Fin 15, denAt table n = numAt n := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem denAt_high (f : ℕ → ℤ) (k : ℕ)
    (hs : (1 : ℤ) • (f (k+15)) + (-5 : ℤ) • (f (k+14)) + (7 : ℤ) • (f (k+13)) + (-1 : ℤ) • (f (k+12)) + (2 : ℤ) • (f (k+11)) + (-10 : ℤ) • (f (k+10)) + (2 : ℤ) • (f (k+9)) + (2 : ℤ) • (f (k+8)) + (5 : ℤ) • (f (k+7)) + (-1 : ℤ) • (f (k+6)) + (-1 : ℤ) • (f (k+5)) + (-1 : ℤ) • (f (k+4)) = 0) :
    denAt f (k+15) = numAt (k+15) := hs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem coefficient_identity (h : TransferCount) (n : ℕ) :
    denAt (fun i => (a i : ℤ)) n = numAt n := by
  by_cases hn : n < 15
  · have e (i : ℕ) : (a (n-i) : ℤ) = table (n-i) := small_eq h _ (by omega)
    simpa only [denAt, e] using (show denAt table n = numAt n from table_verified ⟨n, hn⟩)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k+15 := ⟨n-15, by omega⟩
    exact denAt_high (fun i => (a i : ℤ)) k (shifted h k)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The denominator and numerator expanded in powers of the series variable. -/
private def expansionDen {R : Type*} [CommRing R] (F X : R) : R :=
  ((1 : ℤ) • (F * X^0) + (-5 : ℤ) • (F * X^1) + (7 : ℤ) • (F * X^2) + (-1 : ℤ) • (F * X^3) + (2 : ℤ) • (F * X^4) + (-10 : ℤ) • (F * X^5) + (2 : ℤ) • (F * X^6) + (2 : ℤ) • (F * X^7) + (5 : ℤ) • (F * X^8) + (-1 : ℤ) • (F * X^9) + (-1 : ℤ) • (F * X^10) + (-1 : ℤ) • (F * X^11))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private def expansionNum {R : Type*} [CommRing R] (X : R) : R :=
  ((1 : ℤ) • (X^1) + (-1 : ℤ) • (X^2) + (5 : ℤ) • (X^3) + (33 : ℤ) • (X^4) + (-91 : ℤ) • (X^5) + (-1 : ℤ) • (X^6) + (14 : ℤ) • (X^7) + (152 : ℤ) • (X^8) + (-37 : ℤ) • (X^9) + (-49 : ℤ) • (X^10) + (-71 : ℤ) • (X^11) + (19 : ℤ) • (X^12) + (19 : ℤ) • (X^13) + (15 : ℤ) • (X^14))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- This polynomial identity is checked over indeterminates in any commutative ring. -/
private theorem expansion_identity {R : Type*} [CommRing R] (F X : R) :
    (F - (X + 4*X^2 - 15*X^3)) * ((1 - X)^2 * (1 - X - X^2 - X^3)^3) - (X^3 * (33 - 69*X + 16*X^2 - 14*X^3 + 82*X^4 - 8*X^5 - 20*X^6 - 38*X^7 + 9*X^8 + 9*X^9 + 8*X^10)) =
      expansionDen F X - expansionNum X := by
  unfold expansionDen expansionNum
  push_cast [zsmul_eq_mul]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem expansion_coeff (f : ℕ → ℤ) (n : ℕ) :
    coeff n (expansionDen (PowerSeries.mk f) X - expansionNum X) = denAt f n - numAt n := by
  simp only [expansionDen, expansionNum, denAt, numAt, map_sub, map_add, map_zsmul,
    coeff_mul_X_pow', coeff_X_pow, coeff_mk]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem conjecture_of_transfer (h : TransferCount) : type_of% @OMA.S_oeis_a005777.main := by
  apply sub_eq_zero.mp
  rw [expansion_identity]
  ext n
  rw [expansion_coeff, coefficient_identity h, sub_self, map_zero]

end FourRooks

namespace FourRooks

/-- Count the original board placements by choosing their empty row, then a closed walk. -/
theorem original_transfer : TransferCount := by
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    rw [Board.a_eq_word_card k hn, Nat.cast_mul, Cycle.word_card_trace]
    rfl

/-- The conjectured generating function for the rook numbers of the cyclic four-diagonal board. -/
theorem original_generating_function : type_of% @OMA.S_oeis_a005777.main :=
  conjecture_of_transfer original_transfer

end FourRooks

theorem OMA.solution : type_of% @OMA.S_oeis_a005777.main :=
  FourRooks.original_generating_function

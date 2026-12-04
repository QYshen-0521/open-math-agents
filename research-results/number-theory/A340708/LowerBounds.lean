import OMAStatements.S_oeis_a340708

/-!
# Lower bounds for OEIS A340708

Two explicitly tabulated unit-resistor networks attain the conjectured
denominators. Each edge is covered by a simple terminal path. The
tabulated rational potentials satisfy all Kirchhoff vertex equations.
-/

namespace OMA.S_oeis_a340708.LowerBounds

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

private def edges19 (i : Fin 19) : Vertex 19 × Vertex 19 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (4, 5)
  | 2 => (3, 5)
  | 3 => (0, 8)
  | 4 => (5, 6)
  | 5 => (0, 7)
  | 6 => (2, 9)
  | 7 => (4, 7)
  | 8 => (1, 4)
  | 9 => (6, 7)
  | 10 => (0, 9)
  | 11 => (2, 8)
  | 12 => (3, 7)
  | 13 => (1, 2)
  | 14 => (2, 4)
  | 15 => (1, 3)
  | 16 => (5, 9)
  | 17 => (6, 8)
  | 18 => (3, 8)
  | _ => (0, 0)

private def voltage19 (i : Vertex 19) : ℚ :=
  match i.val with
  | 0 => (10162 / 22233 : ℚ)
  | 1 => (0 / 1 : ℚ)
  | 2 => (1351 / 7411 : ℚ)
  | 3 => (1419 / 7411 : ℚ)
  | 4 => (3761 / 22233 : ℚ)
  | 5 => (5027 / 22233 : ℚ)
  | 6 => (1892 / 7411 : ℚ)
  | 7 => (1988 / 7411 : ℚ)
  | 8 => (6037 / 22233 : ℚ)
  | 9 => (2138 / 7411 : ℚ)
  | _ => 0

private def vertices19_0 (i : Fin 10) : Vertex 19 :=
  match i.val with
  | 0 => 0
  | 1 => 8
  | 2 => 6
  | 3 => 5
  | 4 => 9
  | 5 => 2
  | 6 => 4
  | 7 => 7
  | 8 => 3
  | 9 => 1
  | _ => 0

private def path19_0 (i : Fin 9) : Fin 19 :=
  match i.val with
  | 0 => 3
  | 1 => 17
  | 2 => 4
  | 3 => 16
  | 4 => 6
  | 5 => 14
  | 6 => 7
  | 7 => 12
  | 8 => 15
  | _ => 0

private theorem witness19_0 (j : Fin 9) :
    OnTerminalPath edges19 0 1 (path19_0 j) := by
  refine ⟨9, vertices19_0, path19_0, rfl, rfl, ?_, ?_, j, rfl⟩
  · change ∀ a b, vertices19_0 a = vertices19_0 b → a = b
    decide
  · decide

private def vertices19_1 (i : Fin 8) : Vertex 19 :=
  match i.val with
  | 0 => 0
  | 1 => 7
  | 2 => 4
  | 3 => 5
  | 4 => 3
  | 5 => 8
  | 6 => 2
  | 7 => 1
  | _ => 0

private def path19_1 (i : Fin 7) : Fin 19 :=
  match i.val with
  | 0 => 5
  | 1 => 7
  | 2 => 1
  | 3 => 2
  | 4 => 18
  | 5 => 11
  | 6 => 13
  | _ => 0

private theorem witness19_1 (j : Fin 7) :
    OnTerminalPath edges19 0 1 (path19_1 j) := by
  refine ⟨7, vertices19_1, path19_1, rfl, rfl, ?_, ?_, j, rfl⟩
  · change ∀ a b, vertices19_1 a = vertices19_1 b → a = b
    decide
  · decide

private def vertices19_2 (i : Fin 7) : Vertex 19 :=
  match i.val with
  | 0 => 0
  | 1 => 9
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 4
  | 6 => 1
  | _ => 0

private def path19_2 (i : Fin 6) : Fin 19 :=
  match i.val with
  | 0 => 10
  | 1 => 16
  | 2 => 4
  | 3 => 9
  | 4 => 7
  | 5 => 8
  | _ => 0

private theorem witness19_2 (j : Fin 6) :
    OnTerminalPath edges19 0 1 (path19_2 j) := by
  refine ⟨6, vertices19_2, path19_2, rfl, rfl, ?_, ?_, j, rfl⟩
  · change ∀ a b, vertices19_2 a = vertices19_2 b → a = b
    decide
  · decide

private def vertices19_3 (i : Fin 2) : Vertex 19 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | _ => 0

private def path19_3 (i : Fin 1) : Fin 19 :=
  match i.val with
  | 0 => 0
  | _ => 0

private theorem witness19_3 (j : Fin 1) :
    OnTerminalPath edges19 0 1 (path19_3 j) := by
  refine ⟨1, vertices19_3, path19_3, rfl, rfl, ?_, ?_, j, rfl⟩
  · change ∀ a b, vertices19_3 a = vertices19_3 b → a = b
    decide
  · decide

private theorem allPaths19 (e : Fin 19) : OnTerminalPath edges19 0 1 e := by
  fin_cases e
  · exact witness19_3 0
  · exact witness19_1 2
  · exact witness19_1 3
  · exact witness19_0 0
  · exact witness19_0 2
  · exact witness19_1 0
  · exact witness19_0 4
  · exact witness19_0 6
  · exact witness19_2 5
  · exact witness19_2 3
  · exact witness19_2 0
  · exact witness19_1 5
  · exact witness19_0 7
  · exact witness19_1 6
  · exact witness19_0 5
  · exact witness19_0 8
  · exact witness19_0 3
  · exact witness19_0 1
  · exact witness19_1 4

theorem denominator19 : 22233 ∈ Denominators 19 := by
  refine ⟨(10162 / 22233 : ℚ), ?_, by decide +kernel⟩
  refine ⟨edges19, 0, 1, by decide, allPaths19, voltage19, by decide +kernel, ?_⟩
  decide +kernel

private def edges20 (i : Fin 20) : Vertex 20 × Vertex 20 :=
  match i.val with
  | 0 => (8, 9)
  | 1 => (2, 3)
  | 2 => (3, 4)
  | 3 => (6, 7)
  | 4 => (6, 8)
  | 5 => (0, 2)
  | 6 => (3, 9)
  | 7 => (1, 2)
  | 8 => (0, 5)
  | 9 => (8, 10)
  | 10 => (4, 5)
  | 11 => (3, 6)
  | 12 => (7, 9)
  | 13 => (5, 6)
  | 14 => (1, 4)
  | 15 => (0, 9)
  | 16 => (1, 8)
  | 17 => (5, 10)
  | 18 => (1, 7)
  | 19 => (2, 10)
  | _ => (0, 0)

private def voltage20 (i : Vertex 20) : ℚ :=
  match i.val with
  | 0 => (27397 / 39918 : ℚ)
  | 1 => (0 / 1 : ℚ)
  | 2 => (2156 / 6653 : ℚ)
  | 3 => (5930 / 19959 : ℚ)
  | 4 => (8959 / 39918 : ℚ)
  | 5 => (15017 / 39918 : ℚ)
  | 6 => (11225 / 39918 : ℚ)
  | 7 => (8515 / 39918 : ℚ)
  | 8 => (4754 / 19959 : ℚ)
  | 9 => (7160 / 19959 : ℚ)
  | 10 => (12487 / 39918 : ℚ)
  | _ => 0

private def vertices20_0 (i : Fin 11) : Vertex 20 :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 9
  | 4 => 7
  | 5 => 6
  | 6 => 8
  | 7 => 10
  | 8 => 5
  | 9 => 4
  | 10 => 1
  | _ => 0

private def path20_0 (i : Fin 10) : Fin 20 :=
  match i.val with
  | 0 => 5
  | 1 => 1
  | 2 => 6
  | 3 => 12
  | 4 => 3
  | 5 => 4
  | 6 => 9
  | 7 => 17
  | 8 => 10
  | 9 => 14
  | _ => 0

private theorem witness20_0 (j : Fin 10) :
    OnTerminalPath edges20 0 1 (path20_0 j) := by
  refine ⟨10, vertices20_0, path20_0, rfl, rfl, ?_, ?_, j, rfl⟩
  · change ∀ a b, vertices20_0 a = vertices20_0 b → a = b
    decide
  · decide

private def vertices20_1 (i : Fin 9) : Vertex 20 :=
  match i.val with
  | 0 => 0
  | 1 => 5
  | 2 => 6
  | 3 => 3
  | 4 => 9
  | 5 => 8
  | 6 => 10
  | 7 => 2
  | 8 => 1
  | _ => 0

private def path20_1 (i : Fin 8) : Fin 20 :=
  match i.val with
  | 0 => 8
  | 1 => 13
  | 2 => 11
  | 3 => 6
  | 4 => 0
  | 5 => 9
  | 6 => 19
  | 7 => 7
  | _ => 0

private theorem witness20_1 (j : Fin 8) :
    OnTerminalPath edges20 0 1 (path20_1 j) := by
  refine ⟨8, vertices20_1, path20_1, rfl, rfl, ?_, ?_, j, rfl⟩
  · change ∀ a b, vertices20_1 a = vertices20_1 b → a = b
    decide
  · decide

private def vertices20_2 (i : Fin 8) : Vertex 20 :=
  match i.val with
  | 0 => 0
  | 1 => 9
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 1
  | _ => 0

private def path20_2 (i : Fin 7) : Fin 20 :=
  match i.val with
  | 0 => 15
  | 1 => 6
  | 2 => 2
  | 3 => 10
  | 4 => 13
  | 5 => 3
  | 6 => 18
  | _ => 0

private theorem witness20_2 (j : Fin 7) :
    OnTerminalPath edges20 0 1 (path20_2 j) := by
  refine ⟨7, vertices20_2, path20_2, rfl, rfl, ?_, ?_, j, rfl⟩
  · change ∀ a b, vertices20_2 a = vertices20_2 b → a = b
    decide
  · decide

private def vertices20_3 (i : Fin 4) : Vertex 20 :=
  match i.val with
  | 0 => 0
  | 1 => 9
  | 2 => 8
  | 3 => 1
  | _ => 0

private def path20_3 (i : Fin 3) : Fin 20 :=
  match i.val with
  | 0 => 15
  | 1 => 0
  | 2 => 16
  | _ => 0

private theorem witness20_3 (j : Fin 3) :
    OnTerminalPath edges20 0 1 (path20_3 j) := by
  refine ⟨3, vertices20_3, path20_3, rfl, rfl, ?_, ?_, j, rfl⟩
  · change ∀ a b, vertices20_3 a = vertices20_3 b → a = b
    decide
  · decide

private theorem allPaths20 (e : Fin 20) : OnTerminalPath edges20 0 1 e := by
  fin_cases e
  · exact witness20_1 4
  · exact witness20_0 1
  · exact witness20_2 2
  · exact witness20_0 4
  · exact witness20_0 5
  · exact witness20_0 0
  · exact witness20_0 2
  · exact witness20_1 7
  · exact witness20_1 0
  · exact witness20_0 6
  · exact witness20_0 8
  · exact witness20_1 2
  · exact witness20_0 3
  · exact witness20_1 1
  · exact witness20_0 9
  · exact witness20_2 0
  · exact witness20_3 2
  · exact witness20_0 7
  · exact witness20_2 6
  · exact witness20_1 6

theorem denominator20 : 39918 ∈ Denominators 20 := by
  refine ⟨(27397 / 39918 : ℚ), ?_, by decide +kernel⟩
  refine ⟨edges20, 0, 1, by decide, allPaths20, voltage20, by decide +kernel, ?_⟩
  decide +kernel

theorem bounds_attained :
    22233 ∈ Denominators 19 ∧ 39918 ∈ Denominators 20 :=
  ⟨denominator19, denominator20⟩

end OMA.S_oeis_a340708.LowerBounds

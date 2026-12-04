import Green

/-!
# Rational voltage certificates for the ten high-tree candidates

Each graph is specified by its actual edge list. The integer Green table
uses vertex zero as a common ground. Lean checks every column and every
unordered and ordered terminal pair, including unused ambient coordinates
in the Kirchhoff equations. The list of ten candidates is supplied by the
independent graph enumeration.
-/

namespace OMA.S_oeis_a340708.HighGraphs

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Canonical graph6 encoding: `I@hYqadgo`. -/
def edges0 (i : Fin 19) : Vertex 19 × Vertex 19 :=
  match i.val with
  | 0 => (2, 3)
  | 1 => (0, 4)
  | 2 => (2, 4)
  | 3 => (1, 5)
  | 4 => (3, 5)
  | 5 => (4, 5)
  | 6 => (1, 6)
  | 7 => (3, 6)
  | 8 => (4, 6)
  | 9 => (1, 7)
  | 10 => (3, 7)
  | 11 => (0, 8)
  | 12 => (2, 8)
  | 13 => (5, 8)
  | 14 => (7, 8)
  | 15 => (0, 9)
  | 16 => (2, 9)
  | 17 => (6, 9)
  | 18 => (7, 9)
  | _ => (0, 0)

private def η0 (i : Fin 10) : Vertex 19 := ⟨i.val, by have := i.isLt; omega⟩

private def W0 (i : Fin 10) (v : Vertex 19) : ℤ :=
  let row : List ℤ := match i.val with
    | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 1 => [0, 18225, 8100, 10125, 7425, 10800, 10800, 10800, 7425, 7425]
    | 2 => [0, 8100, 13500, 9450, 7425, 8100, 8100, 8100, 7425, 7425]
    | 3 => [0, 10125, 9450, 15525, 7425, 10125, 10125, 10125, 7425, 7425]
    | 4 => [0, 7425, 7425, 7425, 11385, 7920, 7920, 6435, 5445, 5445]
    | 5 => [0, 10800, 8100, 10125, 7920, 14760, 8820, 8820, 7920, 6435]
    | 6 => [0, 10800, 8100, 10125, 7920, 8820, 14760, 8820, 6435, 7920]
    | 7 => [0, 10800, 8100, 10125, 6435, 8820, 8820, 14760, 7920, 7920]
    | 8 => [0, 7425, 7425, 7425, 5445, 7920, 6435, 7920, 11385, 5445]
    | 9 => [0, 7425, 7425, 7425, 5445, 6435, 7920, 7920, 5445, 11385]
    | _ => []
  row.getD v.val 0

/-- Every admissible voltage solution at every terminal pair has denominator
at most 495. -/
theorem all_pairs0 : GraphVoltageBound edges0 495 := by
  apply graph_bound_of_integer_table edges0 η0 W0 0 22275 495
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The advertised maximizing labeled pair is (0, 5). -/
theorem maximizing_entry0 :
    tableResistance η0 W0 22275 0 5 = (328 / 495 : ℚ) ∧
    (tableResistance η0 W0 22275 0 5).den = 495 := by
  decide +kernel

/-- Canonical graph6 encoding: `Is_BjX[N?`. -/
def edges1 (i : Fin 20) : Vertex 20 × Vertex 20 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 6)
  | 5 => (2, 6)
  | 6 => (3, 6)
  | 7 => (5, 6)
  | 8 => (1, 7)
  | 9 => (2, 7)
  | 10 => (4, 7)
  | 11 => (5, 7)
  | 12 => (1, 8)
  | 13 => (3, 8)
  | 14 => (4, 8)
  | 15 => (5, 8)
  | 16 => (2, 9)
  | 17 => (3, 9)
  | 18 => (4, 9)
  | 19 => (5, 9)
  | _ => (0, 0)

private def η1 (i : Fin 10) : Vertex 20 := ⟨i.val, by have := i.isLt; omega⟩

private def W1 (i : Fin 10) (v : Vertex 20) : ℤ :=
  let row : List ℤ := match i.val with
    | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 1 => [0, 18225, 7425, 7425, 7425, 10125, 10800, 10800, 10800, 8100]
    | 2 => [0, 7425, 18225, 7425, 7425, 10125, 10800, 10800, 8100, 10800]
    | 3 => [0, 7425, 7425, 18225, 7425, 10125, 10800, 8100, 10800, 10800]
    | 4 => [0, 7425, 7425, 7425, 18225, 10125, 8100, 10800, 10800, 10800]
    | 5 => [0, 10125, 10125, 10125, 10125, 23625, 13500, 13500, 13500, 13500]
    | 6 => [0, 10800, 10800, 10800, 8100, 13500, 21600, 10800, 10800, 10800]
    | 7 => [0, 10800, 10800, 8100, 10800, 13500, 10800, 21600, 10800, 10800]
    | 8 => [0, 10800, 8100, 10800, 10800, 13500, 10800, 10800, 21600, 10800]
    | 9 => [0, 8100, 10800, 10800, 10800, 13500, 10800, 10800, 10800, 21600]
    | _ => []
  row.getD v.val 0

/-- Every admissible voltage solution at every terminal pair has denominator
at most 20. -/
theorem all_pairs1 : GraphVoltageBound edges1 20 := by
  apply graph_bound_of_integer_table edges1 η1 W1 0 40500 20
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The advertised maximizing labeled pair is (0, 1). -/
theorem maximizing_entry1 :
    tableResistance η1 W1 40500 0 1 = (9 / 20 : ℚ) ∧
    (tableResistance η1 W1 40500 0 1).den = 20 := by
  decide +kernel

/-- Canonical graph6 encoding: `I@GZKvcu?`. -/
def edges2 (i : Fin 19) : Vertex 19 × Vertex 19 :=
  match i.val with
  | 0 => (2, 3)
  | 1 => (2, 4)
  | 2 => (3, 5)
  | 3 => (4, 5)
  | 4 => (1, 6)
  | 5 => (2, 6)
  | 6 => (5, 6)
  | 7 => (0, 7)
  | 8 => (3, 7)
  | 9 => (4, 7)
  | 10 => (6, 7)
  | 11 => (0, 8)
  | 12 => (1, 8)
  | 13 => (2, 8)
  | 14 => (5, 8)
  | 15 => (0, 9)
  | 16 => (1, 9)
  | 17 => (3, 9)
  | 18 => (4, 9)
  | _ => (0, 0)

private def η2 (i : Fin 10) : Vertex 19 := ⟨i.val, by have := i.isLt; omega⟩

private def W2 (i : Fin 10) (v : Vertex 19) : ℤ :=
  let row : List ℤ := match i.val with
    | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 1 => [0, 16320, 8480, 7840, 7840, 8480, 9920, 6400, 8320, 8000]
    | 2 => [0, 8480, 15176, 9776, 9776, 9496, 10144, 7424, 8288, 7008]
    | 3 => [0, 7840, 9776, 14536, 8856, 9776, 8864, 8064, 6848, 7808]
    | 4 => [0, 7840, 9776, 8856, 14536, 9776, 8864, 8064, 6848, 7808]
    | 5 => [0, 8480, 9496, 9776, 9776, 15176, 10144, 7424, 8288, 7008]
    | 6 => [0, 9920, 10144, 8864, 8864, 10144, 15296, 8256, 7552, 6912]
    | 7 => [0, 6400, 7424, 8064, 8064, 7424, 8256, 11776, 5312, 5632]
    | 8 => [0, 8320, 8288, 6848, 6848, 8288, 7552, 5312, 11904, 5504]
    | 9 => [0, 8000, 7008, 7808, 7808, 7008, 6912, 5632, 5504, 11584]
    | _ => []
  row.getD v.val 0

/-- Every admissible voltage solution at every terminal pair has denominator
at most 2840. -/
theorem all_pairs2 : GraphVoltageBound edges2 2840 := by
  apply graph_bound_of_integer_table edges2 η2 W2 0 22720 2840
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The advertised maximizing labeled pair is (0, 2). -/
theorem maximizing_entry2 :
    tableResistance η2 W2 22720 0 2 = (1897 / 2840 : ℚ) ∧
    (tableResistance η2 W2 22720 0 2).den = 2840 := by
  decide +kernel

/-- Canonical graph6 encoding: `I?MkRdU{?`. -/
def edges3 (i : Fin 19) : Vertex 19 × Vertex 19 :=
  match i.val with
  | 0 => (2, 4)
  | 1 => (3, 4)
  | 2 => (0, 5)
  | 3 => (2, 5)
  | 4 => (4, 5)
  | 5 => (0, 6)
  | 6 => (4, 6)
  | 7 => (1, 7)
  | 8 => (2, 7)
  | 9 => (3, 7)
  | 10 => (6, 7)
  | 11 => (1, 8)
  | 12 => (3, 8)
  | 13 => (5, 8)
  | 14 => (6, 8)
  | 15 => (0, 9)
  | 16 => (1, 9)
  | 17 => (2, 9)
  | 18 => (3, 9)
  | _ => (0, 0)

private def η3 (i : Fin 10) : Vertex 19 := ⟨i.val, by have := i.isLt; omega⟩

private def W3 (i : Fin 10) (v : Vertex 19) : ℤ :=
  let row : List ℤ := match i.val with
    | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 1 => [0, 17097, 8349, 9210, 7782, 6525, 7044, 10425, 9969, 8664]
    | 2 => [0, 8349, 14137, 8586, 9297, 7821, 6644, 9429, 7850, 7768]
    | 3 => [0, 9210, 8586, 14808, 9369, 6870, 7212, 9954, 9525, 8151]
    | 4 => [0, 7782, 9297, 9369, 14130, 7905, 7716, 8541, 8193, 6612]
    | 5 => [0, 6525, 7821, 6870, 7905, 11385, 5544, 6690, 7581, 5304]
    | 6 => [0, 7044, 6644, 7212, 7716, 5544, 11464, 8091, 7816, 5225]
    | 7 => [0, 10425, 9429, 9954, 8541, 6690, 8091, 15033, 8790, 7452]
    | 8 => [0, 9969, 7850, 9525, 8193, 7581, 7816, 8790, 14281, 6836]
    | 9 => [0, 8664, 7768, 8151, 6612, 5304, 5225, 7452, 6836, 11704]
    | _ => []
  row.getD v.val 0

/-- Every admissible voltage solution at every terminal pair has denominator
at most 22233. -/
theorem all_pairs3 : GraphVoltageBound edges3 22233 := by
  apply graph_bound_of_integer_table edges3 η3 W3 0 22233 22233
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The advertised maximizing labeled pair is (0, 2). -/
theorem maximizing_entry3 :
    tableResistance η3 W3 22233 0 2 = (14137 / 22233 : ℚ) ∧
    (tableResistance η3 W3 22233 0 2).den = 22233 := by
  decide +kernel

/-- Canonical graph6 encoding: `I_Kta\obG`. -/
def edges4 (i : Fin 19) : Vertex 19 × Vertex 19 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (2, 4)
  | 2 => (3, 4)
  | 3 => (2, 5)
  | 4 => (3, 5)
  | 5 => (0, 6)
  | 6 => (2, 6)
  | 7 => (3, 6)
  | 8 => (1, 7)
  | 9 => (4, 7)
  | 10 => (5, 7)
  | 11 => (6, 7)
  | 12 => (1, 8)
  | 13 => (2, 8)
  | 14 => (3, 8)
  | 15 => (0, 9)
  | 16 => (4, 9)
  | 17 => (5, 9)
  | 18 => (8, 9)
  | _ => (0, 0)

private def η4 (i : Fin 10) : Vertex 19 := ⟨i.val, by have := i.isLt; omega⟩

private def W4 (i : Fin 10) (v : Vertex 19) : ℤ :=
  let row : List ℤ := match i.val with
    | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 1 => [0, 12480, 6240, 6240, 6240, 6240, 4992, 7488, 7488, 4992]
    | 2 => [0, 6240, 15432, 9816, 10464, 10464, 8544, 8928, 9792, 7680]
    | 3 => [0, 6240, 9816, 15432, 10464, 10464, 8544, 8928, 9792, 7680]
    | 4 => [0, 6240, 10464, 10464, 15432, 9816, 7680, 9792, 8928, 8544]
    | 5 => [0, 6240, 10464, 10464, 9816, 15432, 7680, 9792, 8928, 8544]
    | 6 => [0, 4992, 8544, 8544, 7680, 7680, 11904, 8064, 6912, 5568]
    | 7 => [0, 7488, 8928, 8928, 9792, 9792, 8064, 14400, 8064, 6912]
    | 8 => [0, 7488, 9792, 9792, 8928, 8928, 6912, 8064, 14400, 8064]
    | 9 => [0, 4992, 7680, 7680, 8544, 8544, 5568, 6912, 8064, 11904]
    | _ => []
  row.getD v.val 0

/-- Every admissible voltage solution at every terminal pair has denominator
at most 936. -/
theorem all_pairs4 : GraphVoltageBound edges4 936 := by
  apply graph_bound_of_integer_table edges4 η4 W4 0 22464 936
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The advertised maximizing labeled pair is (0, 2). -/
theorem maximizing_entry4 :
    tableResistance η4 W4 22464 0 2 = (643 / 936 : ℚ) ∧
    (tableResistance η4 W4 22464 0 2).den = 936 := by
  decide +kernel

/-- Canonical graph6 encoding: `I?MI\ds{?`. -/
def edges5 (i : Fin 19) : Vertex 19 × Vertex 19 :=
  match i.val with
  | 0 => (2, 4)
  | 1 => (3, 4)
  | 2 => (0, 5)
  | 3 => (4, 5)
  | 4 => (1, 6)
  | 5 => (4, 6)
  | 6 => (5, 6)
  | 7 => (0, 7)
  | 8 => (2, 7)
  | 9 => (3, 7)
  | 10 => (6, 7)
  | 11 => (1, 8)
  | 12 => (2, 8)
  | 13 => (3, 8)
  | 14 => (5, 8)
  | 15 => (0, 9)
  | 16 => (1, 9)
  | 17 => (2, 9)
  | 18 => (3, 9)
  | _ => (0, 0)

private def η5 (i : Fin 10) : Vertex 19 := ⟨i.val, by have := i.isLt; omega⟩

private def W5 (i : Fin 10) (v : Vertex 19) : ℤ :=
  let row : List ℤ := match i.val with
    | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 1 => [0, 17024, 8512, 8512, 8512, 7168, 9856, 6720, 10304, 8512]
    | 2 => [0, 8512, 14256, 8656, 9456, 6784, 8128, 7760, 9552, 7856]
    | 3 => [0, 8512, 8656, 14256, 9456, 6784, 8128, 7760, 9552, 7856]
    | 4 => [0, 8512, 9456, 9456, 14856, 8384, 9728, 7160, 8952, 6856]
    | 5 => [0, 7168, 6784, 6784, 8384, 11776, 8192, 5440, 8128, 5184]
    | 6 => [0, 9856, 8128, 8128, 9728, 8192, 14464, 7680, 8576, 6528]
    | 7 => [0, 6720, 7760, 7760, 7160, 5440, 7680, 11400, 6920, 5560]
    | 8 => [0, 10304, 9552, 9552, 8952, 8128, 8576, 6920, 14984, 7352]
    | 9 => [0, 8512, 7856, 7856, 6856, 5184, 6528, 5560, 7352, 11656]
    | _ => []
  row.getD v.val 0

/-- Every admissible voltage solution at every terminal pair has denominator
at most 2800. -/
theorem all_pairs5 : GraphVoltageBound edges5 2800 := by
  apply graph_bound_of_integer_table edges5 η5 W5 0 22400 2800
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The advertised maximizing labeled pair is (0, 4). -/
theorem maximizing_entry5 :
    tableResistance η5 W5 22400 0 4 = (1857 / 2800 : ℚ) ∧
    (tableResistance η5 W5 22400 0 4).den = 2800 := by
  decide +kernel

/-- Canonical graph6 encoding: `Is`b?{]]?`. -/
def edges6 (i : Fin 20) : Vertex 20 × Vertex 20 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 5)
  | 5 => (2, 5)
  | 6 => (1, 6)
  | 7 => (2, 6)
  | 8 => (3, 7)
  | 9 => (4, 7)
  | 10 => (5, 7)
  | 11 => (6, 7)
  | 12 => (3, 8)
  | 13 => (4, 8)
  | 14 => (5, 8)
  | 15 => (6, 8)
  | 16 => (1, 9)
  | 17 => (2, 9)
  | 18 => (3, 9)
  | 19 => (4, 9)
  | _ => (0, 0)

private def η6 (i : Fin 10) : Vertex 20 := ⟨i.val, by have := i.isLt; omega⟩

private def W6 (i : Fin 10) (v : Vertex 20) : ℤ :=
  let row : List ℤ := match i.val with
    | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 1 => [0, 18432, 8192, 7168, 7168, 11264, 11264, 9216, 9216, 10240]
    | 2 => [0, 8192, 18432, 7168, 7168, 11264, 11264, 9216, 9216, 10240]
    | 3 => [0, 7168, 7168, 18432, 8192, 9216, 9216, 11264, 11264, 10240]
    | 4 => [0, 7168, 7168, 8192, 18432, 9216, 9216, 11264, 11264, 10240]
    | 5 => [0, 11264, 11264, 9216, 9216, 22528, 12288, 13312, 13312, 10240]
    | 6 => [0, 11264, 11264, 9216, 9216, 12288, 22528, 13312, 13312, 10240]
    | 7 => [0, 9216, 9216, 11264, 11264, 13312, 13312, 22528, 12288, 10240]
    | 8 => [0, 9216, 9216, 11264, 11264, 13312, 13312, 12288, 22528, 10240]
    | 9 => [0, 10240, 10240, 10240, 10240, 10240, 10240, 10240, 10240, 20480]
    | _ => []
  row.getD v.val 0

/-- Every admissible voltage solution at every terminal pair has denominator
at most 20. -/
theorem all_pairs6 : GraphVoltageBound edges6 20 := by
  apply graph_bound_of_integer_table edges6 η6 W6 0 40960 20
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The advertised maximizing labeled pair is (0, 1). -/
theorem maximizing_entry6 :
    tableResistance η6 W6 40960 0 1 = (9 / 20 : ℚ) ∧
    (tableResistance η6 W6 40960 0 1).den = 20 := by
  decide +kernel

/-- Canonical graph6 encoding: `I?`Llhw]?`. -/
def edges7 (i : Fin 19) : Vertex 19 × Vertex 19 :=
  match i.val with
  | 0 => (0, 4)
  | 1 => (1, 5)
  | 2 => (4, 5)
  | 3 => (0, 6)
  | 4 => (2, 6)
  | 5 => (3, 6)
  | 6 => (5, 6)
  | 7 => (0, 7)
  | 8 => (2, 7)
  | 9 => (3, 7)
  | 10 => (5, 7)
  | 11 => (1, 8)
  | 12 => (2, 8)
  | 13 => (3, 8)
  | 14 => (4, 8)
  | 15 => (1, 9)
  | 16 => (2, 9)
  | 17 => (3, 9)
  | 18 => (4, 9)
  | _ => (0, 0)

private def η7 (i : Fin 10) : Vertex 19 := ⟨i.val, by have := i.isLt; omega⟩

private def W7 (i : Fin 10) (v : Vertex 19) : ℤ :=
  let row : List ℤ := match i.val with
    | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 1 => [0, 18432, 9216, 9216, 8192, 10240, 7168, 7168, 11264, 11264]
    | 2 => [0, 9216, 14464, 8832, 6912, 7936, 7808, 7808, 9856, 9856]
    | 3 => [0, 9216, 8832, 14464, 6912, 7936, 7808, 7808, 9856, 9856]
    | 4 => [0, 8192, 6912, 6912, 11776, 7680, 5376, 5376, 8448, 8448]
    | 5 => [0, 10240, 7936, 7936, 7680, 13824, 7424, 7424, 8448, 8448]
    | 6 => [0, 7168, 7808, 7808, 5376, 7424, 11392, 5760, 7040, 7040]
    | 7 => [0, 7168, 7808, 7808, 5376, 7424, 5760, 11392, 7040, 7040]
    | 8 => [0, 11264, 9856, 9856, 8448, 8448, 7040, 7040, 15488, 9856]
    | 9 => [0, 11264, 9856, 9856, 8448, 8448, 7040, 7040, 9856, 15488]
    | _ => []
  row.getD v.val 0

/-- Every admissible voltage solution at every terminal pair has denominator
at most 176. -/
theorem all_pairs7 : GraphVoltageBound edges7 176 := by
  apply graph_bound_of_integer_table edges7 η7 W7 0 22528 176
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The advertised maximizing labeled pair is (0, 2). -/
theorem maximizing_entry7 :
    tableResistance η7 W7 22528 0 2 = (113 / 176 : ℚ) ∧
    (tableResistance η7 W7 22528 0 2).den = 176 := by
  decide +kernel

/-- Canonical graph6 encoding: `J?DKPladNO?`. -/
def edges8 (i : Fin 20) : Vertex 20 × Vertex 20 :=
  match i.val with
  | 0 => (3, 4)
  | 1 => (1, 5)
  | 2 => (4, 5)
  | 3 => (0, 6)
  | 4 => (4, 6)
  | 5 => (2, 7)
  | 6 => (3, 7)
  | 7 => (5, 7)
  | 8 => (6, 7)
  | 9 => (1, 8)
  | 10 => (2, 8)
  | 11 => (6, 8)
  | 12 => (0, 9)
  | 13 => (3, 9)
  | 14 => (5, 9)
  | 15 => (8, 9)
  | 16 => (0, 10)
  | 17 => (1, 10)
  | 18 => (2, 10)
  | 19 => (4, 10)
  | _ => (0, 0)

private def η8 (i : Fin 11) : Vertex 20 := ⟨i.val, by have := i.isLt; omega⟩

private def W8 (i : Fin 11) (v : Vertex 20) : ℤ :=
  let row : List ℤ := match i.val with
    | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 1 => [0, 30450, 16098, 14226, 14964, 18282, 11970, 15144, 17772, 12570, 15378]
    | 2 => [0, 16098, 30432, 14946, 14526, 15234, 12660, 18318, 17796, 11994, 15264]
    | 3 => [0, 14226, 14946, 30660, 17940, 16572, 12750, 18732, 14328, 15390, 11778]
    | 4 => [0, 14964, 14526, 17940, 25678, 17196, 13866, 15882, 13904, 12260, 13792]
    | 5 => [0, 18282, 15234, 16572, 17196, 26979, 12555, 17835, 15189, 14685, 12678]
    | 6 => [0, 11970, 12660, 12750, 13866, 12555, 20535, 14625, 13731, 9759, 9624]
    | 7 => [0, 15144, 18318, 18732, 15882, 17835, 14625, 27357, 15261, 12957, 12336]
    | 8 => [0, 17772, 17796, 14328, 13904, 15189, 13731, 15261, 25759, 13819, 12368]
    | 9 => [0, 12570, 11994, 15390, 12260, 14685, 9759, 12957, 13819, 20953, 9206]
    | 10 => [0, 15378, 15264, 11778, 13792, 12678, 9624, 12336, 12368, 9206, 21088]
    | _ => []
  row.getD v.val 0

/-- Every admissible voltage solution at every terminal pair has denominator
at most 39918. -/
theorem all_pairs8 : GraphVoltageBound edges8 39918 := by
  apply graph_bound_of_integer_table edges8 η8 W8 0 39918 39918
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The advertised maximizing labeled pair is (0, 8). -/
theorem maximizing_entry8 :
    tableResistance η8 W8 39918 0 8 = (25759 / 39918 : ℚ) ∧
    (tableResistance η8 W8 39918 0 8).den = 39918 := by
  decide +kernel

/-- Canonical graph6 encoding: `J?CdQlgdMW?`. -/
def edges9 (i : Fin 20) : Vertex 20 × Vertex 20 :=
  match i.val with
  | 0 => (3, 4)
  | 1 => (2, 5)
  | 2 => (0, 6)
  | 3 => (2, 6)
  | 4 => (4, 6)
  | 5 => (1, 7)
  | 6 => (3, 7)
  | 7 => (5, 7)
  | 8 => (6, 7)
  | 9 => (1, 8)
  | 10 => (2, 8)
  | 11 => (4, 8)
  | 12 => (0, 9)
  | 13 => (3, 9)
  | 14 => (5, 9)
  | 15 => (8, 9)
  | 16 => (0, 10)
  | 17 => (1, 10)
  | 18 => (4, 10)
  | 19 => (5, 10)
  | _ => (0, 0)

private def η9 (i : Fin 11) : Vertex 20 := ⟨i.val, by have := i.isLt; omega⟩

private def W9 (i : Fin 11) (v : Vertex 20) : ℤ :=
  let row : List ℤ := match i.val with
    | 0 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    | 1 => [0, 31050, 15525, 15525, 15525, 15525, 12420, 18630, 18630, 12420, 15525]
    | 2 => [0, 15525, 30753, 14607, 15192, 17883, 15453, 15867, 18558, 12762, 12150]
    | 3 => [0, 15525, 14607, 30753, 17883, 15192, 12762, 18558, 15867, 15453, 12150]
    | 4 => [0, 15525, 15192, 17883, 25878, 14217, 14127, 15438, 17232, 12333, 13905]
    | 5 => [0, 15525, 17883, 15192, 14217, 25878, 12333, 17232, 15438, 14127, 13905]
    | 6 => [0, 12420, 15453, 12762, 14127, 12333, 21153, 14667, 12873, 9492, 9720]
    | 7 => [0, 18630, 15867, 18558, 15438, 17232, 14667, 27363, 15702, 12873, 12825]
    | 8 => [0, 18630, 18558, 15867, 17232, 15438, 12873, 15702, 27363, 14667, 12825]
    | 9 => [0, 12420, 12762, 15453, 12333, 14127, 9492, 12873, 14667, 21153, 9720]
    | 10 => [0, 15525, 12150, 12150, 13905, 13905, 9720, 12825, 12825, 9720, 20925]
    | _ => []
  row.getD v.val 0

/-- Every admissible voltage solution at every terminal pair has denominator
at most 13455. -/
theorem all_pairs9 : GraphVoltageBound edges9 13455 := by
  apply graph_bound_of_integer_table edges9 η9 W9 0 40365 13455
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The advertised maximizing labeled pair is (0, 4). -/
theorem maximizing_entry9 :
    tableResistance η9 W9 40365 0 4 = (8626 / 13455 : ℚ) ∧
    (tableResistance η9 W9 40365 0 4).den = 13455 := by
  decide +kernel

end OMA.S_oeis_a340708.HighGraphs

import DegreeParts.Part13V8D0Rows3Data

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part13

set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem node_8_0_29 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 3 (rowBits 8 144679259067370556) (![4, 4, 1, 1, 1, 2, 2, 2] : Fin 8 → ℕ) = true := by
  decide +kernel

end Part13
end OMA.S_oeis_a340708.Tree

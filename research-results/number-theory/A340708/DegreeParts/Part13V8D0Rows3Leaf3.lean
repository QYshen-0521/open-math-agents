import DegreeParts.Part13V8D0Rows3Data

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part13

set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem node_8_0_3 : guardedRows degrees_8_0 (fun A => decide (storedTree A ≤ (720:ℤ))) 5 3 (rowBits 8 13003070750) (![4, 3, 1, 0, 1, 3, 3, 3] : Fin 8 → ℕ) = true := by
  decide +kernel

end Part13
end OMA.S_oeis_a340708.Tree

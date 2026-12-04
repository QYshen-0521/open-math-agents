import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part12

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def degrees_6_0 : Fin 6 → ℕ := ![4, 4, 4, 4, 4, 4]

theorem rows_6_0 : treeRows 432 degrees_6_0 = true := by decide +kernel

end Part12
end OMA.S_oeis_a340708.Tree

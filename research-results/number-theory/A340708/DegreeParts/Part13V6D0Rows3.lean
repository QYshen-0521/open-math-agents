import PartitionRows

namespace OMA.S_oeis_a340708.Tree

open Canonical
namespace Part13

set_option maxRecDepth 150000
set_option maxHeartbeats 0

def degrees_6_0 : Fin 6 → ℕ := ![5, 5, 4, 4, 4, 4]

theorem rows_6_0 : treeRows 720 degrees_6_0 = true := by decide +kernel

end Part13
end OMA.S_oeis_a340708.Tree

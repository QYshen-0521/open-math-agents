import ScanReduction

namespace OMA.S_oeis_a340708.Tree

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem scan_six : checkTreeBound 6 16 = true := by decide +kernel
theorem scan_eight : checkTreeBound 8 45 = true := by decide +kernel

end OMA.S_oeis_a340708.Tree

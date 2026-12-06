import A121571.Pages

namespace DistinctFourth

def denseWord : ℕ := 2^4096-1

def benchShifts : ℕ → Bool
  | 0 => true
  | i+1 => (shiftPage (fun _ => denseWord) i 2 == denseWord) && benchShifts i

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option profiler true
theorem bench : benchShifts 4096 = true := by decide +kernel

#print axioms bench
end DistinctFourth

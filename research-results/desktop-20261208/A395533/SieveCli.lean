import SieveCore

def main (args : List String) : IO UInt32 := do
  let cap := ((args[0]?.getD "5591723860").toNat?).getD 5591723860
  let width := ((args[1]?.getD "1048576").toNat?).getD 1048576
  if width = 0 then return 2
  let count := (cap-1+width-1)/width
  let answer := SigmaSieve.blocks cap width count 1
  IO.println s!"stop={cap} width={width} count={count} clean={answer}"
  return if answer then 0 else 1

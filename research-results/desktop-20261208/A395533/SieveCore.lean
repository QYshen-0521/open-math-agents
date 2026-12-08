namespace SigmaSieve

def mark (a : Nat) : Nat → Nat → Array Bool → Array Bool
  | 0, _, flags => flags
  | count+1, j, flags => mark a count (j+a) (flags.setIfInBounds j true)

def addRow (lo hi a : Nat) (f : Array Bool) : Array Bool :=
  let start := max a ((lo+a-1)/a)
  let stop := min (2*a) ((hi-1)/a)
  mark a (stop+1-start) (a*start-lo) f

def rows (lo hi : Nat) : Nat → Nat → Array Bool → Array Bool
  | 0, _, f => f
  | c+1, a, f => rows lo hi c (a+1) (addRow lo hi a f)

def table (lo hi : Nat) : Array Bool :=
  rows lo hi (Nat.sqrt (hi-1)) 1 (Array.replicate (hi-lo) false)

def clean (f : Array Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | c+1, i, free =>
    if f[i]? = some true then
      if free=0 then false else clean f c (i+1) (free-1)
    else clean f c (i+1) 12

def blockOK (lo hi : Nat) : Bool := clean (table lo (hi+12)) (hi+12-lo) 0 12

def blocks (stop width : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | c+1, lo => if lo ≥ stop then true else
    if blockOK lo (min stop (lo+width)) then blocks stop width c (lo+width) else false

end SigmaSieve

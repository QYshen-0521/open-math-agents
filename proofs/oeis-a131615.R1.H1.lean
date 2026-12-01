import OMAReductions.R_oeis_a131615_R1

/-!
# Decimal digit 7 in the first billion powers of 3

The packed BCD arithmetic, soundness proof, and interval composition are taken from
@TerryFYL's digit-nine checker in upstream PR #142552 (commit
2c36011962805f5f36180daf52ca2eb88af2acac), via @woud420's digit-eight
adaptation in PR #164307. A decimal digit is seven exactly when all three low bits are set.
The lemma `hits_cons` proves this detector, and each certificate recomputes
the actual power residues in the kernel. A hexadecimal precision digit v selects
60 + 12v decimal places for the corresponding lane.
-/

namespace SevenDigits

def flags (u h b z : ℕ) : ℕ := (((z ^^^ h ^^^ b) >>> 4) &&& u)
def raw (u a b c : ℕ) : ℕ :=
  let h := a + 6*u
  let z := h+b+c
  z-6*(u-flags u h b z)

theorem split_and (v u : ℕ) :
    v &&& (16*u+1) = 16*((v>>>4) &&& u)+v%2 := by
  let t := v &&& (16*u+1)
  have hi : t / 16 = (v>>>4) &&& u := by
    have sh : t >>> 4 = t / 16 := Nat.shiftRight_eq_div_pow t 4
    rw [←sh]
    change (v &&& (16*u+1)) >>> 4 = _
    rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow (16*u+1)]
    congr 1
    omega
  have low : t % 16 = v%2 := by
    change (v &&& (16*u+1)) % 2^4 = _
    rw [Nat.and_mod_two_pow]
    have e : (16*u+1)%2^4=1 := by omega
    rw [e,Nat.and_one_is_mod]
    omega
  have join := Nat.mod_add_div t 16
  change t = _
  omega

private theorem xor_carry (H b c : ℕ) (hc : c ≤ 1) :
    ((H+b+c) ^^^ H ^^^ b)%2=c := by
  change ((H+b+c) ^^^ H ^^^ b)%2^1=c
  rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow]
  norm_num
  have hH : H%2=0 ∨ H%2=1 := by omega
  have hb : b%2=0 ∨ b%2=1 := by omega
  have cz : c=0 ∨ c=1 := by omega
  have es : (H+b+c)%2=(H%2+b%2+c)%2 := by omega
  rw [es]
  rcases hH with hH|hH <;> rcases hb with hb|hb <;> rcases cz with rfl|rfl <;>
    simp [hH,hb]

/-- Peeling the low nibble recovers exactly one decimal addition and its carry. -/
theorem raw_cons (u a b x y c : ℕ) (hx : x < 10) (hy : y < 10) (hc : c ≤ 1) :
    raw (16*u+1) (16*a+x) (16*b+y) c =
      16*raw u a b ((x+y+c)/10)+(x+y+c)%10 := by
  let H := a+6*u
  let carry := (x+y+c)/10
  let Z := H+b+carry
  let low := (x+y+c+6)%16
  have cs : carry ≤ 1 := by dsimp [carry]; omega
  have eqc : (x+y+c+6)/16=carry := by dsimp [carry]; omega
  have llo : low<16 := Nat.mod_lt _ (by decide)
  have hH : 16*a+x+6*(16*u+1)=16*H+(x+6) := by dsimp [H];ring
  have hZ : 16*H+(x+6)+(16*b+y)+c=16*Z+low := by
    dsimp [Z,low]; omega
  have shi (w d : ℕ) (hd : d < 16) : (16*w+d) >>> 4=w := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have f : flags (16*u+1) (16*H+(x+6)) (16*b+y) (16*Z+low) =
      16*flags u H b Z + carry := by
    unfold flags
    rw [Nat.shiftRight_xor_distrib,Nat.shiftRight_xor_distrib,shi _ _ llo,
      shi _ _ (by omega),shi _ _ (by omega),split_and]
    rw [xor_carry H b carry cs]
  have fl : flags u H b Z ≤ u := Nat.and_le_right
  have d : (16*u+1)-(16*flags u H b Z+carry) = 16*(u-flags u H b Z)+(1-carry) := by omega
  have big : 6*(u-flags u H b Z) ≤ Z := by dsimp [Z,H]; omega
  have small : low=6*(1-carry)+(x+y+c)%10 := by dsimp [low,carry];omega
  dsimp only [raw]
  rw [hH,hZ,f,d]
  change 16*Z+low-6*(16*(u-flags u H b Z)+(1-carry)) =
    16*(Z-6*(u-flags u H b Z))+(x+y+c)%10
  omega

def ones : ℕ → ℕ
  | 0 => 0
  | d+1 => 16*ones d+1

def encode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, a => 16*encode d (a/10)+a%10

theorem encode_lt (d a : ℕ) : encode d a < 16^d := by
  induction d generalizing a with
  | zero => simp [encode]
  | succ d ih =>
    have := ih (a/10)
    simp only [encode,pow_succ]
    omega

theorem ones_add (d j : ℕ) : ones (d+j) = 16^d * ones j + ones d := by
  induction d with
  | zero => simp [ones]
  | succ d ih =>
    rw [Nat.succ_add,ones,ih,ones,pow_succ]
    ring

theorem raw_chunk (d u A B a b c : ℕ) (ha : a < 10^d) (hb : b < 10^d) (hc : c ≤ 1) :
    raw (16^d*u+ones d) (16^d*A+encode d a) (16^d*B+encode d b) c =
    16^d*raw u A B ((a+b+c)/10^d)+encode d (a+b+c) := by
  induction d generalizing a b c with
  | zero =>
    have za : a=0 := by simpa using ha
    have zb : b=0 := by simpa using hb
    simp [za,zb,encode,ones]
  | succ d ih =>
    have ha' : a/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    have hb' : b/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hb)
    let k := (a%10+b%10+c)/10
    have hk : k ≤ 1 := by dsimp [k];omega
    have carry : a/10+b/10+k = (a+b+c)/10 := by dsimp [k];omega
    have unit : (a%10+b%10+c)%10 = (a+b+c)%10 := by omega
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode]
    rw [aux,aux,aux,raw_cons _ _ _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hc]
    change 16*raw (16^d*u+ones d) (16^d*A+encode d (a/10)) (16^d*B+encode d (b/10)) k + _ = _
    rw [ih _ _ _ ha' hb' hk,carry,unit,Nat.div_div_eq_div_mul]
    rw [show 10*10^d=10^(d+1) by ring,pow_succ (16:ℕ)]
    ring

end SevenDigits

namespace SevenDigits
def lane (d : ℕ) := 16^(d+1)
def keep (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lane d * keep d n + (16^d-1)
def pack (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => lane d*pack d xs+encode d x
def sizeU (d n : ℕ) := ones ((d+1)*n)

private theorem shift_s (n A a : ℕ) (ha : a<2^n) : (2^n*A+a)>>>n=A := by
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity : 0<2^n),
    Nat.div_eq_of_lt ha,Nat.add_zero]

theorem and_split (n A B a b : ℕ) (ha:a<2^n) (hb:b<2^n) :
    (2^n*A+a) &&& (2^n*B+b) = 2^n*(A &&& B)+(a &&& b) := by
  let t := (2^n*A+a) &&& (2^n*B+b)
  have hi : t / 2^n = A &&& B := by
    rw [←Nat.shiftRight_eq_div_pow]
    dsimp only [t]
    rw [Nat.shiftRight_and_distrib,shift_s _ _ _ ha,shift_s _ _ _ hb]
  have lo : t % 2^n = a &&& b := by
    dsimp only [t]
    rw [Nat.and_mod_two_pow]
    simp [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  have h := Nat.mod_add_div t (2^n)
  rw [hi,lo,add_comm] at h
  exact h.symm

theorem encode_mod (d a : ℕ) : encode d (a%(10^d)) = encode d a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    have h1 : (a%10^(d+1))/10 = (a/10)%(10^d) := by
      rw [pow_succ,Nat.mul_comm (10^d), Nat.mod_mul_right_div_self]
    have h2 : a%10^(d+1)%10=a%10 := Nat.mod_mod_of_dvd _ (by rw [pow_succ]; exact dvd_mul_left ..)
    simp only [encode,h1,h2,ih]

theorem encode_small (d a : ℕ) (ha : a < 10^d) : encode (d+1) a = encode d a := by
  induction d generalizing a with
  | zero =>
    have za : a=0 := by simpa using ha
    subst a
    rfl
  | succ d ih =>
    have lt : a/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change 16*encode (d+1) (a/10) + a%10 = 16*encode d (a/10) + a%10
    rw [ih _ lt]

theorem encode_low (d a : ℕ) : encode (d+1) a % 16^d = encode d a := by
  induction d generalizing a with
  | zero => simp [encode] <;> omega
  | succ d ih =>
    change (16*encode (d+1) (a/10) + a%10) % 16^(d+1) = 16*encode d (a/10) + a%10
    have lt : a%10<16 := by omega
    have mod : (a%10)%16=a%10 := Nat.mod_eq_of_lt lt
    have div : (a%10)/16=0 := Nat.div_eq_of_lt lt
    let w := encode (d+1) (a/10)
    have lo : (16*w+a%10)%16=a%10 := by omega
    have hi : (16*w+a%10)/16=w := by omega
    rw [pow_succ,Nat.mul_comm (16^d),Nat.mod_mul,lo,hi]
    change a%10+16*(encode (d+1) (a/10)%16^d)=_
    rw [ih]
    omega

def addPack (d n a b : ℕ) : ℕ := raw (sizeU d n) a b 0 &&& keep d n

theorem add_cons (d n A B a b : ℕ) (ha : a<10^d) (hb : b<10^d) :
    addPack d (n+1) (lane d*A+encode d a) (lane d*B+encode d b) =
      lane d * addPack d n A B + encode d (a+b) := by
  have cap : 0<10^d := by positivity
  have a1 : a<10^(d+1) := by rw [pow_succ];omega
  have b1 : b<10^(d+1) := by rw [pow_succ];omega
  have small : (a+b+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have rep : sizeU d (n+1) = lane d*sizeU d n+ones (d+1) := by
    unfold sizeU lane; rw [Nat.mul_succ, Nat.add_comm ((d+1)*n),ones_add]
  have sh : lane d=2^(4*(d+1)) := by rw [pow_mul];rfl
  have enc := encode_lt (d+1) (a+b)
  have low : 16^d-1<lane d := by dsimp [lane];rw [pow_succ];omega
  simp only [addPack,rep,keep,lane]
  rw [←encode_small d a ha,←encode_small d b hb,
    raw_chunk (d+1) _ A B a b 0 a1 b1 (by decide),small,Nat.add_zero]
  change (lane d*raw (sizeU d n) A B 0 + encode (d+1) (a+b)) &&&
    (lane d*keep d n+(16^d-1)) = lane d*(raw (sizeU d n) A B 0 &&& keep d n) + encode d (a+b)
  rw [sh, and_split _ _ _ _ _ (by simpa only [←sh,lane] using enc) (by rwa [←sh])]
  congr 1
  have bin : 16^d=2^(4*d) := by rw [pow_mul];rfl
  rw [bin,Nat.and_two_pow_sub_one_eq_mod,←bin,encode_low]


theorem add_cons_any (d n A B a b : ℕ) :
    addPack d (n+1) (lane d*A+encode d a) (lane d*B+encode d b) =
      lane d * addPack d n A B + encode d (a+b) := by
  have pos : 0<10^d := by positivity
  have h := add_cons d n A B (a%(10^d)) (b%(10^d)) (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
  rw [encode_mod,encode_mod] at h
  rw [←encode_mod d (a%(10^d)+b%(10^d)),←Nat.add_mod,encode_mod] at h
  exact h

theorem add_rows (d : ℕ) (xs ys : List ℕ) (h : xs.length = ys.length) :
    addPack d xs.length (pack d xs) (pack d ys) = pack d (xs.zipWith (·+·) ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [pack,addPack,keep]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have hh : xs.length=ys.length := by simpa using h
      simp only [List.length_cons,pack,List.zipWith_cons_cons]
      rw [add_cons_any, ih ys hh]

theorem triple_rows (d : ℕ) (xs : List ℕ) :
    addPack d xs.length (pack d xs) (addPack d xs.length (pack d xs) (pack d xs)) =
      pack d (xs.map (3*·)) := by
  rw [add_rows d xs xs rfl,add_rows d xs _ (by simp)]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.zipWith_cons_cons,List.map_cons,ih];congr 1 <;> omega
end SevenDigits

namespace SevenDigits

def hits (u x : ℕ) := ((x &&& (x>>>1)) &&& (x>>>2)) &&& u
def marks : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => 16*marks d (x/10)+(if x%10=7 then 1 else 0)

theorem hits_cons (u A b : ℕ) (hb:b<10) :
    hits (16*u+1) (16*A+b) = 16*hits u A + if b=7 then 1 else 0 := by
  let x := 16 * A + b
  have hx : x >>> 4 = A := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have mid (n : ℕ) : (x >>> n) >>> 4 = A >>> n := by
    rw [←hx, ←Nat.shiftRight_add, ←Nat.shiftRight_add, Nat.add_comm]
  have h0 : x % 2 = b % 2 := by dsimp [x]; omega
  have h1 : (x >>> 1) % 2 = b / 2 % 2 := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have h2 : (x >>> 2) % 2 = b / 4 % 2 := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have lo : ((x &&& (x >>> 1)) &&& (x >>> 2)) % 2 = if b = 7 then 1 else 0 := by
    change ((x &&& (x >>> 1)) &&& (x >>> 2)) % 2^1 = _
    rw [Nat.and_mod_two_pow, Nat.and_mod_two_pow]
    change ((x%2 &&& ((x>>>1)%2)) &&& ((x>>>2)%2)) = _
    rw [h0, h1, h2]
    interval_cases b <;> decide
  change ((x &&& (x>>>1)) &&& (x>>>2)) &&& (16*u+1) = _
  rw [split_and, Nat.shiftRight_and_distrib, Nat.shiftRight_and_distrib, mid, mid, hx, lo]
  rfl

theorem hits_chunk (d u A a : ℕ) :
    hits (16^d*u+ones d) (16^d*A+encode d a) = 16^d*hits u A+marks d a := by
  induction d generalizing a with
  | zero => simp [ones,encode,marks]
  | succ d ih =>
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode,marks]
    rw [aux,aux,hits_cons _ _ _ (Nat.mod_lt _ (by decide)),ih,pow_succ]
    ring

theorem mark_lt (d a : ℕ) : marks d a < 16^d := by
  induction d generalizing a with
  | zero => simp [marks]
  | succ d ih =>
    have h := ih (a/10)
    simp only [marks,pow_succ]
    split <;> omega

theorem mark_small (d a : ℕ) (ha:a<10^d) : marks (d+1) a=marks d a := by
  induction d generalizing a with
  | zero =>
    have z : a=0 := by simpa using ha
    subst a;rfl
  | succ d ih =>
    have h : a/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change 16*marks (d+1) (a/10)+_=16*marks d (a/10)+_
    rw [ih _ h]

theorem mark_witness (d a : ℕ) (h : marks d a ≠ 0) :
    ∃ j<d, a/10^j%10=7 := by
  induction d generalizing a with
  | zero => contradiction
  | succ d ih =>
    by_cases z : a%10=7
    · exact ⟨0,by omega,by simpa using z⟩
    · have hh : marks d (a/10)≠0 := by simpa [marks,z] using h
      obtain ⟨j,hj,w⟩ := ih _ hh
      refine ⟨j+1,by omega,?_⟩
      rw [Nat.div_div_eq_div_mul] at w
      simpa [pow_succ,Nat.mul_comm] using w

def guards (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lane d*guards d n+16^d
def tagged (d n x : ℕ) := (hits (sizeU d n) x + keep d n) &&& guards d n

theorem tagged_cons (d n A a : ℕ) (ha:a<10^d) :
    tagged d (n+1) (lane d*A+encode d a) =
      lane d*tagged d n A + ((marks d a+(16^d-1)) &&& 16^d) := by
  have rep : sizeU d (n+1) = 16^(d+1)*sizeU d n+ones (d+1) := by
    unfold sizeU; rw [Nat.mul_succ, Nat.add_comm ((d+1)*n),ones_add]
  have sh : lane d=2^(4*(d+1)) := by rw [pow_mul];rfl
  simp only [tagged,keep,guards,rep,lane]
  rw [←encode_small d a ha,hits_chunk,mark_small d a ha]
  have e (h m k z : ℕ) : 16^(d+1)*h+m+(16^(d+1)*k+z)=16^(d+1)*(h+k)+(m+z) := by ring
  rw [e]
  change (lane d*(_+_)+(marks d a+(16^d-1))) &&& (lane d*guards d n+16^d) = _
  rw [sh,and_split]
  · rw [←sh];rfl
  · have h := mark_lt d a
    rw [←sh,lane,pow_succ];omega
  · rw [←sh,lane,pow_succ]
    have hp : 0 < 16^d := by positivity
    omega

theorem tagged_sound (d : ℕ) (xs : List ℕ)
    (valid : tagged d xs.length (pack d xs) = guards d xs.length) :
    ∀ a ∈ xs, ∃ j<d, a/10^j%10=7 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := tagged_cons d xs.length (pack d xs) (a%(10^d)) (Nat.mod_lt _ (by positivity))
    rw [encode_mod] at h
    simp only [List.length_cons,pack,h,guards] at valid
    let t := (marks d (a%10^d)+(16^d-1)) &&& 16^d
    have ht : t ≤ 16^d := Nat.and_le_right
    have linePos : 0 < lane d := by dsimp [lane];positivity
    have p : 16^d < lane d := by
      dsimp [lane];rw [pow_succ]
      have hp : 0<16^d := by positivity
      omega
    have tail : tagged d xs.length (pack d xs) = guards d xs.length := by
      have z := congrArg (fun x => x/lane d) valid
      change (lane d*_+t)/lane d=(_+_)/lane d at z
      rw [Nat.mul_add_div linePos,Nat.div_eq_of_lt (lt_of_le_of_lt ht p),
        Nat.mul_add_div linePos,Nat.div_eq_of_lt p] at z
      simpa using z
    rw [tail] at valid
    have tl : t=16^d := Nat.add_left_cancel valid
    have hn : marks d (a%10^d) ≠ 0 := by
      intro hz
      change (marks d (a%10^d)+(16^d-1)) &&& 16^d=16^d at tl
      rw [hz,zero_add,Nat.and_comm,show 16^d=2^(4*d) by rw [pow_mul];rfl,
        Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self] at tl
      exact (pow_ne_zero _ (by decide : 2≠0)) tl.symm
    intro x hx
    rcases List.mem_cons.mp hx with rfl|rest
    · obtain ⟨j,hj,w⟩ := mark_witness d (x%10^d) hn
      refine ⟨j,hj,?_⟩
      have ds : 10^d=10^j*10^(d-j) := by rw [←pow_add];congr 1 <;> omega
      rw [ds,Nat.mod_mul_right_div_self] at w
      have dv : 10 ∣ 10^(d-j) := by
        exact dvd_pow_self _ (by omega)
      rwa [Nat.mod_mod_of_dvd _ dv] at w
    · exact ih tail _ rest

end SevenDigits

namespace SevenDigits

def forceN {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with | 0 => f 0 | k+1 => f (k+1)
theorem forceN_eq {α : Type} (v : ℕ) (f : ℕ → α) : forceN v f = f v := by cases v <;> rfl

def modular (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1%m
  | f+1,b,e =>
    if e=0 then 1%m else
      forceN ((b*b)%m) fun t => forceN (modular m f t (e/2)) fun z =>
        if e%2=1 then (z*b)%m else z

def enc3 : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,r => forceN (r/1000) fun q =>
    (enc3 k q <<< 12) + (r%10 + 16*((r/10)%10)+256*((r/100)%10))

def seeds (groups width modulus jump : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, r => forceN ((r*jump)%modulus) fun q =>
    (seeds groups width modulus jump n q <<< width) + enc3 groups r

def plusFast (u mask a b : ℕ) : ℕ :=
  forceN (a+6*u) fun h =>
  forceN (h+b) fun z =>
  (z - 6*(u-(((z ^^^ h ^^^ b)>>>4) &&& u))) &&& mask

def sweep (u mask guard : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | t+1,x =>
    (((((x &&& (x>>>1) &&& (x>>>2)) &&& u) + mask) &&& guard) == guard) &&
      forceN (plusFast u mask x (plusFast u mask x x)) (sweep u mask guard t)

def blockTest (start widthCount stride groups : ℕ) : Bool :=
  let d := 3*groups
  let w := 4*(d+1)
  forceN (10^d) fun modulus =>
  forceN (2^w) fun b =>
  forceN (2^(w*widthCount)-1) fun hi =>
  forceN (hi/(b-1)) fun rep =>
  forceN (hi/15) fun u =>
  forceN (16^d) fun top =>
  forceN (rep*top) fun guard =>
  forceN (rep*(top-1)) fun mask =>
  forceN (modular modulus 32 3 stride) fun jump =>
  forceN (modular modulus 32 3 start) fun r =>
  forceN (seeds groups w modulus jump widthCount r) fun x =>
    sweep u mask guard stride x

end SevenDigits

namespace SevenDigits

theorem modular_spec (m f b e : ℕ) (h : e<2^f) : modular m f b e = b^e%m := by
  induction f generalizing b e with
  | zero =>
    have : e=0 := by simpa using h
    subst e;simp [modular]
  | succ f ih =>
    have he : e/2 < 2^f := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    simp only [modular,forceN_eq]
    by_cases z : e=0
    · simp [z]
    rw [if_neg z,ih _ _ he]
    have lift : ((b*b)%m)^(e/2) ≡ (b*b)^(e/2) [MOD m] :=
      (Nat.mod_modEq _ _).pow _
    by_cases parity : e%2=1
    · rw [if_pos parity]
      have ev : 2*(e/2)+1=e := by omega
      have useful : ((((b*b)%m)^(e/2))%m)*b ≡ (b*b)^(e/2)*b [MOD m] :=
        ((Nat.mod_modEq _ _).trans lift).mul_right b
      rw [show (b*b)^(e/2)*b=b^e by rw [←pow_two,←pow_mul,←pow_succ,ev]] at useful
      exact useful
    · rw [if_neg parity]
      have ev : 2*(e/2)=e := by omega
      rw [←pow_two,←pow_mul,ev] at lift
      simpa only [Nat.ModEq,pow_two] using lift

theorem encode_blocks (a j d : ℕ) :
    encode (j+d) a = 16^j*encode d (a/10^j)+encode j a := by
  induction j generalizing a with
  | zero => simp [encode]
  | succ j ih =>
    rw [Nat.succ_add,encode,ih,encode,Nat.div_div_eq_div_mul]
    rw [show 10*10^j=10^(j+1) by ring,pow_succ (16:ℕ)]
    ring

theorem enc3_spec (g r : ℕ) : enc3 g r = encode (3*g) r := by
  induction g generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [enc3,forceN_eq,ih,Nat.mul_succ]
    rw [Nat.add_comm (3*k) 3,encode_blocks,Nat.shiftLeft_eq]
    simp only [encode]
    norm_num [Nat.div_div_eq_div_mul]
    ring

def geom (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b*geom b n+1
theorem geom_id (b n : ℕ) (hb : 1 < b) : (b-1)*geom b n+1=b^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,pow_succ,←ih]
    have h : b-1+1=b := by omega
    nlinarith
theorem geom_closed (b n : ℕ) (hb : 1 < b) : (b^n-1)/(b-1)=geom b n := by
  rw [←geom_id b n hb,Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by omega)
theorem ones_geom (t : ℕ) : ones t=geom 16 t := by induction t with
  | zero => rfl
  | succ n ih => simp [ones,geom,ih]
theorem keep_geom (d n : ℕ) : keep d n=geom (lane d) n*(16^d-1) := by
  induction n with
  | zero => simp [keep,geom]
  | succ n ih => rw [keep,geom,ih];ring
theorem guards_geom (d n : ℕ) : guards d n=geom (lane d) n*(16^d) := by
  induction n with
  | zero => simp [guards,geom]
  | succ n ih => rw [guards,geom,ih];ring

def rows (base stride n : ℕ) : List ℕ :=
  (List.range n).map (fun j => 3^(base+j*stride))

theorem rows_cons (base stride n : ℕ) :
    rows base stride (n+1) = 3^base :: rows (base+stride) stride n := by
  unfold rows
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [zero_mul,add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  change 3^(base+(j+1)*stride)=3^(base+stride+j*stride)
  congr 1;ring

theorem seeds_spec (g base stride n : ℕ) :
    seeds g (4*(3*g+1)) (10^(3*g)) (3^stride%10^(3*g)) n (3^base%10^(3*g)) =
      pack (3*g) (rows base stride n) := by
  induction n generalizing base with
  | zero => simp [seeds,rows,pack]
  | succ n ih =>
    rw [rows_cons,pack,seeds,forceN_eq,enc3_spec,encode_mod,←Nat.mul_mod,←pow_add,ih]
    rw [Nat.shiftLeft_eq]
    have e : 2^(4*(3*g+1))=lane (3*g) := by rw [pow_mul];rfl
    rw [e,Nat.mul_comm]
end SevenDigits

namespace SevenDigits

theorem plusFast_eq (d n a b : ℕ) : plusFast (sizeU d n) (keep d n) a b=addPack d n a b := by
  simp only [plusFast,forceN_eq,addPack,raw,flags,Nat.add_zero]

theorem sweep_sound (d t : ℕ) (xs : List ℕ)
    (pass : sweep (sizeU d xs.length) (keep d xs.length) (guards d xs.length) t (pack d xs)=true) :
    ∀ l<t, ∀ a ∈ xs, ∃ j<d, (3^l*a)/10^j%10=7 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep,forceN_eq,Bool.and_eq_true,beq_iff_eq,plusFast_eq,triple_rows] at pass
    intro l hl a ha
    cases l with
    | zero =>
      simpa using tagged_sound d xs pass.1 a ha
    | succ l =>
      let ys := xs.map (3*·)
      have hlen : ys.length=xs.length := by simp [ys]
      have go : sweep (sizeU d ys.length) (keep d ys.length) (guards d ys.length) t (pack d ys)=true := by
        rw [hlen]
        exact pass.2
      have mem : 3*a ∈ ys := List.mem_map.mpr ⟨a,ha,rfl⟩
      obtain ⟨j,hj,dig⟩ := ih ys go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

theorem blockTest_sound (start W T groups : ℕ) (hstart : start<2^32) (hT : T<2^32)
    (pass : blockTest start W T groups=true) {k : ℕ} (lo : start≤k) (hi : k<start+W*T) :
    ∃ j < 3*groups, (3^k)/10^j%10=7 := by
  let d := 3*groups
  let w := 4*(d+1)
  have eb : 2^w=lane d := by dsimp [w,lane];rw [pow_mul];rfl
  have el : 1<lane d := by dsimp [lane];exact Nat.one_lt_pow (by omega) (by decide)
  have ebig : 2^(w*W)=lane d^W := by rw [pow_mul,eb]
  have eU : (2^(w*W)-1)/15=sizeU d W := by
    have e : w*W=4*((d+1)*W) := by dsimp [w];ring
    rw [e,pow_mul]
    change (16^((d+1)*W)-1)/(16-1)=ones ((d+1)*W)
    rw [geom_closed _ _ (by decide),ones_geom]
  have rep : (2^(w*W)-1)/(2^w-1)=geom (lane d) W := by
    rw [ebig,eb];exact geom_closed _ _ el
  simp only [blockTest, forceN_eq] at pass
  change sweep ((2^(w*W)-1)/15)
    (((2^(w*W)-1)/(2^w-1))*(16^d-1)) (((2^(w*W)-1)/(2^w-1))*16^d)
    T (seeds groups w (10^d) (modular (10^d) 32 3 T) W (modular (10^d) 32 3 start))=true at pass
  rw [eU,rep,←keep_geom,←guards_geom,modular_spec _ _ _ _ hT,modular_spec _ _ _ _ hstart] at pass
  change sweep (sizeU (3*groups) W) (keep (3*groups) W) (guards (3*groups) W) T
    (seeds groups (4*(3*groups+1)) (10^(3*groups)) (3^T%10^(3*groups)) W (3^start%10^(3*groups)))=true at pass
  rw [seeds_spec] at pass
  have suffix : (rows start T W).length=W := by simp [rows]
  rw [← suffix] at pass
  have tpos : 0<T := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hi;omega
  have upper : k-start<W*T := by omega
  have jBound : (k-start)/T<W := (Nat.div_lt_iff_lt_mul tpos).2 upper
  have rBound : (k-start)%T<T := Nat.mod_lt _ tpos
  have mem : 3^(start+(k-start)/T*T) ∈ rows start T W := by
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr jBound,rfl⟩
  have ex := sweep_sound (3*groups) T (rows start T W) (by simpa [rows] using pass) _ rBound _ mem
  have e : (k-start)%T+(start+(k-start)/T*T)=k := by
    have z := Nat.mod_add_div (k-start) T
    rw [Nat.mul_comm T] at z
    omega
  simpa only [←pow_add,e] using ex

end SevenDigits

namespace SevenDigits

theorem low_mark_witness {d a : ℕ} (h : ((marks d (a%10^d)+(16^d-1)) &&& 16^d) ≠ 0) :
    ∃ j<d, a/10^j%10=7 := by
  have hn : marks d (a%10^d) ≠ 0 := by
    intro zero
    apply h
    rw [zero,zero_add,Nat.and_comm,show 16^d=2^(4*d) by rw [pow_mul];rfl,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
  obtain ⟨j,hj,w⟩ := mark_witness d (a%10^d) hn
  refine ⟨j,hj,?_⟩
  have ds : 10^d=10^j*10^(d-j) := by rw [←pow_add];congr 1 <;> omega
  rw [ds,Nat.mod_mul_right_div_self] at w
  rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : d-j≠0))] at w

end SevenDigits

namespace SevenDigits

theorem add_piece (d u m A B a b : ℕ) :
   (raw (lane d*u+ones (d+1)) (lane d*A+encode d a) (lane d*B+encode d b) 0 &&&
     (lane d*m+(16^d-1))) = lane d*(raw u A B 0 &&& m)+encode d (a+b) := by
  let M := 10^d
  have mp : 0<M := by dsimp [M];positivity
  have a1 : a%M<10^d := Nat.mod_lt _ mp
  have b1 : b%M<10^d := Nat.mod_lt _ mp
  have big : 0<10^d := by positivity
  have ab0 : (a%M+b%M+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have ea : a%M<10^(d+1) := by rw [pow_succ];omega
  have eb : b%M<10^(d+1) := by rw [pow_succ];omega
  have sh : lane d=2^(4*(d+1)) := by dsimp [lane];rw [pow_mul];rfl
  have ha : encode d a=encode (d+1) (a%M) := by rw [encode_small _ _ a1];exact (encode_mod d a).symm
  have hb : encode d b=encode (d+1) (b%M) := by rw [encode_small _ _ b1];exact (encode_mod d b).symm
  rw [ha,hb]
  simp only [lane]
  change (raw (16^(d+1)*u+ones (d+1)) _ _ 0 &&& _) = _
  rw [raw_chunk (d+1) u A B _ _ 0 ea eb (by decide),ab0,Nat.add_zero]
  change (lane d*raw u A B 0+encode (d+1) (a%M+b%M)) &&& (lane d*m+(16^d-1)) = lane d*(raw u A B 0 &&& m)+encode d (a+b)
  rw [sh,and_split]
  · congr 1
    have h : 16^d=2^(4*d) := by rw [pow_mul];rfl
    rw [h,Nat.and_two_pow_sub_one_eq_mod,←h,encode_low,←encode_mod d (a%M+b%M)]
    change encode d ((a%10^d+b%10^d)%10^d)=_
    rw [←Nat.add_mod,encode_mod]
  · simpa only [←sh,lane] using encode_lt (d+1) (a%M+b%M)
  · calc
      16^d-1 < 16^d := Nat.sub_lt (by positivity) (by decide)
      _ ≤ 2^(4*(d+1)) := by rw [←sh,lane,pow_succ];omega

theorem tag_piece (d u m g A a : ℕ) :
  ((hits (lane d*u+ones (d+1)) (lane d*A+encode d a) + (lane d*m+(16^d-1))) &&& (lane d*g+16^d)) =
   lane d*((hits u A + m) &&& g)+ ((marks d (a%10^d)+(16^d-1)) &&& 16^d) := by
  have bound := Nat.mod_lt a (by positivity : 0<10^d)
  have ha : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
  have sh : lane d=2^(4*(d+1)) := by dsimp [lane];rw [pow_mul];rfl
  rw [ha]
  simp only [lane]
  change (hits (16^(d+1)*u+ones (d+1)) _ + _) &&& _ = _
  rw [hits_chunk,mark_small _ _ bound]
  have e (h k z t : ℕ) : 16^(d+1)*h+k+(16^(d+1)*z+t)=16^(d+1)*(h+z)+(k+t) := by ring
  change (16^(d+1)*_+_+(16^(d+1)*_+_)) &&& _=_
  rw [e]
  change (lane d*_+(marks d (a%10^d)+(16^d-1))) &&& (lane d*g+16^d)=lane d*((hits u A+m) &&& g)+((marks d (a%10^d)+(16^d-1)) &&& 16^d)
  rw [sh,and_split]
  · have h:=mark_lt d (a%10^d)
    rw [←sh,lane,pow_succ];omega
  · rw [←sh,lane,pow_succ]
    have h : 0<16^d := by positivity
    omega

abbrev Lanes := List (ℕ × ℕ)
def vunits : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vunits t+ones (d+1)
def vmask : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vmask t+(16^d-1)
def vguards : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vguards t+16^d
def vpack : Lanes → ℕ
  | [] => 0
  | (d,a)::t => lane d*vpack t+encode d a
def vscale (k : ℕ) (t : Lanes) : Lanes := t.map (fun (d,a) => (d,k*a))

theorem vadd (t : Lanes) (j k : ℕ) :
    plusFast (vunits t) (vmask t) (vpack (vscale j t)) (vpack (vscale k t)) =
    vpack (vscale (j+k) t) := by
  simp only [plusFast,forceN_eq]
  change raw (vunits t) (vpack (vscale j t)) (vpack (vscale k t)) 0 &&& vmask t = _
  induction t with
  | nil => simp [vpack,vunits,vmask,vscale]
  | cons h t ih =>
    obtain ⟨d,a⟩:=h
    simp only [vunits,vmask,vscale,List.map_cons,vpack] at *
    rw [add_piece,ih,add_mul]

theorem vscale_one (t : Lanes) : vscale 1 t=t := by simp [vscale]

theorem vtriple (t : Lanes) :
    plusFast (vunits t) (vmask t) (vpack t) (plusFast (vunits t) (vmask t) (vpack t) (vpack t)) =
      vpack (vscale 3 t) := by
  have dbl := vadd t 1 1
  rw [vscale_one] at dbl
  rw [dbl]
  have tr := vadd t 1 2
  rw [vscale_one] at tr
  exact tr

end SevenDigits

namespace SevenDigits

def vg (codes : ℕ) := 20+4*(codes%16)
def vd (codes : ℕ) := 3*vg codes

def vword (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d =>
    (vword f n (c/16) <<< (4*(d+1))) + f d

def vseed (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^240) fun q =>
    (vseed jump n (c/16) q <<< (4*(vd c+1))) + enc3 (vg c) r

def vtest (start W T codes : ℕ) : Bool :=
  forceN (vword (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (vword (fun d => 16^d-1) W codes) fun mask =>
  forceN (vword (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^240) 32 3 T) fun jump =>
  forceN (modular (10^240) 32 3 start) fun r =>
  forceN (vseed jump W codes r) fun x =>
    sweep u mask guard T x
end SevenDigits

namespace SevenDigits

def vtag (t : Lanes) := (hits (vunits t) (vpack t) + vmask t) &&& vguards t

theorem vtag_sound (t : Lanes) (h : vtag t = vguards t) :
    ∀ p ∈ t, ∃ j<p.1, p.2/10^j%10=7 := by
  induction t with
  | nil => simp
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    change ((hits (lane d*vunits t+ones (d+1)) (lane d*vpack t+encode d a) +
      (lane d*vmask t+(16^d-1))) &&& (lane d*vguards t+16^d))=lane d*vguards t+16^d at h
    rw [tag_piece] at h
    let l := (marks d (a%10^d)+(16^d-1)) &&& 16^d
    change lane d*vtag t+l=lane d*vguards t+16^d at h
    have hl : l≤16^d := Nat.and_le_right
    have hp : 0<16^d := by positivity
    have hp' : 0<lane d := by dsimp [lane];positivity
    have bound : 16^d<lane d := by rw [lane,pow_succ];omega
    have tail : vtag t=vguards t := by
      have z := congrArg (fun x => x/lane d) h
      change (lane d*_+l)/lane d=(_+_)/lane d at z
      rwa [Nat.mul_add_div hp',Nat.div_eq_of_lt (lt_of_le_of_lt hl bound),
        Nat.mul_add_div hp',Nat.div_eq_of_lt bound,Nat.add_zero,Nat.add_zero] at z
    rw [tail] at h
    have low : l=16^d := Nat.add_left_cancel h
    intro p mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact low_mark_witness (by change l≠0;omega)
    · exact ih tail p rest

theorem vshape (t : Lanes) (s : ℕ) :
    vunits (vscale s t)=vunits t ∧ vmask (vscale s t)=vmask t ∧ vguards (vscale s t)=vguards t := by
  induction t with
  | nil => simp [vscale]
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    simp only [vscale,List.map_cons,vunits,vmask,vguards] at *
    simp only [ih.1,ih.2.1,ih.2.2,and_self]

theorem vsweep_sound (t : ℕ) (xs : Lanes)
    (pass : sweep (vunits xs) (vmask xs) (vguards xs) t (vpack xs)=true) :
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (3^l*p.2)/10^j%10=7 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep,forceN_eq,Bool.and_eq_true,beq_iff_eq,vtriple] at pass
    intro l hl p hp
    cases l with
    | zero => simpa using vtag_sound xs pass.1 p hp
    | succ l =>
      have eqs := vshape xs 3
      have go : sweep (vunits (vscale 3 xs)) (vmask (vscale 3 xs)) (vguards (vscale 3 xs)) t (vpack (vscale 3 xs))=true := by
        rw [eqs.1,eqs.2.1,eqs.2.2];exact pass.2
      have mem : (p.1,3*p.2)∈vscale 3 xs := List.mem_map.mpr ⟨p,hp,rfl⟩
      obtain ⟨j,hj,dig⟩ := ih (vscale 3 xs) go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

def vrows (T : ℕ) : ℕ → ℕ → ℕ → Lanes
  | 0,_,_ => []
  | n+1,c,a => (vd c,3^a)::vrows T n (c/16) (a+T)

theorem vword_spec (a T n c : ℕ) :
    vword (fun d => (16^(d+1)-1)/15) n c = vunits (vrows T n c a) ∧
    vword (fun d => 16^d-1) n c = vmask (vrows T n c a) ∧
    vword (fun d => 16^d) n c = vguards (vrows T n c a) := by
  induction n generalizing a c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih (a+T) (c/16)
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have e : (16^(vd c+1)-1)/15=ones (vd c+1) := by rw [ones_geom];exact geom_closed 16 _ (by decide)
    simp only [vword,forceN_eq,Nat.shiftLeft_eq,vrows,vunits,vmask,vguards,h.1,h.2.1,h.2.2,bits,e]
    simp only [Nat.mul_comm,and_self]

theorem vseed_spec (a T n c : ℕ) :
    vseed (3^T%10^240) n c (3^a%10^240) = vpack (vrows T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    simp only [vseed,forceN_eq,←Nat.mul_mod,←pow_add,ih,vrows,vpack,enc3_spec,Nat.shiftLeft_eq]
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have bound : vd c≤240 := by dsimp [vd,vg];omega
    have dvd : 10^vd c ∣ 10^240 := pow_dvd_pow 10 bound
    have enc : encode (vd c) (3^a%10^240)=encode (vd c) (3^a) := by
      rw [←encode_mod (vd c) (3^a%10^240),Nat.mod_mod_of_dvd _ dvd,encode_mod]
    rw [bits,Nat.mul_comm]
    exact congrArg (_+·) enc

theorem vrows_mem (a T n c i : ℕ) (h : i<n) :
    ∃ d, (d,3^(a+i*T)) ∈ vrows T n c a := by
  induction n generalizing a c i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact ⟨vd c,by simp [vrows]⟩
    | succ i =>
      obtain ⟨d,mem⟩:=ih (a+T) (c/16) i (by omega)
      exact ⟨d,List.mem_cons_of_mem _ (by simpa only [Nat.succ_mul,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm T] using mem)⟩

theorem vtest_sound (a W T c : ℕ) (ha : a<2^32) (ht : T<2^32)
    (pass : vtest a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*T) :
    ∃ j, (3^k)/10^j%10=7 := by
  simp only [vtest,forceN_eq,modular_spec _ _ _ _ ht,modular_spec _ _ _ _ ha,vseed_spec] at pass
  have sh := vword_spec a T W c
  rw [sh.1,sh.2.1,sh.2.2] at pass
  have tpos : 0<T := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hi;omega
  have bound : (k-a)/T<W := (Nat.div_lt_iff_lt_mul tpos).2 (by omega)
  obtain ⟨d,mem⟩:=vrows_mem a T W c _ bound
  obtain ⟨j,_,dig⟩:=vsweep_sound T _ pass ((k-a)%T) (Nat.mod_lt _ tpos) _ mem
  have e : (k-a)%T+(a+(k-a)/T*T)=k := by
    have z:=Nat.mod_add_div (k-a) T
    rw [Nat.mul_comm T] at z
    omega
  exact ⟨j,by simpa only [←pow_add,e] using dig⟩

end SevenDigits

namespace SevenDigits

def f9 (u x z : ℕ) := (x ^^^ ((x ^^^ z)>>>4)) &&& u
def raw9 (u x c : ℕ) :=
  let z := 15*x+c
  z-6*f9 u x z
def sweep9 (u mask guard : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,x =>
    (((((x &&& (x>>>1) &&& (x>>>2)) &&& u)+mask) &&& guard) == guard) &&
      forceN (forceN (15*x) fun z => (z-6*f9 u x z) &&& mask) (sweep9 u mask guard n)

def seed9 (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^240) fun q =>
    (seed9 jump n (c/16) q <<< (8*(vd c+1))) +
    (enc3 (vg c) ((3*r)%10^240) <<< (4*(vd c+1))) + enc3 (vg c) r

def word9 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d => forceN (f d) fun v =>
    (word9 f n (c/16) <<< (8*(d+1))) + (v <<< (4*(d+1))) + v

def vtest9 (start W T codes : ℕ) : Bool :=
  forceN (word9 (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (word9 (fun d => 16^d-1) W codes) fun mask =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^240) 32 3 (2*T)) fun jump =>
  forceN (modular (10^240) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => sweep9 u mask guard T x

end SevenDigits

namespace SevenDigits

theorem xor_bound (a b : ℕ) : a ^^^ b ≤ a+b := by
  induction a using Nat.div2Induction generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · simp
    have r := ih ha (b/2)
    have shift : (a ^^^ b)/2 = (a/2) ^^^ (b/2) := by
      change (a ^^^ b)/2^1=_
      rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib]
      simp [Nat.shiftRight_eq_div_pow]
    have lo : (a ^^^ b)%2≤a%2+b%2 := by
      change (a ^^^ b)%2^1≤_
      rw [Nat.xor_mod_two_pow]
      norm_num
      rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
        rcases Nat.mod_two_eq_zero_or_one b with k|k <;> simp [h,k]
    omega

theorem raw9_cons (u a d c : ℕ) (hd : d<10) (hc : c≤8) :
    raw9 (16*u+1) (16*a+d) c=16*raw9 u a ((9*d+c)/10)+(9*d+c)%10 := by
  let q := (9*d+c)/10
  let Z := 15*a+q
  let low := (15*d+c)%16
  have hq : q≤8 := by dsimp [q];omega
  have eqc : (15*d+c)/16=q := by dsimp [q];omega
  have decomp : 15*(16*a+d)+c=16*Z+low := by dsimp [Z,low];omega
  have sh (x t : ℕ) (ht:t<16) : (16*x+t)>>>4=x := by rw [Nat.shiftRight_eq_div_pow];omega
  have fs : f9 (16*u+1) (16*a+d) (16*Z+low) = 16*f9 u a Z+(d-q) := by
    have hi := sh a d (by omega)
    have zs := sh Z low (Nat.mod_lt _ (by decide))
    unfold f9
    rw [Nat.shiftRight_xor_distrib,hi,zs,split_and,Nat.shiftRight_xor_distrib,hi]
    congr 1
    change ((16*a+d) ^^^ (a ^^^ Z)) % 2^1 = _
    rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow]
    change ((16*a+d)%2 ^^^ (a%2 ^^^ (Z%2))) = _
    rw [show (16*a+d)%2=d%2 by omega,show Z%2=(a%2+q%2)%2 by dsimp [Z];omega]
    have close : q=d ∨ q+1=d := by dsimp [q];omega
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
      rcases Nat.mod_two_eq_zero_or_one d with k|k <;>
      rcases Nat.mod_two_eq_zero_or_one q with j|j <;>
      simp only [h,k,j] <;> norm_num <;> omega
  have lower : 6*f9 u a Z≤Z := by
    have f : f9 u a Z≤a ^^^ ((a ^^^ Z)>>>4) := Nat.and_le_left
    have h0 := xor_bound a ((a ^^^ Z)>>>4)
    have h1 := xor_bound a Z
    rw [Nat.shiftRight_eq_div_pow] at f h0
    dsimp [Z] at *
    omega
  have unit : low=6*(d-q)+(9*d+c)%10 := by dsimp [low,q];omega
  simp only [raw9,decomp,fs]
  change 16*Z+low-6*(16*f9 u a Z+(d-q))=16*(Z-6*f9 u a Z)+(9*d+c)%10
  omega

theorem raw9_chunk (d u A a c : ℕ) (ha : a<10^d) (hc : c≤8) :
    raw9 (16^d*u+ones d) (16^d*A+encode d a) c =
      16^d*raw9 u A ((9*a+c)/10^d)+encode d (9*a+c) := by
  induction d generalizing a c with
  | zero =>
    have za : a=0 := by simpa using ha
    simp [za,encode,ones]
  | succ d ih =>
    have ha' : a/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    let k := (9*(a%10)+c)/10
    have hk : k≤8 := by dsimp [k];omega
    have carry : 9*(a/10)+k=(9*a+c)/10 := by dsimp [k];omega
    have unit : (9*(a%10)+c)%10=(9*a+c)%10 := by omega
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode]
    rw [aux,aux,raw9_cons _ _ _ _ (Nat.mod_lt _ (by decide)) hc]
    change 16*raw9 (16^d*u+ones d) (16^d*A+encode d (a/10)) k+_ = _
    rw [ih _ _ ha' hk,carry,unit,Nat.div_div_eq_div_mul]
    rw [show 10*10^d=10^(d+1) by ring,pow_succ (16:ℕ)]
    ring

theorem nine_piece (d u m A a : ℕ) :
  (raw9 (lane d*u+ones (d+1)) (lane d*A+encode d a) 0 &&& (lane d*m+(16^d-1))) =
    lane d*(raw9 u A 0 &&& m)+encode d (9*a) := by
  have bound := Nat.mod_lt a (by positivity : 0<10^d)
  have big : 0<10^d := by positivity
  have ha : a%10^d<10^(d+1) := by rw [pow_succ];omega
  have hsmall : (9*(a%10^d)+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have enc : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
  rw [enc]
  simp only [lane]
  rw [raw9_chunk _ _ _ _ _ ha (by decide),hsmall,Nat.add_zero]
  have sh : 16^(d+1)=2^(4*(d+1)) := by rw [pow_mul];rfl
  rw [sh,and_split]
  · congr 1
    have h : 16^d=2^(4*d) := by rw [pow_mul];rfl
    rw [h,Nat.and_two_pow_sub_one_eq_mod,←h,encode_low,Nat.add_zero,←encode_mod d (9*(a%10^d))]
    have lift : (9*(a%10^d))%10^d=(9*a)%10^d := ((Nat.mod_modEq _ _).mul_left 9)
    rw [lift,encode_mod]
  · rw [←sh];exact encode_lt .. 
  · have pos : 0<16^d := by positivity
    rw [←sh,pow_succ];omega

theorem vnine (t : Lanes) :
    (raw9 (vunits t) (vpack t) 0 &&& vmask t)=vpack (vscale 9 t) := by
  induction t with
  | nil => rfl
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    simp only [vunits,vpack,vmask,vscale,List.map_cons] at *
    rw [nine_piece,ih]

end SevenDigits

namespace SevenDigits

theorem vsweep9_sound (t : ℕ) (xs : Lanes)
    (pass : sweep9 (vunits xs) (vmask xs) (vguards xs) t (vpack xs)=true) :
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (9^l*p.2)/10^j%10=7 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep9,forceN_eq,Bool.and_eq_true,beq_iff_eq] at pass
    have step : (15*vpack xs-6*f9 (vunits xs) (vpack xs) (15*vpack xs)) &&& vmask xs = vpack (vscale 9 xs) := by
      simpa only [raw9,Nat.add_zero] using vnine xs
    rw [step] at pass
    intro l hl p hp
    cases l with
    | zero => simpa using vtag_sound xs pass.1 p hp
    | succ l =>
      have eqs := vshape xs 9
      have go : sweep9 (vunits (vscale 9 xs)) (vmask (vscale 9 xs)) (vguards (vscale 9 xs)) t (vpack (vscale 9 xs))=true := by
        rw [eqs.1,eqs.2.1,eqs.2.2];exact pass.2
      have mem : (p.1,9*p.2)∈vscale 9 xs := List.mem_map.mpr ⟨p,hp,rfl⟩
      obtain ⟨j,hj,dig⟩:=ih (vscale 9 xs) go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

def rows9 (T : ℕ) : ℕ → ℕ → ℕ → Lanes
  | 0,_,_ => []
  | n+1,c,a => (vd c,3^a)::(vd c,3^(a+1))::rows9 T n (c/16) (a+2*T)

theorem word9_spec (a T n c : ℕ) :
    word9 (fun d => (16^(d+1)-1)/15) n c = vunits (rows9 T n c a) ∧
    word9 (fun d => 16^d-1) n c = vmask (rows9 T n c a) ∧
    word9 (fun d => 16^d) n c = vguards (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih (a+2*T) (c/16)
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have e : (16^(vd c+1)-1)/15=ones (vd c+1) := by rw [ones_geom];exact geom_closed 16 _ (by decide)
    simp only [word9,forceN_eq,Nat.shiftLeft_eq,rows9,vunits,vmask,vguards,h.1,h.2.1,h.2.2,bits,dbl,e]
    exact ⟨by ring,by ring,by ring⟩

theorem seed9_spec (a T n c : ℕ) :
    seed9 (3^(2*T)%10^240) n c (3^a%10^240)=vpack (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have bound : vd c≤240 := by dsimp [vd,vg];omega
    have dvd : 10^vd c ∣ 10^240 := pow_dvd_pow 10 bound
    have enc (e : ℕ) : enc3 (vg c) (3^e%10^240)=encode (vd c) (3^e) := by
      rw [enc3_spec];change encode (vd c) _=_
      rw [←encode_mod (vd c) (3^e%10^240),Nat.mod_mod_of_dvd _ dvd,encode_mod]
    have succ3 : (3*(3^a%10^240))%10^240=3^(a+1)%10^240 := by
      rw [Nat.mul_mod_mod,pow_succ' 3 a]
    simp only [seed9,forceN_eq,←Nat.mul_mod,←pow_add,ih,rows9,vpack,Nat.shiftLeft_eq,bits,dbl,succ3,enc]
    ring

theorem rows9_mem (a T n c i e : ℕ) (hi : i<n) (he : e<2) :
    ∃ d, (d,3^(a+i*(2*T)+e)) ∈ rows9 T n c a := by
  induction n generalizing a c i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have z : e=0 ∨ e=1 := by omega
      rcases z with rfl|rfl <;> exact ⟨vd c,by simp [rows9]⟩
    | succ i =>
      obtain ⟨d,mem⟩:=ih (a+2*T) (c/16) i (by omega)
      have eqn : a+(i+1)*(2*T)+e=a+2*T+i*(2*T)+e := by ring
      exact ⟨d,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rwa [eqn]))⟩

theorem vtest9_sound (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest9 a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*(2*T)) :
    ∃ j, (3^k)/10^j%10=7 := by
  simp only [vtest9,forceN_eq,modular_spec _ _ _ _ ht,modular_spec _ _ _ _ ha,seed9_spec] at pass
  have sh:=word9_spec a T W c
  rw [sh.1,sh.2.1,sh.2.2] at pass
  have tpos : 0<2*T := by
    by_contra! zero
    have z : T=0 := by omega
    simp [z] at hi
    omega
  let q := (k-a)/(2*T)
  let r := (k-a)%(2*T)
  have bound : q<W := (Nat.div_lt_iff_lt_mul tpos).2 (by omega)
  have rb : r<2*T := Nat.mod_lt _ tpos
  obtain ⟨d,mem⟩ := rows9_mem a T W c q (r%2) bound (Nat.mod_lt _ (by decide))
  obtain ⟨j,_,dig⟩ := vsweep9_sound T _ pass (r/2) (by omega) _ mem
  have eqn : 2*(r/2)+(a+q*(2*T)+r%2)=k := by
    have z:=Nat.mod_add_div (k-a) (2*T)
    rw [Nat.mul_comm (2*T)] at z
    change r+q*(2*T)=k-a at z
    omega
  change 9^(r/2)*3^(a+q*(2*T)+r%2)/10^j%10=7 at dig
  rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_add,eqn] at dig
  exact ⟨j,dig⟩

end SevenDigits

namespace SevenDigits
private lemma nd (j : ℕ) : ∀ x : ℕ, 7 ∉ Nat.digits 10 x → x / 10 ^ j % 10 ≠ 7 := by
  induction j with
  | zero =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
      rw [pow_zero, Nat.div_one]
      exact fun h2 => h.1 h2.symm
  | succ j ih =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
      have := ih (x / 10) h.2
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this



def Covers (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k < hi → 7 ∈ Nat.digits 10 (3^k)

theorem covers_seven (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest9 a W T c=true) : Covers a (a+W*(2*T)) := by
  intro k l h
  obtain ⟨j,v⟩ := vtest9_sound a W T c ha ht pass l h
  by_contra miss
  exact nd j _ miss v

theorem covers_join {a b c : ℕ} (left : Covers a b) (right : Covers b c) : Covers a c := by
  intro k lo hi
  by_cases h : k<b
  · exact left k lo h
  · exact right k (by omega) hi


/- Each hexadecimal digit selects a decimal precision for one lane. Every witness
is verified by checking the actual power residues at all 8,192 offsets in both parity classes. -/

private def prec0 : ℕ := 0x333533334434333434343433334443363435335554435443644354333333433534363364334335a443375433433333633353333433354443344434434344335433343333433533433333434335334434333443343344333553533433334434465433344333339433334443344363335534333333343535534533554335533484
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass0 : vtest9 40000 256 8192 prec0=true := by decide +kernel
private theorem cert0 : Covers 40000 4234304 :=
  covers_seven 40000 256 8192 prec0 (by decide) (by decide) pass0

private def prec1 : ℕ := 0x3535463653543445543353433443543353444333433353333435635343333334464343353333443333344543343553336343433544333443334854334453343334434443443433333343334344333333334353443434334334333543534353354434343533354353435654345345334333444364455343456334344334433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass1 : vtest9 4234304 256 8192 prec1=true := by decide +kernel
private theorem cert1 : Covers 4234304 8428608 :=
  covers_seven 4234304 256 8192 prec1 (by decide) (by decide) pass1

private def prec2 : ℕ := 0x4333353434333333333443334334443343334333333334444354443433743333443365543343465333333447337644665333333344343434453533355343544333435444343334543353345433355454473333343355334433436335434433435333335437335637443543334533343334435454433534433544754334453333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass2 : vtest9 8428608 256 8192 prec2=true := by decide +kernel
private theorem cert2 : Covers 8428608 12622912 :=
  covers_seven 8428608 256 8192 prec2 (by decide) (by decide) pass2

private def prec3 : ℕ := 0x53336533343334333343433434444535a3434335353433533334434553453356644444544443333344433344444453343453643433335543344434363335655436634633534333533545644433533443343336534333345334333345343434545333455334343345334335443343535333334435334433433433435453335635
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass3 : vtest9 12622912 256 8192 prec3=true := by decide +kernel
private theorem cert3 : Covers 12622912 16817216 :=
  covers_seven 12622912 256 8192 prec3 (by decide) (by decide) pass3

private def prec4 : ℕ := 0x5336335345333353333364334433334364343433443433333343563563544534333345443334333343433374344436433343433354333333445534443346333443454333453353537333533335443333363463353743534635334343334653355353334433333443333334355334336333344437434355334333335436335344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass4 : vtest9 16817216 256 8192 prec4=true := by decide +kernel
private theorem cert4 : Covers 16817216 21011520 :=
  covers_seven 16817216 256 8192 prec4 (by decide) (by decide) pass4

private def prec5 : ℕ := 0x333444344434353535335333353563333443433564354433333344344543433333446333433333453333343443433334443343333333438438344344465333844444334534433353543343335343343444333343545334434373634333333354443354a334445445443444343333434354353343434535443333434336346353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass5 : vtest9 21011520 256 8192 prec5=true := by decide +kernel
private theorem cert5 : Covers 21011520 25205824 :=
  covers_seven 21011520 256 8192 prec5 (by decide) (by decide) pass5

private def prec6 : ℕ := 0x5543434433333383534363454335347435363354334543753344344334333534333336353345443436434543353434653353433333333533436364634636444433464335534435455344334534333735443343343333343533333436634343435344334333443434435434344335335353333333543353353333333335333533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass6 : vtest9 25205824 256 8192 prec6=true := by decide +kernel
private theorem cert6 : Covers 25205824 29400128 :=
  covers_seven 25205824 256 8192 prec6 (by decide) (by decide) pass6

private def prec7 : ℕ := 0x4344344334353445345334364333333343355334343433363343454443353333333354433343553343533333334333334454433344344435443643335344435445353435344333336343433435444343344534433333444336344543333345434553444443353873334333343333333534444444334443445443345336364435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass7 : vtest9 29400128 256 8192 prec7=true := by decide +kernel
private theorem cert7 : Covers 29400128 33594432 :=
  covers_seven 29400128 256 8192 prec7 (by decide) (by decide) pass7

private def prec8 : ℕ := 0x4433434344333434544333333436433443444333555344333333343333333335343333353343345334453343744545334445433335343333454354343334433453464453333333334344434433333335335444444333333333333443445333333343374335445634644334534334543333334333333333483443433333333543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass8 : vtest9 33594432 256 8192 prec8=true := by decide +kernel
private theorem cert8 : Covers 33594432 37788736 :=
  covers_seven 33594432 256 8192 prec8 (by decide) (by decide) pass8

private def prec9 : ℕ := 0x3335633444335545533635333333434464363343336533435536463443654434453443353333335337334333435433533344343354444333353334333453453343335434343353346333375564343333334334353335333643344343333434633434344335333638333435443454473335354443343444534533443335333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass9 : vtest9 37788736 256 8192 prec9=true := by decide +kernel
private theorem cert9 : Covers 37788736 41983040 :=
  covers_seven 37788736 256 8192 prec9 (by decide) (by decide) pass9

private def prec10 : ℕ := 0x7533443454434453335443334343446344343333355343353334353333344333544434364333453343345344344444344335363344354343433333544333363337443334455374343535334534343533333435433537544553435334433453435344355345534333543433443354336443544353433553365334343444334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass10 : vtest9 41983040 256 8192 prec10=true := by decide +kernel
private theorem cert10 : Covers 41983040 46177344 :=
  covers_seven 41983040 256 8192 prec10 (by decide) (by decide) pass10

private def prec11 : ℕ := 0x34633433434643455333334353444433533333334434354573334433357463333348335343c3433333335433343433434434345365443333343336434334655333434345533343334343338333334435343333344433543443333433444353443563544443343333433336335333333334635345333533443333443343434343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass11 : vtest9 46177344 256 8192 prec11=true := by decide +kernel
private theorem cert11 : Covers 46177344 50371648 :=
  covers_seven 46177344 256 8192 prec11 (by decide) (by decide) pass11

private def prec12 : ℕ := 0x3343464335343534354343433333433365344435466343335334334334353443543366344434333334453333534555444333433348334335544344333434343554634345334364343573443433443333434543444353443444544463444335434334564353353334433533344635533433333335345354333334344334363444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass12 : vtest9 50371648 256 8192 prec12=true := by decide +kernel
private theorem cert12 : Covers 50371648 54565952 :=
  covers_seven 50371648 256 8192 prec12 (by decide) (by decide) pass12

private def prec13 : ℕ := 0x3343334534334344677433535434333344343453543334534333433337333334443334543333634443453333334343435334333363333343333334543334473444333335334543344743333343433344334433454347433434453543333433633533344433537347354443433353433345533353544344344333434333734343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass13 : vtest9 54565952 256 8192 prec13=true := by decide +kernel
private theorem cert13 : Covers 54565952 58760256 :=
  covers_seven 54565952 256 8192 prec13 (by decide) (by decide) pass13

private def prec14 : ℕ := 0x4465343334333344343334733343343543343345533543353334333334443535433344333455333333333336333363534554546533334335434333433334343343333543333363334344343544333544434333434333433363634353383335333433334345333435444334644335333454333344345546353333333533344433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass14 : vtest9 58760256 256 8192 prec14=true := by decide +kernel
private theorem cert14 : Covers 58760256 62954560 :=
  covers_seven 58760256 256 8192 prec14 (by decide) (by decide) pass14

private def prec15 : ℕ := 0x3954343453343333533434533533343635344333334544344344334534334433533544433445534358435333334333334334434733355343353443334334453444336433435334434333443363343333635443333464333364633343333334454433634453333433535334343334363433433435433334445344454534364443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass15 : vtest9 62954560 256 8192 prec15=true := by decide +kernel
private theorem cert15 : Covers 62954560 67148864 :=
  covers_seven 62954560 256 8192 prec15 (by decide) (by decide) pass15

private def prec16 : ℕ := 0x5433435434333533333333334543533354343333335534335533433443543334443343344453433334333345334363554534546344544433333343333344544334343446433335343333453343336333434353334334533334533543443344333435443443334333433453454336334534534443343366444333473433434445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass16 : vtest9 67148864 256 8192 prec16=true := by decide +kernel
private theorem cert16 : Covers 67148864 71343168 :=
  covers_seven 67148864 256 8192 prec16 (by decide) (by decide) pass16

private def prec17 : ℕ := 0x3634333534334445333353344344344333333433335333343333433343345435435433644344533436333434336633333634443336335334434453343444435333434363364435454333334436333333444345463355445464334374334533453344444333355343433333543434433433544734443334463444353333333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass17 : vtest9 71343168 256 8192 prec17=true := by decide +kernel
private theorem cert17 : Covers 71343168 75537472 :=
  covers_seven 71343168 256 8192 prec17 (by decide) (by decide) pass17

private def prec18 : ℕ := 0x4333433453333333643544354536333333443334364543343333344553343333354333333444463344535343334535343444343434533573433453563533364534533433574545333335643453534333433333553334333333444453335333443633333363334535433334343343443333534444434535333533743333433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass18 : vtest9 75537472 256 8192 prec18=true := by decide +kernel
private theorem cert18 : Covers 75537472 79731776 :=
  covers_seven 75537472 256 8192 prec18 (by decide) (by decide) pass18

private def prec19 : ℕ := 0x7343344343433373434543633333453533443336433436343334434634533554433443435444334333454454343333443343334344355334334343344453434365437335434334333345355456344354353343343334433354343343354434443433344343333333335334443333435444544343334344463464453443443333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass19 : vtest9 79731776 256 8192 prec19=true := by decide +kernel
private theorem cert19 : Covers 79731776 83926080 :=
  covers_seven 79731776 256 8192 prec19 (by decide) (by decide) pass19

private def prec20 : ℕ := 0x3343333444653353334444533334533643443433353464333344534433644533455434343443535363345534344443334343443433443343443335353436344433333433334333335643433534553353334353343433453434533476433454336343433364544333643533336434374336445333344533345334353333743434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass20 : vtest9 83926080 256 8192 prec20=true := by decide +kernel
private theorem cert20 : Covers 83926080 88120384 :=
  covers_seven 83926080 256 8192 prec20 (by decide) (by decide) pass20

private def prec21 : ℕ := 0x3454333484335744333344433433334363333335336334453335465343353474434443333443443453533645455354433443343533633353343334444334333446344333534334444334343344343333433433333645445534333433333344333544333334644533543434434553333345335343443533435333533344433434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass21 : vtest9 88120384 256 8192 prec21=true := by decide +kernel
private theorem cert21 : Covers 88120384 92314688 :=
  covers_seven 88120384 256 8192 prec21 (by decide) (by decide) pass21

private def prec22_0 : ℕ := 0x3333434533453333433344333334633355643338333334363533433544343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass22_0 : vtest9 92314688 64 8192 prec22_0=true := by decide +kernel
private theorem cert22_0 : Covers 92314688 93363264 :=
  covers_seven 92314688 64 8192 prec22_0 (by decide) (by decide) pass22_0

private def prec22_1 : ℕ := 0x4343344434333443434434634433443343734356353534333343435443433353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass22_1 : vtest9 93363264 64 8192 prec22_1=true := by decide +kernel
private theorem cert22_1 : Covers 93363264 94411840 :=
  covers_seven 93363264 64 8192 prec22_1 (by decide) (by decide) pass22_1

private def prec22_2 : ℕ := 0x7333343333444555334334366444543433654643333544336434344333435334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass22_2 : vtest9 94411840 64 8192 prec22_2=true := by decide +kernel
private theorem cert22_2 : Covers 94411840 95460416 :=
  covers_seven 94411840 64 8192 prec22_2 (by decide) (by decide) pass22_2

private def prec22_3 : ℕ := 0x3354334443335365344333333544343333433344444333543334344643344343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass22_3 : vtest9 95460416 64 8192 prec22_3=true := by decide +kernel
private theorem cert22_3 : Covers 95460416 96508992 :=
  covers_seven 95460416 64 8192 prec22_3 (by decide) (by decide) pass22_3

private theorem cert22 : Covers 92314688 96508992 := (covers_join cert22_0 (covers_join cert22_1 (covers_join cert22_2 cert22_3)))

private def prec23_0 : ℕ := 0x4553334336433443444534353535445344333336333344335433333334333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass23_0 : vtest9 96508992 64 8192 prec23_0=true := by decide +kernel
private theorem cert23_0 : Covers 96508992 97557568 :=
  covers_seven 96508992 64 8192 prec23_0 (by decide) (by decide) pass23_0

private def prec23_1 : ℕ := 0x3343333343343333344434443333433337633433363333334335353353353444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass23_1 : vtest9 97557568 64 8192 prec23_1=true := by decide +kernel
private theorem cert23_1 : Covers 97557568 98606144 :=
  covers_seven 97557568 64 8192 prec23_1 (by decide) (by decide) pass23_1

private def prec23_2 : ℕ := 0x6435333333433446433333445334633335446333434434334354334434335443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass23_2 : vtest9 98606144 64 8192 prec23_2=true := by decide +kernel
private theorem cert23_2 : Covers 98606144 99654720 :=
  covers_seven 98606144 64 8192 prec23_2 (by decide) (by decide) pass23_2

private def prec23_3 : ℕ := 0x5334435334333333444333343434733333534334333333333636473434455433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass23_3 : vtest9 99654720 64 8192 prec23_3=true := by decide +kernel
private theorem cert23_3 : Covers 99654720 100703296 :=
  covers_seven 99654720 64 8192 prec23_3 (by decide) (by decide) pass23_3

private theorem cert23 : Covers 96508992 100703296 := (covers_join cert23_0 (covers_join cert23_1 (covers_join cert23_2 cert23_3)))

private def prec24_0 : ℕ := 0x3434343434533433446343533544534544333443343334344444433444663363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass24_0 : vtest9 100703296 64 8192 prec24_0=true := by decide +kernel
private theorem cert24_0 : Covers 100703296 101751872 :=
  covers_seven 100703296 64 8192 prec24_0 (by decide) (by decide) pass24_0

private def prec24_1 : ℕ := 0x4333343345333333354345433344534333343345343543443453333433664533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass24_1 : vtest9 101751872 64 8192 prec24_1=true := by decide +kernel
private theorem cert24_1 : Covers 101751872 102800448 :=
  covers_seven 101751872 64 8192 prec24_1 (by decide) (by decide) pass24_1

private def prec24_2 : ℕ := 0x3435353433433353343363533437343353433333333333333353435364333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass24_2 : vtest9 102800448 64 8192 prec24_2=true := by decide +kernel
private theorem cert24_2 : Covers 102800448 103849024 :=
  covers_seven 102800448 64 8192 prec24_2 (by decide) (by decide) pass24_2

private def prec24_3 : ℕ := 0x5333333343345363385433536543353335353454353333434434334453333546
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass24_3 : vtest9 103849024 64 8192 prec24_3=true := by decide +kernel
private theorem cert24_3 : Covers 103849024 104897600 :=
  covers_seven 103849024 64 8192 prec24_3 (by decide) (by decide) pass24_3

private theorem cert24 : Covers 100703296 104897600 := (covers_join cert24_0 (covers_join cert24_1 (covers_join cert24_2 cert24_3)))

private def prec25_0 : ℕ := 0x3443454344533353353363454454434334538335345633533335344533454434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass25_0 : vtest9 104897600 64 8192 prec25_0=true := by decide +kernel
private theorem cert25_0 : Covers 104897600 105946176 :=
  covers_seven 104897600 64 8192 prec25_0 (by decide) (by decide) pass25_0

private def prec25_1 : ℕ := 0x33643333335344343834333443643344343433334444333c4335333343334443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass25_1 : vtest9 105946176 64 8192 prec25_1=true := by decide +kernel
private theorem cert25_1 : Covers 105946176 106994752 :=
  covers_seven 105946176 64 8192 prec25_1 (by decide) (by decide) pass25_1

private def prec25_2 : ℕ := 0x3534343533334433333343354443335444373733334343343443343345333443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass25_2 : vtest9 106994752 64 8192 prec25_2=true := by decide +kernel
private theorem cert25_2 : Covers 106994752 108043328 :=
  covers_seven 106994752 64 8192 prec25_2 (by decide) (by decide) pass25_2

private def prec25_3 : ℕ := 0x3434333543333433535343446533545343333343543434534344443446433443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass25_3 : vtest9 108043328 64 8192 prec25_3=true := by decide +kernel
private theorem cert25_3 : Covers 108043328 109091904 :=
  covers_seven 108043328 64 8192 prec25_3 (by decide) (by decide) pass25_3

private theorem cert25 : Covers 104897600 109091904 := (covers_join cert25_0 (covers_join cert25_1 (covers_join cert25_2 cert25_3)))

private def prec26_0 : ℕ := 0x4333444345534335343433354343343344633345534433444333344333446633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass26_0 : vtest9 109091904 64 8192 prec26_0=true := by decide +kernel
private theorem cert26_0 : Covers 109091904 110140480 :=
  covers_seven 109091904 64 8192 prec26_0 (by decide) (by decide) pass26_0

private def prec26_1 : ℕ := 0x3435434333334436343534443344333533343335343644333443335533433443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass26_1 : vtest9 110140480 64 8192 prec26_1=true := by decide +kernel
private theorem cert26_1 : Covers 110140480 111189056 :=
  covers_seven 110140480 64 8192 prec26_1 (by decide) (by decide) pass26_1

private def prec26_2 : ℕ := 0x4343434554443433343435333634544643444455336443353353453333433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass26_2 : vtest9 111189056 64 8192 prec26_2=true := by decide +kernel
private theorem cert26_2 : Covers 111189056 112237632 :=
  covers_seven 111189056 64 8192 prec26_2 (by decide) (by decide) pass26_2

private def prec26_3 : ℕ := 0x5434533333633333333343333343334433343453563433333534333443333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass26_3 : vtest9 112237632 64 8192 prec26_3=true := by decide +kernel
private theorem cert26_3 : Covers 112237632 113286208 :=
  covers_seven 112237632 64 8192 prec26_3 (by decide) (by decide) pass26_3

private theorem cert26 : Covers 109091904 113286208 := (covers_join cert26_0 (covers_join cert26_1 (covers_join cert26_2 cert26_3)))

private def prec27_0 : ℕ := 0x4333545333433334434543344544334443465433733433433433333333363635
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass27_0 : vtest9 113286208 64 8192 prec27_0=true := by decide +kernel
private theorem cert27_0 : Covers 113286208 114334784 :=
  covers_seven 113286208 64 8192 prec27_0 (by decide) (by decide) pass27_0

private def prec27_1 : ℕ := 0x3434654434463334444333334666577433445344355434353433433343334365
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass27_1 : vtest9 114334784 64 8192 prec27_1=true := by decide +kernel
private theorem cert27_1 : Covers 114334784 115383360 :=
  covers_seven 114334784 64 8192 prec27_1 (by decide) (by decide) pass27_1

private def prec27_2 : ℕ := 0x4656633343334343543333343354446363346434335443334336333333443333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass27_2 : vtest9 115383360 64 8192 prec27_2=true := by decide +kernel
private theorem cert27_2 : Covers 115383360 116431936 :=
  covers_seven 115383360 64 8192 prec27_2 (by decide) (by decide) pass27_2

private def prec27_3 : ℕ := 0x3335463563333335353433443343437354443434333343453443435355443455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass27_3 : vtest9 116431936 64 8192 prec27_3=true := by decide +kernel
private theorem cert27_3 : Covers 116431936 117480512 :=
  covers_seven 116431936 64 8192 prec27_3 (by decide) (by decide) pass27_3

private theorem cert27 : Covers 113286208 117480512 := (covers_join cert27_0 (covers_join cert27_1 (covers_join cert27_2 cert27_3)))

private def prec28_0 : ℕ := 0x5336333433333433335346353443344334473634435434443444673363343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass28_0 : vtest9 117480512 64 8192 prec28_0=true := by decide +kernel
private theorem cert28_0 : Covers 117480512 118529088 :=
  covers_seven 117480512 64 8192 prec28_0 (by decide) (by decide) pass28_0

private def prec28_1 : ℕ := 0x4343343633333443434543383343343433363333333534343343347333343535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass28_1 : vtest9 118529088 64 8192 prec28_1=true := by decide +kernel
private theorem cert28_1 : Covers 118529088 119577664 :=
  covers_seven 118529088 64 8192 prec28_1 (by decide) (by decide) pass28_1

private def prec28_2 : ℕ := 0x3334445333444334363434333334438443544435346346443444434435443653
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass28_2 : vtest9 119577664 64 8192 prec28_2=true := by decide +kernel
private theorem cert28_2 : Covers 119577664 120626240 :=
  covers_seven 119577664 64 8192 prec28_2 (by decide) (by decide) pass28_2

private def prec28_3 : ℕ := 0x5343353344354434344444333433454445333443333336344454343353334434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass28_3 : vtest9 120626240 64 8192 prec28_3=true := by decide +kernel
private theorem cert28_3 : Covers 120626240 121674816 :=
  covers_seven 120626240 64 8192 prec28_3 (by decide) (by decide) pass28_3

private theorem cert28 : Covers 117480512 121674816 := (covers_join cert28_0 (covers_join cert28_1 (covers_join cert28_2 cert28_3)))

private def prec29_0 : ℕ := 0x7364343343363545335333343453343443644333433434545334453443333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass29_0 : vtest9 121674816 64 8192 prec29_0=true := by decide +kernel
private theorem cert29_0 : Covers 121674816 122723392 :=
  covers_seven 121674816 64 8192 prec29_0 (by decide) (by decide) pass29_0

private def prec29_1 : ℕ := 0x3355453444354335434333353333333354353346665333333434364433353453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass29_1 : vtest9 122723392 64 8192 prec29_1=true := by decide +kernel
private theorem cert29_1 : Covers 122723392 123771968 :=
  covers_seven 122723392 64 8192 prec29_1 (by decide) (by decide) pass29_1

private def prec29_2 : ℕ := 0x3443533653435443334464343334434364343345633433333343534343463536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass29_2 : vtest9 123771968 64 8192 prec29_2=true := by decide +kernel
private theorem cert29_2 : Covers 123771968 124820544 :=
  covers_seven 123771968 64 8192 prec29_2 (by decide) (by decide) pass29_2

private def prec29_3 : ℕ := 0x5344343434435443543533553434333334444354333344335335433433733336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass29_3 : vtest9 124820544 64 8192 prec29_3=true := by decide +kernel
private theorem cert29_3 : Covers 124820544 125869120 :=
  covers_seven 124820544 64 8192 prec29_3 (by decide) (by decide) pass29_3

private theorem cert29 : Covers 121674816 125869120 := (covers_join cert29_0 (covers_join cert29_1 (covers_join cert29_2 cert29_3)))

private def prec30_0 : ℕ := 0x5333344333334444333453645543373533343343353333333433333436455333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass30_0 : vtest9 125869120 64 8192 prec30_0=true := by decide +kernel
private theorem cert30_0 : Covers 125869120 126917696 :=
  covers_seven 125869120 64 8192 prec30_0 (by decide) (by decide) pass30_0

private def prec30_1 : ℕ := 0x3334444335464373434433334343544443334333434334454443433344445434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass30_1 : vtest9 126917696 64 8192 prec30_1=true := by decide +kernel
private theorem cert30_1 : Covers 126917696 127966272 :=
  covers_seven 126917696 64 8192 prec30_1 (by decide) (by decide) pass30_1

private def prec30_2 : ℕ := 0x4345564453334543434944333433453353335435533354333345643453456333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass30_2 : vtest9 127966272 64 8192 prec30_2=true := by decide +kernel
private theorem cert30_2 : Covers 127966272 129014848 :=
  covers_seven 127966272 64 8192 prec30_2 (by decide) (by decide) pass30_2

private def prec30_3 : ℕ := 0x4433433344336343335343334534433343334343643333433334553834433644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass30_3 : vtest9 129014848 64 8192 prec30_3=true := by decide +kernel
private theorem cert30_3 : Covers 129014848 130063424 :=
  covers_seven 129014848 64 8192 prec30_3 (by decide) (by decide) pass30_3

private theorem cert30 : Covers 125869120 130063424 := (covers_join cert30_0 (covers_join cert30_1 (covers_join cert30_2 cert30_3)))

private def prec31_0 : ℕ := 0x3333353445333334333434345434444334833534363333335345353344443434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass31_0 : vtest9 130063424 64 8192 prec31_0=true := by decide +kernel
private theorem cert31_0 : Covers 130063424 131112000 :=
  covers_seven 130063424 64 8192 prec31_0 (by decide) (by decide) pass31_0

private def prec31_1 : ℕ := 0x3573544535456633534433333553343633334435443333343433334554433533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass31_1 : vtest9 131112000 64 8192 prec31_1=true := by decide +kernel
private theorem cert31_1 : Covers 131112000 132160576 :=
  covers_seven 131112000 64 8192 prec31_1 (by decide) (by decide) pass31_1

private def prec31_2 : ℕ := 0x3333334544354633345334444354334334343545344433344444333343433335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass31_2 : vtest9 132160576 64 8192 prec31_2=true := by decide +kernel
private theorem cert31_2 : Covers 132160576 133209152 :=
  covers_seven 132160576 64 8192 prec31_2 (by decide) (by decide) pass31_2

private def prec31_3 : ℕ := 0x3743333334433334454454353433464443434333346333334433454443335433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass31_3 : vtest9 133209152 64 8192 prec31_3=true := by decide +kernel
private theorem cert31_3 : Covers 133209152 134257728 :=
  covers_seven 133209152 64 8192 prec31_3 (by decide) (by decide) pass31_3

private theorem cert31 : Covers 130063424 134257728 := (covers_join cert31_0 (covers_join cert31_1 (covers_join cert31_2 cert31_3)))

private def prec32_0 : ℕ := 0x3334544353564433443433454333354454333345353453544436434444343354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass32_0 : vtest9 134257728 64 8192 prec32_0=true := by decide +kernel
private theorem cert32_0 : Covers 134257728 135306304 :=
  covers_seven 134257728 64 8192 prec32_0 (by decide) (by decide) pass32_0

private def prec32_1 : ℕ := 0x3433333374335443333334363335338353333333343633553343433734363333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass32_1 : vtest9 135306304 64 8192 prec32_1=true := by decide +kernel
private theorem cert32_1 : Covers 135306304 136354880 :=
  covers_seven 135306304 64 8192 prec32_1 (by decide) (by decide) pass32_1

private def prec32_2 : ℕ := 0x3443534343435444336443435334334344333433333344334444343533756343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass32_2 : vtest9 136354880 64 8192 prec32_2=true := by decide +kernel
private theorem cert32_2 : Covers 136354880 137403456 :=
  covers_seven 136354880 64 8192 prec32_2 (by decide) (by decide) pass32_2

private def prec32_3 : ℕ := 0x3434443333653333433636434533354363433464353454353343333435444533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass32_3 : vtest9 137403456 64 8192 prec32_3=true := by decide +kernel
private theorem cert32_3 : Covers 137403456 138452032 :=
  covers_seven 137403456 64 8192 prec32_3 (by decide) (by decide) pass32_3

private theorem cert32 : Covers 134257728 138452032 := (covers_join cert32_0 (covers_join cert32_1 (covers_join cert32_2 cert32_3)))

private def prec33_0 : ℕ := 0x3333343633343433355443446743534536333334443354533434343335343364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass33_0 : vtest9 138452032 64 8192 prec33_0=true := by decide +kernel
private theorem cert33_0 : Covers 138452032 139500608 :=
  covers_seven 138452032 64 8192 prec33_0 (by decide) (by decide) pass33_0

private def prec33_1 : ℕ := 0x3444343346333433443743334443544443354333334445436433345335345443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass33_1 : vtest9 139500608 64 8192 prec33_1=true := by decide +kernel
private theorem cert33_1 : Covers 139500608 140549184 :=
  covers_seven 139500608 64 8192 prec33_1 (by decide) (by decide) pass33_1

private def prec33_2 : ℕ := 0x3363433334543335335344355333435643444443334333434355334363575433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass33_2 : vtest9 140549184 64 8192 prec33_2=true := by decide +kernel
private theorem cert33_2 : Covers 140549184 141597760 :=
  covers_seven 140549184 64 8192 prec33_2 (by decide) (by decide) pass33_2

private def prec33_3 : ℕ := 0x4343343543443433333433833344343435433553335445353544474545373453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass33_3 : vtest9 141597760 64 8192 prec33_3=true := by decide +kernel
private theorem cert33_3 : Covers 141597760 142646336 :=
  covers_seven 141597760 64 8192 prec33_3 (by decide) (by decide) pass33_3

private theorem cert33 : Covers 138452032 142646336 := (covers_join cert33_0 (covers_join cert33_1 (covers_join cert33_2 cert33_3)))

private def prec34_0 : ℕ := 0x6333333544343544456334343444444363335545363433434434434433353434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass34_0 : vtest9 142646336 64 8192 prec34_0=true := by decide +kernel
private theorem cert34_0 : Covers 142646336 143694912 :=
  covers_seven 142646336 64 8192 prec34_0 (by decide) (by decide) pass34_0

private def prec34_1 : ℕ := 0x3355544355333334433333455344333533353443545333343335633335334354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass34_1 : vtest9 143694912 64 8192 prec34_1=true := by decide +kernel
private theorem cert34_1 : Covers 143694912 144743488 :=
  covers_seven 143694912 64 8192 prec34_1 (by decide) (by decide) pass34_1

private def prec34_2 : ℕ := 0x3333333353343744333334435353634354334353433343433353354343333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass34_2 : vtest9 144743488 64 8192 prec34_2=true := by decide +kernel
private theorem cert34_2 : Covers 144743488 145792064 :=
  covers_seven 144743488 64 8192 prec34_2 (by decide) (by decide) pass34_2

private def prec34_3 : ℕ := 0x3334334443335543333345335343536333333355453386454333533433443333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass34_3 : vtest9 145792064 64 8192 prec34_3=true := by decide +kernel
private theorem cert34_3 : Covers 145792064 146840640 :=
  covers_seven 145792064 64 8192 prec34_3 (by decide) (by decide) pass34_3

private theorem cert34 : Covers 142646336 146840640 := (covers_join cert34_0 (covers_join cert34_1 (covers_join cert34_2 cert34_3)))

private def prec35_0 : ℕ := 0x4344463544435365633453434435343335444444433358643433333333343534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass35_0 : vtest9 146840640 64 8192 prec35_0=true := by decide +kernel
private theorem cert35_0 : Covers 146840640 147889216 :=
  covers_seven 146840640 64 8192 prec35_0 (by decide) (by decide) pass35_0

private def prec35_1 : ℕ := 0x4344434433463434364333334433343333344334344434433354333543433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass35_1 : vtest9 147889216 64 8192 prec35_1=true := by decide +kernel
private theorem cert35_1 : Covers 147889216 148937792 :=
  covers_seven 147889216 64 8192 prec35_1 (by decide) (by decide) pass35_1

private def prec35_2 : ℕ := 0x63455333334a3343535434344343544543336554453433363335334353635453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass35_2 : vtest9 148937792 64 8192 prec35_2=true := by decide +kernel
private theorem cert35_2 : Covers 148937792 149986368 :=
  covers_seven 148937792 64 8192 prec35_2 (by decide) (by decide) pass35_2

private def prec35_3 : ℕ := 0x3433333343433433453433744443436343334334344433434364733343433444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass35_3 : vtest9 149986368 64 8192 prec35_3=true := by decide +kernel
private theorem cert35_3 : Covers 149986368 151034944 :=
  covers_seven 149986368 64 8192 prec35_3 (by decide) (by decide) pass35_3

private theorem cert35 : Covers 146840640 151034944 := (covers_join cert35_0 (covers_join cert35_1 (covers_join cert35_2 cert35_3)))

private def prec36_0 : ℕ := 0x3333339434434336374443335344333533333334433453343353343433344536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass36_0 : vtest9 151034944 64 8192 prec36_0=true := by decide +kernel
private theorem cert36_0 : Covers 151034944 152083520 :=
  covers_seven 151034944 64 8192 prec36_0 (by decide) (by decide) pass36_0

private def prec36_1 : ℕ := 0x3334434433454534343344633433433334344343353343344445343334333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass36_1 : vtest9 152083520 64 8192 prec36_1=true := by decide +kernel
private theorem cert36_1 : Covers 152083520 153132096 :=
  covers_seven 152083520 64 8192 prec36_1 (by decide) (by decide) pass36_1

private def prec36_2 : ℕ := 0x3536344933355434345353434335343434543333335433333333343333334453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass36_2 : vtest9 153132096 64 8192 prec36_2=true := by decide +kernel
private theorem cert36_2 : Covers 153132096 154180672 :=
  covers_seven 153132096 64 8192 prec36_2 (by decide) (by decide) pass36_2

private def prec36_3 : ℕ := 0x4433344433454334343434335554343554333334333534443434333334334453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass36_3 : vtest9 154180672 64 8192 prec36_3=true := by decide +kernel
private theorem cert36_3 : Covers 154180672 155229248 :=
  covers_seven 154180672 64 8192 prec36_3 (by decide) (by decide) pass36_3

private theorem cert36 : Covers 151034944 155229248 := (covers_join cert36_0 (covers_join cert36_1 (covers_join cert36_2 cert36_3)))

private def prec37_0 : ℕ := 0x4334653433343343345353337433343633354335345353333574443333545363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass37_0 : vtest9 155229248 64 8192 prec37_0=true := by decide +kernel
private theorem cert37_0 : Covers 155229248 156277824 :=
  covers_seven 155229248 64 8192 prec37_0 (by decide) (by decide) pass37_0

private def prec37_1 : ℕ := 0x3333344333444353333433353343333534334433544333333333343433433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass37_1 : vtest9 156277824 64 8192 prec37_1=true := by decide +kernel
private theorem cert37_1 : Covers 156277824 157326400 :=
  covers_seven 156277824 64 8192 prec37_1 (by decide) (by decide) pass37_1

private def prec37_2 : ℕ := 0x4344335445334445533446433433343433335343343335344534453333433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass37_2 : vtest9 157326400 64 8192 prec37_2=true := by decide +kernel
private theorem cert37_2 : Covers 157326400 158374976 :=
  covers_seven 157326400 64 8192 prec37_2 (by decide) (by decide) pass37_2

private def prec37_3 : ℕ := 0x4334343633343453333433343353363336334463354463344436344333356333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass37_3 : vtest9 158374976 64 8192 prec37_3=true := by decide +kernel
private theorem cert37_3 : Covers 158374976 159423552 :=
  covers_seven 158374976 64 8192 prec37_3 (by decide) (by decide) pass37_3

private theorem cert37 : Covers 155229248 159423552 := (covers_join cert37_0 (covers_join cert37_1 (covers_join cert37_2 cert37_3)))

private def prec38_0 : ℕ := 0x4333344333335434443343433534345354433543433435633543443334333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass38_0 : vtest9 159423552 64 8192 prec38_0=true := by decide +kernel
private theorem cert38_0 : Covers 159423552 160472128 :=
  covers_seven 159423552 64 8192 prec38_0 (by decide) (by decide) pass38_0

private def prec38_1 : ℕ := 0x3335634345345433334433336633343453435333434353343533434334333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass38_1 : vtest9 160472128 64 8192 prec38_1=true := by decide +kernel
private theorem cert38_1 : Covers 160472128 161520704 :=
  covers_seven 160472128 64 8192 prec38_1 (by decide) (by decide) pass38_1

private def prec38_2 : ℕ := 0x3444435334456343434433533433333434354334544334433435334443433433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass38_2 : vtest9 161520704 64 8192 prec38_2=true := by decide +kernel
private theorem cert38_2 : Covers 161520704 162569280 :=
  covers_seven 161520704 64 8192 prec38_2 (by decide) (by decide) pass38_2

private def prec38_3 : ℕ := 0x8454443443533435434343343353343443334545535445433434534343333354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass38_3 : vtest9 162569280 64 8192 prec38_3=true := by decide +kernel
private theorem cert38_3 : Covers 162569280 163617856 :=
  covers_seven 162569280 64 8192 prec38_3 (by decide) (by decide) pass38_3

private theorem cert38 : Covers 159423552 163617856 := (covers_join cert38_0 (covers_join cert38_1 (covers_join cert38_2 cert38_3)))

private def prec39_0 : ℕ := 0x3333445343334334433443533443333353433533333353343333633354443454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass39_0 : vtest9 163617856 64 8192 prec39_0=true := by decide +kernel
private theorem cert39_0 : Covers 163617856 164666432 :=
  covers_seven 163617856 64 8192 prec39_0 (by decide) (by decide) pass39_0

private def prec39_1 : ℕ := 0x3344335344374334433373433346453445343343433533363533333444344333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass39_1 : vtest9 164666432 64 8192 prec39_1=true := by decide +kernel
private theorem cert39_1 : Covers 164666432 165715008 :=
  covers_seven 164666432 64 8192 prec39_1 (by decide) (by decide) pass39_1

private def prec39_2 : ℕ := 0x3333334443346345334344545333345333444643353353333753735333333444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass39_2 : vtest9 165715008 64 8192 prec39_2=true := by decide +kernel
private theorem cert39_2 : Covers 165715008 166763584 :=
  covers_seven 165715008 64 8192 prec39_2 (by decide) (by decide) pass39_2

private def prec39_3 : ℕ := 0x3536433343333464533344334333443333333543335434345435533544334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass39_3 : vtest9 166763584 64 8192 prec39_3=true := by decide +kernel
private theorem cert39_3 : Covers 166763584 167812160 :=
  covers_seven 166763584 64 8192 prec39_3 (by decide) (by decide) pass39_3

private theorem cert39 : Covers 163617856 167812160 := (covers_join cert39_0 (covers_join cert39_1 (covers_join cert39_2 cert39_3)))

private def prec40_0 : ℕ := 0x3453333533433333434463444434535333534633434333545333633344454445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass40_0 : vtest9 167812160 64 8192 prec40_0=true := by decide +kernel
private theorem cert40_0 : Covers 167812160 168860736 :=
  covers_seven 167812160 64 8192 prec40_0 (by decide) (by decide) pass40_0

private def prec40_1 : ℕ := 0x6573334333454533353334335544454435455433433443433634333435333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass40_1 : vtest9 168860736 64 8192 prec40_1=true := by decide +kernel
private theorem cert40_1 : Covers 168860736 169909312 :=
  covers_seven 168860736 64 8192 prec40_1 (by decide) (by decide) pass40_1

private def prec40_2 : ℕ := 0x4335433344544664433533444434343333434433335343333343333344333336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass40_2 : vtest9 169909312 64 8192 prec40_2=true := by decide +kernel
private theorem cert40_2 : Covers 169909312 170957888 :=
  covers_seven 169909312 64 8192 prec40_2 (by decide) (by decide) pass40_2

private def prec40_3 : ℕ := 0x3343344543333345344434534444433443334334343545454333444343433433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass40_3 : vtest9 170957888 64 8192 prec40_3=true := by decide +kernel
private theorem cert40_3 : Covers 170957888 172006464 :=
  covers_seven 170957888 64 8192 prec40_3 (by decide) (by decide) pass40_3

private theorem cert40 : Covers 167812160 172006464 := (covers_join cert40_0 (covers_join cert40_1 (covers_join cert40_2 cert40_3)))

private def prec41_0 : ℕ := 0x5543334333535635353434434336554344334345443533353343333744433464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass41_0 : vtest9 172006464 64 8192 prec41_0=true := by decide +kernel
private theorem cert41_0 : Covers 172006464 173055040 :=
  covers_seven 172006464 64 8192 prec41_0 (by decide) (by decide) pass41_0

private def prec41_1 : ℕ := 0x5434333334434333433333654333434533343544443355343434343333636434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass41_1 : vtest9 173055040 64 8192 prec41_1=true := by decide +kernel
private theorem cert41_1 : Covers 173055040 174103616 :=
  covers_seven 173055040 64 8192 prec41_1 (by decide) (by decide) pass41_1

private def prec41_2 : ℕ := 0x3334333334343453334434755544753455574333343443333343354434433373
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass41_2 : vtest9 174103616 64 8192 prec41_2=true := by decide +kernel
private theorem cert41_2 : Covers 174103616 175152192 :=
  covers_seven 174103616 64 8192 prec41_2 (by decide) (by decide) pass41_2

private def prec41_3 : ℕ := 0x4333544453344634353343543435344433343333335443363335433433333544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass41_3 : vtest9 175152192 64 8192 prec41_3=true := by decide +kernel
private theorem cert41_3 : Covers 175152192 176200768 :=
  covers_seven 175152192 64 8192 prec41_3 (by decide) (by decide) pass41_3

private theorem cert41 : Covers 172006464 176200768 := (covers_join cert41_0 (covers_join cert41_1 (covers_join cert41_2 cert41_3)))

private def prec42_0 : ℕ := 0x3333334343443333534353535333345433443353333434343444343435344443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass42_0 : vtest9 176200768 64 8192 prec42_0=true := by decide +kernel
private theorem cert42_0 : Covers 176200768 177249344 :=
  covers_seven 176200768 64 8192 prec42_0 (by decide) (by decide) pass42_0

private def prec42_1 : ℕ := 0x3353435436334444334454363434643333333344335634343444454334343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass42_1 : vtest9 177249344 64 8192 prec42_1=true := by decide +kernel
private theorem cert42_1 : Covers 177249344 178297920 :=
  covers_seven 177249344 64 8192 prec42_1 (by decide) (by decide) pass42_1

private def prec42_2 : ℕ := 0x5344333433445334353344535443633643336643434444334343543434334434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass42_2 : vtest9 178297920 64 8192 prec42_2=true := by decide +kernel
private theorem cert42_2 : Covers 178297920 179346496 :=
  covers_seven 178297920 64 8192 prec42_2 (by decide) (by decide) pass42_2

private def prec42_3 : ℕ := 0x4834353453334443344453343334344346544434353433434453444543335434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass42_3 : vtest9 179346496 64 8192 prec42_3=true := by decide +kernel
private theorem cert42_3 : Covers 179346496 180395072 :=
  covers_seven 179346496 64 8192 prec42_3 (by decide) (by decide) pass42_3

private theorem cert42 : Covers 176200768 180395072 := (covers_join cert42_0 (covers_join cert42_1 (covers_join cert42_2 cert42_3)))

private def prec43_0 : ℕ := 0x435443336363c54453353c355433433333643334443446333333345333443343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass43_0 : vtest9 180395072 64 8192 prec43_0=true := by decide +kernel
private theorem cert43_0 : Covers 180395072 181443648 :=
  covers_seven 180395072 64 8192 prec43_0 (by decide) (by decide) pass43_0

private def prec43_1 : ℕ := 0x5434334333353463834444363453454533334434334333434344343333433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass43_1 : vtest9 181443648 64 8192 prec43_1=true := by decide +kernel
private theorem cert43_1 : Covers 181443648 182492224 :=
  covers_seven 181443648 64 8192 prec43_1 (by decide) (by decide) pass43_1

private def prec43_2 : ℕ := 0x3353443443344544343334444343333343534434543334334433733443335433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass43_2 : vtest9 182492224 64 8192 prec43_2=true := by decide +kernel
private theorem cert43_2 : Covers 182492224 183540800 :=
  covers_seven 182492224 64 8192 prec43_2 (by decide) (by decide) pass43_2

private def prec43_3 : ℕ := 0x3364343445344333334443554354335359433343433343444436333544333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass43_3 : vtest9 183540800 64 8192 prec43_3=true := by decide +kernel
private theorem cert43_3 : Covers 183540800 184589376 :=
  covers_seven 183540800 64 8192 prec43_3 (by decide) (by decide) pass43_3

private theorem cert43 : Covers 180395072 184589376 := (covers_join cert43_0 (covers_join cert43_1 (covers_join cert43_2 cert43_3)))

private def prec44_0 : ℕ := 0x5353543454443434333434333344433353433354333433446344543333344655
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass44_0 : vtest9 184589376 64 8192 prec44_0=true := by decide +kernel
private theorem cert44_0 : Covers 184589376 185637952 :=
  covers_seven 184589376 64 8192 prec44_0 (by decide) (by decide) pass44_0

private def prec44_1 : ℕ := 0x3353434334555355643753633433334343333354354344343433445334535554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass44_1 : vtest9 185637952 64 8192 prec44_1=true := by decide +kernel
private theorem cert44_1 : Covers 185637952 186686528 :=
  covers_seven 185637952 64 8192 prec44_1 (by decide) (by decide) pass44_1

private def prec44_2 : ℕ := 0x3333333443333333373444643333354334534333445334454343533344445335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass44_2 : vtest9 186686528 64 8192 prec44_2=true := by decide +kernel
private theorem cert44_2 : Covers 186686528 187735104 :=
  covers_seven 186686528 64 8192 prec44_2 (by decide) (by decide) pass44_2

private def prec44_3 : ℕ := 0x3433353434633333343345433353334433434333434349433443433463543343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass44_3 : vtest9 187735104 64 8192 prec44_3=true := by decide +kernel
private theorem cert44_3 : Covers 187735104 188783680 :=
  covers_seven 187735104 64 8192 prec44_3 (by decide) (by decide) pass44_3

private theorem cert44 : Covers 184589376 188783680 := (covers_join cert44_0 (covers_join cert44_1 (covers_join cert44_2 cert44_3)))

private def prec45_0 : ℕ := 0x3533333444634553353344334334364343433344344334434443433443434433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass45_0 : vtest9 188783680 64 8192 prec45_0=true := by decide +kernel
private theorem cert45_0 : Covers 188783680 189832256 :=
  covers_seven 188783680 64 8192 prec45_0 (by decide) (by decide) pass45_0

private def prec45_1 : ℕ := 0x3533334433459645333335433433333643443344435434335334333433444543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass45_1 : vtest9 189832256 64 8192 prec45_1=true := by decide +kernel
private theorem cert45_1 : Covers 189832256 190880832 :=
  covers_seven 189832256 64 8192 prec45_1 (by decide) (by decide) pass45_1

private def prec45_2 : ℕ := 0x433345335343453333373436353433344333343554433455445443474b344345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass45_2 : vtest9 190880832 64 8192 prec45_2=true := by decide +kernel
private theorem cert45_2 : Covers 190880832 191929408 :=
  covers_seven 190880832 64 8192 prec45_2 (by decide) (by decide) pass45_2

private def prec45_3 : ℕ := 0x3635443365443343335435334345434334344333533333434445355554333638
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass45_3 : vtest9 191929408 64 8192 prec45_3=true := by decide +kernel
private theorem cert45_3 : Covers 191929408 192977984 :=
  covers_seven 191929408 64 8192 prec45_3 (by decide) (by decide) pass45_3

private theorem cert45 : Covers 188783680 192977984 := (covers_join cert45_0 (covers_join cert45_1 (covers_join cert45_2 cert45_3)))

private def prec46_0 : ℕ := 0x3375444333433343333333343433443364353433334344434534354444433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass46_0 : vtest9 192977984 64 8192 prec46_0=true := by decide +kernel
private theorem cert46_0 : Covers 192977984 194026560 :=
  covers_seven 192977984 64 8192 prec46_0 (by decide) (by decide) pass46_0

private def prec46_1 : ℕ := 0x3343433433455344445333334464343333334355344334354543343633443354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass46_1 : vtest9 194026560 64 8192 prec46_1=true := by decide +kernel
private theorem cert46_1 : Covers 194026560 195075136 :=
  covers_seven 194026560 64 8192 prec46_1 (by decide) (by decide) pass46_1

private def prec46_2 : ℕ := 0x3443333333434533543333345343444333434535533334433354443544353733
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass46_2 : vtest9 195075136 64 8192 prec46_2=true := by decide +kernel
private theorem cert46_2 : Covers 195075136 196123712 :=
  covers_seven 195075136 64 8192 prec46_2 (by decide) (by decide) pass46_2

private def prec46_3 : ℕ := 0x3343433534333345333343734434333453333453634335434439456333333444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass46_3 : vtest9 196123712 64 8192 prec46_3=true := by decide +kernel
private theorem cert46_3 : Covers 196123712 197172288 :=
  covers_seven 196123712 64 8192 prec46_3 (by decide) (by decide) pass46_3

private theorem cert46 : Covers 192977984 197172288 := (covers_join cert46_0 (covers_join cert46_1 (covers_join cert46_2 cert46_3)))

private def prec47_0 : ℕ := 0x3453334334363355445435334435434333533334644335433336333344334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass47_0 : vtest9 197172288 64 8192 prec47_0=true := by decide +kernel
private theorem cert47_0 : Covers 197172288 198220864 :=
  covers_seven 197172288 64 8192 prec47_0 (by decide) (by decide) pass47_0

private def prec47_1 : ℕ := 0x3334363333533445333355433333434344334334533433353343753364446734
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass47_1 : vtest9 198220864 64 8192 prec47_1=true := by decide +kernel
private theorem cert47_1 : Covers 198220864 199269440 :=
  covers_seven 198220864 64 8192 prec47_1 (by decide) (by decide) pass47_1

private def prec47_2 : ℕ := 0x3434456653333333333343333433434343334334434334533333333443344333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass47_2 : vtest9 199269440 64 8192 prec47_2=true := by decide +kernel
private theorem cert47_2 : Covers 199269440 200318016 :=
  covers_seven 199269440 64 8192 prec47_2 (by decide) (by decide) pass47_2

private def prec47_3 : ℕ := 0x4455433345333556434334343463333334436334434347433333633834333743
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass47_3 : vtest9 200318016 64 8192 prec47_3=true := by decide +kernel
private theorem cert47_3 : Covers 200318016 201366592 :=
  covers_seven 200318016 64 8192 prec47_3 (by decide) (by decide) pass47_3

private theorem cert47 : Covers 197172288 201366592 := (covers_join cert47_0 (covers_join cert47_1 (covers_join cert47_2 cert47_3)))

private def prec48_0 : ℕ := 0x5333345333333343335353635443454434344435333535333444653333333335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass48_0 : vtest9 201366592 64 8192 prec48_0=true := by decide +kernel
private theorem cert48_0 : Covers 201366592 202415168 :=
  covers_seven 201366592 64 8192 prec48_0 (by decide) (by decide) pass48_0

private def prec48_1 : ℕ := 0x3434334543553584333435363434344333444344333364334433354335334335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass48_1 : vtest9 202415168 64 8192 prec48_1=true := by decide +kernel
private theorem cert48_1 : Covers 202415168 203463744 :=
  covers_seven 202415168 64 8192 prec48_1 (by decide) (by decide) pass48_1

private def prec48_2 : ℕ := 0x3344433553446444334353333463343355433344645334344463334344333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass48_2 : vtest9 203463744 64 8192 prec48_2=true := by decide +kernel
private theorem cert48_2 : Covers 203463744 204512320 :=
  covers_seven 203463744 64 8192 prec48_2 (by decide) (by decide) pass48_2

private def prec48_3 : ℕ := 0x3734433553334343543353345343434645353543445344333334443333435335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass48_3 : vtest9 204512320 64 8192 prec48_3=true := by decide +kernel
private theorem cert48_3 : Covers 204512320 205560896 :=
  covers_seven 204512320 64 8192 prec48_3 (by decide) (by decide) pass48_3

private theorem cert48 : Covers 201366592 205560896 := (covers_join cert48_0 (covers_join cert48_1 (covers_join cert48_2 cert48_3)))

private def prec49_0 : ℕ := 0x3333354433435353334353433434355354445543343353333334353353435344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass49_0 : vtest9 205560896 64 8192 prec49_0=true := by decide +kernel
private theorem cert49_0 : Covers 205560896 206609472 :=
  covers_seven 205560896 64 8192 prec49_0 (by decide) (by decide) pass49_0

private def prec49_1 : ℕ := 0x5434454344534434343543343434433454533346353643454554434633333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass49_1 : vtest9 206609472 64 8192 prec49_1=true := by decide +kernel
private theorem cert49_1 : Covers 206609472 207658048 :=
  covers_seven 206609472 64 8192 prec49_1 (by decide) (by decide) pass49_1

private def prec49_2 : ℕ := 0x4353733353434363344333556333433333437447445533434346344343633334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass49_2 : vtest9 207658048 64 8192 prec49_2=true := by decide +kernel
private theorem cert49_2 : Covers 207658048 208706624 :=
  covers_seven 207658048 64 8192 prec49_2 (by decide) (by decide) pass49_2

private def prec49_3 : ℕ := 0x3344345333347433334464344443544344333535445354363444333543344333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass49_3 : vtest9 208706624 64 8192 prec49_3=true := by decide +kernel
private theorem cert49_3 : Covers 208706624 209755200 :=
  covers_seven 208706624 64 8192 prec49_3 (by decide) (by decide) pass49_3

private theorem cert49 : Covers 205560896 209755200 := (covers_join cert49_0 (covers_join cert49_1 (covers_join cert49_2 cert49_3)))

private def prec50_0 : ℕ := 0x5333443543345333474333444434433443453333334343333353344333443333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass50_0 : vtest9 209755200 64 8192 prec50_0=true := by decide +kernel
private theorem cert50_0 : Covers 209755200 210803776 :=
  covers_seven 209755200 64 8192 prec50_0 (by decide) (by decide) pass50_0

private def prec50_1 : ℕ := 0x3433343336354634333644463434333333434333358433333545343443334435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass50_1 : vtest9 210803776 64 8192 prec50_1=true := by decide +kernel
private theorem cert50_1 : Covers 210803776 211852352 :=
  covers_seven 210803776 64 8192 prec50_1 (by decide) (by decide) pass50_1

private def prec50_2 : ℕ := 0x3445334434633634333333335343334348344544443575435533333433434334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass50_2 : vtest9 211852352 64 8192 prec50_2=true := by decide +kernel
private theorem cert50_2 : Covers 211852352 212900928 :=
  covers_seven 211852352 64 8192 prec50_2 (by decide) (by decide) pass50_2

private def prec50_3 : ℕ := 0x5633333533333363345343433434433453433436344333333433333353433443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass50_3 : vtest9 212900928 64 8192 prec50_3=true := by decide +kernel
private theorem cert50_3 : Covers 212900928 213949504 :=
  covers_seven 212900928 64 8192 prec50_3 (by decide) (by decide) pass50_3

private theorem cert50 : Covers 209755200 213949504 := (covers_join cert50_0 (covers_join cert50_1 (covers_join cert50_2 cert50_3)))

private def prec51_0 : ℕ := 0x3334435564434333753333433344444335455535343337444353344443333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass51_0 : vtest9 213949504 64 8192 prec51_0=true := by decide +kernel
private theorem cert51_0 : Covers 213949504 214998080 :=
  covers_seven 213949504 64 8192 prec51_0 (by decide) (by decide) pass51_0

private def prec51_1 : ℕ := 0x3333436433435443433335434456353333343334353333444433453435553733
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass51_1 : vtest9 214998080 64 8192 prec51_1=true := by decide +kernel
private theorem cert51_1 : Covers 214998080 216046656 :=
  covers_seven 214998080 64 8192 prec51_1 (by decide) (by decide) pass51_1

private def prec51_2 : ℕ := 0x4434343334534445464363534343343333539354465363364335463653443636
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass51_2 : vtest9 216046656 64 8192 prec51_2=true := by decide +kernel
private theorem cert51_2 : Covers 216046656 217095232 :=
  covers_seven 216046656 64 8192 prec51_2 (by decide) (by decide) pass51_2

private def prec51_3 : ℕ := 0x3334336444334534333343434454333345433335333365333434343534433433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass51_3 : vtest9 217095232 64 8192 prec51_3=true := by decide +kernel
private theorem cert51_3 : Covers 217095232 218143808 :=
  covers_seven 217095232 64 8192 prec51_3 (by decide) (by decide) pass51_3

private theorem cert51 : Covers 213949504 218143808 := (covers_join cert51_0 (covers_join cert51_1 (covers_join cert51_2 cert51_3)))

private def prec52_0 : ℕ := 0x4344334353545544345434334343343434734334353334555333333333636433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass52_0 : vtest9 218143808 64 8192 prec52_0=true := by decide +kernel
private theorem cert52_0 : Covers 218143808 219192384 :=
  covers_seven 218143808 64 8192 prec52_0 (by decide) (by decide) pass52_0

private def prec52_1 : ℕ := 0x3536334446535533443335644473343443344343753333553433366383435333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass52_1 : vtest9 219192384 64 8192 prec52_1=true := by decide +kernel
private theorem cert52_1 : Covers 219192384 220240960 :=
  covers_seven 219192384 64 8192 prec52_1 (by decide) (by decide) pass52_1

private def prec52_2 : ℕ := 0x4344635333343443335333333344347335433343333333433344334433343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass52_2 : vtest9 220240960 64 8192 prec52_2=true := by decide +kernel
private theorem cert52_2 : Covers 220240960 221289536 :=
  covers_seven 220240960 64 8192 prec52_2 (by decide) (by decide) pass52_2

private def prec52_3 : ℕ := 0x6333663333345334453343346534633333433633333343634445845534554335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass52_3 : vtest9 221289536 64 8192 prec52_3=true := by decide +kernel
private theorem cert52_3 : Covers 221289536 222338112 :=
  covers_seven 221289536 64 8192 prec52_3 (by decide) (by decide) pass52_3

private theorem cert52 : Covers 218143808 222338112 := (covers_join cert52_0 (covers_join cert52_1 (covers_join cert52_2 cert52_3)))

private def prec53_0 : ℕ := 0x7337335334843445453433434363445533333343335533363634434555434433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass53_0 : vtest9 222338112 64 8192 prec53_0=true := by decide +kernel
private theorem cert53_0 : Covers 222338112 223386688 :=
  covers_seven 222338112 64 8192 prec53_0 (by decide) (by decide) pass53_0

private def prec53_1 : ℕ := 0x4434334543438433434455435343434377353373355334334356553333334433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass53_1 : vtest9 223386688 64 8192 prec53_1=true := by decide +kernel
private theorem cert53_1 : Covers 223386688 224435264 :=
  covers_seven 223386688 64 8192 prec53_1 (by decide) (by decide) pass53_1

private def prec53_2 : ℕ := 0x4734434434533354343344443333363534333344443344433363333447336464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass53_2 : vtest9 224435264 64 8192 prec53_2=true := by decide +kernel
private theorem cert53_2 : Covers 224435264 225483840 :=
  covers_seven 224435264 64 8192 prec53_2 (by decide) (by decide) pass53_2

private def prec53_3 : ℕ := 0x3333345334333335353354343333334344535363633345334554743533433344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass53_3 : vtest9 225483840 64 8192 prec53_3=true := by decide +kernel
private theorem cert53_3 : Covers 225483840 226532416 :=
  covers_seven 225483840 64 8192 prec53_3 (by decide) (by decide) pass53_3

private theorem cert53 : Covers 222338112 226532416 := (covers_join cert53_0 (covers_join cert53_1 (covers_join cert53_2 cert53_3)))

private def prec54_0 : ℕ := 0x3333365343434334344343343336353433433435633344343343363444354434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass54_0 : vtest9 226532416 64 8192 prec54_0=true := by decide +kernel
private theorem cert54_0 : Covers 226532416 227580992 :=
  covers_seven 226532416 64 8192 prec54_0 (by decide) (by decide) pass54_0

private def prec54_1 : ℕ := 0x4363434344543435433333443443343533434344333334343543334345333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass54_1 : vtest9 227580992 64 8192 prec54_1=true := by decide +kernel
private theorem cert54_1 : Covers 227580992 228629568 :=
  covers_seven 227580992 64 8192 prec54_1 (by decide) (by decide) pass54_1

private def prec54_2 : ℕ := 0x3463343344343433464455434334334344333333577434443343443935345433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass54_2 : vtest9 228629568 64 8192 prec54_2=true := by decide +kernel
private theorem cert54_2 : Covers 228629568 229678144 :=
  covers_seven 228629568 64 8192 prec54_2 (by decide) (by decide) pass54_2

private def prec54_3 : ℕ := 0x3343333353333433333533343333343335354953443443453434444333343433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass54_3 : vtest9 229678144 64 8192 prec54_3=true := by decide +kernel
private theorem cert54_3 : Covers 229678144 230726720 :=
  covers_seven 229678144 64 8192 prec54_3 (by decide) (by decide) pass54_3

private theorem cert54 : Covers 226532416 230726720 := (covers_join cert54_0 (covers_join cert54_1 (covers_join cert54_2 cert54_3)))

private def prec55_0 : ℕ := 0x4333635335334333443353346445334344335343454475435333344343343454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass55_0 : vtest9 230726720 64 8192 prec55_0=true := by decide +kernel
private theorem cert55_0 : Covers 230726720 231775296 :=
  covers_seven 230726720 64 8192 prec55_0 (by decide) (by decide) pass55_0

private def prec55_1 : ℕ := 0x3343634453533343445434443454545334335445534354444343353334334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass55_1 : vtest9 231775296 64 8192 prec55_1=true := by decide +kernel
private theorem cert55_1 : Covers 231775296 232823872 :=
  covers_seven 231775296 64 8192 prec55_1 (by decide) (by decide) pass55_1

private def prec55_2 : ℕ := 0x3433433433333344343533353343434443343433434633434453333333455637
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass55_2 : vtest9 232823872 64 8192 prec55_2=true := by decide +kernel
private theorem cert55_2 : Covers 232823872 233872448 :=
  covers_seven 232823872 64 8192 prec55_2 (by decide) (by decide) pass55_2

private def prec55_3 : ℕ := 0x5435433375334374443363343343343353333344433445354344464533433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass55_3 : vtest9 233872448 64 8192 prec55_3=true := by decide +kernel
private theorem cert55_3 : Covers 233872448 234921024 :=
  covers_seven 233872448 64 8192 prec55_3 (by decide) (by decide) pass55_3

private theorem cert55 : Covers 230726720 234921024 := (covers_join cert55_0 (covers_join cert55_1 (covers_join cert55_2 cert55_3)))

private def prec56_0 : ℕ := 0x5635345334333533434335343335334333344335443433435544544333433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass56_0 : vtest9 234921024 64 8192 prec56_0=true := by decide +kernel
private theorem cert56_0 : Covers 234921024 235969600 :=
  covers_seven 234921024 64 8192 prec56_0 (by decide) (by decide) pass56_0

private def prec56_1 : ℕ := 0x3373533345343336354336333335443344334333333433534534344344363454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass56_1 : vtest9 235969600 64 8192 prec56_1=true := by decide +kernel
private theorem cert56_1 : Covers 235969600 237018176 :=
  covers_seven 235969600 64 8192 prec56_1 (by decide) (by decide) pass56_1

private def prec56_2 : ℕ := 0x5336433433333343344345634333543444344334333443754443443455443543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass56_2 : vtest9 237018176 64 8192 prec56_2=true := by decide +kernel
private theorem cert56_2 : Covers 237018176 238066752 :=
  covers_seven 237018176 64 8192 prec56_2 (by decide) (by decide) pass56_2

private def prec56_3 : ℕ := 0x4437734333334333333445349333343344433635333533434344453344335555
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass56_3 : vtest9 238066752 64 8192 prec56_3=true := by decide +kernel
private theorem cert56_3 : Covers 238066752 239115328 :=
  covers_seven 238066752 64 8192 prec56_3 (by decide) (by decide) pass56_3

private theorem cert56 : Covers 234921024 239115328 := (covers_join cert56_0 (covers_join cert56_1 (covers_join cert56_2 cert56_3)))

private def prec57_0 : ℕ := 0x3343344343343534344434454344433334353433443343333364345634333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass57_0 : vtest9 239115328 64 8192 prec57_0=true := by decide +kernel
private theorem cert57_0 : Covers 239115328 240163904 :=
  covers_seven 239115328 64 8192 prec57_0 (by decide) (by decide) pass57_0

private def prec57_1 : ℕ := 0x3333533334543333335444334333334544335333443336436343335344433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass57_1 : vtest9 240163904 64 8192 prec57_1=true := by decide +kernel
private theorem cert57_1 : Covers 240163904 241212480 :=
  covers_seven 240163904 64 8192 prec57_1 (by decide) (by decide) pass57_1

private def prec57_2 : ℕ := 0x3334553344333334534433435333345433444434333464345533533363653334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass57_2 : vtest9 241212480 64 8192 prec57_2=true := by decide +kernel
private theorem cert57_2 : Covers 241212480 242261056 :=
  covers_seven 241212480 64 8192 prec57_2 (by decide) (by decide) pass57_2

private def prec57_3 : ℕ := 0x4734335436434334354333454335434463435334633433633333336443385343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass57_3 : vtest9 242261056 64 8192 prec57_3=true := by decide +kernel
private theorem cert57_3 : Covers 242261056 243309632 :=
  covers_seven 242261056 64 8192 prec57_3 (by decide) (by decide) pass57_3

private theorem cert57 : Covers 239115328 243309632 := (covers_join cert57_0 (covers_join cert57_1 (covers_join cert57_2 cert57_3)))

private def prec58_0 : ℕ := 0x3355355353433434337353433333334344337636454554346533443433343433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass58_0 : vtest9 243309632 64 8192 prec58_0=true := by decide +kernel
private theorem cert58_0 : Covers 243309632 244358208 :=
  covers_seven 243309632 64 8192 prec58_0 (by decide) (by decide) pass58_0

private def prec58_1 : ℕ := 0x3465365343433544343353353433633353453343333734453445445443333353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass58_1 : vtest9 244358208 64 8192 prec58_1=true := by decide +kernel
private theorem cert58_1 : Covers 244358208 245406784 :=
  covers_seven 244358208 64 8192 prec58_1 (by decide) (by decide) pass58_1

private def prec58_2 : ℕ := 0x5443343444443334453333355333644333433344343334333433343363334444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass58_2 : vtest9 245406784 64 8192 prec58_2=true := by decide +kernel
private theorem cert58_2 : Covers 245406784 246455360 :=
  covers_seven 245406784 64 8192 prec58_2 (by decide) (by decide) pass58_2

private def prec58_3 : ℕ := 0x3335353433533345334443333334544443455354434333434433655645434633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass58_3 : vtest9 246455360 64 8192 prec58_3=true := by decide +kernel
private theorem cert58_3 : Covers 246455360 247503936 :=
  covers_seven 246455360 64 8192 prec58_3 (by decide) (by decide) pass58_3

private theorem cert58 : Covers 243309632 247503936 := (covers_join cert58_0 (covers_join cert58_1 (covers_join cert58_2 cert58_3)))

private def prec59_0 : ℕ := 0x4445333333433433434435344464443333344434345543454436333363344333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass59_0 : vtest9 247503936 64 8192 prec59_0=true := by decide +kernel
private theorem cert59_0 : Covers 247503936 248552512 :=
  covers_seven 247503936 64 8192 prec59_0 (by decide) (by decide) pass59_0

private def prec59_1 : ℕ := 0x3353334444334343333343533343336633333433334335335443434335433434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass59_1 : vtest9 248552512 64 8192 prec59_1=true := by decide +kernel
private theorem cert59_1 : Covers 248552512 249601088 :=
  covers_seven 248552512 64 8192 prec59_1 (by decide) (by decide) pass59_1

private def prec59_2 : ℕ := 0x4433433434334433334434393643533444573433334334344343434544433434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass59_2 : vtest9 249601088 64 8192 prec59_2=true := by decide +kernel
private theorem cert59_2 : Covers 249601088 250649664 :=
  covers_seven 249601088 64 8192 prec59_2 (by decide) (by decide) pass59_2

private def prec59_3 : ℕ := 0x4444633333333534363335354333443333333534337333435443335443354335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass59_3 : vtest9 250649664 64 8192 prec59_3=true := by decide +kernel
private theorem cert59_3 : Covers 250649664 251698240 :=
  covers_seven 250649664 64 8192 prec59_3 (by decide) (by decide) pass59_3

private theorem cert59 : Covers 247503936 251698240 := (covers_join cert59_0 (covers_join cert59_1 (covers_join cert59_2 cert59_3)))

private def prec60_0 : ℕ := 0x4545333333535534353345344343473333443334357534335344333344343335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass60_0 : vtest9 251698240 64 8192 prec60_0=true := by decide +kernel
private theorem cert60_0 : Covers 251698240 252746816 :=
  covers_seven 251698240 64 8192 prec60_0 (by decide) (by decide) pass60_0

private def prec60_1 : ℕ := 0x3343333453433343363553545433333433645333553444433553433443364334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass60_1 : vtest9 252746816 64 8192 prec60_1=true := by decide +kernel
private theorem cert60_1 : Covers 252746816 253795392 :=
  covers_seven 252746816 64 8192 prec60_1 (by decide) (by decide) pass60_1

private def prec60_2 : ℕ := 0x4333465345433353445333534333335353473363355344434433544433333444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass60_2 : vtest9 253795392 64 8192 prec60_2=true := by decide +kernel
private theorem cert60_2 : Covers 253795392 254843968 :=
  covers_seven 253795392 64 8192 prec60_2 (by decide) (by decide) pass60_2

private def prec60_3 : ℕ := 0x6443533643443544353335345345333343333334453343333343534633543333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass60_3 : vtest9 254843968 64 8192 prec60_3=true := by decide +kernel
private theorem cert60_3 : Covers 254843968 255892544 :=
  covers_seven 254843968 64 8192 prec60_3 (by decide) (by decide) pass60_3

private theorem cert60 : Covers 251698240 255892544 := (covers_join cert60_0 (covers_join cert60_1 (covers_join cert60_2 cert60_3)))

private def prec61_0 : ℕ := 0x3444533344433434443634334433336344463444334343333343445444433553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass61_0 : vtest9 255892544 64 8192 prec61_0=true := by decide +kernel
private theorem cert61_0 : Covers 255892544 256941120 :=
  covers_seven 255892544 64 8192 prec61_0 (by decide) (by decide) pass61_0

private def prec61_1 : ℕ := 0x3444543335334355454553434355335453843343353345446344446474354334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass61_1 : vtest9 256941120 64 8192 prec61_1=true := by decide +kernel
private theorem cert61_1 : Covers 256941120 257989696 :=
  covers_seven 256941120 64 8192 prec61_1 (by decide) (by decide) pass61_1

private def prec61_2 : ℕ := 0x3354333434444333434453434336333364633434333333453543355335364433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass61_2 : vtest9 257989696 64 8192 prec61_2=true := by decide +kernel
private theorem cert61_2 : Covers 257989696 259038272 :=
  covers_seven 257989696 64 8192 prec61_2 (by decide) (by decide) pass61_2

private def prec61_3 : ℕ := 0x3353533434443333544333333354343663433533333733443333334334333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass61_3 : vtest9 259038272 64 8192 prec61_3=true := by decide +kernel
private theorem cert61_3 : Covers 259038272 260086848 :=
  covers_seven 259038272 64 8192 prec61_3 (by decide) (by decide) pass61_3

private theorem cert61 : Covers 255892544 260086848 := (covers_join cert61_0 (covers_join cert61_1 (covers_join cert61_2 cert61_3)))

private def prec62_0 : ℕ := 0x3433343434533333444543343453345333363343344433434437335335334444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass62_0 : vtest9 260086848 64 8192 prec62_0=true := by decide +kernel
private theorem cert62_0 : Covers 260086848 261135424 :=
  covers_seven 260086848 64 8192 prec62_0 (by decide) (by decide) pass62_0

private def prec62_1 : ℕ := 0x4435355333343463344433433343354333333333334433433353437333533433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass62_1 : vtest9 261135424 64 8192 prec62_1=true := by decide +kernel
private theorem cert62_1 : Covers 261135424 262184000 :=
  covers_seven 261135424 64 8192 prec62_1 (by decide) (by decide) pass62_1

private def prec62_2 : ℕ := 0x5433444433554334333333343434343343536444343456543644343553333636
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass62_2 : vtest9 262184000 64 8192 prec62_2=true := by decide +kernel
private theorem cert62_2 : Covers 262184000 263232576 :=
  covers_seven 262184000 64 8192 prec62_2 (by decide) (by decide) pass62_2

private def prec62_3 : ℕ := 0x3344443333433453334533434333434444543373344435444333333444333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass62_3 : vtest9 263232576 64 8192 prec62_3=true := by decide +kernel
private theorem cert62_3 : Covers 263232576 264281152 :=
  covers_seven 263232576 64 8192 prec62_3 (by decide) (by decide) pass62_3

private theorem cert62 : Covers 260086848 264281152 := (covers_join cert62_0 (covers_join cert62_1 (covers_join cert62_2 cert62_3)))

private def prec63_0 : ℕ := 0x3334335433344335434433335343353345345533333444543363343433353334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass63_0 : vtest9 264281152 64 8192 prec63_0=true := by decide +kernel
private theorem cert63_0 : Covers 264281152 265329728 :=
  covers_seven 264281152 64 8192 prec63_0 (by decide) (by decide) pass63_0

private def prec63_1 : ℕ := 0x3333343433556343333333644345454333373434445333434345443554534363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass63_1 : vtest9 265329728 64 8192 prec63_1=true := by decide +kernel
private theorem cert63_1 : Covers 265329728 266378304 :=
  covers_seven 265329728 64 8192 prec63_1 (by decide) (by decide) pass63_1

private def prec63_2 : ℕ := 0x3543335444345334354643354446334633443334333433333433433535346344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass63_2 : vtest9 266378304 64 8192 prec63_2=true := by decide +kernel
private theorem cert63_2 : Covers 266378304 267426880 :=
  covers_seven 266378304 64 8192 prec63_2 (by decide) (by decide) pass63_2

private def prec63_3 : ℕ := 0x3343434343333333333353353344334435533533334544333443535343533443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass63_3 : vtest9 267426880 64 8192 prec63_3=true := by decide +kernel
private theorem cert63_3 : Covers 267426880 268475456 :=
  covers_seven 267426880 64 8192 prec63_3 (by decide) (by decide) pass63_3

private theorem cert63 : Covers 264281152 268475456 := (covers_join cert63_0 (covers_join cert63_1 (covers_join cert63_2 cert63_3)))

private def prec64_0 : ℕ := 0x5445333433434443334393364454533645343454533353444433435363333344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass64_0 : vtest9 268475456 64 8192 prec64_0=true := by decide +kernel
private theorem cert64_0 : Covers 268475456 269524032 :=
  covers_seven 268475456 64 8192 prec64_0 (by decide) (by decide) pass64_0

private def prec64_1 : ℕ := 0x4357433334343344344444334334474353355533453334445335434354353433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass64_1 : vtest9 269524032 64 8192 prec64_1=true := by decide +kernel
private theorem cert64_1 : Covers 269524032 270572608 :=
  covers_seven 269524032 64 8192 prec64_1 (by decide) (by decide) pass64_1

private def prec64_2 : ℕ := 0x4333333453445334343334333433643334334334443343343433345643333533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass64_2 : vtest9 270572608 64 8192 prec64_2=true := by decide +kernel
private theorem cert64_2 : Covers 270572608 271621184 :=
  covers_seven 270572608 64 8192 prec64_2 (by decide) (by decide) pass64_2

private def prec64_3 : ℕ := 0x4333333353433333434343333353533335554343453333336363344444335333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass64_3 : vtest9 271621184 64 8192 prec64_3=true := by decide +kernel
private theorem cert64_3 : Covers 271621184 272669760 :=
  covers_seven 271621184 64 8192 prec64_3 (by decide) (by decide) pass64_3

private theorem cert64 : Covers 268475456 272669760 := (covers_join cert64_0 (covers_join cert64_1 (covers_join cert64_2 cert64_3)))

private def prec65_0 : ℕ := 0x3334454334333335433435363334438433353363366443334354434333344333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass65_0 : vtest9 272669760 64 8192 prec65_0=true := by decide +kernel
private theorem cert65_0 : Covers 272669760 273718336 :=
  covers_seven 272669760 64 8192 prec65_0 (by decide) (by decide) pass65_0

private def prec65_1 : ℕ := 0x4354333435443353334343345333634644446554543643346333634353435443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass65_1 : vtest9 273718336 64 8192 prec65_1=true := by decide +kernel
private theorem cert65_1 : Covers 273718336 274766912 :=
  covers_seven 273718336 64 8192 prec65_1 (by decide) (by decide) pass65_1

private def prec65_2 : ℕ := 0x4444343433334344333533454433333334344543453333633453343344433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass65_2 : vtest9 274766912 64 8192 prec65_2=true := by decide +kernel
private theorem cert65_2 : Covers 274766912 275815488 :=
  covers_seven 274766912 64 8192 prec65_2 (by decide) (by decide) pass65_2

private def prec65_3 : ℕ := 0x6333353343343555433333534443543334347333634433434444334463544333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass65_3 : vtest9 275815488 64 8192 prec65_3=true := by decide +kernel
private theorem cert65_3 : Covers 275815488 276864064 :=
  covers_seven 275815488 64 8192 prec65_3 (by decide) (by decide) pass65_3

private theorem cert65 : Covers 272669760 276864064 := (covers_join cert65_0 (covers_join cert65_1 (covers_join cert65_2 cert65_3)))

private def prec66_0 : ℕ := 0x3453434543333465333345363433443445443335356333435543434333433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass66_0 : vtest9 276864064 64 8192 prec66_0=true := by decide +kernel
private theorem cert66_0 : Covers 276864064 277912640 :=
  covers_seven 276864064 64 8192 prec66_0 (by decide) (by decide) pass66_0

private def prec66_1 : ℕ := 0x3336334343333333346334453443634343343338433334433434343333354334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass66_1 : vtest9 277912640 64 8192 prec66_1=true := by decide +kernel
private theorem cert66_1 : Covers 277912640 278961216 :=
  covers_seven 277912640 64 8192 prec66_1 (by decide) (by decide) pass66_1

private def prec66_2 : ℕ := 0x3343353335345534646443343344444433344333643335333533433455344534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass66_2 : vtest9 278961216 64 8192 prec66_2=true := by decide +kernel
private theorem cert66_2 : Covers 278961216 280009792 :=
  covers_seven 278961216 64 8192 prec66_2 (by decide) (by decide) pass66_2

private def prec66_3 : ℕ := 0x3533533344334468335643343533355433343357344453333336335433343643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass66_3 : vtest9 280009792 64 8192 prec66_3=true := by decide +kernel
private theorem cert66_3 : Covers 280009792 281058368 :=
  covers_seven 280009792 64 8192 prec66_3 (by decide) (by decide) pass66_3

private theorem cert66 : Covers 276864064 281058368 := (covers_join cert66_0 (covers_join cert66_1 (covers_join cert66_2 cert66_3)))

private def prec67_0 : ℕ := 0x5334334335333443433533333335564343333543336438333334433343434433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass67_0 : vtest9 281058368 64 8192 prec67_0=true := by decide +kernel
private theorem cert67_0 : Covers 281058368 282106944 :=
  covers_seven 281058368 64 8192 prec67_0 (by decide) (by decide) pass67_0

private def prec67_1 : ℕ := 0x5645333544535345333746433335343653445343443374453435333543433853
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass67_1 : vtest9 282106944 64 8192 prec67_1=true := by decide +kernel
private theorem cert67_1 : Covers 282106944 283155520 :=
  covers_seven 282106944 64 8192 prec67_1 (by decide) (by decide) pass67_1

private def prec67_2 : ℕ := 0x4634464344444633546333335344333335343336753343383333335434434344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass67_2 : vtest9 283155520 64 8192 prec67_2=true := by decide +kernel
private theorem cert67_2 : Covers 283155520 284204096 :=
  covers_seven 283155520 64 8192 prec67_2 (by decide) (by decide) pass67_2

private def prec67_3 : ℕ := 0x3344454445433533334344335333333354453435333345734333343343434333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass67_3 : vtest9 284204096 64 8192 prec67_3=true := by decide +kernel
private theorem cert67_3 : Covers 284204096 285252672 :=
  covers_seven 284204096 64 8192 prec67_3 (by decide) (by decide) pass67_3

private theorem cert67 : Covers 281058368 285252672 := (covers_join cert67_0 (covers_join cert67_1 (covers_join cert67_2 cert67_3)))

private def prec68_0 : ℕ := 0x3633343335345335534433634433443435434644466544653334335535333453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass68_0 : vtest9 285252672 64 8192 prec68_0=true := by decide +kernel
private theorem cert68_0 : Covers 285252672 286301248 :=
  covers_seven 285252672 64 8192 prec68_0 (by decide) (by decide) pass68_0

private def prec68_1 : ℕ := 0x3563633633344333633443345334333553443433533443354333444444634346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass68_1 : vtest9 286301248 64 8192 prec68_1=true := by decide +kernel
private theorem cert68_1 : Covers 286301248 287349824 :=
  covers_seven 286301248 64 8192 prec68_1 (by decide) (by decide) pass68_1

private def prec68_2 : ℕ := 0x4333333345374473333443333633343444333333534336343444433454453436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass68_2 : vtest9 287349824 64 8192 prec68_2=true := by decide +kernel
private theorem cert68_2 : Covers 287349824 288398400 :=
  covers_seven 287349824 64 8192 prec68_2 (by decide) (by decide) pass68_2

private def prec68_3 : ℕ := 0x4337344343334333444433453343334436433333433563333343433633437435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass68_3 : vtest9 288398400 64 8192 prec68_3=true := by decide +kernel
private theorem cert68_3 : Covers 288398400 289446976 :=
  covers_seven 288398400 64 8192 prec68_3 (by decide) (by decide) pass68_3

private theorem cert68 : Covers 285252672 289446976 := (covers_join cert68_0 (covers_join cert68_1 (covers_join cert68_2 cert68_3)))

private def prec69_0 : ℕ := 0x3444335343346333333344453633544445444543434843334334343444344434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass69_0 : vtest9 289446976 64 8192 prec69_0=true := by decide +kernel
private theorem cert69_0 : Covers 289446976 290495552 :=
  covers_seven 289446976 64 8192 prec69_0 (by decide) (by decide) pass69_0

private def prec69_1 : ℕ := 0x5643333345334334345443333333353333333533543333433333434334456533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass69_1 : vtest9 290495552 64 8192 prec69_1=true := by decide +kernel
private theorem cert69_1 : Covers 290495552 291544128 :=
  covers_seven 290495552 64 8192 prec69_1 (by decide) (by decide) pass69_1

private def prec69_2 : ℕ := 0x3544334533549334334343344333333335337545434345343454334333355343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass69_2 : vtest9 291544128 64 8192 prec69_2=true := by decide +kernel
private theorem cert69_2 : Covers 291544128 292592704 :=
  covers_seven 291544128 64 8192 prec69_2 (by decide) (by decide) pass69_2

private def prec69_3 : ℕ := 0x4345333434354433335443344333653545544336353454543353333464434363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass69_3 : vtest9 292592704 64 8192 prec69_3=true := by decide +kernel
private theorem cert69_3 : Covers 292592704 293641280 :=
  covers_seven 292592704 64 8192 prec69_3 (by decide) (by decide) pass69_3

private theorem cert69 : Covers 289446976 293641280 := (covers_join cert69_0 (covers_join cert69_1 (covers_join cert69_2 cert69_3)))

private def prec70_0 : ℕ := 0x3733333343543443344433443734534433533343443433343444343343334444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass70_0 : vtest9 293641280 64 8192 prec70_0=true := by decide +kernel
private theorem cert70_0 : Covers 293641280 294689856 :=
  covers_seven 293641280 64 8192 prec70_0 (by decide) (by decide) pass70_0

private def prec70_1 : ℕ := 0x4444333533433345434435444363333333435333333444434373334344334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass70_1 : vtest9 294689856 64 8192 prec70_1=true := by decide +kernel
private theorem cert70_1 : Covers 294689856 295738432 :=
  covers_seven 294689856 64 8192 prec70_1 (by decide) (by decide) pass70_1

private def prec70_2 : ℕ := 0x3333533543443363334433345443443533347434433334334444546333333553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass70_2 : vtest9 295738432 64 8192 prec70_2=true := by decide +kernel
private theorem cert70_2 : Covers 295738432 296787008 :=
  covers_seven 295738432 64 8192 prec70_2 (by decide) (by decide) pass70_2

private def prec70_3 : ℕ := 0x3334434336444433444533436333333333334553444346443333433433434344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass70_3 : vtest9 296787008 64 8192 prec70_3=true := by decide +kernel
private theorem cert70_3 : Covers 296787008 297835584 :=
  covers_seven 296787008 64 8192 prec70_3 (by decide) (by decide) pass70_3

private theorem cert70 : Covers 293641280 297835584 := (covers_join cert70_0 (covers_join cert70_1 (covers_join cert70_2 cert70_3)))

private def prec71_0 : ℕ := 0x4333344533433333465375453544336443443364435343344333333443344535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass71_0 : vtest9 297835584 64 8192 prec71_0=true := by decide +kernel
private theorem cert71_0 : Covers 297835584 298884160 :=
  covers_seven 297835584 64 8192 prec71_0 (by decide) (by decide) pass71_0

private def prec71_1 : ℕ := 0x3333533454333435435443333434353353443333433333343444344433453334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass71_1 : vtest9 298884160 64 8192 prec71_1=true := by decide +kernel
private theorem cert71_1 : Covers 298884160 299932736 :=
  covers_seven 298884160 64 8192 prec71_1 (by decide) (by decide) pass71_1

private def prec71_2 : ℕ := 0x3544443343343334433444534443433343365337445473443337544333345374
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass71_2 : vtest9 299932736 64 8192 prec71_2=true := by decide +kernel
private theorem cert71_2 : Covers 299932736 300981312 :=
  covers_seven 299932736 64 8192 prec71_2 (by decide) (by decide) pass71_2

private def prec71_3 : ℕ := 0x3333364643333334344355433333334334544553533443443343343453543543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass71_3 : vtest9 300981312 64 8192 prec71_3=true := by decide +kernel
private theorem cert71_3 : Covers 300981312 302029888 :=
  covers_seven 300981312 64 8192 prec71_3 (by decide) (by decide) pass71_3

private theorem cert71 : Covers 297835584 302029888 := (covers_join cert71_0 (covers_join cert71_1 (covers_join cert71_2 cert71_3)))

private def prec72_0 : ℕ := 0x5543355635564353444636445445433333334333353434434333433445343634
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass72_0 : vtest9 302029888 64 8192 prec72_0=true := by decide +kernel
private theorem cert72_0 : Covers 302029888 303078464 :=
  covers_seven 302029888 64 8192 prec72_0 (by decide) (by decide) pass72_0

private def prec72_1 : ℕ := 0x7443343535345444354433533433434344353434334534455433334343434463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass72_1 : vtest9 303078464 64 8192 prec72_1=true := by decide +kernel
private theorem cert72_1 : Covers 303078464 304127040 :=
  covers_seven 303078464 64 8192 prec72_1 (by decide) (by decide) pass72_1

private def prec72_2 : ℕ := 0x3333343354534346335535533333335444633333334335333444454334433353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass72_2 : vtest9 304127040 64 8192 prec72_2=true := by decide +kernel
private theorem cert72_2 : Covers 304127040 305175616 :=
  covers_seven 304127040 64 8192 prec72_2 (by decide) (by decide) pass72_2

private def prec72_3 : ℕ := 0x4363335435534434343744334433343433654433333333334443433334433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass72_3 : vtest9 305175616 64 8192 prec72_3=true := by decide +kernel
private theorem cert72_3 : Covers 305175616 306224192 :=
  covers_seven 305175616 64 8192 prec72_3 (by decide) (by decide) pass72_3

private theorem cert72 : Covers 302029888 306224192 := (covers_join cert72_0 (covers_join cert72_1 (covers_join cert72_2 cert72_3)))

private def prec73_0 : ℕ := 0x3343333333354643343433335333433434333334434343753333333564334653
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass73_0 : vtest9 306224192 64 8192 prec73_0=true := by decide +kernel
private theorem cert73_0 : Covers 306224192 307272768 :=
  covers_seven 306224192 64 8192 prec73_0 (by decide) (by decide) pass73_0

private def prec73_1 : ℕ := 0x3434455434444544333346533343534374353436475443443633434334443343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass73_1 : vtest9 307272768 64 8192 prec73_1=true := by decide +kernel
private theorem cert73_1 : Covers 307272768 308321344 :=
  covers_seven 307272768 64 8192 prec73_1 (by decide) (by decide) pass73_1

private def prec73_2 : ℕ := 0x3333334334434433337344334436434353466333534544333444344334364433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass73_2 : vtest9 308321344 64 8192 prec73_2=true := by decide +kernel
private theorem cert73_2 : Covers 308321344 309369920 :=
  covers_seven 308321344 64 8192 prec73_2 (by decide) (by decide) pass73_2

private def prec73_3 : ℕ := 0x3333335533333344334335335435334333543743373343333443333343343443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass73_3 : vtest9 309369920 64 8192 prec73_3=true := by decide +kernel
private theorem cert73_3 : Covers 309369920 310418496 :=
  covers_seven 309369920 64 8192 prec73_3 (by decide) (by decide) pass73_3

private theorem cert73 : Covers 306224192 310418496 := (covers_join cert73_0 (covers_join cert73_1 (covers_join cert73_2 cert73_3)))

private def prec74_0 : ℕ := 0x3454535434453333353343334353333363344463435555634433343334753334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass74_0 : vtest9 310418496 64 8192 prec74_0=true := by decide +kernel
private theorem cert74_0 : Covers 310418496 311467072 :=
  covers_seven 310418496 64 8192 prec74_0 (by decide) (by decide) pass74_0

private def prec74_1 : ℕ := 0x3353336334744345353443334375533333334433333444454343535534334434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass74_1 : vtest9 311467072 64 8192 prec74_1=true := by decide +kernel
private theorem cert74_1 : Covers 311467072 312515648 :=
  covers_seven 311467072 64 8192 prec74_1 (by decide) (by decide) pass74_1

private def prec74_2 : ℕ := 0x5333334343953435343335433736734533534455453433343444333343453453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass74_2 : vtest9 312515648 64 8192 prec74_2=true := by decide +kernel
private theorem cert74_2 : Covers 312515648 313564224 :=
  covers_seven 312515648 64 8192 prec74_2 (by decide) (by decide) pass74_2

private def prec74_3 : ℕ := 0x4435633443333444473353334333334333364335353434333343343433433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass74_3 : vtest9 313564224 64 8192 prec74_3=true := by decide +kernel
private theorem cert74_3 : Covers 313564224 314612800 :=
  covers_seven 313564224 64 8192 prec74_3 (by decide) (by decide) pass74_3

private theorem cert74 : Covers 310418496 314612800 := (covers_join cert74_0 (covers_join cert74_1 (covers_join cert74_2 cert74_3)))

private def prec75_0 : ℕ := 0x4343456334534345554443435454335333533345353345434548433743333344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass75_0 : vtest9 314612800 64 8192 prec75_0=true := by decide +kernel
private theorem cert75_0 : Covers 314612800 315661376 :=
  covers_seven 314612800 64 8192 prec75_0 (by decide) (by decide) pass75_0

private def prec75_1 : ℕ := 0x4456333535533353433334344333353634453543443545456337333534333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass75_1 : vtest9 315661376 64 8192 prec75_1=true := by decide +kernel
private theorem cert75_1 : Covers 315661376 316709952 :=
  covers_seven 315661376 64 8192 prec75_1 (by decide) (by decide) pass75_1

private def prec75_2 : ℕ := 0x3334444333443334354333344345333353336344433433534333344533433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass75_2 : vtest9 316709952 64 8192 prec75_2=true := by decide +kernel
private theorem cert75_2 : Covers 316709952 317758528 :=
  covers_seven 316709952 64 8192 prec75_2 (by decide) (by decide) pass75_2

private def prec75_3 : ℕ := 0x3335634444455354463335334353433343344393333358533333433353343434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass75_3 : vtest9 317758528 64 8192 prec75_3=true := by decide +kernel
private theorem cert75_3 : Covers 317758528 318807104 :=
  covers_seven 317758528 64 8192 prec75_3 (by decide) (by decide) pass75_3

private theorem cert75 : Covers 314612800 318807104 := (covers_join cert75_0 (covers_join cert75_1 (covers_join cert75_2 cert75_3)))

private def prec76_0 : ℕ := 0x4344335344537343333333445634333453733454435345435333333343353533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass76_0 : vtest9 318807104 64 8192 prec76_0=true := by decide +kernel
private theorem cert76_0 : Covers 318807104 319855680 :=
  covers_seven 318807104 64 8192 prec76_0 (by decide) (by decide) pass76_0

private def prec76_1 : ℕ := 0x4333333343363334544455633384536345543344343444337364434343433335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass76_1 : vtest9 319855680 64 8192 prec76_1=true := by decide +kernel
private theorem cert76_1 : Covers 319855680 320904256 :=
  covers_seven 319855680 64 8192 prec76_1 (by decide) (by decide) pass76_1

private def prec76_2 : ℕ := 0x4335463333334533434334336353354334474343344353453343433445343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass76_2 : vtest9 320904256 64 8192 prec76_2=true := by decide +kernel
private theorem cert76_2 : Covers 320904256 321952832 :=
  covers_seven 320904256 64 8192 prec76_2 (by decide) (by decide) pass76_2

private def prec76_3 : ℕ := 0x3543335336334333333743433545473334433433345354443533333545434444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass76_3 : vtest9 321952832 64 8192 prec76_3=true := by decide +kernel
private theorem cert76_3 : Covers 321952832 323001408 :=
  covers_seven 321952832 64 8192 prec76_3 (by decide) (by decide) pass76_3

private theorem cert76 : Covers 318807104 323001408 := (covers_join cert76_0 (covers_join cert76_1 (covers_join cert76_2 cert76_3)))

private def prec77_0 : ℕ := 0x5343433335343343433333335343546343335535343448333333335533434433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass77_0 : vtest9 323001408 64 8192 prec77_0=true := by decide +kernel
private theorem cert77_0 : Covers 323001408 324049984 :=
  covers_seven 323001408 64 8192 prec77_0 (by decide) (by decide) pass77_0

private def prec77_1 : ℕ := 0x3353333454333533443343353343533433633343344633336533533345333336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass77_1 : vtest9 324049984 64 8192 prec77_1=true := by decide +kernel
private theorem cert77_1 : Covers 324049984 325098560 :=
  covers_seven 324049984 64 8192 prec77_1 (by decide) (by decide) pass77_1

private def prec77_2 : ℕ := 0x4333433334743356443436654434443533333346345433334333445433545345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass77_2 : vtest9 325098560 64 8192 prec77_2=true := by decide +kernel
private theorem cert77_2 : Covers 325098560 326147136 :=
  covers_seven 325098560 64 8192 prec77_2 (by decide) (by decide) pass77_2

private def prec77_3 : ℕ := 0x3333543435433334476663344343364334444545463333454333354333343345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass77_3 : vtest9 326147136 64 8192 prec77_3=true := by decide +kernel
private theorem cert77_3 : Covers 326147136 327195712 :=
  covers_seven 326147136 64 8192 prec77_3 (by decide) (by decide) pass77_3

private theorem cert77 : Covers 323001408 327195712 := (covers_join cert77_0 (covers_join cert77_1 (covers_join cert77_2 cert77_3)))

private def prec78_0 : ℕ := 0x3333433543474333353444434433555443433334554533345433333345334443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass78_0 : vtest9 327195712 64 8192 prec78_0=true := by decide +kernel
private theorem cert78_0 : Covers 327195712 328244288 :=
  covers_seven 327195712 64 8192 prec78_0 (by decide) (by decide) pass78_0

private def prec78_1 : ℕ := 0x4334434445353355334433453343335433335634333333333464333433383443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass78_1 : vtest9 328244288 64 8192 prec78_1=true := by decide +kernel
private theorem cert78_1 : Covers 328244288 329292864 :=
  covers_seven 328244288 64 8192 prec78_1 (by decide) (by decide) pass78_1

private def prec78_2 : ℕ := 0x5333433344453443443333434334333334433535333433635333343453554364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass78_2 : vtest9 329292864 64 8192 prec78_2=true := by decide +kernel
private theorem cert78_2 : Covers 329292864 330341440 :=
  covers_seven 329292864 64 8192 prec78_2 (by decide) (by decide) pass78_2

private def prec78_3 : ℕ := 0x5435443464353334333353343433433653334343445443433733443343464434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass78_3 : vtest9 330341440 64 8192 prec78_3=true := by decide +kernel
private theorem cert78_3 : Covers 330341440 331390016 :=
  covers_seven 330341440 64 8192 prec78_3 (by decide) (by decide) pass78_3

private theorem cert78 : Covers 327195712 331390016 := (covers_join cert78_0 (covers_join cert78_1 (covers_join cert78_2 cert78_3)))

private def prec79_0 : ℕ := 0x3334473463443333444444343334433433353343343333434344534443343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass79_0 : vtest9 331390016 64 8192 prec79_0=true := by decide +kernel
private theorem cert79_0 : Covers 331390016 332438592 :=
  covers_seven 331390016 64 8192 prec79_0 (by decide) (by decide) pass79_0

private def prec79_1 : ℕ := 0x4333443334444533365343443445333353643433353548334344343433353633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass79_1 : vtest9 332438592 64 8192 prec79_1=true := by decide +kernel
private theorem cert79_1 : Covers 332438592 333487168 :=
  covers_seven 332438592 64 8192 prec79_1 (by decide) (by decide) pass79_1

private def prec79_2 : ℕ := 0x5445333344344335343353333435434555434333433434333344543463446335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass79_2 : vtest9 333487168 64 8192 prec79_2=true := by decide +kernel
private theorem cert79_2 : Covers 333487168 334535744 :=
  covers_seven 333487168 64 8192 prec79_2 (by decide) (by decide) pass79_2

private def prec79_3 : ℕ := 0x4356453444543443345443343335343343344335343334443433435334334334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass79_3 : vtest9 334535744 64 8192 prec79_3=true := by decide +kernel
private theorem cert79_3 : Covers 334535744 335584320 :=
  covers_seven 334535744 64 8192 prec79_3 (by decide) (by decide) pass79_3

private theorem cert79 : Covers 331390016 335584320 := (covers_join cert79_0 (covers_join cert79_1 (covers_join cert79_2 cert79_3)))

private def prec80_0 : ℕ := 0x4444643335454634335543443334543333434334365444344543333463334433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass80_0 : vtest9 335584320 64 8192 prec80_0=true := by decide +kernel
private theorem cert80_0 : Covers 335584320 336632896 :=
  covers_seven 335584320 64 8192 prec80_0 (by decide) (by decide) pass80_0

private def prec80_1 : ℕ := 0x3353353454333435333343353537333456353535333343334555433363443353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass80_1 : vtest9 336632896 64 8192 prec80_1=true := by decide +kernel
private theorem cert80_1 : Covers 336632896 337681472 :=
  covers_seven 336632896 64 8192 prec80_1 (by decide) (by decide) pass80_1

private def prec80_2 : ℕ := 0x5364833336333433445445344333343344753335433443434334335336534334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass80_2 : vtest9 337681472 64 8192 prec80_2=true := by decide +kernel
private theorem cert80_2 : Covers 337681472 338730048 :=
  covers_seven 337681472 64 8192 prec80_2 (by decide) (by decide) pass80_2

private def prec80_3 : ℕ := 0x3553543334336635333455433354353433354336433533443463336334535446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass80_3 : vtest9 338730048 64 8192 prec80_3=true := by decide +kernel
private theorem cert80_3 : Covers 338730048 339778624 :=
  covers_seven 338730048 64 8192 prec80_3 (by decide) (by decide) pass80_3

private theorem cert80 : Covers 335584320 339778624 := (covers_join cert80_0 (covers_join cert80_1 (covers_join cert80_2 cert80_3)))

private def prec81_0 : ℕ := 0x4353333354433534334434455345343434333653433434335433334433344433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass81_0 : vtest9 339778624 64 8192 prec81_0=true := by decide +kernel
private theorem cert81_0 : Covers 339778624 340827200 :=
  covers_seven 339778624 64 8192 prec81_0 (by decide) (by decide) pass81_0

private def prec81_1 : ℕ := 0x3343734344333333334544433333443443333334546434333435345333453333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass81_1 : vtest9 340827200 64 8192 prec81_1=true := by decide +kernel
private theorem cert81_1 : Covers 340827200 341875776 :=
  covers_seven 340827200 64 8192 prec81_1 (by decide) (by decide) pass81_1

private def prec81_2 : ℕ := 0x5444543334353433334445634534443354344334533443353534343333453343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass81_2 : vtest9 341875776 64 8192 prec81_2=true := by decide +kernel
private theorem cert81_2 : Covers 341875776 342924352 :=
  covers_seven 341875776 64 8192 prec81_2 (by decide) (by decide) pass81_2

private def prec81_3 : ℕ := 0x3433454533533334353443333333444533333434383434444454433333333494
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass81_3 : vtest9 342924352 64 8192 prec81_3=true := by decide +kernel
private theorem cert81_3 : Covers 342924352 343972928 :=
  covers_seven 342924352 64 8192 prec81_3 (by decide) (by decide) pass81_3

private theorem cert81 : Covers 339778624 343972928 := (covers_join cert81_0 (covers_join cert81_1 (covers_join cert81_2 cert81_3)))

private def prec82_0 : ℕ := 0x4534463334336434433343553553333334443443434333333343456373333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass82_0 : vtest9 343972928 64 8192 prec82_0=true := by decide +kernel
private theorem cert82_0 : Covers 343972928 345021504 :=
  covers_seven 343972928 64 8192 prec82_0 (by decide) (by decide) pass82_0

private def prec82_1 : ℕ := 0x4334433343345344433335453434433334333334453843334343363463433353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass82_1 : vtest9 345021504 64 8192 prec82_1=true := by decide +kernel
private theorem cert82_1 : Covers 345021504 346070080 :=
  covers_seven 345021504 64 8192 prec82_1 (by decide) (by decide) pass82_1

private def prec82_2 : ℕ := 0x5343354553443433354444353447433373334555445365546436354333364645
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass82_2 : vtest9 346070080 64 8192 prec82_2=true := by decide +kernel
private theorem cert82_2 : Covers 346070080 347118656 :=
  covers_seven 346070080 64 8192 prec82_2 (by decide) (by decide) pass82_2

private def prec82_3 : ℕ := 0x3434335544435333433343335354353433353434643343433333334336345443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass82_3 : vtest9 347118656 64 8192 prec82_3=true := by decide +kernel
private theorem cert82_3 : Covers 347118656 348167232 :=
  covers_seven 347118656 64 8192 prec82_3 (by decide) (by decide) pass82_3

private theorem cert82 : Covers 343972928 348167232 := (covers_join cert82_0 (covers_join cert82_1 (covers_join cert82_2 cert82_3)))

private def prec83_0 : ℕ := 0x4436433433335353543334343433353345433333453443433434334444345433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass83_0 : vtest9 348167232 64 8192 prec83_0=true := by decide +kernel
private theorem cert83_0 : Covers 348167232 349215808 :=
  covers_seven 348167232 64 8192 prec83_0 (by decide) (by decide) pass83_0

private def prec83_1 : ℕ := 0x4433434433436433543543434545353433334354444444634354443433533333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass83_1 : vtest9 349215808 64 8192 prec83_1=true := by decide +kernel
private theorem cert83_1 : Covers 349215808 350264384 :=
  covers_seven 349215808 64 8192 prec83_1 (by decide) (by decide) pass83_1

private def prec83_2 : ℕ := 0x3333433333343534533454334433346453343443333334445333444353333573
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass83_2 : vtest9 350264384 64 8192 prec83_2=true := by decide +kernel
private theorem cert83_2 : Covers 350264384 351312960 :=
  covers_seven 350264384 64 8192 prec83_2 (by decide) (by decide) pass83_2

private def prec83_3 : ℕ := 0x3634335443345333543335343333533654334443443335343555434333544333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass83_3 : vtest9 351312960 64 8192 prec83_3=true := by decide +kernel
private theorem cert83_3 : Covers 351312960 352361536 :=
  covers_seven 351312960 64 8192 prec83_3 (by decide) (by decide) pass83_3

private theorem cert83 : Covers 348167232 352361536 := (covers_join cert83_0 (covers_join cert83_1 (covers_join cert83_2 cert83_3)))

private def prec84_0 : ℕ := 0x4337333455543545435353344533533333343433333333553443333443345343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass84_0 : vtest9 352361536 64 8192 prec84_0=true := by decide +kernel
private theorem cert84_0 : Covers 352361536 353410112 :=
  covers_seven 352361536 64 8192 prec84_0 (by decide) (by decide) pass84_0

private def prec84_1 : ℕ := 0x4634463433443334334345354534433533343436436543434335333345443435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass84_1 : vtest9 353410112 64 8192 prec84_1=true := by decide +kernel
private theorem cert84_1 : Covers 353410112 354458688 :=
  covers_seven 353410112 64 8192 prec84_1 (by decide) (by decide) pass84_1

private def prec84_2 : ℕ := 0x3353333335344353333336453354343454433334533743543534455454454533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass84_2 : vtest9 354458688 64 8192 prec84_2=true := by decide +kernel
private theorem cert84_2 : Covers 354458688 355507264 :=
  covers_seven 354458688 64 8192 prec84_2 (by decide) (by decide) pass84_2

private def prec84_3 : ℕ := 0x3433533344434445343344354333334346343433363334354343545453354334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass84_3 : vtest9 355507264 64 8192 prec84_3=true := by decide +kernel
private theorem cert84_3 : Covers 355507264 356555840 :=
  covers_seven 355507264 64 8192 prec84_3 (by decide) (by decide) pass84_3

private theorem cert84 : Covers 352361536 356555840 := (covers_join cert84_0 (covers_join cert84_1 (covers_join cert84_2 cert84_3)))

private def prec85_0 : ℕ := 0x34353333333433343a4446533335544344365634334343343333335444434438
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass85_0 : vtest9 356555840 64 8192 prec85_0=true := by decide +kernel
private theorem cert85_0 : Covers 356555840 357604416 :=
  covers_seven 356555840 64 8192 prec85_0 (by decide) (by decide) pass85_0

private def prec85_1 : ℕ := 0x9343443333435335333445353363335433334533433433333333543335443433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass85_1 : vtest9 357604416 64 8192 prec85_1=true := by decide +kernel
private theorem cert85_1 : Covers 357604416 358652992 :=
  covers_seven 357604416 64 8192 prec85_1 (by decide) (by decide) pass85_1

private def prec85_2 : ℕ := 0x4443434333643544643343435444453333553333393463343345334334343633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass85_2 : vtest9 358652992 64 8192 prec85_2=true := by decide +kernel
private theorem cert85_2 : Covers 358652992 359701568 :=
  covers_seven 358652992 64 8192 prec85_2 (by decide) (by decide) pass85_2

private def prec85_3 : ℕ := 0x5635333333333544433334333543333634434444353434345335536354335343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass85_3 : vtest9 359701568 64 8192 prec85_3=true := by decide +kernel
private theorem cert85_3 : Covers 359701568 360750144 :=
  covers_seven 359701568 64 8192 prec85_3 (by decide) (by decide) pass85_3

private theorem cert85 : Covers 356555840 360750144 := (covers_join cert85_0 (covers_join cert85_1 (covers_join cert85_2 cert85_3)))

private def prec86_0 : ℕ := 0x4448353534834333535383353434333644433344333334336334443343634343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass86_0 : vtest9 360750144 64 8192 prec86_0=true := by decide +kernel
private theorem cert86_0 : Covers 360750144 361798720 :=
  covers_seven 360750144 64 8192 prec86_0 (by decide) (by decide) pass86_0

private def prec86_1 : ℕ := 0x3333334633353334563543334343635344533534463333455333333343343454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass86_1 : vtest9 361798720 64 8192 prec86_1=true := by decide +kernel
private theorem cert86_1 : Covers 361798720 362847296 :=
  covers_seven 361798720 64 8192 prec86_1 (by decide) (by decide) pass86_1

private def prec86_2 : ℕ := 0x3333435363635543333334648433334433335354334333663574333333344443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass86_2 : vtest9 362847296 64 8192 prec86_2=true := by decide +kernel
private theorem cert86_2 : Covers 362847296 363895872 :=
  covers_seven 362847296 64 8192 prec86_2 (by decide) (by decide) pass86_2

private def prec86_3 : ℕ := 0x3344465343334334933533345333444334343443443654444334445334333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass86_3 : vtest9 363895872 64 8192 prec86_3=true := by decide +kernel
private theorem cert86_3 : Covers 363895872 364944448 :=
  covers_seven 363895872 64 8192 prec86_3 (by decide) (by decide) pass86_3

private theorem cert86 : Covers 360750144 364944448 := (covers_join cert86_0 (covers_join cert86_1 (covers_join cert86_2 cert86_3)))

private def prec87_0 : ℕ := 0x3433433343353453443553433333333343445434343453534433444453453343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass87_0 : vtest9 364944448 64 8192 prec87_0=true := by decide +kernel
private theorem cert87_0 : Covers 364944448 365993024 :=
  covers_seven 364944448 64 8192 prec87_0 (by decide) (by decide) pass87_0

private def prec87_1 : ℕ := 0x6334654433334345343653336343345353343443334333437435534453333544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass87_1 : vtest9 365993024 64 8192 prec87_1=true := by decide +kernel
private theorem cert87_1 : Covers 365993024 367041600 :=
  covers_seven 365993024 64 8192 prec87_1 (by decide) (by decide) pass87_1

private def prec87_2 : ℕ := 0x3433333434334334334443436543333335364333344333344334346343743354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass87_2 : vtest9 367041600 64 8192 prec87_2=true := by decide +kernel
private theorem cert87_2 : Covers 367041600 368090176 :=
  covers_seven 367041600 64 8192 prec87_2 (by decide) (by decide) pass87_2

private def prec87_3 : ℕ := 0x3453333434455345333433434533333336333343463334333334333633335433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass87_3 : vtest9 368090176 64 8192 prec87_3=true := by decide +kernel
private theorem cert87_3 : Covers 368090176 369138752 :=
  covers_seven 368090176 64 8192 prec87_3 (by decide) (by decide) pass87_3

private theorem cert87 : Covers 364944448 369138752 := (covers_join cert87_0 (covers_join cert87_1 (covers_join cert87_2 cert87_3)))

private def prec88_0 : ℕ := 0x3353335563556334333433433333445447334553443643443333336333333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass88_0 : vtest9 369138752 64 8192 prec88_0=true := by decide +kernel
private theorem cert88_0 : Covers 369138752 370187328 :=
  covers_seven 369138752 64 8192 prec88_0 (by decide) (by decide) pass88_0

private def prec88_1 : ℕ := 0x5435434454354374533353333434333474436335354345343333344333543535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass88_1 : vtest9 370187328 64 8192 prec88_1=true := by decide +kernel
private theorem cert88_1 : Covers 370187328 371235904 :=
  covers_seven 370187328 64 8192 prec88_1 (by decide) (by decide) pass88_1

private def prec88_2 : ℕ := 0x3463433333433333333435433344337353433563634333433534433343333345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass88_2 : vtest9 371235904 64 8192 prec88_2=true := by decide +kernel
private theorem cert88_2 : Covers 371235904 372284480 :=
  covers_seven 371235904 64 8192 prec88_2 (by decide) (by decide) pass88_2

private def prec88_3 : ℕ := 0x4553333334345434345333335384433333334333333363533444333343343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass88_3 : vtest9 372284480 64 8192 prec88_3=true := by decide +kernel
private theorem cert88_3 : Covers 372284480 373333056 :=
  covers_seven 372284480 64 8192 prec88_3 (by decide) (by decide) pass88_3

private theorem cert88 : Covers 369138752 373333056 := (covers_join cert88_0 (covers_join cert88_1 (covers_join cert88_2 cert88_3)))

private def prec89_0 : ℕ := 0x3453633354333433347443454333433333335534333383334533336334334455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass89_0 : vtest9 373333056 64 8192 prec89_0=true := by decide +kernel
private theorem cert89_0 : Covers 373333056 374381632 :=
  covers_seven 373333056 64 8192 prec89_0 (by decide) (by decide) pass89_0

private def prec89_1 : ℕ := 0x5433534354533533445334535343343543434335464434333334353354334334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass89_1 : vtest9 374381632 64 8192 prec89_1=true := by decide +kernel
private theorem cert89_1 : Covers 374381632 375430208 :=
  covers_seven 374381632 64 8192 prec89_1 (by decide) (by decide) pass89_1

private def prec89_2 : ℕ := 0x4454633434343333334533333335733433333443453336434543543833534363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass89_2 : vtest9 375430208 64 8192 prec89_2=true := by decide +kernel
private theorem cert89_2 : Covers 375430208 376478784 :=
  covers_seven 375430208 64 8192 prec89_2 (by decide) (by decide) pass89_2

private def prec89_3 : ℕ := 0x3533433434333435444535343534343335364433456535334544435343333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass89_3 : vtest9 376478784 64 8192 prec89_3=true := by decide +kernel
private theorem cert89_3 : Covers 376478784 377527360 :=
  covers_seven 376478784 64 8192 prec89_3 (by decide) (by decide) pass89_3

private theorem cert89 : Covers 373333056 377527360 := (covers_join cert89_0 (covers_join cert89_1 (covers_join cert89_2 cert89_3)))

private def prec90_0 : ℕ := 0x3343434344335633434335363344333433564343356333553334344444335333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass90_0 : vtest9 377527360 64 8192 prec90_0=true := by decide +kernel
private theorem cert90_0 : Covers 377527360 378575936 :=
  covers_seven 377527360 64 8192 prec90_0 (by decide) (by decide) pass90_0

private def prec90_1 : ℕ := 0x3334333345363334433344434433344353435466343333333435333433333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass90_1 : vtest9 378575936 64 8192 prec90_1=true := by decide +kernel
private theorem cert90_1 : Covers 378575936 379624512 :=
  covers_seven 378575936 64 8192 prec90_1 (by decide) (by decide) pass90_1

private def prec90_2 : ℕ := 0x3734343433333334453373343346435354433333433444533433354345444433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass90_2 : vtest9 379624512 64 8192 prec90_2=true := by decide +kernel
private theorem cert90_2 : Covers 379624512 380673088 :=
  covers_seven 379624512 64 8192 prec90_2 (by decide) (by decide) pass90_2

private def prec90_3 : ℕ := 0x3544343373435443344433433344333344354334353543436634434354563333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass90_3 : vtest9 380673088 64 8192 prec90_3=true := by decide +kernel
private theorem cert90_3 : Covers 380673088 381721664 :=
  covers_seven 380673088 64 8192 prec90_3 (by decide) (by decide) pass90_3

private theorem cert90 : Covers 377527360 381721664 := (covers_join cert90_0 (covers_join cert90_1 (covers_join cert90_2 cert90_3)))

private def prec91_0 : ℕ := 0x3334547343633334334435334333344344345535333433433464335474454534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass91_0 : vtest9 381721664 64 8192 prec91_0=true := by decide +kernel
private theorem cert91_0 : Covers 381721664 382770240 :=
  covers_seven 381721664 64 8192 prec91_0 (by decide) (by decide) pass91_0

private def prec91_1 : ℕ := 0x5346443544445433344343433543334343334354344343334543443743434453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass91_1 : vtest9 382770240 64 8192 prec91_1=true := by decide +kernel
private theorem cert91_1 : Covers 382770240 383818816 :=
  covers_seven 382770240 64 8192 prec91_1 (by decide) (by decide) pass91_1

private def prec91_2 : ℕ := 0x3534443434354354333433453444644334545333343533435373544543533353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass91_2 : vtest9 383818816 64 8192 prec91_2=true := by decide +kernel
private theorem cert91_2 : Covers 383818816 384867392 :=
  covers_seven 383818816 64 8192 prec91_2 (by decide) (by decide) pass91_2

private def prec91_3 : ℕ := 0x4443534344644436333345434363464343334434344344343444534433443353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass91_3 : vtest9 384867392 64 8192 prec91_3=true := by decide +kernel
private theorem cert91_3 : Covers 384867392 385915968 :=
  covers_seven 384867392 64 8192 prec91_3 (by decide) (by decide) pass91_3

private theorem cert91 : Covers 381721664 385915968 := (covers_join cert91_0 (covers_join cert91_1 (covers_join cert91_2 cert91_3)))

private def prec92_0 : ℕ := 0x4433334334434433443333333536443353334664333443434374434543533434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass92_0 : vtest9 385915968 64 8192 prec92_0=true := by decide +kernel
private theorem cert92_0 : Covers 385915968 386964544 :=
  covers_seven 385915968 64 8192 prec92_0 (by decide) (by decide) pass92_0

private def prec92_1 : ℕ := 0x5364447334335433533333333553333354333665546336336353547344334443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass92_1 : vtest9 386964544 64 8192 prec92_1=true := by decide +kernel
private theorem cert92_1 : Covers 386964544 388013120 :=
  covers_seven 386964544 64 8192 prec92_1 (by decide) (by decide) pass92_1

private def prec92_2 : ℕ := 0x4343473344344433333543434643453433633345343543333544433333343563
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass92_2 : vtest9 388013120 64 8192 prec92_2=true := by decide +kernel
private theorem cert92_2 : Covers 388013120 389061696 :=
  covers_seven 388013120 64 8192 prec92_2 (by decide) (by decide) pass92_2

private def prec92_3 : ℕ := 0x5333335445333334435433535363434333353433444334353344353453363333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass92_3 : vtest9 389061696 64 8192 prec92_3=true := by decide +kernel
private theorem cert92_3 : Covers 389061696 390110272 :=
  covers_seven 389061696 64 8192 prec92_3 (by decide) (by decide) pass92_3

private theorem cert92 : Covers 385915968 390110272 := (covers_join cert92_0 (covers_join cert92_1 (covers_join cert92_2 cert92_3)))

private def prec93_0 : ℕ := 0x5333653454546353333445454343344333443436533333533533434333344454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass93_0 : vtest9 390110272 64 8192 prec93_0=true := by decide +kernel
private theorem cert93_0 : Covers 390110272 391158848 :=
  covers_seven 390110272 64 8192 prec93_0 (by decide) (by decide) pass93_0

private def prec93_1 : ℕ := 0x3634543343443333734343343434433444453435353434344733435333553343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass93_1 : vtest9 391158848 64 8192 prec93_1=true := by decide +kernel
private theorem cert93_1 : Covers 391158848 392207424 :=
  covers_seven 391158848 64 8192 prec93_1 (by decide) (by decide) pass93_1

private def prec93_2 : ℕ := 0x3336333434434354443544443643433444465335634343364363433534344543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass93_2 : vtest9 392207424 64 8192 prec93_2=true := by decide +kernel
private theorem cert93_2 : Covers 392207424 393256000 :=
  covers_seven 392207424 64 8192 prec93_2 (by decide) (by decide) pass93_2

private def prec93_3 : ℕ := 0x3443433333443355533333445333433444443475455536533333333343353353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass93_3 : vtest9 393256000 64 8192 prec93_3=true := by decide +kernel
private theorem cert93_3 : Covers 393256000 394304576 :=
  covers_seven 393256000 64 8192 prec93_3 (by decide) (by decide) pass93_3

private theorem cert93 : Covers 390110272 394304576 := (covers_join cert93_0 (covers_join cert93_1 (covers_join cert93_2 cert93_3)))

private def prec94_0 : ℕ := 0x3344433335343343434433333343354773733343354333453433633333433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass94_0 : vtest9 394304576 64 8192 prec94_0=true := by decide +kernel
private theorem cert94_0 : Covers 394304576 395353152 :=
  covers_seven 394304576 64 8192 prec94_0 (by decide) (by decide) pass94_0

private def prec94_1 : ℕ := 0x3633333433434433333333533534433333334333333343363433353333334534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass94_1 : vtest9 395353152 64 8192 prec94_1=true := by decide +kernel
private theorem cert94_1 : Covers 395353152 396401728 :=
  covers_seven 395353152 64 8192 prec94_1 (by decide) (by decide) pass94_1

private def prec94_2 : ℕ := 0x3333333443334344433345433433334333443433333334444333443343343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass94_2 : vtest9 396401728 64 8192 prec94_2=true := by decide +kernel
private theorem cert94_2 : Covers 396401728 397450304 :=
  covers_seven 396401728 64 8192 prec94_2 (by decide) (by decide) pass94_2

private def prec94_3 : ℕ := 0x5443433734564333646333334435444343543333337337534333443355634334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass94_3 : vtest9 397450304 64 8192 prec94_3=true := by decide +kernel
private theorem cert94_3 : Covers 397450304 398498880 :=
  covers_seven 397450304 64 8192 prec94_3 (by decide) (by decide) pass94_3

private theorem cert94 : Covers 394304576 398498880 := (covers_join cert94_0 (covers_join cert94_1 (covers_join cert94_2 cert94_3)))

private def prec95_0 : ℕ := 0x3533543334435333343333334364343535435335343333633434433543534344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass95_0 : vtest9 398498880 64 8192 prec95_0=true := by decide +kernel
private theorem cert95_0 : Covers 398498880 399547456 :=
  covers_seven 398498880 64 8192 prec95_0 (by decide) (by decide) pass95_0

private def prec95_1 : ℕ := 0x3763333633344343345443333333365434335333444334343353345344434334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass95_1 : vtest9 399547456 64 8192 prec95_1=true := by decide +kernel
private theorem cert95_1 : Covers 399547456 400596032 :=
  covers_seven 399547456 64 8192 prec95_1 (by decide) (by decide) pass95_1

private def prec95_2 : ℕ := 0x5434353345434335333336433354465334453444433544443353543433333443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass95_2 : vtest9 400596032 64 8192 prec95_2=true := by decide +kernel
private theorem cert95_2 : Covers 400596032 401644608 :=
  covers_seven 400596032 64 8192 prec95_2 (by decide) (by decide) pass95_2

private def prec95_3 : ℕ := 0x4354563633333345743336344435334334545443437433343343354443443335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass95_3 : vtest9 401644608 64 8192 prec95_3=true := by decide +kernel
private theorem cert95_3 : Covers 401644608 402693184 :=
  covers_seven 401644608 64 8192 prec95_3 (by decide) (by decide) pass95_3

private theorem cert95 : Covers 398498880 402693184 := (covers_join cert95_0 (covers_join cert95_1 (covers_join cert95_2 cert95_3)))

private def prec96_0 : ℕ := 0x3333333536346343533655445335443334343444335333734444373343435334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass96_0 : vtest9 402693184 64 8192 prec96_0=true := by decide +kernel
private theorem cert96_0 : Covers 402693184 403741760 :=
  covers_seven 402693184 64 8192 prec96_0 (by decide) (by decide) pass96_0

private def prec96_1 : ℕ := 0x4433443375394443633345544643533644333333543534354475654354374643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass96_1 : vtest9 403741760 64 8192 prec96_1=true := by decide +kernel
private theorem cert96_1 : Covers 403741760 404790336 :=
  covers_seven 403741760 64 8192 prec96_1 (by decide) (by decide) pass96_1

private def prec96_2 : ℕ := 0x4554434343334446633375344734634444534344333563343364446443354433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass96_2 : vtest9 404790336 64 8192 prec96_2=true := by decide +kernel
private theorem cert96_2 : Covers 404790336 405838912 :=
  covers_seven 404790336 64 8192 prec96_2 (by decide) (by decide) pass96_2

private def prec96_3 : ℕ := 0x4364433434554353434433433347454343454344334333434534465435335444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass96_3 : vtest9 405838912 64 8192 prec96_3=true := by decide +kernel
private theorem cert96_3 : Covers 405838912 406887488 :=
  covers_seven 405838912 64 8192 prec96_3 (by decide) (by decide) pass96_3

private theorem cert96 : Covers 402693184 406887488 := (covers_join cert96_0 (covers_join cert96_1 (covers_join cert96_2 cert96_3)))

private def prec97_0 : ℕ := 0x3343335333433334343394434333444434344354333333334345433544633534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass97_0 : vtest9 406887488 64 8192 prec97_0=true := by decide +kernel
private theorem cert97_0 : Covers 406887488 407936064 :=
  covers_seven 406887488 64 8192 prec97_0 (by decide) (by decide) pass97_0

private def prec97_1 : ℕ := 0x8533343543383344334443335345443443344333345433434445435483535343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass97_1 : vtest9 407936064 64 8192 prec97_1=true := by decide +kernel
private theorem cert97_1 : Covers 407936064 408984640 :=
  covers_seven 407936064 64 8192 prec97_1 (by decide) (by decide) pass97_1

private def prec97_2 : ℕ := 0x6343343343544533544433435334433334343353443435333433454434533345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass97_2 : vtest9 408984640 64 8192 prec97_2=true := by decide +kernel
private theorem cert97_2 : Covers 408984640 410033216 :=
  covers_seven 408984640 64 8192 prec97_2 (by decide) (by decide) pass97_2

private def prec97_3 : ℕ := 0x3533334355333354454434433343344434453333333346534353434644433454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass97_3 : vtest9 410033216 64 8192 prec97_3=true := by decide +kernel
private theorem cert97_3 : Covers 410033216 411081792 :=
  covers_seven 410033216 64 8192 prec97_3 (by decide) (by decide) pass97_3

private theorem cert97 : Covers 406887488 411081792 := (covers_join cert97_0 (covers_join cert97_1 (covers_join cert97_2 cert97_3)))

private def prec98_0 : ℕ := 0x3443333343435443344333335443533353433333335333356453635433344343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass98_0 : vtest9 411081792 64 8192 prec98_0=true := by decide +kernel
private theorem cert98_0 : Covers 411081792 412130368 :=
  covers_seven 411081792 64 8192 prec98_0 (by decide) (by decide) pass98_0

private def prec98_1 : ℕ := 0x4433343343634473433634334533533343543634345335333433335344354334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass98_1 : vtest9 412130368 64 8192 prec98_1=true := by decide +kernel
private theorem cert98_1 : Covers 412130368 413178944 :=
  covers_seven 412130368 64 8192 prec98_1 (by decide) (by decide) pass98_1

private def prec98_2 : ℕ := 0x5343333333464533545333333433333454344345343344344433334535445544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass98_2 : vtest9 413178944 64 8192 prec98_2=true := by decide +kernel
private theorem cert98_2 : Covers 413178944 414227520 :=
  covers_seven 413178944 64 8192 prec98_2 (by decide) (by decide) pass98_2

private def prec98_3 : ℕ := 0x3344434344343436343443433434444444584335344434443343433333336643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass98_3 : vtest9 414227520 64 8192 prec98_3=true := by decide +kernel
private theorem cert98_3 : Covers 414227520 415276096 :=
  covers_seven 414227520 64 8192 prec98_3 (by decide) (by decide) pass98_3

private theorem cert98 : Covers 411081792 415276096 := (covers_join cert98_0 (covers_join cert98_1 (covers_join cert98_2 cert98_3)))

private def prec99_0 : ℕ := 0x5343534434365344433453643434563535433333444343353334346343483343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass99_0 : vtest9 415276096 64 8192 prec99_0=true := by decide +kernel
private theorem cert99_0 : Covers 415276096 416324672 :=
  covers_seven 415276096 64 8192 prec99_0 (by decide) (by decide) pass99_0

private def prec99_1 : ℕ := 0x3364533445333433339343343453434533354434334654443354344334533343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass99_1 : vtest9 416324672 64 8192 prec99_1=true := by decide +kernel
private theorem cert99_1 : Covers 416324672 417373248 :=
  covers_seven 416324672 64 8192 prec99_1 (by decide) (by decide) pass99_1

private def prec99_2 : ℕ := 0x3333333345345355333334334333333344335334333337533433534434634344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass99_2 : vtest9 417373248 64 8192 prec99_2=true := by decide +kernel
private theorem cert99_2 : Covers 417373248 418421824 :=
  covers_seven 417373248 64 8192 prec99_2 (by decide) (by decide) pass99_2

private def prec99_3 : ℕ := 0x3443434433343443443365333343436434533433533333334333433433343536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass99_3 : vtest9 418421824 64 8192 prec99_3=true := by decide +kernel
private theorem cert99_3 : Covers 418421824 419470400 :=
  covers_seven 418421824 64 8192 prec99_3 (by decide) (by decide) pass99_3

private theorem cert99 : Covers 415276096 419470400 := (covers_join cert99_0 (covers_join cert99_1 (covers_join cert99_2 cert99_3)))

private def prec100_0 : ℕ := 0x5334443334343433333545443433453335533744335433334333333543334433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass100_0 : vtest9 419470400 64 8192 prec100_0=true := by decide +kernel
private theorem cert100_0 : Covers 419470400 420518976 :=
  covers_seven 419470400 64 8192 prec100_0 (by decide) (by decide) pass100_0

private def prec100_1 : ℕ := 0x3444435355333533433444333343433333433333344344443333353334344444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass100_1 : vtest9 420518976 64 8192 prec100_1=true := by decide +kernel
private theorem cert100_1 : Covers 420518976 421567552 :=
  covers_seven 420518976 64 8192 prec100_1 (by decide) (by decide) pass100_1

private def prec100_2 : ℕ := 0x6444333373533334653333435335453444333433464434446333544443434334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass100_2 : vtest9 421567552 64 8192 prec100_2=true := by decide +kernel
private theorem cert100_2 : Covers 421567552 422616128 :=
  covers_seven 421567552 64 8192 prec100_2 (by decide) (by decide) pass100_2

private def prec100_3 : ℕ := 0x3433344334335343334353435733334333444453543343444335357543434347
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass100_3 : vtest9 422616128 64 8192 prec100_3=true := by decide +kernel
private theorem cert100_3 : Covers 422616128 423664704 :=
  covers_seven 422616128 64 8192 prec100_3 (by decide) (by decide) pass100_3

private theorem cert100 : Covers 419470400 423664704 := (covers_join cert100_0 (covers_join cert100_1 (covers_join cert100_2 cert100_3)))

private def prec101_0 : ℕ := 0x3333333346344454434365344547434343444334434353433444344334335433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass101_0 : vtest9 423664704 64 8192 prec101_0=true := by decide +kernel
private theorem cert101_0 : Covers 423664704 424713280 :=
  covers_seven 423664704 64 8192 prec101_0 (by decide) (by decide) pass101_0

private def prec101_1 : ℕ := 0x3354546335343355334444643444334533334543333343343936455433435434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass101_1 : vtest9 424713280 64 8192 prec101_1=true := by decide +kernel
private theorem cert101_1 : Covers 424713280 425761856 :=
  covers_seven 424713280 64 8192 prec101_1 (by decide) (by decide) pass101_1

private def prec101_2 : ℕ := 0x3343335333354444435337334457434473634333433644343356544343343335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass101_2 : vtest9 425761856 64 8192 prec101_2=true := by decide +kernel
private theorem cert101_2 : Covers 425761856 426810432 :=
  covers_seven 425761856 64 8192 prec101_2 (by decide) (by decide) pass101_2

private def prec101_3 : ℕ := 0x3353333643434333433434334333553335535345343343333334453356334374
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass101_3 : vtest9 426810432 64 8192 prec101_3=true := by decide +kernel
private theorem cert101_3 : Covers 426810432 427859008 :=
  covers_seven 426810432 64 8192 prec101_3 (by decide) (by decide) pass101_3

private theorem cert101 : Covers 423664704 427859008 := (covers_join cert101_0 (covers_join cert101_1 (covers_join cert101_2 cert101_3)))

private def prec102_0 : ℕ := 0x4643433434444445345343434335663333363337435335434333333534545334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass102_0 : vtest9 427859008 64 8192 prec102_0=true := by decide +kernel
private theorem cert102_0 : Covers 427859008 428907584 :=
  covers_seven 427859008 64 8192 prec102_0 (by decide) (by decide) pass102_0

private def prec102_1 : ℕ := 0x3543353333533433343445333336433334534333343534433333435343334343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass102_1 : vtest9 428907584 64 8192 prec102_1=true := by decide +kernel
private theorem cert102_1 : Covers 428907584 429956160 :=
  covers_seven 428907584 64 8192 prec102_1 (by decide) (by decide) pass102_1

private def prec102_2 : ℕ := 0x4434453743533354335455333333343443434333444444443335344446433453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass102_2 : vtest9 429956160 64 8192 prec102_2=true := by decide +kernel
private theorem cert102_2 : Covers 429956160 431004736 :=
  covers_seven 429956160 64 8192 prec102_2 (by decide) (by decide) pass102_2

private def prec102_3 : ℕ := 0x3335463333333535343445534453443466336333533533344543344334444344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass102_3 : vtest9 431004736 64 8192 prec102_3=true := by decide +kernel
private theorem cert102_3 : Covers 431004736 432053312 :=
  covers_seven 431004736 64 8192 prec102_3 (by decide) (by decide) pass102_3

private theorem cert102 : Covers 427859008 432053312 := (covers_join cert102_0 (covers_join cert102_1 (covers_join cert102_2 cert102_3)))

private def prec103_0 : ℕ := 0x4343344443444434435343455534334336334354433433633444344353334344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass103_0 : vtest9 432053312 64 8192 prec103_0=true := by decide +kernel
private theorem cert103_0 : Covers 432053312 433101888 :=
  covers_seven 432053312 64 8192 prec103_0 (by decide) (by decide) pass103_0

private def prec103_1 : ℕ := 0x3333434533654333634434333343343443334333374344443343334467334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass103_1 : vtest9 433101888 64 8192 prec103_1=true := by decide +kernel
private theorem cert103_1 : Covers 433101888 434150464 :=
  covers_seven 433101888 64 8192 prec103_1 (by decide) (by decide) pass103_1

private def prec103_2 : ℕ := 0x3333434434464434374346433334344443553333355333334333345334334444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass103_2 : vtest9 434150464 64 8192 prec103_2=true := by decide +kernel
private theorem cert103_2 : Covers 434150464 435199040 :=
  covers_seven 434150464 64 8192 prec103_2 (by decide) (by decide) pass103_2

private def prec103_3 : ℕ := 0x7333433334435334433643433343334633333435336334333443443443434464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass103_3 : vtest9 435199040 64 8192 prec103_3=true := by decide +kernel
private theorem cert103_3 : Covers 435199040 436247616 :=
  covers_seven 435199040 64 8192 prec103_3 (by decide) (by decide) pass103_3

private theorem cert103 : Covers 432053312 436247616 := (covers_join cert103_0 (covers_join cert103_1 (covers_join cert103_2 cert103_3)))

private def prec104_0 : ℕ := 0x3335435333343534436433633535344343333336433543634343433344334543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass104_0 : vtest9 436247616 64 8192 prec104_0=true := by decide +kernel
private theorem cert104_0 : Covers 436247616 437296192 :=
  covers_seven 436247616 64 8192 prec104_0 (by decide) (by decide) pass104_0

private def prec104_1 : ℕ := 0x3653343344443335643333335447343433535633343333443446333433463343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass104_1 : vtest9 437296192 64 8192 prec104_1=true := by decide +kernel
private theorem cert104_1 : Covers 437296192 438344768 :=
  covers_seven 437296192 64 8192 prec104_1 (by decide) (by decide) pass104_1

private def prec104_2 : ℕ := 0x4344453335533434454443344354453344535444343444334463543536337435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass104_2 : vtest9 438344768 64 8192 prec104_2=true := by decide +kernel
private theorem cert104_2 : Covers 438344768 439393344 :=
  covers_seven 438344768 64 8192 prec104_2 (by decide) (by decide) pass104_2

private def prec104_3 : ℕ := 0x4333344343353434633445434635435363445333354333346345333335344463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass104_3 : vtest9 439393344 64 8192 prec104_3=true := by decide +kernel
private theorem cert104_3 : Covers 439393344 440441920 :=
  covers_seven 439393344 64 8192 prec104_3 (by decide) (by decide) pass104_3

private theorem cert104 : Covers 436247616 440441920 := (covers_join cert104_0 (covers_join cert104_1 (covers_join cert104_2 cert104_3)))

private def prec105_0 : ℕ := 0x4333334344433434343333335334443353533344334434445334335373333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass105_0 : vtest9 440441920 64 8192 prec105_0=true := by decide +kernel
private theorem cert105_0 : Covers 440441920 441490496 :=
  covers_seven 440441920 64 8192 prec105_0 (by decide) (by decide) pass105_0

private def prec105_1 : ℕ := 0x5453433363337344344343333533334335344434533333335333353643434335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass105_1 : vtest9 441490496 64 8192 prec105_1=true := by decide +kernel
private theorem cert105_1 : Covers 441490496 442539072 :=
  covers_seven 441490496 64 8192 prec105_1 (by decide) (by decide) pass105_1

private def prec105_2 : ℕ := 0x3433454333364444353343453453434344543334434343433444346673544343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass105_2 : vtest9 442539072 64 8192 prec105_2=true := by decide +kernel
private theorem cert105_2 : Covers 442539072 443587648 :=
  covers_seven 442539072 64 8192 prec105_2 (by decide) (by decide) pass105_2

private def prec105_3 : ℕ := 0x4434374344343533334335334453335434333343433443433434363343353433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass105_3 : vtest9 443587648 64 8192 prec105_3=true := by decide +kernel
private theorem cert105_3 : Covers 443587648 444636224 :=
  covers_seven 443587648 64 8192 prec105_3 (by decide) (by decide) pass105_3

private theorem cert105 : Covers 440441920 444636224 := (covers_join cert105_0 (covers_join cert105_1 (covers_join cert105_2 cert105_3)))

private def prec106_0 : ℕ := 0x8343343353333443453453654343343353333433553543344444333333433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass106_0 : vtest9 444636224 64 8192 prec106_0=true := by decide +kernel
private theorem cert106_0 : Covers 444636224 445684800 :=
  covers_seven 444636224 64 8192 prec106_0 (by decide) (by decide) pass106_0

private def prec106_1 : ℕ := 0x3333454533337348533434434435346334334455543334753334333333433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass106_1 : vtest9 445684800 64 8192 prec106_1=true := by decide +kernel
private theorem cert106_1 : Covers 445684800 446733376 :=
  covers_seven 445684800 64 8192 prec106_1 (by decide) (by decide) pass106_1

private def prec106_2 : ℕ := 0x3433443543443433343433433533353343363343333333334333543433453473
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass106_2 : vtest9 446733376 64 8192 prec106_2=true := by decide +kernel
private theorem cert106_2 : Covers 446733376 447781952 :=
  covers_seven 446733376 64 8192 prec106_2 (by decide) (by decide) pass106_2

private def prec106_3 : ℕ := 0x3333334555544443433433344343445443434444334433533444335334333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass106_3 : vtest9 447781952 64 8192 prec106_3=true := by decide +kernel
private theorem cert106_3 : Covers 447781952 448830528 :=
  covers_seven 447781952 64 8192 prec106_3 (by decide) (by decide) pass106_3

private theorem cert106 : Covers 444636224 448830528 := (covers_join cert106_0 (covers_join cert106_1 (covers_join cert106_2 cert106_3)))

private def prec107_0 : ℕ := 0x6453833544333363375333434334543433333437534333443333433364433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass107_0 : vtest9 448830528 64 8192 prec107_0=true := by decide +kernel
private theorem cert107_0 : Covers 448830528 449879104 :=
  covers_seven 448830528 64 8192 prec107_0 (by decide) (by decide) pass107_0

private def prec107_1 : ℕ := 0x3443443433343335553543353435444363333343334333433545343446433444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass107_1 : vtest9 449879104 64 8192 prec107_1=true := by decide +kernel
private theorem cert107_1 : Covers 449879104 450927680 :=
  covers_seven 449879104 64 8192 prec107_1 (by decide) (by decide) pass107_1

private def prec107_2 : ℕ := 0x5333364335554343473343333345334443453434343334334373344554334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass107_2 : vtest9 450927680 64 8192 prec107_2=true := by decide +kernel
private theorem cert107_2 : Covers 450927680 451976256 :=
  covers_seven 450927680 64 8192 prec107_2 (by decide) (by decide) pass107_2

private def prec107_3 : ℕ := 0x4435343333434353344535543343433343333333443453333543335434334444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass107_3 : vtest9 451976256 64 8192 prec107_3=true := by decide +kernel
private theorem cert107_3 : Covers 451976256 453024832 :=
  covers_seven 451976256 64 8192 prec107_3 (by decide) (by decide) pass107_3

private theorem cert107 : Covers 448830528 453024832 := (covers_join cert107_0 (covers_join cert107_1 (covers_join cert107_2 cert107_3)))

private def prec108_0 : ℕ := 0x4334434334433444643434543333435334336444344333444434443543433344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass108_0 : vtest9 453024832 64 8192 prec108_0=true := by decide +kernel
private theorem cert108_0 : Covers 453024832 454073408 :=
  covers_seven 453024832 64 8192 prec108_0 (by decide) (by decide) pass108_0

private def prec108_1 : ℕ := 0x3443555333343333345543433333454344334353335433454543334344433633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass108_1 : vtest9 454073408 64 8192 prec108_1=true := by decide +kernel
private theorem cert108_1 : Covers 454073408 455121984 :=
  covers_seven 454073408 64 8192 prec108_1 (by decide) (by decide) pass108_1

private def prec108_2 : ℕ := 0x34363533343443333434343333433433444433433b3354333333533644443344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass108_2 : vtest9 455121984 64 8192 prec108_2=true := by decide +kernel
private theorem cert108_2 : Covers 455121984 456170560 :=
  covers_seven 455121984 64 8192 prec108_2 (by decide) (by decide) pass108_2

private def prec108_3 : ℕ := 0x4433336333333333344333365443334343344333443333343444443633343433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass108_3 : vtest9 456170560 64 8192 prec108_3=true := by decide +kernel
private theorem cert108_3 : Covers 456170560 457219136 :=
  covers_seven 456170560 64 8192 prec108_3 (by decide) (by decide) pass108_3

private theorem cert108 : Covers 453024832 457219136 := (covers_join cert108_0 (covers_join cert108_1 (covers_join cert108_2 cert108_3)))

private def prec109_0 : ℕ := 0x3443345364354344344333343334338434343344433333533545374344563443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass109_0 : vtest9 457219136 64 8192 prec109_0=true := by decide +kernel
private theorem cert109_0 : Covers 457219136 458267712 :=
  covers_seven 457219136 64 8192 prec109_0 (by decide) (by decide) pass109_0

private def prec109_1 : ℕ := 0x3344343433363334333333454434343445433343334434643453443347434463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass109_1 : vtest9 458267712 64 8192 prec109_1=true := by decide +kernel
private theorem cert109_1 : Covers 458267712 459316288 :=
  covers_seven 458267712 64 8192 prec109_1 (by decide) (by decide) pass109_1

private def prec109_2 : ℕ := 0x3733436433564643434333334643333433333444333335335343334343435733
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass109_2 : vtest9 459316288 64 8192 prec109_2=true := by decide +kernel
private theorem cert109_2 : Covers 459316288 460364864 :=
  covers_seven 459316288 64 8192 prec109_2 (by decide) (by decide) pass109_2

private def prec109_3 : ℕ := 0x5363434433333356354543445433433446333333343334534365334444533334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass109_3 : vtest9 460364864 64 8192 prec109_3=true := by decide +kernel
private theorem cert109_3 : Covers 460364864 461413440 :=
  covers_seven 460364864 64 8192 prec109_3 (by decide) (by decide) pass109_3

private theorem cert109 : Covers 457219136 461413440 := (covers_join cert109_0 (covers_join cert109_1 (covers_join cert109_2 cert109_3)))

private def prec110_0 : ℕ := 0x5533336333433353353444454443444333343334443333433443344745334453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass110_0 : vtest9 461413440 64 8192 prec110_0=true := by decide +kernel
private theorem cert110_0 : Covers 461413440 462462016 :=
  covers_seven 461413440 64 8192 prec110_0 (by decide) (by decide) pass110_0

private def prec110_1 : ℕ := 0x3353344335343333543354334834343344364333333333443335443446433533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass110_1 : vtest9 462462016 64 8192 prec110_1=true := by decide +kernel
private theorem cert110_1 : Covers 462462016 463510592 :=
  covers_seven 462462016 64 8192 prec110_1 (by decide) (by decide) pass110_1

private def prec110_2 : ℕ := 0x4433334443454543343543643453335333334444343354344447355533453433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass110_2 : vtest9 463510592 64 8192 prec110_2=true := by decide +kernel
private theorem cert110_2 : Covers 463510592 464559168 :=
  covers_seven 463510592 64 8192 prec110_2 (by decide) (by decide) pass110_2

private def prec110_3 : ℕ := 0x4333333334333545335433335334344434363444344433434343443433533434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass110_3 : vtest9 464559168 64 8192 prec110_3=true := by decide +kernel
private theorem cert110_3 : Covers 464559168 465607744 :=
  covers_seven 464559168 64 8192 prec110_3 (by decide) (by decide) pass110_3

private theorem cert110 : Covers 461413440 465607744 := (covers_join cert110_0 (covers_join cert110_1 (covers_join cert110_2 cert110_3)))

private def prec111_0 : ℕ := 0x5445543634343334334344353534333333334344634453343353734453343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass111_0 : vtest9 465607744 64 8192 prec111_0=true := by decide +kernel
private theorem cert111_0 : Covers 465607744 466656320 :=
  covers_seven 465607744 64 8192 prec111_0 (by decide) (by decide) pass111_0

private def prec111_1 : ℕ := 0x4333433443343334344333533433534433454333444433345534335333433443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass111_1 : vtest9 466656320 64 8192 prec111_1=true := by decide +kernel
private theorem cert111_1 : Covers 466656320 467704896 :=
  covers_seven 466656320 64 8192 prec111_1 (by decide) (by decide) pass111_1

private def prec111_2 : ℕ := 0x4363734334354636343433555343335433334333343333534443433433443443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass111_2 : vtest9 467704896 64 8192 prec111_2=true := by decide +kernel
private theorem cert111_2 : Covers 467704896 468753472 :=
  covers_seven 467704896 64 8192 prec111_2 (by decide) (by decide) pass111_2

private def prec111_3 : ℕ := 0x3444353365543334353444644333334343653533443444334434334334443533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass111_3 : vtest9 468753472 64 8192 prec111_3=true := by decide +kernel
private theorem cert111_3 : Covers 468753472 469802048 :=
  covers_seven 468753472 64 8192 prec111_3 (by decide) (by decide) pass111_3

private theorem cert111 : Covers 465607744 469802048 := (covers_join cert111_0 (covers_join cert111_1 (covers_join cert111_2 cert111_3)))

private def prec112_0 : ℕ := 0x4444333353433333353353354333333334345455474354335335334333333355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass112_0 : vtest9 469802048 64 8192 prec112_0=true := by decide +kernel
private theorem cert112_0 : Covers 469802048 470850624 :=
  covers_seven 469802048 64 8192 prec112_0 (by decide) (by decide) pass112_0

private def prec112_1 : ℕ := 0x4453343334335333333343434343433444333333836433444443535333333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass112_1 : vtest9 470850624 64 8192 prec112_1=true := by decide +kernel
private theorem cert112_1 : Covers 470850624 471899200 :=
  covers_seven 470850624 64 8192 prec112_1 (by decide) (by decide) pass112_1

private def prec112_2 : ℕ := 0x5543333463333434333545433333454333443343634544346443364333344353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass112_2 : vtest9 471899200 64 8192 prec112_2=true := by decide +kernel
private theorem cert112_2 : Covers 471899200 472947776 :=
  covers_seven 471899200 64 8192 prec112_2 (by decide) (by decide) pass112_2

private def prec112_3 : ℕ := 0x4533363436473343443334344434353434354444333354343434343343335343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass112_3 : vtest9 472947776 64 8192 prec112_3=true := by decide +kernel
private theorem cert112_3 : Covers 472947776 473996352 :=
  covers_seven 472947776 64 8192 prec112_3 (by decide) (by decide) pass112_3

private theorem cert112 : Covers 469802048 473996352 := (covers_join cert112_0 (covers_join cert112_1 (covers_join cert112_2 cert112_3)))

private def prec113_0 : ℕ := 0x3333633333334433336353335334333334443643343333343443434333443343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass113_0 : vtest9 473996352 64 8192 prec113_0=true := by decide +kernel
private theorem cert113_0 : Covers 473996352 475044928 :=
  covers_seven 473996352 64 8192 prec113_0 (by decide) (by decide) pass113_0

private def prec113_1 : ℕ := 0x3454434433533334337345533645633343434444334544363354434433383533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass113_1 : vtest9 475044928 64 8192 prec113_1=true := by decide +kernel
private theorem cert113_1 : Covers 475044928 476093504 :=
  covers_seven 475044928 64 8192 prec113_1 (by decide) (by decide) pass113_1

private def prec113_2 : ℕ := 0x3333333444435333334453334464334334345436344434354343433334563334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass113_2 : vtest9 476093504 64 8192 prec113_2=true := by decide +kernel
private theorem cert113_2 : Covers 476093504 477142080 :=
  covers_seven 476093504 64 8192 prec113_2 (by decide) (by decide) pass113_2

private def prec113_3 : ℕ := 0x3644533333333443343343333356334434334434343343343445553333433336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass113_3 : vtest9 477142080 64 8192 prec113_3=true := by decide +kernel
private theorem cert113_3 : Covers 477142080 478190656 :=
  covers_seven 477142080 64 8192 prec113_3 (by decide) (by decide) pass113_3

private theorem cert113 : Covers 473996352 478190656 := (covers_join cert113_0 (covers_join cert113_1 (covers_join cert113_2 cert113_3)))

private def prec114_0 : ℕ := 0x3334434343343336454434343433334333334444344556333333333354453433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass114_0 : vtest9 478190656 64 8192 prec114_0=true := by decide +kernel
private theorem cert114_0 : Covers 478190656 479239232 :=
  covers_seven 478190656 64 8192 prec114_0 (by decide) (by decide) pass114_0

private def prec114_1 : ℕ := 0x4634434334433333433333434444339333334335335434433336455453343534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass114_1 : vtest9 479239232 64 8192 prec114_1=true := by decide +kernel
private theorem cert114_1 : Covers 479239232 480287808 :=
  covers_seven 479239232 64 8192 prec114_1 (by decide) (by decide) pass114_1

private def prec114_2 : ℕ := 0x4433333346634433434433533443443333333334334444446443347438333453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass114_2 : vtest9 480287808 64 8192 prec114_2=true := by decide +kernel
private theorem cert114_2 : Covers 480287808 481336384 :=
  covers_seven 480287808 64 8192 prec114_2 (by decide) (by decide) pass114_2

private def prec114_3 : ℕ := 0x5434444334334336533543453434343344333435343336435443433354335454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass114_3 : vtest9 481336384 64 8192 prec114_3=true := by decide +kernel
private theorem cert114_3 : Covers 481336384 482384960 :=
  covers_seven 481336384 64 8192 prec114_3 (by decide) (by decide) pass114_3

private theorem cert114 : Covers 478190656 482384960 := (covers_join cert114_0 (covers_join cert114_1 (covers_join cert114_2 cert114_3)))

private def prec115_0 : ℕ := 0x3433633343344334343434333434533553433433333334363443433333343544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass115_0 : vtest9 482384960 64 8192 prec115_0=true := by decide +kernel
private theorem cert115_0 : Covers 482384960 483433536 :=
  covers_seven 482384960 64 8192 prec115_0 (by decide) (by decide) pass115_0

private def prec115_1 : ℕ := 0x3354444333344333433533353333343333357355343534334343446433373334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass115_1 : vtest9 483433536 64 8192 prec115_1=true := by decide +kernel
private theorem cert115_1 : Covers 483433536 484482112 :=
  covers_seven 483433536 64 8192 prec115_1 (by decide) (by decide) pass115_1

private def prec115_2 : ℕ := 0x3333333333448353334456433333455433433334445443444443354433735335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass115_2 : vtest9 484482112 64 8192 prec115_2=true := by decide +kernel
private theorem cert115_2 : Covers 484482112 485530688 :=
  covers_seven 484482112 64 8192 prec115_2 (by decide) (by decide) pass115_2

private def prec115_3 : ℕ := 0x3333334433634433344535334333353353353474333433443354334443343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass115_3 : vtest9 485530688 64 8192 prec115_3=true := by decide +kernel
private theorem cert115_3 : Covers 485530688 486579264 :=
  covers_seven 485530688 64 8192 prec115_3 (by decide) (by decide) pass115_3

private theorem cert115 : Covers 482384960 486579264 := (covers_join cert115_0 (covers_join cert115_1 (covers_join cert115_2 cert115_3)))

private def prec116_0 : ℕ := 0x4455543633533333333443433363443463345443433343334333534333443434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass116_0 : vtest9 486579264 64 8192 prec116_0=true := by decide +kernel
private theorem cert116_0 : Covers 486579264 487627840 :=
  covers_seven 486579264 64 8192 prec116_0 (by decide) (by decide) pass116_0

private def prec116_1 : ℕ := 0x6644333533366334443433443533344533433335654333433734433333445333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass116_1 : vtest9 487627840 64 8192 prec116_1=true := by decide +kernel
private theorem cert116_1 : Covers 487627840 488676416 :=
  covers_seven 487627840 64 8192 prec116_1 (by decide) (by decide) pass116_1

private def prec116_2 : ℕ := 0x4333363543574535343333333346333343435333333333444463343443333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass116_2 : vtest9 488676416 64 8192 prec116_2=true := by decide +kernel
private theorem cert116_2 : Covers 488676416 489724992 :=
  covers_seven 488676416 64 8192 prec116_2 (by decide) (by decide) pass116_2

private def prec116_3 : ℕ := 0x4433333354454343435333443533333433333563333333544745335335333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass116_3 : vtest9 489724992 64 8192 prec116_3=true := by decide +kernel
private theorem cert116_3 : Covers 489724992 490773568 :=
  covers_seven 489724992 64 8192 prec116_3 (by decide) (by decide) pass116_3

private theorem cert116 : Covers 486579264 490773568 := (covers_join cert116_0 (covers_join cert116_1 (covers_join cert116_2 cert116_3)))

private def prec117_0 : ℕ := 0x5554333336543535335455433553444333343335474544353333333443363433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass117_0 : vtest9 490773568 64 8192 prec117_0=true := by decide +kernel
private theorem cert117_0 : Covers 490773568 491822144 :=
  covers_seven 490773568 64 8192 prec117_0 (by decide) (by decide) pass117_0

private def prec117_1 : ℕ := 0x4444335344343344433433344534434333334333363534343333433337533333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass117_1 : vtest9 491822144 64 8192 prec117_1=true := by decide +kernel
private theorem cert117_1 : Covers 491822144 492870720 :=
  covers_seven 491822144 64 8192 prec117_1 (by decide) (by decide) pass117_1

private def prec117_2 : ℕ := 0x4634533534333333335434534335534634434343333334333444544334534434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass117_2 : vtest9 492870720 64 8192 prec117_2=true := by decide +kernel
private theorem cert117_2 : Covers 492870720 493919296 :=
  covers_seven 492870720 64 8192 prec117_2 (by decide) (by decide) pass117_2

private def prec117_3 : ℕ := 0x5474333343544333444447344343534433534343335454543536734334334433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass117_3 : vtest9 493919296 64 8192 prec117_3=true := by decide +kernel
private theorem cert117_3 : Covers 493919296 494967872 :=
  covers_seven 493919296 64 8192 prec117_3 (by decide) (by decide) pass117_3

private theorem cert117 : Covers 490773568 494967872 := (covers_join cert117_0 (covers_join cert117_1 (covers_join cert117_2 cert117_3)))

private def prec118_0 : ℕ := 0x3433343434333344343433443334334444345433443333334433533535343344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass118_0 : vtest9 494967872 64 8192 prec118_0=true := by decide +kernel
private theorem cert118_0 : Covers 494967872 496016448 :=
  covers_seven 494967872 64 8192 prec118_0 (by decide) (by decide) pass118_0

private def prec118_1 : ℕ := 0x4533333434553553444343443333333334534354544433333533333344333345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass118_1 : vtest9 496016448 64 8192 prec118_1=true := by decide +kernel
private theorem cert118_1 : Covers 496016448 497065024 :=
  covers_seven 496016448 64 8192 prec118_1 (by decide) (by decide) pass118_1

private def prec118_2 : ℕ := 0x5333434433344434745343434534343434333333443433833334433335333633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass118_2 : vtest9 497065024 64 8192 prec118_2=true := by decide +kernel
private theorem cert118_2 : Covers 497065024 498113600 :=
  covers_seven 497065024 64 8192 prec118_2 (by decide) (by decide) pass118_2

private def prec118_3 : ℕ := 0x3333337434443433364335734334344543533443333443343334345463535434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass118_3 : vtest9 498113600 64 8192 prec118_3=true := by decide +kernel
private theorem cert118_3 : Covers 498113600 499162176 :=
  covers_seven 498113600 64 8192 prec118_3 (by decide) (by decide) pass118_3

private theorem cert118 : Covers 494967872 499162176 := (covers_join cert118_0 (covers_join cert118_1 (covers_join cert118_2 cert118_3)))

private def prec119_0 : ℕ := 0x4643333453343333433533344344334333333433333534643543343333435433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass119_0 : vtest9 499162176 64 8192 prec119_0=true := by decide +kernel
private theorem cert119_0 : Covers 499162176 500210752 :=
  covers_seven 499162176 64 8192 prec119_0 (by decide) (by decide) pass119_0

private def prec119_1 : ℕ := 0x3433434336444435333333333334544433444333444344444433333364533343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass119_1 : vtest9 500210752 64 8192 prec119_1=true := by decide +kernel
private theorem cert119_1 : Covers 500210752 501259328 :=
  covers_seven 500210752 64 8192 prec119_1 (by decide) (by decide) pass119_1

private def prec119_2 : ℕ := 0x3345334453343434543533434343335433344933433354333353336353343435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass119_2 : vtest9 501259328 64 8192 prec119_2=true := by decide +kernel
private theorem cert119_2 : Covers 501259328 502307904 :=
  covers_seven 501259328 64 8192 prec119_2 (by decide) (by decide) pass119_2

private def prec119_3 : ℕ := 0x3553343454333333333543363434535433344334643344535335333333344644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass119_3 : vtest9 502307904 64 8192 prec119_3=true := by decide +kernel
private theorem cert119_3 : Covers 502307904 503356480 :=
  covers_seven 502307904 64 8192 prec119_3 (by decide) (by decide) pass119_3

private theorem cert119 : Covers 499162176 503356480 := (covers_join cert119_0 (covers_join cert119_1 (covers_join cert119_2 cert119_3)))

private def prec120_0 : ℕ := 0x4644443333443334344334344333334435343433564446346433333334434353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass120_0 : vtest9 503356480 64 8192 prec120_0=true := by decide +kernel
private theorem cert120_0 : Covers 503356480 504405056 :=
  covers_seven 503356480 64 8192 prec120_0 (by decide) (by decide) pass120_0

private def prec120_1 : ℕ := 0x4553434333343433344433434353444334375334443334343353333443433454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass120_1 : vtest9 504405056 64 8192 prec120_1=true := by decide +kernel
private theorem cert120_1 : Covers 504405056 505453632 :=
  covers_seven 504405056 64 8192 prec120_1 (by decide) (by decide) pass120_1

private def prec120_2 : ℕ := 0x5433433333435335534344354343344334354336445343433634533343353353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass120_2 : vtest9 505453632 64 8192 prec120_2=true := by decide +kernel
private theorem cert120_2 : Covers 505453632 506502208 :=
  covers_seven 505453632 64 8192 prec120_2 (by decide) (by decide) pass120_2

private def prec120_3 : ℕ := 0x3643333453444344456344534634553343445343453444333463333433443335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass120_3 : vtest9 506502208 64 8192 prec120_3=true := by decide +kernel
private theorem cert120_3 : Covers 506502208 507550784 :=
  covers_seven 506502208 64 8192 prec120_3 (by decide) (by decide) pass120_3

private theorem cert120 : Covers 503356480 507550784 := (covers_join cert120_0 (covers_join cert120_1 (covers_join cert120_2 cert120_3)))

private def prec121_0 : ℕ := 0x5554334344333544343343333535334533453543344345333343334353345354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass121_0 : vtest9 507550784 64 8192 prec121_0=true := by decide +kernel
private theorem cert121_0 : Covers 507550784 508599360 :=
  covers_seven 507550784 64 8192 prec121_0 (by decide) (by decide) pass121_0

private def prec121_1 : ℕ := 0x3353333344433343433334443434454533333333633344335434353345335335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass121_1 : vtest9 508599360 64 8192 prec121_1=true := by decide +kernel
private theorem cert121_1 : Covers 508599360 509647936 :=
  covers_seven 508599360 64 8192 prec121_1 (by decide) (by decide) pass121_1

private def prec121_2 : ℕ := 0x3335353333543443334643343333543334334434646333346443344567433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass121_2 : vtest9 509647936 64 8192 prec121_2=true := by decide +kernel
private theorem cert121_2 : Covers 509647936 510696512 :=
  covers_seven 509647936 64 8192 prec121_2 (by decide) (by decide) pass121_2

private def prec121_3 : ℕ := 0x4443564445643453433343333443334433633483643533533333443435433464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass121_3 : vtest9 510696512 64 8192 prec121_3=true := by decide +kernel
private theorem cert121_3 : Covers 510696512 511745088 :=
  covers_seven 510696512 64 8192 prec121_3 (by decide) (by decide) pass121_3

private theorem cert121 : Covers 507550784 511745088 := (covers_join cert121_0 (covers_join cert121_1 (covers_join cert121_2 cert121_3)))

private def prec122_0 : ℕ := 0x4436434343334453433334344353333334333544343633333553333434434333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass122_0 : vtest9 511745088 64 8192 prec122_0=true := by decide +kernel
private theorem cert122_0 : Covers 511745088 512793664 :=
  covers_seven 511745088 64 8192 prec122_0 (by decide) (by decide) pass122_0

private def prec122_1 : ℕ := 0x5364334333443433346344353435333334533333443643544633443344444354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass122_1 : vtest9 512793664 64 8192 prec122_1=true := by decide +kernel
private theorem cert122_1 : Covers 512793664 513842240 :=
  covers_seven 512793664 64 8192 prec122_1 (by decide) (by decide) pass122_1

private def prec122_2 : ℕ := 0x3334333343334345443454334433333333343453434334445443334443434553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass122_2 : vtest9 513842240 64 8192 prec122_2=true := by decide +kernel
private theorem cert122_2 : Covers 513842240 514890816 :=
  covers_seven 513842240 64 8192 prec122_2 (by decide) (by decide) pass122_2

private def prec122_3 : ℕ := 0x4344363633343343334445433355344445333433335333644436353334354436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass122_3 : vtest9 514890816 64 8192 prec122_3=true := by decide +kernel
private theorem cert122_3 : Covers 514890816 515939392 :=
  covers_seven 514890816 64 8192 prec122_3 (by decide) (by decide) pass122_3

private theorem cert122 : Covers 511745088 515939392 := (covers_join cert122_0 (covers_join cert122_1 (covers_join cert122_2 cert122_3)))

private def prec123_0 : ℕ := 0x4733344363353334435534333333435433443433455455334333354334333535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass123_0 : vtest9 515939392 64 8192 prec123_0=true := by decide +kernel
private theorem cert123_0 : Covers 515939392 516987968 :=
  covers_seven 515939392 64 8192 prec123_0 (by decide) (by decide) pass123_0

private def prec123_1 : ℕ := 0x3445333343433435333354333434353335333333433484547433433334643334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass123_1 : vtest9 516987968 64 8192 prec123_1=true := by decide +kernel
private theorem cert123_1 : Covers 516987968 518036544 :=
  covers_seven 516987968 64 8192 prec123_1 (by decide) (by decide) pass123_1

private def prec123_2 : ℕ := 0x7463446433444455564334343543334343344334733344336436543334433345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass123_2 : vtest9 518036544 64 8192 prec123_2=true := by decide +kernel
private theorem cert123_2 : Covers 518036544 519085120 :=
  covers_seven 518036544 64 8192 prec123_2 (by decide) (by decide) pass123_2

private def prec123_3 : ℕ := 0x8433345533433436343543333333438333333333433335334334434574436336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass123_3 : vtest9 519085120 64 8192 prec123_3=true := by decide +kernel
private theorem cert123_3 : Covers 519085120 520133696 :=
  covers_seven 519085120 64 8192 prec123_3 (by decide) (by decide) pass123_3

private theorem cert123 : Covers 515939392 520133696 := (covers_join cert123_0 (covers_join cert123_1 (covers_join cert123_2 cert123_3)))

private def prec124_0 : ℕ := 0x6344433334444537444534445344534333433334334333435343634335433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass124_0 : vtest9 520133696 64 8192 prec124_0=true := by decide +kernel
private theorem cert124_0 : Covers 520133696 521182272 :=
  covers_seven 520133696 64 8192 prec124_0 (by decide) (by decide) pass124_0

private def prec124_1 : ℕ := 0x3363344353343554533353333334336334343563345543333353333435533663
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass124_1 : vtest9 521182272 64 8192 prec124_1=true := by decide +kernel
private theorem cert124_1 : Covers 521182272 522230848 :=
  covers_seven 521182272 64 8192 prec124_1 (by decide) (by decide) pass124_1

private def prec124_2 : ℕ := 0x3433533335443343333434334345435333333536753333533343444333344334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass124_2 : vtest9 522230848 64 8192 prec124_2=true := by decide +kernel
private theorem cert124_2 : Covers 522230848 523279424 :=
  covers_seven 522230848 64 8192 prec124_2 (by decide) (by decide) pass124_2

private def prec124_3 : ℕ := 0x4334333873334433345333333354364344444434446443334444333335443354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass124_3 : vtest9 523279424 64 8192 prec124_3=true := by decide +kernel
private theorem cert124_3 : Covers 523279424 524328000 :=
  covers_seven 523279424 64 8192 prec124_3 (by decide) (by decide) pass124_3

private theorem cert124 : Covers 520133696 524328000 := (covers_join cert124_0 (covers_join cert124_1 (covers_join cert124_2 cert124_3)))

private def prec125_0 : ℕ := 0x3333443354334343463443364436543334334544435563334374434545344437
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass125_0 : vtest9 524328000 64 8192 prec125_0=true := by decide +kernel
private theorem cert125_0 : Covers 524328000 525376576 :=
  covers_seven 524328000 64 8192 prec125_0 (by decide) (by decide) pass125_0

private def prec125_1 : ℕ := 0x33333355334335a3443444334336545334444354334333343463483453455434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass125_1 : vtest9 525376576 64 8192 prec125_1=true := by decide +kernel
private theorem cert125_1 : Covers 525376576 526425152 :=
  covers_seven 525376576 64 8192 prec125_1 (by decide) (by decide) pass125_1

private def prec125_2 : ℕ := 0x6334354543444334433335443334444533574333465363434434374333333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass125_2 : vtest9 526425152 64 8192 prec125_2=true := by decide +kernel
private theorem cert125_2 : Covers 526425152 527473728 :=
  covers_seven 526425152 64 8192 prec125_2 (by decide) (by decide) pass125_2

private def prec125_3 : ℕ := 0x3335344333343433334343434333463345333363453346345344834443343343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass125_3 : vtest9 527473728 64 8192 prec125_3=true := by decide +kernel
private theorem cert125_3 : Covers 527473728 528522304 :=
  covers_seven 527473728 64 8192 prec125_3 (by decide) (by decide) pass125_3

private theorem cert125 : Covers 524328000 528522304 := (covers_join cert125_0 (covers_join cert125_1 (covers_join cert125_2 cert125_3)))

private def prec126_0 : ℕ := 0x4543434543433343443333333435333344353335343334354343333434343533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass126_0 : vtest9 528522304 64 8192 prec126_0=true := by decide +kernel
private theorem cert126_0 : Covers 528522304 529570880 :=
  covers_seven 528522304 64 8192 prec126_0 (by decide) (by decide) pass126_0

private def prec126_1 : ℕ := 0x3343644454354345336845453433454545733343443445334344343433434333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass126_1 : vtest9 529570880 64 8192 prec126_1=true := by decide +kernel
private theorem cert126_1 : Covers 529570880 530619456 :=
  covers_seven 529570880 64 8192 prec126_1 (by decide) (by decide) pass126_1

private def prec126_2 : ℕ := 0x4433443634353434344533444433443436435434364463543333333344433435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass126_2 : vtest9 530619456 64 8192 prec126_2=true := by decide +kernel
private theorem cert126_2 : Covers 530619456 531668032 :=
  covers_seven 530619456 64 8192 prec126_2 (by decide) (by decide) pass126_2

private def prec126_3 : ℕ := 0x3334333443534334454344343333333333433334434456443534544346443334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass126_3 : vtest9 531668032 64 8192 prec126_3=true := by decide +kernel
private theorem cert126_3 : Covers 531668032 532716608 :=
  covers_seven 531668032 64 8192 prec126_3 (by decide) (by decide) pass126_3

private theorem cert126 : Covers 528522304 532716608 := (covers_join cert126_0 (covers_join cert126_1 (covers_join cert126_2 cert126_3)))

private def prec127_0 : ℕ := 0x3343333443433633645733333333343333333443443335333336534333443333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass127_0 : vtest9 532716608 64 8192 prec127_0=true := by decide +kernel
private theorem cert127_0 : Covers 532716608 533765184 :=
  covers_seven 532716608 64 8192 prec127_0 (by decide) (by decide) pass127_0

private def prec127_1 : ℕ := 0x3433534363533444354343443433363334383335343543336443634433435334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass127_1 : vtest9 533765184 64 8192 prec127_1=true := by decide +kernel
private theorem cert127_1 : Covers 533765184 534813760 :=
  covers_seven 533765184 64 8192 prec127_1 (by decide) (by decide) pass127_1

private def prec127_2 : ℕ := 0x3333644334436333354553443643435433453733433463335333444445373333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass127_2 : vtest9 534813760 64 8192 prec127_2=true := by decide +kernel
private theorem cert127_2 : Covers 534813760 535862336 :=
  covers_seven 534813760 64 8192 prec127_2 (by decide) (by decide) pass127_2

private def prec127_3 : ℕ := 0x4333554344333345333335344334465333343343343444333435534335434534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass127_3 : vtest9 535862336 64 8192 prec127_3=true := by decide +kernel
private theorem cert127_3 : Covers 535862336 536910912 :=
  covers_seven 535862336 64 8192 prec127_3 (by decide) (by decide) pass127_3

private theorem cert127 : Covers 532716608 536910912 := (covers_join cert127_0 (covers_join cert127_1 (covers_join cert127_2 cert127_3)))

private def prec128_0 : ℕ := 0x3333334543443354443334336335433443333343334543433333444333343343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass128_0 : vtest9 536910912 64 8192 prec128_0=true := by decide +kernel
private theorem cert128_0 : Covers 536910912 537959488 :=
  covers_seven 536910912 64 8192 prec128_0 (by decide) (by decide) pass128_0

private def prec128_1 : ℕ := 0x3733333435453533445543434355334633334433543533453343343443433434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass128_1 : vtest9 537959488 64 8192 prec128_1=true := by decide +kernel
private theorem cert128_1 : Covers 537959488 539008064 :=
  covers_seven 537959488 64 8192 prec128_1 (by decide) (by decide) pass128_1

private def prec128_2 : ℕ := 0x5474343355534645444333544343544353354343433335444543343343333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass128_2 : vtest9 539008064 64 8192 prec128_2=true := by decide +kernel
private theorem cert128_2 : Covers 539008064 540056640 :=
  covers_seven 539008064 64 8192 prec128_2 (by decide) (by decide) pass128_2

private def prec128_3 : ℕ := 0x4734344438333445433443333546643434344353355575345343334433333444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass128_3 : vtest9 540056640 64 8192 prec128_3=true := by decide +kernel
private theorem cert128_3 : Covers 540056640 541105216 :=
  covers_seven 540056640 64 8192 prec128_3 (by decide) (by decide) pass128_3

private theorem cert128 : Covers 536910912 541105216 := (covers_join cert128_0 (covers_join cert128_1 (covers_join cert128_2 cert128_3)))

private def prec129_0 : ℕ := 0x4434334643343344353343445543437434344334343343333433433444533443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass129_0 : vtest9 541105216 64 8192 prec129_0=true := by decide +kernel
private theorem cert129_0 : Covers 541105216 542153792 :=
  covers_seven 541105216 64 8192 prec129_0 (by decide) (by decide) pass129_0

private def prec129_1 : ℕ := 0x3454333343344353333434333444333343354434334533337353434445635333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass129_1 : vtest9 542153792 64 8192 prec129_1=true := by decide +kernel
private theorem cert129_1 : Covers 542153792 543202368 :=
  covers_seven 542153792 64 8192 prec129_1 (by decide) (by decide) pass129_1

private def prec129_2 : ℕ := 0x3443363644354333543333343334544535335335343333333435454355343454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass129_2 : vtest9 543202368 64 8192 prec129_2=true := by decide +kernel
private theorem cert129_2 : Covers 543202368 544250944 :=
  covers_seven 543202368 64 8192 prec129_2 (by decide) (by decide) pass129_2

private def prec129_3 : ℕ := 0x4346345334347343433345344335543443445543433344333535533333445333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass129_3 : vtest9 544250944 64 8192 prec129_3=true := by decide +kernel
private theorem cert129_3 : Covers 544250944 545299520 :=
  covers_seven 544250944 64 8192 prec129_3 (by decide) (by decide) pass129_3

private theorem cert129 : Covers 541105216 545299520 := (covers_join cert129_0 (covers_join cert129_1 (covers_join cert129_2 cert129_3)))

private def prec130_0 : ℕ := 0x3734334434554334333444454333334444534344343337545363533333343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass130_0 : vtest9 545299520 64 8192 prec130_0=true := by decide +kernel
private theorem cert130_0 : Covers 545299520 546348096 :=
  covers_seven 545299520 64 8192 prec130_0 (by decide) (by decide) pass130_0

private def prec130_1 : ℕ := 0x3446344333543444543534345333333433346345434333534333634334433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass130_1 : vtest9 546348096 64 8192 prec130_1=true := by decide +kernel
private theorem cert130_1 : Covers 546348096 547396672 :=
  covers_seven 546348096 64 8192 prec130_1 (by decide) (by decide) pass130_1

private def prec130_2 : ℕ := 0x4354334353333634344334344544333544543336355333353333353443445343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass130_2 : vtest9 547396672 64 8192 prec130_2=true := by decide +kernel
private theorem cert130_2 : Covers 547396672 548445248 :=
  covers_seven 547396672 64 8192 prec130_2 (by decide) (by decide) pass130_2

private def prec130_3 : ℕ := 0x5545634344543434555437444333443443333364453455343553333333333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass130_3 : vtest9 548445248 64 8192 prec130_3=true := by decide +kernel
private theorem cert130_3 : Covers 548445248 549493824 :=
  covers_seven 548445248 64 8192 prec130_3 (by decide) (by decide) pass130_3

private theorem cert130 : Covers 545299520 549493824 := (covers_join cert130_0 (covers_join cert130_1 (covers_join cert130_2 cert130_3)))

private def prec131_0 : ℕ := 0x4458344554346443533644353443633456344344334534433534693534334443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass131_0 : vtest9 549493824 64 8192 prec131_0=true := by decide +kernel
private theorem cert131_0 : Covers 549493824 550542400 :=
  covers_seven 549493824 64 8192 prec131_0 (by decide) (by decide) pass131_0

private def prec131_1 : ℕ := 0x4344343444453445443443534434433333343334434333334344334333444333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass131_1 : vtest9 550542400 64 8192 prec131_1=true := by decide +kernel
private theorem cert131_1 : Covers 550542400 551590976 :=
  covers_seven 550542400 64 8192 prec131_1 (by decide) (by decide) pass131_1

private def prec131_2 : ℕ := 0x3446543534335533433334433553433333435434344354444543434344736444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass131_2 : vtest9 551590976 64 8192 prec131_2=true := by decide +kernel
private theorem cert131_2 : Covers 551590976 552639552 :=
  covers_seven 551590976 64 8192 prec131_2 (by decide) (by decide) pass131_2

private def prec131_3 : ℕ := 0x3645533444333333733354435335333454343444433333333434443445434433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass131_3 : vtest9 552639552 64 8192 prec131_3=true := by decide +kernel
private theorem cert131_3 : Covers 552639552 553688128 :=
  covers_seven 552639552 64 8192 prec131_3 (by decide) (by decide) pass131_3

private theorem cert131 : Covers 549493824 553688128 := (covers_join cert131_0 (covers_join cert131_1 (covers_join cert131_2 cert131_3)))

private def prec132_0 : ℕ := 0x3438554344533553534343533434433434334443434433553334344354333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass132_0 : vtest9 553688128 64 8192 prec132_0=true := by decide +kernel
private theorem cert132_0 : Covers 553688128 554736704 :=
  covers_seven 553688128 64 8192 prec132_0 (by decide) (by decide) pass132_0

private def prec132_1 : ℕ := 0x3345443333333633334484353443443343443444433334543443333844343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass132_1 : vtest9 554736704 64 8192 prec132_1=true := by decide +kernel
private theorem cert132_1 : Covers 554736704 555785280 :=
  covers_seven 554736704 64 8192 prec132_1 (by decide) (by decide) pass132_1

private def prec132_2 : ℕ := 0x3344434335343333333544453444533443463433433433453443543343443343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass132_2 : vtest9 555785280 64 8192 prec132_2=true := by decide +kernel
private theorem cert132_2 : Covers 555785280 556833856 :=
  covers_seven 555785280 64 8192 prec132_2 (by decide) (by decide) pass132_2

private def prec132_3 : ℕ := 0x5343333444334643544333434433443356433533334433336464633543334443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass132_3 : vtest9 556833856 64 8192 prec132_3=true := by decide +kernel
private theorem cert132_3 : Covers 556833856 557882432 :=
  covers_seven 556833856 64 8192 prec132_3 (by decide) (by decide) pass132_3

private theorem cert132 : Covers 553688128 557882432 := (covers_join cert132_0 (covers_join cert132_1 (covers_join cert132_2 cert132_3)))

private def prec133_0 : ℕ := 0x3333334433363533544333375343453554354335534533433433333334443534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass133_0 : vtest9 557882432 64 8192 prec133_0=true := by decide +kernel
private theorem cert133_0 : Covers 557882432 558931008 :=
  covers_seven 557882432 64 8192 prec133_0 (by decide) (by decide) pass133_0

private def prec133_1 : ℕ := 0x5434344335334334533334346547336433333335444334634344333544433653
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass133_1 : vtest9 558931008 64 8192 prec133_1=true := by decide +kernel
private theorem cert133_1 : Covers 558931008 559979584 :=
  covers_seven 558931008 64 8192 prec133_1 (by decide) (by decide) pass133_1

private def prec133_2 : ℕ := 0x3364344433443336334473343454563333334433543446534334334344433533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass133_2 : vtest9 559979584 64 8192 prec133_2=true := by decide +kernel
private theorem cert133_2 : Covers 559979584 561028160 :=
  covers_seven 559979584 64 8192 prec133_2 (by decide) (by decide) pass133_2

private def prec133_3 : ℕ := 0x4393434333633334354433343334333433333333543334433433534344345443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass133_3 : vtest9 561028160 64 8192 prec133_3=true := by decide +kernel
private theorem cert133_3 : Covers 561028160 562076736 :=
  covers_seven 561028160 64 8192 prec133_3 (by decide) (by decide) pass133_3

private theorem cert133 : Covers 557882432 562076736 := (covers_join cert133_0 (covers_join cert133_1 (covers_join cert133_2 cert133_3)))

private def prec134_0 : ℕ := 0x3333454444343453345433333334336373334444353444464735543345334434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass134_0 : vtest9 562076736 64 8192 prec134_0=true := by decide +kernel
private theorem cert134_0 : Covers 562076736 563125312 :=
  covers_seven 562076736 64 8192 prec134_0 (by decide) (by decide) pass134_0

private def prec134_1 : ℕ := 0x3543333443333453333333333334335353344353433444333333343333663435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass134_1 : vtest9 563125312 64 8192 prec134_1=true := by decide +kernel
private theorem cert134_1 : Covers 563125312 564173888 :=
  covers_seven 563125312 64 8192 prec134_1 (by decide) (by decide) pass134_1

private def prec134_2 : ℕ := 0x3345333333436333634476444444433343333343444543333334353343544355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass134_2 : vtest9 564173888 64 8192 prec134_2=true := by decide +kernel
private theorem cert134_2 : Covers 564173888 565222464 :=
  covers_seven 564173888 64 8192 prec134_2 (by decide) (by decide) pass134_2

private def prec134_3 : ℕ := 0x4353333434343433354333443553535633443553443344433454334333544336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass134_3 : vtest9 565222464 64 8192 prec134_3=true := by decide +kernel
private theorem cert134_3 : Covers 565222464 566271040 :=
  covers_seven 565222464 64 8192 prec134_3 (by decide) (by decide) pass134_3

private theorem cert134 : Covers 562076736 566271040 := (covers_join cert134_0 (covers_join cert134_1 (covers_join cert134_2 cert134_3)))

private def prec135_0 : ℕ := 0x4444334633563433434345343334434335344554533364333333333333335444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass135_0 : vtest9 566271040 64 8192 prec135_0=true := by decide +kernel
private theorem cert135_0 : Covers 566271040 567319616 :=
  covers_seven 566271040 64 8192 prec135_0 (by decide) (by decide) pass135_0

private def prec135_1 : ℕ := 0x5455435345444433443333333354435333343334353453335344357434335333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass135_1 : vtest9 567319616 64 8192 prec135_1=true := by decide +kernel
private theorem cert135_1 : Covers 567319616 568368192 :=
  covers_seven 567319616 64 8192 prec135_1 (by decide) (by decide) pass135_1

private def prec135_2 : ℕ := 0x3434433444443333333434334643463333333335444444343334343333333466
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass135_2 : vtest9 568368192 64 8192 prec135_2=true := by decide +kernel
private theorem cert135_2 : Covers 568368192 569416768 :=
  covers_seven 568368192 64 8192 prec135_2 (by decide) (by decide) pass135_2

private def prec135_3 : ℕ := 0x3334433443443354533344543373443333444335553544335434533533533355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass135_3 : vtest9 569416768 64 8192 prec135_3=true := by decide +kernel
private theorem cert135_3 : Covers 569416768 570465344 :=
  covers_seven 569416768 64 8192 prec135_3 (by decide) (by decide) pass135_3

private theorem cert135 : Covers 566271040 570465344 := (covers_join cert135_0 (covers_join cert135_1 (covers_join cert135_2 cert135_3)))

private def prec136_0 : ℕ := 0x4555434644453444333335343353455344335343334443353343434434335344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass136_0 : vtest9 570465344 64 8192 prec136_0=true := by decide +kernel
private theorem cert136_0 : Covers 570465344 571513920 :=
  covers_seven 570465344 64 8192 prec136_0 (by decide) (by decide) pass136_0

private def prec136_1 : ℕ := 0x4333354334854536433333443333343434334343433343334454333343563435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass136_1 : vtest9 571513920 64 8192 prec136_1=true := by decide +kernel
private theorem cert136_1 : Covers 571513920 572562496 :=
  covers_seven 571513920 64 8192 prec136_1 (by decide) (by decide) pass136_1

private def prec136_2 : ℕ := 0x7334344343343543334433334445333334435553336333453437343334433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass136_2 : vtest9 572562496 64 8192 prec136_2=true := by decide +kernel
private theorem cert136_2 : Covers 572562496 573611072 :=
  covers_seven 572562496 64 8192 prec136_2 (by decide) (by decide) pass136_2

private def prec136_3 : ℕ := 0x3553343544353334433544443334334634553453334435534535343334434433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass136_3 : vtest9 573611072 64 8192 prec136_3=true := by decide +kernel
private theorem cert136_3 : Covers 573611072 574659648 :=
  covers_seven 573611072 64 8192 prec136_3 (by decide) (by decide) pass136_3

private theorem cert136 : Covers 570465344 574659648 := (covers_join cert136_0 (covers_join cert136_1 (covers_join cert136_2 cert136_3)))

private def prec137_0 : ℕ := 0x3334334334434346343443453444433333334333334363343453333434434354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass137_0 : vtest9 574659648 64 8192 prec137_0=true := by decide +kernel
private theorem cert137_0 : Covers 574659648 575708224 :=
  covers_seven 574659648 64 8192 prec137_0 (by decide) (by decide) pass137_0

private def prec137_1 : ℕ := 0x3358435435343434335343344453536437333335333634335333334443436334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass137_1 : vtest9 575708224 64 8192 prec137_1=true := by decide +kernel
private theorem cert137_1 : Covers 575708224 576756800 :=
  covers_seven 575708224 64 8192 prec137_1 (by decide) (by decide) pass137_1

private def prec137_2 : ℕ := 0x3343554533333333345434356433343545337434333543334333553535335335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass137_2 : vtest9 576756800 64 8192 prec137_2=true := by decide +kernel
private theorem cert137_2 : Covers 576756800 577805376 :=
  covers_seven 576756800 64 8192 prec137_2 (by decide) (by decide) pass137_2

private def prec137_3 : ℕ := 0x3353336333444434334443347353335533333363343534333344444443536344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass137_3 : vtest9 577805376 64 8192 prec137_3=true := by decide +kernel
private theorem cert137_3 : Covers 577805376 578853952 :=
  covers_seven 577805376 64 8192 prec137_3 (by decide) (by decide) pass137_3

private theorem cert137 : Covers 574659648 578853952 := (covers_join cert137_0 (covers_join cert137_1 (covers_join cert137_2 cert137_3)))

private def prec138_0 : ℕ := 0x5434363353435343543433343435333544348334353333435355346333354343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass138_0 : vtest9 578853952 64 8192 prec138_0=true := by decide +kernel
private theorem cert138_0 : Covers 578853952 579902528 :=
  covers_seven 578853952 64 8192 prec138_0 (by decide) (by decide) pass138_0

private def prec138_1 : ℕ := 0x4364343344434443433343453445434373543335336333343443443354333344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass138_1 : vtest9 579902528 64 8192 prec138_1=true := by decide +kernel
private theorem cert138_1 : Covers 579902528 580951104 :=
  covers_seven 579902528 64 8192 prec138_1 (by decide) (by decide) pass138_1

private def prec138_2 : ℕ := 0x3433743443533433534345473343353534343453434343343333354543353334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass138_2 : vtest9 580951104 64 8192 prec138_2=true := by decide +kernel
private theorem cert138_2 : Covers 580951104 581999680 :=
  covers_seven 580951104 64 8192 prec138_2 (by decide) (by decide) pass138_2

private def prec138_3 : ℕ := 0x3433435433333533343435534453343343534345397334684634355374633345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass138_3 : vtest9 581999680 64 8192 prec138_3=true := by decide +kernel
private theorem cert138_3 : Covers 581999680 583048256 :=
  covers_seven 581999680 64 8192 prec138_3 (by decide) (by decide) pass138_3

private theorem cert138 : Covers 578853952 583048256 := (covers_join cert138_0 (covers_join cert138_1 (covers_join cert138_2 cert138_3)))

private def prec139_0 : ℕ := 0x3533544433345374433355533374345744333353643434443434334345344534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass139_0 : vtest9 583048256 64 8192 prec139_0=true := by decide +kernel
private theorem cert139_0 : Covers 583048256 584096832 :=
  covers_seven 583048256 64 8192 prec139_0 (by decide) (by decide) pass139_0

private def prec139_1 : ℕ := 0x4333453344454333333334534334344333543433534353333535543333333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass139_1 : vtest9 584096832 64 8192 prec139_1=true := by decide +kernel
private theorem cert139_1 : Covers 584096832 585145408 :=
  covers_seven 584096832 64 8192 prec139_1 (by decide) (by decide) pass139_1

private def prec139_2 : ℕ := 0x3333434346443453443333333333433533333433545355546344344534334634
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass139_2 : vtest9 585145408 64 8192 prec139_2=true := by decide +kernel
private theorem cert139_2 : Covers 585145408 586193984 :=
  covers_seven 585145408 64 8192 prec139_2 (by decide) (by decide) pass139_2

private def prec139_3 : ℕ := 0x3333333543339537437533644443443533445444633443333344338453334344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass139_3 : vtest9 586193984 64 8192 prec139_3=true := by decide +kernel
private theorem cert139_3 : Covers 586193984 587242560 :=
  covers_seven 586193984 64 8192 prec139_3 (by decide) (by decide) pass139_3

private theorem cert139 : Covers 583048256 587242560 := (covers_join cert139_0 (covers_join cert139_1 (covers_join cert139_2 cert139_3)))

private def prec140_0 : ℕ := 0x3333333455335334553334333435333434334553364543435344444363334453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass140_0 : vtest9 587242560 64 8192 prec140_0=true := by decide +kernel
private theorem cert140_0 : Covers 587242560 588291136 :=
  covers_seven 587242560 64 8192 prec140_0 (by decide) (by decide) pass140_0

private def prec140_1 : ℕ := 0x3343635344333433345434433463446444433443433333354434655433333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass140_1 : vtest9 588291136 64 8192 prec140_1=true := by decide +kernel
private theorem cert140_1 : Covers 588291136 589339712 :=
  covers_seven 588291136 64 8192 prec140_1 (by decide) (by decide) pass140_1

private def prec140_2 : ℕ := 0x5533544334344533533453333334354333343443433346355643333334334343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass140_2 : vtest9 589339712 64 8192 prec140_2=true := by decide +kernel
private theorem cert140_2 : Covers 589339712 590388288 :=
  covers_seven 589339712 64 8192 prec140_2 (by decide) (by decide) pass140_2

private def prec140_3 : ℕ := 0x4333444335543433333333543544355343455333333334433343333353643334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass140_3 : vtest9 590388288 64 8192 prec140_3=true := by decide +kernel
private theorem cert140_3 : Covers 590388288 591436864 :=
  covers_seven 590388288 64 8192 prec140_3 (by decide) (by decide) pass140_3

private theorem cert140 : Covers 587242560 591436864 := (covers_join cert140_0 (covers_join cert140_1 (covers_join cert140_2 cert140_3)))

private def prec141_0 : ℕ := 0x3333333533383533343443546445333443333334444333443434444434333443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass141_0 : vtest9 591436864 64 8192 prec141_0=true := by decide +kernel
private theorem cert141_0 : Covers 591436864 592485440 :=
  covers_seven 591436864 64 8192 prec141_0 (by decide) (by decide) pass141_0

private def prec141_1 : ℕ := 0x3443644544734336333334343533453533435434333535333643435443344354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass141_1 : vtest9 592485440 64 8192 prec141_1=true := by decide +kernel
private theorem cert141_1 : Covers 592485440 593534016 :=
  covers_seven 592485440 64 8192 prec141_1 (by decide) (by decide) pass141_1

private def prec141_2 : ℕ := 0x3433333664344534464454434334546463634434333353433453343344334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass141_2 : vtest9 593534016 64 8192 prec141_2=true := by decide +kernel
private theorem cert141_2 : Covers 593534016 594582592 :=
  covers_seven 593534016 64 8192 prec141_2 (by decide) (by decide) pass141_2

private def prec141_3 : ℕ := 0x4336533653333344433543343333353343444535443343334464554334446743
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass141_3 : vtest9 594582592 64 8192 prec141_3=true := by decide +kernel
private theorem cert141_3 : Covers 594582592 595631168 :=
  covers_seven 594582592 64 8192 prec141_3 (by decide) (by decide) pass141_3

private theorem cert141 : Covers 591436864 595631168 := (covers_join cert141_0 (covers_join cert141_1 (covers_join cert141_2 cert141_3)))

private def prec142_0 : ℕ := 0x6365443433344433356333539443334433445343343563333334344345333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass142_0 : vtest9 595631168 64 8192 prec142_0=true := by decide +kernel
private theorem cert142_0 : Covers 595631168 596679744 :=
  covers_seven 595631168 64 8192 prec142_0 (by decide) (by decide) pass142_0

private def prec142_1 : ℕ := 0x3343533447443433433464333333433774433443333343334445443333344435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass142_1 : vtest9 596679744 64 8192 prec142_1=true := by decide +kernel
private theorem cert142_1 : Covers 596679744 597728320 :=
  covers_seven 596679744 64 8192 prec142_1 (by decide) (by decide) pass142_1

private def prec142_2 : ℕ := 0x4653334333333343353453545343434434433444433355344343353434356333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass142_2 : vtest9 597728320 64 8192 prec142_2=true := by decide +kernel
private theorem cert142_2 : Covers 597728320 598776896 :=
  covers_seven 597728320 64 8192 prec142_2 (by decide) (by decide) pass142_2

private def prec142_3 : ℕ := 0x5434333343343445333433334543534344544434334533353554433333434343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass142_3 : vtest9 598776896 64 8192 prec142_3=true := by decide +kernel
private theorem cert142_3 : Covers 598776896 599825472 :=
  covers_seven 598776896 64 8192 prec142_3 (by decide) (by decide) pass142_3

private theorem cert142 : Covers 595631168 599825472 := (covers_join cert142_0 (covers_join cert142_1 (covers_join cert142_2 cert142_3)))

private def prec143_0 : ℕ := 0x5333333343444433533435333334544565344334365334453344345343433344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass143_0 : vtest9 599825472 64 8192 prec143_0=true := by decide +kernel
private theorem cert143_0 : Covers 599825472 600874048 :=
  covers_seven 599825472 64 8192 prec143_0 (by decide) (by decide) pass143_0

private def prec143_1 : ℕ := 0x6333344333353533433443533334334334353333344334633343334334333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass143_1 : vtest9 600874048 64 8192 prec143_1=true := by decide +kernel
private theorem cert143_1 : Covers 600874048 601922624 :=
  covers_seven 600874048 64 8192 prec143_1 (by decide) (by decide) pass143_1

private def prec143_2 : ℕ := 0x3334333334573373534345475353334353344563334344343434544334543443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass143_2 : vtest9 601922624 64 8192 prec143_2=true := by decide +kernel
private theorem cert143_2 : Covers 601922624 602971200 :=
  covers_seven 601922624 64 8192 prec143_2 (by decide) (by decide) pass143_2

private def prec143_3 : ℕ := 0x3353343334433444433455354533334443434434634455536363434435333633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass143_3 : vtest9 602971200 64 8192 prec143_3=true := by decide +kernel
private theorem cert143_3 : Covers 602971200 604019776 :=
  covers_seven 602971200 64 8192 prec143_3 (by decide) (by decide) pass143_3

private theorem cert143 : Covers 599825472 604019776 := (covers_join cert143_0 (covers_join cert143_1 (covers_join cert143_2 cert143_3)))

private def prec144_0 : ℕ := 0x3333344534334334334334333443343334344343453343533433333434363443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass144_0 : vtest9 604019776 64 8192 prec144_0=true := by decide +kernel
private theorem cert144_0 : Covers 604019776 605068352 :=
  covers_seven 604019776 64 8192 prec144_0 (by decide) (by decide) pass144_0

private def prec144_1 : ℕ := 0x4333443333343334333353363346453334343383345533343376444346444434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass144_1 : vtest9 605068352 64 8192 prec144_1=true := by decide +kernel
private theorem cert144_1 : Covers 605068352 606116928 :=
  covers_seven 605068352 64 8192 prec144_1 (by decide) (by decide) pass144_1

private def prec144_2 : ℕ := 0x3334333344353434343436343354333343443434353333333334464333353445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass144_2 : vtest9 606116928 64 8192 prec144_2=true := by decide +kernel
private theorem cert144_2 : Covers 606116928 607165504 :=
  covers_seven 606116928 64 8192 prec144_2 (by decide) (by decide) pass144_2

private def prec144_3 : ℕ := 0x4453333433355446353533435453433343346433533353454334443433333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass144_3 : vtest9 607165504 64 8192 prec144_3=true := by decide +kernel
private theorem cert144_3 : Covers 607165504 608214080 :=
  covers_seven 607165504 64 8192 prec144_3 (by decide) (by decide) pass144_3

private theorem cert144 : Covers 604019776 608214080 := (covers_join cert144_0 (covers_join cert144_1 (covers_join cert144_2 cert144_3)))

private def prec145_0 : ℕ := 0x3354333455443334334435433535433534433533463334333453434333434333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass145_0 : vtest9 608214080 64 8192 prec145_0=true := by decide +kernel
private theorem cert145_0 : Covers 608214080 609262656 :=
  covers_seven 608214080 64 8192 prec145_0 (by decide) (by decide) pass145_0

private def prec145_1 : ℕ := 0x5343533363333346453353643345337433535533333335344443633334436354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass145_1 : vtest9 609262656 64 8192 prec145_1=true := by decide +kernel
private theorem cert145_1 : Covers 609262656 610311232 :=
  covers_seven 609262656 64 8192 prec145_1 (by decide) (by decide) pass145_1

private def prec145_2 : ℕ := 0x4333434334454334333433333535534433444443333433543444434333373343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass145_2 : vtest9 610311232 64 8192 prec145_2=true := by decide +kernel
private theorem cert145_2 : Covers 610311232 611359808 :=
  covers_seven 610311232 64 8192 prec145_2 (by decide) (by decide) pass145_2

private def prec145_3 : ℕ := 0x3544335334335335333544556334433333334433563335343335335343334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass145_3 : vtest9 611359808 64 8192 prec145_3=true := by decide +kernel
private theorem cert145_3 : Covers 611359808 612408384 :=
  covers_seven 611359808 64 8192 prec145_3 (by decide) (by decide) pass145_3

private theorem cert145 : Covers 608214080 612408384 := (covers_join cert145_0 (covers_join cert145_1 (covers_join cert145_2 cert145_3)))

private def prec146_0 : ℕ := 0x4335433334333333433434344333334344353335334333343335445343333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass146_0 : vtest9 612408384 64 8192 prec146_0=true := by decide +kernel
private theorem cert146_0 : Covers 612408384 613456960 :=
  covers_seven 612408384 64 8192 prec146_0 (by decide) (by decide) pass146_0

private def prec146_1 : ℕ := 0x4334533434343443336666333933445335334443433335644454343335554344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass146_1 : vtest9 613456960 64 8192 prec146_1=true := by decide +kernel
private theorem cert146_1 : Covers 613456960 614505536 :=
  covers_seven 613456960 64 8192 prec146_1 (by decide) (by decide) pass146_1

private def prec146_2 : ℕ := 0x5435338363333345334343344363336433339343435335353444433343545333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass146_2 : vtest9 614505536 64 8192 prec146_2=true := by decide +kernel
private theorem cert146_2 : Covers 614505536 615554112 :=
  covers_seven 614505536 64 8192 prec146_2 (by decide) (by decide) pass146_2

private def prec146_3 : ℕ := 0x4433533343343464435454434534353434643533334336344433446433335445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass146_3 : vtest9 615554112 64 8192 prec146_3=true := by decide +kernel
private theorem cert146_3 : Covers 615554112 616602688 :=
  covers_seven 615554112 64 8192 prec146_3 (by decide) (by decide) pass146_3

private theorem cert146 : Covers 612408384 616602688 := (covers_join cert146_0 (covers_join cert146_1 (covers_join cert146_2 cert146_3)))

private def prec147_0 : ℕ := 0x3344358334354433533343333355453333333534354333333334434343364443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass147_0 : vtest9 616602688 64 8192 prec147_0=true := by decide +kernel
private theorem cert147_0 : Covers 616602688 617651264 :=
  covers_seven 616602688 64 8192 prec147_0 (by decide) (by decide) pass147_0

private def prec147_1 : ℕ := 0x8334344434344643334444345333443344333334333333363356333354334433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass147_1 : vtest9 617651264 64 8192 prec147_1=true := by decide +kernel
private theorem cert147_1 : Covers 617651264 618699840 :=
  covers_seven 617651264 64 8192 prec147_1 (by decide) (by decide) pass147_1

private def prec147_2 : ℕ := 0x5433333434435333343347433433453353333434434333433433443436454333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass147_2 : vtest9 618699840 64 8192 prec147_2=true := by decide +kernel
private theorem cert147_2 : Covers 618699840 619748416 :=
  covers_seven 618699840 64 8192 prec147_2 (by decide) (by decide) pass147_2

private def prec147_3 : ℕ := 0x6355344343335334553343333344433443333575356344354434333353353354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass147_3 : vtest9 619748416 64 8192 prec147_3=true := by decide +kernel
private theorem cert147_3 : Covers 619748416 620796992 :=
  covers_seven 619748416 64 8192 prec147_3 (by decide) (by decide) pass147_3

private theorem cert147 : Covers 616602688 620796992 := (covers_join cert147_0 (covers_join cert147_1 (covers_join cert147_2 cert147_3)))

private def prec148_0 : ℕ := 0x4333545343336333433355445535453443354345333345343533335336534533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass148_0 : vtest9 620796992 64 8192 prec148_0=true := by decide +kernel
private theorem cert148_0 : Covers 620796992 621845568 :=
  covers_seven 620796992 64 8192 prec148_0 (by decide) (by decide) pass148_0

private def prec148_1 : ℕ := 0x4344335433536335336433336334445453544443353333333454334436333453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass148_1 : vtest9 621845568 64 8192 prec148_1=true := by decide +kernel
private theorem cert148_1 : Covers 621845568 622894144 :=
  covers_seven 621845568 64 8192 prec148_1 (by decide) (by decide) pass148_1

private def prec148_2 : ℕ := 0x4434333343333443343435433334443743533434336345343334343333344453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass148_2 : vtest9 622894144 64 8192 prec148_2=true := by decide +kernel
private theorem cert148_2 : Covers 622894144 623942720 :=
  covers_seven 622894144 64 8192 prec148_2 (by decide) (by decide) pass148_2

private def prec148_3 : ℕ := 0x3345343533444443334433346445356335353434563344633645333434354336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass148_3 : vtest9 623942720 64 8192 prec148_3=true := by decide +kernel
private theorem cert148_3 : Covers 623942720 624991296 :=
  covers_seven 623942720 64 8192 prec148_3 (by decide) (by decide) pass148_3

private theorem cert148 : Covers 620796992 624991296 := (covers_join cert148_0 (covers_join cert148_1 (covers_join cert148_2 cert148_3)))

private def prec149_0 : ℕ := 0x4433333435454554435343443334434434333544333337333334433343334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass149_0 : vtest9 624991296 64 8192 prec149_0=true := by decide +kernel
private theorem cert149_0 : Covers 624991296 626039872 :=
  covers_seven 624991296 64 8192 prec149_0 (by decide) (by decide) pass149_0

private def prec149_1 : ℕ := 0x3334434334335435343344434453444334448364343433443333435734443543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass149_1 : vtest9 626039872 64 8192 prec149_1=true := by decide +kernel
private theorem cert149_1 : Covers 626039872 627088448 :=
  covers_seven 626039872 64 8192 prec149_1 (by decide) (by decide) pass149_1

private def prec149_2 : ℕ := 0x3434443453353334454333453533733843448344355434543345333533363435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass149_2 : vtest9 627088448 64 8192 prec149_2=true := by decide +kernel
private theorem cert149_2 : Covers 627088448 628137024 :=
  covers_seven 627088448 64 8192 prec149_2 (by decide) (by decide) pass149_2

private def prec149_3 : ℕ := 0x3334333434333536433434453534744434345343344395355333333343346344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass149_3 : vtest9 628137024 64 8192 prec149_3=true := by decide +kernel
private theorem cert149_3 : Covers 628137024 629185600 :=
  covers_seven 628137024 64 8192 prec149_3 (by decide) (by decide) pass149_3

private theorem cert149 : Covers 624991296 629185600 := (covers_join cert149_0 (covers_join cert149_1 (covers_join cert149_2 cert149_3)))

private def prec150_0 : ℕ := 0x4433333343635333533435534334333343444353433343433643434355333546
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass150_0 : vtest9 629185600 64 8192 prec150_0=true := by decide +kernel
private theorem cert150_0 : Covers 629185600 630234176 :=
  covers_seven 629185600 64 8192 prec150_0 (by decide) (by decide) pass150_0

private def prec150_1 : ℕ := 0x4334353535433654344433344353333333343443433433343335433333344354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass150_1 : vtest9 630234176 64 8192 prec150_1=true := by decide +kernel
private theorem cert150_1 : Covers 630234176 631282752 :=
  covers_seven 630234176 64 8192 prec150_1 (by decide) (by decide) pass150_1

private def prec150_2 : ℕ := 0x3633444333643543533444644553333333336333333453333533355455533533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass150_2 : vtest9 631282752 64 8192 prec150_2=true := by decide +kernel
private theorem cert150_2 : Covers 631282752 632331328 :=
  covers_seven 631282752 64 8192 prec150_2 (by decide) (by decide) pass150_2

private def prec150_3 : ℕ := 0x4536445635434333463653553344435634534355334346544335435364443355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass150_3 : vtest9 632331328 64 8192 prec150_3=true := by decide +kernel
private theorem cert150_3 : Covers 632331328 633379904 :=
  covers_seven 632331328 64 8192 prec150_3 (by decide) (by decide) pass150_3

private theorem cert150 : Covers 629185600 633379904 := (covers_join cert150_0 (covers_join cert150_1 (covers_join cert150_2 cert150_3)))

private def prec151_0 : ℕ := 0x4344433433533443533333533453553433454433333343336333343334454333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass151_0 : vtest9 633379904 64 8192 prec151_0=true := by decide +kernel
private theorem cert151_0 : Covers 633379904 634428480 :=
  covers_seven 633379904 64 8192 prec151_0 (by decide) (by decide) pass151_0

private def prec151_1 : ℕ := 0x3337435635635345333336536334334434334433334433434344333564354433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass151_1 : vtest9 634428480 64 8192 prec151_1=true := by decide +kernel
private theorem cert151_1 : Covers 634428480 635477056 :=
  covers_seven 634428480 64 8192 prec151_1 (by decide) (by decide) pass151_1

private def prec151_2 : ℕ := 0x3354533334434333454543335a63433333434453463444443334365333643333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass151_2 : vtest9 635477056 64 8192 prec151_2=true := by decide +kernel
private theorem cert151_2 : Covers 635477056 636525632 :=
  covers_seven 635477056 64 8192 prec151_2 (by decide) (by decide) pass151_2

private def prec151_3 : ℕ := 0x4534443333455334353445334534334633343334343433653334443533434334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass151_3 : vtest9 636525632 64 8192 prec151_3=true := by decide +kernel
private theorem cert151_3 : Covers 636525632 637574208 :=
  covers_seven 636525632 64 8192 prec151_3 (by decide) (by decide) pass151_3

private theorem cert151 : Covers 633379904 637574208 := (covers_join cert151_0 (covers_join cert151_1 (covers_join cert151_2 cert151_3)))

private def prec152_0 : ℕ := 0x4455444343643633443444544345333543433333444333335433455435364334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass152_0 : vtest9 637574208 64 8192 prec152_0=true := by decide +kernel
private theorem cert152_0 : Covers 637574208 638622784 :=
  covers_seven 637574208 64 8192 prec152_0 (by decide) (by decide) pass152_0

private def prec152_1 : ℕ := 0x3554363433643343434433334443333434533433345333643463536535736333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass152_1 : vtest9 638622784 64 8192 prec152_1=true := by decide +kernel
private theorem cert152_1 : Covers 638622784 639671360 :=
  covers_seven 638622784 64 8192 prec152_1 (by decide) (by decide) pass152_1

private def prec152_2 : ℕ := 0x3364333444443563345433344543433343344335544434635463444433335443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass152_2 : vtest9 639671360 64 8192 prec152_2=true := by decide +kernel
private theorem cert152_2 : Covers 639671360 640719936 :=
  covers_seven 639671360 64 8192 prec152_2 (by decide) (by decide) pass152_2

private def prec152_3 : ℕ := 0x3333443334533333333344334433433535543433333443333343333533353343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass152_3 : vtest9 640719936 64 8192 prec152_3=true := by decide +kernel
private theorem cert152_3 : Covers 640719936 641768512 :=
  covers_seven 640719936 64 8192 prec152_3 (by decide) (by decide) pass152_3

private theorem cert152 : Covers 637574208 641768512 := (covers_join cert152_0 (covers_join cert152_1 (covers_join cert152_2 cert152_3)))

private def prec153_0 : ℕ := 0x6444364534444343334354345443333443643353433335434344333355343446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass153_0 : vtest9 641768512 64 8192 prec153_0=true := by decide +kernel
private theorem cert153_0 : Covers 641768512 642817088 :=
  covers_seven 641768512 64 8192 prec153_0 (by decide) (by decide) pass153_0

private def prec153_1 : ℕ := 0x4444433354336333333343433433545443343434544343534343344334333344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass153_1 : vtest9 642817088 64 8192 prec153_1=true := by decide +kernel
private theorem cert153_1 : Covers 642817088 643865664 :=
  covers_seven 642817088 64 8192 prec153_1 (by decide) (by decide) pass153_1

private def prec153_2 : ℕ := 0x3434343344334433453643343344334333435653453343343354343443643434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass153_2 : vtest9 643865664 64 8192 prec153_2=true := by decide +kernel
private theorem cert153_2 : Covers 643865664 644914240 :=
  covers_seven 643865664 64 8192 prec153_2 (by decide) (by decide) pass153_2

private def prec153_3 : ℕ := 0x4334333644535434334434333633333734334363334445554344434354534434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass153_3 : vtest9 644914240 64 8192 prec153_3=true := by decide +kernel
private theorem cert153_3 : Covers 644914240 645962816 :=
  covers_seven 644914240 64 8192 prec153_3 (by decide) (by decide) pass153_3

private theorem cert153 : Covers 641768512 645962816 := (covers_join cert153_0 (covers_join cert153_1 (covers_join cert153_2 cert153_3)))

private def prec154_0 : ℕ := 0x3544735333433433343343433353333445335533334633543333335544334346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass154_0 : vtest9 645962816 64 8192 prec154_0=true := by decide +kernel
private theorem cert154_0 : Covers 645962816 647011392 :=
  covers_seven 645962816 64 8192 prec154_0 (by decide) (by decide) pass154_0

private def prec154_1 : ℕ := 0x4333344344533435543343633365343444434537363434363443343333434343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass154_1 : vtest9 647011392 64 8192 prec154_1=true := by decide +kernel
private theorem cert154_1 : Covers 647011392 648059968 :=
  covers_seven 647011392 64 8192 prec154_1 (by decide) (by decide) pass154_1

private def prec154_2 : ℕ := 0x4433433455353333335453363353333634335334343333434453334433334433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass154_2 : vtest9 648059968 64 8192 prec154_2=true := by decide +kernel
private theorem cert154_2 : Covers 648059968 649108544 :=
  covers_seven 648059968 64 8192 prec154_2 (by decide) (by decide) pass154_2

private def prec154_3 : ℕ := 0x5433363343445434565544334333534553334334434334334553443336344334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass154_3 : vtest9 649108544 64 8192 prec154_3=true := by decide +kernel
private theorem cert154_3 : Covers 649108544 650157120 :=
  covers_seven 649108544 64 8192 prec154_3 (by decide) (by decide) pass154_3

private theorem cert154 : Covers 645962816 650157120 := (covers_join cert154_0 (covers_join cert154_1 (covers_join cert154_2 cert154_3)))

private def prec155_0 : ℕ := 0x3343343554334453346333434543334534453335453434453434433333543333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass155_0 : vtest9 650157120 64 8192 prec155_0=true := by decide +kernel
private theorem cert155_0 : Covers 650157120 651205696 :=
  covers_seven 650157120 64 8192 prec155_0 (by decide) (by decide) pass155_0

private def prec155_1 : ℕ := 0x3434335533335335443533363533433333433444553445433334343355443334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass155_1 : vtest9 651205696 64 8192 prec155_1=true := by decide +kernel
private theorem cert155_1 : Covers 651205696 652254272 :=
  covers_seven 651205696 64 8192 prec155_1 (by decide) (by decide) pass155_1

private def prec155_2 : ℕ := 0x3344364445433453533433533434334433333364334334333443333344433353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass155_2 : vtest9 652254272 64 8192 prec155_2=true := by decide +kernel
private theorem cert155_2 : Covers 652254272 653302848 :=
  covers_seven 652254272 64 8192 prec155_2 (by decide) (by decide) pass155_2

private def prec155_3 : ℕ := 0x3445333743433635445334333353356443334343434453733333753333334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass155_3 : vtest9 653302848 64 8192 prec155_3=true := by decide +kernel
private theorem cert155_3 : Covers 653302848 654351424 :=
  covers_seven 653302848 64 8192 prec155_3 (by decide) (by decide) pass155_3

private theorem cert155 : Covers 650157120 654351424 := (covers_join cert155_0 (covers_join cert155_1 (covers_join cert155_2 cert155_3)))

private def prec156_0 : ℕ := 0x3354443334343543453334434344733353434353353334443454533434336334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass156_0 : vtest9 654351424 64 8192 prec156_0=true := by decide +kernel
private theorem cert156_0 : Covers 654351424 655400000 :=
  covers_seven 654351424 64 8192 prec156_0 (by decide) (by decide) pass156_0

private def prec156_1 : ℕ := 0x4635443544443334443343344344533453433334533335346333333433333445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass156_1 : vtest9 655400000 64 8192 prec156_1=true := by decide +kernel
private theorem cert156_1 : Covers 655400000 656448576 :=
  covers_seven 655400000 64 8192 prec156_1 (by decide) (by decide) pass156_1

private def prec156_2 : ℕ := 0x3335465343444333345343433335353344343443644453354336433533344344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass156_2 : vtest9 656448576 64 8192 prec156_2=true := by decide +kernel
private theorem cert156_2 : Covers 656448576 657497152 :=
  covers_seven 656448576 64 8192 prec156_2 (by decide) (by decide) pass156_2

private def prec156_3 : ℕ := 0x4336334433443334333344333433333344333333333445333343443335344368
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass156_3 : vtest9 657497152 64 8192 prec156_3=true := by decide +kernel
private theorem cert156_3 : Covers 657497152 658545728 :=
  covers_seven 657497152 64 8192 prec156_3 (by decide) (by decide) pass156_3

private theorem cert156 : Covers 654351424 658545728 := (covers_join cert156_0 (covers_join cert156_1 (covers_join cert156_2 cert156_3)))

private def prec157_0 : ℕ := 0x3333543343434436384333344433344444433633443433354445343555443333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass157_0 : vtest9 658545728 64 8192 prec157_0=true := by decide +kernel
private theorem cert157_0 : Covers 658545728 659594304 :=
  covers_seven 658545728 64 8192 prec157_0 (by decide) (by decide) pass157_0

private def prec157_1 : ℕ := 0x4343334343344534363343555433343333444733355453533333454345333463
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass157_1 : vtest9 659594304 64 8192 prec157_1=true := by decide +kernel
private theorem cert157_1 : Covers 659594304 660642880 :=
  covers_seven 659594304 64 8192 prec157_1 (by decide) (by decide) pass157_1

private def prec157_2 : ℕ := 0x4333343335544333343335344433434453544434444356444563334445333344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass157_2 : vtest9 660642880 64 8192 prec157_2=true := by decide +kernel
private theorem cert157_2 : Covers 660642880 661691456 :=
  covers_seven 660642880 64 8192 prec157_2 (by decide) (by decide) pass157_2

private def prec157_3 : ℕ := 0x3534333375343443434443554355733333363353333343434433443454334344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass157_3 : vtest9 661691456 64 8192 prec157_3=true := by decide +kernel
private theorem cert157_3 : Covers 661691456 662740032 :=
  covers_seven 661691456 64 8192 prec157_3 (by decide) (by decide) pass157_3

private theorem cert157 : Covers 658545728 662740032 := (covers_join cert157_0 (covers_join cert157_1 (covers_join cert157_2 cert157_3)))

private def prec158_0 : ℕ := 0x4335464334353435344443633433433344343344433543443333543333554455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass158_0 : vtest9 662740032 64 8192 prec158_0=true := by decide +kernel
private theorem cert158_0 : Covers 662740032 663788608 :=
  covers_seven 662740032 64 8192 prec158_0 (by decide) (by decide) pass158_0

private def prec158_1 : ℕ := 0x6344443633334444534434633347634433353554543333344448343643333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass158_1 : vtest9 663788608 64 8192 prec158_1=true := by decide +kernel
private theorem cert158_1 : Covers 663788608 664837184 :=
  covers_seven 663788608 64 8192 prec158_1 (by decide) (by decide) pass158_1

private def prec158_2 : ℕ := 0x3336535456353443467333533333344343733333334555533353333344333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass158_2 : vtest9 664837184 64 8192 prec158_2=true := by decide +kernel
private theorem cert158_2 : Covers 664837184 665885760 :=
  covers_seven 664837184 64 8192 prec158_2 (by decide) (by decide) pass158_2

private def prec158_3 : ℕ := 0x3333444353433533454343335355443444364443436344484534464433433433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass158_3 : vtest9 665885760 64 8192 prec158_3=true := by decide +kernel
private theorem cert158_3 : Covers 665885760 666934336 :=
  covers_seven 665885760 64 8192 prec158_3 (by decide) (by decide) pass158_3

private theorem cert158 : Covers 662740032 666934336 := (covers_join cert158_0 (covers_join cert158_1 (covers_join cert158_2 cert158_3)))

private def prec159_0 : ℕ := 0x3434545644333444443344333433335346363353333344433334543353345334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass159_0 : vtest9 666934336 64 8192 prec159_0=true := by decide +kernel
private theorem cert159_0 : Covers 666934336 667982912 :=
  covers_seven 666934336 64 8192 prec159_0 (by decide) (by decide) pass159_0

private def prec159_1 : ℕ := 0x3344335444435533354353345435333343535353344343543444433534334454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass159_1 : vtest9 667982912 64 8192 prec159_1=true := by decide +kernel
private theorem cert159_1 : Covers 667982912 669031488 :=
  covers_seven 667982912 64 8192 prec159_1 (by decide) (by decide) pass159_1

private def prec159_2 : ℕ := 0x3635433334333333334543465433353433443333335345347333353343344333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass159_2 : vtest9 669031488 64 8192 prec159_2=true := by decide +kernel
private theorem cert159_2 : Covers 669031488 670080064 :=
  covers_seven 669031488 64 8192 prec159_2 (by decide) (by decide) pass159_2

private def prec159_3 : ℕ := 0x3435344355463334433343443345334445534543345543353353346345533355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass159_3 : vtest9 670080064 64 8192 prec159_3=true := by decide +kernel
private theorem cert159_3 : Covers 670080064 671128640 :=
  covers_seven 670080064 64 8192 prec159_3 (by decide) (by decide) pass159_3

private theorem cert159 : Covers 666934336 671128640 := (covers_join cert159_0 (covers_join cert159_1 (covers_join cert159_2 cert159_3)))

private def prec160_0 : ℕ := 0x3334336384434334443353444633334454353553336473443443433533353343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass160_0 : vtest9 671128640 64 8192 prec160_0=true := by decide +kernel
private theorem cert160_0 : Covers 671128640 672177216 :=
  covers_seven 671128640 64 8192 prec160_0 (by decide) (by decide) pass160_0

private def prec160_1 : ℕ := 0x3333445434433334434455575343345663344434333433343433333334336433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass160_1 : vtest9 672177216 64 8192 prec160_1=true := by decide +kernel
private theorem cert160_1 : Covers 672177216 673225792 :=
  covers_seven 672177216 64 8192 prec160_1 (by decide) (by decide) pass160_1

private def prec160_2 : ℕ := 0x3343334543454463644433344343335356333343634453433483343433343449
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass160_2 : vtest9 673225792 64 8192 prec160_2=true := by decide +kernel
private theorem cert160_2 : Covers 673225792 674274368 :=
  covers_seven 673225792 64 8192 prec160_2 (by decide) (by decide) pass160_2

private def prec160_3 : ℕ := 0x3434544443334343333333333544333343434533333343334534534354343733
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass160_3 : vtest9 674274368 64 8192 prec160_3=true := by decide +kernel
private theorem cert160_3 : Covers 674274368 675322944 :=
  covers_seven 674274368 64 8192 prec160_3 (by decide) (by decide) pass160_3

private theorem cert160 : Covers 671128640 675322944 := (covers_join cert160_0 (covers_join cert160_1 (covers_join cert160_2 cert160_3)))

private def prec161_0 : ℕ := 0x3333355553333446433334335533345333335333334334336343343433353454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass161_0 : vtest9 675322944 64 8192 prec161_0=true := by decide +kernel
private theorem cert161_0 : Covers 675322944 676371520 :=
  covers_seven 675322944 64 8192 prec161_0 (by decide) (by decide) pass161_0

private def prec161_1 : ℕ := 0x3444553334343433433333853635343544333343434343343443444343345333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass161_1 : vtest9 676371520 64 8192 prec161_1=true := by decide +kernel
private theorem cert161_1 : Covers 676371520 677420096 :=
  covers_seven 676371520 64 8192 prec161_1 (by decide) (by decide) pass161_1

private def prec161_2 : ℕ := 0x3343534373333343343655343333434343434333343333454434345434343343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass161_2 : vtest9 677420096 64 8192 prec161_2=true := by decide +kernel
private theorem cert161_2 : Covers 677420096 678468672 :=
  covers_seven 677420096 64 8192 prec161_2 (by decide) (by decide) pass161_2

private def prec161_3 : ℕ := 0x4383353444333353343343533333634335344433443545633533333333353354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass161_3 : vtest9 678468672 64 8192 prec161_3=true := by decide +kernel
private theorem cert161_3 : Covers 678468672 679517248 :=
  covers_seven 678468672 64 8192 prec161_3 (by decide) (by decide) pass161_3

private theorem cert161 : Covers 675322944 679517248 := (covers_join cert161_0 (covers_join cert161_1 (covers_join cert161_2 cert161_3)))

private def prec162_0 : ℕ := 0x3335534444344334333335634333535344334446343344443343344345334446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass162_0 : vtest9 679517248 64 8192 prec162_0=true := by decide +kernel
private theorem cert162_0 : Covers 679517248 680565824 :=
  covers_seven 679517248 64 8192 prec162_0 (by decide) (by decide) pass162_0

private def prec162_1 : ℕ := 0x3335334334333433344333333333543334656335343375333345453333445744
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass162_1 : vtest9 680565824 64 8192 prec162_1=true := by decide +kernel
private theorem cert162_1 : Covers 680565824 681614400 :=
  covers_seven 680565824 64 8192 prec162_1 (by decide) (by decide) pass162_1

private def prec162_2 : ℕ := 0x5335354344343546433433333433343333433433334433455444344354533436
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass162_2 : vtest9 681614400 64 8192 prec162_2=true := by decide +kernel
private theorem cert162_2 : Covers 681614400 682662976 :=
  covers_seven 681614400 64 8192 prec162_2 (by decide) (by decide) pass162_2

private def prec162_3 : ℕ := 0x35333453433335a3444633435443433633434634435334333335653553538443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass162_3 : vtest9 682662976 64 8192 prec162_3=true := by decide +kernel
private theorem cert162_3 : Covers 682662976 683711552 :=
  covers_seven 682662976 64 8192 prec162_3 (by decide) (by decide) pass162_3

private theorem cert162 : Covers 679517248 683711552 := (covers_join cert162_0 (covers_join cert162_1 (covers_join cert162_2 cert162_3)))

private def prec163_0 : ℕ := 0x4443333335354333534433333333333533344433353334344435435353344343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass163_0 : vtest9 683711552 64 8192 prec163_0=true := by decide +kernel
private theorem cert163_0 : Covers 683711552 684760128 :=
  covers_seven 683711552 64 8192 prec163_0 (by decide) (by decide) pass163_0

private def prec163_1 : ℕ := 0x3333334454333533454354335344444353336336344534343533474343335333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass163_1 : vtest9 684760128 64 8192 prec163_1=true := by decide +kernel
private theorem cert163_1 : Covers 684760128 685808704 :=
  covers_seven 684760128 64 8192 prec163_1 (by decide) (by decide) pass163_1

private def prec163_2 : ℕ := 0x7333343335333345433334333333343437444334333434335354434344433433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass163_2 : vtest9 685808704 64 8192 prec163_2=true := by decide +kernel
private theorem cert163_2 : Covers 685808704 686857280 :=
  covers_seven 685808704 64 8192 prec163_2 (by decide) (by decide) pass163_2

private def prec163_3 : ℕ := 0x3335343544343433535454433334349543533434333333434444355343343353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass163_3 : vtest9 686857280 64 8192 prec163_3=true := by decide +kernel
private theorem cert163_3 : Covers 686857280 687905856 :=
  covers_seven 686857280 64 8192 prec163_3 (by decide) (by decide) pass163_3

private theorem cert163 : Covers 683711552 687905856 := (covers_join cert163_0 (covers_join cert163_1 (covers_join cert163_2 cert163_3)))

private def prec164_0 : ℕ := 0x3333353534334535343533333334433433334333333345334353343334536433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass164_0 : vtest9 687905856 64 8192 prec164_0=true := by decide +kernel
private theorem cert164_0 : Covers 687905856 688954432 :=
  covers_seven 687905856 64 8192 prec164_0 (by decide) (by decide) pass164_0

private def prec164_1 : ℕ := 0x3433535334365434343445333535444334564343336433433343343433433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass164_1 : vtest9 688954432 64 8192 prec164_1=true := by decide +kernel
private theorem cert164_1 : Covers 688954432 690003008 :=
  covers_seven 688954432 64 8192 prec164_1 (by decide) (by decide) pass164_1

private def prec164_2 : ℕ := 0x5433434634534363433336333343344333333345454343333334434333533433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass164_2 : vtest9 690003008 64 8192 prec164_2=true := by decide +kernel
private theorem cert164_2 : Covers 690003008 691051584 :=
  covers_seven 690003008 64 8192 prec164_2 (by decide) (by decide) pass164_2

private def prec164_3 : ℕ := 0x5434333333644443334433353384333344334643343344334534434436433453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass164_3 : vtest9 691051584 64 8192 prec164_3=true := by decide +kernel
private theorem cert164_3 : Covers 691051584 692100160 :=
  covers_seven 691051584 64 8192 prec164_3 (by decide) (by decide) pass164_3

private theorem cert164 : Covers 687905856 692100160 := (covers_join cert164_0 (covers_join cert164_1 (covers_join cert164_2 cert164_3)))

private def prec165_0 : ℕ := 0x3735343333344343443333553543333365555334434545433334444333445536
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass165_0 : vtest9 692100160 64 8192 prec165_0=true := by decide +kernel
private theorem cert165_0 : Covers 692100160 693148736 :=
  covers_seven 692100160 64 8192 prec165_0 (by decide) (by decide) pass165_0

private def prec165_1 : ℕ := 0x3343444553434433434433444453343334433344433356333343463353343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass165_1 : vtest9 693148736 64 8192 prec165_1=true := by decide +kernel
private theorem cert165_1 : Covers 693148736 694197312 :=
  covers_seven 693148736 64 8192 prec165_1 (by decide) (by decide) pass165_1

private def prec165_2 : ℕ := 0x4543843533534334635333443333546433363343335556334334444534443746
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass165_2 : vtest9 694197312 64 8192 prec165_2=true := by decide +kernel
private theorem cert165_2 : Covers 694197312 695245888 :=
  covers_seven 694197312 64 8192 prec165_2 (by decide) (by decide) pass165_2

private def prec165_3 : ℕ := 0x4433333443434833363554354353453443333434544444435334333344445554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass165_3 : vtest9 695245888 64 8192 prec165_3=true := by decide +kernel
private theorem cert165_3 : Covers 695245888 696294464 :=
  covers_seven 695245888 64 8192 prec165_3 (by decide) (by decide) pass165_3

private theorem cert165 : Covers 692100160 696294464 := (covers_join cert165_0 (covers_join cert165_1 (covers_join cert165_2 cert165_3)))

private def prec166_0 : ℕ := 0x3464463333443345444434393435533344334334343474475335434433433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass166_0 : vtest9 696294464 64 8192 prec166_0=true := by decide +kernel
private theorem cert166_0 : Covers 696294464 697343040 :=
  covers_seven 696294464 64 8192 prec166_0 (by decide) (by decide) pass166_0

private def prec166_1 : ℕ := 0x3333334554343344343543353333433434435534434358334435633453333335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass166_1 : vtest9 697343040 64 8192 prec166_1=true := by decide +kernel
private theorem cert166_1 : Covers 697343040 698391616 :=
  covers_seven 697343040 64 8192 prec166_1 (by decide) (by decide) pass166_1

private def prec166_2 : ℕ := 0x4344644353443443333434334475333344445443333344433334435643433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass166_2 : vtest9 698391616 64 8192 prec166_2=true := by decide +kernel
private theorem cert166_2 : Covers 698391616 699440192 :=
  covers_seven 698391616 64 8192 prec166_2 (by decide) (by decide) pass166_2

private def prec166_3 : ℕ := 0x4533534334334344553334443333344344353343333534466333534334344433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass166_3 : vtest9 699440192 64 8192 prec166_3=true := by decide +kernel
private theorem cert166_3 : Covers 699440192 700488768 :=
  covers_seven 699440192 64 8192 prec166_3 (by decide) (by decide) pass166_3

private theorem cert166 : Covers 696294464 700488768 := (covers_join cert166_0 (covers_join cert166_1 (covers_join cert166_2 cert166_3)))

private def prec167_0 : ℕ := 0x4334444433345343333333334354343436345343333333343434333445333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass167_0 : vtest9 700488768 64 8192 prec167_0=true := by decide +kernel
private theorem cert167_0 : Covers 700488768 701537344 :=
  covers_seven 700488768 64 8192 prec167_0 (by decide) (by decide) pass167_0

private def prec167_1 : ℕ := 0x4343434434333333435536336336333343333534336354334443434334334443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass167_1 : vtest9 701537344 64 8192 prec167_1=true := by decide +kernel
private theorem cert167_1 : Covers 701537344 702585920 :=
  covers_seven 701537344 64 8192 prec167_1 (by decide) (by decide) pass167_1

private def prec167_2 : ℕ := 0x3434634333433333434333343333433433433433633354343553673333434333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass167_2 : vtest9 702585920 64 8192 prec167_2=true := by decide +kernel
private theorem cert167_2 : Covers 702585920 703634496 :=
  covers_seven 702585920 64 8192 prec167_2 (by decide) (by decide) pass167_2

private def prec167_3 : ℕ := 0x3336346537343344333443433545434434534344543334453443534333336343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass167_3 : vtest9 703634496 64 8192 prec167_3=true := by decide +kernel
private theorem cert167_3 : Covers 703634496 704683072 :=
  covers_seven 703634496 64 8192 prec167_3 (by decide) (by decide) pass167_3

private theorem cert167 : Covers 700488768 704683072 := (covers_join cert167_0 (covers_join cert167_1 (covers_join cert167_2 cert167_3)))

private def prec168_0 : ℕ := 0x3543433543443534334344345553364333333334343333344333346553355444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass168_0 : vtest9 704683072 64 8192 prec168_0=true := by decide +kernel
private theorem cert168_0 : Covers 704683072 705731648 :=
  covers_seven 704683072 64 8192 prec168_0 (by decide) (by decide) pass168_0

private def prec168_1 : ℕ := 0x3343455443534333634433434533334336333334445333434643533544533543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass168_1 : vtest9 705731648 64 8192 prec168_1=true := by decide +kernel
private theorem cert168_1 : Covers 705731648 706780224 :=
  covers_seven 705731648 64 8192 prec168_1 (by decide) (by decide) pass168_1

private def prec168_2 : ℕ := 0x4433363533454333333433335334345343343554435333533435333343444433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass168_2 : vtest9 706780224 64 8192 prec168_2=true := by decide +kernel
private theorem cert168_2 : Covers 706780224 707828800 :=
  covers_seven 706780224 64 8192 prec168_2 (by decide) (by decide) pass168_2

private def prec168_3 : ℕ := 0x4333445433365343837435544334343343343434433333433333433344453346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass168_3 : vtest9 707828800 64 8192 prec168_3=true := by decide +kernel
private theorem cert168_3 : Covers 707828800 708877376 :=
  covers_seven 707828800 64 8192 prec168_3 (by decide) (by decide) pass168_3

private theorem cert168 : Covers 704683072 708877376 := (covers_join cert168_0 (covers_join cert168_1 (covers_join cert168_2 cert168_3)))

private def prec169_0 : ℕ := 0x5354344363437433333454343335434333354563334543543333333633334343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass169_0 : vtest9 708877376 64 8192 prec169_0=true := by decide +kernel
private theorem cert169_0 : Covers 708877376 709925952 :=
  covers_seven 708877376 64 8192 prec169_0 (by decide) (by decide) pass169_0

private def prec169_1 : ℕ := 0x4353343344443444344464553334343433443474343445353334335435363336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass169_1 : vtest9 709925952 64 8192 prec169_1=true := by decide +kernel
private theorem cert169_1 : Covers 709925952 710974528 :=
  covers_seven 709925952 64 8192 prec169_1 (by decide) (by decide) pass169_1

private def prec169_2 : ℕ := 0x4335445433543444544333364533444334443436353355346443533454333435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass169_2 : vtest9 710974528 64 8192 prec169_2=true := by decide +kernel
private theorem cert169_2 : Covers 710974528 712023104 :=
  covers_seven 710974528 64 8192 prec169_2 (by decide) (by decide) pass169_2

private def prec169_3 : ℕ := 0x3346344333444434433643444443534343443333445344443333434334455333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass169_3 : vtest9 712023104 64 8192 prec169_3=true := by decide +kernel
private theorem cert169_3 : Covers 712023104 713071680 :=
  covers_seven 712023104 64 8192 prec169_3 (by decide) (by decide) pass169_3

private theorem cert169 : Covers 708877376 713071680 := (covers_join cert169_0 (covers_join cert169_1 (covers_join cert169_2 cert169_3)))

private def prec170_0 : ℕ := 0x5334343344653543345333343453343335554335433434443343333434543355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass170_0 : vtest9 713071680 64 8192 prec170_0=true := by decide +kernel
private theorem cert170_0 : Covers 713071680 714120256 :=
  covers_seven 713071680 64 8192 prec170_0 (by decide) (by decide) pass170_0

private def prec170_1 : ℕ := 0x3453343333334344333435334343353333348333465443444333343346544343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass170_1 : vtest9 714120256 64 8192 prec170_1=true := by decide +kernel
private theorem cert170_1 : Covers 714120256 715168832 :=
  covers_seven 714120256 64 8192 prec170_1 (by decide) (by decide) pass170_1

private def prec170_2 : ℕ := 0x4343333343334355633344444433335343934443333543455353434344435534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass170_2 : vtest9 715168832 64 8192 prec170_2=true := by decide +kernel
private theorem cert170_2 : Covers 715168832 716217408 :=
  covers_seven 715168832 64 8192 prec170_2 (by decide) (by decide) pass170_2

private def prec170_3 : ℕ := 0x3433334553333333433543343433343354443557334434333333357345453363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass170_3 : vtest9 716217408 64 8192 prec170_3=true := by decide +kernel
private theorem cert170_3 : Covers 716217408 717265984 :=
  covers_seven 716217408 64 8192 prec170_3 (by decide) (by decide) pass170_3

private theorem cert170 : Covers 713071680 717265984 := (covers_join cert170_0 (covers_join cert170_1 (covers_join cert170_2 cert170_3)))

private def prec171_0 : ℕ := 0x3335355345353464633453334473453434344533533334435543334354433456
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass171_0 : vtest9 717265984 64 8192 prec171_0=true := by decide +kernel
private theorem cert171_0 : Covers 717265984 718314560 :=
  covers_seven 717265984 64 8192 prec171_0 (by decide) (by decide) pass171_0

private def prec171_1 : ℕ := 0x3333433334343434343334346454433433333354334334344344545334345453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass171_1 : vtest9 718314560 64 8192 prec171_1=true := by decide +kernel
private theorem cert171_1 : Covers 718314560 719363136 :=
  covers_seven 718314560 64 8192 prec171_1 (by decide) (by decide) pass171_1

private def prec171_2 : ℕ := 0x6433354344343354443334533433343343346443354333334334434544335334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass171_2 : vtest9 719363136 64 8192 prec171_2=true := by decide +kernel
private theorem cert171_2 : Covers 719363136 720411712 :=
  covers_seven 719363136 64 8192 prec171_2 (by decide) (by decide) pass171_2

private def prec171_3 : ℕ := 0x3436533343353453636444453333363333333564334336335463433343343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass171_3 : vtest9 720411712 64 8192 prec171_3=true := by decide +kernel
private theorem cert171_3 : Covers 720411712 721460288 :=
  covers_seven 720411712 64 8192 prec171_3 (by decide) (by decide) pass171_3

private theorem cert171 : Covers 717265984 721460288 := (covers_join cert171_0 (covers_join cert171_1 (covers_join cert171_2 cert171_3)))

private def prec172_0 : ℕ := 0x5344343433453333353333345335333343434333443353453333354343534333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass172_0 : vtest9 721460288 64 8192 prec172_0=true := by decide +kernel
private theorem cert172_0 : Covers 721460288 722508864 :=
  covers_seven 721460288 64 8192 prec172_0 (by decide) (by decide) pass172_0

private def prec172_1 : ℕ := 0x3433554534355333344373333573633335364333343333334434343333433433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass172_1 : vtest9 722508864 64 8192 prec172_1=true := by decide +kernel
private theorem cert172_1 : Covers 722508864 723557440 :=
  covers_seven 722508864 64 8192 prec172_1 (by decide) (by decide) pass172_1

private def prec172_2 : ℕ := 0x4434333444353335444333553333433353333444353343344534453453343443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass172_2 : vtest9 723557440 64 8192 prec172_2=true := by decide +kernel
private theorem cert172_2 : Covers 723557440 724606016 :=
  covers_seven 723557440 64 8192 prec172_2 (by decide) (by decide) pass172_2

private def prec172_3 : ℕ := 0x3453333445334335453334335354433434463533434333344634433344335334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass172_3 : vtest9 724606016 64 8192 prec172_3=true := by decide +kernel
private theorem cert172_3 : Covers 724606016 725654592 :=
  covers_seven 724606016 64 8192 prec172_3 (by decide) (by decide) pass172_3

private theorem cert172 : Covers 721460288 725654592 := (covers_join cert172_0 (covers_join cert172_1 (covers_join cert172_2 cert172_3)))

private def prec173_0 : ℕ := 0x3436833343434333344333533353547435633353334333333335443344543335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass173_0 : vtest9 725654592 64 8192 prec173_0=true := by decide +kernel
private theorem cert173_0 : Covers 725654592 726703168 :=
  covers_seven 725654592 64 8192 prec173_0 (by decide) (by decide) pass173_0

private def prec173_1 : ℕ := 0x3344446333344433346344543333433444335333535337334543334334543443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass173_1 : vtest9 726703168 64 8192 prec173_1=true := by decide +kernel
private theorem cert173_1 : Covers 726703168 727751744 :=
  covers_seven 726703168 64 8192 prec173_1 (by decide) (by decide) pass173_1

private def prec173_2 : ℕ := 0x4463333333643434433433343435333453343344334333443434354643366443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass173_2 : vtest9 727751744 64 8192 prec173_2=true := by decide +kernel
private theorem cert173_2 : Covers 727751744 728800320 :=
  covers_seven 727751744 64 8192 prec173_2 (by decide) (by decide) pass173_2

private def prec173_3 : ℕ := 0x3433333433533473334343454438343333336353446445534353534443366563
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass173_3 : vtest9 728800320 64 8192 prec173_3=true := by decide +kernel
private theorem cert173_3 : Covers 728800320 729848896 :=
  covers_seven 728800320 64 8192 prec173_3 (by decide) (by decide) pass173_3

private theorem cert173 : Covers 725654592 729848896 := (covers_join cert173_0 (covers_join cert173_1 (covers_join cert173_2 cert173_3)))

private def prec174_0 : ℕ := 0x4464333343333433444554534446433543643334443334333333443333333353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass174_0 : vtest9 729848896 64 8192 prec174_0=true := by decide +kernel
private theorem cert174_0 : Covers 729848896 730897472 :=
  covers_seven 729848896 64 8192 prec174_0 (by decide) (by decide) pass174_0

private def prec174_1 : ℕ := 0x6333333445533335333433333643364335446334354534333434335335354334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass174_1 : vtest9 730897472 64 8192 prec174_1=true := by decide +kernel
private theorem cert174_1 : Covers 730897472 731946048 :=
  covers_seven 730897472 64 8192 prec174_1 (by decide) (by decide) pass174_1

private def prec174_2 : ℕ := 0x3334335344533543334454444334343564453835436334344433333433354434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass174_2 : vtest9 731946048 64 8192 prec174_2=true := by decide +kernel
private theorem cert174_2 : Covers 731946048 732994624 :=
  covers_seven 731946048 64 8192 prec174_2 (by decide) (by decide) pass174_2

private def prec174_3 : ℕ := 0x3333344333433433354533333437443445343734354345553333453333446434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass174_3 : vtest9 732994624 64 8192 prec174_3=true := by decide +kernel
private theorem cert174_3 : Covers 732994624 734043200 :=
  covers_seven 732994624 64 8192 prec174_3 (by decide) (by decide) pass174_3

private theorem cert174 : Covers 729848896 734043200 := (covers_join cert174_0 (covers_join cert174_1 (covers_join cert174_2 cert174_3)))

private def prec175_0 : ℕ := 0x6333343333463343343553363433333433433343344333433554534633654334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass175_0 : vtest9 734043200 64 8192 prec175_0=true := by decide +kernel
private theorem cert175_0 : Covers 734043200 735091776 :=
  covers_seven 734043200 64 8192 prec175_0 (by decide) (by decide) pass175_0

private def prec175_1 : ℕ := 0x3433334343334344354355334333433456343465444453345333453344355344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass175_1 : vtest9 735091776 64 8192 prec175_1=true := by decide +kernel
private theorem cert175_1 : Covers 735091776 736140352 :=
  covers_seven 735091776 64 8192 prec175_1 (by decide) (by decide) pass175_1

private def prec175_2 : ℕ := 0x3333344833343333554344443343344335343345533435355333633543344353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass175_2 : vtest9 736140352 64 8192 prec175_2=true := by decide +kernel
private theorem cert175_2 : Covers 736140352 737188928 :=
  covers_seven 736140352 64 8192 prec175_2 (by decide) (by decide) pass175_2

private def prec175_3 : ℕ := 0x4343534454343345333333634343555433435347443344343443343533334434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass175_3 : vtest9 737188928 64 8192 prec175_3=true := by decide +kernel
private theorem cert175_3 : Covers 737188928 738237504 :=
  covers_seven 737188928 64 8192 prec175_3 (by decide) (by decide) pass175_3

private theorem cert175 : Covers 734043200 738237504 := (covers_join cert175_0 (covers_join cert175_1 (covers_join cert175_2 cert175_3)))

private def prec176_0 : ℕ := 0x4444433333334366337334433433335336373434543444354453363533544544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass176_0 : vtest9 738237504 64 8192 prec176_0=true := by decide +kernel
private theorem cert176_0 : Covers 738237504 739286080 :=
  covers_seven 738237504 64 8192 prec176_0 (by decide) (by decide) pass176_0

private def prec176_1 : ℕ := 0x3353433334333333433434445434333343333343334333333334333434333534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass176_1 : vtest9 739286080 64 8192 prec176_1=true := by decide +kernel
private theorem cert176_1 : Covers 739286080 740334656 :=
  covers_seven 739286080 64 8192 prec176_1 (by decide) (by decide) pass176_1

private def prec176_2 : ℕ := 0x4334435333333634333363437334363537535443333454335333333744364354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass176_2 : vtest9 740334656 64 8192 prec176_2=true := by decide +kernel
private theorem cert176_2 : Covers 740334656 741383232 :=
  covers_seven 740334656 64 8192 prec176_2 (by decide) (by decide) pass176_2

private def prec176_3 : ℕ := 0x3443335434335334453645334545633366333433345333333433333333344434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass176_3 : vtest9 741383232 64 8192 prec176_3=true := by decide +kernel
private theorem cert176_3 : Covers 741383232 742431808 :=
  covers_seven 741383232 64 8192 prec176_3 (by decide) (by decide) pass176_3

private theorem cert176 : Covers 738237504 742431808 := (covers_join cert176_0 (covers_join cert176_1 (covers_join cert176_2 cert176_3)))

private def prec177_0 : ℕ := 0x3353335734333535333343443445543444333435354334335344434333334334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass177_0 : vtest9 742431808 64 8192 prec177_0=true := by decide +kernel
private theorem cert177_0 : Covers 742431808 743480384 :=
  covers_seven 742431808 64 8192 prec177_0 (by decide) (by decide) pass177_0

private def prec177_1 : ℕ := 0x3335343343533433554445333363633533333755333533433334333433343344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass177_1 : vtest9 743480384 64 8192 prec177_1=true := by decide +kernel
private theorem cert177_1 : Covers 743480384 744528960 :=
  covers_seven 743480384 64 8192 prec177_1 (by decide) (by decide) pass177_1

private def prec177_2 : ℕ := 0x3333535344433333344333343333563633434433334364443333344336435333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass177_2 : vtest9 744528960 64 8192 prec177_2=true := by decide +kernel
private theorem cert177_2 : Covers 744528960 745577536 :=
  covers_seven 744528960 64 8192 prec177_2 (by decide) (by decide) pass177_2

private def prec177_3 : ℕ := 0x5346333433453433553354643433444333435533334433354443364434474333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass177_3 : vtest9 745577536 64 8192 prec177_3=true := by decide +kernel
private theorem cert177_3 : Covers 745577536 746626112 :=
  covers_seven 745577536 64 8192 prec177_3 (by decide) (by decide) pass177_3

private theorem cert177 : Covers 742431808 746626112 := (covers_join cert177_0 (covers_join cert177_1 (covers_join cert177_2 cert177_3)))

private def prec178_0 : ℕ := 0x6543333343453444353333334434333535434354333434443333543443344444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass178_0 : vtest9 746626112 64 8192 prec178_0=true := by decide +kernel
private theorem cert178_0 : Covers 746626112 747674688 :=
  covers_seven 746626112 64 8192 prec178_0 (by decide) (by decide) pass178_0

private def prec178_1 : ℕ := 0x4333434333333333335433745434343443533443354334443333333333343434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass178_1 : vtest9 747674688 64 8192 prec178_1=true := by decide +kernel
private theorem cert178_1 : Covers 747674688 748723264 :=
  covers_seven 747674688 64 8192 prec178_1 (by decide) (by decide) pass178_1

private def prec178_2 : ℕ := 0x3543453333343333343433443433544354444343433353534343443433435447
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass178_2 : vtest9 748723264 64 8192 prec178_2=true := by decide +kernel
private theorem cert178_2 : Covers 748723264 749771840 :=
  covers_seven 748723264 64 8192 prec178_2 (by decide) (by decide) pass178_2

private def prec178_3 : ℕ := 0x4334434433453335333336a33443533453633333354444355633534344433434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass178_3 : vtest9 749771840 64 8192 prec178_3=true := by decide +kernel
private theorem cert178_3 : Covers 749771840 750820416 :=
  covers_seven 749771840 64 8192 prec178_3 (by decide) (by decide) pass178_3

private theorem cert178 : Covers 746626112 750820416 := (covers_join cert178_0 (covers_join cert178_1 (covers_join cert178_2 cert178_3)))

private def prec179_0 : ℕ := 0x6635343335534544433435434533474435444345335453344344345844434435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass179_0 : vtest9 750820416 64 8192 prec179_0=true := by decide +kernel
private theorem cert179_0 : Covers 750820416 751868992 :=
  covers_seven 750820416 64 8192 prec179_0 (by decide) (by decide) pass179_0

private def prec179_1 : ℕ := 0x3453333333535454343543353333343444433434535353363545333335363445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass179_1 : vtest9 751868992 64 8192 prec179_1=true := by decide +kernel
private theorem cert179_1 : Covers 751868992 752917568 :=
  covers_seven 751868992 64 8192 prec179_1 (by decide) (by decide) pass179_1

private def prec179_2 : ℕ := 0x3534335335355344446343435443334334563344434344334444334353544455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass179_2 : vtest9 752917568 64 8192 prec179_2=true := by decide +kernel
private theorem cert179_2 : Covers 752917568 753966144 :=
  covers_seven 752917568 64 8192 prec179_2 (by decide) (by decide) pass179_2

private def prec179_3 : ℕ := 0x4633443547355635343433334433555553333333543344344335553333533343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass179_3 : vtest9 753966144 64 8192 prec179_3=true := by decide +kernel
private theorem cert179_3 : Covers 753966144 755014720 :=
  covers_seven 753966144 64 8192 prec179_3 (by decide) (by decide) pass179_3

private theorem cert179 : Covers 750820416 755014720 := (covers_join cert179_0 (covers_join cert179_1 (covers_join cert179_2 cert179_3)))

private def prec180_0 : ℕ := 0x4333343435345353335536445533444335536335336344533433343434354333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass180_0 : vtest9 755014720 64 8192 prec180_0=true := by decide +kernel
private theorem cert180_0 : Covers 755014720 756063296 :=
  covers_seven 755014720 64 8192 prec180_0 (by decide) (by decide) pass180_0

private def prec180_1 : ℕ := 0x4453334333343445454333633334334333353444335533433333346334533443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass180_1 : vtest9 756063296 64 8192 prec180_1=true := by decide +kernel
private theorem cert180_1 : Covers 756063296 757111872 :=
  covers_seven 756063296 64 8192 prec180_1 (by decide) (by decide) pass180_1

private def prec180_2 : ℕ := 0x5433333434343453353334334335434455433334433355445354537333453335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass180_2 : vtest9 757111872 64 8192 prec180_2=true := by decide +kernel
private theorem cert180_2 : Covers 757111872 758160448 :=
  covers_seven 757111872 64 8192 prec180_2 (by decide) (by decide) pass180_2

private def prec180_3 : ℕ := 0x4435334336564434433344333443444343334643333533333546363333353333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass180_3 : vtest9 758160448 64 8192 prec180_3=true := by decide +kernel
private theorem cert180_3 : Covers 758160448 759209024 :=
  covers_seven 758160448 64 8192 prec180_3 (by decide) (by decide) pass180_3

private theorem cert180 : Covers 755014720 759209024 := (covers_join cert180_0 (covers_join cert180_1 (covers_join cert180_2 cert180_3)))

private def prec181_0 : ℕ := 0x3333545353453443353453344435434334335354454333476533344433436333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass181_0 : vtest9 759209024 64 8192 prec181_0=true := by decide +kernel
private theorem cert181_0 : Covers 759209024 760257600 :=
  covers_seven 759209024 64 8192 prec181_0 (by decide) (by decide) pass181_0

private def prec181_1 : ℕ := 0x3533364435533333336634468344345443344333536333554433333463435333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass181_1 : vtest9 760257600 64 8192 prec181_1=true := by decide +kernel
private theorem cert181_1 : Covers 760257600 761306176 :=
  covers_seven 760257600 64 8192 prec181_1 (by decide) (by decide) pass181_1

private def prec181_2 : ℕ := 0x5354633543344345445344435354654433444344543443454334443334443343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass181_2 : vtest9 761306176 64 8192 prec181_2=true := by decide +kernel
private theorem cert181_2 : Covers 761306176 762354752 :=
  covers_seven 761306176 64 8192 prec181_2 (by decide) (by decide) pass181_2

private def prec181_3 : ℕ := 0x5634334343443334334444434363334574533443333365354444433363334435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass181_3 : vtest9 762354752 64 8192 prec181_3=true := by decide +kernel
private theorem cert181_3 : Covers 762354752 763403328 :=
  covers_seven 762354752 64 8192 prec181_3 (by decide) (by decide) pass181_3

private theorem cert181 : Covers 759209024 763403328 := (covers_join cert181_0 (covers_join cert181_1 (covers_join cert181_2 cert181_3)))

private def prec182_0 : ℕ := 0x7435345333853333433543355433335433333333333433353343353433545533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass182_0 : vtest9 763403328 64 8192 prec182_0=true := by decide +kernel
private theorem cert182_0 : Covers 763403328 764451904 :=
  covers_seven 763403328 64 8192 prec182_0 (by decide) (by decide) pass182_0

private def prec182_1 : ℕ := 0x4443443435343434335334344433344453445343444344534433334343633333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass182_1 : vtest9 764451904 64 8192 prec182_1=true := by decide +kernel
private theorem cert182_1 : Covers 764451904 765500480 :=
  covers_seven 764451904 64 8192 prec182_1 (by decide) (by decide) pass182_1

private def prec182_2 : ℕ := 0x5333433333443435443334444335334334553343336534453333446346354343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass182_2 : vtest9 765500480 64 8192 prec182_2=true := by decide +kernel
private theorem cert182_2 : Covers 765500480 766549056 :=
  covers_seven 765500480 64 8192 prec182_2 (by decide) (by decide) pass182_2

private def prec182_3 : ℕ := 0x3334533644343444333644353433373333344333443347333633363333343553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass182_3 : vtest9 766549056 64 8192 prec182_3=true := by decide +kernel
private theorem cert182_3 : Covers 766549056 767597632 :=
  covers_seven 766549056 64 8192 prec182_3 (by decide) (by decide) pass182_3

private theorem cert182 : Covers 763403328 767597632 := (covers_join cert182_0 (covers_join cert182_1 (covers_join cert182_2 cert182_3)))

private def prec183_0 : ℕ := 0x5343453434334433335454333433443434333356343445533433443334433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass183_0 : vtest9 767597632 64 8192 prec183_0=true := by decide +kernel
private theorem cert183_0 : Covers 767597632 768646208 :=
  covers_seven 767597632 64 8192 prec183_0 (by decide) (by decide) pass183_0

private def prec183_1 : ℕ := 0x3344374434436543443434433333634334433443333434343333333333545333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass183_1 : vtest9 768646208 64 8192 prec183_1=true := by decide +kernel
private theorem cert183_1 : Covers 768646208 769694784 :=
  covers_seven 768646208 64 8192 prec183_1 (by decide) (by decide) pass183_1

private def prec183_2 : ℕ := 0x3343333343333335465433333634335334333443354434433353347434333453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass183_2 : vtest9 769694784 64 8192 prec183_2=true := by decide +kernel
private theorem cert183_2 : Covers 769694784 770743360 :=
  covers_seven 769694784 64 8192 prec183_2 (by decide) (by decide) pass183_2

private def prec183_3 : ℕ := 0x4744534333334433333343533536533343333454333333333543364356333353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass183_3 : vtest9 770743360 64 8192 prec183_3=true := by decide +kernel
private theorem cert183_3 : Covers 770743360 771791936 :=
  covers_seven 770743360 64 8192 prec183_3 (by decide) (by decide) pass183_3

private theorem cert183 : Covers 767597632 771791936 := (covers_join cert183_0 (covers_join cert183_1 (covers_join cert183_2 cert183_3)))

private def prec184_0 : ℕ := 0x3333334344435343544336533333455343343444454436334444343333336343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass184_0 : vtest9 771791936 64 8192 prec184_0=true := by decide +kernel
private theorem cert184_0 : Covers 771791936 772840512 :=
  covers_seven 771791936 64 8192 prec184_0 (by decide) (by decide) pass184_0

private def prec184_1 : ℕ := 0x3353433473345354453353436544453433333343434335434334333634543453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass184_1 : vtest9 772840512 64 8192 prec184_1=true := by decide +kernel
private theorem cert184_1 : Covers 772840512 773889088 :=
  covers_seven 772840512 64 8192 prec184_1 (by decide) (by decide) pass184_1

private def prec184_2 : ℕ := 0x3433733334333543345453734475333443343435443434433343333334433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass184_2 : vtest9 773889088 64 8192 prec184_2=true := by decide +kernel
private theorem cert184_2 : Covers 773889088 774937664 :=
  covers_seven 773889088 64 8192 prec184_2 (by decide) (by decide) pass184_2

private def prec184_3 : ℕ := 0x3643433345453334443543343333453333333454433334463573444344333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass184_3 : vtest9 774937664 64 8192 prec184_3=true := by decide +kernel
private theorem cert184_3 : Covers 774937664 775986240 :=
  covers_seven 774937664 64 8192 prec184_3 (by decide) (by decide) pass184_3

private theorem cert184 : Covers 771791936 775986240 := (covers_join cert184_0 (covers_join cert184_1 (covers_join cert184_2 cert184_3)))

private def prec185_0 : ℕ := 0x3433553445373443534333455363534333344443533443553343343635433433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass185_0 : vtest9 775986240 64 8192 prec185_0=true := by decide +kernel
private theorem cert185_0 : Covers 775986240 777034816 :=
  covers_seven 775986240 64 8192 prec185_0 (by decide) (by decide) pass185_0

private def prec185_1 : ℕ := 0x3633443453343334433337435843433333363563333443433334333333374334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass185_1 : vtest9 777034816 64 8192 prec185_1=true := by decide +kernel
private theorem cert185_1 : Covers 777034816 778083392 :=
  covers_seven 777034816 64 8192 prec185_1 (by decide) (by decide) pass185_1

private def prec185_2 : ℕ := 0x3434343433333643343544344433336334353643333343545333446533433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass185_2 : vtest9 778083392 64 8192 prec185_2=true := by decide +kernel
private theorem cert185_2 : Covers 778083392 779131968 :=
  covers_seven 778083392 64 8192 prec185_2 (by decide) (by decide) pass185_2

private def prec185_3 : ℕ := 0x6335445333355433444474433443355336353353544453453345344445334433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass185_3 : vtest9 779131968 64 8192 prec185_3=true := by decide +kernel
private theorem cert185_3 : Covers 779131968 780180544 :=
  covers_seven 779131968 64 8192 prec185_3 (by decide) (by decide) pass185_3

private theorem cert185 : Covers 775986240 780180544 := (covers_join cert185_0 (covers_join cert185_1 (covers_join cert185_2 cert185_3)))

private def prec186_0 : ℕ := 0x5434633444434533445433433344333434434475434334343355343434433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass186_0 : vtest9 780180544 64 8192 prec186_0=true := by decide +kernel
private theorem cert186_0 : Covers 780180544 781229120 :=
  covers_seven 780180544 64 8192 prec186_0 (by decide) (by decide) pass186_0

private def prec186_1 : ℕ := 0x5434434337334434433443333354434643333553333334443343333333443354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass186_1 : vtest9 781229120 64 8192 prec186_1=true := by decide +kernel
private theorem cert186_1 : Covers 781229120 782277696 :=
  covers_seven 781229120 64 8192 prec186_1 (by decide) (by decide) pass186_1

private def prec186_2 : ℕ := 0x3335373534344443354444354433343434443433544343333534554434436333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass186_2 : vtest9 782277696 64 8192 prec186_2=true := by decide +kernel
private theorem cert186_2 : Covers 782277696 783326272 :=
  covers_seven 782277696 64 8192 prec186_2 (by decide) (by decide) pass186_2

private def prec186_3 : ℕ := 0x3333334437444336534546333334554344464433353533433344343343345433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass186_3 : vtest9 783326272 64 8192 prec186_3=true := by decide +kernel
private theorem cert186_3 : Covers 783326272 784374848 :=
  covers_seven 783326272 64 8192 prec186_3 (by decide) (by decide) pass186_3

private theorem cert186 : Covers 780180544 784374848 := (covers_join cert186_0 (covers_join cert186_1 (covers_join cert186_2 cert186_3)))

private def prec187_0 : ℕ := 0x5433453635443333354333434433335334344334335333444434355533334433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass187_0 : vtest9 784374848 64 8192 prec187_0=true := by decide +kernel
private theorem cert187_0 : Covers 784374848 785423424 :=
  covers_seven 784374848 64 8192 prec187_0 (by decide) (by decide) pass187_0

private def prec187_1 : ℕ := 0x4343464435633433343334344433444543444343356356344a43434443544534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass187_1 : vtest9 785423424 64 8192 prec187_1=true := by decide +kernel
private theorem cert187_1 : Covers 785423424 786472000 :=
  covers_seven 785423424 64 8192 prec187_1 (by decide) (by decide) pass187_1

private def prec187_2 : ℕ := 0x3536433434334463333633333344334333533333433545333433343433333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass187_2 : vtest9 786472000 64 8192 prec187_2=true := by decide +kernel
private theorem cert187_2 : Covers 786472000 787520576 :=
  covers_seven 786472000 64 8192 prec187_2 (by decide) (by decide) pass187_2

private def prec187_3 : ℕ := 0x3343334334335343433333434343534345657354335433334333443534334434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass187_3 : vtest9 787520576 64 8192 prec187_3=true := by decide +kernel
private theorem cert187_3 : Covers 787520576 788569152 :=
  covers_seven 787520576 64 8192 prec187_3 (by decide) (by decide) pass187_3

private theorem cert187 : Covers 784374848 788569152 := (covers_join cert187_0 (covers_join cert187_1 (covers_join cert187_2 cert187_3)))

private def prec188_0 : ℕ := 0x3345443433344344433435365446333333433534334334343353433643773344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass188_0 : vtest9 788569152 64 8192 prec188_0=true := by decide +kernel
private theorem cert188_0 : Covers 788569152 789617728 :=
  covers_seven 788569152 64 8192 prec188_0 (by decide) (by decide) pass188_0

private def prec188_1 : ℕ := 0x3353434434333335333433333434334335533545333333333353465443434554
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass188_1 : vtest9 789617728 64 8192 prec188_1=true := by decide +kernel
private theorem cert188_1 : Covers 789617728 790666304 :=
  covers_seven 789617728 64 8192 prec188_1 (by decide) (by decide) pass188_1

private def prec188_2 : ℕ := 0x4343333344344343334343353433435444364443633345394333453346437433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass188_2 : vtest9 790666304 64 8192 prec188_2=true := by decide +kernel
private theorem cert188_2 : Covers 790666304 791714880 :=
  covers_seven 790666304 64 8192 prec188_2 (by decide) (by decide) pass188_2

private def prec188_3 : ℕ := 0x3444443334543433334644344374463434433433454434443535333464345434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass188_3 : vtest9 791714880 64 8192 prec188_3=true := by decide +kernel
private theorem cert188_3 : Covers 791714880 792763456 :=
  covers_seven 791714880 64 8192 prec188_3 (by decide) (by decide) pass188_3

private theorem cert188 : Covers 788569152 792763456 := (covers_join cert188_0 (covers_join cert188_1 (covers_join cert188_2 cert188_3)))

private def prec189_0 : ℕ := 0x3634444443333344433434434463333333343343533443443335333334343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass189_0 : vtest9 792763456 64 8192 prec189_0=true := by decide +kernel
private theorem cert189_0 : Covers 792763456 793812032 :=
  covers_seven 792763456 64 8192 prec189_0 (by decide) (by decide) pass189_0

private def prec189_1 : ℕ := 0x3443334554443346333334333433434335336433343353434435443433533353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass189_1 : vtest9 793812032 64 8192 prec189_1=true := by decide +kernel
private theorem cert189_1 : Covers 793812032 794860608 :=
  covers_seven 793812032 64 8192 prec189_1 (by decide) (by decide) pass189_1

private def prec189_2 : ℕ := 0x4553433333444594356354436534434534333334355633633374345433333374
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass189_2 : vtest9 794860608 64 8192 prec189_2=true := by decide +kernel
private theorem cert189_2 : Covers 794860608 795909184 :=
  covers_seven 794860608 64 8192 prec189_2 (by decide) (by decide) pass189_2

private def prec189_3 : ℕ := 0x4454454334353435354533363455334543433453464533463345333433333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass189_3 : vtest9 795909184 64 8192 prec189_3=true := by decide +kernel
private theorem cert189_3 : Covers 795909184 796957760 :=
  covers_seven 795909184 64 8192 prec189_3 (by decide) (by decide) pass189_3

private theorem cert189 : Covers 792763456 796957760 := (covers_join cert189_0 (covers_join cert189_1 (covers_join cert189_2 cert189_3)))

private def prec190_0 : ℕ := 0x3455473433334334334435343334443344444344333335633334333538345343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass190_0 : vtest9 796957760 64 8192 prec190_0=true := by decide +kernel
private theorem cert190_0 : Covers 796957760 798006336 :=
  covers_seven 796957760 64 8192 prec190_0 (by decide) (by decide) pass190_0

private def prec190_1 : ℕ := 0x4353343733335343553453343333553443343343335463333443343334544334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass190_1 : vtest9 798006336 64 8192 prec190_1=true := by decide +kernel
private theorem cert190_1 : Covers 798006336 799054912 :=
  covers_seven 798006336 64 8192 prec190_1 (by decide) (by decide) pass190_1

private def prec190_2 : ℕ := 0x3353344343355533454443336343554364434334333464355443433633433353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass190_2 : vtest9 799054912 64 8192 prec190_2=true := by decide +kernel
private theorem cert190_2 : Covers 799054912 800103488 :=
  covers_seven 799054912 64 8192 prec190_2 (by decide) (by decide) pass190_2

private def prec190_3 : ℕ := 0x3445333344363333333435444633344634355344333433333333345433343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass190_3 : vtest9 800103488 64 8192 prec190_3=true := by decide +kernel
private theorem cert190_3 : Covers 800103488 801152064 :=
  covers_seven 800103488 64 8192 prec190_3 (by decide) (by decide) pass190_3

private theorem cert190 : Covers 796957760 801152064 := (covers_join cert190_0 (covers_join cert190_1 (covers_join cert190_2 cert190_3)))

private def prec191_0 : ℕ := 0x4454335434433435434534446453443353453333354363543353353345334335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass191_0 : vtest9 801152064 64 8192 prec191_0=true := by decide +kernel
private theorem cert191_0 : Covers 801152064 802200640 :=
  covers_seven 801152064 64 8192 prec191_0 (by decide) (by decide) pass191_0

private def prec191_1 : ℕ := 0x3333643443543533334533343554434344634334434433433544354536343644
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass191_1 : vtest9 802200640 64 8192 prec191_1=true := by decide +kernel
private theorem cert191_1 : Covers 802200640 803249216 :=
  covers_seven 802200640 64 8192 prec191_1 (by decide) (by decide) pass191_1

private def prec191_2 : ℕ := 0x5354635446443334533436545433333334334333344343344445464343445333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass191_2 : vtest9 803249216 64 8192 prec191_2=true := by decide +kernel
private theorem cert191_2 : Covers 803249216 804297792 :=
  covers_seven 803249216 64 8192 prec191_2 (by decide) (by decide) pass191_2

private def prec191_3 : ℕ := 0x45334a4333533333333333433343363533645334333344343363333333445434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass191_3 : vtest9 804297792 64 8192 prec191_3=true := by decide +kernel
private theorem cert191_3 : Covers 804297792 805346368 :=
  covers_seven 804297792 64 8192 prec191_3 (by decide) (by decide) pass191_3

private theorem cert191 : Covers 801152064 805346368 := (covers_join cert191_0 (covers_join cert191_1 (covers_join cert191_2 cert191_3)))

private def prec192_0 : ℕ := 0x4533343544434344334433343333433334343354543434343333634333454343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass192_0 : vtest9 805346368 64 8192 prec192_0=true := by decide +kernel
private theorem cert192_0 : Covers 805346368 806394944 :=
  covers_seven 805346368 64 8192 prec192_0 (by decide) (by decide) pass192_0

private def prec192_1 : ℕ := 0x3444533344445433433535535333334433343545344444534343333434333553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass192_1 : vtest9 806394944 64 8192 prec192_1=true := by decide +kernel
private theorem cert192_1 : Covers 806394944 807443520 :=
  covers_seven 806394944 64 8192 prec192_1 (by decide) (by decide) pass192_1

private def prec192_2 : ℕ := 0x4344433535335345433434345334344343433433443343434383344444433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass192_2 : vtest9 807443520 64 8192 prec192_2=true := by decide +kernel
private theorem cert192_2 : Covers 807443520 808492096 :=
  covers_seven 807443520 64 8192 prec192_2 (by decide) (by decide) pass192_2

private def prec192_3 : ℕ := 0x3333434554454443363344333433335346333334345533643334357455464433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass192_3 : vtest9 808492096 64 8192 prec192_3=true := by decide +kernel
private theorem cert192_3 : Covers 808492096 809540672 :=
  covers_seven 808492096 64 8192 prec192_3 (by decide) (by decide) pass192_3

private theorem cert192 : Covers 805346368 809540672 := (covers_join cert192_0 (covers_join cert192_1 (covers_join cert192_2 cert192_3)))

private def prec193_0 : ℕ := 0x4538363454336383433435434373534346333333334433333436344433344433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass193_0 : vtest9 809540672 64 8192 prec193_0=true := by decide +kernel
private theorem cert193_0 : Covers 809540672 810589248 :=
  covers_seven 809540672 64 8192 prec193_0 (by decide) (by decide) pass193_0

private def prec193_1 : ℕ := 0x3335443333644343334344573543433344743545344433453534353633535433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass193_1 : vtest9 810589248 64 8192 prec193_1=true := by decide +kernel
private theorem cert193_1 : Covers 810589248 811637824 :=
  covers_seven 810589248 64 8192 prec193_1 (by decide) (by decide) pass193_1

private def prec193_2 : ℕ := 0x3344373353344533353343433333333344344335353533434733454544353333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass193_2 : vtest9 811637824 64 8192 prec193_2=true := by decide +kernel
private theorem cert193_2 : Covers 811637824 812686400 :=
  covers_seven 811637824 64 8192 prec193_2 (by decide) (by decide) pass193_2

private def prec193_3 : ℕ := 0x4333453334443434353343354433533443434333345335333433343334533433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass193_3 : vtest9 812686400 64 8192 prec193_3=true := by decide +kernel
private theorem cert193_3 : Covers 812686400 813734976 :=
  covers_seven 812686400 64 8192 prec193_3 (by decide) (by decide) pass193_3

private theorem cert193 : Covers 809540672 813734976 := (covers_join cert193_0 (covers_join cert193_1 (covers_join cert193_2 cert193_3)))

private def prec194_0 : ℕ := 0x6553343635665333433444364543333434343633553343433433354435433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass194_0 : vtest9 813734976 64 8192 prec194_0=true := by decide +kernel
private theorem cert194_0 : Covers 813734976 814783552 :=
  covers_seven 813734976 64 8192 prec194_0 (by decide) (by decide) pass194_0

private def prec194_1 : ℕ := 0x4444534353643343434544444343334343344443435433334434334343335343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass194_1 : vtest9 814783552 64 8192 prec194_1=true := by decide +kernel
private theorem cert194_1 : Covers 814783552 815832128 :=
  covers_seven 814783552 64 8192 prec194_1 (by decide) (by decide) pass194_1

private def prec194_2 : ℕ := 0x4434334334343545343843434344433534333353433453333446333533333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass194_2 : vtest9 815832128 64 8192 prec194_2=true := by decide +kernel
private theorem cert194_2 : Covers 815832128 816880704 :=
  covers_seven 815832128 64 8192 prec194_2 (by decide) (by decide) pass194_2

private def prec194_3 : ℕ := 0x5333563334344446333434354533445334333453343433433433544444563353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass194_3 : vtest9 816880704 64 8192 prec194_3=true := by decide +kernel
private theorem cert194_3 : Covers 816880704 817929280 :=
  covers_seven 816880704 64 8192 prec194_3 (by decide) (by decide) pass194_3

private theorem cert194 : Covers 813734976 817929280 := (covers_join cert194_0 (covers_join cert194_1 (covers_join cert194_2 cert194_3)))

private def prec195_0 : ℕ := 0x5634333343544433333554534333333354443344434333443334333333333443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass195_0 : vtest9 817929280 64 8192 prec195_0=true := by decide +kernel
private theorem cert195_0 : Covers 817929280 818977856 :=
  covers_seven 817929280 64 8192 prec195_0 (by decide) (by decide) pass195_0

private def prec195_1 : ℕ := 0x3753463343333333344433343334333354533343334365333433434433543434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass195_1 : vtest9 818977856 64 8192 prec195_1=true := by decide +kernel
private theorem cert195_1 : Covers 818977856 820026432 :=
  covers_seven 818977856 64 8192 prec195_1 (by decide) (by decide) pass195_1

private def prec195_2 : ℕ := 0x5333443463433344343436345454434453636435343344344333364434434433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass195_2 : vtest9 820026432 64 8192 prec195_2=true := by decide +kernel
private theorem cert195_2 : Covers 820026432 821075008 :=
  covers_seven 820026432 64 8192 prec195_2 (by decide) (by decide) pass195_2

private def prec195_3 : ℕ := 0x4334433445684435353533335443333435333443543353543343344434453333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass195_3 : vtest9 821075008 64 8192 prec195_3=true := by decide +kernel
private theorem cert195_3 : Covers 821075008 822123584 :=
  covers_seven 821075008 64 8192 prec195_3 (by decide) (by decide) pass195_3

private theorem cert195 : Covers 817929280 822123584 := (covers_join cert195_0 (covers_join cert195_1 (covers_join cert195_2 cert195_3)))

private def prec196_0 : ℕ := 0x3433443553334333343345333343443354433343344344335333433334334334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass196_0 : vtest9 822123584 64 8192 prec196_0=true := by decide +kernel
private theorem cert196_0 : Covers 822123584 823172160 :=
  covers_seven 822123584 64 8192 prec196_0 (by decide) (by decide) pass196_0

private def prec196_1 : ℕ := 0x5444344334343374633433335334334343344333334433433334444555454433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass196_1 : vtest9 823172160 64 8192 prec196_1=true := by decide +kernel
private theorem cert196_1 : Covers 823172160 824220736 :=
  covers_seven 823172160 64 8192 prec196_1 (by decide) (by decide) pass196_1

private def prec196_2 : ℕ := 0x3343436334333433333333343334433343363333433334334345443353353433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass196_2 : vtest9 824220736 64 8192 prec196_2=true := by decide +kernel
private theorem cert196_2 : Covers 824220736 825269312 :=
  covers_seven 824220736 64 8192 prec196_2 (by decide) (by decide) pass196_2

private def prec196_3 : ℕ := 0x4444454334543445443343334533583344334343334443336433433344343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass196_3 : vtest9 825269312 64 8192 prec196_3=true := by decide +kernel
private theorem cert196_3 : Covers 825269312 826317888 :=
  covers_seven 825269312 64 8192 prec196_3 (by decide) (by decide) pass196_3

private theorem cert196 : Covers 822123584 826317888 := (covers_join cert196_0 (covers_join cert196_1 (covers_join cert196_2 cert196_3)))

private def prec197_0 : ℕ := 0x3333763533634445344433343334333437333443336433356435343843435335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass197_0 : vtest9 826317888 64 8192 prec197_0=true := by decide +kernel
private theorem cert197_0 : Covers 826317888 827366464 :=
  covers_seven 826317888 64 8192 prec197_0 (by decide) (by decide) pass197_0

private def prec197_1 : ℕ := 0x9345364363646335433443343434433434554443334434433333348334333533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass197_1 : vtest9 827366464 64 8192 prec197_1=true := by decide +kernel
private theorem cert197_1 : Covers 827366464 828415040 :=
  covers_seven 827366464 64 8192 prec197_1 (by decide) (by decide) pass197_1

private def prec197_2 : ℕ := 0x4343344634343444334334444544333443454435333454333333333333346334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass197_2 : vtest9 828415040 64 8192 prec197_2=true := by decide +kernel
private theorem cert197_2 : Covers 828415040 829463616 :=
  covers_seven 828415040 64 8192 prec197_2 (by decide) (by decide) pass197_2

private def prec197_3 : ℕ := 0x3443335333343473354345333343333453633333433353433435354334435445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass197_3 : vtest9 829463616 64 8192 prec197_3=true := by decide +kernel
private theorem cert197_3 : Covers 829463616 830512192 :=
  covers_seven 829463616 64 8192 prec197_3 (by decide) (by decide) pass197_3

private theorem cert197 : Covers 826317888 830512192 := (covers_join cert197_0 (covers_join cert197_1 (covers_join cert197_2 cert197_3)))

private def prec198_0 : ℕ := 0x5344433534345435434433455453444434533433334633333543433543454343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass198_0 : vtest9 830512192 64 8192 prec198_0=true := by decide +kernel
private theorem cert198_0 : Covers 830512192 831560768 :=
  covers_seven 830512192 64 8192 prec198_0 (by decide) (by decide) pass198_0

private def prec198_1 : ℕ := 0x3333433334434353444333343856344474333353343343335334345334344434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass198_1 : vtest9 831560768 64 8192 prec198_1=true := by decide +kernel
private theorem cert198_1 : Covers 831560768 832609344 :=
  covers_seven 831560768 64 8192 prec198_1 (by decide) (by decide) pass198_1

private def prec198_2 : ℕ := 0x3444535353344334333333343343356433354333643444433353435343433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass198_2 : vtest9 832609344 64 8192 prec198_2=true := by decide +kernel
private theorem cert198_2 : Covers 832609344 833657920 :=
  covers_seven 832609344 64 8192 prec198_2 (by decide) (by decide) pass198_2

private def prec198_3 : ℕ := 0x5433343335553343344343333363443343353343336333344454454445633333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass198_3 : vtest9 833657920 64 8192 prec198_3=true := by decide +kernel
private theorem cert198_3 : Covers 833657920 834706496 :=
  covers_seven 833657920 64 8192 prec198_3 (by decide) (by decide) pass198_3

private theorem cert198 : Covers 830512192 834706496 := (covers_join cert198_0 (covers_join cert198_1 (covers_join cert198_2 cert198_3)))

private def prec199_0 : ℕ := 0x3453343333433333433353534363334343345543363353353653444355434343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass199_0 : vtest9 834706496 64 8192 prec199_0=true := by decide +kernel
private theorem cert199_0 : Covers 834706496 835755072 :=
  covers_seven 834706496 64 8192 prec199_0 (by decide) (by decide) pass199_0

private def prec199_1 : ℕ := 0x4543534433343343363433444334334543443433337443643634434438333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass199_1 : vtest9 835755072 64 8192 prec199_1=true := by decide +kernel
private theorem cert199_1 : Covers 835755072 836803648 :=
  covers_seven 835755072 64 8192 prec199_1 (by decide) (by decide) pass199_1

private def prec199_2 : ℕ := 0x3333444433454354634354333643334344434433433654434456833544633333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass199_2 : vtest9 836803648 64 8192 prec199_2=true := by decide +kernel
private theorem cert199_2 : Covers 836803648 837852224 :=
  covers_seven 836803648 64 8192 prec199_2 (by decide) (by decide) pass199_2

private def prec199_3 : ℕ := 0x3643433443434333335345544434443433344363434533334343443334333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass199_3 : vtest9 837852224 64 8192 prec199_3=true := by decide +kernel
private theorem cert199_3 : Covers 837852224 838900800 :=
  covers_seven 837852224 64 8192 prec199_3 (by decide) (by decide) pass199_3

private theorem cert199 : Covers 834706496 838900800 := (covers_join cert199_0 (covers_join cert199_1 (covers_join cert199_2 cert199_3)))

private def prec200_0 : ℕ := 0x3733443433446333333434335335435334335334433534333334453344533334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass200_0 : vtest9 838900800 64 8192 prec200_0=true := by decide +kernel
private theorem cert200_0 : Covers 838900800 839949376 :=
  covers_seven 838900800 64 8192 prec200_0 (by decide) (by decide) pass200_0

private def prec200_1 : ℕ := 0x3447334544334394533464443435343465533633334553344464353433434345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass200_1 : vtest9 839949376 64 8192 prec200_1=true := by decide +kernel
private theorem cert200_1 : Covers 839949376 840997952 :=
  covers_seven 839949376 64 8192 prec200_1 (by decide) (by decide) pass200_1

private def prec200_2 : ℕ := 0x3343344453454433333334333433433444343343335455334444533443445334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass200_2 : vtest9 840997952 64 8192 prec200_2=true := by decide +kernel
private theorem cert200_2 : Covers 840997952 842046528 :=
  covers_seven 840997952 64 8192 prec200_2 (by decide) (by decide) pass200_2

private def prec200_3 : ℕ := 0x5344333454546533334344334333334335543433354335433536433354643433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass200_3 : vtest9 842046528 64 8192 prec200_3=true := by decide +kernel
private theorem cert200_3 : Covers 842046528 843095104 :=
  covers_seven 842046528 64 8192 prec200_3 (by decide) (by decide) pass200_3

private theorem cert200 : Covers 838900800 843095104 := (covers_join cert200_0 (covers_join cert200_1 (covers_join cert200_2 cert200_3)))

private def prec201_0 : ℕ := 0x3533734443343438445434533533343333344333343745343333434635334334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass201_0 : vtest9 843095104 64 8192 prec201_0=true := by decide +kernel
private theorem cert201_0 : Covers 843095104 844143680 :=
  covers_seven 843095104 64 8192 prec201_0 (by decide) (by decide) pass201_0

private def prec201_1 : ℕ := 0x3345343344343343444534363563334544334333346443434364334333433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass201_1 : vtest9 844143680 64 8192 prec201_1=true := by decide +kernel
private theorem cert201_1 : Covers 844143680 845192256 :=
  covers_seven 844143680 64 8192 prec201_1 (by decide) (by decide) pass201_1

private def prec201_2 : ℕ := 0x3535434333435333443444533343534334435434455344454343344446334444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass201_2 : vtest9 845192256 64 8192 prec201_2=true := by decide +kernel
private theorem cert201_2 : Covers 845192256 846240832 :=
  covers_seven 845192256 64 8192 prec201_2 (by decide) (by decide) pass201_2

private def prec201_3 : ℕ := 0x3346333333333344333363463445334345343334333533344545433455333334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass201_3 : vtest9 846240832 64 8192 prec201_3=true := by decide +kernel
private theorem cert201_3 : Covers 846240832 847289408 :=
  covers_seven 846240832 64 8192 prec201_3 (by decide) (by decide) pass201_3

private theorem cert201 : Covers 843095104 847289408 := (covers_join cert201_0 (covers_join cert201_1 (covers_join cert201_2 cert201_3)))

private def prec202_0 : ℕ := 0x4343343333434334344337334333334333333344353333434535343433333733
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass202_0 : vtest9 847289408 64 8192 prec202_0=true := by decide +kernel
private theorem cert202_0 : Covers 847289408 848337984 :=
  covers_seven 847289408 64 8192 prec202_0 (by decide) (by decide) pass202_0

private def prec202_1 : ℕ := 0x4343334333543333733343343334353343334434334343454434343433543336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass202_1 : vtest9 848337984 64 8192 prec202_1=true := by decide +kernel
private theorem cert202_1 : Covers 848337984 849386560 :=
  covers_seven 848337984 64 8192 prec202_1 (by decide) (by decide) pass202_1

private def prec202_2 : ℕ := 0x4433445333633356337353333434453444343433534353433463433333333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass202_2 : vtest9 849386560 64 8192 prec202_2=true := by decide +kernel
private theorem cert202_2 : Covers 849386560 850435136 :=
  covers_seven 849386560 64 8192 prec202_2 (by decide) (by decide) pass202_2

private def prec202_3 : ℕ := 0x3333433343344433633363337353533435345333344333363335335333333344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass202_3 : vtest9 850435136 64 8192 prec202_3=true := by decide +kernel
private theorem cert202_3 : Covers 850435136 851483712 :=
  covers_seven 850435136 64 8192 prec202_3 (by decide) (by decide) pass202_3

private theorem cert202 : Covers 847289408 851483712 := (covers_join cert202_0 (covers_join cert202_1 (covers_join cert202_2 cert202_3)))

private def prec203_0 : ℕ := 0x4357334534443443333433333345433543445433353334333433445543333354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass203_0 : vtest9 851483712 64 8192 prec203_0=true := by decide +kernel
private theorem cert203_0 : Covers 851483712 852532288 :=
  covers_seven 851483712 64 8192 prec203_0 (by decide) (by decide) pass203_0

private def prec203_1 : ℕ := 0x4543334333333344334335353334345447443333433343333543344343643353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass203_1 : vtest9 852532288 64 8192 prec203_1=true := by decide +kernel
private theorem cert203_1 : Covers 852532288 853580864 :=
  covers_seven 852532288 64 8192 prec203_1 (by decide) (by decide) pass203_1

private def prec203_2 : ℕ := 0x3534343343543453336434354334354433333334333433335644634363333348
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass203_2 : vtest9 853580864 64 8192 prec203_2=true := by decide +kernel
private theorem cert203_2 : Covers 853580864 854629440 :=
  covers_seven 853580864 64 8192 prec203_2 (by decide) (by decide) pass203_2

private def prec203_3 : ℕ := 0x7447333344543454475334333544533535333363663443443334433433353343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass203_3 : vtest9 854629440 64 8192 prec203_3=true := by decide +kernel
private theorem cert203_3 : Covers 854629440 855678016 :=
  covers_seven 854629440 64 8192 prec203_3 (by decide) (by decide) pass203_3

private theorem cert203 : Covers 851483712 855678016 := (covers_join cert203_0 (covers_join cert203_1 (covers_join cert203_2 cert203_3)))

private def prec204_0 : ℕ := 0x3673453433533344463343443533434343633334343343456343443434554545
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass204_0 : vtest9 855678016 64 8192 prec204_0=true := by decide +kernel
private theorem cert204_0 : Covers 855678016 856726592 :=
  covers_seven 855678016 64 8192 prec204_0 (by decide) (by decide) pass204_0

private def prec204_1 : ℕ := 0x3363344334434564346333544344334444343334333444435345563555433355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass204_1 : vtest9 856726592 64 8192 prec204_1=true := by decide +kernel
private theorem cert204_1 : Covers 856726592 857775168 :=
  covers_seven 856726592 64 8192 prec204_1 (by decide) (by decide) pass204_1

private def prec204_2 : ℕ := 0x3345344365433433743434433334335435434345345545533633434536353433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass204_2 : vtest9 857775168 64 8192 prec204_2=true := by decide +kernel
private theorem cert204_2 : Covers 857775168 858823744 :=
  covers_seven 857775168 64 8192 prec204_2 (by decide) (by decide) pass204_2

private def prec204_3 : ℕ := 0x3635433443335443434433353333433433333653333333533345433733433434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass204_3 : vtest9 858823744 64 8192 prec204_3=true := by decide +kernel
private theorem cert204_3 : Covers 858823744 859872320 :=
  covers_seven 858823744 64 8192 prec204_3 (by decide) (by decide) pass204_3

private theorem cert204 : Covers 855678016 859872320 := (covers_join cert204_0 (covers_join cert204_1 (covers_join cert204_2 cert204_3)))

private def prec205_0 : ℕ := 0x3343543433357443343343534433343444353544343333433336345333333553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass205_0 : vtest9 859872320 64 8192 prec205_0=true := by decide +kernel
private theorem cert205_0 : Covers 859872320 860920896 :=
  covers_seven 859872320 64 8192 prec205_0 (by decide) (by decide) pass205_0

private def prec205_1 : ℕ := 0x3334344555653345334533344334333333345456353543443333334534334455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass205_1 : vtest9 860920896 64 8192 prec205_1=true := by decide +kernel
private theorem cert205_1 : Covers 860920896 861969472 :=
  covers_seven 860920896 64 8192 prec205_1 (by decide) (by decide) pass205_1

private def prec205_2 : ℕ := 0x5544375435355633433463533354344544334433434433564333553534345434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass205_2 : vtest9 861969472 64 8192 prec205_2=true := by decide +kernel
private theorem cert205_2 : Covers 861969472 863018048 :=
  covers_seven 861969472 64 8192 prec205_2 (by decide) (by decide) pass205_2

private def prec205_3 : ℕ := 0x3444333454333734344333433334447333333344354434543333344343433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass205_3 : vtest9 863018048 64 8192 prec205_3=true := by decide +kernel
private theorem cert205_3 : Covers 863018048 864066624 :=
  covers_seven 863018048 64 8192 prec205_3 (by decide) (by decide) pass205_3

private theorem cert205 : Covers 859872320 864066624 := (covers_join cert205_0 (covers_join cert205_1 (covers_join cert205_2 cert205_3)))

private def prec206_0 : ℕ := 0x3534345333344333344334353743564333535333533334333334334543434434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass206_0 : vtest9 864066624 64 8192 prec206_0=true := by decide +kernel
private theorem cert206_0 : Covers 864066624 865115200 :=
  covers_seven 864066624 64 8192 prec206_0 (by decide) (by decide) pass206_0

private def prec206_1 : ℕ := 0x3433634433444353333433333433544433353434335333333434434533433354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass206_1 : vtest9 865115200 64 8192 prec206_1=true := by decide +kernel
private theorem cert206_1 : Covers 865115200 866163776 :=
  covers_seven 865115200 64 8192 prec206_1 (by decide) (by decide) pass206_1

private def prec206_2 : ℕ := 0x3333343553543333334333334463443433333343333333336433443444433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass206_2 : vtest9 866163776 64 8192 prec206_2=true := by decide +kernel
private theorem cert206_2 : Covers 866163776 867212352 :=
  covers_seven 866163776 64 8192 prec206_2 (by decide) (by decide) pass206_2

private def prec206_3 : ℕ := 0x3334333444445533363453443433433344445554433433443443334344354333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass206_3 : vtest9 867212352 64 8192 prec206_3=true := by decide +kernel
private theorem cert206_3 : Covers 867212352 868260928 :=
  covers_seven 867212352 64 8192 prec206_3 (by decide) (by decide) pass206_3

private theorem cert206 : Covers 864066624 868260928 := (covers_join cert206_0 (covers_join cert206_1 (covers_join cert206_2 cert206_3)))

private def prec207_0 : ℕ := 0x4735333533347353334343443343333333333335345343334533543533344343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass207_0 : vtest9 868260928 64 8192 prec207_0=true := by decide +kernel
private theorem cert207_0 : Covers 868260928 869309504 :=
  covers_seven 868260928 64 8192 prec207_0 (by decide) (by decide) pass207_0

private def prec207_1 : ℕ := 0x5455343543343344433444453334333363443357334434544333335333653333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass207_1 : vtest9 869309504 64 8192 prec207_1=true := by decide +kernel
private theorem cert207_1 : Covers 869309504 870358080 :=
  covers_seven 869309504 64 8192 prec207_1 (by decide) (by decide) pass207_1

private def prec207_2 : ℕ := 0x3333333533335543343353334335433443436354333443433334434336343434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass207_2 : vtest9 870358080 64 8192 prec207_2=true := by decide +kernel
private theorem cert207_2 : Covers 870358080 871406656 :=
  covers_seven 870358080 64 8192 prec207_2 (by decide) (by decide) pass207_2

private def prec207_3 : ℕ := 0x3344355353453333564333737443433433335345435533364553333336733434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass207_3 : vtest9 871406656 64 8192 prec207_3=true := by decide +kernel
private theorem cert207_3 : Covers 871406656 872455232 :=
  covers_seven 871406656 64 8192 prec207_3 (by decide) (by decide) pass207_3

private theorem cert207 : Covers 868260928 872455232 := (covers_join cert207_0 (covers_join cert207_1 (covers_join cert207_2 cert207_3)))

private def prec208_0 : ℕ := 0x5334534433453433443433343334343463333333434443534333533334345333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass208_0 : vtest9 872455232 64 8192 prec208_0=true := by decide +kernel
private theorem cert208_0 : Covers 872455232 873503808 :=
  covers_seven 872455232 64 8192 prec208_0 (by decide) (by decide) pass208_0

private def prec208_1 : ℕ := 0x4333443346353444456434434464353335343334335544365434333434633335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass208_1 : vtest9 873503808 64 8192 prec208_1=true := by decide +kernel
private theorem cert208_1 : Covers 873503808 874552384 :=
  covers_seven 873503808 64 8192 prec208_1 (by decide) (by decide) pass208_1

private def prec208_2 : ℕ := 0x4344333343343334333344335343334453564645334533354336333643334435
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass208_2 : vtest9 874552384 64 8192 prec208_2=true := by decide +kernel
private theorem cert208_2 : Covers 874552384 875600960 :=
  covers_seven 874552384 64 8192 prec208_2 (by decide) (by decide) pass208_2

private def prec208_3 : ℕ := 0x3445333333433334333333335343336344354433443343343333336344445633
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass208_3 : vtest9 875600960 64 8192 prec208_3=true := by decide +kernel
private theorem cert208_3 : Covers 875600960 876649536 :=
  covers_seven 875600960 64 8192 prec208_3 (by decide) (by decide) pass208_3

private theorem cert208 : Covers 872455232 876649536 := (covers_join cert208_0 (covers_join cert208_1 (covers_join cert208_2 cert208_3)))

private def prec209_0 : ℕ := 0x3333333434343433646354353333343643434343464436343533333434335433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass209_0 : vtest9 876649536 64 8192 prec209_0=true := by decide +kernel
private theorem cert209_0 : Covers 876649536 877698112 :=
  covers_seven 876649536 64 8192 prec209_0 (by decide) (by decide) pass209_0

private def prec209_1 : ℕ := 0x4433444433333333333634644444333446364434354533453443443433433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass209_1 : vtest9 877698112 64 8192 prec209_1=true := by decide +kernel
private theorem cert209_1 : Covers 877698112 878746688 :=
  covers_seven 877698112 64 8192 prec209_1 (by decide) (by decide) pass209_1

private def prec209_2 : ℕ := 0x3433343335733333453354333334435334334333333344344344443334553446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass209_2 : vtest9 878746688 64 8192 prec209_2=true := by decide +kernel
private theorem cert209_2 : Covers 878746688 879795264 :=
  covers_seven 878746688 64 8192 prec209_2 (by decide) (by decide) pass209_2

private def prec209_3 : ℕ := 0x4333456354538433333334433354334453433453434433544534343535334434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass209_3 : vtest9 879795264 64 8192 prec209_3=true := by decide +kernel
private theorem cert209_3 : Covers 879795264 880843840 :=
  covers_seven 879795264 64 8192 prec209_3 (by decide) (by decide) pass209_3

private theorem cert209 : Covers 876649536 880843840 := (covers_join cert209_0 (covers_join cert209_1 (covers_join cert209_2 cert209_3)))

private def prec210_0 : ℕ := 0x3535544335336336346353343333355333333334634354334344433463344443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass210_0 : vtest9 880843840 64 8192 prec210_0=true := by decide +kernel
private theorem cert210_0 : Covers 880843840 881892416 :=
  covers_seven 880843840 64 8192 prec210_0 (by decide) (by decide) pass210_0

private def prec210_1 : ℕ := 0x6444333733443435433333333334433363353443334433533543554344335343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass210_1 : vtest9 881892416 64 8192 prec210_1=true := by decide +kernel
private theorem cert210_1 : Covers 881892416 882940992 :=
  covers_seven 881892416 64 8192 prec210_1 (by decide) (by decide) pass210_1

private def prec210_2 : ℕ := 0x3333546333334434344463544336453444333344333333434433433333336334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass210_2 : vtest9 882940992 64 8192 prec210_2=true := by decide +kernel
private theorem cert210_2 : Covers 882940992 883989568 :=
  covers_seven 882940992 64 8192 prec210_2 (by decide) (by decide) pass210_2

private def prec210_3 : ℕ := 0x3443473433443344343334333543346333354333435435335345544433533446
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass210_3 : vtest9 883989568 64 8192 prec210_3=true := by decide +kernel
private theorem cert210_3 : Covers 883989568 885038144 :=
  covers_seven 883989568 64 8192 prec210_3 (by decide) (by decide) pass210_3

private theorem cert210 : Covers 880843840 885038144 := (covers_join cert210_0 (covers_join cert210_1 (covers_join cert210_2 cert210_3)))

private def prec211_0 : ℕ := 0x4354445343353373343364345433435434434344333343346465333333344344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass211_0 : vtest9 885038144 64 8192 prec211_0=true := by decide +kernel
private theorem cert211_0 : Covers 885038144 886086720 :=
  covers_seven 885038144 64 8192 prec211_0 (by decide) (by decide) pass211_0

private def prec211_1 : ℕ := 0x4443343354343534434464343333443334354333333343544333433444533543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass211_1 : vtest9 886086720 64 8192 prec211_1=true := by decide +kernel
private theorem cert211_1 : Covers 886086720 887135296 :=
  covers_seven 886086720 64 8192 prec211_1 (by decide) (by decide) pass211_1

private def prec211_2 : ℕ := 0x3443434333343563433454553434334553343334335334333546453635345343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass211_2 : vtest9 887135296 64 8192 prec211_2=true := by decide +kernel
private theorem cert211_2 : Covers 887135296 888183872 :=
  covers_seven 887135296 64 8192 prec211_2 (by decide) (by decide) pass211_2

private def prec211_3 : ℕ := 0x3335433433435334445333373353443433535433364335546573453343454334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass211_3 : vtest9 888183872 64 8192 prec211_3=true := by decide +kernel
private theorem cert211_3 : Covers 888183872 889232448 :=
  covers_seven 888183872 64 8192 prec211_3 (by decide) (by decide) pass211_3

private theorem cert211 : Covers 885038144 889232448 := (covers_join cert211_0 (covers_join cert211_1 (covers_join cert211_2 cert211_3)))

private def prec212_0 : ℕ := 0x6434333433445334334333634333333453334334373443533333333363533544
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass212_0 : vtest9 889232448 64 8192 prec212_0=true := by decide +kernel
private theorem cert212_0 : Covers 889232448 890281024 :=
  covers_seven 889232448 64 8192 prec212_0 (by decide) (by decide) pass212_0

private def prec212_1 : ℕ := 0x3344353443333344334334333434535344333344643664333343433334434364
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass212_1 : vtest9 890281024 64 8192 prec212_1=true := by decide +kernel
private theorem cert212_1 : Covers 890281024 891329600 :=
  covers_seven 890281024 64 8192 prec212_1 (by decide) (by decide) pass212_1

private def prec212_2 : ℕ := 0x6454343455343343343433343545343333333444433444334535433343544333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass212_2 : vtest9 891329600 64 8192 prec212_2=true := by decide +kernel
private theorem cert212_2 : Covers 891329600 892378176 :=
  covers_seven 891329600 64 8192 prec212_2 (by decide) (by decide) pass212_2

private def prec212_3 : ℕ := 0x33358334333343333644434434434446433444364334333354b6363363334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass212_3 : vtest9 892378176 64 8192 prec212_3=true := by decide +kernel
private theorem cert212_3 : Covers 892378176 893426752 :=
  covers_seven 892378176 64 8192 prec212_3 (by decide) (by decide) pass212_3

private theorem cert212 : Covers 889232448 893426752 := (covers_join cert212_0 (covers_join cert212_1 (covers_join cert212_2 cert212_3)))

private def prec213_0 : ℕ := 0x4444343344444333333448333434345433445344334334334334334343334343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass213_0 : vtest9 893426752 64 8192 prec213_0=true := by decide +kernel
private theorem cert213_0 : Covers 893426752 894475328 :=
  covers_seven 893426752 64 8192 prec213_0 (by decide) (by decide) pass213_0

private def prec213_1 : ℕ := 0x4434443436444353343333343353344333354544364444333454453453345334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass213_1 : vtest9 894475328 64 8192 prec213_1=true := by decide +kernel
private theorem cert213_1 : Covers 894475328 895523904 :=
  covers_seven 894475328 64 8192 prec213_1 (by decide) (by decide) pass213_1

private def prec213_2 : ℕ := 0x5343434346433344333345443445346433363333453335333433434433433434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass213_2 : vtest9 895523904 64 8192 prec213_2=true := by decide +kernel
private theorem cert213_2 : Covers 895523904 896572480 :=
  covers_seven 895523904 64 8192 prec213_2 (by decide) (by decide) pass213_2

private def prec213_3 : ℕ := 0x4335356346334333333456353453344375333346454336334443456354543333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass213_3 : vtest9 896572480 64 8192 prec213_3=true := by decide +kernel
private theorem cert213_3 : Covers 896572480 897621056 :=
  covers_seven 896572480 64 8192 prec213_3 (by decide) (by decide) pass213_3

private theorem cert213 : Covers 893426752 897621056 := (covers_join cert213_0 (covers_join cert213_1 (covers_join cert213_2 cert213_3)))

private def prec214_0 : ℕ := 0x3356333347654445343364434343535433333344637334354453333533338443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass214_0 : vtest9 897621056 64 8192 prec214_0=true := by decide +kernel
private theorem cert214_0 : Covers 897621056 898669632 :=
  covers_seven 897621056 64 8192 prec214_0 (by decide) (by decide) pass214_0

private def prec214_1 : ℕ := 0x4344434533444434343435343333333334334533554333364343433344344454
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass214_1 : vtest9 898669632 64 8192 prec214_1=true := by decide +kernel
private theorem cert214_1 : Covers 898669632 899718208 :=
  covers_seven 898669632 64 8192 prec214_1 (by decide) (by decide) pass214_1

private def prec214_2 : ℕ := 0x3443366433333473553643445433333334333343433333354434333463343344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass214_2 : vtest9 899718208 64 8192 prec214_2=true := by decide +kernel
private theorem cert214_2 : Covers 899718208 900766784 :=
  covers_seven 899718208 64 8192 prec214_2 (by decide) (by decide) pass214_2

private def prec214_3 : ℕ := 0x3455344533353353335363345333464534433453363433533335433349333543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass214_3 : vtest9 900766784 64 8192 prec214_3=true := by decide +kernel
private theorem cert214_3 : Covers 900766784 901815360 :=
  covers_seven 900766784 64 8192 prec214_3 (by decide) (by decide) pass214_3

private theorem cert214 : Covers 897621056 901815360 := (covers_join cert214_0 (covers_join cert214_1 (covers_join cert214_2 cert214_3)))

private def prec215_0 : ℕ := 0x4334343333333343384335344443443336543335343334333433433333453444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass215_0 : vtest9 901815360 64 8192 prec215_0=true := by decide +kernel
private theorem cert215_0 : Covers 901815360 902863936 :=
  covers_seven 901815360 64 8192 prec215_0 (by decide) (by decide) pass215_0

private def prec215_1 : ℕ := 0x4344335353333444436333344344443433334347353333445335435334444433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass215_1 : vtest9 902863936 64 8192 prec215_1=true := by decide +kernel
private theorem cert215_1 : Covers 902863936 903912512 :=
  covers_seven 902863936 64 8192 prec215_1 (by decide) (by decide) pass215_1

private def prec215_2 : ℕ := 0x4333433353444343334355534533443435343554433433335333433335338534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass215_2 : vtest9 903912512 64 8192 prec215_2=true := by decide +kernel
private theorem cert215_2 : Covers 903912512 904961088 :=
  covers_seven 903912512 64 8192 prec215_2 (by decide) (by decide) pass215_2

private def prec215_3 : ℕ := 0x4333443343333633654333533453333344444433335433536353433333354343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass215_3 : vtest9 904961088 64 8192 prec215_3=true := by decide +kernel
private theorem cert215_3 : Covers 904961088 906009664 :=
  covers_seven 904961088 64 8192 prec215_3 (by decide) (by decide) pass215_3

private theorem cert215 : Covers 901815360 906009664 := (covers_join cert215_0 (covers_join cert215_1 (covers_join cert215_2 cert215_3)))

private def prec216_0 : ℕ := 0x3544333335343433655644434344353443643333633344355344354344343334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass216_0 : vtest9 906009664 64 8192 prec216_0=true := by decide +kernel
private theorem cert216_0 : Covers 906009664 907058240 :=
  covers_seven 906009664 64 8192 prec216_0 (by decide) (by decide) pass216_0

private def prec216_1 : ℕ := 0x3434444363446444433434444456654335343443333433744334455343437556
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass216_1 : vtest9 907058240 64 8192 prec216_1=true := by decide +kernel
private theorem cert216_1 : Covers 907058240 908106816 :=
  covers_seven 907058240 64 8192 prec216_1 (by decide) (by decide) pass216_1

private def prec216_2 : ℕ := 0x3334433345543455334344343354344434335444344345433343333334434344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass216_2 : vtest9 908106816 64 8192 prec216_2=true := by decide +kernel
private theorem cert216_2 : Covers 908106816 909155392 :=
  covers_seven 908106816 64 8192 prec216_2 (by decide) (by decide) pass216_2

private def prec216_3 : ℕ := 0x3443333453336334363444443344534433454334333333343335344343333444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass216_3 : vtest9 909155392 64 8192 prec216_3=true := by decide +kernel
private theorem cert216_3 : Covers 909155392 910203968 :=
  covers_seven 909155392 64 8192 prec216_3 (by decide) (by decide) pass216_3

private theorem cert216 : Covers 906009664 910203968 := (covers_join cert216_0 (covers_join cert216_1 (covers_join cert216_2 cert216_3)))

private def prec217_0 : ℕ := 0x4634344344363633354343533336333443534465535333543343443334346363
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass217_0 : vtest9 910203968 64 8192 prec217_0=true := by decide +kernel
private theorem cert217_0 : Covers 910203968 911252544 :=
  covers_seven 910203968 64 8192 prec217_0 (by decide) (by decide) pass217_0

private def prec217_1 : ℕ := 0x4433a93534443343343335343333333338433333354343663343433433733343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass217_1 : vtest9 911252544 64 8192 prec217_1=true := by decide +kernel
private theorem cert217_1 : Covers 911252544 912301120 :=
  covers_seven 911252544 64 8192 prec217_1 (by decide) (by decide) pass217_1

private def prec217_2 : ℕ := 0x3354634334345643333445344333353443634335333334444334443633343344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass217_2 : vtest9 912301120 64 8192 prec217_2=true := by decide +kernel
private theorem cert217_2 : Covers 912301120 913349696 :=
  covers_seven 912301120 64 8192 prec217_2 (by decide) (by decide) pass217_2

private def prec217_3 : ℕ := 0x4343338343533533353365443353375435334553333555334335354434343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass217_3 : vtest9 913349696 64 8192 prec217_3=true := by decide +kernel
private theorem cert217_3 : Covers 913349696 914398272 :=
  covers_seven 913349696 64 8192 prec217_3 (by decide) (by decide) pass217_3

private theorem cert217 : Covers 910203968 914398272 := (covers_join cert217_0 (covers_join cert217_1 (covers_join cert217_2 cert217_3)))

private def prec218_0 : ℕ := 0x4333433333333333444333554336453354433743344343333335343433335333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass218_0 : vtest9 914398272 64 8192 prec218_0=true := by decide +kernel
private theorem cert218_0 : Covers 914398272 915446848 :=
  covers_seven 914398272 64 8192 prec218_0 (by decide) (by decide) pass218_0

private def prec218_1 : ℕ := 0x3334353434334443333465333363443333543434433633533434335433434353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass218_1 : vtest9 915446848 64 8192 prec218_1=true := by decide +kernel
private theorem cert218_1 : Covers 915446848 916495424 :=
  covers_seven 915446848 64 8192 prec218_1 (by decide) (by decide) pass218_1

private def prec218_2 : ℕ := 0x3443443334343344434433545453433353353353333465334554348535533333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass218_2 : vtest9 916495424 64 8192 prec218_2=true := by decide +kernel
private theorem cert218_2 : Covers 916495424 917544000 :=
  covers_seven 916495424 64 8192 prec218_2 (by decide) (by decide) pass218_2

private def prec218_3 : ℕ := 0x3444344443343563333443633455635333345446333345343433344343333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass218_3 : vtest9 917544000 64 8192 prec218_3=true := by decide +kernel
private theorem cert218_3 : Covers 917544000 918592576 :=
  covers_seven 917544000 64 8192 prec218_3 (by decide) (by decide) pass218_3

private theorem cert218 : Covers 914398272 918592576 := (covers_join cert218_0 (covers_join cert218_1 (covers_join cert218_2 cert218_3)))

private def prec219_0 : ℕ := 0x3546436343334334534355645335363333653453333333443533545333444335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass219_0 : vtest9 918592576 64 8192 prec219_0=true := by decide +kernel
private theorem cert219_0 : Covers 918592576 919641152 :=
  covers_seven 918592576 64 8192 prec219_0 (by decide) (by decide) pass219_0

private def prec219_1 : ℕ := 0x4433433335333335354435333337353334334533336443333433343433353343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass219_1 : vtest9 919641152 64 8192 prec219_1=true := by decide +kernel
private theorem cert219_1 : Covers 919641152 920689728 :=
  covers_seven 919641152 64 8192 prec219_1 (by decide) (by decide) pass219_1

private def prec219_2 : ℕ := 0x3533343474335534433333334334554334343333353534635434445443333444
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass219_2 : vtest9 920689728 64 8192 prec219_2=true := by decide +kernel
private theorem cert219_2 : Covers 920689728 921738304 :=
  covers_seven 920689728 64 8192 prec219_2 (by decide) (by decide) pass219_2

private def prec219_3 : ℕ := 0x3333333434463333453354333334533333333344334333433433343363434433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass219_3 : vtest9 921738304 64 8192 prec219_3=true := by decide +kernel
private theorem cert219_3 : Covers 921738304 922786880 :=
  covers_seven 921738304 64 8192 prec219_3 (by decide) (by decide) pass219_3

private theorem cert219 : Covers 918592576 922786880 := (covers_join cert219_0 (covers_join cert219_1 (covers_join cert219_2 cert219_3)))

private def prec220_0 : ℕ := 0x4335363533533333434343333333444363335437333453443343633333334336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass220_0 : vtest9 922786880 64 8192 prec220_0=true := by decide +kernel
private theorem cert220_0 : Covers 922786880 923835456 :=
  covers_seven 922786880 64 8192 prec220_0 (by decide) (by decide) pass220_0

private def prec220_1 : ℕ := 0x3443754434444434334453333356343343333335753343343363443634333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass220_1 : vtest9 923835456 64 8192 prec220_1=true := by decide +kernel
private theorem cert220_1 : Covers 923835456 924884032 :=
  covers_seven 923835456 64 8192 prec220_1 (by decide) (by decide) pass220_1

private def prec220_2 : ℕ := 0x4333333433333343545454444333344343373334433343333433353345433844
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass220_2 : vtest9 924884032 64 8192 prec220_2=true := by decide +kernel
private theorem cert220_2 : Covers 924884032 925932608 :=
  covers_seven 924884032 64 8192 prec220_2 (by decide) (by decide) pass220_2

private def prec220_3 : ℕ := 0x3333633434633344643433633333435534343333354334543333333333344333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass220_3 : vtest9 925932608 64 8192 prec220_3=true := by decide +kernel
private theorem cert220_3 : Covers 925932608 926981184 :=
  covers_seven 925932608 64 8192 prec220_3 (by decide) (by decide) pass220_3

private theorem cert220 : Covers 922786880 926981184 := (covers_join cert220_0 (covers_join cert220_1 (covers_join cert220_2 cert220_3)))

private def prec221_0 : ℕ := 0x3344353333735557434445333333454334463343333445434453434433343433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass221_0 : vtest9 926981184 64 8192 prec221_0=true := by decide +kernel
private theorem cert221_0 : Covers 926981184 928029760 :=
  covers_seven 926981184 64 8192 prec221_0 (by decide) (by decide) pass221_0

private def prec221_1 : ℕ := 0x3433535444464564333334443643334433335364434436334633356335438336
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass221_1 : vtest9 928029760 64 8192 prec221_1=true := by decide +kernel
private theorem cert221_1 : Covers 928029760 929078336 :=
  covers_seven 928029760 64 8192 prec221_1 (by decide) (by decide) pass221_1

private def prec221_2 : ℕ := 0x6343534533343434433444343344434445633443333334343344443444334434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass221_2 : vtest9 929078336 64 8192 prec221_2=true := by decide +kernel
private theorem cert221_2 : Covers 929078336 930126912 :=
  covers_seven 929078336 64 8192 prec221_2 (by decide) (by decide) pass221_2

private def prec221_3 : ℕ := 0x3333435335433333343343343733344445333354543363544343335344433353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass221_3 : vtest9 930126912 64 8192 prec221_3=true := by decide +kernel
private theorem cert221_3 : Covers 930126912 931175488 :=
  covers_seven 930126912 64 8192 prec221_3 (by decide) (by decide) pass221_3

private theorem cert221 : Covers 926981184 931175488 := (covers_join cert221_0 (covers_join cert221_1 (covers_join cert221_2 cert221_3)))

private def prec222_0 : ℕ := 0x4345345445334333334435446334333333343433343344334334554334333355
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass222_0 : vtest9 931175488 64 8192 prec222_0=true := by decide +kernel
private theorem cert222_0 : Covers 931175488 932224064 :=
  covers_seven 931175488 64 8192 prec222_0 (by decide) (by decide) pass222_0

private def prec222_1 : ℕ := 0x3353334345434333335645346533543635455353444353344333334336433433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass222_1 : vtest9 932224064 64 8192 prec222_1=true := by decide +kernel
private theorem cert222_1 : Covers 932224064 933272640 :=
  covers_seven 932224064 64 8192 prec222_1 (by decide) (by decide) pass222_1

private def prec222_2 : ℕ := 0x3335334355534333336333346533534333353445333333344474343433433443
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass222_2 : vtest9 933272640 64 8192 prec222_2=true := by decide +kernel
private theorem cert222_2 : Covers 933272640 934321216 :=
  covers_seven 933272640 64 8192 prec222_2 (by decide) (by decide) pass222_2

private def prec222_3 : ℕ := 0x3334364433433334336433333535753443336334543333356445334334434434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass222_3 : vtest9 934321216 64 8192 prec222_3=true := by decide +kernel
private theorem cert222_3 : Covers 934321216 935369792 :=
  covers_seven 934321216 64 8192 prec222_3 (by decide) (by decide) pass222_3

private theorem cert222 : Covers 931175488 935369792 := (covers_join cert222_0 (covers_join cert222_1 (covers_join cert222_2 cert222_3)))

private def prec223_0 : ℕ := 0x3534533344343464454553334343533433333443344444345334333333534354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass223_0 : vtest9 935369792 64 8192 prec223_0=true := by decide +kernel
private theorem cert223_0 : Covers 935369792 936418368 :=
  covers_seven 935369792 64 8192 prec223_0 (by decide) (by decide) pass223_0

private def prec223_1 : ℕ := 0x3334444344543333643343343438633553454346443374344335343333634334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass223_1 : vtest9 936418368 64 8192 prec223_1=true := by decide +kernel
private theorem cert223_1 : Covers 936418368 937466944 :=
  covers_seven 936418368 64 8192 prec223_1 (by decide) (by decide) pass223_1

private def prec223_2 : ℕ := 0x3334346343453333444335343435354433463343444454544435634353434346
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass223_2 : vtest9 937466944 64 8192 prec223_2=true := by decide +kernel
private theorem cert223_2 : Covers 937466944 938515520 :=
  covers_seven 937466944 64 8192 prec223_2 (by decide) (by decide) pass223_2

private def prec223_3 : ℕ := 0x3364333653334343643534453353333434543335543533355543543433634534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass223_3 : vtest9 938515520 64 8192 prec223_3=true := by decide +kernel
private theorem cert223_3 : Covers 938515520 939564096 :=
  covers_seven 938515520 64 8192 prec223_3 (by decide) (by decide) pass223_3

private theorem cert223 : Covers 935369792 939564096 := (covers_join cert223_0 (covers_join cert223_1 (covers_join cert223_2 cert223_3)))

private def prec224_0 : ℕ := 0x3434433333433634343334453443335364333333453344453335464443343333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass224_0 : vtest9 939564096 64 8192 prec224_0=true := by decide +kernel
private theorem cert224_0 : Covers 939564096 940612672 :=
  covers_seven 939564096 64 8192 prec224_0 (by decide) (by decide) pass224_0

private def prec224_1 : ℕ := 0x4334534334454445535434353333733434433353333333333344534333453333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass224_1 : vtest9 940612672 64 8192 prec224_1=true := by decide +kernel
private theorem cert224_1 : Covers 940612672 941661248 :=
  covers_seven 940612672 64 8192 prec224_1 (by decide) (by decide) pass224_1

private def prec224_2 : ℕ := 0x4435333333333474344333343348553343434334444435333334453454363533
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass224_2 : vtest9 941661248 64 8192 prec224_2=true := by decide +kernel
private theorem cert224_2 : Covers 941661248 942709824 :=
  covers_seven 941661248 64 8192 prec224_2 (by decide) (by decide) pass224_2

private def prec224_3 : ℕ := 0x4343545333336533363456443334344354435335354375334333333733433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass224_3 : vtest9 942709824 64 8192 prec224_3=true := by decide +kernel
private theorem cert224_3 : Covers 942709824 943758400 :=
  covers_seven 942709824 64 8192 prec224_3 (by decide) (by decide) pass224_3

private theorem cert224 : Covers 939564096 943758400 := (covers_join cert224_0 (covers_join cert224_1 (covers_join cert224_2 cert224_3)))

private def prec225_0 : ℕ := 0x3445533434334335354444444363433443333335333333454336345556334335
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass225_0 : vtest9 943758400 64 8192 prec225_0=true := by decide +kernel
private theorem cert225_0 : Covers 943758400 944806976 :=
  covers_seven 943758400 64 8192 prec225_0 (by decide) (by decide) pass225_0

private def prec225_1 : ℕ := 0x3344333443333533333343443434443433434343434336433447334353433343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass225_1 : vtest9 944806976 64 8192 prec225_1=true := by decide +kernel
private theorem cert225_1 : Covers 944806976 945855552 :=
  covers_seven 944806976 64 8192 prec225_1 (by decide) (by decide) pass225_1

private def prec225_2 : ℕ := 0x4333333333433543353333365333433344445333443333334443533445353433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass225_2 : vtest9 945855552 64 8192 prec225_2=true := by decide +kernel
private theorem cert225_2 : Covers 945855552 946904128 :=
  covers_seven 945855552 64 8192 prec225_2 (by decide) (by decide) pass225_2

private def prec225_3 : ℕ := 0x3433435434334333333343344343443344444444434434534333354333333353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass225_3 : vtest9 946904128 64 8192 prec225_3=true := by decide +kernel
private theorem cert225_3 : Covers 946904128 947952704 :=
  covers_seven 946904128 64 8192 prec225_3 (by decide) (by decide) pass225_3

private theorem cert225 : Covers 943758400 947952704 := (covers_join cert225_0 (covers_join cert225_1 (covers_join cert225_2 cert225_3)))

private def prec226_0 : ℕ := 0x3443453344333334353a36434334333337343343443355434433434544333343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass226_0 : vtest9 947952704 64 8192 prec226_0=true := by decide +kernel
private theorem cert226_0 : Covers 947952704 949001280 :=
  covers_seven 947952704 64 8192 prec226_0 (by decide) (by decide) pass226_0

private def prec226_1 : ℕ := 0x3333553333433565453433654444344433333444333433333333533454453344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass226_1 : vtest9 949001280 64 8192 prec226_1=true := by decide +kernel
private theorem cert226_1 : Covers 949001280 950049856 :=
  covers_seven 949001280 64 8192 prec226_1 (by decide) (by decide) pass226_1

private def prec226_2 : ℕ := 0x3654434334343355435633335434633333434363334433633333344353334636
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass226_2 : vtest9 950049856 64 8192 prec226_2=true := by decide +kernel
private theorem cert226_2 : Covers 950049856 951098432 :=
  covers_seven 950049856 64 8192 prec226_2 (by decide) (by decide) pass226_2

private def prec226_3 : ℕ := 0x3533437454433434453444333343443344364536333443345533333335334434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass226_3 : vtest9 951098432 64 8192 prec226_3=true := by decide +kernel
private theorem cert226_3 : Covers 951098432 952147008 :=
  covers_seven 951098432 64 8192 prec226_3 (by decide) (by decide) pass226_3

private theorem cert226 : Covers 947952704 952147008 := (covers_join cert226_0 (covers_join cert226_1 (covers_join cert226_2 cert226_3)))

private def prec227_0 : ℕ := 0x5433343355433334443334453353343434433343334444443435334334444353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass227_0 : vtest9 952147008 64 8192 prec227_0=true := by decide +kernel
private theorem cert227_0 : Covers 952147008 953195584 :=
  covers_seven 952147008 64 8192 prec227_0 (by decide) (by decide) pass227_0

private def prec227_1 : ℕ := 0x3343443334333444444434644434555333333533343743445433433643433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass227_1 : vtest9 953195584 64 8192 prec227_1=true := by decide +kernel
private theorem cert227_1 : Covers 953195584 954244160 :=
  covers_seven 953195584 64 8192 prec227_1 (by decide) (by decide) pass227_1

private def prec227_2 : ℕ := 0x3443353333535445544344543344563334453334444464445443445353363345
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass227_2 : vtest9 954244160 64 8192 prec227_2=true := by decide +kernel
private theorem cert227_2 : Covers 954244160 955292736 :=
  covers_seven 954244160 64 8192 prec227_2 (by decide) (by decide) pass227_2

private def prec227_3 : ℕ := 0x3533343333483433434333345333333333333343335344453334333634333434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass227_3 : vtest9 955292736 64 8192 prec227_3=true := by decide +kernel
private theorem cert227_3 : Covers 955292736 956341312 :=
  covers_seven 955292736 64 8192 prec227_3 (by decide) (by decide) pass227_3

private theorem cert227 : Covers 952147008 956341312 := (covers_join cert227_0 (covers_join cert227_1 (covers_join cert227_2 cert227_3)))

private def prec228_0 : ℕ := 0x3363353434334334534433334453345335443343436433333386553333443433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass228_0 : vtest9 956341312 64 8192 prec228_0=true := by decide +kernel
private theorem cert228_0 : Covers 956341312 957389888 :=
  covers_seven 956341312 64 8192 prec228_0 (by decide) (by decide) pass228_0

private def prec228_1 : ℕ := 0x3345345445634433333333333433445344335344334434343433344633435334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass228_1 : vtest9 957389888 64 8192 prec228_1=true := by decide +kernel
private theorem cert228_1 : Covers 957389888 958438464 :=
  covers_seven 957389888 64 8192 prec228_1 (by decide) (by decide) pass228_1

private def prec228_2 : ℕ := 0x3433343336433443344534443334333733435334333533333437333333333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass228_2 : vtest9 958438464 64 8192 prec228_2=true := by decide +kernel
private theorem cert228_2 : Covers 958438464 959487040 :=
  covers_seven 958438464 64 8192 prec228_2 (by decide) (by decide) pass228_2

private def prec228_3 : ℕ := 0x3343443333333344333333433543543363336343344533333334343455456344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass228_3 : vtest9 959487040 64 8192 prec228_3=true := by decide +kernel
private theorem cert228_3 : Covers 959487040 960535616 :=
  covers_seven 959487040 64 8192 prec228_3 (by decide) (by decide) pass228_3

private theorem cert228 : Covers 956341312 960535616 := (covers_join cert228_0 (covers_join cert228_1 (covers_join cert228_2 cert228_3)))

private def prec229_0 : ℕ := 0x4343333353646444333433343433553334443354443535344434334433433334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass229_0 : vtest9 960535616 64 8192 prec229_0=true := by decide +kernel
private theorem cert229_0 : Covers 960535616 961584192 :=
  covers_seven 960535616 64 8192 prec229_0 (by decide) (by decide) pass229_0

private def prec229_1 : ℕ := 0x4544333334345333435334434433435433345443533355433333437463553343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass229_1 : vtest9 961584192 64 8192 prec229_1=true := by decide +kernel
private theorem cert229_1 : Covers 961584192 962632768 :=
  covers_seven 961584192 64 8192 prec229_1 (by decide) (by decide) pass229_1

private def prec229_2 : ℕ := 0x5434335345345443445343433436434336433343333333333343433433335535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass229_2 : vtest9 962632768 64 8192 prec229_2=true := by decide +kernel
private theorem cert229_2 : Covers 962632768 963681344 :=
  covers_seven 962632768 64 8192 prec229_2 (by decide) (by decide) pass229_2

private def prec229_3 : ℕ := 0x3343345434445343534543374333344335433334343343344433333353544464
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass229_3 : vtest9 963681344 64 8192 prec229_3=true := by decide +kernel
private theorem cert229_3 : Covers 963681344 964729920 :=
  covers_seven 963681344 64 8192 prec229_3 (by decide) (by decide) pass229_3

private theorem cert229 : Covers 960535616 964729920 := (covers_join cert229_0 (covers_join cert229_1 (covers_join cert229_2 cert229_3)))

private def prec230_0 : ℕ := 0x3543444333553345334543335934444444464573443353343443333543333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass230_0 : vtest9 964729920 64 8192 prec230_0=true := by decide +kernel
private theorem cert230_0 : Covers 964729920 965778496 :=
  covers_seven 964729920 64 8192 prec230_0 (by decide) (by decide) pass230_0

private def prec230_1 : ℕ := 0x3333353343345755464333333353434436435333554436464664655434333543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass230_1 : vtest9 965778496 64 8192 prec230_1=true := by decide +kernel
private theorem cert230_1 : Covers 965778496 966827072 :=
  covers_seven 965778496 64 8192 prec230_1 (by decide) (by decide) pass230_1

private def prec230_2 : ℕ := 0x4343435443345335343444446383335334433343333433543443334543444344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass230_2 : vtest9 966827072 64 8192 prec230_2=true := by decide +kernel
private theorem cert230_2 : Covers 966827072 967875648 :=
  covers_seven 966827072 64 8192 prec230_2 (by decide) (by decide) pass230_2

private def prec230_3 : ℕ := 0x4335353534343443443344434634435363336633343334343337336333433434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass230_3 : vtest9 967875648 64 8192 prec230_3=true := by decide +kernel
private theorem cert230_3 : Covers 967875648 968924224 :=
  covers_seven 967875648 64 8192 prec230_3 (by decide) (by decide) pass230_3

private theorem cert230 : Covers 964729920 968924224 := (covers_join cert230_0 (covers_join cert230_1 (covers_join cert230_2 cert230_3)))

private def prec231_0 : ℕ := 0x4333333343343337734433333733335534333555433343334333464333334433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass231_0 : vtest9 968924224 64 8192 prec231_0=true := by decide +kernel
private theorem cert231_0 : Covers 968924224 969972800 :=
  covers_seven 968924224 64 8192 prec231_0 (by decide) (by decide) pass231_0

private def prec231_1 : ℕ := 0x3643344334334344445534353533343364433336334344334334343334654344
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass231_1 : vtest9 969972800 64 8192 prec231_1=true := by decide +kernel
private theorem cert231_1 : Covers 969972800 971021376 :=
  covers_seven 969972800 64 8192 prec231_1 (by decide) (by decide) pass231_1

private def prec231_2 : ℕ := 0x3343435363533644433343333543333344343344344444333344533344334643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass231_2 : vtest9 971021376 64 8192 prec231_2=true := by decide +kernel
private theorem cert231_2 : Covers 971021376 972069952 :=
  covers_seven 971021376 64 8192 prec231_2 (by decide) (by decide) pass231_2

private def prec231_3 : ℕ := 0x6335455333634445433374334333535635434434535333434436333355335455
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass231_3 : vtest9 972069952 64 8192 prec231_3=true := by decide +kernel
private theorem cert231_3 : Covers 972069952 973118528 :=
  covers_seven 972069952 64 8192 prec231_3 (by decide) (by decide) pass231_3

private theorem cert231 : Covers 968924224 973118528 := (covers_join cert231_0 (covers_join cert231_1 (covers_join cert231_2 cert231_3)))

private def prec232_0 : ℕ := 0x3334333533633335455443333533443344344533334433354453455443433333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass232_0 : vtest9 973118528 64 8192 prec232_0=true := by decide +kernel
private theorem cert232_0 : Covers 973118528 974167104 :=
  covers_seven 973118528 64 8192 prec232_0 (by decide) (by decide) pass232_0

private def prec232_1 : ℕ := 0x4453533433436333555333433734343433453355333333355343434455333333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass232_1 : vtest9 974167104 64 8192 prec232_1=true := by decide +kernel
private theorem cert232_1 : Covers 974167104 975215680 :=
  covers_seven 974167104 64 8192 prec232_1 (by decide) (by decide) pass232_1

private def prec232_2 : ℕ := 0x3333443333933364334345333334344343353334533454433347534534633334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass232_2 : vtest9 975215680 64 8192 prec232_2=true := by decide +kernel
private theorem cert232_2 : Covers 975215680 976264256 :=
  covers_seven 975215680 64 8192 prec232_2 (by decide) (by decide) pass232_2

private def prec232_3 : ℕ := 0x4353533434433433534433334674435365633333433643643335443333434733
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass232_3 : vtest9 976264256 64 8192 prec232_3=true := by decide +kernel
private theorem cert232_3 : Covers 976264256 977312832 :=
  covers_seven 976264256 64 8192 prec232_3 (by decide) (by decide) pass232_3

private theorem cert232 : Covers 973118528 977312832 := (covers_join cert232_0 (covers_join cert232_1 (covers_join cert232_2 cert232_3)))

private def prec233_0 : ℕ := 0x3344334334434475343435333333343536344434344433365763554433444343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass233_0 : vtest9 977312832 64 8192 prec233_0=true := by decide +kernel
private theorem cert233_0 : Covers 977312832 978361408 :=
  covers_seven 977312832 64 8192 prec233_0 (by decide) (by decide) pass233_0

private def prec233_1 : ℕ := 0x3344453333343333336356454333433345534553434534433543344433334453
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass233_1 : vtest9 978361408 64 8192 prec233_1=true := by decide +kernel
private theorem cert233_1 : Covers 978361408 979409984 :=
  covers_seven 978361408 64 8192 prec233_1 (by decide) (by decide) pass233_1

private def prec233_2 : ℕ := 0x5653353435335433343533433333455333333633333333344334345344435535
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass233_2 : vtest9 979409984 64 8192 prec233_2=true := by decide +kernel
private theorem cert233_2 : Covers 979409984 980458560 :=
  covers_seven 979409984 64 8192 prec233_2 (by decide) (by decide) pass233_2

private def prec233_3 : ℕ := 0x4434434445345345443434433333344444534456364353334365343333533434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass233_3 : vtest9 980458560 64 8192 prec233_3=true := by decide +kernel
private theorem cert233_3 : Covers 980458560 981507136 :=
  covers_seven 980458560 64 8192 prec233_3 (by decide) (by decide) pass233_3

private theorem cert233 : Covers 977312832 981507136 := (covers_join cert233_0 (covers_join cert233_1 (covers_join cert233_2 cert233_3)))

private def prec234_0 : ℕ := 0x4343434334433543434445443363345443534333344433343334444353335343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass234_0 : vtest9 981507136 64 8192 prec234_0=true := by decide +kernel
private theorem cert234_0 : Covers 981507136 982555712 :=
  covers_seven 981507136 64 8192 prec234_0 (by decide) (by decide) pass234_0

private def prec234_1 : ℕ := 0x3345443553534345443354334333433434433546443333533333333544443343
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass234_1 : vtest9 982555712 64 8192 prec234_1=true := by decide +kernel
private theorem cert234_1 : Covers 982555712 983604288 :=
  covers_seven 982555712 64 8192 prec234_1 (by decide) (by decide) pass234_1

private def prec234_2 : ℕ := 0x4334344543434435343353434344343333345353534433456343433644543445
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass234_2 : vtest9 983604288 64 8192 prec234_2=true := by decide +kernel
private theorem cert234_2 : Covers 983604288 984652864 :=
  covers_seven 983604288 64 8192 prec234_2 (by decide) (by decide) pass234_2

private def prec234_3 : ℕ := 0x4445434333336533333333337355543434334433533333443433434433633543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass234_3 : vtest9 984652864 64 8192 prec234_3=true := by decide +kernel
private theorem cert234_3 : Covers 984652864 985701440 :=
  covers_seven 984652864 64 8192 prec234_3 (by decide) (by decide) pass234_3

private theorem cert234 : Covers 981507136 985701440 := (covers_join cert234_0 (covers_join cert234_1 (covers_join cert234_2 cert234_3)))

private def prec235_0 : ℕ := 0x4333433634443443333363345353333534343443344335346433433334333643
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass235_0 : vtest9 985701440 64 8192 prec235_0=true := by decide +kernel
private theorem cert235_0 : Covers 985701440 986750016 :=
  covers_seven 985701440 64 8192 prec235_0 (by decide) (by decide) pass235_0

private def prec235_1 : ℕ := 0x4334433343334543344333735463443433433533643433335535544333433434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass235_1 : vtest9 986750016 64 8192 prec235_1=true := by decide +kernel
private theorem cert235_1 : Covers 986750016 987798592 :=
  covers_seven 986750016 64 8192 prec235_1 (by decide) (by decide) pass235_1

private def prec235_2 : ℕ := 0x3343343544353336353343443433433353333334343333434534354344343553
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass235_2 : vtest9 987798592 64 8192 prec235_2=true := by decide +kernel
private theorem cert235_2 : Covers 987798592 988847168 :=
  covers_seven 987798592 64 8192 prec235_2 (by decide) (by decide) pass235_2

private def prec235_3 : ℕ := 0x3354365343364344433334445446433453343343333443444343334433333353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass235_3 : vtest9 988847168 64 8192 prec235_3=true := by decide +kernel
private theorem cert235_3 : Covers 988847168 989895744 :=
  covers_seven 988847168 64 8192 prec235_3 (by decide) (by decide) pass235_3

private theorem cert235 : Covers 985701440 989895744 := (covers_join cert235_0 (covers_join cert235_1 (covers_join cert235_2 cert235_3)))

private def prec236_0 : ℕ := 0x4333433334334464333333335453433333434435633334343533353334333354
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass236_0 : vtest9 989895744 64 8192 prec236_0=true := by decide +kernel
private theorem cert236_0 : Covers 989895744 990944320 :=
  covers_seven 989895744 64 8192 prec236_0 (by decide) (by decide) pass236_0

private def prec236_1 : ℕ := 0x4334333353533343433334334553543355353334333435335343343633535334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass236_1 : vtest9 990944320 64 8192 prec236_1=true := by decide +kernel
private theorem cert236_1 : Covers 990944320 991992896 :=
  covers_seven 990944320 64 8192 prec236_1 (by decide) (by decide) pass236_1

private def prec236_2 : ℕ := 0x3333333433443345433333333334443333533344434333334333355433334534
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass236_2 : vtest9 991992896 64 8192 prec236_2=true := by decide +kernel
private theorem cert236_2 : Covers 991992896 993041472 :=
  covers_seven 991992896 64 8192 prec236_2 (by decide) (by decide) pass236_2

private def prec236_3 : ℕ := 0x3354433433433444334343434343344334436344343353463554343344333433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass236_3 : vtest9 993041472 64 8192 prec236_3=true := by decide +kernel
private theorem cert236_3 : Covers 993041472 994090048 :=
  covers_seven 993041472 64 8192 prec236_3 (by decide) (by decide) pass236_3

private theorem cert236 : Covers 989895744 994090048 := (covers_join cert236_0 (covers_join cert236_1 (covers_join cert236_2 cert236_3)))

private def prec237_0 : ℕ := 0x3334345343443534333734343463535545335343353553339533635346543434
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass237_0 : vtest9 994090048 64 8192 prec237_0=true := by decide +kernel
private theorem cert237_0 : Covers 994090048 995138624 :=
  covers_seven 994090048 64 8192 prec237_0 (by decide) (by decide) pass237_0

private def prec237_1 : ℕ := 0x5333533345333346443434343453334433343434743436433344444643453353
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass237_1 : vtest9 995138624 64 8192 prec237_1=true := by decide +kernel
private theorem cert237_1 : Covers 995138624 996187200 :=
  covers_seven 995138624 64 8192 prec237_1 (by decide) (by decide) pass237_1

private def prec237_2 : ℕ := 0x4435333443333333385335343344333333534534343643336343443333535334
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass237_2 : vtest9 996187200 64 8192 prec237_2=true := by decide +kernel
private theorem cert237_2 : Covers 996187200 997235776 :=
  covers_seven 996187200 64 8192 prec237_2 (by decide) (by decide) pass237_2

private def prec237_3 : ℕ := 0x4333333333643343335433336354343345333436343344334453353334436433
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass237_3 : vtest9 997235776 64 8192 prec237_3=true := by decide +kernel
private theorem cert237_3 : Covers 997235776 998284352 :=
  covers_seven 997235776 64 8192 prec237_3 (by decide) (by decide) pass237_3

private theorem cert237 : Covers 994090048 998284352 := (covers_join cert237_0 (covers_join cert237_1 (covers_join cert237_2 cert237_3)))

private def prec238_0 : ℕ := 0x4343363354553333445343334363633543434336364344343333443633533543
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass238_0 : vtest9 998284352 64 8192 prec238_0=true := by decide +kernel
private theorem cert238_0 : Covers 998284352 999332928 :=
  covers_seven 998284352 64 8192 prec238_0 (by decide) (by decide) pass238_0

private def prec238_1 : ℕ := 0x633633343338363434334345344333633434633633334333
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem pass238_1 : vtest9 999332928 48 8192 prec238_1=true := by decide +kernel
private theorem cert238_1 : Covers 999332928 1000119360 :=
  covers_seven 999332928 48 8192 prec238_1 (by decide) (by decide) pass238_1

private theorem cert238 : Covers 998284352 1000119360 := (covers_join cert238_0 cert238_1)

private theorem region4234304_12622912 : Covers 4234304 12622912 := covers_join cert1 cert2

private theorem region40000_12622912 : Covers 40000 12622912 := covers_join cert0 region4234304_12622912

private theorem region12622912_21011520 : Covers 12622912 21011520 := covers_join cert3 cert4

private theorem region21011520_29400128 : Covers 21011520 29400128 := covers_join cert5 cert6

private theorem region12622912_29400128 : Covers 12622912 29400128 := covers_join region12622912_21011520 region21011520_29400128

private theorem region40000_29400128 : Covers 40000 29400128 := covers_join region40000_12622912 region12622912_29400128

private theorem region33594432_41983040 : Covers 33594432 41983040 := covers_join cert8 cert9

private theorem region29400128_41983040 : Covers 29400128 41983040 := covers_join cert7 region33594432_41983040

private theorem region41983040_50371648 : Covers 41983040 50371648 := covers_join cert10 cert11

private theorem region50371648_58760256 : Covers 50371648 58760256 := covers_join cert12 cert13

private theorem region41983040_58760256 : Covers 41983040 58760256 := covers_join region41983040_50371648 region50371648_58760256

private theorem region29400128_58760256 : Covers 29400128 58760256 := covers_join region29400128_41983040 region41983040_58760256

private theorem region40000_58760256 : Covers 40000 58760256 := covers_join region40000_29400128 region29400128_58760256

private theorem region62954560_71343168 : Covers 62954560 71343168 := covers_join cert15 cert16

private theorem region58760256_71343168 : Covers 58760256 71343168 := covers_join cert14 region62954560_71343168

private theorem region71343168_79731776 : Covers 71343168 79731776 := covers_join cert17 cert18

private theorem region79731776_88120384 : Covers 79731776 88120384 := covers_join cert19 cert20

private theorem region71343168_88120384 : Covers 71343168 88120384 := covers_join region71343168_79731776 region79731776_88120384

private theorem region58760256_88120384 : Covers 58760256 88120384 := covers_join region58760256_71343168 region71343168_88120384

private theorem region88120384_96508992 : Covers 88120384 96508992 := covers_join cert21 cert22

private theorem region96508992_104897600 : Covers 96508992 104897600 := covers_join cert23 cert24

private theorem region88120384_104897600 : Covers 88120384 104897600 := covers_join region88120384_96508992 region96508992_104897600

private theorem region104897600_113286208 : Covers 104897600 113286208 := covers_join cert25 cert26

private theorem region113286208_121674816 : Covers 113286208 121674816 := covers_join cert27 cert28

private theorem region104897600_121674816 : Covers 104897600 121674816 := covers_join region104897600_113286208 region113286208_121674816

private theorem region88120384_121674816 : Covers 88120384 121674816 := covers_join region88120384_104897600 region104897600_121674816

private theorem region58760256_121674816 : Covers 58760256 121674816 := covers_join region58760256_88120384 region88120384_121674816

private theorem region40000_121674816 : Covers 40000 121674816 := covers_join region40000_58760256 region58760256_121674816

private theorem region125869120_134257728 : Covers 125869120 134257728 := covers_join cert30 cert31

private theorem region121674816_134257728 : Covers 121674816 134257728 := covers_join cert29 region125869120_134257728

private theorem region134257728_142646336 : Covers 134257728 142646336 := covers_join cert32 cert33

private theorem region142646336_151034944 : Covers 142646336 151034944 := covers_join cert34 cert35

private theorem region134257728_151034944 : Covers 134257728 151034944 := covers_join region134257728_142646336 region142646336_151034944

private theorem region121674816_151034944 : Covers 121674816 151034944 := covers_join region121674816_134257728 region134257728_151034944

private theorem region151034944_159423552 : Covers 151034944 159423552 := covers_join cert36 cert37

private theorem region159423552_167812160 : Covers 159423552 167812160 := covers_join cert38 cert39

private theorem region151034944_167812160 : Covers 151034944 167812160 := covers_join region151034944_159423552 region159423552_167812160

private theorem region167812160_176200768 : Covers 167812160 176200768 := covers_join cert40 cert41

private theorem region176200768_184589376 : Covers 176200768 184589376 := covers_join cert42 cert43

private theorem region167812160_184589376 : Covers 167812160 184589376 := covers_join region167812160_176200768 region176200768_184589376

private theorem region151034944_184589376 : Covers 151034944 184589376 := covers_join region151034944_167812160 region167812160_184589376

private theorem region121674816_184589376 : Covers 121674816 184589376 := covers_join region121674816_151034944 region151034944_184589376

private theorem region188783680_197172288 : Covers 188783680 197172288 := covers_join cert45 cert46

private theorem region184589376_197172288 : Covers 184589376 197172288 := covers_join cert44 region188783680_197172288

private theorem region197172288_205560896 : Covers 197172288 205560896 := covers_join cert47 cert48

private theorem region205560896_213949504 : Covers 205560896 213949504 := covers_join cert49 cert50

private theorem region197172288_213949504 : Covers 197172288 213949504 := covers_join region197172288_205560896 region205560896_213949504

private theorem region184589376_213949504 : Covers 184589376 213949504 := covers_join region184589376_197172288 region197172288_213949504

private theorem region213949504_222338112 : Covers 213949504 222338112 := covers_join cert51 cert52

private theorem region222338112_230726720 : Covers 222338112 230726720 := covers_join cert53 cert54

private theorem region213949504_230726720 : Covers 213949504 230726720 := covers_join region213949504_222338112 region222338112_230726720

private theorem region230726720_239115328 : Covers 230726720 239115328 := covers_join cert55 cert56

private theorem region239115328_247503936 : Covers 239115328 247503936 := covers_join cert57 cert58

private theorem region230726720_247503936 : Covers 230726720 247503936 := covers_join region230726720_239115328 region239115328_247503936

private theorem region213949504_247503936 : Covers 213949504 247503936 := covers_join region213949504_230726720 region230726720_247503936

private theorem region184589376_247503936 : Covers 184589376 247503936 := covers_join region184589376_213949504 region213949504_247503936

private theorem region121674816_247503936 : Covers 121674816 247503936 := covers_join region121674816_184589376 region184589376_247503936

private theorem region40000_247503936 : Covers 40000 247503936 := covers_join region40000_121674816 region121674816_247503936

private theorem region251698240_260086848 : Covers 251698240 260086848 := covers_join cert60 cert61

private theorem region247503936_260086848 : Covers 247503936 260086848 := covers_join cert59 region251698240_260086848

private theorem region260086848_268475456 : Covers 260086848 268475456 := covers_join cert62 cert63

private theorem region268475456_276864064 : Covers 268475456 276864064 := covers_join cert64 cert65

private theorem region260086848_276864064 : Covers 260086848 276864064 := covers_join region260086848_268475456 region268475456_276864064

private theorem region247503936_276864064 : Covers 247503936 276864064 := covers_join region247503936_260086848 region260086848_276864064

private theorem region276864064_285252672 : Covers 276864064 285252672 := covers_join cert66 cert67

private theorem region285252672_293641280 : Covers 285252672 293641280 := covers_join cert68 cert69

private theorem region276864064_293641280 : Covers 276864064 293641280 := covers_join region276864064_285252672 region285252672_293641280

private theorem region293641280_302029888 : Covers 293641280 302029888 := covers_join cert70 cert71

private theorem region302029888_310418496 : Covers 302029888 310418496 := covers_join cert72 cert73

private theorem region293641280_310418496 : Covers 293641280 310418496 := covers_join region293641280_302029888 region302029888_310418496

private theorem region276864064_310418496 : Covers 276864064 310418496 := covers_join region276864064_293641280 region293641280_310418496

private theorem region247503936_310418496 : Covers 247503936 310418496 := covers_join region247503936_276864064 region276864064_310418496

private theorem region314612800_323001408 : Covers 314612800 323001408 := covers_join cert75 cert76

private theorem region310418496_323001408 : Covers 310418496 323001408 := covers_join cert74 region314612800_323001408

private theorem region323001408_331390016 : Covers 323001408 331390016 := covers_join cert77 cert78

private theorem region331390016_339778624 : Covers 331390016 339778624 := covers_join cert79 cert80

private theorem region323001408_339778624 : Covers 323001408 339778624 := covers_join region323001408_331390016 region331390016_339778624

private theorem region310418496_339778624 : Covers 310418496 339778624 := covers_join region310418496_323001408 region323001408_339778624

private theorem region339778624_348167232 : Covers 339778624 348167232 := covers_join cert81 cert82

private theorem region348167232_356555840 : Covers 348167232 356555840 := covers_join cert83 cert84

private theorem region339778624_356555840 : Covers 339778624 356555840 := covers_join region339778624_348167232 region348167232_356555840

private theorem region356555840_364944448 : Covers 356555840 364944448 := covers_join cert85 cert86

private theorem region364944448_373333056 : Covers 364944448 373333056 := covers_join cert87 cert88

private theorem region356555840_373333056 : Covers 356555840 373333056 := covers_join region356555840_364944448 region364944448_373333056

private theorem region339778624_373333056 : Covers 339778624 373333056 := covers_join region339778624_356555840 region356555840_373333056

private theorem region310418496_373333056 : Covers 310418496 373333056 := covers_join region310418496_339778624 region339778624_373333056

private theorem region247503936_373333056 : Covers 247503936 373333056 := covers_join region247503936_310418496 region310418496_373333056

private theorem region377527360_385915968 : Covers 377527360 385915968 := covers_join cert90 cert91

private theorem region373333056_385915968 : Covers 373333056 385915968 := covers_join cert89 region377527360_385915968

private theorem region385915968_394304576 : Covers 385915968 394304576 := covers_join cert92 cert93

private theorem region394304576_402693184 : Covers 394304576 402693184 := covers_join cert94 cert95

private theorem region385915968_402693184 : Covers 385915968 402693184 := covers_join region385915968_394304576 region394304576_402693184

private theorem region373333056_402693184 : Covers 373333056 402693184 := covers_join region373333056_385915968 region385915968_402693184

private theorem region402693184_411081792 : Covers 402693184 411081792 := covers_join cert96 cert97

private theorem region411081792_419470400 : Covers 411081792 419470400 := covers_join cert98 cert99

private theorem region402693184_419470400 : Covers 402693184 419470400 := covers_join region402693184_411081792 region411081792_419470400

private theorem region419470400_427859008 : Covers 419470400 427859008 := covers_join cert100 cert101

private theorem region427859008_436247616 : Covers 427859008 436247616 := covers_join cert102 cert103

private theorem region419470400_436247616 : Covers 419470400 436247616 := covers_join region419470400_427859008 region427859008_436247616

private theorem region402693184_436247616 : Covers 402693184 436247616 := covers_join region402693184_419470400 region419470400_436247616

private theorem region373333056_436247616 : Covers 373333056 436247616 := covers_join region373333056_402693184 region402693184_436247616

private theorem region440441920_448830528 : Covers 440441920 448830528 := covers_join cert105 cert106

private theorem region436247616_448830528 : Covers 436247616 448830528 := covers_join cert104 region440441920_448830528

private theorem region448830528_457219136 : Covers 448830528 457219136 := covers_join cert107 cert108

private theorem region457219136_465607744 : Covers 457219136 465607744 := covers_join cert109 cert110

private theorem region448830528_465607744 : Covers 448830528 465607744 := covers_join region448830528_457219136 region457219136_465607744

private theorem region436247616_465607744 : Covers 436247616 465607744 := covers_join region436247616_448830528 region448830528_465607744

private theorem region465607744_473996352 : Covers 465607744 473996352 := covers_join cert111 cert112

private theorem region473996352_482384960 : Covers 473996352 482384960 := covers_join cert113 cert114

private theorem region465607744_482384960 : Covers 465607744 482384960 := covers_join region465607744_473996352 region473996352_482384960

private theorem region482384960_490773568 : Covers 482384960 490773568 := covers_join cert115 cert116

private theorem region490773568_499162176 : Covers 490773568 499162176 := covers_join cert117 cert118

private theorem region482384960_499162176 : Covers 482384960 499162176 := covers_join region482384960_490773568 region490773568_499162176

private theorem region465607744_499162176 : Covers 465607744 499162176 := covers_join region465607744_482384960 region482384960_499162176

private theorem region436247616_499162176 : Covers 436247616 499162176 := covers_join region436247616_465607744 region465607744_499162176

private theorem region373333056_499162176 : Covers 373333056 499162176 := covers_join region373333056_436247616 region436247616_499162176

private theorem region247503936_499162176 : Covers 247503936 499162176 := covers_join region247503936_373333056 region373333056_499162176

private theorem region40000_499162176 : Covers 40000 499162176 := covers_join region40000_247503936 region247503936_499162176

private theorem region503356480_511745088 : Covers 503356480 511745088 := covers_join cert120 cert121

private theorem region499162176_511745088 : Covers 499162176 511745088 := covers_join cert119 region503356480_511745088

private theorem region511745088_520133696 : Covers 511745088 520133696 := covers_join cert122 cert123

private theorem region520133696_528522304 : Covers 520133696 528522304 := covers_join cert124 cert125

private theorem region511745088_528522304 : Covers 511745088 528522304 := covers_join region511745088_520133696 region520133696_528522304

private theorem region499162176_528522304 : Covers 499162176 528522304 := covers_join region499162176_511745088 region511745088_528522304

private theorem region528522304_536910912 : Covers 528522304 536910912 := covers_join cert126 cert127

private theorem region536910912_545299520 : Covers 536910912 545299520 := covers_join cert128 cert129

private theorem region528522304_545299520 : Covers 528522304 545299520 := covers_join region528522304_536910912 region536910912_545299520

private theorem region545299520_553688128 : Covers 545299520 553688128 := covers_join cert130 cert131

private theorem region553688128_562076736 : Covers 553688128 562076736 := covers_join cert132 cert133

private theorem region545299520_562076736 : Covers 545299520 562076736 := covers_join region545299520_553688128 region553688128_562076736

private theorem region528522304_562076736 : Covers 528522304 562076736 := covers_join region528522304_545299520 region545299520_562076736

private theorem region499162176_562076736 : Covers 499162176 562076736 := covers_join region499162176_528522304 region528522304_562076736

private theorem region566271040_574659648 : Covers 566271040 574659648 := covers_join cert135 cert136

private theorem region562076736_574659648 : Covers 562076736 574659648 := covers_join cert134 region566271040_574659648

private theorem region574659648_583048256 : Covers 574659648 583048256 := covers_join cert137 cert138

private theorem region583048256_591436864 : Covers 583048256 591436864 := covers_join cert139 cert140

private theorem region574659648_591436864 : Covers 574659648 591436864 := covers_join region574659648_583048256 region583048256_591436864

private theorem region562076736_591436864 : Covers 562076736 591436864 := covers_join region562076736_574659648 region574659648_591436864

private theorem region591436864_599825472 : Covers 591436864 599825472 := covers_join cert141 cert142

private theorem region599825472_608214080 : Covers 599825472 608214080 := covers_join cert143 cert144

private theorem region591436864_608214080 : Covers 591436864 608214080 := covers_join region591436864_599825472 region599825472_608214080

private theorem region608214080_616602688 : Covers 608214080 616602688 := covers_join cert145 cert146

private theorem region616602688_624991296 : Covers 616602688 624991296 := covers_join cert147 cert148

private theorem region608214080_624991296 : Covers 608214080 624991296 := covers_join region608214080_616602688 region616602688_624991296

private theorem region591436864_624991296 : Covers 591436864 624991296 := covers_join region591436864_608214080 region608214080_624991296

private theorem region562076736_624991296 : Covers 562076736 624991296 := covers_join region562076736_591436864 region591436864_624991296

private theorem region499162176_624991296 : Covers 499162176 624991296 := covers_join region499162176_562076736 region562076736_624991296

private theorem region629185600_637574208 : Covers 629185600 637574208 := covers_join cert150 cert151

private theorem region624991296_637574208 : Covers 624991296 637574208 := covers_join cert149 region629185600_637574208

private theorem region637574208_645962816 : Covers 637574208 645962816 := covers_join cert152 cert153

private theorem region645962816_654351424 : Covers 645962816 654351424 := covers_join cert154 cert155

private theorem region637574208_654351424 : Covers 637574208 654351424 := covers_join region637574208_645962816 region645962816_654351424

private theorem region624991296_654351424 : Covers 624991296 654351424 := covers_join region624991296_637574208 region637574208_654351424

private theorem region654351424_662740032 : Covers 654351424 662740032 := covers_join cert156 cert157

private theorem region662740032_671128640 : Covers 662740032 671128640 := covers_join cert158 cert159

private theorem region654351424_671128640 : Covers 654351424 671128640 := covers_join region654351424_662740032 region662740032_671128640

private theorem region671128640_679517248 : Covers 671128640 679517248 := covers_join cert160 cert161

private theorem region679517248_687905856 : Covers 679517248 687905856 := covers_join cert162 cert163

private theorem region671128640_687905856 : Covers 671128640 687905856 := covers_join region671128640_679517248 region679517248_687905856

private theorem region654351424_687905856 : Covers 654351424 687905856 := covers_join region654351424_671128640 region671128640_687905856

private theorem region624991296_687905856 : Covers 624991296 687905856 := covers_join region624991296_654351424 region654351424_687905856

private theorem region692100160_700488768 : Covers 692100160 700488768 := covers_join cert165 cert166

private theorem region687905856_700488768 : Covers 687905856 700488768 := covers_join cert164 region692100160_700488768

private theorem region700488768_708877376 : Covers 700488768 708877376 := covers_join cert167 cert168

private theorem region708877376_717265984 : Covers 708877376 717265984 := covers_join cert169 cert170

private theorem region700488768_717265984 : Covers 700488768 717265984 := covers_join region700488768_708877376 region708877376_717265984

private theorem region687905856_717265984 : Covers 687905856 717265984 := covers_join region687905856_700488768 region700488768_717265984

private theorem region717265984_725654592 : Covers 717265984 725654592 := covers_join cert171 cert172

private theorem region725654592_734043200 : Covers 725654592 734043200 := covers_join cert173 cert174

private theorem region717265984_734043200 : Covers 717265984 734043200 := covers_join region717265984_725654592 region725654592_734043200

private theorem region734043200_742431808 : Covers 734043200 742431808 := covers_join cert175 cert176

private theorem region742431808_750820416 : Covers 742431808 750820416 := covers_join cert177 cert178

private theorem region734043200_750820416 : Covers 734043200 750820416 := covers_join region734043200_742431808 region742431808_750820416

private theorem region717265984_750820416 : Covers 717265984 750820416 := covers_join region717265984_734043200 region734043200_750820416

private theorem region687905856_750820416 : Covers 687905856 750820416 := covers_join region687905856_717265984 region717265984_750820416

private theorem region624991296_750820416 : Covers 624991296 750820416 := covers_join region624991296_687905856 region687905856_750820416

private theorem region499162176_750820416 : Covers 499162176 750820416 := covers_join region499162176_624991296 region624991296_750820416

private theorem region755014720_763403328 : Covers 755014720 763403328 := covers_join cert180 cert181

private theorem region750820416_763403328 : Covers 750820416 763403328 := covers_join cert179 region755014720_763403328

private theorem region763403328_771791936 : Covers 763403328 771791936 := covers_join cert182 cert183

private theorem region771791936_780180544 : Covers 771791936 780180544 := covers_join cert184 cert185

private theorem region763403328_780180544 : Covers 763403328 780180544 := covers_join region763403328_771791936 region771791936_780180544

private theorem region750820416_780180544 : Covers 750820416 780180544 := covers_join region750820416_763403328 region763403328_780180544

private theorem region780180544_788569152 : Covers 780180544 788569152 := covers_join cert186 cert187

private theorem region788569152_796957760 : Covers 788569152 796957760 := covers_join cert188 cert189

private theorem region780180544_796957760 : Covers 780180544 796957760 := covers_join region780180544_788569152 region788569152_796957760

private theorem region796957760_805346368 : Covers 796957760 805346368 := covers_join cert190 cert191

private theorem region805346368_813734976 : Covers 805346368 813734976 := covers_join cert192 cert193

private theorem region796957760_813734976 : Covers 796957760 813734976 := covers_join region796957760_805346368 region805346368_813734976

private theorem region780180544_813734976 : Covers 780180544 813734976 := covers_join region780180544_796957760 region796957760_813734976

private theorem region750820416_813734976 : Covers 750820416 813734976 := covers_join region750820416_780180544 region780180544_813734976

private theorem region817929280_826317888 : Covers 817929280 826317888 := covers_join cert195 cert196

private theorem region813734976_826317888 : Covers 813734976 826317888 := covers_join cert194 region817929280_826317888

private theorem region826317888_834706496 : Covers 826317888 834706496 := covers_join cert197 cert198

private theorem region834706496_843095104 : Covers 834706496 843095104 := covers_join cert199 cert200

private theorem region826317888_843095104 : Covers 826317888 843095104 := covers_join region826317888_834706496 region834706496_843095104

private theorem region813734976_843095104 : Covers 813734976 843095104 := covers_join region813734976_826317888 region826317888_843095104

private theorem region843095104_851483712 : Covers 843095104 851483712 := covers_join cert201 cert202

private theorem region851483712_859872320 : Covers 851483712 859872320 := covers_join cert203 cert204

private theorem region843095104_859872320 : Covers 843095104 859872320 := covers_join region843095104_851483712 region851483712_859872320

private theorem region859872320_868260928 : Covers 859872320 868260928 := covers_join cert205 cert206

private theorem region868260928_876649536 : Covers 868260928 876649536 := covers_join cert207 cert208

private theorem region859872320_876649536 : Covers 859872320 876649536 := covers_join region859872320_868260928 region868260928_876649536

private theorem region843095104_876649536 : Covers 843095104 876649536 := covers_join region843095104_859872320 region859872320_876649536

private theorem region813734976_876649536 : Covers 813734976 876649536 := covers_join region813734976_843095104 region843095104_876649536

private theorem region750820416_876649536 : Covers 750820416 876649536 := covers_join region750820416_813734976 region813734976_876649536

private theorem region880843840_889232448 : Covers 880843840 889232448 := covers_join cert210 cert211

private theorem region876649536_889232448 : Covers 876649536 889232448 := covers_join cert209 region880843840_889232448

private theorem region889232448_897621056 : Covers 889232448 897621056 := covers_join cert212 cert213

private theorem region897621056_906009664 : Covers 897621056 906009664 := covers_join cert214 cert215

private theorem region889232448_906009664 : Covers 889232448 906009664 := covers_join region889232448_897621056 region897621056_906009664

private theorem region876649536_906009664 : Covers 876649536 906009664 := covers_join region876649536_889232448 region889232448_906009664

private theorem region906009664_914398272 : Covers 906009664 914398272 := covers_join cert216 cert217

private theorem region914398272_922786880 : Covers 914398272 922786880 := covers_join cert218 cert219

private theorem region906009664_922786880 : Covers 906009664 922786880 := covers_join region906009664_914398272 region914398272_922786880

private theorem region922786880_931175488 : Covers 922786880 931175488 := covers_join cert220 cert221

private theorem region931175488_939564096 : Covers 931175488 939564096 := covers_join cert222 cert223

private theorem region922786880_939564096 : Covers 922786880 939564096 := covers_join region922786880_931175488 region931175488_939564096

private theorem region906009664_939564096 : Covers 906009664 939564096 := covers_join region906009664_922786880 region922786880_939564096

private theorem region876649536_939564096 : Covers 876649536 939564096 := covers_join region876649536_906009664 region906009664_939564096

private theorem region943758400_952147008 : Covers 943758400 952147008 := covers_join cert225 cert226

private theorem region939564096_952147008 : Covers 939564096 952147008 := covers_join cert224 region943758400_952147008

private theorem region952147008_960535616 : Covers 952147008 960535616 := covers_join cert227 cert228

private theorem region960535616_968924224 : Covers 960535616 968924224 := covers_join cert229 cert230

private theorem region952147008_968924224 : Covers 952147008 968924224 := covers_join region952147008_960535616 region960535616_968924224

private theorem region939564096_968924224 : Covers 939564096 968924224 := covers_join region939564096_952147008 region952147008_968924224

private theorem region968924224_977312832 : Covers 968924224 977312832 := covers_join cert231 cert232

private theorem region977312832_985701440 : Covers 977312832 985701440 := covers_join cert233 cert234

private theorem region968924224_985701440 : Covers 968924224 985701440 := covers_join region968924224_977312832 region977312832_985701440

private theorem region985701440_994090048 : Covers 985701440 994090048 := covers_join cert235 cert236

private theorem region994090048_1000119360 : Covers 994090048 1000119360 := covers_join cert237 cert238

private theorem region985701440_1000119360 : Covers 985701440 1000119360 := covers_join region985701440_994090048 region994090048_1000119360

private theorem region968924224_1000119360 : Covers 968924224 1000119360 := covers_join region968924224_985701440 region985701440_1000119360

private theorem region939564096_1000119360 : Covers 939564096 1000119360 := covers_join region939564096_968924224 region968924224_1000119360

private theorem region876649536_1000119360 : Covers 876649536 1000119360 := covers_join region876649536_939564096 region939564096_1000119360

private theorem region750820416_1000119360 : Covers 750820416 1000119360 := covers_join region750820416_876649536 region876649536_1000119360

private theorem region499162176_1000119360 : Covers 499162176 1000119360 := covers_join region499162176_750820416 region750820416_1000119360

private theorem region40000_1000119360 : Covers 40000 1000119360 := covers_join region40000_499162176 region499162176_1000119360

end SevenDigits

theorem OMA.solution : OMA.R_oeis_a131615_R1.H1 := by
  intro k lo hi
  exact SevenDigits.region40000_1000119360 k lo (by omega)

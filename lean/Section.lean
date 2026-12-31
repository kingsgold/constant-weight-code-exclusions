import Init

namespace Section

theorem planeCap (t : Nat) (pencil : 44+4*t ≤ 5*13) : t≤5 := by omega
theorem lineCap (t : Nat) (pencil : 44+20*t ≤ 21*5) : t≤3 := by omega

theorem doublePoint (a b : Nat) (first : 10*a+11*b=42*21)
    (second : 45*a+55*b=861*5) : False := by omega

theorem singleton (x y z : Nat) (sites : x+y+z=21) (slots : y+2*z=41) :
    x=0 ∧ y=1 ∧ z=20 := by omega

theorem sectionSize (ones twos : Nat) (sites : ones+twos=5) (unique : ones≤1) :
    (ones=0 ∧ 3+ones+2*twos=13) ∨ (ones=1 ∧ 3+ones+2*twos=12) := by omega

theorem collinear (a b k : Nat) (count : a+b=286) (planes : k=5*a+b) :
    k=286+4*a := by omega

theorem replace (kept lost extra : Nat)
    (base : kept+lost=46) (code : kept+extra=44) :
    lost=2+extra := by omega

-- Two bit planes encode the coefficients of 1 and w, with w^2 = 1+w.
abbrev Bits := Nat × Nat

def scale (p : Bits) (a : Nat) : Bits :=
  match a%4 with
  | 0 => (0,0)
  | 1 => p
  | 2 => (p.2,p.1 ^^^ p.2)
  | _ => (p.1 ^^^ p.2,p.1)

def plus (x y : Bits) : Bits := (x.1 ^^^ y.1,x.2 ^^^ y.2)

def encode (i : Nat) : Bits :=
  plus (scale (2841932868969,6980835187648) (i/1)) (
  plus (scale (6512624314178,10237185766504) (i/4)) (
  plus (scale (7104494778764,9312445152768) (i/16)) (
  plus (scale (17043487211504,17591112302592) (i/64)) (
  (scale (17592186028032,0) (i/256))))))

def weight (i : Nat) : Nat :=
  let p := encode i
  let x := p.1 ||| p.2
  let a := x - ((x >>> 1) &&& 0x555555555555)
  let b := (a &&& 0x333333333333) + ((a >>> 2) &&& 0x333333333333)
  let c := (b+(b >>> 4)) &&& 0x0f0f0f0f0f0f
  ((c*0x010101010101) >>> 40) &&& 255

def ok (i : Nat) : Bool := decide (30≤weight i)

def chunk (lo : Nat) : Bool :=
  (List.range 32).all fun off => (lo+off==0) || ok (lo+off)

def check : Bool := (List.range 32).all fun j => chunk (32*j)

theorem attained : weight 256 = 30 := by decide +kernel

theorem census : check = true := by decide +kernel

#print axioms attained

#print axioms planeCap
#print axioms lineCap
#print axioms doublePoint
#print axioms singleton
#print axioms sectionSize
#print axioms collinear
#print axioms replace
#print axioms census
-- The live [61,5,43] lower bound; the last shortened duplicate was punctured.
def word61 (i : Nat) : Bits :=
  plus (scale (99490434908216589,43127919646751026) (i/1)) (
  plus (scale (198980869816433178,86255830703567460) (i/4)) (
  plus (scale (397961739632866356,172511669997069512) (i/16)) (
  plus (scale (795923479265732712,345023331404204432) (i/64)) (
  (scale (1591846958531465424,690046671398343456) (i/256))))))

def weight61 (i : Nat) : Nat :=
  let p := word61 i
  let x := p.1 ||| p.2
  let a := x - ((x >>> 1) &&& 0x5555555555555555)
  let b := (a &&& 0x3333333333333333) + ((a >>> 2) &&& 0x3333333333333333)
  let c := (b+(b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((c*0x0101010101010101) >>> 56) &&& 255

def sweep61 : Bool :=
  (List.range 32).all fun h =>
    (List.range 32).all fun j =>
      (32*h+j==0) || decide (43≤weight61 (32*h+j))

theorem census61 : sweep61 = true := by decide +kernel
theorem attained61 : weight61 1 = 43 := by decide +kernel

-- The four-coordinate rank certificate is equality in a count of zero incidences.
theorem fourthMoment :
    677040 + 18720*5985 + 16380*2380 + 30240*715 = 677040*256 := by decide

theorem noExcess (mass excess : Nat)
    (count : mass=677040*256+excess) (sum : mass=173322240) : excess=0 := by omega

theorem twoLarge (a b c : Nat) (minA : 44≤a) (minB : 44≤b) (minC : 44≤c)
    (max : 128+a+b+c≤260) : a=44 ∧ b=44 ∧ c=44 ∧ 128+a+b+c=260 := by omega

theorem commonZeros (num : Nat) (need : 12≤num) (supply : num≤6) : False := by omega

-- The two moments have been evaluated at 65-z nonzero columns, z in {0,1,2,3}.
theorem minRays (z A B J R : Nat) (cap : B≤1) (active : 2≤z → B=0)
    (ord : (z=0 ∧ R=2496) ∨ (z=1 ∧ R=3264) ∨
           (z=2 ∧ R=4416) ∨ (z=3 ∧ R=5952))
    (mom : 32*A+192*B=R+128*J) :
    (z=0 → 72+4*J≤A) ∧ (z=1 → 96+4*J≤A) ∧
    (z=2 → 138+4*J≤A) ∧ (z=3 → 186+4*J≤A) := by omega

theorem hyperplaneBound (z a b c m : Nat) (mult : 1≤m)
    (sum : 2*a+b=65+16*(z+m)+3*c) (few : c≤1) (nonzero : z>0 → c=0)
    (support : 85*44+64*(m+z)≤64*65) :
    m+z≤6 ∧ (z=0 → a≤42+8*(m-1)) ∧ (0<z → a≤40+8*z+8*(m-1)) := by omega

theorem coverage0 (A J S : Nat) (sz : 72+4*J≤A) (slots : S≤2*J)
    (cover : 4*A≤252+8*S) : False := by omega

theorem coverage1 (A J S : Nat) (sz : 96+4*J≤A) (slots : S≤2*J)
    (cap : S≤20) (cover : 3*A≤240+8*S) : False := by omega

theorem coverage2 (A J S : Nat) (sz : 138+4*J≤A) (slots : S≤2*J)
    (cap : S≤12) (cover : 2*A≤224+8*S) : False := by omega

theorem overlap (a b u x y : Nat) (mass : 2*a+b=25+4*u)
    (rays : a+b≤21) (size : 2+x+y≤u) : 12+4*(x+y)≤a := by omega

theorem coverage3 (A J x y z t u : Nat) (sz : 186+4*J≤A)
    (slots : x+y+z≤J) (both : 12+4*(x+y)≤t) (also : 12+4*(x+z)≤u)
    (cover : A+t+u≤192+8*(x+y+z)) : False := by omega

theorem parallel (A J : Nat) (sz : 186+4*J≤A) (cover : A≤2*80) : False := by omega

theorem cap61 (s t : Nat) (plane : 61+4*s≤5*17) (line : 61+20*t≤21*6) :
    s≤6 ∧ t≤3 := by omega

theorem residual59 (i delta t : Nat) (deficit : delta+i=15)
    (localBound : 59+4*t+delta≤75) (atPoint : i>0 → 4+i≤5*t) :
    delta=0 ∨ delta=4 ∨ delta=15 := by omega

theorem double61 (a b : Nat) (first : 4*a+15*b=36) (second : 16*a+225*b=304) :
    False := by omega

theorem carrier (onLine offLine : Nat) (budget : onLine+offLine=5)
    (enough : 2≤onLine) (pencil : onLine<5 → 4≤offLine) : onLine=5 := by omega

theorem uniform (a b c d : Nat) (sum : a+b+c+d=48)
    (caps : a≤12 ∧ b≤12 ∧ c≤12 ∧ d≤12) :
    a=12 ∧ b=12 ∧ c=12 ∧ d=12 := by omega

#print axioms census61
#print axioms attained61
#print axioms fourthMoment
#print axioms noExcess
#print axioms twoLarge
#print axioms commonZeros
#print axioms minRays
#print axioms hyperplaneBound
#print axioms coverage0
#print axioms coverage1
#print axioms coverage2
#print axioms overlap
#print axioms coverage3
#print axioms parallel
#print axioms cap61
#print axioms residual59
#print axioms double61
#print axioms carrier
#print axioms uniform
end Section

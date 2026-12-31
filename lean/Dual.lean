import Init

namespace Dual

theorem grade (w d : Nat)
    (spectrum : w=0 ∨ w=256 ∨ w=128 ∨ w=192 ∨ w=160 ∨ w=176)
    (disjoint : d≤12) (radical : w=128 → d≤6) (point : w=160 → d≤1)
    (energy : 7*w≤752 ∨ 7*w≤592+48*d) : w=0 := by omega

theorem arcs (a : Nat) (count : 3*a=40) : False := by omega

theorem fourDiv (a b c d e t : Nat)
    (first : 2*a+4*b+8*c+12*d+16*e=612)
    (second : 4*a+16*b+64*c+144*d+256*e=4304)
    (third : 8*a+64*b+512*c+1728*d+4096*e+96*t=48768)
    (planes : a=0 ∨ 86≤a) (bound : t≤13*b)
    (empty : (d≤12 ∧ e=0) ∨ (e=1 ∧ d=0)) :
    a=0 ∧ b=37+3*d+8*e ∧ c+3*d+6*e=58 ∧ t+4*d+16*e=174 := by
  have ea : 4*b+3*a=148+12*d+32*e := by omega
  have eb : 8*c+24*d+48*e=464+a := by omega
  have ec : 4*t+a+16*d+64*e=696 := by omega
  have zero : a=0 := by
    rcases planes with h|h
    · exact h
    · have : 88≤a := by omega
      rcases empty with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  omega

theorem localMoment (u J : Nat) (bound : 2*u≤60)
    (corr : 10*(60-2*u)+36*(25+u)=5*300+16*J) : J=u := by omega

theorem fourLines (x y z c : Nat)
    (sites : x+y+z=21) (inc : y+2*z=20) (pairs : z=6)
    (doubles : c≤x) : x=7 ∧ y=8 ∧ 3+c≤10 := by omega

theorem eightLines (x y z v k l : Nat)
    (sites : x+y+z+v=21) (inc : y+2*z+3*v=40) (pairs : z+3*v=28)
    (tally : 3*v≤24) (marks : k≤1+x+l) (short : l≤y) (num : l<k) :
    k≤10 ∧ (k=10 → l=8) ∧ (k=9 → 7≤l) ∧
    (k=8 → 5≤l ∧ l≤7 ∧ (l=5 → v=7 ∧ x=2 ∧ y=5)) := by omega

-- Linear equations on plane frequencies; n_i counts nine-weight planes with i doubles.
def planeCounts (k r pairs triples n0 n1 n2 n3 n4 : Nat) : Prop :=
  n0+n1+n2+n3+n4=25+k ∧ n1+2*n2+3*n3+4*n4=13*k ∧
  n2+3*n3+6*n4+r=5*pairs ∧ n3+4*n4=triples

theorem kTen (n0 n1 n2 n3 n4 : Nat) (h : planeCounts 10 40 45 120 n0 n1 n2 n3 n4) :
    n2=5 ∧ n4=30 := by unfold planeCounts at h; omega

theorem kNine (r n0 n1 n2 n3 n4 : Nat) (lb : 63≤2*r)
    (h : planeCounts 9 r 36 84 n0 n1 n2 n3 n4) : False := by unfold planeCounts at h; omega

theorem kEight (r n0 n1 n2 n3 n4 : Nat) (lb : 40≤2*r)
    (h : planeCounts 8 r 28 56 n0 n1 n2 n3 n4) :
    (r=20 ∧ n0=1) ∨ (r=22 ∧ n0=0 ∧ n1=0 ∧ n2=4) := by
  unfold planeCounts at h
  have hz : 4*n0+n1+2*r=44 := by omega
  have hy : 6*n0+3*n1+n2+r=26 := by omega
  omega

theorem unital (a b : Nat) (first : a+2*b=12) (second : 3*a+10*b=36) : b=0 := by omega

theorem sixPlanes (z o t : Nat) (num : z+o+22=44) (inc : o+2*22=64)
    (single : 85+2*t+4*(z+4)=189) : z=2 ∧ t=40 := by omega

theorem radial (t : Nat) (inc : 40+6*10=84+4*t) : t=4 := by omega

theorem diagonal (l f g p : Nat) (count : f+g+p=13)
    (pairs : f+2*g+3*p+l=35) (triples : g+3*p=21) : f=2*(l-5) := by omega

theorem plain (h : Nat) (tri : 522≤8*61+2*h)
    (star : 4≤h → 1+4*h≤37) : False := by omega

theorem onePoint (h : Nat) (tri : 474≤6+48*7+12*8+3*h)
    (star : 4≤h → 1+4*h≤45) : False := by omega

theorem splitR (r n1 n2 n3 n4 : Nat)
    (count : n1+n2+n3+n4=35) (inc : n1+2*n2+3*n3+4*n4=108)
    (pairs : n2+3*n3+6*n4+r=140) (triples : n3+4*n4=56) :
    (r=19 ∧ n1=2 ∧ n2=1) ∨ (r=20 ∧ n1=0 ∧ n2=6) := by
  have low : n1+2*r=40 := by omega
  have high : 3*n1+n2+r=26 := by omega
  have hr : r=19 ∨ r=20 := by omega
  omega

theorem splitAt (f g p : Nat)
    (n : f+g+p=17) (i : f+2*g+3*p=35) (a : g+3*p=21) :
    f=2 := by omega

theorem threeMoments (p q r t : Nat) (n : p=61*85) (m : q=61*60*21)
    (l : r=61*60*59*5+96*t) :
    341*17=p+612 ∧ 341*17*17+q=33*p+4304 ∧
    341*17*17*17+48*q+96*t=817*p+r+48768 := by omega

theorem splits (d c a : Nat) (spectrum : c+3*d=58)
    (disjoint : 5*d≤61) (perPt : a≤5*6)
    (empty : c+d≤1+a+20) : 4≤d ∧ d≤12 ∧ 37≤a+2*d := by omega

#print axioms splitR
#print axioms splitAt
#print axioms threeMoments
#print axioms splits
#print axioms grade
#print axioms arcs
#print axioms fourDiv
#print axioms localMoment
#print axioms fourLines
#print axioms eightLines
#print axioms kTen
#print axioms kNine
#print axioms kEight
#print axioms unital
#print axioms sixPlanes
#print axioms radial
#print axioms diagonal
#print axioms plain
#print axioms onePoint
end Dual

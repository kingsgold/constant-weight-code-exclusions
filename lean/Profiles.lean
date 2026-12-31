import Init

namespace Profiles

-- Heights count occurrences of a coordinate. The pair slack has already
-- excluded heights outside 3..6; loss counts unordered uncovered pairs.
theorem counts52 (t f g s l : Nat) (length : t+f+g+s=52)
    (occ : 3*t+4*f+5*g+6*s=224) (pairs : 3*t+6*f+10*g+15*s+l=378) :
    t+s+l=2 ∧ g+2*s=16+t ∧ f+2*t=36+s := by omega

theorem row52 (t f g s l : Nat) (degree : t+f+g+s=8)
    (meet : 2*t+3*f+4*g+5*s+l=27) :
    g+2*s+l=3+t ∧ f+2*t=5+s+l := by omega

theorem uniqueSixAtPoint (t f g s l : Nat) (degree : t+f+g+s=8)
    (meet : 2*t+3*f+4*g+5*s+l=27) (noTriples : t=0) : s ≤ 1 := by omega

-- One six A: total degrees in five-lines on A vs its exterior.
-- A crossing leave endpoint has only two five-lines in total, even when
-- three of its columns miss A. Other exterior points have only two such slots.
theorem singleSixCut (t g l ta la inside outside : Nat)
    (budget : t+l=1) (fives : g=14+t) (tr : ta ≤ t) (miss : la ≤ l)
    (inSum : inside+la=6+ta) (outSum : inside+outside=5*g)
    (capacity : outside ≤ 4*inside+44) :
    (t=0 ∧ l=1 ∧ la=0 ∧ ta=0) ∨ (t=1 ∧ l=0 ∧ la=0 ∧ ta=1) := by omega

-- Outside A and B: let d,a,z count incidences meeting both, one, neither,
-- respectively, and use the final digit for the height. k is the test set size.
structure Slice (k : Nat) where
    d4 : Nat
    d5 : Nat
    a4 : Nat
    a5 : Nat
    z4 : Nat
    z5 : Nat
    degree : d4+d5+a4+a5+z4+z5=8*k
    meet : 2*(d4+d5)+a4+a5=12*k
    five : d5+a5+z5=3*k

theorem cutIdentity (k : Nat) (p : Slice k) :
    p.a4+2*p.z4+p.z5=k+p.d5 := by
  have := p.degree
  have := p.meet
  have := p.five
  omega

-- The two residual lines avoid both A and B. If one is a four, use its
-- points. Otherwise use the three exterior points of a shared five-line.
theorem doubleSixCut (d4 d5 a4 a5 z4 z5 : Nat)
    (grid : d4+d5=36) (touch : 2*(d4+d5)+a4+a5=84)
    (length : d4+d5+a4+a5+z4+z5=50)
    (insideFive : 2*d5+a5=12) (allFive : d5+a5+z5=12)
    (residual : 0<z4 → ∃ p : Slice 4, 4≤p.z4 ∧ p.d5≤d5)
    (shared : 0<d5 → ∃ p : Slice 3, 3≤p.d5 ∧ p.a4+2≤a4 ∧ p.z4≤z4 ∧ p.z5≤z5) : False := by
  by_cases hz : 0<z4
  · obtain ⟨p, h1, h2⟩ := residual hz
    have := cutIdentity 4 p
    omega
  · obtain ⟨p, h1, h2, h3, h4⟩ := shared (by omega)
    have := cutIdentity 3 p
    omega

-- Summed on any triple: at most one meeting per six-line or leave edge.
-- Summed on any six (after excluding triples): at most one per four-line.
theorem shape53 (t f g s l : Nat) (length : t+f+g+s=53)
    (occ : 3*t+4*f+5*g+6*s=256) (pairs : 3*t+6*f+10*g+15*s+l=496)
    (triple : 0<t → ∃ a b c r : Nat, 3≤a ∧ c≤s ∧ r≤l ∧ 2*a+b=3+r+c)
    (six : t=0 → 0<s → ∃ b c r : Nat, b≤f ∧ 6≤c ∧ b=6+r+c) :
    t=0 ∧ s=0 ∧ l=2 ∧ f=9 ∧ g=44 := by
  have nt : t=0 := by
    by_cases h : 0<t
    · obtain ⟨a,b,c,r,ha,hc,hr,he⟩ := triple h
      omega
    · omega
  by_cases hs : 0<s
  · obtain ⟨b,c,r,hb,hc,he⟩ := six nt hs
    omega
  · omega

theorem row53 (t f g s l : Nat) (degree : t+f+g+s=8)
    (meet : 2*t+3*f+4*g+5*s+l=31) : 2*t+f=1+l+s := by omega

-- In a row-fixed-point-free involution, a fixed line contains whole pairs.
-- Every pair outside fixed fours is itself a missing edge. The 2t endpoints
-- each require two moving fours, whose pairwise intersections have size ≤1.
theorem paired53 (fixed movingPairs t : Nat)
    (cols : fixed+2*movingPairs=9) (rows : 2*fixed+t=16) (leave : t≤2)
    (linear : movingPairs=1 → 2*t≤1) : False := by omega

-- A moved pair sees at most three fixed rows in its one possible fixed
-- column, at most one in each remaining column and at most one via a gap.
theorem fixedCap (f remaining together missing moving : Nat)
    (parity : f+2*moving=32) (slots : remaining≤8)
    (anchor : remaining=8 ∨ remaining=7) (whole : remaining=8 → together=0)
    (cap : together≤3) (cross : missing≤1) (seen : f≤remaining+together+missing) :
    f≤10 ∧ (f=10 → remaining=7 ∧ (together=3 ∨ (together=2 ∧ missing=1))) := by omega

-- If f=10, all 11 pairs are in fixed lines of type 2+2 or 2+3.
-- Each 2+2 needs two cross gaps. Pure lines on fixed rows have size 4 or 5.
theorem tenFixed (y z pure4 pure5 mov4 mov5 loss : Nat)
    (orbits : y+z=11) (budget : 2*y+loss≤2)
    (fixedPairs : y+3*z+6*pure4+10*pure5+loss=45)
    (fourParity : pure4+y+2*mov4=9) (fiveParity : pure5+z+2*mov5=44) : False := by omega

#print axioms counts52
#print axioms row52
#print axioms uniqueSixAtPoint
#print axioms singleSixCut
#print axioms cutIdentity
#print axioms doubleSixCut
#print axioms shape53
#print axioms row53
#print axioms paired53
#print axioms fixedCap
#print axioms tenFixed
end Profiles

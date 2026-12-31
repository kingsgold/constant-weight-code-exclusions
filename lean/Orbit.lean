import Init

namespace Orbit

-- hₛ = number of columns of height s, L = disjoint pairs.
theorem budget (x y z u L : Nat)
    (cell : (x+y+z+u = 52 ∧ 3*x+4*y+5*z+6*u = 224 ∧ 3*x+6*y+10*z+15*u+L = 378)
          ∨ (x+y+z+u = 53 ∧ 3*x+4*y+5*z+6*u = 256 ∧ 3*x+6*y+10*z+15*u+L = 496)) :
    x + u + L = 2 ∧ y ≤ 38 := by omega

theorem fourCap (x y z u L q : Nat) (len : x+y+z+u = 53)
    (wt : 3*x+4*y+5*z+6*u = 256)
    (pay : 3*x+6*y+10*z+15*u+L = 496) (orbits : 3*q ≤ y) :
    q ≤ 3 := by omega

-- A moving word on a fixed height-six column cannot use a second fixed column.
theorem doubleNeedsTwo (fours fives : Nat) (degree : fours+fives = 7)
    (pairs : 5+3*fours+4*fives = 31) : fours = 2 := by omega

theorem oneFour (fours fives : Nat) (degree : fours+fives = 8)
    (pairs : 3*fours+4*fives = 31) : fours = 1 := by omega

-- For f=5 and no purely fixed column, bᵢ counts triples with i fixed rows.
theorem noPure (b1 b2 b3 L high : Nat)
    (cost : b3 + L = 2) (covered : b2 + 3*b3 + L = 10)
    (slots : b1 + 2*b2 + 3*b3 = 10 + 3*high)
    (cycles : b1 + b2 + b3 ≤ 9)
    (low : 2*(5-high) ≤ 3*b3 + 2*L) :
    high = 2 ∧ b3 = 2 ∧ L = 0 := by omega

-- For two moving triples the three relative shifts partition nine pairs.
theorem quotientCap (one two three : Nat)
    (s0 : one ≤ 1) (s1 : two ≤ 1) (s2 : three ≤ 1) :
    one+two+three ≤ 3 := by omega

#print axioms budget
#print axioms fourCap
#print axioms doubleNeedsTwo
#print axioms oneFour
#print axioms noPure
#print axioms quotientCap
end Orbit

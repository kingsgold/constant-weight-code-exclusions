import Trade

namespace Trade

-- Actual pruning lemmas. The stronger external hypothesis in noTrade is not used.
theorem leaveCap (ds : List Nat) (m leave : Nat)
    (cell : (ds.length = 52 ∧ m = 28) ∨ (ds.length = 53 ∧ m = 32))
    (weight : ds.sum = 8 * m) (account : (ds.map pairs).sum + leave ≤ pairs m) :
    leave ≤ 2 := by
  have h := columns ds
  rcases cell with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ <;> unfold pairs at account h <;> omega

-- Every conflicting row must be dropped. All other exceptions are disjoint.
theorem poolCap (t conflict removedMiss retainedMiss leave : Nat)
    (r : t ≤ 4) (drop : conflict + removedMiss ≤ t)
    (miss : retainedMiss ≤ leave) (cap : leave ≤ 2) :
    conflict ≤ 4 ∧ conflict + removedMiss + retainedMiss ≤ 6 := by omega

def clean : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = 0 then 1 else 0) + clean xs

theorem cleanCount (xs : List Nat) : xs.length ≤ clean xs + xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons, clean]
    split <;> omega

-- The entries count disjoint retained rows for each new word.
theorem rootGate (xs : List Nat) (t leave : Nat) (growth : xs.length = t + 1)
    (cross : xs.sum ≤ leave) (cap : leave ≤ 2) : t - 1 ≤ clean xs := by
  have := cleanCount xs
  omega

#print axioms leaveCap
#print axioms poolCap
#print axioms cleanCount
#print axioms rootGate
end Trade

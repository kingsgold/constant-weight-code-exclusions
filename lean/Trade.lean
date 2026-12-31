import Init

namespace Trade

-- Counts only: the incidence identities and the external-row test are inputs.
def pairs (s : Nat) := s * (s - 1) / 2

theorem column (s : Nat) : 4 * s ≤ pairs s + 10 := by
  match s with
  | 0 | 1 | 2 | 3 | 4 => decide
  | k + 5 =>
    unfold pairs
    rw [show k + 5 - 1 = k + 4 by omega]
    simp only [Nat.add_mul, Nat.mul_add]
    omega

theorem columns (ds : List Nat) :
    4 * ds.sum ≤ (ds.map pairs).sum + 10 * ds.length := by
  induction ds with
  | nil => decide
  | cons s ds ih =>
    have := column s
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    omega

-- Each entry is the number of old rows meeting one new row other than once.
-- At most t of those exceptions can be removed from the baseline.
theorem cost (t : Nat) (bad : List Nat) (h : ∀ e ∈ bad, 5 ≤ e) :
    bad.length * (5 - t) ≤ (bad.map (fun e => e - t)).sum := by
  induction bad with
  | nil => simp
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem noTrade (ds bad : List Nat) (m t : Nat)
    (cell : (ds.length = 52 ∧ m = 28) ∨ (ds.length = 53 ∧ m = 32))
    (weight : ds.sum = 8 * m)
    (radius : t ≤ 4) (growth : bad.length = t + 1)
    (external : ∀ e ∈ bad, 5 ≤ e)
    (budget : (ds.map pairs).sum + (bad.map (fun e => e - t)).sum ≤ pairs m) :
    False := by
  have hc := columns ds
  have hl := cost t bad external
  rw [growth] at hl
  have cap : (bad.map (fun e => e - t)).sum ≤ 2 := by
    rcases cell with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ <;> unfold pairs at budget hc <;> omega
  have low : 5 ≤ (t + 1) * (5 - t) := by
    match t with
    | 0 | 1 | 2 | 3 | 4 => decide
    | _ + 5 => omega
  omega

#print axioms column
#print axioms columns
#print axioms cost
#print axioms noTrade
end Trade

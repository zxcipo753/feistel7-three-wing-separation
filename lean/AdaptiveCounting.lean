-- Counts marked tapes in an adaptive, fixed-depth uniform reveal tree.
-- Only indices 0,...,N-1 are branches. Nat indices avoid dependent casts.
namespace Feistel.Counting

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => prefixSum f k + f k

private theorem sum_le (f g : Nat → Nat) (k : Nat) :
    (∀ i, i < k → f i ≤ g i) → prefixSum f k ≤ prefixSum g k := by
  induction k with
  | zero => intro _; exact Nat.le_refl _
  | succ k ih =>
    intro h
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_succ _))))
      (h k (Nat.lt_succ_self _))

private theorem addMul (a b c : Nat) : (a+b)*c = a*c+b*c := by
  calc
    (a+b)*c = c*(a+b) := Nat.mul_comm _ _
    _ = c*a + c*b := Nat.mul_add _ _ _
    _ = a*c + b*c := by rw [Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mulAssoc (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change (a*b)*c+a*b = a*(b*c+b)
    rw [Nat.mul_add, ih]

private theorem sum_factor (f : Nat → Nat) (d k : Nat) :
    prefixSum (fun i => f i * d) k = prefixSum f k * d := by
  induction k with
  | zero => exact (Nat.zero_mul _).symm
  | succ k ih =>
    change prefixSum (fun i => f i * d) k + f k*d = (prefixSum f k + f k)*d
    rw [addMul, ih]

private theorem sum_add_const (f : Nat → Nat) (d k : Nat) :
    prefixSum (fun i => f i + d) k = prefixSum f k + k*d := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    simp only [prefixSum, ih, Nat.succ_mul]
    rw [← Nat.add_assoc (prefixSum f k + k*d) (f k) d,
      Nat.add_right_comm (prefixSum f k) (k*d) (f k), Nat.add_assoc]

inductive Tree (N : Nat) : Nat → Type
  | done : Tree N 0
  | step {t : Nat} (hit : Nat → Bool) (next : Nat → Tree N t) : Tree N (t+1)

def tickets (hit : Nat → Bool) (i : Nat) := if hit i then 1 else 0

-- A prefix may choose its own marked children and residual budget.
def Budget {N : Nat} : {t : Nat} → Tree N t → Nat → Prop
  | _, .done, _ => True
  | _, .step hit next, b => ∃ rest, prefixSum (tickets hit) N + rest ≤ b ∧
      ∀ i, i < N → Budget (next i) rest

def markedLeaves {N : Nat} : {t : Nat} → Tree N t → Nat
  | _, .done => 0
  | _, @Tree.step _ t hit next =>
    prefixSum (fun i => if hit i then N^t else markedLeaves (next i)) N

-- Every tape is equally likely. Dividing by N^(t+1) gives Pr[ever marked] ≤ b/N for N>0.
theorem adaptive_marked_tapes (N t : Nat) (tree : Tree N t) (b : Nat)
    (h : Budget tree b) : markedLeaves tree * N ≤ b * N^t := by
  induction tree generalizing b with
  | done =>
    rw [markedLeaves, Nat.zero_mul]
    exact Nat.zero_le _
  | @step t hit next ih =>
      obtain ⟨rest, charges, children⟩ := h
      let leaves := fun i => if hit i then N^t else markedLeaves (next i)
      have term (i : Nat) (hi : i < N) :
          leaves i * N ≤ tickets hit i * (N^t * N) + rest * N^t := by
        cases hv : hit i with
        | false =>
          dsimp only [leaves, tickets]
          rw [hv]
          change markedLeaves (next i) * N ≤ 0 * (N^t*N) + rest*N^t
          rw [Nat.zero_mul, Nat.zero_add]
          exact ih i rest (children i hi)
        | true =>
          dsimp only [leaves, tickets]
          rw [hv]
          change N^t*N ≤ 1 * (N^t*N) + rest*N^t
          rw [Nat.one_mul]
          exact Nat.le_add_right _ _
      calc
        markedLeaves (.step hit next) * N =
            prefixSum (fun i => leaves i * N) N := (sum_factor leaves N N).symm
        _ ≤ prefixSum (fun i => tickets hit i * (N^t * N) + rest * N^t) N := sum_le _ _ N term
        _ = prefixSum (tickets hit) N * (N^t*N) + N*(rest*N^t) := by
          rw [sum_add_const, sum_factor]
        _ = (prefixSum (tickets hit) N + rest) * N^(t+1) := by
          rw [Nat.pow_succ, addMul, Nat.mul_comm N (rest*N^t), mulAssoc rest (N^t) N]
        _ ≤ b * N^(t+1) := Nat.mul_le_mul_right _ charges

end Feistel.Counting

#print axioms Feistel.Counting.adaptive_marked_tapes

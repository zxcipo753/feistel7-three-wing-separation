-- Core Lean. The tape reader is a bounded adaptive computation.
namespace Feistel.Footprints

inductive Reader (K V O : Type) where
  | stop (result : O)
  | ask (key : K) (next : V → Reader K V O)

def execute {K V O} (tape : K → V) : Reader K V O → O × List (K × V)
  | .stop result => (result, [])
  | .ask k f =>
    let v := tape k
    let out := execute tape (f v)
    (out.1, (k,v)::out.2)

def agrees {K V} (tape : K → V) : List (K × V) → Prop
  | [] => True
  | (k,v)::rest => tape k = v ∧ agrees tape rest

-- Any extension of all cells read produces the same answer and full trace.
theorem cylinder_replay {K V O} (run : Reader K V O) (original other : K → V)
    (h : agrees other (execute original run).2) : execute other run = execute original run := by
  induction run with
  | stop => rfl
  | ask k next ih =>
    have hv : other k = original k := h.1
    have rest := ih (original k) h.2
    change ((execute other (next (other k))).1, (k,other k)::(execute other (next (other k))).2) = _
    rw [hv, rest]
    rfl

def Word : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Word n

def bxor : (n : Nat) → Word n → Word n → Word n
  | 0, _, _ => ()
  | n+1, (a,v), (b,w) => (a ^^ b,bxor n v w)

theorem undo_word (n : Nat) (x k : Word n) : bxor n (bxor n x k) k = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    obtain ⟨a,v⟩ := x
    obtain ⟨b,w⟩ := k
    change ((a ^^ b) ^^ b, bxor n (bxor n v w) w) = (a,v)
    rw [ih]; cases a <;> cases b <;> rfl

def forward {n} (f : Word n → Word n) (p : Word n × Word n) :=
  (p.2, bxor n p.1 (f p.2))
def backward {n} (f : Word n → Word n) (p : Word n × Word n) :=
  (bxor n p.2 (f p.1), p.1)

theorem step_cancel {n} (f : Word n → Word n) (p : Word n × Word n) :
    forward f (backward f p) = p ∧ backward f (forward f p) = p := by
  obtain ⟨u,v⟩ := p
  constructor
  · exact congrArg (fun a => (u,a)) (undo_word n v (f u))
  · exact congrArg (fun a => (a,v)) (undo_word n u (f v))

-- A centre row is uniquely identified by (x3,x4); x5 is fixed by F4.
def input {n} (a b c : Word n → Word n) (row : Word n × Word n) :=
  backward a (backward b (backward c row))
def output {n} (d e f g : Word n → Word n) (row : Word n × Word n) :=
  forward g (forward f (forward e (forward d row)))

theorem input_injective {n} (a b c : Word n → Word n) (s t : Word n × Word n)
    (h : input a b c s = input a b c t) : s = t := by
  have w := congrArg (fun x => forward c (forward b (forward a x))) h
  change forward c (forward b (forward a (backward a (backward b (backward c s))))) =
    forward c (forward b (forward a (backward a (backward b (backward c t))))) at w
  rw [(step_cancel a _).1, (step_cancel b _).1, (step_cancel c _).1,
      (step_cancel a _).1, (step_cancel b _).1, (step_cancel c _).1] at w
  exact w

theorem output_injective {n} (d e f g : Word n → Word n) (s t : Word n × Word n)
    (h : output d e f g s = output d e f g t) : s = t := by
  have w := congrArg (fun x => backward d (backward e (backward f (backward g x)))) h
  dsimp only [output] at w
  rw [(step_cancel g _).2, (step_cancel f _).2, (step_cancel e _).2, (step_cancel d _).2,
      (step_cancel g _).2, (step_cancel f _).2, (step_cancel e _).2, (step_cancel d _).2] at w
  exact w

-- Honest outer wings agree on the address of round four, independently
-- of the value sampled there. This statement holds for every word width.
theorem common_middle {n} (d e f g : Word n → Word n) (row : Word n × Word n) :
    (backward e (backward f (backward g (output d e f g row)))).1 = row.2 ∧
    (backward e (backward f (backward g (output d e f g row)))).2 =
      bxor n row.1 (d row.2) := by
  unfold output
  rw [(step_cancel g _).2, (step_cancel f _).2, (step_cancel e _).2]
  exact ⟨rfl,rfl⟩

def rightEncode {n} (e f g : Word n → Word n) (p : Word n × Word n) :=
  forward g (forward f (forward e p))
def rightDecode {n} (e f g : Word n → Word n) (p : Word n × Word n) :=
  backward e (backward f (backward g p))

-- The outputs with a particular middle address are in one-to-one
-- correspondence with a free n-bit word, for every choice of outer tables.
theorem middle_fiber {n} (e f g : Word n → Word n) (b : Word n) (y : Word n × Word n) :
    (rightDecode e f g y).1 = b ↔
    ∃ c, rightEncode e f g (b,c) = y ∧ ∀ v, rightEncode e f g (b,v) = y → v = c := by
  have de (p : Word n × Word n) : rightDecode e f g (rightEncode e f g p) = p := by
    unfold rightEncode rightDecode
    rw [(step_cancel g _).2,(step_cancel f _).2,(step_cancel e _).2]
  have en : rightEncode e f g (rightDecode e f g y) = y := by
    unfold rightEncode rightDecode
    rw [(step_cancel e _).1,(step_cancel f _).1,(step_cancel g _).1]
  constructor
  · intro h
    refine ⟨(rightDecode e f g y).2, ?_, ?_⟩
    · rw [←h]; exact en
    · intro v hv
      have eqv := congrArg (rightDecode e f g) hv
      rw [de] at eqv
      exact congrArg Prod.snd eqv
  · intro h
    obtain ⟨c,hc,_⟩ := h
    rw [←hc,de]

theorem word_comm (n : Nat) (a b : Word n) : bxor n a b = bxor n b a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x,u⟩ := a
    obtain ⟨y,v⟩ := b
    change (x ^^ y,bxor n u v)=(y ^^ x,bxor n v u)
    rw [ih u v]; cases x <;> cases y <;> rfl

theorem forced_wing {n} (l d v w : Word n) :
    bxor n l v = bxor n d w ↔ w = bxor n (bxor n l v) d := by
  constructor
  · intro h
    rw [h, word_comm n d w, undo_word]
  · intro h
    rw [h, word_comm n d _, undo_word]

-- The transposition used to compare a conditioned permutation with an
-- independent one fixes every output outside its two exceptional values.
def swapAt {V : Type} [DecidableEq V] (a b x : V) : V :=
  if x = a then b else if x = b then a else x

theorem swapAt_self {V : Type} [DecidableEq V] (a b : V) : swapAt a b a = b :=
  ite_eq_left rfl

theorem swapAt_away {V : Type} [DecidableEq V] (a b x : V) (ha : x ≠ a) (hb : x ≠ b) :
    swapAt a b x = x := by unfold swapAt; rw [ite_eq_right ha, ite_eq_right hb]

theorem swapAt_involution {V : Type} [DecidableEq V] (a b x : V) :
    swapAt a b (swapAt a b x) = x := by
  by_cases ha : x = a
  · subst x
    rw [swapAt_self]
    by_cases same : b = a
    · subst b; exact swapAt_self a a
    · unfold swapAt; rw [ite_eq_right same, ite_eq_left rfl]
  · by_cases hb : x = b
    · subst x
      have h : swapAt a b b = a := by unfold swapAt; rw [ite_eq_right ha, ite_eq_left rfl]
      rw [h, swapAt_self]
    · rw [swapAt_away a b x ha hb, swapAt_away a b x ha hb]

-- A retained record is either public or born with a committed row. The
-- external path-completion suffix covers the former, even for inverse calls.
theorem journal_rows {R P : Type} (row : R → Prop) (external kept : P → Prop) (pair : R → P)
    (injective : ∀ a b, pair a = pair b → a = b)
    (committed : ∀ a, row a → kept (pair a))
    (origin : ∀ p, kept p → external p ∨ ∃ a, row a ∧ pair a = p)
    (suffix : ∀ p, external p → ∃ a, row a ∧ pair a = p) (p : P) :
    kept p ↔ ∃ a, row a ∧ pair a = p ∧ ∀ b, row b → pair b = p → b = a := by
  constructor
  · intro hp
    have existsRow : ∃ a, row a ∧ pair a = p := (origin p hp).elim (suffix p) id
    obtain ⟨a, ha, he⟩ := existsRow
    exact ⟨a, ha, he, fun b _ hb => injective b a (hb.trans he.symm)⟩
  · intro h
    obtain ⟨a, ha, he, _⟩ := h
    exact he ▸ committed a ha

private theorem addMul (a b c : Nat) : (a+b)*c = a*c+b*c := by
  calc
    _ = c*(a+b) := Nat.mul_comm _ _
    _ = c*a+c*b := Nat.mul_add _ _ _
    _ = _ := by rw [Nat.mul_comm c a, Nat.mul_comm c b]

def sumWords : (n : Nat) → (Word n → Nat) → Nat
  | 0, h => h ()
  | n+1, h => sumWords n (fun v => h (false,v)) + sumWords n (fun v => h (true,v))

def matchWeight : (n : Nat) → Word n → Word n → Nat → Nat
  | 0, _, _, k => k
  | n+1, (false,u), (false,v), k => matchWeight n u v k
  | n+1, (true,u), (true,v), k => matchWeight n u v k
  | _+1, (false,_), (true,_), _ => 0
  | _+1, (true,_), (false,_), _ => 0

theorem uniform_count (n k : Nat) : sumWords n (fun _ => k) = 2^n*k := by
  induction n with
  | zero => exact (Nat.one_mul k).symm
  | succ n ih =>
    change sumWords n (fun _ => k)+sumWords n (fun _ => k) = 2^(n+1)*k
    rw [ih, Nat.pow_succ, Nat.mul_succ (2^n) 1, Nat.mul_one, addMul]

theorem matching_count (n : Nat) (b : Word n) (k : Nat) :
    sumWords n (fun x => matchWeight n b x k) = k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨bit,v⟩ := b
    cases bit with
    | false =>
      change sumWords n (fun x => matchWeight n v x k) + sumWords n (fun _ => 0) = k
      rw [ih, uniform_count, Nat.mul_zero, Nat.add_zero]
    | true =>
      change sumWords n (fun _ => 0) + sumWords n (fun x => matchWeight n v x k) = k
      rw [ih, uniform_count, Nat.mul_zero, Nat.zero_add]

-- In coordinates of rightDecode, each first word has exactly N possible
-- second words. The matching row therefore occupies N of the N*N blocks.
theorem matching_blocks (n : Nat) (b : Word n) :
    sumWords n (fun x => matchWeight n b x (2^n)) = 2^n ∧
    sumWords n (fun _ => 2^n) = 2^n*2^n :=
  ⟨matching_count n b _,uniform_count _ _⟩

theorem bounded_probes (physical rows boundary q : Nat)
    (ledger : physical ≤ 10*rows+boundary) (hr : rows ≤ q*q) (hb : boundary ≤ 2*(q*q)) :
    physical ≤ 12*(q*q) := by
  have h := Nat.add_le_add (Nat.mul_le_mul_left 10 hr) hb
  rw [← addMul] at h
  exact Nat.le_trans ledger h

-- In a clean replay each ordinary selection installs one new cell; a fresh
-- material pair installs two other new cells. These counts do not overlap.
inductive Payment | word | pair
def tally : List Payment → Nat × Nat × Nat
  | [] => (0,0,0)
  | .word::xs => let (cells, words, pairs) := tally xs; (cells+1,words+1,pairs)
  | .pair::xs => let (cells, words, pairs) := tally xs; (cells+2,words,pairs+1)

theorem two_cell_ledger (xs : List Payment) :
    (tally xs).1 = (tally xs).2.1 + (tally xs).2.2*2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    generalize h : tally xs = v at ih ⊢
    obtain ⟨t,w,p⟩ := v
    change t = w+p*2 at ih
    cases a with
    | word =>
      change (tally xs).1+1 = ((tally xs).2.1+1)+(tally xs).2.2*2
      rw [h]; change t+1=(w+1)+p*2
      rw [ih, Nat.add_right_comm]
    | pair =>
      change (tally xs).1+2 = (tally xs).2.1+((tally xs).2.2+1)*2
      rw [h]; change t+2=w+(p+1)*2
      rw [ih, Nat.succ_mul, Nat.add_assoc]

def product : List Nat → Nat | [] => 1 | a::xs => a*product xs
def AtMost (m : Nat) : List Nat → Prop | [] => True | a::xs => a ≤ m ∧ AtMost m xs
theorem product_bound (m : Nat) (xs : List Nat) (h : AtMost m xs) :
    product xs ≤ m^xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons a xs ih =>
    change a * product xs ≤ m^(xs.length+1)
    rw [Nat.pow_succ, Nat.mul_comm (m^xs.length) m]
    exact Nat.mul_le_mul h.1 (ih h.2)

theorem projection_loses_coin {A Z : Type} (a : A) (u v : Z) (different : u ≠ v) :
    ((a,u) : A × Z).1 = (a,v).1 ∧ (a,u) ≠ (a,v) :=
  ⟨rfl, fun same => different (congrArg Prod.snd same)⟩

end Feistel.Footprints
#print axioms Feistel.Footprints.cylinder_replay
#print axioms Feistel.Footprints.undo_word
#print axioms Feistel.Footprints.step_cancel
#print axioms Feistel.Footprints.input_injective
#print axioms Feistel.Footprints.output_injective
#print axioms Feistel.Footprints.common_middle
#print axioms Feistel.Footprints.middle_fiber
#print axioms Feistel.Footprints.word_comm
#print axioms Feistel.Footprints.forced_wing
#print axioms Feistel.Footprints.swapAt_self
#print axioms Feistel.Footprints.swapAt_away
#print axioms Feistel.Footprints.swapAt_involution
#print axioms Feistel.Footprints.journal_rows
#print axioms Feistel.Footprints.bounded_probes
#print axioms Feistel.Footprints.uniform_count
#print axioms Feistel.Footprints.matching_count
#print axioms Feistel.Footprints.matching_blocks
#print axioms Feistel.Footprints.two_cell_ledger
#print axioms Feistel.Footprints.product_bound
#print axioms Feistel.Footprints.projection_loses_coin

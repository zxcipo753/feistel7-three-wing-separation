import Footprints
import AdaptiveCounting

namespace Feistel.MiddleCells
open Feistel.Footprints
open Feistel.Counting

def wordDec : (n : Nat) → DecidableEq (Word n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
    letI : DecidableEq (Word n) := wordDec n
    inferInstanceAs (DecidableEq (Bool × Word n))

theorem xor_cancel_r {n} {a b k : Word n} (h : bxor n a k = bxor n b k) : a=b := by
  have e := congrArg (fun z => bxor n z k) h
  rw [undo_word,undo_word] at e
  exact e

theorem xor_cancel_l {n} {a t u : Word n} (h : bxor n a t = bxor n a u) : t=u := by
  rw [word_comm n a t, word_comm n a u] at h
  exact xor_cancel_r h

theorem cross_word (n : Nat) (a t u : Word n) :
    bxor n (bxor n (bxor n a t) u) t = bxor n a u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := t
    obtain ⟨k,z⟩ := u
    change ((((i ^^ j) ^^ k) ^^ j),bxor n (bxor n (bxor n x y) z) y)=(i ^^ k,bxor n x z)
    rw [ih]; cases i <;> cases j <;> cases k <;> rfl

theorem rebracket (n : Nat) (a t u : Word n) :
    bxor n a (bxor n t u)=bxor n (bxor n a t) u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := t
    obtain ⟨k,z⟩ := u
    change ((i ^^ (j ^^ k)),bxor n x (bxor n y z))=(((i ^^ j) ^^ k),bxor n (bxor n x y) z)
    rw [ih]; cases i <;> cases j <;> cases k <;> rfl

-- Mixed outer inputs can reach an old centre only if their difference
-- belongs to the difference set of the protected centre addresses.
theorem mixed_exclusion {n} (s t a c : Word n)
    (isolated : bxor n s t ≠ bxor n c a) : bxor n s (bxor n t a) ≠ c := by
  intro h
  rw [rebracket] at h
  have v := congrArg (fun z => bxor n z a) h
  rw [undo_word] at v
  exact isolated v

inductive Reach {V : Type} (E : V → V → Prop) (x : V) : V → Prop
  | here : Reach E x x
  | step {y z} : Reach E x y → E y z → Reach E x z

-- Instantiate E by both orientations of the old undirected collar edges.
theorem retained_component {V : Type} {E : V → V → Prop} {C : V → Prop}
    (closed : ∀ u v, C u → E u v → C v) {x y} (hx : C x) (h : Reach E x y) : C y := by
  induction h with
  | here => exact hx
  | step _ e ih => exact closed _ _ ih e

theorem genuine_join {V : Type} {E G : V → V → Prop} {C : V → Prop} {x y : V}
    (closed : ∀ u v, C u → E u v → C v) (hx : C x) (hy : ¬ C y) (edge : G x y) :
    (¬ Reach E x y) ∧ Reach G x y :=
  ⟨fun before => hy (retained_component closed hx before), Reach.step Reach.here edge⟩

inductive PerReveal {N : Nat} : {t : Nat} → Tree N t → List Nat → Prop
  | done : PerReveal .done []
  | step {t : Nat} {hit : Nat → Bool} {next : Nat → Tree N t} {d : Nat} {ds : List Nat}
      (cap : prefixSum (tickets hit) N ≤ d) (rest : ∀ i, i < N → PerReveal (next i) ds) :
      PerReveal (.step hit next) (d::ds)

def budgetSum : List Nat → Nat | [] => 0 | h::hs => h + budgetSum hs

theorem sum_budget {N t : Nat} (run : Tree N t) (ds : List Nat) (localCap : PerReveal run ds) :
    Budget run (budgetSum ds) := by
  induction localCap with
  | done => trivial
  | @step t hit next d ds cap _ ih =>
    exact ⟨budgetSum ds, Nat.add_le_add_right cap _, fun i hi => ih i hi⟩

theorem three_path_isolation_bound (N : Nat) (run : Tree N 7)
    (localCap : PerReveal run [1,2,2,2,4,2,4]) : markedLeaves run * N ≤ 17 * N^7 :=
  adaptive_marked_tapes N 7 run 17 (sum_budget run [1,2,2,2,4,2,4] localCap)

-- A two-point set on each side works for every pair of middle values,
-- including equal ones. distinct supplies a second word for that case.
theorem rectangle {n} (a alt t u : Word n) (distinct : alt ≠ a) :
    ∃ a' c₀ c₁ : Word n, a' ≠ a ∧ c₀ ≠ c₁ ∧
      ∀ x, (x=a ∨ x=a') → ∀ v, (v=t ∨ v=u) →
        bxor n x v=c₀ ∨ bxor n x v=c₁ := by
  letI : DecidableEq (Word n) := wordDec n
  by_cases equal : t=u
  · subst u
    refine ⟨alt, bxor n a t, bxor n alt t, distinct, fun h => distinct (xor_cancel_r h).symm, ?_⟩
    intro x hx v hv
    have ev : v=t := Or.elim hv id id
    subst v
    rcases hx with hx|hx
    · exact Or.inl (congrArg (fun k => bxor n k t) hx)
    · exact Or.inr (congrArg (fun k => bxor n k t) hx)
  · let a' := bxor n (bxor n a t) u
    have e : bxor n a' t=bxor n a u := cross_word n a t u
    have diff : a' ≠ a := by
      intro h
      rw [h] at e
      exact equal (xor_cancel_l e)
    refine ⟨a', bxor n a t, bxor n a u, diff, fun h => equal (xor_cancel_l h), ?_⟩
    intro x hx v hv
    rcases hx with hx|hx <;> rcases hv with hv|hv <;> rw [hx,hv]
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr e
    · exact Or.inl (undo_word n (bxor n a t) u)

def Occ {α : Type} (x : α) : List α → Prop
  | [] => False
  | y::ys => x=y ∨ Occ x ys

def NoReuse {α : Type} : List α → Prop
  | [] => True
  | x::xs => (¬ Occ x xs) ∧ NoReuse xs

private def cut {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y::ys => if y=x then ys else y::cut x ys

private theorem cut_size {α : Type} [DecidableEq α] (x : α) (ys : List α) (h : Occ x ys) :
    (cut x ys).length+1=ys.length := by
  induction ys with
  | nil => exact False.elim h
  | cons y ys ih =>
    by_cases e : y=x
    · rw [cut,ite_eq_left e]; rfl
    · have tail := h.elim (fun z => False.elim (e z.symm)) id
      rw [cut,ite_eq_right e]
      exact congrArg Nat.succ (ih tail)

private theorem other_survives {α : Type} [DecidableEq α] {x z : α} (ne : z ≠ x) (ys : List α)
    (h : Occ z ys) : Occ z (cut x ys) := by
  induction ys with
  | nil => exact False.elim h
  | cons y ys ih =>
    by_cases e : y=x
    · rw [cut,ite_eq_left e]
      exact h.elim (fun z_y => False.elim (ne (z_y.trans e))) id
    · rw [cut,ite_eq_right e]
      exact h.elim Or.inl (fun htail => Or.inr (ih htail))

-- Constructive pigeonhole inequality, including covers with repeated entries.
theorem capacity {α : Type} [DecidableEq α] (debits cover : List α) (h : NoReuse debits)
    (inside : ∀ z, Occ z debits → Occ z cover) : debits.length ≤ cover.length := by
  induction debits generalizing cover with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have tail : ∀ z, Occ z xs → Occ z (cut x cover) := by
      intro z hz
      have nz : z ≠ x := by
        intro same
        subst z
        exact h.1 hz
      exact other_survives nz cover (inside z (Or.inr hz))
    have bound := Nat.succ_le_succ (ih (cut x cover) h.2 tail)
    change xs.length+1 ≤ (cut x cover).length+1 at bound
    rw [cut_size x cover (inside x (Or.inl rfl))] at bound
    exact bound

def OnRow {n} (f : Word n → Word n) (x b : Word n) (k : Nat × Word n) :=
  k=(3,x) ∨ k=(4,b) ∨ k=(5,bxor n x (f b))

-- The four rows are indexed by the two distinct x's and the two distinct b's.
-- Each endpoint is unique by Footprints.input_injective / output_injective.
theorem middle_capacity {n} (a alt b₀ b₁ : Word n) (f : Word n → Word n)
    (ha : alt ≠ a) (hb : b₀ ≠ b₁) :
    ∃ a' : Word n, a' ≠ a ∧ (a,b₀) ≠ (a,b₁) ∧
      ∀ debits : List (Nat × Word n), NoReuse debits →
      (∀ k, Occ k debits → ∃ x b, (x=a ∨ x=a') ∧ (b=b₀ ∨ b=b₁) ∧ OnRow f x b k) →
      debits.length ≤ 6 := by
  obtain ⟨a',c₀,c₁,da,_,images⟩ := rectangle a alt (f b₀) (f b₁) ha
  refine ⟨a',da,(fun eq => hb (congrArg Prod.snd eq)),?_⟩
  intro debits fresh owned
  let cover : List (Nat × Word n) := [(3,a),(3,a'),(4,b₀),(4,b₁),(5,c₀),(5,c₁)]
  letI : DecidableEq (Word n) := wordDec n
  apply capacity debits cover fresh
  intro k hk
  obtain ⟨x,b,hx,hb',on⟩ := owned k hk
  rcases on with h|h|h
  · subst k
    rcases hx with hx|hx <;> subst x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · subst k
    rcases hb' with h|h <;> subst b
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · have hv := images x hx (f b) (hb'.elim (fun e => Or.inl (congrArg f e)) (fun e => Or.inr (congrArg f e)))
    rcases hv with value|value <;> rw [value] at h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

theorem four_debits_fail {n} (a alt b₀ b₁ : Word n) (f : Word n → Word n)
    (ha : alt ≠ a) (hb : b₀ ≠ b₁) :
    ∃ a' : Word n, a' ≠ a ∧ ∀ debits : List (Nat × Word n), NoReuse debits →
      (∀ k, Occ k debits → ∃ x b, (x=a ∨ x=a') ∧ (b=b₀ ∨ b=b₁) ∧ OnRow f x b k) →
      debits.length ≠ 8 := by
  obtain ⟨a',da,_,bound⟩ := middle_capacity a alt b₀ b₁ f ha hb
  refine ⟨a',da,?_⟩
  intro debits fresh sub h
  have b := bound debits fresh sub
  rw [h] at b
  exact (of_decide_eq_true (rfl : decide (¬ 8 ≤ 6)=true)) b

-- Pointwise identity needed when omitting unregistered permutation probes.
theorem registered_edges {K V : Type} (π : K → V) (L : K → Prop) (R : V → Prop)
    (J : K → V → Prop) (truePair : ∀ a b, J a b → π a=b)
    (covered : ∀ a b, L a → R b → π a=b → J a b) (a : K) (b : V) :
    (L a ∧ R b ∧ π a=b) ↔ (L a ∧ R b ∧ J a b) :=
  ⟨fun h => ⟨h.1,h.2.1,covered a b h.1 h.2.1 h.2.2⟩,
   fun h => ⟨h.1,h.2.1,truePair a b h.2.2⟩⟩

-- A fresh wing vertex sees no graph edge when every registered collar is
-- the collar of an already public centre row.
theorem fresh_vertex_isolated {X Y : Type} (edge : X → Y → Prop)
    (seenL : X → Prop) (seenR : Y → Prop)
    (completed : ∀ x y, edge x y → seenL x ∧ seenR y) :
    (∀ x, (¬seenL x) → ∀ y, ¬edge x y) ∧
    (∀ y, (¬seenR y) → ∀ x, ¬edge x y) :=
  ⟨fun x hx y h => hx (completed x y h).1, fun y hy x h => hy (completed x y h).2⟩

-- Counting two single-edge components with the same F4 requirement.
-- K=N-1. Counts are per first root after integrating the random F4 table,
-- in a common unit for the two specified root values.
theorem equal_label_counts (K : Nat) : (K+1)+K = 2*K+1 := by
  rw [Nat.add_right_comm, Nat.two_mul]

theorem sum_words_add (n : Nat) (f g : Word n → Nat) :
    sumWords n (fun x => f x + g x) = sumWords n f + sumWords n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let f₀ := fun v => f (false,v)
    let f₁ := fun v => f (true,v)
    let g₀ := fun v => g (false,v)
    let g₁ := fun v => g (true,v)
    change sumWords n (fun v => f₀ v+g₀ v) + sumWords n (fun v => f₁ v+g₁ v) =
      (sumWords n f₀+sumWords n f₁)+(sumWords n g₀+sumWords n g₁)
    rw [ih f₀ g₀, ih f₁ g₁, Nat.add_assoc, Nat.add_left_comm (sumWords n g₀),
      ← Nat.add_assoc]

theorem weight_same (n : Nat) (b : Word n) (w : Nat) : matchWeight n b b w=w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i,v⟩ := b
    cases i <;> exact ih v

theorem weight_different (n : Nat) (a b : Word n) (ne : a ≠ b) (w : Nat) :
    matchWeight n a b w=0 := by
  induction n with
  | zero => cases a; cases b; exact False.elim (ne rfl)
  | succ n ih =>
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    cases i <;> cases j
    · exact ih x y (fun h => ne (congrArg (fun z => (false,z)) h))
    · rfl
    · rfl
    · exact ih x y (fun h => ne (congrArg (fun z => (true,z)) h))

-- Fix the first middle address. In units of the off-diagonal mass, there
-- is one completion weight per second address, plus N-1 at the shared one.
theorem two_component_weights (n : Nat) (first : Word n) :
    sumWords n (fun x => 1+matchWeight n first x (2^n-1)) = 2^n+(2^n-1) ∧
    sumWords n (fun x => matchWeight n first x (2^n)) = 2^n := by
  constructor
  · rw [sum_words_add n (fun _ => 1) (fun x => matchWeight n first x (2^n-1)),
       uniform_count, matching_count, Nat.mul_one]
  · exact matching_count n first (2^n)

-- Among bijections between two equally large residual sets, fixing k
-- distinct compatible pairs leaves a factorial of the unused size.
def fact : Nat → Nat | 0 => 1 | n+1 => (n+1)*fact n
def falling (size : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => size * falling (size-1) k

private theorem reassociate (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change a*b*c+a*b=a*(b*c+b)
    rw [Nat.mul_add,ih]

theorem completion_factor (unused k : Nat) :
    fact (unused+k) = falling (unused+k) k * fact unused := by
  induction k with
  | zero => exact (Nat.one_mul (fact unused)).symm
  | succ k ih =>
    change (unused+k+1)*fact (unused+k) = ((unused+k+1)*falling (unused+k) k)*fact unused
    rw [ih,reassociate]

theorem guard_query_cap (base new q : Nat) (hb : base ≤ 12*(q*q)) (hg : new ≤ q*q) :
    base+new ≤ 13*(q*q) := by
  have h := Nat.add_le_add hb hg
  rw [Nat.succ_mul 12]
  exact h

end Feistel.MiddleCells

#print axioms Feistel.MiddleCells.xor_cancel_r
#print axioms Feistel.MiddleCells.xor_cancel_l
#print axioms Feistel.MiddleCells.cross_word
#print axioms Feistel.MiddleCells.rebracket
#print axioms Feistel.MiddleCells.mixed_exclusion
#print axioms Feistel.MiddleCells.retained_component
#print axioms Feistel.MiddleCells.genuine_join
#print axioms Feistel.MiddleCells.sum_budget
#print axioms Feistel.MiddleCells.three_path_isolation_bound
#print axioms Feistel.MiddleCells.rectangle
#print axioms Feistel.MiddleCells.capacity
#print axioms Feistel.MiddleCells.middle_capacity
#print axioms Feistel.MiddleCells.four_debits_fail
#print axioms Feistel.MiddleCells.registered_edges
#print axioms Feistel.MiddleCells.fresh_vertex_isolated
#print axioms Feistel.MiddleCells.equal_label_counts
#print axioms Feistel.MiddleCells.sum_words_add
#print axioms Feistel.MiddleCells.weight_same
#print axioms Feistel.MiddleCells.weight_different
#print axioms Feistel.MiddleCells.two_component_weights
#print axioms Feistel.MiddleCells.completion_factor
#print axioms Feistel.MiddleCells.guard_query_cap

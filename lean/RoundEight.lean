import MiddleCells

namespace Feistel.Transcripts
open Feistel.Footprints Feistel.MiddleCells

abbrev W (n : Nat) := Word n
abbrev Block (n : Nat) := W n × W n
abbrev X {n} (a b : W n) := bxor n a b
abbrev RF (n : Nat) := W n → W n
local instance {n : Nat} : DecidableEq (W n) := wordDec n

def outside {n} (f g : RF n) (p : Block n) := forward g (forward f p)
def inside {n} (f g : RF n) (p : Block n) := backward f (backward g p)
def mid {n} (f g h : RF n) (p : Block n) := forward h (forward g (forward f p))
def invMid {n} (f g h : RF n) (p : Block n) := backward f (backward g (backward h p))

theorem collar_inverse {n} (f g : RF n) (p : Block n) :
    inside f g (outside f g p)=p ∧ outside f g (inside f g p)=p := by
  unfold inside outside
  rw [(step_cancel g _).2,(step_cancel f _).2,(step_cancel f _).1,(step_cancel g _).1]
  exact ⟨rfl,rfl⟩

theorem center_inverse {n} (f g h : RF n) (p : Block n) :
    invMid f g h (mid f g h p)=p ∧ mid f g h (invMid f g h p)=p := by
  unfold mid invMid
  rw [(step_cancel h _).2,(step_cancel g _).2,(step_cancel f _).2,
      (step_cancel f _).1,(step_cancel g _).1,(step_cancel h _).1]
  exact ⟨rfl,rfl⟩

def wrap {n} (f1 f2 f6 f7 : RF n) (q : Block n → Block n) (p : Block n) :=
  outside f6 f7 (q (outside f1 f2 p))
def unwrap {n} (f1 f2 f6 f7 : RF n) (p : Block n → Block n) (k : Block n) :=
  inside f6 f7 (p (inside f1 f2 k))

theorem equivalent_permutation_tapes {n} (f1 f2 f6 f7 : RF n) (q : Block n → Block n) (p : Block n) :
    unwrap f1 f2 f6 f7 (wrap f1 f2 f6 f7 q) p=q p ∧
    wrap f1 f2 f6 f7 (unwrap f1 f2 f6 f7 q) p=q p := by
  dsimp only [wrap,unwrap]
  rw [(collar_inverse f1 f2 _).2,(collar_inverse f6 f7 _).1,
      (collar_inverse f1 f2 _).1,(collar_inverse f6 f7 _).2]
  exact ⟨rfl,rfl⟩

theorem swap_xor {n} (x d y : W n) : bxor n (bxor n x d) y=bxor n (bxor n x y) d := by
  rw [← rebracket, word_comm n d y,rebracket]

-- Inverting the shifted output recovers the middle index of the second forward row.
theorem common_middle_index {n} (b h delta : W n) :
    X (X (X b h) delta) h=X b delta := cross_word _ _ _ _

theorem third_half {n} (f g h : RF n) (l a delta : W n) :
    let u := mid f g h (l,a)
    let v := mid f g h (X l delta,a)
    (invMid f g h (u.1,X u.2 delta)).2=X (X u.1 v.1) a := by
  dsimp only [mid,invMid,forward,backward,X]
  rw [cross_word,swap_xor l delta (f a)]
  generalize bxor n l (f a)=b
  generalize g b=t
  generalize g (bxor n b delta)=s
  change bxor n (bxor n a t) s=bxor n (bxor n (bxor n a t) (bxor n a s)) a
  rw [← rebracket n (bxor n a t) (bxor n a s) a,word_comm n a s,undo_word]

theorem coincident_near_forces_far {n} (f g h : RF n) (l a delta : W n)
    (eq : (mid f g h (l,a)).1=(mid f g h (X l delta,a)).1) :
    (mid f g h (X l delta,a)).2=X (mid f g h (l,a)).2 delta := by
  change X (X (X l delta) (f a)) (h (mid f g h (X l delta,a)).1) =
     X (X (X l (f a)) (h (mid f g h (l,a)).1)) delta
  rw [←eq]
  unfold X
  rw [swap_xor l delta (f a),swap_xor (bxor n l (f a)) delta]

private theorem mul_sum (x y z : Nat) : (x+y)*z=x*z+y*z := by
  rw [Nat.mul_comm (x+y) z,Nat.mul_add,Nat.mul_comm z x,Nat.mul_comm z y]

-- Total variation with equal-denominator mass vectors. The unnormalized
-- one-sided difference and common mass use constructive recursion.
def loss : Nat → Nat → Nat
  | 0,_ => 0
  | r+1,0 => r+1
  | r+1,s+1 => loss r s

def common : Nat → Nat → Nat
  | 0,_ => 0
  | _+1,0 => 0
  | r+1,s+1 => common r s+1

theorem common_and_loss (r s : Nat) : common r s+loss r s=r := by
  induction r generalizing s with
  | zero => cases s <;> rfl
  | succ r ih =>
    cases s with
    | zero => exact Nat.zero_add _
    | succ s =>
      change (common r s+1)+loss r s=r+1
      rw [Nat.add_right_comm,ih]

theorem loss_le_real (r s : Nat) : loss r s≤r := by
  calc
    _ ≤ common r s+loss r s := Nat.le_add_left _ _
    _ = r := common_and_loss r s

private theorem cancel_cost {x y : Nat} (k : Nat) (h : x+k≤y+k) : x≤y := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)

theorem scaled_leaf (d e r s : Nat) (h : r*d≤s*d+r*e) : loss r s * d≤r*e := by
  have aux (k : Nat) (m n : Nat) (hh : m*d≤n*d+k) : loss m n*d≤k := by
    induction m generalizing n with
    | zero => change 0*d≤_; rw [Nat.zero_mul]; exact Nat.zero_le _
    | succ m ih =>
      cases n with
      | zero => rw [Nat.zero_mul,Nat.zero_add] at hh; exact hh
      | succ n =>
        rw [Nat.succ_mul,Nat.succ_mul,Nat.add_right_comm] at hh
        exact ih n (cancel_cost d hh)
  exact aux (r*e) r s h

structure Leaf where
  real : Nat
  ideal : Nat
  good : Bool

def total (f : Leaf→Nat) : List Leaf → Nat
  | [] => 0
  | x::xs => f x+total f xs

theorem h_coefficient (d e : Nat) (xs : List Leaf)
    (lower : ∀ v, v ∈ xs → v.good=true → v.real*d≤v.ideal*d+v.real*e) :
    total (fun v=>loss v.real v.ideal) xs*d ≤
    total (fun v=>if v.good then 0 else v.real) xs*d+
    total (fun v=>if v.good then v.real else 0) xs*e := by
  induction xs with
  | nil => change 0*d≤0*d+0*e; exact Nat.le_add_right _ _
  | cons p ps ih =>
    have rest := ih (fun v hv=>lower v (.tail p hv))
    let b := fun v : Leaf=>if v.good then 0 else v.real
    let g := fun v : Leaf=>if v.good then v.real else 0
    have localLeaf : loss p.real p.ideal*d ≤ b p*d+g p*e := by
      cases h : p.good with
      | false =>
        dsimp only [b,g]; rw [h]; change _≤p.real*d+0*e
        rw [Nat.zero_mul,Nat.add_zero]
        exact Nat.mul_le_mul_right _ (loss_le_real _ _)
      | true =>
        dsimp only [b,g]; rw [h]; change _≤0*d+p.real*e
        rw [Nat.zero_mul,Nat.zero_add]
        exact scaled_leaf d e _ _ (lower p (.head _) h)
    change (loss p.real p.ideal+total _ ps)*d≤(b p+total b ps)*d+(g p+total g ps)*e
    rw [mul_sum,mul_sum,mul_sum]
    apply Nat.le_trans (Nat.add_le_add localLeaf rest)
    apply Nat.le_of_eq
    conv => lhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    conv => rhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem support_overlap (r s : Nat) (h : s≤r) : common r s=s := by
  induction r generalizing s with
  | zero => cases h; rfl
  | succ r ih =>
    cases s with
    | zero => rfl
    | succ s => exact congrArg Nat.succ (ih s (Nat.le_of_succ_le_succ h))


-- Each position of a Boolean deck is a different label. A true position
-- can be assigned to the next prescribed key. The other positions remain.
def enabled : List Bool → Nat
  | [] => 0
  | false::xs => enabled xs
  | true::xs => enabled xs+1

def pick (deck : List Bool) (pay : List Bool→Nat) : Nat :=
  match deck with
  | [] => 0
  | false::xs => pick xs (fun tail=>pay (false::tail))
  | true::xs => pay xs+pick xs (fun tail=>pay (true::tail))

theorem pick_positions (deck : List Bool) (pay : List Bool→Nat) (w : Nat)
    (constant : ∀ tail,enabled tail+1=enabled deck→pay tail=w) :
    pick deck pay=enabled deck*w := by
  induction deck generalizing pay with
  | nil => exact (Nat.zero_mul _).symm
  | cons b xs ih =>
    cases b with
    | false =>
      change pick xs (fun z=>pay (false::z))=enabled xs*w
      exact ih _ (fun z hz=>constant (false::z) hz)
    | true =>
      change pay xs+pick xs (fun z=>pay (true::z))=(enabled xs+1)*w
      rw [constant xs rfl, ih _ (fun z hz=>constant (true::z) (congrArg Nat.succ hz)),
          Nat.succ_mul,Nat.add_comm]

def fall (m : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => m*fall (m-1) k
def deals : Nat → List Bool → Nat
  | 0,_ => 1
  | k+1,deck => pick deck (fun tail=>deals k tail)

theorem without_replacement (k : Nat) (deck : List Bool) : deals k deck=fall (enabled deck) k := by
  induction k generalizing deck with
  | zero => rfl
  | succ k ih =>
    change pick deck (fun x=>deals k x)=enabled deck*fall (enabled deck-1) k
    apply pick_positions
    intro tail ht
    rw [ih,←ht,Nat.succ_sub_one]

theorem two_directed_assignments (masks₁ masks₂ : List Bool) (safe k : Nat)
    (h₁ : enabled masks₁=safe) (h₂ : enabled masks₂=safe) :
    deals k masks₁*deals k masks₂=fall safe k*fall safe k := by
  rw [without_replacement,without_replacement,h₁,h₂]

theorem word_sum_congr (n : Nat) (f g : W n→Nat) (same : ∀ x,f x=g x) :
    sumWords n f=sumWords n g := by
  induction n with
  | zero => exact same ()
  | succ n ih =>
    change sumWords n (fun t=>f (false,t))+sumWords n (fun t=>f (true,t))=_
    rw [ih _ _ (fun v=>same (false,v)),ih _ _ (fun v=>same (true,v))]
    rfl

def point {n} (x y : W n) : Nat := if x=y then 1 else 0
theorem one_word (n : Nat) (a : W n) : sumWords n (point a)=1 := by
  calc
    _ = sumWords n (fun x=>matchWeight n a x 1) := by
      apply word_sum_congr; intro x
      unfold point
      cases wordDec n a x with
      | isTrue h => rw [ite_eq_left h,h,weight_same]
      | isFalse h => rw [ite_eq_right h,weight_different _ _ _ h]
    _ = _ := matching_count _ _ _

def skipOne {n} (a x : W n) : Nat := if a=x then 0 else 1
def skipTwo {n} (a b x : W n) : Nat := if a=x then 0 else skipOne b x

theorem one_missing_word (n : Nat) (a : W n) : sumWords n (skipOne a)+1=2^n := by
  calc
    _ = sumWords n (fun x=>skipOne a x+point a x) := by
      rw [sum_words_add,one_word]
    _ = sumWords n (fun _=>1) := by
      apply word_sum_congr; intro x
      unfold skipOne point
      cases wordDec n a x with
      | isTrue h => rw [ite_eq_left h,ite_eq_left h]
      | isFalse h => rw [ite_eq_right h,ite_eq_right h]
    _ = _ := (uniform_count n 1).trans (Nat.mul_one _)

theorem two_missing_words (n : Nat) (a b : W n) (ne : a≠b) :
    sumWords n (skipTwo a b)+2=2^n := by
  have h : sumWords n (skipTwo a b)+1=sumWords n (skipOne b) := by
    calc
      _ = sumWords n (fun x=>skipTwo a b x+point a x) := by rw [sum_words_add,one_word]
      _ = _ := by
        apply word_sum_congr; intro x
        unfold skipTwo point
        cases wordDec n a x with
        | isTrue eq =>
          rw [ite_eq_left eq,ite_eq_left eq,←eq]
          unfold skipOne
          rw [ite_eq_right (fun e=>ne e.symm)]
        | isFalse diff => rw [ite_eq_right diff,ite_eq_right diff,Nat.add_zero]
  change (sumWords n (skipTwo a b)+1)+1=_
  rw [h,one_missing_word]

-- The six independent real cells on distinct near words have a triangular
-- bijection with the hidden b and the five public output/input words.
structure Six (n : Nat) where
  b : W n
  c : W n
  v : W n
  d : W n
  z : W n
  j : W n

def encodeSix {n} (l a delta : W n) (p : Six n) : Six n :=
  ⟨X l p.b,X a p.c,X a p.v,X p.b p.d,X (X p.b delta) p.z,X (X p.b delta) p.j⟩
def decodeSix {n} (l a delta : W n) (t : Six n) : Six n :=
  let b := X l t.b
  ⟨b,X a t.c,X a t.v,X b t.d,X (X b delta) t.z,X (X b delta) t.j⟩

private theorem undoL {n} (x y : W n) : X x (X x y)=y := by
  change bxor n x (bxor n x y)=y
  rw [word_comm n x (bxor n x y),word_comm n x y,undo_word]

theorem regular_tape_bijection {n} (l a delta : W n) (p : Six n) :
    decodeSix l a delta (encodeSix l a delta p)=p ∧ encodeSix l a delta (decodeSix l a delta p)=p := by
  cases p
  dsimp only [encodeSix,decodeSix]
  repeat rw [undoL]
  exact ⟨rfl,rfl⟩

theorem free_hidden_word (n : Nat) (leafMultiplicity : Nat) :
    sumWords n (fun _=>leafMultiplicity)=2^n*leafMultiplicity :=
  uniform_count n leafMultiplicity

-- Common-denominator interpolation tickets after the first output.  s is
-- N-2. There is one repeated-image leaf, s other outputs at that near word,
-- and N(N-1) outputs at all other near words.
def availableV (s : Nat) := 1+s+(s+2)*(s+1)
def availableK (s : Nat) := s+(s+2)*(s+1)
def bareTickets (s : Nat) := availableK s+s*s+((s+2)*(s+1))*(s+2)
def supportedTickets (s : Nat) := availableK s+((s+2)*(s+1))*(s+2)

theorem block_population (s : Nat) :
    availableV s+1=(s+2)*(s+2) ∧ availableK s+2=(s+2)*(s+2) := by
  unfold availableV availableK
  constructor <;> (conv => rhs; rw [Nat.mul_succ (s+2) (s+1)])
  · conv => lhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    conv => rhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    rw [← Nat.add_assoc 1 1]
  · conv => lhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    conv => rhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem supported_vs_equation (s : Nat) : supportedTickets s+s*s=bareTickets s := by
  unfold supportedTickets bareTickets
  rw [Nat.add_right_comm]

theorem supported_closed_form (s : Nat) : supportedTickets s+2=((s+2)*(s+2))*(s+2) := by
  unfold supportedTickets
  rw [Nat.add_right_comm,(block_population s).2]
  conv => rhs; rw [Nat.mul_succ (s+2) (s+1),mul_sum]
  conv => lhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  conv => rhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

-- The conditional difference kernel of one random Feistel round. The third
-- argument is a uniform word that is ignored at a repeated round address.
def zeroW : (n : Nat) → W n
  | 0 => ()
  | n+1 => (false,zeroW n)
def stepDiff {n} (s : Block n) (fresh : W n) : Block n :=
  (s.2,if s.2=zeroW n then s.1 else fresh)
def pathDiff {n} (x y u v w : W n) :=
  stepDiff (stepDiff (stepDiff (x,y) u) v) w

theorem two_same_kernel {n} (x u v w : W n) (hx : x≠zeroW n) :
    pathDiff x (zeroW n) u v w=if v=zeroW n then (zeroW n,x) else (v,w) := by
  unfold pathDiff stepDiff
  dsimp only
  rw [ite_eq_left (Eq.refl (zeroW n)),ite_eq_right hx]
  cases wordDec n v (zeroW n) with
  | isTrue h => rw [ite_eq_left h,ite_eq_left h,h]
  | isFalse h => rw [ite_eq_right h,ite_eq_right h]

theorem two_different_kernel {n} (x y u v w : W n) (hy : y≠zeroW n) :
    pathDiff x y u v w=if u=zeroW n then (y,w) else
      if v=zeroW n then (zeroW n,u) else (v,w) := by
  unfold pathDiff stepDiff
  dsimp only
  rw [ite_eq_right hy]
  cases wordDec n u (zeroW n) with
  | isTrue h => rw [ite_eq_left h,ite_eq_left h,ite_eq_right hy]
  | isFalse h =>
    rw [ite_eq_right h,ite_eq_right h]
    cases wordDec n v (zeroW n) with
    | isTrue hv => rw [ite_eq_left hv,ite_eq_left hv,hv]
    | isFalse hv => rw [ite_eq_right hv,ite_eq_right hv]

theorem split_off_word (n : Nat) (z : W n) (f : W n→Nat) :
    sumWords n (fun x=>if x=z then 0 else f x)+f z=sumWords n f := by
  have indicator : sumWords n (fun x=>if x=z then f z else 0)=f z := by
    calc
      _ = sumWords n (fun x=>matchWeight n z x (f z)) := by
        apply word_sum_congr; intro x
        cases wordDec n x z with
        | isTrue h => rw [ite_eq_left h,h,weight_same]
        | isFalse h => rw [ite_eq_right h,weight_different _ _ _ (fun e=>h e.symm)]
      _ = _ := matching_count _ _ _
  rw [←indicator,←sum_words_add]
  apply word_sum_congr
  intro x
  cases wordDec n x z with
  | isTrue h => rw [ite_eq_left h,ite_eq_left h,Nat.zero_add,h]
  | isFalse h => rw [ite_eq_right h,ite_eq_right h,Nat.add_zero]

-- Conditional mass of an arbitrary output fibre on an unrestricted pad.
theorem selected_word (n : Nat) (z : W n) (f : W n→Nat) :
    sumWords n (fun x=>if x=z then f x else 0)=f z := by
  calc
    _ = sumWords n (fun x=>matchWeight n z x (f z)) := by
      apply word_sum_congr; intro x
      cases wordDec n x z with
      | isTrue h => rw [ite_eq_left h,h,weight_same]
      | isFalse h => rw [ite_eq_right h,weight_different _ _ _ (fun e=>h e.symm)]
    _ = _ := matching_count _ _ _

theorem joint_intercepts {n} (v b₀ b₁ z₀ z₁ : W n) :
    X (X b₀ v) z₀=X (X b₁ v) z₁ ↔ X b₀ z₀=X b₁ z₁ := by
  let e₀:=swap_xor b₀ v z₀
  let e₁:=swap_xor b₁ v z₁
  exact ⟨fun h=>xor_cancel_r (e₀.symm.trans (h.trans e₁)),
         fun h=>e₀.trans ((congrArg (fun u=>X u v) h).trans e₁.symm)⟩

private theorem assoc_times (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => change a*b*c+a*b=a*(b*c+b); rw [Nat.mul_add,ih]
private theorem left_comm_times (a b c : Nat) : a*(b*c)=b*(a*c) := by
  rw [←assoc_times,Nat.mul_comm a b,assoc_times]

def remaining (m : Nat) : Nat→Nat
  | 0 => m
  | k+1 => remaining (m-1) k

theorem ordered_deal_phases (k t m : Nat) :
    fall m (k+t)=fall m k*fall (remaining m k) t := by
  induction k generalizing m with
  | zero => rw [Nat.zero_add]; exact (Nat.one_mul _).symm
  | succ k ih =>
    rw [Nat.succ_add]
    change m*fall (m-1) (k+t)=(m*fall (m-1) k)*fall (remaining (m-1) k) t
    rw [ih,assoc_times]

-- One conditional cylinder may have many last-stage ranks. The unranked
-- output coincides for every rank in such a block.
def payRanks (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | s+1 => f s+payRanks f s
theorem rank_fibre (k z : Nat) (pay : Nat→Nat) (fixed : ∀ i,i<k→pay i=z) :
    payRanks pay k=k*z := by
  induction k with
  | zero => exact (Nat.zero_mul z).symm
  | succ k ih =>
    change pay k+payRanks pay k=(k+1)*z
    rw [fixed k (Nat.lt_succ_self _),ih (fun i hi=>fixed i (Nat.lt_succ_of_lt hi)),Nat.succ_mul,Nat.add_comm]

-- Counts for the finite three-record extension after the three prescribed
-- pairs have been removed. Both phases have the same number of safe labels.
theorem cross_extension_tickets (k m safe : Nat) (forwardMask inverseMask : List Bool)
    (hf : enabled forwardMask=safe) (hi : enabled inverseMask=safe) :
    deals k forwardMask*deals k inverseMask=fall safe k*fall safe k ∧
    fall m k*fall (remaining m k) k=fall m (k+k) :=
  ⟨two_directed_assignments _ _ _ _ hf hi,(ordered_deal_phases _ _ _).symm⟩

-- Finite posterior test: pointwise upper and lower bounds incompatible at
-- a positive-mass leaf force that leaf outside every proposed good set.
theorem good_excludes_low_ratio {G : Prop} {r s d low high : Nat}
    (pointwise : G → high*r≤s*d) (deficit : s*d≤low*r) (strict : low*r<high*r) :
    ¬G := fun hg=>Nat.not_le_of_lt strict (Nat.le_trans (pointwise hg) deficit)

theorem three_row_rank_cylinder (N : Nat) (last : Nat→Nat)
    (same : ∀ i,i<N→last i=1) : payRanks last N=N := by
  rw [rank_fibre _ 1 last same,Nat.mul_one]

-- Formulae use successor parameters so every subtraction in a probability
-- formula is represented as the removal of actual positions.
private theorem plusTimes (a b c : Nat) : (a+b)*c=a*c+b*c := mul_sum a b c
local macro "polys" : tactic =>
  `(tactic| (conv => lhs; simp only [Nat.mul_add,plusTimes,Nat.mul_one,Nat.one_mul,
                          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
                          assoc_times,Nat.mul_comm,left_comm_times])
            <;> (try (conv => rhs; simp only [Nat.mul_add,plusTimes,Nat.mul_one,Nat.one_mul,
                          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
                          assoc_times,Nat.mul_comm,left_comm_times])))
-- In scaled TV units D=N²(N²-1), the shared-near case exceeds the
-- other case by exactly N-1. Here N=s+1, A=N²-1=s²+2s.
theorem order_two_optimum (s : Nat) :
    let N:=s+1
    let A:=s*s+s+s
    N*A+N*(N*N)=(s+s+1)*A+(N*N)+s := by
  dsimp only
  polys

-- The ideal/real factor on a distinct-near leaf compares N^5 ordered
-- with-replacement tickets against (N²)_3 ordered permutation tickets.
theorem distinct_leaf_scaling (N v k : Nat) :
    (N*N)*(N*(N*N))*(v*k)=((N*N)*v*k)*(N*(N*N)) := by
  polys


-- Unnormalized augmented mass. Good and bad subfibres project onto one
-- public event. Multiplying the pointwise lower bound across the good pieces
-- cannot evade the public likelihood deficit.
theorem projected_good_mass (d h r s : Nat) (xs : List Leaf)
    (push : total (fun p=>p.ideal) xs=s)
    (point : ∀ p,p ∈ xs→p.good=true→p.real*h≤p.ideal*d)
    (ratio : s*d≤r) : total (fun p=>if p.good then p.real else 0) xs*h≤r := by
  have aggregate (ps : List Leaf) (ok : ∀ p,p ∈ ps→p.good=true→p.real*h≤p.ideal*d) :
      total (fun p=>if p.good then p.real else 0) ps*h≤total (fun p=>p.ideal) ps*d := by
    induction ps with
    | nil => change 0*h≤0*d; rw [Nat.zero_mul,Nat.zero_mul]; exact Nat.le_refl _
    | cons p ps ih =>
      have next:=ih (fun v hv=>ok v (.tail p hv))
      have one : (if p.good then p.real else 0)*h≤p.ideal*d := by
        cases eq : p.good with
        | false => change 0*h≤_; rw [Nat.zero_mul]; exact Nat.zero_le _
        | true => exact ok p (.head _) eq
      change ((_+_)*h)≤((_+_)*d)
      rw [mul_sum,mul_sum]
      exact Nat.add_le_add one next
  have bound:=aggregate xs point
  rw [push] at bound
  exact Nat.le_trans bound ratio

theorem typical_and_repeat_signs (s : Nat) (hs : 2≤s) :
    let N:=s+2
    N≤availableV s ∧ (N*N)*N≤availableV s*availableK s := by
  dsimp only
  have h2 : 2≤s+1 := Nat.le_trans hs (Nat.le_succ _)
  have double : (s+2)*2≤availableV s := Nat.le_trans (Nat.mul_le_mul_left (s+2) h2) (Nat.le_add_left _ _)
  have n_le : s+2≤(s+2)*2 := by
    rw [Nat.mul_succ,Nat.mul_one]; exact Nat.le_add_right _ _
  have k2 : 2≤availableK s := Nat.le_trans hs (Nat.le_add_right _ _)
  have k_double : (s+2)*(s+2)≤2*availableK s := by
    rw [←(block_population s).2,Nat.succ_mul,Nat.one_mul]
    exact Nat.add_le_add_left k2 (availableK s)
  constructor
  · exact Nat.le_trans n_le double
  · calc
      _ ≤ (2*availableK s)*(s+2) := Nat.mul_le_mul_right _ k_double
      _ = ((s+2)*2)*availableK s := by rw [Nat.mul_comm (2*availableK s) (s+2),←assoc_times]
      _ ≤ _ := Nat.mul_le_mul_right _ double

-- All classes here are conditional on U. The denominator of each mass
-- vector is N³ (M-1)(M-2). Tickets for leaves outside real support have
-- zero common mass. Real-compatible fresh leaves number N²(N-1).
def conditionalCommon (s : Nat) :=
  let N:=s+2
  let v:=availableV s
  let k:=availableK s
  let cube:=N*N*N
  common ((N*N)*v*k) (cube*k) + (N*(s+1)*N)*common (v*k) cube

theorem three_record_overlap (s : Nat) (hs : 2≤s) :
    conditionalCommon s=(s+2)*(s+2)*(s+2)*supportedTickets s := by
  let N:=s+2
  let v:=availableV s
  let k:=availableK s
  have signs:=typical_and_repeat_signs s hs
  have rare : N*N*N*k≤N*N*v*k :=
    Nat.mul_le_mul_right k (Nat.mul_le_mul_left (N*N) signs.1)
  change common (N*N*v*k) (N*N*N*k)+(N*(s+1)*N)*common (v*k) (N*N*N)=
    N*N*N*(k+(N*(s+1))*N)
  rw [support_overlap _ _ rare,support_overlap _ _ signs.2]
  exact (congrArg (fun t=>N*N*N*k+t) (Nat.mul_comm (N*(s+1)*N) (N*N*N))).trans
        (Nat.mul_add _ _ _).symm

theorem equality_ticket_numerator (s : Nat) :
    bareTickets s=(s+1)*((s+2)*(s+2)+(s+1)+(s+1)) := by
  let A:=s+1
  let N:=s+2
  have square : s+A+s*s=A*A := by
    change s+(s+1)+s*s=(s+1)*(s+1)
    conv => rhs; rw [Nat.succ_mul s (s+1),Nat.mul_succ s s]
    conv => lhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    conv => rhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have part : availableK s+s*s=A*A+A*A := by
    change s+(A+1)*A+s*s=A*A+A*A
    calc
      _=A*A+(s+A+s*s) := by
        rw [Nat.succ_mul]
        conv => lhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        conv => rhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      _=_ := congrArg (fun t=>A*A+t) square
  have last : N*A*N=A*(N*N) := (congrArg (fun t=>t*N) (Nat.mul_comm N A)).trans (assoc_times A N N)
  change (availableK s+s*s)+(N*A)*N=A*(N*N+A+A)
  rw [part,last,Nat.mul_add A (N*N+A) A,Nat.mul_add A (N*N) A]
  conv => lhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  conv => rhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

-- Directional distribution of the compatible-merge equations from the
-- actual pair of real middle tables. An old source pin costs no second draw.
theorem fixed_shift_opposite {n} (v b₀ b₁ z₀ z₁ : W n)
    (h : X b₀ z₀≠X b₁ z₁) : X (X b₀ v) z₀≠X (X b₁ v) z₁ :=
  fun eq=>h ((joint_intercepts _ _ _ _ _).mp eq)

-- Distinct physical outer words on either side require one omission for the
-- second address and two for the third, regardless of their concrete values.
theorem two_pass_exterior_count (n : Nat) (a b c d : W n) (hab : a≠b) (hcd : c≠d) :
    (sumWords n (skipOne a)+1, sumWords n (skipTwo a b)+2,
     sumWords n (skipOne c)+1, sumWords n (skipTwo c d)+2)=
    (2^n,2^n,2^n,2^n) := by
  rw [one_missing_word,two_missing_words _ _ _ hab,one_missing_word,two_missing_words _ _ _ hcd]

-- Falling probability normalizer for one prescribed conditioned extension.
theorem prescribed_three_pairs (M : Nat) :
    fall M 3=M*((M-1)*((M-1)-1)) := by
  dsimp only [fall]
  rw [Nat.mul_one]


-- With N equiprobable raw ranks, precisely one of which calls for a retry,
-- acceptedLabels counts padded tapes returning any prescribed allowed label.
def acceptedLabels (N : Nat) : Nat→Nat
  | 0 => 0
  | k+1 => N^k+acceptedLabels N k

theorem capped_single_rejection (s k : Nat) :
    s*acceptedLabels (s+1) k+1=(s+1)^k := by
  induction k with
  | zero => change s*0+1=1; rfl
  | succ k ih =>
    change s*((s+1)^k+acceptedLabels (s+1) k)+1=(s+1)^(k+1)
    rw [Nat.mul_add,Nat.add_assoc,ih,Nat.pow_succ,Nat.mul_succ,Nat.mul_comm s ((s+1)^k)]

private theorem pow_join (x a b : Nat) : x^(a+b)=x^a*x^b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih => rw [Nat.add_succ,Nat.pow_succ,ih,Nat.pow_succ,assoc_times]

theorem canonical_free_cells (N : Nat) : N^18=N^9*(N^2*N^7) := by
  exact (pow_join N 9 9).trans (congrArg (fun v=>N^9*v) (pow_join N 2 7))

private theorem sum_words_scaled (n : Nat) (t : W n→Nat) (k : Nat) :
    sumWords n (fun a=>t a*k)=sumWords n t*k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumWords n (fun a=>t (false,a)*k)+sumWords n (fun a=>t (true,a)*k)=
      (sumWords n (fun a=>t (false,a))+sumWords n (fun a=>t (true,a)))*k
    rw [ih,ih,plusTimes]

theorem weighted_omission (n : Nat) (z : W n) (k : Nat) :
    sumWords n (fun x=>if z=x then 0 else k)=(2^n-1)*k := by
  have count:=congrArg (fun v=>v-1) (one_missing_word n z)
  calc
    _=sumWords n (fun x=>skipOne z x*k) := by
      apply word_sum_congr; intro x
      unfold skipOne
      cases wordDec n z x with
      | isTrue h => rw [ite_eq_left h,ite_eq_left h,Nat.zero_mul]
      | isFalse h => rw [ite_eq_right h,ite_eq_right h,Nat.one_mul]
    _=sumWords n (skipOne z)*k := sum_words_scaled _ _ _
    _=_ := congrArg (fun v=>v*k) count

theorem distinct_triple_extensions (n : Nat) (a : W n) :
    sumWords n (fun b=>if a=b then 0 else sumWords n (skipTwo a b))=(2^n-1)*(2^n-2) := by
  calc
    _=sumWords n (fun b=>if a=b then 0 else 2^n-2) := by
      apply word_sum_congr; intro b
      cases wordDec n a b with
      | isTrue h => rw [ite_eq_left h,ite_eq_left h]
      | isFalse h =>
        rw [ite_eq_right h,ite_eq_right h]
        exact congrArg (fun v=>v-2) (two_missing_words n a b h)
    _=_ := weighted_omission _ _ _

-- A test for a fresh pair's common near word with two inadmissible far
-- words has exactly N-2 admissible choices.
theorem two_forbidden_fars (n : Nat) (old shifted : W n) (different : old≠shifted) :
    sumWords n (skipTwo old shifted)=2^n-2 :=
  congrArg (fun v=>v-2) (two_missing_words n old shifted different)


-- Convert the two symbolic transition trees into exact atom counts over
-- all two-word and three-word pads. These are counts of actual branches.
def atom {n} (c d : W n) (p : Block n) := point c p.1*point d p.2
def ex {n} (z : W n) (f : W n→Nat) (v : W n) := if v=z then 0 else f v

private theorem sum_left (n : Nat) (t : W n→Nat) (k : Nat) :
    sumWords n (fun v=>k*t v)=k*sumWords n t := by
  calc
    _=sumWords n (fun v=>t v*k) := word_sum_congr _ _ _ (fun _=>Nat.mul_comm _ _)
    _=sumWords n t*k := sum_words_scaled _ _ _
    _=_ := Nat.mul_comm _ _

theorem flat_last_atom (n : Nat) (c d v : W n) :
    sumWords n (fun w=>atom c d (v,w))=point c v := by
  change sumWords n (fun w=>point c v*point d w)=_
  rw [sum_left,one_word,Nat.mul_one]

theorem separated_sum (n : Nat) (z : W n) (k : Nat) (f : W n→Nat) :
    sumWords n (fun v=>if v=z then k else f v)=k+sumWords n (ex z f) := by
  calc
    _=sumWords n (fun v=>(if v=z then k else 0)+ex z f v) := by
      apply word_sum_congr; intro v; unfold ex
      cases wordDec n v z with
      | isTrue h => rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,Nat.add_zero]
      | isFalse h => rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,Nat.zero_add]
    _=_ := by rw [sum_words_add,selected_word n z (fun _=>k)]

theorem off_diagonal_atom (n : Nat) (z c : W n) :
    sumWords n (ex z (point c))=skipOne z c := by
  calc
    _=sumWords n (fun v=>if v=c then skipOne z c else 0) := by
      apply word_sum_congr; intro v; unfold ex point skipOne
      cases wordDec n v c with
      | isTrue eq =>
        rw [ite_eq_left eq,eq,ite_eq_left (Eq.refl c)]
        cases wordDec n c z with
        | isTrue h => rw [ite_eq_left h,ite_eq_left h.symm]
        | isFalse h => rw [ite_eq_right h,ite_eq_right (fun e=>h e.symm)]
      | isFalse diff =>
        have rev : c≠v := fun e=>diff e.symm
        rw [ite_eq_right diff,ite_eq_right rev]
        cases wordDec n v z with
        | isTrue h => rw [ite_eq_left h]
        | isFalse h => rw [ite_eq_right h]
    _=_ := selected_word n c (fun _=>skipOne z c)

def samePads {n} (x c d : W n) :=
  sumWords n (fun v=>sumWords n (fun w=>atom c d (if v=zeroW n then (zeroW n,x) else (v,w))))

theorem same_pad_count (n : Nat) (x c d : W n) :
    samePads x c d=2^n*atom c d (zeroW n,x)+skipOne (zeroW n) c := by
  unfold samePads
  calc
    _=sumWords n (fun v=>if v=zeroW n then 2^n*atom c d (zeroW n,x) else point c v) := by
      apply word_sum_congr; intro v
      cases wordDec n v (zeroW n) with
      | isTrue h =>
        rw [ite_eq_left h]
        apply Eq.trans (word_sum_congr n _ (fun _=>atom c d (zeroW n,x)) (fun _=>congrArg (atom c d) (ite_eq_left h)))
        exact uniform_count _ _
      | isFalse h =>
        rw [ite_eq_right h]
        apply Eq.trans (word_sum_congr n _ (fun w=>atom c d (v,w)) (fun _=>congrArg (atom c d) (ite_eq_right h)))
        exact flat_last_atom _ _ _ _
    _=_ := by rw [separated_sum,off_diagonal_atom]

theorem same_difference_count (n : Nat) (x u c d : W n) (hx : x≠zeroW n) :
    sumWords n (fun v=>sumWords n (fun w=>atom c d (pathDiff x (zeroW n) u v w)))=
        2^n*atom c d (zeroW n,x)+skipOne (zeroW n) c := by
  calc
    _=samePads x c d := by
      apply word_sum_congr; intro v; apply word_sum_congr; intro w
      exact congrArg (atom c d) (two_same_kernel x u v w hx)
    _=_ := same_pad_count _ _ _ _

private theorem ex_linear (n : Nat) (z : W n) (a b : Nat) (f : W n→Nat) :
    sumWords n (ex z (fun u=>a*f u+b))=a*sumWords n (ex z f)+(2^n-1)*b := by
  calc
    _=sumWords n (fun u=>a*ex z f u+(if z=u then 0 else b)) := by
      apply word_sum_congr; intro u; unfold ex
      cases wordDec n u z with
      | isTrue h => rw [ite_eq_left h,ite_eq_left h,ite_eq_left h.symm,Nat.mul_zero]
      | isFalse h => rw [ite_eq_right h,ite_eq_right h,ite_eq_right (fun e=>h e.symm)]
    _=_ := by rw [sum_words_add,sum_left,weighted_omission]

theorem different_difference_count (n : Nat) (x y c d : W n) (hy : y≠zeroW n) :
    sumWords n (fun u=>sumWords n (fun v=>sumWords n (fun w=>atom c d (pathDiff x y u v w))))=
    2^n*point c y+((2^n*point c (zeroW n))*skipOne (zeroW n) d+
                        (2^n-1)*skipOne (zeroW n) c) := by
  calc
    _=sumWords n (fun u=>if u=zeroW n then 2^n*point c y else
             (2^n*point c (zeroW n))*point d u+skipOne (zeroW n) c) := by
      apply word_sum_congr; intro u
      cases wordDec n u (zeroW n) with
      | isTrue h =>
        rw [ite_eq_left h]
        calc
          _=sumWords n (fun _=>point c y) := by
            apply word_sum_congr; intro v
            calc
              _=sumWords n (fun w=>atom c d (y,w)) := by
                apply word_sum_congr; intro w
                exact congrArg _ ((two_different_kernel x y u v w hy).trans (ite_eq_left h))
              _=_ := flat_last_atom _ _ _ _
          _=_ := uniform_count _ _
      | isFalse h =>
        rw [ite_eq_right h]
        calc
          _=samePads u c d := by
            apply word_sum_congr; intro v; apply word_sum_congr; intro w
            exact congrArg _ ((two_different_kernel x y u v w hy).trans (ite_eq_right h))
          _=_ := by rw [same_pad_count]; unfold atom; rw [assoc_times]
    _=_ := by rw [separated_sum,ex_linear,off_diagonal_atom]


private theorem loss_to_zero (r : Nat) : loss r 0=r := by cases r <;> rfl

theorem deficit_triangle (r s t : Nat) : loss r t≤loss r s+loss s t := by
  induction r generalizing s t with
  | zero => change 0≤_; exact Nat.zero_le _
  | succ r ih =>
    cases s with
    | zero =>
      change loss (r+1) t≤(r+1)+0
      exact loss_le_real _ _
    | succ s =>
      cases t with
      | zero =>
        have h:=ih s 0
        rw [loss_to_zero,loss_to_zero] at h
        exact Nat.succ_le_succ h
      | succ t => exact ih s t

-- A coupling of two public views can change a chosen event's count only
-- on copies where the transcripts differ. Each Boolean is event membership.
def countFlag (p : Bool×Bool→Bool) : List (Bool×Bool)→Nat
  | [] => 0
  | x::xs => (if p x then 1 else 0)+countFlag p xs

theorem coupling_event (xs : List (Bool×Bool)) :
    countFlag Prod.fst xs≤countFlag Prod.snd xs+countFlag (fun x=>x.1 != x.2) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨b,c⟩:=p
    have one : (if b then 1 else 0)≤(if c then 1 else 0)+(if b != c then 1 else 0) := by
      cases b <;> cases c <;> decide
    rw [countFlag,countFlag,countFlag]
    apply Nat.le_trans (Nat.add_le_add one ih)
    apply Nat.le_of_eq
    conv => lhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    conv => rhs; simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]


end Feistel.Transcripts
#print axioms Feistel.Transcripts.collar_inverse
#print axioms Feistel.Transcripts.center_inverse
#print axioms Feistel.Transcripts.equivalent_permutation_tapes
#print axioms Feistel.Transcripts.swap_xor
#print axioms Feistel.Transcripts.common_middle_index
#print axioms Feistel.Transcripts.third_half
#print axioms Feistel.Transcripts.coincident_near_forces_far
#print axioms Feistel.Transcripts.common_and_loss
#print axioms Feistel.Transcripts.loss_le_real
#print axioms Feistel.Transcripts.scaled_leaf
#print axioms Feistel.Transcripts.h_coefficient
#print axioms Feistel.Transcripts.support_overlap
#print axioms Feistel.Transcripts.pick_positions
#print axioms Feistel.Transcripts.without_replacement
#print axioms Feistel.Transcripts.two_directed_assignments
#print axioms Feistel.Transcripts.word_sum_congr
#print axioms Feistel.Transcripts.one_word
#print axioms Feistel.Transcripts.one_missing_word
#print axioms Feistel.Transcripts.two_missing_words
#print axioms Feistel.Transcripts.regular_tape_bijection
#print axioms Feistel.Transcripts.free_hidden_word
#print axioms Feistel.Transcripts.block_population
#print axioms Feistel.Transcripts.supported_vs_equation
#print axioms Feistel.Transcripts.supported_closed_form
#print axioms Feistel.Transcripts.two_same_kernel
#print axioms Feistel.Transcripts.two_different_kernel
#print axioms Feistel.Transcripts.split_off_word
#print axioms Feistel.Transcripts.selected_word
#print axioms Feistel.Transcripts.joint_intercepts
#print axioms Feistel.Transcripts.ordered_deal_phases
#print axioms Feistel.Transcripts.rank_fibre
#print axioms Feistel.Transcripts.cross_extension_tickets
#print axioms Feistel.Transcripts.good_excludes_low_ratio
#print axioms Feistel.Transcripts.three_row_rank_cylinder
#print axioms Feistel.Transcripts.order_two_optimum
#print axioms Feistel.Transcripts.distinct_leaf_scaling
#print axioms Feistel.Transcripts.projected_good_mass
#print axioms Feistel.Transcripts.typical_and_repeat_signs
#print axioms Feistel.Transcripts.three_record_overlap
#print axioms Feistel.Transcripts.equality_ticket_numerator
#print axioms Feistel.Transcripts.fixed_shift_opposite
#print axioms Feistel.Transcripts.two_pass_exterior_count
#print axioms Feistel.Transcripts.prescribed_three_pairs
#print axioms Feistel.Transcripts.capped_single_rejection
#print axioms Feistel.Transcripts.canonical_free_cells
#print axioms Feistel.Transcripts.weighted_omission
#print axioms Feistel.Transcripts.distinct_triple_extensions
#print axioms Feistel.Transcripts.two_forbidden_fars
#print axioms Feistel.Transcripts.flat_last_atom
#print axioms Feistel.Transcripts.separated_sum
#print axioms Feistel.Transcripts.off_diagonal_atom
#print axioms Feistel.Transcripts.same_pad_count
#print axioms Feistel.Transcripts.same_difference_count
#print axioms Feistel.Transcripts.different_difference_count
#print axioms Feistel.Transcripts.deficit_triangle
#print axioms Feistel.Transcripts.coupling_event

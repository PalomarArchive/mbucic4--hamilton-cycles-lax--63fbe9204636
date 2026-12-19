import Lax983985Proofs.Transport

/-! # Allocation, switch access and the reserved graph -/

/- Lax983985Proofs.VistaEvery -/
section PartVistaEvery

/- # Enforce the shortcut exclusion on every cycle in the packing -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Six.Arcs
variable {V K : Type} {Γ G : SimpleGraph V} {d a : ℕ} {S : Finset V} {x y : V}
open Lax983985Proofs.Unified
variable [Fintype V] (A : Sites Γ K d) {m r : ℕ}

/-- Every packed cycle already satisfies a local count, even if it is short. -/
def Sites.allCycles (big : 1 ≤ d) : Cycles Γ K d where
  label := A.tag
  long _ := True
  short _ h := (h trivial).elim
  sparse i _ x r rp := by
    rw [← Set.ncard_coe_finset,A.portion]
    apply (A.local_count i x r rp).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
      (log_nonneg (by exact_mod_cast big))

lemma Sites.common (big : 1 ≤ d) : (A.allCycles big).sameLong x y ↔
    ∃ i, x ∈ A.pos i ∧ y ∈ A.pos i := by
  simp only [Cycles.sameLong,allCycles,A.tag_eq,and_true]

omit [Fintype V] in
lemma walk_hops (p : G.Walk x y) : Hops G.Adj x y p.length := by
  induction p with
  | nil => exact .nil _
  | cons e p ih => exact .cons e ih

omit [Fintype V] in
lemma together {z : V} (u : Close G x z r) (v : Close G y z r) : Close G x y (2*r) := by
  obtain ⟨p,a⟩ := u
  obtain ⟨q,b⟩ := v
  exact ⟨p.append q.reverse, by rw [Walk.length_append,Walk.length_reverse]; omega⟩

lemma Sites.near (big : 1 ≤ d) (h : History Γ (A.allCycles big).sameLong (sizeD d) G.Adj m)
    {i : K} (hx : x ∈ A.pos i) (hy : y ∈ A.pos i) (near : Close G x y r) :
    Close Γ x y (sizeD d * r^2) := by
  obtain ⟨p,hp⟩ := near
  have dp : 0 < sizeD d := by unfold sizeD; exact Nat.ceil_pos.mpr (exp_pos _)
  exact (h.close dp (walk_hops p) ((A.common big).mpr ⟨i,hx,hy⟩)).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaEvery

/- Lax983985Proofs.ModelGrowth -/
section PartModelGrowth

/- # The volume bound for a graph with one extra neighbor -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts
namespace Stretches
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m d a : ℕ}

lemma moves_bound (h : ∀ x, (G.neighborSet x).ncard ≤ d+1) (x : V) :
    ((moves G.Adj x).card:ℝ) ≤ (d:ℝ)+2 := by
  let N := (G.neighborSet x).toFinset
  have sub : moves G.Adj x ⊆ insert x N := by
    intro y hy
    rcases (mem_filter.mp hy).2 with e|e
    · exact mem_insert.mpr (Or.inl e.symm)
    exact mem_insert.mpr (Or.inr (Set.mem_toFinset.mpr e))
  have nn : N.card ≤ d+1 := by
    simpa only [N,Set.toFinset_card,Set.fintypeCard_eq_ncard] using h x
  exact_mod_cast (show (moves G.Adj x).card ≤ d+2 from
    (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right nn 1)))

lemma graph_ball (ap : 0 < a) (dp : 0 < d) (h : ∀ x, (G.neighborSet x).ncard ≤ d+1)
    (room : ((m:ℝ)+3)*log ((d:ℝ)+2) < log (a:ℝ)) (o : V) :
    ((univ.filter fun x => Close G x o m).card:ℝ) < (a:ℝ)/(d:ℝ)^3 := by
  have key := small_ball (Nat.cast_pos.mpr ap : (0:ℝ) < a) (Nat.cast_pos.mpr dp)
    (moves_bound h) room o
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) key
  intro x hx
  have c : Close G x o m := (mem_filter.mp hx).2
  obtain ⟨p,e⟩ := c.flip
  exact (Trees.walk_hops p).mem e

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelGrowth

/- Lax983985Proofs.VistaBalls -/
section PartVistaBalls

/- # Every augmented ball sees few positions on each cycle -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Six.Arcs
variable {V K : Type} {Γ G : SimpleGraph V} {d a : ℕ} {S : Finset V} {x y : V}
open Lax983985Proofs.Unified
variable [Fintype V] (A : Sites Γ K d) {m r : ℕ}

/-- Counting vertices in a ball of the augmented graph. -/
def BallCount (A : Sites Γ K d) (G : SimpleGraph V) : Prop :=
  ∀ (i : K) (z : V) (r : ℕ), 1 ≤ r →
    (((A.pos i : Set V) ∩ Lax983985Proofs.Six.Arcs.ball G z r).ncard:ℝ) ≤
      128 * scale d * (r:ℝ)^2 * log (d:ℝ)

theorem Sites.balls (big : 1 ≤ d)
    (h : History Γ (A.allCycles big).sameLong (sizeD d) G.Adj m) : BallCount A G := by
  intro i z r rp
  have logp : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast big)
  let s := (A.pos i : Set V) ∩ Lax983985Proofs.Six.Arcs.ball G z r
  by_cases e : s.Nonempty
  · obtain ⟨x,hx⟩ := e
    have sub : s ⊆ (A.pos i : Set V) ∩ Lax983985Proofs.Six.Arcs.ball Γ x (sizeD d * (2*r)^2) := by
      intro y hy
      exact ⟨hy.1,A.near big h (i := i) hy.1 hx.1 (together hy.2 hx.2)⟩
    have dp : 0 < sizeD d := by unfold sizeD; exact Nat.ceil_pos.mpr (exp_pos _)
    refine (Nat.cast_le.mpr (Set.ncard_le_ncard sub)).trans
      ((A.local_count i x _ (by exact Nat.mul_pos dp (pow_pos (by omega) _))).trans ?_)
    unfold scale
    push_cast
    exact le_of_eq (by ring)
  have zero : s = ∅ := Set.not_nonempty_iff_eq_empty.mp e
  change (s.ncard:ℝ) ≤ _
  rw [zero,Set.ncard_empty,Nat.cast_zero]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (scale_pos _).le) (sq_nonneg _)) logp

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaBalls

/- Lax983985Proofs.VistaBallScale -/
section PartVistaBallScale

/- # Absorbing the closing weight at a uniform threshold -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Six.Arcs
variable {V K : Type} {Γ G : SimpleGraph V} {d a : ℕ} {S : Finset V} {x y : V}
open Lax983985Proofs.Unified
variable [Fintype V] (A : Sites Γ K d) {m r : ℕ}

open Filter

def lengthBudget (d r : ℕ) := (sizeD d)^1250*r

lemma scale_budget : (lengthBudget d r : ℝ) = scale d ^ 1250 * r := by
  unfold lengthBudget scale
  rw [Nat.cast_mul,Nat.cast_pow]

lemma length_pos (d : ℕ) (rp : 1 ≤ r) : 1 ≤ lengthBudget d r := by
  have dp : 0 < sizeD d := by unfold sizeD; exact Nat.ceil_pos.mpr (exp_pos _)
  exact Nat.mul_pos (pow_pos dp _) rp

def ClosingRoom (d : ℕ) : Prop :=
  ∀ r : ℕ, 128*scale d*(lengthBudget d r:ℝ)^2*log d ≤ scale d^2600*(r:ℝ)^2 ∧
    scale d^2600*(r:ℝ)^2 ≤ Lax983985Proofs.Ten.Returns.jump d r

theorem eventually_closing : ∀ᶠ d : ℕ in atTop, ClosingRoom d := by
  filter_upwards [eventually_ready, cost_room 2560000 (by norm_num)] with d room cheap r
  have lg : 128*log d ≤ scale d := by linarith only [cheap,room.ratio]
  have large : 1 ≤ scale d := by linarith only [room.big]
  have dp := room.dp'
  have pos := scale_pos d
  constructor
  · rw [scale_budget]
    calc
      _ = 128*log d*(scale d^2501*(r:ℝ)^2) := by ring
      _ ≤ scale d*(scale d^2501*(r:ℝ)^2) :=
        mul_le_mul_of_nonneg_right lg (by positivity)
      _ = scale d^2502*(r:ℝ)^2 := by rw [← mul_assoc,← pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ large (by decide)) (sq_nonneg _)
  have high : scale d^2600 ≤ (d:ℝ)^(2/5:ℝ) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,Real.log_rpow dp]
    push_cast
    linarith only [room.wide,room.ratio,room.lg]
  exact mul_le_mul high (le_add_of_nonneg_left zero_le_one) (sq_nonneg _) (by positivity)

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaBallScale

/- Lax983985Proofs.VistaCeiling -/
section PartVistaCeiling

/- # Degree and shore bounds for the fixed support of an insertion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {G H : SimpleGraph V} {r w δ α b : ℝ}
namespace Insertion

def Bounded (G : SimpleGraph V) (b : ℝ) := ∀ x, ((G.neighborSet x).ncard:ℝ) ≤ b
def Opposite (G : SimpleGraph V) (σ : V → ℝ) := ∀ ⦃x y⦄, G.Adj x y → σ x = -σ y

lemma Bounded.mono (h : Bounded G b) (sub : H ≤ G) : Bounded H b := by
  intro x
  have inc : H.neighborSet x ⊆ G.neighborSet x := fun _ e => sub e
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard inc)).trans (h x)

omit [Fintype V] in
lemma Bounded.union (h : Bounded G b) (k : Bounded H r) : Bounded (G ⊔ H) (b+r) := by
  intro x
  have eq : (G ⊔ H).neighborSet x = G.neighborSet x ∪ H.neighborSet x := rfl
  rw [eq]
  refine (Nat.cast_le.mpr (Set.ncard_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (h x) (k x)

omit [Fintype V] in
lemma Opposite.union (h : Opposite G σ) (k : Opposite H σ) : Opposite (G ⊔ H) σ := by
  rintro _ _ (e|e)
  · exact h e
  exact k e

lemma oriented_pos {x : ↥(arcs R S σ) → Bool} (e : oriented x u v ≠ 0) : 0 < R.w u v := by
  unfold oriented at e
  split at e
  next h => exact (arc_data (R := R) (S := S) (σ := σ) ⟨(u,v),h⟩).2.2
  exact (e rfl).elim

lemma graph_opposite (s : Sides R σ) : Opposite (graph x s) σ := by
  intro u v e
  by_cases zero : oriented x u v = 0
  · change oriented x u v + oriented x v u = 1 at e
    have nz : oriented x v u ≠ 0 := by linarith only [e,zero]
    linarith only [s.opposite v u (oriented_pos nz)]
  exact s.opposite u v (oriented_pos zero)

theorem graph_bound (L : Layer R S σ a d D Λ t) (A : Admissible d D Λ k)
    (h : Rounded (ori R S σ) L.weights.X k (error Λ k) x) :
    Bounded (graph x L.signs) (2*k) := by
  intro u
  by_cases inside : u ∈ S
  · linarith only [(abs_le.mp (L.degrees h ⟨u,inside⟩)).2,
      mul_le_mul_of_nonneg_right A.small A.pos.le,A.pos]
  have eq : (graph x L.signs).neighborSet u = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun _ e => inside (graph_inside L.signs e).1
  rw [eq,Set.ncard_empty,Nat.cast_zero]
  exact mul_nonneg (by norm_num) A.pos.le

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaCeiling

/- Lax983985Proofs.VistaSelectedEdges -/
section PartVistaSelectedEdges

/- # Converting a binary unit-mass arc vector to an actual perfect matching -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
open Insertion
namespace Chains
variable {V : Type} [Fintype V] {Γ H G : SimpleGraph V} {R : Weight V}
  {S T B : Finset V} {σ : V → ℝ} {f : ↥(arcs R S σ) → ℝ} {x y : V}
  {a d D Λ t k : ℝ}

/-- The selected arc vector is a perfect matching of its support
layer, with every vertex outside that layer isolated. -/
def Covers (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x, (G.neighborSet x).ncard = if x ∈ S then 1 else 0

def select (f : ↥(arcs R S σ) → ℝ) (i) := decide (f i = 1)

lemma selected (h : Binary f) : kept (select f) = f := by
  funext i
  rcases h i with a|a <;> simp [Interface.kept,Draw.pick,select,a]

lemma matching (s : Sides R σ) (h : Binary f)
    (one : ∀ x, (ori R S σ).mass f x = 1) : Covers (graph (select f) s) S := by
  intro x
  by_cases m : x ∈ S
  · rw [if_pos m]
    have e := selected_degree s (select f) ⟨x,m⟩
    rw [selected h,isolated_energy s,one] at e
    exact_mod_cast e
  have no : (graph (select f) s).neighborSet x = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ e => m (graph_inside s e).1
  rw [if_neg m,no,Set.ncard_empty]

lemma Covers.inside (c : Covers G S) (e : G.Adj x y) : x ∈ S := by
  by_contra no
  have p := Set.ncard_le_ncard (show ({y} : Set V) ⊆ G.neighborSet x from Set.singleton_subset_iff.mpr e)
  rw [Set.ncard_singleton,c,if_neg no] at p
  omega

end Chains

end Lax983985Proofs.Ten.Layers
end

end PartVistaSelectedEdges

/- Lax983985Proofs.VistaBoard -/
section PartVistaBoard

/- # An undirected weight matrix for a finite list of weighted edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
variable {V E Y : Type} [Fintype V] [Fintype E] [Fintype Y] {x y : V}
namespace Insertion

/-- A symmetric nonnegative matrix with no condition on row totals. -/
structure Board (V : Type) where
  w : V → V → ℝ
  nn : ∀ x y, 0 ≤ w x y
  symm : ∀ x y, w x y = w y x

namespace Board

def row (B : Board V) (x : V) := ∑ y, B.w x y

def add (B C : Board V) : Board V where
  w x y := B.w x y + C.w x y
  nn _ _ := add_nonneg (B.nn _ _) (C.nn _ _)
  symm x y := congrArg₂ (· + ·) (B.symm x y) (C.symm x y)

lemma row_add (B C : Board V) (x : V) : (B.add C).row x = B.row x + C.row x :=
  sum_add_distrib

omit [Fintype V] in
lemma support_add (B C : Board V) (nz : (B.add C).w x y ≠ 0) :
    B.w x y ≠ 0 ∨ C.w x y ≠ 0 := by
  by_cases h : B.w x y = 0
  · exact Or.inr (by simpa only [add,h,zero_add] using nz)
  exact Or.inl h

def scatter (P : Orientation V E) (v : E → ℝ) (nn : ∀ i, 0 ≤ v i) : Board V where
  w x y := ∑ i, v i * ((if P.tail i = x ∧ P.head i = y then 1 else 0) +
                        (if P.tail i = y ∧ P.head i = x then 1 else 0))
  nn _ _ := sum_nonneg fun i _ => mul_nonneg (nn i)
    (add_nonneg (by split <;> simp) (by split <;> simp))
  symm x y := sum_congr rfl fun i _ => congrArg (v i * ·) (add_comm _ _)

lemma scatter_row (P : Orientation V E) {v : E → ℝ} (nn : ∀ i, 0 ≤ v i) (x : V) :
    (scatter P v nn).row x = P.mass v x := by
  simp only [row,scatter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,sum_add_distrib]
  by_cases t : P.tail i = x <;> by_cases h : P.head i = x <;> simp [t,h]

omit [Fintype V] in
lemma scatter_support (P : Orientation V E) {v : E → ℝ} (nn : ∀ i, 0 ≤ v i)
    (nz : (scatter P v nn).w x y ≠ 0) :
    ∃ i, v i ≠ 0 ∧ ((P.tail i = x ∧ P.head i = y) ∨ (P.tail i = y ∧ P.head i = x)) := by
  by_contra! h
  apply nz
  refine sum_eq_zero fun i _ => ?_
  by_cases w : v i = 0
  · simp [w]
  have bad := h i w
  simp only [if_neg (show ¬(P.tail i = x ∧ P.head i = y) by grind),
    if_neg (show ¬(P.tail i = y ∧ P.head i = x) by grind),add_zero,mul_zero]

end Board

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaBoard

/- Lax983985Proofs.VistaRound -/
section PartVistaRound

/- # Rounding on exactly the active matching slots -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
variable {V E Y : Type} [Fintype V] [Fintype E] [Fintype Y] {x y : V}
namespace Insertion

namespace Board

variable (B : Board V) {P : Finset V}

lemma inactive (totals : ∀ x, B.row x = if x ∈ P then 1 else 0)
    (absent : y ∉ P) : B.w x y = 0 := by
  rw [B.symm]
  have bound : B.w y x ≤ B.row y := single_le_sum (fun i _ => B.nn y i) (mem_univ x)
  rw [totals,if_neg absent] at bound
  exact le_antisymm bound (B.nn _ _)

theorem round (totals : ∀ x, B.row x = if x ∈ P then 1 else 0)
    (left : V → Prop) (bip : ∀ x y, B.w x y ≠ 0 → (left x ↔ ¬ left y)) :
    ∃ M : SimpleGraph V, MatchingOn M (P:Set V) ∧ ∀ x y, M.Adj x y → B.w x y ≠ 0 := by
  let G : SimpleGraph V :=
    { Adj := fun x y => B.w x y ≠ 0
      symm := ⟨fun x y h => by rw [B.symm]; exact h⟩
      loopless := ⟨fun x e => iff_not_self (bip x x e)⟩ }
  have row (x : ↥(P:Set V)) : ∑ y : ↥(P:Set V), B.w x.val y.val = 1 := by
    have h : (∑ y ∈ P, B.w x.val y) = B.row x.val :=
      sum_subset (subset_univ _) fun y _ hy => B.inactive totals hy
    rw [sum_subtype P (fun _ => Iff.rfl),totals,
      if_pos (show x.val ∈ P from x.property)] at h
    exact h
  let frac : Fractional G (P:Set V) left (fun _ _ => True) :=
    ⟨fun x y => B.w x.val y.val,fun _ _ => B.nn _ _,fun _ _ => B.symm _ _,row,by
      intro x y h
      refine ⟨h,?_⟩
      by_cases hy : left y.val
      · exact .inr ⟨hy,fun hx => ((bip _ _ h).mp hx) hy,trivial⟩
      exact .inl ⟨(bip _ _ h).mpr hy,hy,trivial⟩⟩
  obtain ⟨M,sub,matchM,_⟩ := frac.round
  exact ⟨M,matchM,fun _ _ e => sub e⟩

end Board

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaRound

/- Lax983985Proofs.VistaPorts -/
section PartVistaPorts

/- # Moving a row total to a specified copy of the vertex -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
variable {V E : Type} [Fintype V] [Fintype E] {S U : Finset V}
namespace Insertion

/-- A physical vertex has two potential matching slots. -/
def port (tag : V → Bool) (i : ↥S) : V × Bool := (i.val,tag i.val)

def deposit (tag : V → Bool) (v : ↥S → ℝ) (p : V × Bool) : ℝ :=
  if h : p.1 ∈ S then if tag p.1 = p.2 then v ⟨p.1,h⟩ else 0 else 0

omit [Fintype V] in
lemma deposit_sum (tag : V → Bool) (v : ↥S → ℝ) (p : V × Bool) :
    (∑ i, v i * (if port tag i = p then 1 else 0)) = deposit tag v p := by
  rcases p with ⟨x,b⟩
  by_cases h : x ∈ S
  · rw [sum_eq_single (⟨x,h⟩ : ↥S)]
    · simp [port,deposit,h,mul_ite]
    · intro i _ ne
      have a : i.val ≠ x := fun e => ne (Subtype.ext e)
      simp [port,a]
    simp
  have nz (i : ↥S) : i.val ≠ x := fun e => h (e ▸ i.property)
  simp [deposit,port,h,nz]

omit [Fintype V] in
lemma prod_test (p q : V × Bool) :
    @ite ℝ (p = q) (Classical.propDecidable _) 1 0 = (if p = q then 1 else 0) := by
  by_cases h : p = q <;> simp [h]

omit [Fintype V] in
lemma sub_test (p q : ↥S) :
    @ite ℝ (p = q) (Classical.propDecidable _) 1 0 = (if p = q then 1 else 0) := by
  by_cases h : p = q <;> simp [h]

omit [Fintype V] in
lemma project_row (P : Orientation ↥S E) (v : E → ℝ) (tag : V → Bool) (p : V × Bool) :
    (P.project (port tag)).mass v p = deposit tag (P.mass v) p := by
  rw [← deposit_sum]
  simp only [mass,Finset.sum_mul,prod_test,sub_test]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have aux (u : ↥S) : (∑ j : ↥S, (v i * (if u = j then 1 else 0)) *
      (if port tag j = p then 1 else 0)) = v i * (if port tag u = p then 1 else 0) := by
    rw [sum_eq_single u]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    simp
  simp only [project,Function.comp_apply,mul_add,add_mul,sum_add_distrib]
  exact congrArg₂ (· + ·) (aux (P.tail i)).symm (aux (P.head i)).symm

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaPorts

/- Lax983985Proofs.VistaCross -/
section PartVistaCross

/- # The row totals contributed by the two ends of contacts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
variable {V E : Type} [Fintype V] [Fintype E] {S U : Finset V}
namespace Insertion

def base (_ : V) := false

def contactPairs (U S : Finset V) (tag : V → Bool) :
    Orientation (V × Bool) (↥U × ↥S) :=
  ⟨fun e => port tag e.1,fun e => port base e.2⟩

omit [Fintype V] in
lemma contact_row (tag : V → Bool) (w : ↥U → ↥S → ℝ) (p : V × Bool) :
    (contactPairs U S tag).mass (fun e => w e.1 e.2) p =
      deposit tag (fun i => ∑ j, w i j) p + deposit base (fun j => ∑ i, w i j) p := by
  rw [← deposit_sum,← deposit_sum]
  simp only [mass,Fintype.sum_prod_type,contactPairs,mul_add,sum_add_distrib]
  congr 1
  · simp only [sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : port tag i = p <;> simp only [h,ite_true,ite_false]
  conv_lhs => rw [sum_comm]
  simp only [sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  by_cases h : port base j = p <;> simp only [h,ite_true,ite_false]

omit [Fintype V] in
lemma deposit_add (tag : V → Bool) (u v : ↥S → ℝ) (p : V × Bool) :
    deposit tag u p + deposit tag v p = deposit tag (fun i => u i + v i) p := by
  unfold deposit
  split
  · split <;> simp
  simp

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaCross

/- Lax983985Proofs.VistaDemand -/
section PartVistaDemand

/- # Copies for demands zero, one and two -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
namespace Insertion
variable {V : Type} [Fintype V] {S T U L R : Finset V} {n : V → ℕ}
  {G H : SimpleGraph V} {p q : V × Bool} {x y z : V}

structure Separate (S T U : Finset V) : Prop where
  st : Disjoint S T
  su : Disjoint S U
  tu : Disjoint T U

def Demand (U : Finset V) (n : V → ℕ) := ∀ x ∈ U, n x ≤ 2

def share (U : Finset V) (n : V → ℕ) (i : ↥U) : ℝ := (n i.val : ℝ)/2

def splitAt (n : V → ℕ) (x : V) : Bool := decide (n x = 2)

def live (S T U : Finset V) (n : V → ℕ) : Finset (V × Bool) :=
  univ.filter fun p => (p.1 ∈ S ∪ T ∧ p.2 = false) ∨ (p.1 ∈ U ∧
    ((p.2 = false ∧ 1 ≤ n p.1) ∨ (p.2 = true ∧ n p.1 = 2)))

omit [Fintype V] in
lemma share_nn (U : Finset V) (n : V → ℕ) (i : ↥U) : 0 ≤ share U n i :=
  div_nonneg (Nat.cast_nonneg _) (by norm_num)

omit [Fintype V] in
lemma Demand.cap (h : Demand U n) (i : ↥U) : |share U n i| ≤ 1 := by
  rw [abs_of_nonneg (share_nn _ _ _),share,div_le_iff₀ (by norm_num),one_mul]
  exact_mod_cast h _ i.property

lemma row_live (sep : Separate S T U) (dem : Demand U n) (p : V × Bool) :
    (deposit base (fun _ : ↥S => 1) p + deposit base (share U n) p) +
    (deposit base (fun _ : ↥T => 1) p + deposit (splitAt n) (share U n) p) =
      if p ∈ live S T U n then 1 else 0 := by
  rcases p with ⟨x,b⟩
  by_cases s : x ∈ S
  · have t := disjoint_left.mp sep.st s
    have u := disjoint_left.mp sep.su s
    cases b <;> simp [live,deposit,s,t,u,base]
  by_cases t : x ∈ T
  · have u := disjoint_left.mp sep.tu t
    cases b <;> simp [live,deposit,s,t,u,base]
  by_cases u : x ∈ U
  · have h := dem x u
    have a : n x = 0 ∨ n x = 1 ∨ n x = 2 := by omega
    rcases a with e|e|e <;> cases b <;> norm_num [live,deposit,s,t,u,share,splitAt,e,base]
  simp [live,deposit,s,t,u]

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaDemand

/- Lax983985Proofs.VistaSupply -/
section PartVistaSupply

/- # Choosing the receiving graph and bounded contacts together -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {G H : SimpleGraph V} {r w δ α b : ℝ}
namespace Insertion

/-- All fields are determined before learning the demands. -/
structure Supply (Γ : SimpleGraph V) (R : Weight V) (U S : Finset V)
    (σ : V → ℝ) (a d D Λ t α : ℝ) where
  inside : Receiver Γ R S σ a d D Λ t
  contacts : Bridges Γ R U S D t α
  degree : Bounded contacts.support (2*D)
  cross : Opposite contacts.support σ

namespace Supply
variable (Q : Supply Γ R U S σ a d D Λ t α)

def net := Q.inside.network Q.contacts

lemma sub : Q.net ≤ Γ := Q.inside.network_sub _

lemma net_cost {f : V → ℝ} (bin : Binary f) :
    edgeCost Q.net (R.avg f) ≤ (100+α)*D*t*R.energy f :=
  Q.inside.network_cost Q.contacts bin

lemma net_degree : Bounded Q.net (4*D) := by
  have i := graph_bound Q.inside.layer Q.inside.allowed Q.inside.rounded
  have o : Bounded Q.contacts.edges (2*D) :=
    Q.degree.mono (fun _ _ h => h.1)
  rw [show 4*D = 2*D+2*D by ring]
  exact i.union o

lemma net_cross : Opposite Q.net σ :=
  (graph_opposite Q.inside.layer.signs).union (fun _ _ h => Q.cross h.1)

end Supply

variable [UseChoices] in
theorem supply (H : Receiver Γ R S σ a d D Λ t)
    (L : Layer R T σ a d D Λ w) (good : Lax983985Proofs.Metric.Good Γ d R)
    (low : Lax983985Proofs.Metric.Seven.Low Γ d R)
    (src : Rows R U r) (inc : U ⊆ T) (cov : T ⊆ U ∪ S)
    (thin : 8*r ≤ δ*w) (width : 100*w ≤ δ*t)
    (small : δ ≤ 1/4) (err : error Λ D ≤ δ/2) :
    Nonempty (Supply Γ R U S σ a d D Λ t (2*δ)) := by
  obtain ⟨y,hy,rev⟩ := L.reverse_small H.allowed good low src inc thin err
  refine ⟨⟨H,⟨graph y L.signs,graph_le y L.signs good,
    L.forward H.allowed hy inc cov small rev,?_,?_⟩,graph_bound L H.allowed hy,
      graph_opposite L.signs⟩⟩
  · intro j
    rw [amount_in]
    linarith only [rev j.val]
  intro f bin
  refine (crossing_cost _ _ _ _).trans ?_
  rw [edgeCost_eq]
  linarith only [L.linkenergy H.allowed hy bin,mul_le_mul_of_nonneg_right width
    (mul_nonneg H.allowed.pos.le (R.energy_nonneg f))]

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaSupply

/- Lax983985Proofs.VistaLoad -/
section PartVistaLoad

/- # Opposite shores give the negative of the incoming contact load -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {G H : SimpleGraph V} {r w δ α b : ℝ}
namespace Insertion
namespace Supply
variable (Q : Supply Γ R U S σ a d D Λ t α) {z : ↥U → ℝ}

abbrev law := Q.contacts.uniform Q.inside.allowed.pos

def load (z : ↥U → ℝ) (j : ↥S) := ∑ i, z i * Q.law.μ i j

lemma contact {i : ↥U} {j : ↥S} (nz : Q.law.μ i j ≠ 0) :
    Q.contacts.support.Adj i.val j.val := by
  rw [law,Bridges.uniform_apply] at nz
  by_contra no
  simp [crossing,no] at nz

lemma touch {i : ↥U} {j : ↥S} (nz : Q.law.μ i j ≠ 0) :
    Q.net.Adj i.val j.val :=
  .inr ⟨Q.contact nz,.inl ⟨i.property,j.property⟩⟩

lemma sends (z : ↥U → ℝ) (j : ↥S) :
    Q.law.send (fun i => σ i.val * z i) j = σ j.val * (-Q.load z j) := by
  rw [load,mul_neg,Finset.mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : Q.law.μ i j = 0
  · simp [h]
  dsimp only
  rw [Q.cross (Q.contact h)]
  ring

lemma balance {l : ↥(arcs R S σ) → ℝ}
    (h : (ori R S σ).div l = Q.law.send (fun i => σ i.val*z i)) (j : ↥S) :
    (ori R S σ).mass l j = - Q.load z j := by
  have e := congrFun h j
  rw [(ori R S σ).div_mass (arc_shores Q.inside.layer.signs S),Q.sends] at e
  have nn : σ j.val ≠ 0 := by
    rcases Q.inside.layer.signs.sign j.val with h|h <;> norm_num [h]
  exact mul_left_cancel₀ nn e

end Supply

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaLoad

/- Lax983985Proofs.VistaCorrect -/
section PartVistaCorrect

/- # A signed flow corrects all the fractional degrees on one receiving band -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {G H : SimpleGraph V} {r w δ α b : ℝ}
namespace Insertion

variable (Q : Supply Γ R U S σ a d D Λ t α) {z : ↥U → ℝ}

/-- An estimate on the signed half-demands, with the same constants
as in the contact transport theorem. -/
def Charge (R : Weight V) (σ : V → ℝ) (t α : ℝ) (z : ↥U → ℝ) :=
  ∀ f, Binary f → |∑ i, σ i.val * z i * R.avg f i.val| ≤ α*t*R.energy f

structure Corrected (Q : Supply Γ R U S σ a d D Λ t α) (z : ↥U → ℝ) where
  w : ↥(arcs R S σ) → ℝ
  nn : ∀ i, 0 ≤ w i
  edge : ∀ i, w i ≠ 0 → kept Q.inside.x i = 1
  one : ∀ j, (ori R S σ).mass w j + Q.load z j = 1

namespace Supply

lemma load_cap (A : Admissible d D Λ D) (small : α ≤ 1/1024000)
    {w l : ℝ} (lower : (1-4*error Λ D)/D ≤ w) (flow : |l| ≤ 256000*α/D) :
    0 ≤ w+l := by
  have le : 256000*α/D ≤ (1-4*error Λ D)/D :=
    div_le_div_of_nonneg_right (by linarith only [small,A.small]) A.pos.le
  linarith only [le,lower,(abs_le.mp flow).1]

variable [UseFlow] in
theorem correct (an : 0 ≤ α) (small : α ≤ 1/1024000)
    (cap : ∀ i, |z i| ≤ 1) (test : Charge R σ t α z) :
    Nonempty (Corrected Q z) := by
  have a (i : ↥U) : |σ i.val*z i| ≤ 1 := by
    rw [abs_mul,Q.inside.layer.signs.abs,one_mul]
    exact cap i
  obtain ⟨l,h,cost⟩ := Q.inside.route Q.contacts an a test
  obtain ⟨w,one,nn,supp,box⟩ := Q.inside.rounded.weights
  have off (i) (no : kept Q.inside.x i = 0) : (w+l) i = 0 := by
    have nw : w i = 0 := le_antisymm (le_of_not_gt fun g => by
      have e := (supp i).mp g
      rw [no] at e
      exact zero_ne_one e) (nn i)
    have nl : l i = 0 := abs_nonpos_iff.mp (by simpa only [no,mul_zero] using cost i)
    simp only [Pi.add_apply,nw,nl,add_zero]
  refine ⟨⟨w+l,?_,?_,?_⟩⟩
  · intro i
    rcases is_binary Q.inside.x i with e|e
    · exact le_of_eq (off i e).symm
    exact load_cap Q.inside.allowed small
      (by simpa only [e,mul_one] using (box i).1)
      (by simpa only [e,mul_one] using cost i)
  · intro i nz
    exact (is_binary Q.inside.x i).resolve_left (fun e => nz (off i e))
  intro j
  rw [Orientation.mass_add,one,Q.balance h]
  ring

end Supply

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaCorrect

/- Lax983985Proofs.VistaUnitRows -/
section PartVistaUnitRows

/- # The corrected weights have exactly the prescribed slot totals -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {G H : SimpleGraph V} {r w δ α b : ℝ}
namespace Insertion
variable {Q : Supply Γ R U S σ a d D Λ t α} {z : ↥U → ℝ}
namespace Corrected
variable (C : Corrected Q z) (nn : ∀ i, 0 ≤ z i) (tag : V → Bool)

def inner : Board (V × Bool) :=
  Board.scatter ((ori R S σ).project (port base)) C.w C.nn

def outside (Q : Supply Γ R U S σ a d D Λ t α) (tag : V → Bool)
    {z : ↥U → ℝ} (nn : ∀ i, 0 ≤ z i) : Board (V × Bool) :=
  Board.scatter (contactPairs U S tag) (fun e => z e.1 * Q.law.μ e.1 e.2)
    (fun _ => mul_nonneg (nn _) (Q.law.nn _ _))

def board := C.inner.add (outside Q tag nn)

lemma inner_row (p : V × Bool) :
    C.inner.row p = deposit base ((ori R S σ).mass C.w) p :=
  (Board.scatter_row _ _ _).trans (project_row _ _ _ _)

lemma outside_row (p : V × Bool) : (outside Q tag nn).row p =
    deposit tag z p + deposit base (Q.load z) p := by
  have eq (i) : (∑ j, z i * Q.law.μ i j) = z i := by
    rw [← Finset.mul_sum,Q.law.one,mul_one]
  unfold outside
  rw [Board.scatter_row]
  exact (contact_row tag (fun i j => z i * Q.law.μ i j) p).trans (by simp only [eq]; rfl)

lemma board_row (p : V × Bool) :
    (C.board nn tag).row p = deposit base (fun _ : ↥S => 1) p + deposit tag z p := by
  unfold board
  rw [Board.row_add,C.inner_row,outside_row,add_left_comm,deposit_add]
  simp only [C.one,add_comm]

end Corrected

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaUnitRows

/- Lax983985Proofs.VistaShape -/
section PartVistaShape

/- # The only possible neighbors of an active slot -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {G H : SimpleGraph V} {r w δ α b : ℝ}
namespace Insertion

def allowed (S U : Finset V) (tag : V → Bool) (p : V × Bool) :=
  (p.1 ∈ S ∧ p.2 = false) ∨ (p.1 ∈ U ∧ p.2 = tag p.1)

def Shape (S U : Finset V) (tag : V → Bool) (p q : V × Bool) :=
  allowed S U tag p ∧ allowed S U tag q ∧ (p.1 ∈ S ∨ q.1 ∈ S)

omit [Fintype V] in
lemma Shape.flip {tag : V → Bool} {p q : V × Bool} (h : Shape S U tag p q) :
    Shape S U tag q p := ⟨h.2.1,h.1,h.2.2.symm⟩

namespace Corrected
variable {Q : Supply Γ R U S σ a d D Λ t α} {z : ↥U → ℝ}
  (C : Corrected Q z) {nn : ∀ i, 0 ≤ z i} {tag : V → Bool} {p q : V × Bool}

lemma inner_step (nz : C.inner.w p q ≠ 0) :
    Q.net.Adj p.1 q.1 ∧ Shape S U tag p q := by
  let P := ori R S σ
  obtain ⟨i,h,e⟩ :=
    Board.scatter_support (P.project (port base)) C.nn nz
  have a : Q.net.Adj (P.tail i).val (P.head i).val :=
    .inl (kept_edge Q.inside.layer.signs i (C.edge i h))
  have s : Shape S U tag (port base (P.tail i)) (port base (P.head i)) :=
    ⟨.inl ⟨(P.tail i).property,rfl⟩,.inl ⟨(P.head i).property,rfl⟩,.inl (P.tail i).property⟩
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨a,s⟩
  exact ⟨a.symm,s.flip⟩

lemma outer_step (nz : (outside Q tag nn).w p q ≠ 0) :
    Q.net.Adj p.1 q.1 ∧ Shape S U tag p q := by
  unfold outside at nz
  obtain ⟨⟨i,j⟩,h,e⟩ := Board.scatter_support _ _ nz
  have m : Q.law.μ i j ≠ 0 := fun hz => h (mul_eq_zero_of_right _ hz)
  have a := Q.touch m
  have s : Shape S U tag (port tag i) (port base j) :=
    ⟨.inr ⟨i.property,rfl⟩,.inl ⟨j.property,rfl⟩,.inr j.property⟩
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨a,s⟩
  exact ⟨a.symm,s.flip⟩

lemma board_step (nz : (C.board nn tag).w p q ≠ 0) :
    Q.net.Adj p.1 q.1 ∧ Shape S U tag p q := by
  rcases Board.support_add _ _ nz with i|o
  · exact C.inner_step i
  exact outer_step o

end Corrected

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaShape

/- Lax983985Proofs.VistaSlotMatch -/
section PartVistaSlotMatch

/- # One supported matching on the active copies -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {G H : SimpleGraph V} {r w δ α b : ℝ}
namespace Insertion
variable (P : Supply Γ R U S σ a d D Λ t α) (Q : Supply Γ R U T σ a d D Λ t α)
  {n : V → ℕ}

/-- One match per active copy, with all edges in the predetermined graph. -/
def SlotMatching (H : SimpleGraph V) (S T U : Finset V) (n : V → ℕ)
    (M : SimpleGraph (V × Bool)) :=
  MatchingOn M (live S T U n : Set (V × Bool)) ∧
    ∀ p q, M.Adj p q → H.Adj p.1 q.1 ∧
      (Shape S U base p q ∨ Shape T U (splitAt n) p q)

variable [UseFlow] in
theorem choose_slots (sep : Separate S T U) (dem : Demand U n)
    (an : 0 ≤ α) (small : α ≤ 1/1024000)
    (test : Charge R σ t α (share U n)) :
    ∃ M, SlotMatching (P.net ⊔ Q.net) S T U n M := by
  obtain ⟨l⟩ := P.correct an small dem.cap test
  obtain ⟨r⟩ := Q.correct an small dem.cap test
  let B := (l.board (share_nn U n) base).add (r.board (share_nn U n) (splitAt n))
  have row (p) : B.row p = if p ∈ live S T U n then 1 else 0 := by
    unfold B
    rw [Board.row_add,l.board_row,r.board_row]
    exact row_live sep dem p
  have shape (p q) (nz : B.w p q ≠ 0) :
      (P.net ⊔ Q.net).Adj p.1 q.1 ∧
        (Shape S U base p q ∨ Shape T U (splitAt n) p q) := by
    rcases Board.support_add _ _ nz with h|h
    · obtain ⟨a,b⟩ := l.board_step h
      exact ⟨.inl a,.inl b⟩
    obtain ⟨a,b⟩ := r.board_step h
    exact ⟨.inr a,.inr b⟩
  have bip (p q) (nz : B.w p q ≠ 0) : σ p.1 = 1 ↔ ¬σ q.1 = 1 := by
    have opp := (P.net_cross.union Q.net_cross) (shape p q nz).1
    rcases P.inside.layer.signs.sign q.1 with e|e <;> norm_num [opp,e]
  obtain ⟨M,ok,sub⟩ := B.round (P := live S T U n)
    (fun p => by rw [row]; by_cases e : p ∈ live S T U n <;> simp [e])
    (fun p => σ p.1 = 1) bip
  exact ⟨M,ok,fun p q e => shape p q (sub p q e)⟩

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaSlotMatch

/- Lax983985Proofs.VistaProject -/
section PartVistaProject

/- # Projecting the rounded matching to the original vertices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
namespace Insertion
variable {V : Type} [Fintype V] {S T U L R : Finset V} {n : V → ℕ}
  {G H : SimpleGraph V} {p q : V × Bool} {x y z : V}
namespace SlotMatching
variable {M : SimpleGraph (V × Bool)} (A : SlotMatching H S T U n M)

def down (A : SlotMatching H S T U n M) : SimpleGraph V where
  Adj x y := ∃ i j : Bool, M.Adj (x,i) (y,j)
  symm := ⟨by rintro _ _ ⟨i,j,h⟩; exact ⟨j,i,h.symm⟩⟩
  loopless := ⟨by rintro _ ⟨i,j,h⟩; exact (A.2 _ _ h).1.ne rfl⟩

lemma sub : A.down ≤ H := by
  rintro _ _ ⟨_,_,e⟩
  exact (A.2 _ _ e).1

include A in
lemma unique {p q r : V × Bool} (e : M.Adj p q) (f : M.Adj p r) : q = r := by
  have one := A.1 p
  rw [if_pos (A.1.mem e)] at one
  obtain ⟨z,eq⟩ := Set.ncard_eq_one.mp one
  have a : q ∈ M.neighborSet p := e
  have b : r ∈ M.neighborSet p := f
  rw [eq,Set.mem_singleton_iff] at a b
  exact a.trans b.symm

lemma at_one (h : ∀ b, (x,b) ∈ live S T U n ↔ b = false) :
    (A.down.neighborSet x).ncard = 1 := by
  obtain ⟨⟨y,c⟩,e⟩ := A.1.exists_adj (show (x,false) ∈ (live S T U n : Set (V × Bool)) from
    (h _).mpr rfl)
  apply Set.ncard_eq_one.mpr
  refine ⟨y,Set.ext fun z => ?_⟩
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨b,d,f⟩
    have eq : b = false := (h _).mp (A.1.mem f)
    subst b
    exact congrArg Prod.fst (A.unique f e)
  rintro rfl
  exact ⟨false,c,e⟩

lemma at_zero (h : ∀ b, (x,b) ∉ live S T U n) : A.down.neighborSet x = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨b,_,e⟩
  exact h b (A.1.mem e)

end SlotMatching

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaProject

/- Lax983985Proofs.VistaDouble -/
section PartVistaDouble

/- # A vertex with demand two has one neighbor in each mixed band -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
namespace Insertion
variable {V : Type} [Fintype V] {S T U L R : Finset V} {n : V → ℕ}
  {G H : SimpleGraph V} {p q : V × Bool} {x y z : V}
namespace SlotMatching
variable {M : SimpleGraph (V × Bool)} (A : SlotMatching H S T U n M)

include A in
lemma first (sep : Separate S T U) (h : x ∈ U) (two : n x = 2) {b : Bool}
    (e : M.Adj (x,false) (y,b)) : y ∈ S := by
  have s := disjoint_left.mp sep.su.symm h
  have t := disjoint_left.mp sep.tu.symm h
  rcases (A.2 _ _ e).2 with a|a
  · exact a.2.2.resolve_left s
  rcases a.1 with a|a
  · exact (t a.1).elim
  have eq : false = splitAt n x := a.2
  simp [splitAt,two] at eq

include A in
lemma second (sep : Separate S T U) (h : x ∈ U) {b : Bool}
    (e : M.Adj (x,true) (y,b)) : y ∈ T := by
  rcases (A.2 _ _ e).2 with a|a
  · rcases a.1 with a|a <;> exact (Bool.noConfusion a.2)
  exact a.2.2.resolve_left (disjoint_left.mp sep.tu.symm h)

lemma at_two (sep : Separate S T U) (h : x ∈ U) (two : n x = 2) :
    ∃ y ∈ S, ∃ z ∈ T, A.down.neighborSet x = {y,z} := by
  have yes (b) : (x,b) ∈ (live S T U n : Set (V × Bool)) := by
    cases b <;> simp [live,h,two]
  obtain ⟨⟨y,c⟩,e⟩ := A.1.exists_adj (yes false)
  obtain ⟨⟨z,d⟩,f⟩ := A.1.exists_adj (yes true)
  refine ⟨y,A.first sep h two e,z,A.second sep h f,Set.ext fun w => ?_⟩
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨b,i,a⟩
    cases b
    · exact .inl (congrArg Prod.fst (A.unique a e))
    exact .inr (congrArg Prod.fst (A.unique a f))
  rintro (rfl | rfl)
  · exact ⟨false,c,e⟩
  exact ⟨true,d,f⟩

end SlotMatching

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaDouble

/- Lax983985Proofs.VistaDegrees -/
section PartVistaDegrees

/- # All projected degrees, including unused vertices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
namespace Insertion
variable {V : Type} [Fintype V] {S T U L R : Finset V} {n : V → ℕ}
  {G H : SimpleGraph V} {p q : V × Bool} {x y z : V}
namespace SlotMatching
variable {M : SimpleGraph (V × Bool)} (A : SlotMatching H S T U n M)

omit [Fintype V] in
lemma away (sep : Separate S T U) (h : x ∈ S ∪ T) : x ∉ U := by
  rcases mem_union.mp h with a|b
  · exact disjoint_left.mp sep.su a
  exact disjoint_left.mp sep.tu b

lemma outer (sep : Separate S T U) (h : x ∈ S ∪ T) :
    (A.down.neighborSet x).ncard = 1 := by
  apply A.at_one
  intro b
  simp only [live,mem_filter,mem_univ,true_and,h,away sep h,false_and,or_false]

lemma on_demand (sep : Separate S T U) (dem : Demand U n) (h : x ∈ U) :
    (A.down.neighborSet x).ncard = n x := by
  have empty : x ∉ S ∪ T := fun z => away sep z h
  have d := dem _ h
  have g : n x = 0 ∨ n x = 1 ∨ n x = 2 := by omega
  rcases g with e|e|e
  · rw [A.at_zero (fun b => by simp [live,empty,e,-mem_union]),Set.ncard_empty,e]
  · rw [e]
    exact A.at_one fun b => by simp [live,h,e]
  obtain ⟨y,hy,z,hz,eq⟩ := A.at_two sep h e
  have ne : y ≠ z := fun a => disjoint_left.mp sep.st (a ▸ hy) hz
  rw [eq,Set.ncard_pair ne,e]

lemma unused (h : x ∉ S ∪ T) (o : x ∉ U) : A.down.neighborSet x = ∅ :=
  A.at_zero (fun b => by simp [live,h,o,-mem_union])

lemma edge (e : A.down.Adj x y) :
    (x ∈ S ∧ y ∈ S) ∨ (x ∈ T ∧ y ∈ T) ∨
      (x ∈ U ∧ y ∈ S ∪ T) ∨ (y ∈ U ∧ x ∈ S ∪ T) := by
  obtain ⟨b,c,h⟩ := e
  have z := (A.2 _ _ h).2
  simp only [Shape,allowed] at z
  simp only [mem_union]
  grind only

end SlotMatching

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaDegrees

/- Lax983985Proofs.VistaMixed -/
section PartVistaMixed

/- # The two opposite-shore layers turn the matching into paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
namespace Insertion
variable {V : Type} {S T U L R : Finset V} {n : V → ℕ}
  {G H : SimpleGraph V} {p q : V × Bool} {x y z : V}
variable {σ : V → ℝ}

/-- Pair positive vertices on one side with negative vertices on the other. -/
def mixed (σ : V → ℝ) (L R : Finset V) :=
  (L.filter fun x => σ x = 1) ∪ (R.filter fun x => σ x = -1)

lemma mem_mixed : x ∈ mixed σ L R ↔ (x ∈ L ∧ σ x = 1) ∨ (x ∈ R ∧ σ x = -1) := by
  simp only [mixed,mem_union,mem_filter]

lemma mixed_union (sign : ∀ x, σ x = 1 ∨ σ x = -1) :
    mixed σ L R ∪ mixed σ R L = L ∪ R := by
  ext x
  have h := sign x
  simp only [mem_union,mem_mixed]
  grind only

lemma mixed_separate (sep : Separate L R U) : Separate (mixed σ L R) (mixed σ R L) U := by
  constructor
  · refine disjoint_left.mpr fun x a b => ?_
    have h : x ∈ L → x ∉ R := fun a => Finset.disjoint_left.mp sep.st a
    simp only [mem_mixed] at a b
    grind
  · refine disjoint_left.mpr fun x a u => ?_
    rcases mem_mixed.mp a with h|h
    · exact disjoint_left.mp sep.su h.1 u
    exact disjoint_left.mp sep.tu h.1 u
  refine disjoint_left.mpr fun x a u => ?_
  rcases mem_mixed.mp a with h|h
  · exact disjoint_left.mp sep.tu h.1 u
  exact disjoint_left.mp sep.su h.1 u

lemma mixed_edge (a : x ∈ mixed σ L R) (b : y ∈ mixed σ L R) (e : σ x = -σ y) :
    (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L) := by
  simp only [mem_mixed] at a b
  grind

lemma mixed_pair (a : x ∈ mixed σ L R) (b : y ∈ mixed σ R L) (e : σ x = σ y) :
    (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L) := by
  simp only [mem_mixed] at a b
  grind

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaMixed

/- Lax983985Proofs.VistaFrame -/
section PartVistaFrame

/- # One cycle layer and its boundary paths before the global shortcut choice -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified
variable {V L : Type} {Γ J : SimpleGraph V} {d a : ℕ} {T S : Finset V} {x y : V}

variable [Fintype V]

structure Frame (Γ J : SimpleGraph V) (T S : Finset V) (d a : ℕ) where
  H : SimpleGraph V
  sub : H ≤ Γ
  B : SimpleGraph V
  frequent : B ≤ J
  use : B ≤ H
  ring : Packing (CycleSite Γ B d a) S
  options : Options H (fun i : ↥T => i.val) ring.remaining ring.positions (twoSteps ring.traces)

namespace Frame
variable (F : Frame Γ J T S d a)

abbrev Choice := Σ i, Fin (Branch.groups (F.options.depth i + 1))

lemma in_band (k : F.Choice) : F.options.dest k ∈ S :=
  F.ring.subset (F.options.terminal k)

abbrev inclusion : F.H →g Γ := ⟨id,fun h => F.sub h⟩

def path (k : F.Choice) : Γ.Walk k.1.val (F.options.dest k) :=
  (F.options.walk k).map F.inclusion

lemma simple (k : F.Choice) : (F.path k).IsPath :=
  (F.options.path k).map (show Function.Injective F.inclusion from Function.injective_id)

lemma length (k : F.Choice) : (F.path k).length = F.options.depth k.1 + 1 := by
  change ((F.options.walk k).map F.inclusion).length = _
  rw [Walk.length_map,F.options.length]

lemma support (k : F.Choice) : (F.path k).support = (F.options.walk k).support := by
  change ((F.options.walk k).map F.inclusion).support = _
  rw [Walk.support_map]
  exact List.map_id _

lemma contained (k : F.Choice) (h : x ∈ (F.path k).support) : x ∈ T ∪ S := by
  rw [F.support] at h
  rcases F.options.internal k x h with rfl|rfl|h
  · exact mem_union_left _ k.1.property
  · exact mem_union_right _ (F.in_band k)
  exact mem_union_right _ (F.ring.remaining_subset h)

end Frame

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaFrame

/- Lax983985Proofs.VistaLayers -/
section PartVistaLayers

/- # Disjoint boundary bands and distinct labels for cycles in different layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified
variable {V L : Type} {Γ J : SimpleGraph V} {d a : ℕ} {T S : L → Finset V} {x y : V}
variable [Fintype V]
namespace Frame
variable (F : ∀ l, Frame Γ J (T l) (S l) d a)
  {i j k : L}

def Apart (T S : L → Finset V) : Prop :=
  ∀ i j, i ≠ j → Disjoint (T i ∪ S i) (T j ∪ S j)

omit [Fintype V] in
lemma Apart.eq (h : Apart T S) (a : x ∈ S i) (b : x ∈ S j) : i = j := by
  by_contra ne
  exact disjoint_left.mp (h _ _ ne) (mem_union_right _ a) (mem_union_right _ b)

abbrev Label := Σ i, ↥(F i).ring.parts
abbrev Root (T : L → Finset V) := Σ i, ↥(T i)

lemma label_mem (l : Label F) (p : x ∈ l.2.val) : x ∈ S l.1 :=
  (((F l.1).ring.valid.1 _ l.2.property).2.1) p

def allSites (h : Apart T S) : Sites Γ (Label F) d where
  pos l := l.2.val
  separate := by
    rintro ⟨i,c⟩ ⟨j,b⟩ ne
    refine disjoint_left.mpr fun x hx hy => ?_
    have ij : i = j := h.eq (label_mem F ⟨i,c⟩ hx) (label_mem F ⟨j,b⟩ hy)
    subst j
    have cb : c ≠ b := fun e => ne (by rw [e])
    exact disjoint_left.mp ((F i).ring.sites.separate _ _ cb) hx hy
  local_count l := (F l.1).ring.sites.local_count l.2

def start (T : L → Finset V) (i : Root T) := i.2.val

def level (i : Root T) := (F i.1).options.depth i.2

abbrev Index := Σ i : Root T, Fin (Branch.groups (level F i+1))

def localIndex (p : Index F) : (F p.1.1).Choice := ⟨p.1.2,p.2⟩

def goal (p : Index F) := (F p.1.1).options.dest (localIndex F p)

lemma goal_in (p : Index F) : goal F p ∈ S p.1.1 := (F _).in_band _

end Frame

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaLayers

/- Lax983985Proofs.VistaTogether -/
section PartVistaTogether

/- # Spacing and disjointness for sources from all boundary layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified
variable {V L : Type} {Γ J : SimpleGraph V} {d a : ℕ} {T S : L → Finset V} {x y : V}
variable [Fintype V]
namespace Frame
variable (F : ∀ l, Frame Γ J (T l) (S l) d a)
  {i j k : L}

def forbidden (x : V) := univ.filter fun y =>
  ∃ i, x ∈ S i ∧ y ∈ S i ∧ y ∈ twoSteps (F i).ring.traces x

lemma spaced (h : Apart T S) (p q : Index F) (ne : p ≠ q) :
    goal F q ∉ forbidden F (goal F p) := by
  rcases p with ⟨⟨i,u⟩,a⟩
  rcases q with ⟨⟨j,v⟩,b⟩
  intro e
  obtain ⟨k,a',b',close⟩ := (mem_filter.mp e).2
  have eq : i = k := h.eq (goal_in F ⟨⟨i,u⟩,a⟩) a'
  subst k
  have eq : j = i := h.eq (goal_in F ⟨⟨j,v⟩,b⟩) b'
  subst j
  refine (F i).options.spaced ⟨u,a⟩ ⟨v,b⟩ ?_ close
  intro e
  apply ne
  exact congrArg (fun p : (F i).Choice => (⟨⟨i,p.1⟩,p.2⟩ : Index F)) e

lemma unique (h : Apart T S) : Function.Injective (goal F) := by
  intro p q e
  by_contra ne
  apply spaced F h p q ne
  rw [← e]
  exact mem_filter.mpr ⟨mem_univ _,p.1.1,goal_in F p,goal_in F p,mem_insert_self _ _⟩

def journey (p : Index F) : Γ.Walk (start T p.1) (goal F p) :=
  (F p.1.1).path (localIndex F p)

lemma separate (h : Apart T S) (p q : Index F) (ne : p.1 ≠ q.1) :
    Disjoint (journey F p).support.toFinset (journey F q).support.toFinset := by
  rcases p with ⟨⟨i,u⟩,a⟩
  rcases q with ⟨⟨j,v⟩,b⟩
  by_cases ij : i = j
  · subst j
    change Disjoint ((F i).path ⟨u,a⟩).support.toFinset ((F i).path ⟨v,b⟩).support.toFinset
    rw [(F i).support,(F i).support]
    exact (F i).options.separate ⟨u,a⟩ ⟨v,b⟩ (fun e => ne (congrArg (Sigma.mk i) e))
  refine disjoint_left.mpr fun x hx hy => disjoint_left.mp (h _ _ ij)
    ((F i).contained ⟨u,a⟩ (List.mem_toFinset.mp hx))
    ((F j).contained ⟨v,b⟩ (List.mem_toFinset.mp hy))

end Frame

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaTogether

/- Lax983985Proofs.VistaCollect -/
section PartVistaCollect

/- # Combining all packing options before adding any shortcuts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified
variable {V L : Type} {Γ J : SimpleGraph V} {d a : ℕ} {T S : L → Finset V} {x y : V}
variable [Fintype V]
namespace Frame
variable (F : ∀ l, Frame Γ J (T l) (S l) d a)
  {i j k : L}
variable [Fintype L]

def collect (h : Apart T S) :
    Options Γ (start T) (univ.biUnion fun i => (F i).ring.remaining)
      (univ.biUnion fun i => (F i).ring.positions) (forbidden F) where
  depth := level F
  dest := goal F
  walk := journey F
  path p := (F p.1.1).simple _
  length p := (F p.1.1).length _
  terminal p := mem_biUnion.mpr ⟨p.1.1,mem_univ _,(F p.1.1).options.terminal (localIndex F p)⟩
  unique := unique F h
  spaced := spaced F h
  internal p x hx := by
    let i := p.1.1
    have mem : x ∈ ((F i).path (localIndex F p)).support := hx
    rw [(F i).support] at mem
    rcases (F i).options.internal _ _ mem with e|e|e
    · exact .inl e
    · exact .inr (.inl e)
    exact .inr (.inr (mem_biUnion.mpr ⟨i,mem_univ _,e⟩))
  separate := separate F h

/-- One vector of choices, with an index in the original list at each source. -/
abbrev Picks := ∀ i, (F i).options.Pick

def flatten (f : Picks F) (h : Apart T S) : (collect F h).Pick := fun i => f i.1 i.2

def augmented (h : Apart T S) (f : Picks F) :=
  (collect F h).augmented Γ (flatten F f h)

lemma augmented_iff (h : Apart T S) (f : Picks F) :
    (augmented F h f).Adj x y ↔ Γ.Adj x y ∨ ∃ i, (F i).options.added (f i) x y := by
  constructor
  · rintro (old|⟨⟨i,u⟩,e⟩)
    · exact .inl old
    exact .inr ⟨i,u,e⟩
  rintro (old|⟨i,u,e⟩)
  · exact .inl old
  exact .inr ⟨⟨i,u⟩,e⟩

end Frame

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaCollect

/- Lax983985Proofs.VistaCombine -/
section PartVistaCombine

/- # One simultaneous choice for every layer and every cycle -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified
variable {V L : Type} {Γ J : SimpleGraph V} {d a : ℕ} {T S : L → Finset V} {x y : V}
variable [Fintype V]
namespace Frame
variable (F : ∀ l, Frame Γ J (T l) (S l) d a)
  {i j k : L}
variable [Fintype L]

theorem choose_all (h : Apart T S) (big : 1 ≤ d) (reg : Regular Γ d)
    (room : RoomForShortcuts d) :
    ∃ f : Picks F, (∀ x, ((augmented F h f).neighborSet x).ncard ≤ d+1) ∧
      BallCount (allSites F h) (augmented F h f) ∧
      ∃ m, History Γ ((allSites F h).allCycles big).sameLong
        (sizeD d) (augmented F h f).Adj m := by
  obtain ⟨f,deg,m,hist⟩ :=
    (collect F h).augment ((allSites F h).allCycles big) le_rfl room big reg
  exact ⟨fun i x => f ⟨i,x⟩,deg,(allSites F h).balls big hist,m,hist⟩

end Frame

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaCombine

/- Lax983985Proofs.VistaOne -/
section PartVistaOne

/- # The frame of a prescribed pair of bands retains the graph cost bound -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter Lax983985Proofs.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface

open Lax983985Proofs.Simplified Lax983985Proofs.Six

variable {ρ : ℝ}

def Frame.Certified (F : Frame Γ J T S d a) (R : Weight V) (t : ℝ)
    (color : V → I) [Fintype I] :=
  ∃ H : SimpleGraph V, H ≤ Γ ∧ F.H = within H color ∧
    ∀ f, Binary f → edgeCost H (R.avg f) ≤
      (100+(Fintype.card I:ℝ))*scale d^1080*t*R.energy f

theorem PathsToPacking.one [Fintype I] (h : PathsToPacking J p j s a c ρ)
    (tgt : Band p j s S t) (src : Band p j s T v) (dis : Disjoint T S)
    (small : v ≤ ρ*t) (pieces : Division p j s S t c color) :
    ∃ F : Frame Γ J T S d a, F.Certified R t color := by
  obtain ⟨H,sub,cost,B,freq,use,_,W,⟨O⟩⟩ := h S t tgt T v src dis small I color pieces
  exact ⟨⟨within H color,(within_le H color).trans sub,B,freq,use,W,O⟩,H,sub,rfl,cost⟩

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaOne

/- Lax983985Proofs.VistaBoundaries -/
section PartVistaBoundaries

/- # A single augmented graph serving all the boundary layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter Lax983985Proofs.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface

open Lax983985Proofs.Simplified Lax983985Proofs.Six

variable {ρ : ℝ}

/-- Simultaneous version of the shortcut lemma. The index set and
subdivisions may depend on the graph and the assignment. -/
def Boundaries (J : SimpleGraph V) (p : Plan R orig q (ambient d)) (j : Fin q)
    (s : Draw (Positions p.parts)) (a : ℕ) (c ρ : ℝ) : Prop :=
  ∀ (L : Type) [Fintype L] (T S : L → Finset V) (v t : L → ℝ)
    (I : L → Type) [∀ i, Fintype (I i)] (color : ∀ i, V → I i),
    (∀ i, Band p j s (S i) (t i)) → (∀ i, Band p j s (T i) (v i)) →
    (∀ i, Disjoint (T i) (S i)) → (∀ i, v i ≤ ρ*t i) →
    (∀ i, Division p j s (S i) (t i) c (color i)) → ∀ h : Frame.Apart T S,
    ∃ F : ∀ i, Frame Γ J (T i) (S i) d a, (∀ i, (F i).Certified R (t i) (color i)) ∧
      ∃ f : Frame.Picks F, (∀ x, ((Frame.augmented F h f).neighborSet x).ncard ≤ d+1) ∧
        BallCount (Frame.allSites F h) (Frame.augmented F h f)

theorem PathsToPacking.boundaries (h : PathsToPacking J p j s a c ρ)
    (big : 1 ≤ d) (reg : Regular Γ d) (room : RoomForShortcuts d) :
    Boundaries J p j s a c ρ := by
  intro L fl T S v t I fi color tgt src dis small pieces sep
  choose F cert using (fun i => h.one (tgt i) (src i) (dis i) (small i) (pieces i))
  obtain ⟨f,deg,balls,_⟩ := Frame.choose_all F sep big reg room
  exact ⟨F,cert,f,deg,balls⟩

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaBoundaries


/- Lax983985Proofs.VistaFits -/
section PartVistaFits

/- # Projection gives all requested degrees and allowed edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
namespace Insertion
variable {V : Type} {S T U L R : Finset V} {n : V → ℕ}
  {G H : SimpleGraph V} {p q : V × Bool} {x y z : V}
variable {σ : V → ℝ}

/-- All edges of the projected graph, including its isolated vertices.
Every nontrivial component is an allowed insertion path. -/
structure Fits (G : SimpleGraph V) (L R U : Finset V) (n : V → ℕ) : Prop where
  sep : Separate L R U
  dem : Demand U n
  outer : ∀ x ∈ L ∪ R, (G.neighborSet x).ncard = 1
  amount : ∀ x ∈ U, (G.neighborSet x).ncard = n x
  inactive : ∀ x, x ∉ L ∪ R → x ∉ U → G.neighborSet x = ∅
  edge : ∀ ⦃x y⦄, G.Adj x y →
    (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L) ∨
      (x ∈ U ∧ y ∈ L ∪ R) ∨ (y ∈ U ∧ x ∈ L ∪ R)
  through : ∀ x ∈ U, n x = 2 → ∃ y ∈ L, ∃ z ∈ R, G.neighborSet x = {y,z}

variable [Fintype V] {M : SimpleGraph (V × Bool)}
  (A : SlotMatching H (mixed σ L R) (mixed σ R L) U n M)

theorem SlotMatching.fits (sep : Separate L R U) (dem : Demand U n)
    (sign : ∀ x, σ x = 1 ∨ σ x = -1) (opp : Opposite H σ) :
    Fits A.down L R U n := by
  have sides := mixed_separate (σ := σ) sep
  have eq := mixed_union (L := L) (R := R) sign
  refine ⟨sep,dem,fun _ h => A.outer sides (by rwa [eq]),
    fun _ h => A.on_demand sides dem h,fun _ h o => A.unused (by rwa [eq]) o,?_,?_⟩
  · intro x y h
    have z := A.edge h
    rw [eq] at z
    rcases z with a|b|c
    · rcases mixed_edge a.1 a.2 (opp (A.sub h)) with e|e
      · exact .inl e
      exact .inr (.inl e)
    · rcases mixed_edge b.1 b.2 (opp (A.sub h)) with e|e
      · exact .inr (.inl e)
      exact .inl e
    exact .inr (.inr c)
  intro x hx two
  obtain ⟨y,hy,z,hz,key⟩ := A.at_two sides hx two
  have ey : A.down.Adj x y := show y ∈ A.down.neighborSet x by rw [key]; simp
  have ez : A.down.Adj x z := show z ∈ A.down.neighborSet x by rw [key]; simp
  have e : σ y = σ z := neg_injective ((opp (A.sub ey)).symm.trans (opp (A.sub ez)))
  rcases mixed_pair hy hz e with a|a
  · exact ⟨y,a.1,z,a.2,key⟩
  exact ⟨z,a.2,y,a.1,key.trans (Set.pair_comm _ _)⟩

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaFits

/- Lax983985Proofs.VistaCells -/
section PartVistaCells

/- # Every nontrivial component must be represented by one insertion path -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
namespace Insertion
variable {V : Type} [Fintype V] {S T U L R : Finset V} {n : V → ℕ}
  {G H : SimpleGraph V} {p q : V × Bool} {x y z : V}
namespace Fits
variable (Hf : Fits G L R U n)

def cell (G : SimpleGraph V) (x : V) := univ.filter (G.Reachable x)

lemma cell_mem : y ∈ cell G x ↔ G.Reachable x y := by simp [cell]

lemma cell_eq (r : G.Reachable x y) : cell G x = cell G y := by
  ext z
  rw [cell_mem,cell_mem]
  exact ⟨r.symm.trans,r.trans⟩

lemma cell_apart (h : cell G x ≠ cell G y) : Disjoint (cell G x) (cell G y) := by
  refine Finset.disjoint_left.mpr fun z a b => h ?_
  exact (cell_eq (cell_mem.mp a)).trans (cell_eq (cell_mem.mp b)).symm

def Form (L R U : Finset V) (x y : V) (l : List V) :=
  (l = [x,y] ∧ ((x ∈ L ∧ y ∈ R) ∨ (x ∈ L ∧ y ∈ U) ∨ (x ∈ U ∧ y ∈ R))) ∨
  (∃ u ∈ U, l = [x,u,y] ∧ x ∈ L ∧ y ∈ R)

structure Route (G : SimpleGraph V) (L R U C : Finset V) where
  start : V
  stop : V
  walk : G.Walk start stop
  path : walk.IsPath
  shape : Form L R U start stop walk.support
  support : walk.support.toFinset = C
  edges : ∀ x ∈ C, ∀ y, G.Adj x y → s(x,y) ∈ walk.edges

omit [Fintype V] in
lemma single_neighbor (one : (G.neighborSet x).ncard = 1) (e : G.Adj x y) (f : G.Adj x z) :
    y = z := by
  obtain ⟨a,ha⟩ := Set.ncard_eq_one.mp one
  change y ∈ G.neighborSet x at e
  change z ∈ G.neighborSet x at f
  rw [ha,Set.mem_singleton_iff] at e f
  exact e.trans f.symm

lemma cell_support (p : G.Walk x y) (closed : ∀ u ∈ p.support, ∀ v, G.Adj u v → v ∈ p.support) :
    p.support.toFinset = cell G x := by
  ext z
  rw [cell_mem,List.mem_toFinset]
  constructor
  · intro h
    exact ⟨p.takeUntil z h⟩
  intro h
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact p.start_mem_support
  | tail _ e ih => exact closed _ ih _ e

end Fits

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaCells

/- Lax983985Proofs.VistaShort -/
section PartVistaShort

/- # One-edge insertion components, with either orientation at a single demand -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
namespace Insertion
variable {V : Type} [Fintype V] {S T U L R : Finset V} {n : V → ℕ}
  {G H : SimpleGraph V} {p q : V × Bool} {x y z : V}
namespace Fits
variable (Hf : Fits G L R U n)

lemma route_mk (p : G.Walk x y) (path : p.IsPath) (shape : Form L R U x y p.support)
    (all : ∀ u ∈ p.support, ∀ v, G.Adj u v → v ∈ p.support ∧ s(u,v) ∈ p.edges) :
    Nonempty (Route G L R U (cell G x)) := by
  have eq := cell_support p (fun _ a _ b => (all _ a _ b).1)
  refine ⟨⟨x,y,p,path,shape,eq,?_⟩⟩
  intro u hu v e
  rw [← eq,List.mem_toFinset] at hu
  exact (all u hu v e).2

lemma direct (one : (G.neighborSet x).ncard = 1) (two : (G.neighborSet y).ncard = 1)
    (e : G.Adj x y)
    (h : (x ∈ L ∧ y ∈ R) ∨ (x ∈ L ∧ y ∈ U) ∨ (x ∈ U ∧ y ∈ R)) :
    Nonempty (Route G L R U (cell G x)) := by
  let p : G.Walk x y := .cons e .nil
  refine route_mk p ?_ (.inl ⟨rfl,h⟩) ?_
  · rw [Walk.isPath_def]
    simp [p,e.ne]
  intro u hu v uv
  change u ∈ [x,y] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl
  · have a := single_neighbor one e uv
    subst v
    simp [p]
  have b := single_neighbor two e.symm uv
  subst v
  simp [p,Sym2.eq_swap]

end Fits

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaShort

/- Lax983985Proofs.VistaTriple -/
section PartVistaTriple

/- # A demand-two component is a genuine length-two path -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
namespace Insertion
variable {V : Type} [Fintype V] {S T U L R : Finset V} {n : V → ℕ}
  {G H : SimpleGraph V} {p q : V × Bool} {x y z : V}
namespace Fits
variable (Hf : Fits G L R U n)

include Hf in
lemma triple (hx : x ∈ U) (two : n x = 2) :
    Nonempty (Route G L R U (cell G x)) := by
  obtain ⟨y,hy,z,hz,eq⟩ := Hf.through x hx two
  have a : G.Adj x y := show y ∈ G.neighborSet x by rw [eq]; simp
  have b : G.Adj x z := show z ∈ G.neighborSet x by rw [eq]; simp
  have yz : y ≠ z := fun e => Finset.disjoint_left.mp Hf.sep.st (e ▸ hy) hz
  let p : G.Walk y z := .cons a.symm (.cons b .nil)
  rw [cell_eq a.reachable]
  refine route_mk p ?_ (.inr ⟨x,hx,rfl,hy,hz⟩) ?_
  · rw [Walk.isPath_def]
    simp [p,a.ne.symm,b.ne,yz]
  intro u hu v uv
  change u ∈ [y,x,z] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl
  · have e := single_neighbor (Hf.outer _ (mem_union_left _ hy)) a.symm uv
    subst v
    simp [p]
  · change v ∈ G.neighborSet u at uv
    rw [eq,Set.mem_insert_iff,Set.mem_singleton_iff] at uv
    rcases uv with rfl|rfl <;> simp [p,Sym2.eq_swap]
  have e := single_neighbor (Hf.outer _ (mem_union_right _ hz)) b.symm uv
  subst v
  simp [p,Sym2.eq_swap]

end Fits

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaTriple

/- Lax983985Proofs.VistaComponent -/
section PartVistaComponent

/- # Every edge belongs to a path of one of the four required forms -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
namespace Insertion
variable {V : Type} [Fintype V] {S T U L R : Finset V} {n : V → ℕ}
  {G H : SimpleGraph V} {p q : V × Bool} {x y z : V}
namespace Fits
variable (Hf : Fits G L R U n)

include Hf

lemma inserted (hx : x ∈ U) (hy : y ∈ L ∪ R) (xy : G.Adj x y) :
    Nonempty (Route G L R U (cell G x)) := by
  have nonzero : n x ≠ 0 := by
    rw [← Hf.amount _ hx]
    exact Set.ncard_ne_zero_of_mem (show y ∈ G.neighborSet x from xy)
  have bound := Hf.dem _ hx
  by_cases two : n x = 2
  · exact Hf.triple hx two
  have one : (G.neighborSet x).ncard = 1 := by rw [Hf.amount _ hx]; omega
  have oy := Hf.outer _ hy
  rcases mem_union.mp hy with l|r
  · rw [cell_eq xy.reachable]
    exact direct oy one xy.symm (.inr (.inl ⟨l,hx⟩))
  exact direct one oy xy (.inr (.inr ⟨hx,r⟩))

lemma route_of_adj (e : G.Adj x y) : Nonempty (Route G L R U (cell G x)) := by
  rcases Hf.edge e with ⟨l,r⟩|⟨r,l⟩|⟨u,b⟩|⟨u,b⟩
  · exact direct (Hf.outer _ (mem_union_left _ l)) (Hf.outer _ (mem_union_right _ r))
      e (.inl ⟨l,r⟩)
  · rw [cell_eq e.reachable]
    exact direct (Hf.outer _ (mem_union_left _ l)) (Hf.outer _ (mem_union_right _ r))
      e.symm (.inl ⟨l,r⟩)
  · exact Hf.inserted u b e
  rw [cell_eq e.reachable]
  exact Hf.inserted u b e.symm

end Fits

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaComponent

/- Lax983985Proofs.VistaPathCover -/
section PartVistaPathCover

/- # Extracting the family of vertex-disjoint insertion paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation
namespace Insertion
variable {V : Type} [Fintype V] {S T U L R : Finset V} {n : V → ℕ}
  {G H : SimpleGraph V} {p q : V × Bool} {x y z : V}
namespace Fits
variable (Hf : Fits G L R U n)

/-- The nontrivial components give vertex-disjoint paths, covering every edge.
The order of the support is stored in the walks, including for one-edge paths. -/
structure Paths (G : SimpleGraph V) (L R U : Finset V) where
  pieces : Finset (Finset V)
  part : ∀ i : ↥pieces, Route G L R U i.val
  apart : ∀ i j : ↥pieces, i ≠ j →
    Disjoint (part i).walk.support.toFinset (part j).walk.support.toFinset
  cover : ∀ ⦃x y⦄, G.Adj x y → ∃ i : ↥pieces, s(x,y) ∈ (part i).walk.edges

include Hf in
theorem paths : Nonempty (Paths G L R U) := by
  let A := univ.filter fun C : Finset V => ∃ x y, G.Adj x y ∧ C = cell G x
  have data (i : ↥A) : Nonempty (Route G L R U i.val) := by
    obtain ⟨x,y,e,eq⟩ := (mem_filter.mp i.property).2
    rw [eq]
    exact Hf.route_of_adj e
  let p (i : ↥A) := Classical.choice (data i)
  refine ⟨⟨A,p,?_,?_⟩⟩
  · intro i j ne
    rw [(p i).support,(p j).support]
    obtain ⟨x,_,_,a⟩ := (mem_filter.mp i.property).2
    obtain ⟨y,_,_,b⟩ := (mem_filter.mp j.property).2
    rw [a,b]
    exact cell_apart (fun e => ne (Subtype.ext (a.trans (e.trans b.symm))))
  intro x y e
  let i : ↥A := ⟨cell G x,mem_filter.mpr ⟨mem_univ _,x,y,e,rfl⟩⟩
  exact ⟨i,(p i).edges x (cell_mem.mpr (.refl _)) y e⟩

end Fits

def Inserted (H : SimpleGraph V) (L R U : Finset V) (n : V → ℕ) :=
  ∃ G : SimpleGraph V, G ≤ H ∧ Fits G L R U n ∧ Nonempty (Fits.Paths G L R U)

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaPathCover

/- Lax983985Proofs.VistaStation -/
section PartVistaStation

/- # A single bounded-degree graph serves every sufficiently balanced demand -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {G H : SimpleGraph V} {r w δ α b : ℝ}
namespace Insertion
variable {L M : Finset V} {n : V → ℕ}
  (P : Supply Γ R U (mixed σ L M) σ a d D Λ t α)
  (Q : Supply Γ R U (mixed σ M L) σ a d D Λ t α)

def Balanced (R : Weight V) (σ : V → ℝ) (U : Finset V) (n : V → ℕ) (t β : ℝ) :=
  ∀ f, Binary f → |∑ x ∈ U, σ x*(n x:ℝ)*R.avg f x| ≤ β*t*R.energy f

lemma Balanced.half (h : Balanced R σ U n t (2*α)) : Charge R σ t α (share U n) := by
  intro f hf
  have eq : (∑ i : ↥U, σ i.val*share U n i*R.avg f i.val) =
      (∑ x ∈ U, σ x*(n x:ℝ)*R.avg f x)/2 := by
    rw [sum_subtype U (fun _ => Iff.rfl),Finset.sum_div]
    exact sum_congr rfl fun i _ => by unfold share; ring
  rw [eq,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h f hf]

structure Station (Γ H : SimpleGraph V) (R : Weight V) (σ : V → ℝ)
    (L M U : Finset V) (D t β : ℝ) : Prop where
  sub : H ≤ Γ
  cross : Opposite H σ
  degree : Bounded H (8*D)
  cost : ∀ f, Binary f → edgeCost H (R.avg f) ≤ (200+β)*D*t*R.energy f
  serve : ∀ n, Demand U n → Balanced R σ U n t β → Inserted H L M U n

variable [UseFlow] in
theorem station (sep : Separate L M U) (an : 0 ≤ α) (small : α ≤ 1/1024000) :
    Station Γ (P.net ⊔ Q.net) R σ L M U D t (2*α) := by
  have op := P.net_cross.union Q.net_cross
  refine ⟨sup_le P.sub Q.sub,op,?_,?_,?_⟩
  · rw [show 8*D = 4*D+4*D by ring]
    exact P.net_degree.union Q.net_degree
  · intro f hf
    refine (edge_union _ _ _).trans ?_
    linarith only [P.net_cost hf,Q.net_cost hf]
  intro n dem paid
  obtain ⟨M,matchM⟩ := choose_slots P Q (mixed_separate sep) dem an small paid.half
  have result := matchM.fits sep dem P.inside.layer.signs.sign op
  exact ⟨matchM.down,matchM.sub,result,result.paths⟩

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaStation

/- Lax983985Proofs.VistaPairings -/
section PartVistaPairings

/- # Swapping the negative shores of two equal bands preserves their width -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {L M : Finset (Fin q)} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Insertion

lemma Plan.filter_plus :
    (p.pos j s L ∪ p.neg j s M).filter (fun x => signs p.A x = 1) = p.pos j s L := by
  ext x
  rw [mem_filter]
  constructor
  · rintro ⟨u,h⟩
    rcases mem_union.mp u with a|b
    · exact a
    have out := mem_compl.mp (p.addr.contained j s b)
    norm_num [signs,out] at h
  intro h
  exact ⟨mem_union_left _ h,by simp [signs,p.addr.contained j s h]⟩

lemma Plan.filter_minus :
    (p.pos j s L ∪ p.neg j s M).filter (fun x => signs p.A x = -1) = p.neg j s M := by
  ext x
  rw [mem_filter]
  constructor
  · rintro ⟨u,h⟩
    rcases mem_union.mp u with a|b
    · norm_num [signs,p.addr.contained j s a] at h
    exact b
  intro h
  exact ⟨mem_union_right _ h,by simp [signs,mem_compl.mp (p.addr.contained j s h)]⟩

lemma Band.mixed (left : Band p j s S t) (right : Band p j s T t) :
    Band p j s (Insertion.mixed (signs p.A) S T) t := by
  obtain ⟨L,M,ne,e,rfl,u⟩ := left
  obtain ⟨K,N,_,a,rfl,v⟩ := right
  rw [Insertion.mixed,Plan.filter_plus,Plan.filter_minus]
  refine ⟨L,N,ne,?_,rfl,u⟩
  obtain ⟨x,hx⟩ := ne
  have pos : 0 < (p.A.card:ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨x,p.addr.contained j s hx⟩)
  have eq : (p.pos j s L).card = (p.pos j s K).card :=
    Nat.cast_injective ((div_left_inj' pos.ne').mp (u.symm.trans v))
  exact eq.trans a

end Lax983985Proofs.Ten.Layers
end

end PartVistaPairings

/- Lax983985Proofs.VistaAllocation -/
section PartVistaAllocation

/- # Fix the support before any demand is specified -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {L M : Finset (Fin q)} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Insertion

variable [UseChoices] in
include pkg cnt prep in
theorem Packets.supply (tgt : Band p j s S t) (src : Band p j s T v) (dis : Disjoint T S)
    (dp : 0 < δ) (ds : δ ≤ 1/4) (light : 1000*v ≤ δ^2*t)
    (err : error (ambient d) (scale d) ≤ δ/2) :
    Nonempty (Supply Γ R T S (signs p.A) a d (scale d) (ambient d) t (2*δ)) := by
  obtain ⟨H⟩ := (tgt.layer pkg).receive pkg.base_rate prep.metric prep.low prep.linked tgt.nonempty
  obtain ⟨Y,w,b,inc,cov,thin,width⟩ := pkg.auxiliary cnt src tgt dis dp ds light
  exact Insertion.supply H (b.layer pkg) prep.metric prep.low
    (src.layer pkg).row inc cov thin width ds err

variable [UseFlow] [UseChoices] in
include pkg cnt prep in
theorem Packets.insert_graph (left : Band p j s S t) (right : Band p j s T t)
    (src : Band p j s Y v) (sep : Separate S T Y) (dp : 0 < δ)
    (small : 2*δ ≤ 1/1024000) (light : 1000*v ≤ δ^2*t)
    (err : error (ambient d) (scale d) ≤ δ/2) :
    ∃ H, Station Γ H R (signs p.A) S T Y (scale d) t (2*(2*δ)) := by
  have ds : δ ≤ 1/4 := by linarith only [small]
  have sides := mixed_separate (σ := signs p.A) sep
  obtain ⟨P⟩ := pkg.supply cnt prep (left.mixed right) src sides.su.symm dp ds light err
  obtain ⟨Q⟩ := pkg.supply cnt prep (right.mixed left) src sides.tu.symm dp ds light err
  exact ⟨_,station P Q sep (by positivity) small⟩

end Lax983985Proofs.Ten.Layers
end

end PartVistaAllocation

/- Lax983985Proofs.VistaInput -/
section PartVistaInput

/- # The insertion lemma with explicit uniform constants -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {L M : Finset (Fin q)} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Insertion

namespace Insertion

/-- A fixed numerical precision suffices since all later uses have
vanishing demand cost and a vanishing relative source width. -/
def accuracy : ℝ := 1 / 2048000
def ratio : ℝ := accuracy^2 / 1000
def chargeLimit : ℝ := 2*(2*accuracy)

lemma accuracy_pos : 0 < accuracy := by unfold accuracy; norm_num
lemma ratio_pos : 0 < ratio := by unfold ratio; exact div_pos (pow_pos accuracy_pos _) (by norm_num)
def Insertions (p : Plan R orig q (ambient d)) (j : Fin q) (s : Draw (Positions p.parts)) :=
  ∀ L M t, Band p j s L t → Band p j s M t →
  ∀ Y v, Band p j s Y v → Separate L M Y → v ≤ ratio*t →
  ∃ H, Station Γ H R (signs p.A) L M Y (scale d) t chargeLimit

variable [UseFlow] [UseChoices] in
include pkg cnt prep in
theorem insertions (err : error (ambient d) (scale d) ≤ accuracy/2) : Insertions p j s := by
  intro L M t left right Y v source sep thin
  have small : 2*accuracy ≤ 1/1024000 := by unfold accuracy; norm_num
  apply pkg.insert_graph cnt prep left right source sep accuracy_pos small _ err
  unfold ratio at thin
  linarith only [thin]

theorem eventually_cheap : ∀ᶠ d : ℕ in atTop, error (ambient d) (scale d) ≤ accuracy/2 := by
  filter_upwards [eventually_accurate (half_pos accuracy_pos)] with d h
  exact h _ le_rfl

end Insertion

end Lax983985Proofs.Ten.Layers
end

end PartVistaInput

/- Lax983985Proofs.VistaClosing -/
section PartVistaClosing

/- # The closing matrix restricted to a ball of the augmented graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Six.Arcs
variable {V K : Type} {Γ G : SimpleGraph V} {d a : ℕ} {S : Finset V} {x y : V}
open Lax983985Proofs.Unified
variable [Fintype V] (A : Sites Γ K d) {m r : ℕ}

namespace Sites

def meets (G : SimpleGraph V) (z : V) (r : ℕ) (x y : V) :=
  Close G x z r ∧ Close G y z r ∧ ∃ i, x ∈ A.pos i ∧ y ∈ A.pos i

def closing (G : SimpleGraph V) (z : V) (r : ℕ) : Kernel V where
  w x y := if A.meets G z r x y then 1 else 0
  nn _ _ := by split <;> simp

omit [Fintype V] in
lemma closing_symm (z : V) (r : ℕ) : (A.closing G z r).Symmetric := by
  have rev {x y} : A.meets G z r x y → A.meets G z r y x := by
    rintro ⟨u,v,i,a,b⟩
    exact ⟨v,u,i,b,a⟩
  exact fun x y => if_congr ⟨rev,rev⟩ rfl rfl

theorem closing_mass (h : BallCount A G) (big : 1 ≤ d) (z : V) (rp : 1 ≤ r) :
    (A.closing G z r).Mass (128*scale d*(r:ℝ)^2*log (d:ℝ)) := by
  have row (x) : ∑ y, (A.closing G z r).w x y ≤ 128*scale d*(r:ℝ)^2*log (d:ℝ) := by
    let s := univ.filter (A.meets G z r x)
    have eq : (∑ y, (A.closing G z r).w x y) = (s.card:ℝ) := by simp [s,closing]
    rw [eq]
    by_cases ne : s.Nonempty
    · obtain ⟨y,hy⟩ := ne
      obtain ⟨_,_,i,hx,_⟩ := (mem_filter.mp hy).2
      have sub : (s:Set V) ⊆ (A.pos i : Set V) ∩ Lax983985Proofs.Six.Arcs.ball G z r := by
        intro v hv
        obtain ⟨_,near,j,hj,hv⟩ := (mem_filter.mp hv).2
        have e : i = j := by
          by_contra no
          exact disjoint_left.mp (A.separate _ _ no) hx hj
        subst j
        exact ⟨hv,near⟩
      rw [← Set.ncard_coe_finset]
      exact (Nat.cast_le.mpr (Set.ncard_le_ncard sub)).trans (h i z _ rp)
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (scale_pos _).le)
      (sq_nonneg _)) (log_nonneg (by exact_mod_cast big))
  refine ⟨row,fun y => ?_⟩
  exact (sum_congr rfl fun x _ => A.closing_symm z r x y).le.trans (row y)

end Sites

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaClosing

/- Lax983985Proofs.VistaOpening -/
section PartVistaOpening

/- # Closing returns at the new length bound, including the previous matrix criterion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Six.Arcs
variable {V K : Type} {Γ G : SimpleGraph V} {d a : ℕ} {S : Finset V} {x y : V}
open Lax983985Proofs.Unified
variable [Fintype V] (A : Sites Γ K d) {m r : ℕ}

theorem Sites.closing_at_budget (h : BallCount A G) (big : 1 ≤ d)
    (room : ClosingRoom d) (z : V) (rp : 1 ≤ r) :
    (A.closing G z (lengthBudget d r)).Mass (scale d^2600*(r:ℝ)^2) ∧
    (A.closing G z (lengthBudget d r)).Mass (Lax983985Proofs.Ten.Returns.jump d r) := by
  have b := A.closing_mass h big z (length_pos d rp)
  obtain ⟨a,c⟩ := room r
  exact ⟨⟨fun x => (b.1 x).trans a,fun y => (b.2 y).trans a⟩,
    ⟨fun x => (b.1 x).trans (a.trans c),fun y => (b.2 y).trans (a.trans c)⟩⟩

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaOpening


/- Lax983985Proofs.VistaCredit -/
section PartVistaCredit

/- # Explicit slack for the ordinary widths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {G H : SimpleGraph V} {r w δ α b : ℝ}
open Insertion
variable {f g : V → ℝ}
namespace Charges

lemma ratio_charge : 200*ratio ≤ chargeLimit := by
  unfold ratio chargeLimit accuracy
  norm_num

lemma tiny_width (h : 81 ≤ D) (w0 : 0 ≤ w) :
    D^1080 * (2*D*w) ≤ ratio*(D^1200*w) := by
  have hp : 1 ≤ D := by linarith only [h]
  have l : 2 ≤ ratio*D^119 := by
    have p : (81:ℝ)^10 ≤ D^119 :=
      (pow_le_pow_left₀ (by norm_num) h 10).trans (pow_le_pow_right₀ hp (by decide))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left p ratio_pos.le)
    unfold ratio accuracy
    norm_num
  calc
    _ = 2*(D^1081*w) := by rw [pow_succ D 1080]; ring
    _ ≤ ratio*D^119*(D^1081*w) :=
      mul_le_mul_of_nonneg_right l (mul_nonneg (pow_nonneg (by linarith only [hp]) _) w0)
    _ = _ := by rw [mul_assoc,← mul_assoc (D^119),← pow_add]

lemma scaled_width (h : 81 ≤ D) (v0 : 0 ≤ t)
    (thin : D^1080*t ≤ ratio*w) : t ≤ ratio*w :=
  le_trans (le_mul_of_one_le_left v0 (one_le_pow₀ (by linarith only [h]))) thin

lemma cost_bound (h : 81 ≤ D) (v0 : 0 ≤ t) (size : b ≤ 2)
    (le : δ ≤ t) (thin : D^1080*t ≤ ratio*w) :
    25*δ + 2*(25*t) + (100+b)*D^1080*t ≤ chargeLimit*w := by
  have p : 1 ≤ D^1080 := one_le_pow₀ (by linarith only [h])
  have hn := le_mul_of_one_le_left v0 p
  have wp : 0 ≤ w := nonneg_of_mul_nonneg_right ((v0.trans hn).trans thin) ratio_pos
  have l := mul_le_mul_of_nonneg_right size (v0.trans hn)
  linarith only [hn,v0,le,l,thin,mul_le_mul_of_nonneg_right ratio_charge wp]

end Charges

end Lax983985Proofs.Ten.Layers
end

end PartVistaCredit

/- Lax983985Proofs.VistaSigned -/
section PartVistaSigned

/- # Testing a whole layer with a signed average -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {G H : SimpleGraph V} {r w δ α b : ℝ}
open Insertion
variable {f g : V → ℝ}
namespace Charges

def signed (σ g : V → ℝ) (S : Finset V) : ℝ := ∑ x ∈ S, σ x*g x

lemma band_bound (L : Layer R S σ a d D Λ t) (room : Room d D Λ) (hf : Binary f) :
    |signed σ (R.avg f) S| ≤ 25*t*R.energy f := by
  have identity :
      signed σ (R.avg f) S =
        ∑ i, L.weights.X i * (ori R S σ).grad (restrict S (R.avg f)) i := by
    rw [← (ori R S σ).pair,signed,sum_subtype S (fun _ => Iff.rfl)]
    exact sum_congr rfl fun i _ => by
      rw [(ori R S σ).div_mass (arc_shores L.signs S),L.weights.stochastic,mul_one]
      rfl
  rw [identity]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (L.smooth_variation room hf))
  exact le_of_eq (sum_congr rfl fun i _ => by
    rw [abs_mul,abs_of_nonneg (L.weights.positive i).le])

lemma cost_mono (sub : G ≤ H) (g : V → ℝ) : edgeCost G g ≤ edgeCost H g := by
  unfold edgeCost
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases e : G.Adj u v
  · simp [e,sub e]
  rw [if_neg e]
  split
  · exact abs_nonneg _
  exact le_rfl

lemma cost_nonneg (G : SimpleGraph V) (g : V → ℝ) : 0 ≤ edgeCost G g := by
  unfold edgeCost
  refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
  split
  · exact abs_nonneg _
  exact le_rfl

end Charges

end Lax983985Proofs.Ten.Layers
end

end PartVistaSigned

/- Lax983985Proofs.VistaDegreeTest -/
section PartVistaDegreeTest

/- # Signed degree test in a graph joining opposite shores -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {G H : SimpleGraph V} {r w δ α b : ℝ}
open Insertion
variable {f g : V → ℝ}
namespace Charges

def degreeTest (σ g : V → ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ x, σ x*((G.neighborSet x).ncard:ℝ)*g x

theorem degree_bound (s : ∀ x, σ x = 1 ∨ σ x = -1)
    (h : Opposite G σ) (g : V → ℝ) :
    2*|degreeTest σ g G| ≤ edgeCost G g := by
  let v (x y : V) : ℝ := if G.Adj x y then σ x*g x else 0
  have eq : degreeTest σ g G = ∑ x, ∑ y, v x y := by
    refine sum_congr rfl fun x _ => ?_
    rw [← amount_all,amount,Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun y _ => by
      unfold v
      split <;> simp
  have id : 2*degreeTest σ g G = ∑ x, ∑ y, (v x y + v y x) := by
    simp_rw [sum_add_distrib]
    rw [eq,two_mul]
    congr 1
    exact sum_comm
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,id]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_))
  by_cases e : G.Adj x y
  · simp only [v,if_pos e,if_pos e.symm,gap]
    have a : σ y = -σ x := h e.symm
    rw [a,neg_mul,← sub_eq_add_neg,← mul_sub,abs_mul]
    rcases s x with k|k <;> simp [k]
  simp [v,e,mt SimpleGraph.Adj.symm e]

end Charges

end Lax983985Proofs.Ten.Layers
end

end PartVistaDegreeTest

/- Lax983985Proofs.VistaLegs -/
section PartVistaLegs

/- # The union of boundary paths and its exact degree at each vertex -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified
variable {V L : Type} {Γ J : SimpleGraph V} {d a : ℕ} {T S : Finset V} {x y : V}
variable [Fintype V]
open Lax983985Proofs.Six Lax983985Proofs.Six.Arcs
namespace Frame
variable (F : Frame Γ J T S d a)

abbrev Selection := ∀ i : ↥T, Fin (Branch.groups (F.options.depth i + 1))
variable (z : F.Selection)

abbrev branch (i : ↥T) : F.Choice := ⟨i,z i⟩

abbrev leg (i : ↥T) := F.options.walk (F.branch z i)

def covered (x : V) : Prop := ∃ i, x ∈ (F.leg z i).support

def legs : SimpleGraph V where
  Adj x y := ∃ i, (F.leg z i).toSubgraph.Adj x y
  symm := ⟨by rintro x y ⟨i,e⟩; exact ⟨i,e.symm⟩⟩
  loopless := ⟨by rintro x ⟨i,e⟩; exact e.adj_sub.ne rfl⟩

lemma legs_le : F.legs z ≤ F.H := by
  rintro x y ⟨i,e⟩
  exact e.adj_sub

lemma covers_source (hx : x ∈ T) : F.covered z x :=
  ⟨⟨x,hx⟩,(F.leg z ⟨x,hx⟩).start_mem_support⟩

lemma covers_subset (hx : F.covered z x) : x ∈ T ∪ S := by
  obtain ⟨i,hi⟩ := hx
  exact F.contained (F.branch z i) (by rw [F.support]; exact hi)

lemma leg_unique {i j : ↥T} (hi : x ∈ (F.leg z i).support)
    (hj : x ∈ (F.leg z j).support) : i = j := by
  by_contra h
  exact disjoint_left.mp (F.options.separate (F.branch z i) (F.branch z j) h)
    (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)

lemma legs_degree (dis : Disjoint T S) (x : V) :
    ((F.legs z).neighborSet x).ncard =
      if F.covered z x then (if x ∈ T ∨ x ∈ F.ring.positions then 1 else 2) else 0 := by
  by_cases h : F.covered z x
  · rw [if_pos h]
    obtain ⟨i,hi⟩ := h
    have eq : (F.legs z).neighborSet x = (traceGraph (F.leg z i)).neighborSet x := by
      ext y
      constructor
      · rintro ⟨j,e⟩
        have ij := F.leg_unique z hi (Walk.mem_support_of_adj_toSubgraph e)
        subst j
        exact e
      exact fun e => ⟨i,e⟩
    have apart : i.val ≠ F.options.dest (F.branch z i) := fun e =>
      disjoint_left.mp dis (e ▸ i.property) (F.in_band _)
    rw [eq,trace_degree _ (F.options.path _) apart hi]
    have iff : x = i.val ∨ x = F.options.dest (F.branch z i) ↔
        x ∈ T ∨ x ∈ F.ring.positions := by
      refine ⟨?_,?_⟩
      · rintro (rfl|rfl)
        · exact Or.inl i.property
        exact Or.inr (F.options.terminal _)
      intro a
      rcases F.options.internal (F.branch z i) x hi with e|e|b
      · exact Or.inl e
      · exact Or.inr e
      rcases a with t|p
      · exact (disjoint_left.mp dis t (F.ring.remaining_subset b)).elim
      exact (disjoint_left.mp F.ring.separate b p).elim
    simp only [iff]
  have eq : (F.legs z).neighborSet x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro y ⟨i,e⟩
    exact h ⟨i,Walk.mem_support_of_adj_toSubgraph e⟩
  simp [eq,h]

end Frame

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaLegs

/- Lax983985Proofs.VistaLeftover -/
section PartVistaLeftover

/- # Demand remaining after the cycles and boundary paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified
variable {V L : Type} {Γ J : SimpleGraph V} {d a : ℕ} {T S : Finset V} {x y : V}
variable [Fintype V]
open Lax983985Proofs.Six Lax983985Proofs.Six.Arcs Lax983985Proofs.Short
namespace Frame
variable (F : Frame Γ J T S d a)

lemma ring_degree (x : V) :
    (F.ring.traces.neighborSet x).ncard = if x ∈ F.ring.positions then 2 else 0 := by
  by_cases h : x ∈ F.ring.positions
  · rw [if_pos h]
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp h
    let i : ↥F.ring.parts := ⟨A,ha⟩
    have mem : x ∈ foot (F.ring.cycle i).walk := by rw [(F.ring.cycle i).site]; exact hx
    have sub : (traceGraph (F.ring.cycle i).walk).neighborSet x ⊆ F.ring.traces.neighborSet x :=
      fun _ e => ⟨i,e⟩
    exact le_antisymm (F.ring.trace_degree x)
      (((F.ring.cycle i).cycle.ncard_neighborSet_toSubgraph_eq_two mem).ge.trans
        (Set.ncard_le_ncard sub))
  have eq : F.ring.traces.neighborSet x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro y ⟨i,e⟩
    exact h (mem_biUnion.mpr ⟨i.val,i.property,F.ring.member_of_trace i e⟩)
  simp [h,eq]

variable (z : F.Selection)

/-- Only the restriction to S is used as an insertion demand. -/
def demand (x : V) : ℕ := if F.covered z x then 0 else if x ∈ F.ring.positions then 1 else 2

lemma demand_le : Insertion.Demand S (F.demand z) := by
  intro x _
  unfold demand
  split_ifs <;> decide

lemma count (dis : Disjoint T S) (x : V) :
    (if x ∈ S then (F.demand z x : ℝ) else 0) +
      ((F.legs z).neighborSet x).ncard + (F.ring.traces.neighborSet x).ncard/2 =
        (if x ∈ T then 1 else 0) + (if x ∈ S then 2 else 0) := by
  rw [F.legs_degree z dis,F.ring_degree]
  by_cases hx : x ∈ T
  · have ns := disjoint_left.mp dis hx
    have np : x ∉ F.ring.positions := fun h => ns (F.ring.subset h)
    simp [hx,ns,np,F.covers_source z hx]
  by_cases hs : x ∈ S
  · by_cases a : F.covered z x <;> by_cases b : x ∈ F.ring.positions <;>
      norm_num [demand,a,b,hx,hs]
  have np : x ∉ F.ring.positions := fun h => hs (F.ring.subset h)
  have nc : ¬ F.covered z x := fun h => (not_or.mpr ⟨hx,hs⟩) (mem_union.mp (F.covers_subset z h))
  simp [hx,hs,np,nc]

end Frame

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaLeftover

/- Lax983985Proofs.VistaSubtract -/
section PartVistaSubtract

/- # Incidence subtraction and variation of the remaining demand -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified
variable {V L : Type} {Γ J : SimpleGraph V} {d a : ℕ} {T S : Finset V} {x y : V}
variable [Fintype V]
open Lax983985Proofs.Six Lax983985Proofs.Six.Arcs
namespace Frame
variable (F : Frame Γ J T S d a)
open Charges Insertion Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (z : F.Selection) {σ g f : V → ℝ}

lemma subtract (dis : Disjoint T S) (σ g : V → ℝ) :
    (∑ x ∈ S, σ x*(F.demand z x:ℝ)*g x) +
      degreeTest σ g (F.legs z) + degreeTest σ g F.ring.traces/2 =
      signed σ g T + 2*signed σ g S := by
  have filt (A : Finset V) : (univ.filter fun x => x ∈ A) = A := by ext; simp
  have sumid (A : Finset V) (h : V → ℝ) : ∑ x ∈ A, h x =
      ∑ x, if x ∈ A then h x else 0 := by rw [← sum_filter,filt]
  unfold signed degreeTest
  rw [sumid S (fun x => σ x*(F.demand z x:ℝ)*g x),
      sumid T (fun x => σ x*g x),sumid S (fun x => σ x*g x),Finset.mul_sum,
      Finset.sum_div,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have eq := congrArg (fun r : ℝ => σ x*r*g x) (F.count z dis x)
  split_ifs at eq ⊢ <;> linarith only [eq]

theorem initial_cost (dis : Disjoint T S) {R : Weight V} (s : Sides R σ)
    (cross : Opposite Γ σ) (g : V → ℝ) :
    |∑ x ∈ S, σ x*(F.demand z x:ℝ)*g x| ≤
      |signed σ g T| + 2*|signed σ g S| + edgeCost F.H g := by
  have H : Opposite F.H σ := fun _ _ e => cross (F.sub e)
  have a := Charges.degree_bound s.sign (G := F.legs z) (fun _ _ e => H (F.legs_le z e)) g
  have b := Charges.degree_bound s.sign (G := F.ring.traces)
    (fun _ _ e => H (F.use (F.ring.trace_sub e))) g
  have k := F.subtract z dis σ g
  have c := cost_mono (F.legs_le z) g
  have d := cost_mono (F.ring.trace_sub.trans F.use) g
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [k,a,b,c,d,cost_nonneg F.H g,
      le_abs_self (degreeTest σ g (F.legs z)),le_abs_self (degreeTest σ g F.ring.traces),
      neg_le_abs (signed σ g T),neg_le_abs (signed σ g S)]
  linarith only [k,a,b,c,d,cost_nonneg F.H g,
    neg_le_abs (degreeTest σ g (F.legs z)),neg_le_abs (degreeTest σ g F.ring.traces),
    le_abs_self (signed σ g T),le_abs_self (signed σ g S)]

end Frame

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaSubtract

/- Lax983985Proofs.VistaOrdinary -/
section PartVistaOrdinary

/- # All boundary choices are served by one ordinary insertion graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {L M : Finset (Fin q)} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Insertion
open Charges Trees
variable {I : Type} [Fintype I] {color : V → I} {E : Trees.Frame Γ J T S d a}
    {D₁ D₂ : Finset V} (ins : Insertions p j s)

include pkg prep in
lemma Packets.graph_signs (tgt : Band p j s S t) : Opposite Γ (signs p.A) := by
  have dp : 0 < (d:ℝ) := by linarith only [pkg.2.2.2.1.dp]
  intro x y h
  exact (tgt.layer pkg).signs.opposite x y (lt_of_lt_of_le (by positivity)
    (prep.metric.lower x y h))

include pkg prep in
theorem Trees.Frame.balanced (cert : E.Certified R t color)
    (src : Band p j s T v) (tgt : Band p j s S t) (dis : Disjoint T S)
    (small : v ≤ t) (two : Fintype.card I ≤ 2) (thin : scale d^1080*t ≤ ratio*w)
    (z : E.Selection) : Balanced R (signs p.A) S (E.demand z) w chargeLimit := by
  intro f hf
  have room := pkg.2.2.2.1
  have p₁ := band_bound (src.layer pkg) room hf
  have p₂ := band_bound (tgt.layer pkg) room hf
  have base := E.initial_cost z dis (tgt.layer pkg).signs (pkg.graph_signs prep tgt) (R.avg f)
  obtain ⟨H,_,eq,cost⟩ := cert
  rw [eq] at base
  have c := (cost_mono (within_le H color) (R.avg f)).trans (cost f hf)
  have paid := cost_bound room.big (tgt.positive pkg).le
    (show (Fintype.card I:ℝ) ≤ 2 by exact_mod_cast two) small thin
  linarith only [base,p₁,p₂,c,mul_le_mul_of_nonneg_right paid (R.energy_nonneg f)]

include pkg prep ins in
theorem ordinary_station (cert : E.Certified R t color)
    (src : Band p j s T v) (tgt : Band p j s S t) (dis : Disjoint T S)
    (small : v ≤ t) (two : Fintype.card I ≤ 2) (thin : scale d^1080*t ≤ ratio*w)
    (left : Band p j s D₁ w) (right : Band p j s D₂ w) (sep : Separate D₁ D₂ S) :
    ∃ H, Station Γ H R (signs p.A) D₁ D₂ S (scale d) w chargeLimit ∧
      ∀ z : E.Selection, Inserted H D₁ D₂ S (E.demand z) := by
  have light := scaled_width pkg.2.2.2.1.big (tgt.positive pkg).le thin
  obtain ⟨H,st⟩ := ins D₁ D₂ w left right S t tgt sep light
  exact ⟨H,st,fun z => st.serve _ (E.demand_le z)
    (Trees.Frame.balanced pkg prep cert src tgt dis small two thin z)⟩

end Lax983985Proofs.Ten.Layers
end

end PartVistaOrdinary

/- Lax983985Proofs.VistaCore -/
section PartVistaCore

/- # Connected graphs on a band and contacts between two equal bands -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {G H : SimpleGraph V} {r w δ α b : ℝ}
open Insertion
variable {f g : V → ℝ}
namespace Access

/-- A connected graph supported on a band. -/
structure Core (Γ H : SimpleGraph V) (R : Weight V) (σ : V → ℝ)
    (S : Finset V) (D t : ℝ) : Prop where
  sub : H ≤ Γ
  cost : ∀ f, Binary f → edgeCost H (R.avg f) ≤ 100*D*t*R.energy f
  inside : ∀ ⦃x y⦄, H.Adj x y → x ∈ S
  cross : Opposite H σ
  degree : Bounded H (3*D/2)
  neighbor : ∀ x ∈ S, ∃ y, H.Adj x y
  conn : ∀ x ∈ S, ∀ y ∈ S, H.Reachable x y

lemma core (L : Receiver Γ R S σ a d D Λ t) :
    Core Γ (graph L.x L.layer.signs) R σ S D t := by
  have dn := L.allowed.pos
  have low := mul_le_mul_of_nonneg_right L.allowed.small dn.le
  refine ⟨L.sub,L.variation,fun _ _ e => (graph_inside L.layer.signs e).1,
    graph_opposite L.layer.signs,?_,?_,?_⟩
  · intro x
    by_cases h : x ∈ S
    · linarith only [dn,low,(abs_le.mp (L.degree ⟨x,h⟩)).2]
    have empty : (graph L.x L.layer.signs).neighborSet x = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ e => h (graph_inside L.layer.signs e).1
    rw [empty,Set.ncard_empty,Nat.cast_zero]
    positivity
  · intro x h
    by_contra none
    have empty : (graph L.x L.layer.signs).neighborSet x = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y e => none ⟨y,e⟩
    have k := (abs_le.mp (L.degree ⟨x,h⟩)).1
    dsimp only at k
    rw [empty,Set.ncard_empty,Nat.cast_zero] at k
    linarith only [dn,low,k]
  intro x hx y hy
  let inc : induced L.x L.layer.signs →g graph L.x L.layer.signs :=
    ⟨Subtype.val,fun e => e⟩
  exact (L.connected.preconnected ⟨x,hx⟩ ⟨y,hy⟩).map inc

/-- The two graphs with interchanged shores have disjoint supports. -/
structure Between (Γ H : SimpleGraph V) (R : Weight V) (S T : Finset V) (D t : ℝ) : Prop where
  sub : H ≤ Γ
  cost : ∀ f, Binary f → edgeCost H (R.avg f) ≤ 200*D*t*R.energy f
  degree : Bounded H (3*D/2)
  touch : ∀ x ∈ S, ∃ y ∈ T, H.Adj x y
  cross : ∀ ⦃x y⦄, H.Adj x y → (x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S)

theorem between (sign : ∀ x, σ x = 1 ∨ σ x = -1) (dis : Disjoint S T)
    (l : Core Γ G R σ (mixed σ S T) D t) (r : Core Γ H R σ (mixed σ T S) D t) :
    Between Γ (G ⊔ H) R S T D t := by
  have sep : Disjoint (mixed σ S T) (mixed σ T S) :=
    (mixed_separate (σ := σ) (U := ∅) ⟨dis,by simp,by simp⟩).st
  have cross : ∀ ⦃x y⦄, (G ⊔ H).Adj x y → (x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S) := by
    rintro x y (e|e)
    · exact mixed_edge (l.inside e) (l.inside e.symm) (l.cross e)
    exact (mixed_edge (r.inside e) (r.inside e.symm) (r.cross e)).symm
  refine ⟨sup_le l.sub r.sub,?_,?_,?_,cross⟩
  · intro f hf
    exact (edge_union _ _ _).trans ((add_le_add (l.cost f hf) (r.cost f hf)).trans_eq (by ring))
  · intro x
    by_cases h : x ∈ mixed σ S T
    · have eq : (G ⊔ H).neighborSet x = G.neighborSet x := by
        ext y
        exact ⟨fun e => Or.resolve_right e fun b => disjoint_left.mp sep h (r.inside b),Or.inl⟩
      rw [eq]
      exact l.degree x
    have eq : (G ⊔ H).neighborSet x = H.neighborSet x := by
      ext y
      exact ⟨fun e => Or.resolve_left e fun b => h (l.inside b),Or.inr⟩
    rw [eq]
    exact r.degree x
  intro x hx
  have mem : x ∈ mixed σ S T ∪ mixed σ T S := by rw [mixed_union sign]; exact mem_union_left _ hx
  have meet : ∃ y, (G ⊔ H).Adj x y := by
    rcases mem_union.mp mem with m|m
    · obtain ⟨y,e⟩ := l.neighbor _ m
      exact ⟨y,Or.inl e⟩
    obtain ⟨y,e⟩ := r.neighbor _ m
    exact ⟨y,Or.inr e⟩
  obtain ⟨y,e⟩ := meet
  exact ⟨y,((cross e).resolve_right (fun v => disjoint_left.mp dis hx v.1)).2,e⟩

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaCore

/- Lax983985Proofs.VistaRow -/
section PartVistaRow

/- # Paying for a balanced split by the rows of a connected graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Pairing
open SimpleGraph
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {S T A B X Y : Finset V} {x y z : V}

/-- Pay for any newly used edge from the row of the new vertex. -/
def row (G : SimpleGraph V) (f : V → ℝ) (x : V) :=
  ∑ y, if G.Adj x y then gap f x y else 0

def budget (G : SimpleGraph V) (S : Finset V) (f : V → ℝ) := ∑ x ∈ S, row G f x
def Small (G : SimpleGraph V) (S A B : Finset V) :=
  ∀ f : V → ℝ, |(∑ x ∈ A, f x) - ∑ x ∈ B, f x| ≤ budget G S f

def Split (G : SimpleGraph V) (S X : Finset V) :=
  ∃ A B, Disjoint A B ∧ A ∪ B = X ∧ Small G S A B

def Ready (G : SimpleGraph V) (S : Finset V) :=
  ∀ X ⊆ S, Even X.card → Split G S X

lemma row_nn (G : SimpleGraph V) (f : V → ℝ) (x : V) : 0 ≤ row G f x := by
  refine sum_nonneg fun y _ => ?_
  split
  · exact abs_nonneg _
  exact le_rfl

lemma row_edge (h : G.Adj x y) (f : V → ℝ) : gap f x y ≤ row G f x := by
  unfold row
  refine le_trans ?_ (single_le_sum (f := fun z => if G.Adj x z then gap f x z else 0)
    (fun z _ => ?_) (mem_univ y))
  · simp [h]
  split
  · exact abs_nonneg _
  exact le_rfl

lemma Small.card (h : Small G S A B) : A.card = B.card := by
  have q := h (fun _ => 1)
  have z (u) : row G (fun _ => 1) u = 0 := by simp [row,gap]
  simp [budget,z,abs_nonpos_iff] at q
  exact_mod_cast sub_eq_zero.mp q

lemma Small.flip (h : Small G S A B) : Small G S B A := by
  intro f
  rw [abs_sub_comm]
  exact h f

lemma Small.add (h : Small G S A B) (new : x ∉ S) (e : G.Adj x y)
    (a : x ∉ A) (b : y ∉ B) : Small G (insert x S) (insert x A) (insert y B) := by
  intro f
  rw [sum_insert a,sum_insert b,budget,sum_insert new,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (row_edge e f) (h f))

lemma Small.change (h : Small G S (insert y A) B) (new : x ∉ S) (e : G.Adj x y)
    (a : x ∉ A) (b : y ∉ A) : Small G (insert x S) (insert x A) B := by
  intro f
  have m := h f
  rw [sum_insert b] at m
  rw [sum_insert a,budget,sum_insert new]
  have eq : f x + ∑ x ∈ A, f x - ∑ x ∈ B, f x =
      (f x - f y) + ((f y + ∑ x ∈ A, f x) - ∑ x ∈ B, f x) := by ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add (row_edge e f) m)

end Pairing

end Lax983985Proofs.Ten.Layers
end

end PartVistaRow

/- Lax983985Proofs.VistaAttach -/
section PartVistaAttach

/- # Extending the split one vertex at a time -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Pairing
open SimpleGraph
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {S T A B X Y : Finset V} {x y z : V}

lemma Split.monotone (h : Split G S X) (inc : S ⊆ T) : Split G T X := by
  obtain ⟨A,B,d,eq,sm⟩ := h
  exact ⟨A,B,d,eq,fun f => (sm f).trans (sum_le_sum_of_subset_of_nonneg inc
    (fun z _ _ => row_nn G f z))⟩

lemma Split.plus (h : Split G S X) (inc : X ⊆ S) (new : x ∉ S) (miss : y ∉ X)
    (e : G.Adj x y) : Split G (insert x S) (insert x (insert y X)) := by
  obtain ⟨A,B,d,rfl,sm⟩ := h
  have a : x ∉ A := fun m => new (inc (mem_union_left _ m))
  have b : x ∉ B := fun m => new (inc (mem_union_right _ m))
  have c := not_or.mp (mt mem_union.mpr miss)
  refine ⟨insert x A,insert y B,?_,?_,sm.add new e a c.2⟩
  · apply Finset.disjoint_left.mpr
    intro z h k
    rcases mem_insert.mp h with rfl|h <;> rcases mem_insert.mp k with t|t
    · exact e.ne t
    · exact b t
    · exact c.1 (t ▸ h)
    exact disjoint_left.mp d h t
  ext z
  simp only [mem_union,mem_insert]
  grind

lemma Split.swap (h : Split G S (insert y X)) (inc : X ⊆ S)
    (new : x ∉ S) (miss : y ∉ X) (e : G.Adj x y) : Split G (insert x S) (insert x X) := by
  have get : ∃ A B, Disjoint A B ∧ A ∪ B = insert y X ∧ Small G S A B ∧ y ∈ A := by
    obtain ⟨A,B,d,eq,m⟩ := h
    have yy : y ∈ A ∪ B := eq.symm ▸ mem_insert_self _ _
    rcases mem_union.mp yy with a|b
    · exact ⟨A,B,d,eq,m,a⟩
    exact ⟨B,A,d.symm,(union_comm _ _).trans eq,m.flip,b⟩
  obtain ⟨A,B,d,eq,sm,ha⟩ := get
  have yb := disjoint_left.mp d ha
  have id : A.erase y ∪ B = X := by
    ext z
    have zz := Finset.ext_iff.mp eq z
    by_cases zy : z = y
    · subst z
      simp [yb,miss]
    simp [zy] at zz ⊢
    exact zz
  have xn : x ∉ A.erase y ∪ B := fun hx => new (inc (id ▸ hx))
  have no := not_or.mp (mt mem_union.mpr xn)
  have neweq : insert x (A.erase y) ∪ B = insert x X := by rw [insert_union,id]
  rw [← insert_erase ha] at sm
  refine ⟨insert x (A.erase y),B,?_,neweq,sm.change new e no.1 (notMem_erase _ _)⟩
  refine disjoint_left.mpr fun z h hz => ?_
  rcases mem_insert.mp h with rfl|m
  · exact no.2 hz
  exact disjoint_left.mp d (mem_of_mem_erase m) hz

lemma Ready.attach (h : Ready G S) (new : x ∉ S) (old : y ∈ S) (e : G.Adj x y) :
    Ready G (insert x S) := by
  intro X inc even
  by_cases m : x ∈ X
  · have sub : X.erase x ⊆ S := by
      intro z hz
      exact (mem_insert.mp (inc (mem_of_mem_erase hz))).resolve_left (mem_erase.mp hz).1
    have n := card_pos.mpr (show X.Nonempty from ⟨x,m⟩)
    obtain ⟨k,hk⟩ := even
    by_cases yo : y ∈ X.erase x
    · have ev : Even ((X.erase x).erase y).card := by
        rw [card_erase_of_mem yo,card_erase_of_mem m]
        exact ⟨k-1,by omega⟩
      have sub' := (erase_subset y _).trans sub
      have step := (h _ sub' ev).plus sub' new (notMem_erase y _) e
      rwa [insert_erase yo,insert_erase m] at step
    have ev : Even (insert y (X.erase x)).card := by
      rw [card_insert_of_notMem yo,card_erase_of_mem m]
      exact ⟨k,by omega⟩
    have step := (h _ (insert_subset old sub) ev).swap sub new yo e
    rwa [insert_erase m] at step
  have sub : X ⊆ S := fun z hz => (mem_insert.mp (inc hz)).resolve_left
    (fun zx => m (zx ▸ hz))
  exact (h X sub even).monotone (subset_insert _ _)

end Pairing

end Lax983985Proofs.Ten.Layers
end

end PartVistaAttach

/- Lax983985Proofs.VistaEven -/
section PartVistaEven

/- # Balancing any even subset in one connected component -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Pairing
open SimpleGraph
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {S T A B X Y : Finset V} {x y z : V}

lemma empty (G : SimpleGraph V) (S : Finset V) : Split G S ∅ := by
  refine ⟨∅,∅,by simp,by simp,?_⟩
  intro f
  simpa using (show 0 ≤ budget G S f from sum_nonneg fun x _ => row_nn G f x)

lemma singleton (G : SimpleGraph V) (x : V) : Ready G {x} := by
  intro X sub e
  have k := card_le_card sub
  rw [card_singleton] at k
  obtain ⟨n,h⟩ := e
  have z : X.card = 0 := by omega
  rw [card_eq_zero.mp z]
  exact empty _ _

theorem of_reachable (conn : ∀ x ∈ X, ∀ y ∈ X, G.Reachable x y) (even : Even X.card) :
    Split G univ X := by
  rcases eq_empty_or_nonempty X with rfl|⟨x,hx⟩
  · exact empty _ _
  let P := univ.filter fun S : Finset V => x ∈ S ∧ Ready G S
  have init : {x} ∈ P := mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,singleton _ _⟩
  obtain ⟨S,hs,maxi⟩ := exists_max_image P Finset.card ⟨_,init⟩
  obtain ⟨xS,r⟩ := (mem_filter.mp hs).2
  have closed (u v : V) (old : u ∈ S) (e : G.Adj u v) : v ∈ S := by
    by_contra miss
    have h : insert v S ∈ P := mem_filter.mpr
      ⟨mem_univ _,mem_insert_of_mem xS,r.attach miss old e.symm⟩
    have q := maxi _ h
    rw [card_insert_of_notMem miss] at q
    omega
  have sub : X ⊆ S := by
    intro y hy
    have path := conn x hx y hy
    rw [reachable_iff_reflTransGen] at path
    clear hy
    induction path with
    | refl => exact xS
    | tail _ e ih => exact closed _ _ ih e
  exact (r X sub even).monotone (subset_univ _)

end Pairing

end Lax983985Proofs.Ten.Layers
end

end PartVistaEven

/- Lax983985Proofs.VistaPassage -/
section PartVistaPassage

/- # Transfer and pairing in a common receiving band -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Pairing
open SimpleGraph
variable {V : Type} [Fintype V] {G H : SimpleGraph V} {S T A B X Y : Finset V} {x y z : V}
open Lax983985Proofs.Transfer Lax983985Proofs.Orientation
variable {R : Weight V} {t α D : ℝ} {I : Type} [Fintype I]
  {l r : I → V} {U : Finset V}

def Passage (H : SimpleGraph V) (R : Weight V) (U S : Finset V) (t α : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (l r : I → V), (∀ i, l i ∈ U) → (∀ i, r i ∈ U) →
    Function.Injective l → Function.Injective r → (∀ i j, l i ≠ r j) →
    (∀ f, Binary f → |∑ i, (R.avg f (l i) - R.avg f (r i))| ≤ α*t*R.energy f) →
    DisjointRoutes H S l r

def Paired (H : SimpleGraph V) (S X : Finset V) : Prop :=
  ∃ A B, Disjoint A B ∧ A ∪ B = X ∧
    ∃ e : ↥A ≃ ↥B, DisjointRoutes H S (fun i : ↥A => i.val) (fun i => (e i).val)

theorem Passage.pair (h : Passage H R U S t α) (sub : X ⊆ U)
    (conn : ∀ x ∈ X, ∀ y ∈ X, G.Reachable x y) (even : Even X.card)
    (cost : ∀ f, Binary f → edgeCost G (R.avg f) ≤ α*t*R.energy f) :
    Paired H S X := by
  obtain ⟨A,B,dis,eq,sm⟩ := of_reachable conn even
  let e : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa using sm.card)
  subst X
  refine ⟨A,B,dis,rfl,e,h _ _ _ (fun i => sub (mem_union_left _ i.property))
    (fun i => sub (mem_union_right _ (e i).property)) Subtype.val_injective
    (Subtype.val_injective.comp e.injective) ?_ ?_⟩
  · intro i j eq
    exact disjoint_left.mp dis i.property (eq.symm ▸ (e j).property)
  intro f hf
  have m := sm (R.avg f)
  rw [sum_subtype A (fun _ => Iff.rfl),sum_subtype B (fun _ => Iff.rfl)] at m
  rw [sum_sub_distrib,e.sum_comp (fun x : ↥B => R.avg f x.val)]
  exact m.trans (cost f hf)

theorem Passage.transfer (h : Passage H R U S t α) (left : ∀ i, l i ∈ U)
    (right : ∀ i, r i ∈ U) (li : Function.Injective l) (ri : Function.Injective r)
    (apart : ∀ i j, l i ≠ r j) (routes : EdgeRoutes G l r)
    (cost : ∀ f, Binary f → edgeCost G (R.avg f) ≤ α*t*R.energy f) :
    DisjointRoutes H S l r :=
  h I l r left right li ri apart fun f hf => (routes.cost _).trans (cost f hf)

end Pairing

end Lax983985Proofs.Ten.Layers
end

end PartVistaPassage

/- Lax983985Proofs.VistaService -/
section PartVistaService

/- # Fresh transfer bands with a common variation budget -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {L M : Finset (Fin q)} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Insertion

namespace Pairing
open Lax983985Proofs.Transfer

structure Service (Γ H : SimpleGraph V) (R : Weight V) (T S : Finset V)
    (D t : ℝ) : Prop where
  sub : H ≤ Γ
  cost : ∀ f, Binary f → edgeCost H (R.avg f) ≤ 101*D*t*R.energy f
  paths : Passage H R T S t (2*accuracy)

def Services (p : Plan R orig q (ambient d)) (j : Fin q) (s : Draw (Positions p.parts)) :=
  ∀ S t, Band p j s S t → ∀ T v, Band p j s T v → Disjoint T S → v ≤ ratio*t →
    ∃ H, Service Γ H R T S (scale d) t

variable [UseFlow] [UseTransfer] in
theorem services (routing : Routing p j s a) (err : error (ambient d) (scale d) ≤ accuracy/2) :
    Services p j s := by
  intro S t tgt T v src dis slim
  obtain ⟨H,serve⟩ := routing S t tgt
  have light : 1000*v ≤ accuracy^2*t := by unfold ratio at slim; linarith only [slim]
  have sm : 2*accuracy ≤ 1/1024000 := by unfold accuracy; norm_num
  obtain ⟨B,_⟩ := serve T v src dis accuracy accuracy_pos (by linarith only [sm]) light err
  refine ⟨H.network B,H.network_sub B,?_,?_⟩
  · intro f hf
    refine (H.network_cost B hf).trans ?_
    have bound : 100+2*accuracy ≤ 101 := by linarith only [sm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound H.allowed.pos.le)
        H.layer.row.tp.le) (R.energy_nonneg f)
  intro I fi l r hl hr il ir cross test
  let left (i : I) : ↥T := ⟨l i,hl i⟩
  let right (i : I) : ↥T := ⟨r i,hr i⟩
  have u : Function.Injective left := fun _ _ e => il (congrArg Subtype.val e)
  have w : Function.Injective right := fun _ _ e => ir (congrArg Subtype.val e)
  have ab (i j) : left i ≠ right j := fun e => cross i j (congrArg Subtype.val e)
  have nn := accuracy_pos
  have result := H.pass B u w (by positivity) sm test
  refine result.paths u w ab dis le_sup_left ?_
  exact fun _ l _ r h => Or.inr ⟨h,Or.inl ⟨l,r⟩⟩

end Pairing

end Lax983985Proofs.Ten.Layers
end

end PartVistaService

/- Lax983985Proofs.VistaPool -/
section PartVistaPool

/- # Switch assignment and the size of every part of the root pool -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Six Lax983985Proofs.Ten.Returns Lax983985Proofs.Orientation
variable {V I C : Type} [Fintype V] {Γ J H G : SimpleGraph V} {S T U : Finset V}
  {x y : V} {color : V → C} {a d : ℕ} {R : Weight V} {t v : ℝ}

/-- All vertices of one switch become connected when both states can be used. -/
def bothStates (Q : Switch G) := Q.state false ⊔ Q.state true

omit [Fintype V] in
lemma switch_reach (Q : Switch G) (hx : x ∈ Q.site) : (bothStates Q).Reachable Q.a x := by
  have l : traceGraph (Q.left false) ≤ bothStates Q := le_sup_left.trans le_sup_left
  have r : traceGraph (Q.right true) ≤ bothStates Q := le_sup_right.trans le_sup_right
  exact Q.reach_site (b := false) le_sup_left
    ((trace_reach _ l (Q.left false).end_mem_support).trans
      (trace_reach _ r (Q.right true).end_mem_support).symm) hx

omit [Fintype V] in
lemma color_reach (h : (within H color).Reachable x y) : color x = color y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans e.2

structure Pool (J H : SimpleGraph V) (T S : Finset V) (a : ℕ) (color : V → C) where
  B : SimpleGraph V
  freq : B ≤ J
  use : B ≤ within H color
  pack : Packing (SwitchSite B a) S
  choices : Options (within H color) (fun i : ↥T => i.val)
    pack.remaining pack.positions (fun x => {x})
  pick : choices.Pick
  dis : Disjoint T S

theorem Alternatives.pool (h : Alternatives Γ J (within H color) T S d a)
    (dis : Disjoint T S) : Nonempty (Pool J H T S a color) := by
  obtain ⟨B,bj,bh,⟨W,⟨O⟩⟩,_⟩ := h
  exact ⟨⟨B,bj,bh,W,O,fun _ => ⟨0,Branch.groups_pos _⟩,dis⟩⟩

namespace Pool
variable (P : Pool J H T S a color)

abbrev Index := ↥P.pack.parts

def switches (i : P.Index) : Switch P.B :=
  Classical.choose (P.pack.valid.1 _ i.property).2.2

omit [Fintype V] in
lemma site (i : P.Index) : (P.switches i).site = (i.val:Set V) :=
  (Classical.choose_spec (P.pack.valid.1 _ i.property).2.2).1

omit [Fintype V] in
lemma size (i : P.Index) : i.val.card ≤ maxOrder a := by
  have h : (P.switches i).site.ncard ≤ maxOrder a :=
    (Classical.choose_spec (P.pack.valid.1 _ i.property).2.2).2
  rwa [P.site,Set.ncard_coe_finset] at h

omit [Fintype V] in
lemma site_in (i : P.Index) : i.val ⊆ S := (P.pack.valid.1 _ i.property).2.1

omit [Fintype V] in
lemma site_dis {i j : P.Index} (ne : i ≠ j) : Disjoint i.val j.val :=
  P.pack.valid.2 _ i.property _ j.property (fun e => ne (Subtype.ext e))

omit [Fintype V] in
lemma pos (i : P.Index) : i.val ⊆ P.pack.positions :=
  fun _ h => mem_biUnion.mpr ⟨i.val,i.property,h⟩

abbrev point (i : ↥T) := P.choices.dest ⟨i,P.pick i⟩
abbrev path (i : ↥T) := P.choices.walk ⟨i,P.pick i⟩

omit [Fintype V] in
lemma point_inj : Function.Injective P.point := by
  intro i j h
  exact congrArg Sigma.fst (P.choices.unique h)

omit [Fintype V] in
lemma landed (i : ↥T) : ∃ b : P.Index, P.point i ∈ b.val := by
  obtain ⟨u,h,k⟩ := mem_biUnion.mp (P.choices.terminal ⟨i,P.pick i⟩)
  exact ⟨⟨u,h⟩,k⟩

def part (i : ↥T) : P.Index := (P.landed i).choose
omit [Fintype V] in
lemma hit (i : ↥T) : P.point i ∈ (P.part i).val := (P.landed i).choose_spec

def fiber (b : P.Index) := univ.filter fun i => P.part i = b

omit [Fintype V] in
lemma fiber_size (b : P.Index) : (P.fiber b).card ≤ maxOrder a := by
  have sub : (P.fiber b).image P.point ⊆ b.val := by
    intro y hy
    obtain ⟨i,h,rfl⟩ := mem_image.mp hy
    rw [← (mem_filter.mp h).2]
    exact P.hit i
  rw [← card_image_of_injective _ P.point_inj]
  exact (card_le_card sub).trans (P.size b)

end Pool

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaPool

/- Lax983985Proofs.VistaTracks -/
section PartVistaTracks

/- # Edge-disjoint tracks to the designated switch terminals -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Six Lax983985Proofs.Ten.Returns Lax983985Proofs.Orientation
variable {V I C : Type} {Γ J H G : SimpleGraph V} {S T U : Finset V}
  {x y : V} {color : V → C} {a d : ℕ} {t v : ℝ}
namespace Pool
variable (P : Pool J H T S a color) {i j : ↥T}

def transit (i : ↥T) := bothStates (P.switches (P.part i))
def route (i : ↥T) := traceGraph (P.path i) ⊔ P.transit i
def endAt (b : P.Index) := (P.switches b).a
def terminal (i : ↥T) := P.endAt (P.part i)

lemma terminal_mem (i : ↥T) : P.terminal i ∈ (P.part i).val := by
  have h := (P.switches (P.part i)).a_mem
  rwa [P.site] at h

lemma terminal_in (i : ↥T) : P.terminal i ∈ S := P.site_in _ (P.terminal_mem i)

lemma route_le (i : ↥T) : P.route i ≤ within H color :=
  sup_le (P.path i).toSubgraph.spanningCoe_le
    ((sup_le ((P.switches (P.part i)).state_le _) ((P.switches (P.part i)).state_le _)).trans P.use)

lemma at_switch (i : ↥T) {z : V} (h : z ∈ (P.part i).val) :
    (P.route i).Reachable (P.terminal i) z := by
  have m : z ∈ (P.switches (P.part i)).site := by rw [P.site]; exact h
  exact (switch_reach _ m).mono le_sup_right

lemma reaches (i : ↥T) : (P.route i).Reachable i.val (P.terminal i) :=
  (trace_reach (P.path i) le_sup_left (P.path i).end_mem_support).trans
    (P.at_switch i (P.hit i)).symm

lemma same_color (i j : ↥T) (eq : P.part i = P.part j) : color i.val = color j.val := by
  have a := color_reach ((P.reaches i).mono (P.route_le i))
  have b := color_reach ((P.reaches j).mono (P.route_le j))
  unfold terminal at a b
  rw [eq] at a
  exact a.trans b.symm

lemma support_hit {b : P.Index} (hx : x ∈ (P.path i).support) (h : x ∈ b.val) :
    P.part i = b := by
  rcases P.choices.internal ⟨i,P.pick i⟩ x hx with rfl|rfl|m
  · exact (disjoint_left.mp P.dis i.property (P.site_in b h)).elim
  · by_contra ne
    exact disjoint_left.mp (P.site_dis ne) (P.hit i) h
  exact (disjoint_left.mp P.pack.separate m (P.pos b h)).elim

lemma route_in (h : (P.route i).Adj x y) :
    x ∈ (P.path i).support ∨ x ∈ (P.part i).val := by
  rcases h with k|(k|k)
  · exact Or.inl (Walk.mem_support_of_adj_toSubgraph k)
  · have m := (P.switches (P.part i)).mem_of_adj k
    rw [P.site] at m
    exact Or.inr m
  have m := (P.switches (P.part i)).mem_of_adj k
  rw [P.site] at m
  exact Or.inr m

lemma route_unique (a : (P.route i).Adj x y) (b : (P.route j).Adj x y) :
    P.part i = P.part j := by
  rcases P.route_in a with u|u <;> rcases P.route_in b with v|v
  · by_contra ne
    have n : i ≠ j := fun k => ne (congrArg P.part k)
    exact disjoint_left.mp (P.choices.separate ⟨i,P.pick i⟩ ⟨j,P.pick j⟩ n)
      (List.mem_toFinset.mpr u) (List.mem_toFinset.mpr v)
  · exact P.support_hit u v
  · exact (P.support_hit v u).symm
  by_contra ne
  exact disjoint_left.mp (P.site_dis ne) u v

variable {roots : I → ↥T}

def routes (one : Function.Injective (P.part ∘ roots)) :
    EdgeRoutes H (fun i => (roots i).val) (P.terminal ∘ roots) where
  track i := P.route (roots i)
  sub i := (P.route_le (roots i)).trans (within_le _ _)
  reach i := P.reaches (roots i)
  unique _ _ _ _ a b := one (P.route_unique a b)

end Pool

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaTracks

/- Lax983985Proofs.VistaAccess -/
section PartVistaAccess

/- # Transfer to every chosen terminal through the first fresh band -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Trees
open SimpleGraph Lax983985Proofs.Six Lax983985Proofs.Ten.Returns Lax983985Proofs.Orientation
variable {V I C : Type} {Γ J H G : SimpleGraph V} {S T U : Finset V}
  {x y : V} {color : V → C} {a d : ℕ} {t v : ℝ}
namespace Pool
variable (P : Pool J H T S a color) {i j : ↥T}

variable {roots : I → ↥T}

lemma left_injective (one : Function.Injective (P.part ∘ roots)) :
    Function.Injective (fun i => (roots i).val) := by
  intro i j h
  exact one (congrArg P.part (Subtype.ext h))

lemma right_injective (one : Function.Injective (P.part ∘ roots)) :
    Function.Injective (P.terminal ∘ roots) := by
  intro i j h
  apply one
  change P.part (roots i) = P.part (roots j)
  by_contra ne
  have m := P.terminal_mem (roots i)
  change P.terminal (roots i) = P.terminal (roots j) at h
  rw [h] at m
  exact disjoint_left.mp (P.site_dis ne) m (P.terminal_mem (roots j))

variable [Fintype V] [Fintype I] {R : Weight V} {D t : ℝ} {B : Finset V}

theorem access (one : Function.Injective (P.part ∘ roots)) (inc : T ∪ S ⊆ U)
    (service : Pairing.Service Γ G R U B D t)
    (price : ∀ f, Binary f → edgeCost H (R.avg f) ≤ 2*Insertion.accuracy*t*R.energy f) :
    DisjointRoutes G B (fun i => (roots i).val) (P.terminal ∘ roots) := by
  refine service.paths.transfer (fun i => inc (mem_union_left _ (roots i).property))
    (fun i => inc (mem_union_right _ (P.terminal_in _))) (P.left_injective one)
    (P.right_injective one) ?_ (P.routes one) price
  intro i j h
  have v := (roots i).property
  change (roots i).val = P.terminal (roots j) at h
  rw [h] at v
  exact disjoint_left.mp P.dis v (P.terminal_in _)

end Pool

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaAccess

/- Lax983985Proofs.VistaBudget -/
section PartVistaBudget

/- # Cost of all candidate routes on the root, switch and auxiliary bands -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {L M : Finset (Fin q)} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Insertion
open Access Pairing
variable {I : Type} [Fintype I] {color : V → I} {c ρ : ℝ}
  {H H₁ H₂ : SimpleGraph V} {D : ℝ}

include pkg prep in
lemma Packets.core (b : Band p j s S t) :
    ∃ H, Core Γ H R (signs p.A) S (scale d) t := by
  obtain ⟨L⟩ := (b.layer pkg).receive pkg.base_rate prep.metric prep.low prep.linked b.nonempty
  exact ⟨_,Access.core L⟩

include pkg prep in
lemma Packets.between (b : Band p j s S t) (f : Band p j s T t) (dis : Disjoint S T) :
    ∃ H, Between Γ H R S T (scale d) t := by
  obtain ⟨L,l⟩ := pkg.core prep (b.mixed f)
  obtain ⟨M,m⟩ := pkg.core prep (f.mixed b)
  exact ⟨L ⊔ M,Access.between (b.layer pkg).signs.sign dis l m⟩
namespace Access

def Slim (D u w : ℝ) : Prop := 3*D^1080*u ≤ ratio*w

lemma Slim.thin (sl : Slim D t w) (big : 81 ≤ D) (tp : 0 < t) (small : v ≤ t) :
    v+t+t ≤ ratio*w := by
  have d : 1 ≤ D^1080 := one_le_pow₀ (by linarith only [big])
  unfold Slim at sl
  linarith only [sl,small,mul_le_mul_of_nonneg_right d tp.le]

lemma Slim.pay (sl : Slim D t w) (wp : 0 < w) :
    510*D^1080*t ≤ 2*accuracy*w := by
  have r : 510*ratio ≤ 6*accuracy := by unfold ratio accuracy; norm_num
  unfold Slim at sl
  linarith only [mul_le_mul_of_nonneg_right r wp.le,sl]

def Priced (R : Weight V) (H : SimpleGraph V) (w : ℝ) := ∀ f, Binary f →
  edgeCost H (R.avg f) ≤ 2*accuracy*w*R.energy f

variable {N E : SimpleGraph V} {σ : V → ℝ} {M' : Finset V}

lemma Slim.pay_graph (sl : Slim D t w) (wp : 0 < w) (big : 81 ≤ D) (tp : 0 < t)
    (bill : ∀ f, Binary f → edgeCost H (R.avg f) ≤ 104*D^1080*t*R.energy f)
    (a : Core Γ H₁ R σ S D t) (b : Core Γ H₂ R σ M' D t)
    (l : Between Γ E R S M' D t) :
    Priced R (H ⊔ H₁ ⊔ H₂ ⊔ E) w := by
  intro f hf
  have dp : 1 ≤ D := by linarith only [big]
  have d : D ≤ D^1080 := le_self_pow₀ dp (by decide)
  have cost : 104*D^1080*t + 100*D*t + 100*D*t + 200*D*t ≤ 2*accuracy*w := by
    have m := mul_le_mul_of_nonneg_right d tp.le
    have z : 0 ≤ D*t := mul_nonneg (zero_le_one.trans dp) tp.le
    linarith only [z,m,sl.pay wp]
  refine (edge_union _ _ _).trans ((add_le_add ((edge_union _ _ _).trans
    (add_le_add ((edge_union _ _ _).trans (add_le_add (bill f hf) (a.cost f hf)))
      (b.cost f hf))) (l.cost f hf)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right cost (R.energy_nonneg f)]

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaBudget

/- Lax983985Proofs.VistaFresh -/
section PartVistaFresh

/- # Simultaneous guarantees through each pair of fresh bands -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {L M : Finset (Fin q)} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Insertion
open Access Pairing
variable {I : Type} [Fintype I] {color : V → I} {c ρ : ℝ}
  {H H₁ H₂ : SimpleGraph V} {D : ℝ}

namespace Access

/-- The graph through the receiving band works for every choice of roots,
every even choice of exits, and all edge-disjoint routes in the auxiliary tree. -/
structure Fresh (Γ H G K L : SimpleGraph V) (R : Weight V) (σ : V → ℝ)
    (T S Y B : Finset V) (D t w : ℝ) : Prop where
  internal : Core Γ K R σ Y D t
  attachments : Between Γ L R S Y D t
  degree : Bounded (K ⊔ L) (3*D)
  service : Service Γ G R (T ∪ S ∪ Y) B D w
  pool_cost : Priced R H w
  pair : ∀ X ⊆ S, Even X.card → Paired G B X
  lift : ∀ (I : Type) [Fintype I] (l r : I → V), (∀ i, l i ∈ Y) → (∀ i, r i ∈ S) →
    Function.Injective l → Function.Injective r →
    EdgeRoutes (K ⊔ L) l r → DisjointRoutes G B l r

end Access
variable (service : Services p j s)

include pkg prep service in
theorem Packets.fresh (src : Band p j s T v) (sw : Band p j s S t) (small : v ≤ t)
    (dis : Disjoint T S) (bill : ∀ f, Binary f →
      edgeCost H (R.avg f) ≤ 104*scale d^1080*t*R.energy f)
    (aux : Band p j s Y t) (recv : Band p j s B w)
    (apart : Disjoint (T ∪ S) Y) (away : Disjoint (T ∪ S ∪ Y) B)
    (sl : Slim (scale d) t w) :
    ∃ G K L, Fresh Γ H G K L R (signs p.A) T S Y B (scale d) t w := by
  have st := pkg.2.2.2.1.big
  have tp := sw.positive pkg
  have sep : Disjoint S Y := apart.mono_left subset_union_right
  obtain ⟨A,a⟩ := pkg.core prep sw
  obtain ⟨K,k⟩ := pkg.core prep aux
  obtain ⟨L,l⟩ := pkg.between prep sw aux sep
  have paid := sl.pay_graph (recv.positive pkg) st tp bill a k l
  have one : H ≤ H ⊔ A ⊔ K ⊔ L := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have two : A ≤ H ⊔ A ⊔ K ⊔ L := le_sup_right.trans (le_sup_left.trans le_sup_left)
  have three : K ⊔ L ≤ H ⊔ A ⊔ K ⊔ L := sup_le_sup_right le_sup_right L
  have all := (src.join sw dis).join aux apart
  obtain ⟨G,g⟩ := service _ _ recv _ _ all away (sl.thin st tp small)
  refine ⟨G,K,L,k,l,?_,g,fun f hf => (Charges.cost_mono one _).trans (paid f hf),?_,?_⟩
  · rw [show 3*scale d = 3*scale d/2 + 3*scale d/2 by ring]
    exact k.degree.union l.degree
  · intro X sub even
    exact g.paths.pair (sub.trans (subset_union_right.trans subset_union_left))
      (G := A) (fun x hx y hy => a.conn _ (sub hx) _ (sub hy)) even
      (fun f hf => (Charges.cost_mono two _).trans (paid f hf))
  intro I fi left right hl hr lin rin routes
  refine g.paths.transfer (fun i => mem_union_right _ (hl i)) (fun i =>
    mem_union_left _ (mem_union_right _ (hr i))) lin rin ?_ routes
    (fun f hf => (Charges.cost_mono three _).trans (paid f hf))
  intro i j e
  exact disjoint_left.mp sep (hr j) (e ▸ hl i)

end Lax983985Proofs.Ten.Layers
end

end PartVistaFresh

/- Lax983985Proofs.VistaContactTree -/
section PartVistaContactTree

/- # Attaching a new exit at its first contact with the growing tree -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}

lemma first_contact (p : H.Walk x y) (hy : y ∈ Z) :
    ∃ z ∈ Z, ∃ q : H.Walk x z, ∀ v ∈ q.support, v ∈ p.support ∧ (v ∈ Z → v = z) := by
  induction p with
  | nil =>
    exact ⟨_,hy,.nil,fun _ h => ⟨h,fun _ => by simpa using h⟩⟩
  | @cons x v y e p ih =>
    by_cases old : x ∈ Z
    · refine ⟨_,old,.nil,?_⟩
      intro u hu
      have ux : u = x := by simpa using hu
      exact ⟨ux.symm ▸ (Walk.cons e p).start_mem_support,fun _ => ux⟩
    obtain ⟨z,hz,q,hq⟩ := ih hy
    refine ⟨z,hz,Walk.cons e q,?_⟩
    intro u hu
    rw [Walk.support_cons,List.mem_cons] at hu ⊢
    rcases hu with rfl|h
    · exact ⟨Or.inl rfl,fun k => (old k).elim⟩
    exact ⟨Or.inr (hq u h).1,(hq u h).2⟩

structure Links (H : SimpleGraph V) (X Y : Finset V) : Prop where
  dis : Disjoint X Y
  start : Y.Nonempty
  join : ∀ x ∈ X, ∀ y ∈ Y, ∃ p : H.Walk x y, ∀ z ∈ p.support, z = x ∨ z ∈ Y

structure Twig (H : SimpleGraph V) (a : V) (Y Z : Finset V) where
  stop : V
  old : stop ∈ Z
  inside : stop ∈ Y
  path : H.Walk a stop
  simple : path.IsPath
  stays : ∀ x ∈ path.support, x = a ∨ x ∈ Y
  first : ∀ x ∈ path.support, x ∈ Z → x = stop

lemma Links.twig (h : Links H X Y) (ax : a ∈ X) (new : a ∉ Z)
    (old : ∃ y ∈ Z, y ∈ Y) : Nonempty (Twig H a Y Z) := by
  obtain ⟨y,zy,yy⟩ := old
  obtain ⟨p,hp⟩ := h.join a ax y yy
  obtain ⟨z,hz,q,hq⟩ := first_contact p zy
  have st (x) (hx : x ∈ q.support) := hp _ (hq x hx).1
  have yz := (st z q.end_mem_support).resolve_left (fun za => new (za ▸ hz))
  exact ⟨⟨z,hz,yz,q.bypass,q.bypass_isPath,
    fun _ k => st _ (q.support_bypass_subset_support k),
    fun _ k => (hq _ (q.support_bypass_subset_support k)).2⟩⟩

lemma stays_inside (p : K.Walk x y) (hx : x ∈ Y)
    (inside : ∀ ⦃x y⦄, K.Adj x y → x ∈ Y) : ∀ z ∈ p.support, z ∈ Y := by
  induction p with
  | nil => simpa using hx
  | cons e p ih =>
    intro z hz
    rw [Walk.support_cons,List.mem_cons] at hz
    exact hz.elim (fun k => k.symm ▸ hx) (ih (inside e.symm) z)

lemma links_of_connected (dis : Disjoint X Y) (ne : Y.Nonempty)
    (touch : ∀ x ∈ X, ∃ y ∈ Y, L.Adj x y)
    (inside : ∀ ⦃x y⦄, K.Adj x y → x ∈ Y)
    (conn : ∀ x ∈ Y, ∀ y ∈ Y, K.Reachable x y) : Links (K ⊔ L) X Y := by
  refine ⟨dis,ne,?_⟩
  intro x hx y hy
  obtain ⟨v,hv,e⟩ := touch x hx
  obtain ⟨p⟩ := conn _ hv _ hy
  let inc : K →g K ⊔ L := ⟨id,fun k => Or.inl k⟩
  refine ⟨Walk.cons (Or.inr e) (p.map inc),?_⟩
  intro z hz
  rw [Walk.support_cons,List.mem_cons,Walk.support_map] at hz
  rcases hz with rfl|h
  · exact Or.inl rfl
  change z ∈ p.support.map id at h
  rw [List.map_id] at h
  exact Or.inr (stays_inside p hv inside z h)

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaContactTree

/- Lax983985Proofs.VistaGrowing -/
section PartVistaGrowing

/- # Keeping track of branch routes as exits are added -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}

/-- For each designated branch there is one edge-disjoint track
back to a different exit. An endpoint can be designated early,
even while it still has degree one or two. -/
structure Tree (H : SimpleGraph V) (X Y : Finset V) where
  M : SimpleGraph V
  sub : M ≤ H
  site : Finset V
  seed : ∃ y ∈ site, y ∈ Y
  contains : X ⊆ site
  upper : site ⊆ X ∪ Y
  inside : ∀ ⦃x y⦄, M.Adj x y → x ∈ site
  conn : ∀ x ∈ site, ∀ y ∈ site, M.Reachable x y
  leaves : ∀ x ∈ X, (M.neighborSet x).ncard ≤ 1
  hubs : Finset V
  aux : hubs ⊆ Y
  mark : hubs ⊆ site
  thin : ∀ x ∉ hubs, (M.neighborSet x).ncard ≤ 2
  endAt : V → V
  tip : ∀ x ∈ hubs, endAt x ∈ X
  distinct : ∀ x ∈ hubs, ∀ y ∈ hubs, endAt x = endAt y → x = y
  track : V → SimpleGraph V
  use : ∀ x ∈ hubs, track x ≤ M
  reach : ∀ x ∈ hubs, (track x).Reachable x (endAt x)
  once : ∀ x ∈ hubs, ∀ y ∈ hubs, ∀ u v, (track x).Adj u v → (track y).Adj u v → x = y

def seedTree (H : SimpleGraph V) (r : V) (hr : r ∈ Y) : Tree H ∅ Y where
  M := ⊥
  sub := bot_le
  site := {r}
  seed := ⟨r,mem_singleton_self _,hr⟩
  contains := empty_subset _
  upper := by simp [hr]
  inside := fun _ _ e => False.elim e
  conn := by
    intro x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
  leaves := by simp
  hubs := ∅
  aux := empty_subset _
  mark := empty_subset _
  thin := by simp
  endAt := id
  tip := by simp
  distinct := by simp
  track := fun _ => ⊥
  use := by simp
  reach := by simp
  once := by simp

namespace Twig
variable (Q : Twig H a Y Z) (new : a ∉ Z)

abbrev onPath := Q.path.support.toFinset
abbrev graph := traceGraph Q.path

lemma mem : x ∈ Q.onPath ↔ x ∈ Q.path.support := List.mem_toFinset
lemma begin_mem : a ∈ Q.onPath := Q.mem.mpr Q.path.start_mem_support

lemma unique (u : x ∈ Q.onPath) (v : x ∈ Z) : x = Q.stop :=
  Q.first x (Q.mem.mp u) v

lemma trace (e : Q.graph.Adj x y) : x ∈ Q.onPath :=
  Q.mem.mpr (Walk.mem_support_of_adj_toSubgraph e)

lemma share (inZ : ∀ ⦃x y⦄, M.Adj x y → x ∈ Z) (p : Q.graph.Adj u v) (q : M.Adj u v) :
    False :=
  p.ne ((Q.unique (Q.trace p) (inZ q)).trans (Q.unique (Q.trace p.symm) (inZ q.symm)).symm)

lemma new_reach (h : x ∈ Q.onPath) : Q.graph.Reachable Q.stop x :=
  (trace_reach _ le_rfl Q.path.end_mem_support).symm.trans (trace_reach _ le_rfl (Q.mem.mp h))

include new in
lemma degree (hx : x ∈ Q.onPath) :
    (Q.graph.neighborSet x).ncard = if x = a ∨ x = Q.stop then 1 else 2 :=
  trace_degree Q.path Q.simple (fun h => new (h.symm ▸ Q.old)) (Q.mem.mp hx)

end Twig

namespace Tree
variable (A : Tree H X Y) (Q : Twig H a Y A.site)

lemma location (h : x ∈ A.site ∪ Q.onPath) :
    (A.M ⊔ Q.graph).Reachable Q.stop x := by
  rcases mem_union.mp h with s|t
  · exact (A.conn _ Q.old _ s).mono le_sup_left
  exact (Q.new_reach t).mono le_sup_right

lemma unchanged (no : x ∉ Q.onPath) :
    (A.M ⊔ Q.graph).neighborSet x = A.M.neighborSet x := by
  ext y
  exact ⟨fun e => Or.resolve_right e (fun p => no (Q.trace p)),Or.inl⟩

lemma added (no : x ∉ A.site) :
    (A.M ⊔ Q.graph).neighborSet x = Q.graph.neighborSet x := by
  ext y
  exact ⟨fun e => Or.resolve_left e (fun p => no (A.inside p)),Or.inr⟩

end Tree

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaGrowing

/- Lax983985Proofs.VistaInterior -/
section PartVistaInterior

/- # Disjoint interiors of segments after suppressing unmarked vertices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}

/-- A segment ends at exposed vertices and has no other exposed vertices. -/
structure Segment (M : SimpleGraph V) (P : Finset V) (x y : V) where
  left : x ∈ P
  right : y ∈ P
  diff : x ≠ y
  path : M.Walk x y
  simple : path.IsPath
  clear : ∀ z ∈ path.support, z ∈ P → z = x ∨ z = y

namespace Segment
variable (p : Segment M P x y)

def flip : Segment M P y x where
  left := p.right
  right := p.left
  diff := p.diff.symm
  path := p.path.reverse
  simple := p.simple.reverse
  clear := by
    intro z hz h
    rw [Walk.support_reverse,List.mem_reverse] at hz
    exact (p.clear _ hz h).symm

lemma flip_mem : z ∈ p.flip.path.support ↔ z ∈ p.path.support := by
  simp [flip]

lemma propagate (q : M.Walk a b) (hq : q.IsPath)
    (clr : ∀ z ∈ q.support, z ∈ P → z = a ∨ z = b)
    (hx : x ∈ q.support) (n : x ∉ P) (D : V → Prop) (dx : D x)
    (closed : ∀ u v, D u → u ∉ P → M.Adj u v → D v) : D a := by
  induction q with
  | nil =>
    have eq : x = _ := List.mem_singleton.mp hx
    exact eq ▸ dx
  | @cons a u b e q ih =>
    rw [Walk.support_cons,List.mem_cons] at hx
    rcases hx with rfl|h
    · exact dx
    have simple := hq.of_cons
    have subset (z) (hz : z ∈ q.support) : z = a ∨ z = b → z = b := by
      have m := List.nodup_cons.mp hq.support_nodup
      exact fun t => t.resolve_left (fun eq => m.1 (eq ▸ hz))
    have clean (z) (hz : z ∈ q.support) (old : z ∈ P) : z = b :=
      subset _ hz (clr z (List.mem_cons_of_mem _ hz) old)
    have du := ih simple (fun z hz old => Or.inr (clean z hz old)) h
    refine closed _ _ du ?_ e.symm
    intro hu
    have ub := clean _ q.start_mem_support hu
    subst b
    rw [Walk.nil_iff_support_eq.mp (Walk.isPath_iff_nil.mp simple)] at h
    exact n ((List.mem_singleton.mp h).symm ▸ hu)

variable [Fintype V] (thin : ∀ z ∉ P, (M.neighborSet z).ncard ≤ 2)

include thin in
lemma closed (h : z ∈ p.path.support) (n : z ∉ P) (e : M.Adj z v) : v ∈ p.path.support := by
  have size := trace_degree _ p.simple p.diff h
  rw [if_neg (not_or.mpr ⟨fun a : z = x => n (a.symm ▸ p.left),
    fun a : z = y => n (a.symm ▸ p.right)⟩)]
    at size
  have inc : (traceGraph p.path).neighborSet z ⊆ M.neighborSet z :=
    fun _ k => p.path.toSubgraph.spanningCoe_le k
  have eq := Set.eq_of_subset_of_ncard_le inc ((thin _ n).trans size.ge)
  have m : v ∈ (traceGraph p.path).neighborSet z := by rw [eq]; exact e
  exact Walk.mem_support_of_adj_toSubgraph (show p.path.toSubgraph.Adj z v from m).symm

include thin in
lemma overlap (q : Segment M P a b) (h : z ∈ p.path.support) (k : z ∈ q.path.support)
    (n : z ∉ P) : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have inside {a b : V} (r : Segment M P a b) (m : z ∈ r.path.support) : a = x ∨ a = y :=
    p.clear _ (propagate r.path r.simple r.clear m n (fun u => u ∈ p.path.support) h
      (fun _ _ hx hy he => p.closed thin hx hy he)) r.left
  have l := inside q k
  have r := inside q.flip (q.flip_mem.mpr k)
  have distinct := q.diff
  grind only

end Segment

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaInterior

/- Lax983985Proofs.VistaPortsTree -/
section PartVistaPortsTree

/- # Distinct incident segments use distinct original neighbors -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}

namespace Segment
variable (p : Segment M P x y)

lemma touches : ∃ u, M.Adj x u ∧ u ∈ p.path.support := by
  have h := trace_degree _ p.simple p.diff p.path.start_mem_support
  rw [if_pos (Or.inl rfl)] at h
  obtain ⟨u,e⟩ := Set.nonempty_of_ncard_ne_zero (show ((traceGraph p.path).neighborSet x).ncard ≠ 0
    from by rw [h]; decide)
  have m : p.path.toSubgraph.Adj x u := e
  exact ⟨u,m.adj_sub,Walk.mem_support_of_adj_toSubgraph m.symm⟩

variable [Fintype V] (thin : ∀ z ∉ P, (M.neighborSet z).ncard ≤ 2)

end Segment

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaPortsTree

/- Lax983985Proofs.VistaChooseExits -/
section PartVistaChooseExits

/- # Selecting a tree without repeated exits -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Exits
open Exchange
variable {E X K : Type} [Fintype E] {D m : ℕ} {l r : E → X} {g : X → K}
  {A : Finset E} {e f : E} {x y : X}

def ends (l r : E → X) (e : E) : Finset X := {l e, r e}
def uses (l r : E → X) (x : X) := univ.filter fun e => x ∈ ends l r e
def clash (l r : E → X) (e : E) : Finset E :=
  (uses l r (l e) ∪ uses l r (r e)).erase e

omit [Fintype E] in
lemma endpoint : x ∈ ends l r e ↔ x = l e ∨ x = r e := by simp [ends]

lemma using_exit : e ∈ uses l r x ↔ x ∈ ends l r e := by simp [uses]

lemma conflict : f ∈ clash l r e ↔ f ≠ e ∧ ∃ z, z ∈ ends l r e ∧ z ∈ ends l r f := by
  rw [clash,mem_erase,mem_union,using_exit,using_exit]
  constructor
  · rintro ⟨ne,h|h⟩
    · exact ⟨ne,l e,endpoint.mpr (Or.inl rfl),h⟩
    exact ⟨ne,r e,endpoint.mpr (Or.inr rfl),h⟩
  rintro ⟨ne,z,h,k⟩
  rcases endpoint.mp h with rfl|rfl
  · exact ⟨ne,Or.inl k⟩
  exact ⟨ne,Or.inr k⟩

lemma conflicts (low : ∀ x, (uses l r x).card ≤ 4*D) : Conflicts (clash l r) (8*D) where
  symm := by
    intro e f h
    obtain ⟨ne,z,a,b⟩ := conflict.mp h
    exact conflict.mpr ⟨ne.symm,z,b,a⟩
  irrel e h := (conflict.mp h).1 rfl
  degree e := by
    unfold clash
    refine (card_le_card (erase_subset _ _)).trans ((card_union_le _ _).trans ?_)
    have a := low (l e)
    have b := low (r e)
    omega

def Unique (l r : E → X) (A : Finset E) : Prop :=
  (∀ e ∈ A, l e ≠ r e) ∧ ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint (ends l r e) (ends l r f)

def copy (owner : E → Fin m) (i : Fin m) := univ.filter fun e => owner e = i

variable [UseTrees] in
/-- The earlier exchange lemma applies even to parallel labels. Loops
can be left in the input since an edge-minimal tree cannot use one. -/
theorem select (pos : 1 ≤ D) (owner : E → Fin (20*D))
    (connect : ∀ i, Labels.Connected (g ∘ l) (g ∘ r) (copy owner i))
    (low : ∀ x, (uses l r x).card ≤ 4*D) :
    ∃ A, Labels.Tree (g ∘ l) (g ∘ r) A ∧ Unique l r A := by
  have dis (i j) (ne : i ≠ j) : Disjoint (copy owner i) (copy owner j) := by
    refine disjoint_left.mpr fun e he hf => ?_
    exact ne ((mem_filter.mp he).2.symm.trans (mem_filter.mp hf).2)
  obtain ⟨A,clear,h⟩ := Labels.spanning_tree (conflicts low) (by omega) (by omega) connect dis
  refine ⟨A,h,?_,?_⟩
  · intro e he eq
    apply h.2 e he
    simp only [Function.comp_apply,eq]
    exact .refl _
  intro e he f hf ne
  exact disjoint_left.mpr fun z a b => clear e he f hf (conflict.mpr ⟨ne.symm,z,a,b⟩)

end Exits

end Lax983985Proofs.Ten.Layers
end

end PartVistaChooseExits

namespace Lax983985Proofs
open scoped Classical
open Ten.Layers

class UseExits : Prop where
  apply : ∀ {E X K : Type} [Fintype E] {D : ℕ} {l r : E → X} {g : X → K},
    1 ≤ D → ∀ (owner : E → Fin (20*D)),
    (∀ i, Exchange.Labels.Connected (g ∘ l) (g ∘ r) (Exits.copy owner i)) →
    (∀ x, (Exits.uses l r x).card ≤ 4*D) →
    ∃ A, Exchange.Labels.Tree (g ∘ l) (g ∘ r) A ∧ Exits.Unique l r A

end Lax983985Proofs

/- Lax983985Proofs.VistaCompress -/
section PartVistaCompress

/- # One label for each segment with a sharp incident count -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}

/-- A coloring equal across every segment is constant on the exposed
vertices of each connected component. -/
lemma segment_chain (hx : x ∈ P) (hy : y ∈ P) (h : M.Reachable x y)
    (f : V → Bool) (test : ∀ u v, Segment M P u v → f u = f v) : f x = f y := by
  let Good (z : V) := ∃ u ∈ P, f x = f u ∧ ∃ p : M.Walk u z, ∀ a ∈ p.support, a ∈ P → a = u
  have stay (a b : V) (g : Good a) (e : M.Adj a b) : Good b := by
    obtain ⟨u,hu,eq,p,clean⟩ := g
    have ok (v) (hv : v ∈ (p.concat e).support) (z : v ∈ P) : v = u ∨ v = b := by
      rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hv
      exact hv.imp_left fun k => clean v k z
    by_cases hb : b ∈ P
    · refine ⟨b,hb,eq.trans ?_,.nil,fun _ m _ => List.mem_singleton.mp m⟩
      by_cases ub : u = b
      · rw [ub]
      let q := p.concat e
      exact test u b ⟨hu,hb,ub,q.bypass,q.bypass_isPath,
        fun _ k => ok _ (q.support_bypass_subset_support k)⟩
    exact ⟨u,hu,eq,p.concat e,fun _ k z =>
      (ok _ k z).resolve_right (fun e => hb (e ▸ z))⟩
  have get (a : V) (path : M.Reachable x a) : Good a := by
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact ⟨x,hx,rfl,.nil,fun _ m _ => List.mem_singleton.mp m⟩
    | tail _ e ih => exact stay _ _ ih e
  obtain ⟨u,_,s,p,cl⟩ := get _ h
  exact s.trans (congrArg f (cl _ p.end_mem_support hy).symm)

variable [Fintype V]

/-- Give the unordered endpoint pairs a single direction. -/
abbrev Index (M : SimpleGraph V) (P : Finset V) :=
  {p : V × V // Fintype.equivFin V p.1 < Fintype.equivFin V p.2 ∧
    Nonempty (Segment M P p.1 p.2)}

namespace Index

def left (i : Index M P) := i.val.1
def right (i : Index M P) := i.val.2
def segment (i : Index M P) : Segment M P i.left i.right := Classical.choice i.property.2
lemma order (i : Index M P) : Fintype.equivFin V i.left < Fintype.equivFin V i.right :=
  i.property.1

variable {i j : Index M P}
lemma same (l : i.left = j.left) (r : i.right = j.right) : i = j :=
  Subtype.ext (Prod.ext l r)

lemma no_flip (l : i.left = j.right) (r : i.right = j.left) : False := by
  have h := i.order
  rw [l,r] at h
  exact (asymm h j.order)

theorem chain (hx : x ∈ P) (hy : y ∈ P) (h : M.Reachable x y) (f : V → Bool)
    (eq : ∀ i : Index M P, f i.left = f i.right) : f x = f y := by
  apply segment_chain hx hy h f
  intro a b q
  have ne := (Fintype.equivFin V).injective.ne q.diff
  rcases lt_or_gt_of_ne ne with l|l
  · exact eq ⟨(a,b),l,⟨q⟩⟩
  exact (eq ⟨(b,a),l,⟨q.flip⟩⟩).symm

variable (thin : ∀ z ∉ P, (M.neighborSet z).ncard ≤ 2)

include thin in
lemma identical (hi : z ∈ i.segment.path.support) (hj : z ∈ j.segment.path.support)
    (n : z ∉ P) : i = j := by
  rcases j.segment.overlap thin i.segment hj hi n with h|h
  · exact same h.1 h.2
  exact (no_flip h.1 h.2).elim

include thin in
lemma small (x : V) :
    (Exits.uses (left (M := M) (P := P)) right x).card ≤ (M.neighborSet x).ncard := by
  let I := Exits.uses (left (M := M) (P := P)) right x
  have get (i : ↥I) : ∃ u, M.Adj x u ∧ u ∈ i.val.segment.path.support := by
    have hi : x = i.val.left ∨ x = i.val.right :=
      Exits.endpoint.mp (Exits.using_exit.mp i.property)
    rcases hi with l|r
    · rw [l]
      exact i.val.segment.touches
    rw [r]
    obtain ⟨u,e,m⟩ := i.val.segment.flip.touches
    exact ⟨u,e,i.val.segment.flip_mem.mp m⟩
  choose nbr edge used using get
  have inj : Function.Injective nbr := by
    intro i j e
    apply Subtype.ext
    have a := used i
    have b : nbr i ∈ j.val.segment.path.support := e.symm ▸ used j
    by_cases n : nbr i ∈ P
    · have l := i.val.segment.clear _ a n
      have r := j.val.segment.clear _ b n
      have x1 : x = i.val.left ∨ x = i.val.right :=
        Exits.endpoint.mp (Exits.using_exit.mp i.property)
      have x2 : x = j.val.left ∨ x = j.val.right :=
        Exits.endpoint.mp (Exits.using_exit.mp j.property)
      have t := (edge i).ne
      rcases (show (i.val.left = j.val.left ∧ i.val.right = j.val.right) ∨
        (i.val.left = j.val.right ∧ i.val.right = j.val.left) by grind only) with h|h
      · exact same h.1 h.2
      exact (no_flip h.1 h.2).elim
    exact identical thin a b n
  let fn (i : ↥I) : ↥(M.neighborSet x) := ⟨nbr i,edge i⟩
  have le := Fintype.card_le_of_injective fn (fun i j e => inj (congrArg Subtype.val e))
  rw [Fintype.card_coe,Set.fintypeCard_eq_ncard] at le
  exact le

end Index

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaCompress

/- Lax983985Proofs.VistaSprout -/
section PartVistaSprout

/- # Extending the auxiliary tree and rerouting the new junction -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}

namespace Tree
variable (A : Tree H X Y) (Q : Twig H a Y A.site)

def extend (dis : Disjoint X Y) (new : a ∉ A.site) : Tree H (insert a X) Y where
  M := A.M ⊔ Q.graph
  sub := sup_le A.sub Q.path.toSubgraph.spanningCoe_le
  site := A.site ∪ Q.onPath
  seed := by
    obtain ⟨y,h,k⟩ := A.seed
    exact ⟨y,mem_union_left _ h,k⟩
  contains := by
    intro x h
    rcases mem_insert.mp h with rfl|h
    · exact mem_union_right _ Q.begin_mem
    exact mem_union_left _ (A.contains h)
  upper := by
    intro x h
    rcases mem_union.mp h with hx|hx
    · exact union_subset_union (subset_insert _ _) (Subset.refl _) (A.upper hx)
    rcases Q.stays _ (Q.mem.mp hx) with rfl|hin
    · exact mem_union_left _ (mem_insert_self _ _)
    exact mem_union_right _ hin
  inside := by
    rintro _ _ (e|e)
    · exact mem_union_left _ (A.inside e)
    exact mem_union_right _ (Q.trace e)
  conn := fun _ h _ k => (A.location Q h).symm.trans (A.location Q k)
  leaves := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · rw [A.added Q new,Q.degree new Q.begin_mem,if_pos (Or.inl rfl)]
    have no : x ∉ Q.onPath := by
      intro m
      have h := Q.unique m (A.contains hx)
      exact disjoint_left.mp dis (h ▸ hx) Q.inside
    rw [A.unchanged Q no]
    exact A.leaves x hx
  hubs := insert Q.stop A.hubs
  aux := insert_subset Q.inside A.aux
  mark := (insert_subset Q.old A.mark).trans subset_union_left
  thin := by
    intro x hx
    have h := not_or.mp (mt mem_insert.mpr hx)
    by_cases fresh : x ∈ Q.onPath
    · have no : x ∉ A.site := fun m => h.1 (Q.unique fresh m)
      rw [A.added Q no,Q.degree new fresh]
      split <;> decide
    rw [A.unchanged Q fresh]
    exact A.thin _ h.2
  endAt := fun x => if x = Q.stop then a else A.endAt x
  tip := by
    intro x hx
    split
    · exact mem_insert_self _ _
    next ne =>
      exact mem_insert_of_mem (A.tip _ ((mem_insert.mp hx).resolve_left ne))
  distinct := by
    intro x hx y hy eq
    have no : a ∉ X := fun h => new (A.contains h)
    split_ifs at eq with p q r
    · exact p.trans q.symm
    · exact (no (eq.symm ▸ A.tip _ ((mem_insert.mp hy).resolve_left q))).elim
    · exact (no (eq ▸ A.tip _ ((mem_insert.mp hx).resolve_left p))).elim
    exact A.distinct _ ((mem_insert.mp hx).resolve_left p)
      _ ((mem_insert.mp hy).resolve_left r) eq
  track := fun x => if x = Q.stop then Q.graph else A.track x
  use := by
    intro x hx
    split
    · exact le_sup_right
    next ne => exact (A.use _ ((mem_insert.mp hx).resolve_left ne)).trans le_sup_left
  reach := by
    intro x hx
    split
    · next eq => rw [eq]; exact Q.new_reach Q.begin_mem
    next ne => exact A.reach _ ((mem_insert.mp hx).resolve_left ne)
  once := by
    intro x hx y hy u v ex ey
    by_cases h : x = Q.stop
    · rw [if_pos h] at ex
      by_cases k : y = Q.stop
      · exact h.trans k.symm
      rw [if_neg k] at ey
      exact (Q.share A.inside ex (A.use _ ((mem_insert.mp hy).resolve_left k) ey)).elim
    rw [if_neg h] at ex
    have xi := (mem_insert.mp hx).resolve_left h
    by_cases k : y = Q.stop
    · rw [if_pos k] at ey
      exact (Q.share A.inside ey (A.use _ xi ex)).elim
    rw [if_neg k] at ey
    exact A.once x xi y ((mem_insert.mp hy).resolve_left k) u v ex ey

end Tree

theorem Links.grow (h : Links H X Y) (sub : S ⊆ X) : Nonempty (Tree H S Y) := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨r,hr⟩ := h.start
    exact ⟨seedTree _ _ hr⟩
  | @insert a S no ih =>
    have ax := sub (mem_insert_self a _)
    have inc := (subset_insert _ _).trans sub
    obtain ⟨A⟩ := ih inc
    have new : a ∉ A.site := fun m =>
      (not_or.mpr ⟨no,disjoint_left.mp h.dis ax⟩) (mem_union.mp (A.upper m))
    obtain ⟨Q⟩ := h.twig ax new A.seed
    exact ⟨A.extend Q (h.dis.mono_left inc) new⟩

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaSprout

/- Lax983985Proofs.VistaHubPaths -/
section PartVistaHubPaths

/- # Assigning distinct exits to all junctions after transfer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}

namespace Tree
variable (A : Tree H X Y)

def flow : EdgeRoutes H (fun i : ↥A.hubs => i.val) (fun i => A.endAt i.val) where
  track i := A.track i.val
  sub i := (A.use _ i.property).trans A.sub
  reach i := A.reach _ i.property
  unique i j u v p q := Subtype.ext (A.once _ i.property _ j.property u v p q)

lemma injective : Function.Injective (fun i : ↥A.hubs => A.endAt i.val) :=
  fun i j e => Subtype.ext (A.distinct _ i.property _ j.property e)

end Tree

variable [Fintype V] {Γ : SimpleGraph V} {R : Weight V} {σ : V → ℝ} {D t w : ℝ}

/-- The permutation from the transfer is used to relabel junctions.
There is no requirement to preserve a preliminary assignment. -/
theorem transfer (h : Access.Fresh Γ H G K L R σ T S Y B D t w)
    (sep : Disjoint S Y) (ne : Y.Nonempty) (inc : X ⊆ S) :
    ∃ A : Tree (K ⊔ L) X Y, DisjointRoutes G B (fun i : ↥A.hubs => i.val)
      (fun i => A.endAt i.val) := by
  have links := links_of_connected sep ne h.attachments.touch h.internal.inside h.internal.conn
  obtain ⟨A⟩ := links.grow inc
  exact ⟨A,h.lift _ _ _ (fun i => A.aux i.property) (fun i => inc (A.tip _ i.property))
    Subtype.val_injective A.injective A.flow⟩

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaHubPaths

/- Lax983985Proofs.VistaArms -/
section PartVistaArms

/- # Extending the segment ends by the transferred branch paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}

namespace Tree
variable (A : Tree H X Y)

def marked := X ∪ A.hubs
lemma low (x) (hx : x ∉ A.marked) : (A.M.neighborSet x).ncard ≤ 2 :=
  A.thin x fun b => hx (mem_union_right _ b)

abbrev Label [Fintype V] := Index A.M A.marked

/-- A branch uses the transferred path to its final exit. Other
vertices stand for themselves. -/
structure Arms (A : Tree H X Y) (G : SimpleGraph V) (B : Finset V) where
  aim : V → V
  fixed : ∀ x ∉ A.hubs, aim x = x
  exits : ∀ x ∈ A.hubs, aim x ∈ X
  inj : ∀ x ∈ A.hubs, ∀ y ∈ A.hubs, aim x = aim y → x = y
  zone : V → Finset V
  stays : ∀ x z, z ∈ zone x → z = x ∨ z = aim x ∨ z ∈ B
  full : ∀ x, x ∈ zone x
  apart : ∀ x ∈ A.hubs, ∀ y ∈ A.hubs, x ≠ y → Disjoint (zone x) (zone y)
  small : ∀ x ∉ A.hubs, zone x = {x}
  route : V → SimpleGraph V
  sub : ∀ x, route x ≤ G
  reach : ∀ x, (route x).Reachable x (aim x)
  inside : ∀ x u v, (route x).Adj u v → u ∈ zone x

theorem arms (h : DisjointRoutes G B (fun i : ↥A.hubs => i.val) (fun i => A.endAt i.val)) :
    Nonempty (A.Arms G B) := by
  obtain ⟨perm,p,hp,sep⟩ := h
  let aim (x : V) := if hx : x ∈ A.hubs then A.endAt (perm ⟨x,hx⟩).val else x
  let zone (x : V) : Finset V :=
    if hx : x ∈ A.hubs then (p ⟨x,hx⟩).support.toFinset else {x}
  let route (x : V) : SimpleGraph V :=
    if hx : x ∈ A.hubs then traceGraph (p ⟨x,hx⟩) else ⊥
  refine ⟨⟨aim,fun x n => by simp [aim,n],?_,?_,zone,?_,?_,?_,?_,route,?_,?_,?_⟩⟩
  · intro x hx
    simpa only [aim,dif_pos hx] using A.tip _ (perm ⟨x,hx⟩).property
  · intro x hx y hy eq
    simp only [aim,dif_pos hx,dif_pos hy] at eq
    exact congrArg Subtype.val (perm.injective (A.injective eq))
  · intro x z h
    by_cases hx : x ∈ A.hubs
    · simp only [zone,dif_pos hx,List.mem_toFinset] at h
      simp only [aim,dif_pos hx]
      exact (hp ⟨x,hx⟩).2.2 z h
    exact Or.inl (by simpa [zone,hx] using h)
  · intro x
    by_cases hx : x ∈ A.hubs
    · simp only [zone,dif_pos hx,List.mem_toFinset]
      exact (p ⟨x,hx⟩).start_mem_support
    simp [zone,hx]
  · intro x hx y hy ne
    simp only [zone,dif_pos hx,dif_pos hy]
    exact sep _ _ fun e => ne (congrArg Subtype.val e)
  · intro x hx
    simp [zone,hx]
  · intro x
    unfold route
    split
    · next hx => exact (p ⟨x,hx⟩).toSubgraph.spanningCoe_le
    exact bot_le
  · intro x
    unfold route aim
    split
    · next hx => exact trace_reach _ le_rfl (p ⟨x,hx⟩).end_mem_support
    exact .rfl
  intro x u v e
  by_cases hx : x ∈ A.hubs
  · simp only [route,dif_pos hx] at e
    simp only [zone,dif_pos hx,List.mem_toFinset]
    exact Walk.mem_support_of_adj_toSubgraph e
  simp [route,hx] at e

end Tree

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaArms

/- Lax983985Proofs.VistaEndpoints -/
section PartVistaEndpoints

/- # Where the extended branches can meet -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
namespace Tree
variable {A : Tree H X Y}
namespace Arms
variable (W : A.Arms G B) (dis : Disjoint X Y) (off : Disjoint (X ∪ Y) B)

lemma marked_end (h : x ∈ A.marked) : W.aim x ∈ X := by
  by_cases b : x ∈ A.hubs
  · exact W.exits _ b
  rw [W.fixed _ b]
  exact (mem_union.mp h).resolve_right b

include dis in
lemma at_leaf (h : x ∈ X) : W.aim x = x :=
  W.fixed x fun b => disjoint_left.mp dis h (A.aux b)

include dis off in
lemma landing (zX : z ∈ X) (hz : z ∈ W.zone x) : W.aim x = z := by
  rcases W.stays x z hz with rfl|rfl|h
  · exact W.at_leaf dis zX
  · rfl
  exact (disjoint_left.mp off (mem_union_left _ zX) h).elim

include off in
lemma meet (hx : x ∈ A.site) (hy : y ∈ A.site)
    (a : z ∈ W.zone x) (b : z ∈ W.zone y) : W.aim x = W.aim y := by
  by_cases eq : x = y
  · rw [eq]
  have small {x y} (h : x ∉ A.hubs) (k : x ∈ A.site) (ne : x ≠ y)
      (u : z ∈ W.zone x) (v : z ∈ W.zone y) : W.aim x = W.aim y := by
    rw [W.small x h,mem_singleton] at u
    subst z
    rcases W.stays y x v with e|e|v
    · exact (ne e).elim
    · exact (W.fixed _ h).trans e
    exact (disjoint_left.mp off (A.upper k) v).elim
  by_cases h : x ∈ A.hubs
  · by_cases k : y ∈ A.hubs
    · exact (disjoint_left.mp (W.apart x h y k eq) a b).elim
    exact (small k hy (Ne.symm eq) b a).symm
  exact small h hx eq a b

end Arms

end Tree

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaEndpoints

/- Lax983985Proofs.VistaDomains -/
section PartVistaDomains

/- # Vertices available to one extended segment -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
namespace Tree
variable {A : Tree H X Y}
namespace Arms
variable (W : A.Arms G B) (dis : Disjoint X Y) (off : Disjoint (X ∪ Y) B)

variable [Fintype V] {i j : A.Label}

lemma on_tree (i : A.Label) (h : z ∈ i.segment.path.support) : z ∈ A.site := by
  have d := trace_degree _ i.segment.simple i.segment.diff h
  have nz : ((traceGraph i.segment.path).neighborSet z).ncard ≠ 0 := by
    rw [d]; split <;> decide
  obtain ⟨_,e⟩ := Set.nonempty_of_ncard_ne_zero nz
  exact A.inside (i.segment.path.toSubgraph.spanningCoe_le e)

def region (W : A.Arms G B) (i : A.Label) :=
  i.segment.path.support.toFinset.biUnion W.zone

lemma across (h : z ∈ W.region i) : ∃ u, u ∈ i.segment.path.support ∧ z ∈ W.zone u := by
  obtain ⟨u,m,k⟩ := mem_biUnion.mp h
  exact ⟨u,List.mem_toFinset.mp m,k⟩

lemma corridor (h : x ∈ i.segment.path.support) (k : z ∈ W.zone x) : z ∈ W.region i :=
  mem_biUnion.mpr ⟨x,List.mem_toFinset.mpr h,k⟩

def first (i : A.Label) := W.aim i.left
def last (i : A.Label) := W.aim i.right

lemma start_in (i : A.Label) : W.first i ∈ X := W.marked_end i.segment.left
lemma final_in (i : A.Label) : W.last i ∈ X := W.marked_end i.segment.right

lemma label_end (h : x ∈ i.segment.path.support) (k : x ∈ A.marked) :
    W.aim x ∈ Exits.ends W.first W.last i := by
  apply Exits.endpoint.mpr
  exact (i.segment.clear _ h k).imp (congrArg W.aim) (congrArg W.aim)

omit [Fintype V] in
lemma interior_fixed (n : x ∉ A.marked) : W.aim x = x :=
  W.fixed x (fun h => n (mem_union_right _ h))

omit [Fintype V] in
lemma exposed (h : W.aim x ∈ X) : x ∈ A.marked := by
  by_contra n
  rw [W.interior_fixed n] at h
  exact n (mem_union_left _ h)

end Arms

end Tree

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaDomains

/- Lax983985Proofs.VistaSeparate -/
section PartVistaSeparate

/- # Two offered links with no common exit have disjoint supports -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
namespace Tree
variable {A : Tree H X Y}
namespace Arms
variable (W : A.Arms G B) (dis : Disjoint X Y) (off : Disjoint (X ∪ Y) B)

variable [Fintype V] {i j : A.Label}

include off in
lemma separate (no : Disjoint (Exits.ends W.first W.last i) (Exits.ends W.first W.last j)) :
    Disjoint (W.region i) (W.region j) := by
  refine Finset.disjoint_left.mpr fun z h k => ?_
  obtain ⟨x,xp,xz⟩ := W.across h
  obtain ⟨y,yp,yz⟩ := W.across k
  have eq := W.meet off (on_tree i xp) (on_tree j yp) xz yz
  by_cases x0 : x ∈ A.marked
  · have y0 := W.exposed (x := y) (eq ▸ W.marked_end x0)
    exact disjoint_left.mp no (W.label_end xp x0) (eq.symm ▸ W.label_end yp y0)
  have y0 : y ∉ A.marked := fun m => x0 (W.exposed (eq.symm ▸ W.marked_end m))
  rw [W.interior_fixed x0,W.interior_fixed y0] at eq
  subst y
  have ij := Index.identical A.low xp yp x0
  subst j
  exact disjoint_left.mp no (show W.first i ∈ Exits.ends W.first W.last i from Exits.endpoint.mpr (Or.inl rfl))
    (Exits.endpoint.mpr (Or.inl rfl))

lemma contains (h : z ∈ W.region i) :
    z = W.first i ∨ z = W.last i ∨ z ∈ Y ∪ B := by
  obtain ⟨x,xp,xz⟩ := W.across h
  have m : W.aim x ∈ Exits.ends W.first W.last i ∨ W.aim x ∈ Y := by
    by_cases n : x ∈ A.marked
    · exact Or.inl (W.label_end xp n)
    rw [W.interior_fixed n]
    exact Or.inr ((mem_union.mp (A.upper (on_tree i xp))).resolve_left
      (fun e => n (mem_union_left _ e)))
  have a : W.aim x = W.first i ∨ W.aim x = W.last i ∨ W.aim x ∈ Y ∪ B := by
    rcases m with m|m
    · exact or_assoc.mp (Or.inl (Exits.endpoint.mp m))
    exact Or.inr (Or.inr (mem_union_left _ m))
  rcases W.stays _ _ xz with zx|za|b
  · subst z
    by_cases hu : x ∈ A.hubs
    · exact Or.inr (Or.inr (mem_union_left _ (A.aux hu)))
    rwa [W.fixed _ hu] at a
  · exact za.symm ▸ a
  exact Or.inr (Or.inr (mem_union_right _ b))

end Arms

end Tree

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaSeparate

/- Lax983985Proofs.VistaCorridors -/
section PartVistaCorridors

/- # A connected support with no direct edge between offered exits -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
namespace Tree
variable {A : Tree H X Y}
namespace Arms
variable (W : A.Arms G B) (dis : Disjoint X Y) (off : Disjoint (X ∪ Y) B)

variable [Fintype V] {i j : A.Label}

/-- Union of one original segment and the paths at its two ends. -/
def linkGraph (i : A.Label) :=
  traceGraph i.segment.path ⊔ W.route i.left ⊔ W.route i.right

lemma link_sub (i : A.Label) : W.linkGraph i ≤ H ⊔ G :=
  sup_le (sup_le (i.segment.path.toSubgraph.spanningCoe_le.trans (A.sub.trans le_sup_left))
    ((W.sub _).trans le_sup_right)) ((W.sub _).trans le_sup_right)

lemma link_in (e : (W.linkGraph i).Adj x y) : x ∈ W.region i := by
  rcases e with (h|h)|h
  · exact W.corridor (Walk.mem_support_of_adj_toSubgraph h) (W.full x)
  · exact W.corridor i.segment.path.start_mem_support (W.inside _ _ _ h)
  exact W.corridor i.segment.path.end_mem_support (W.inside _ _ _ h)

lemma link_reach (i : A.Label) : (W.linkGraph i).Reachable (W.first i) (W.last i) := by
  have main : traceGraph i.segment.path ≤ W.linkGraph i := le_sup_left.trans le_sup_left
  have l : W.route i.left ≤ W.linkGraph i := le_sup_right.trans le_sup_left
  exact (((W.reach _).mono l).symm.trans
    (trace_reach _ main i.segment.path.end_mem_support)).trans ((W.reach _).mono le_sup_right)

include dis off in
lemma link_no (indep : ∀ ⦃x y⦄, H.Adj x y → x ∈ X → y ∉ X)
    (i : A.Label) (hx : x ∈ X) (hy : y ∈ X) : ¬ (W.linkGraph i).Adj x y := by
  rintro ((e|e)|e)
  · exact indep (A.sub (i.segment.path.toSubgraph.spanningCoe_le e)) hx hy
  · exact e.ne ((W.landing dis off hx (W.inside _ _ _ e)).symm.trans
      (W.landing dis off hy (W.inside _ _ _ e.symm)))
  exact e.ne ((W.landing dis off hx (W.inside _ _ _ e)).symm.trans
    (W.landing dis off hy (W.inside _ _ _ e.symm)))

end Arms

end Tree

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaCorridors

/- Lax983985Proofs.VistaLink -/
section PartVistaLink

/- # Extracting simple paths with nonempty interiors -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}

/-- A genuine path with nonempty interior in the advertised band. -/
structure Link (Γ : SimpleGraph V) (S : Finset V) (x y : V) where
  path : Γ.Walk x y
  simple : path.IsPath
  len : 2 ≤ path.length
  inside : ∀ z ∈ path.support, z = x ∨ z = y ∨ z ∈ S

lemma link_of_track {Γ : SimpleGraph V} (le : H ≤ Γ) (openEnd : H.Reachable x y)
    (distinct : x ≠ y) (no : ¬ H.Adj x y)
    (inR : ∀ ⦃a b⦄, H.Adj a b → a ∈ P) (zone : ∀ z ∈ P, z = x ∨ z = y ∨ z ∈ S) :
    ∃ l : Link Γ S x y, ∀ z ∈ l.path.support, z ∈ P := by
  obtain ⟨q⟩ := openEnd
  let p := q.bypass
  have hp : p.IsPath := q.bypass_isPath
  have length : 2 ≤ p.length := by
    have h : p.length ≠ 1 := fun l => no (Walk.adj_of_length_eq_one l)
    have k : p.length ≠ 0 := fun l => distinct (Walk.length_eq_zero_iff.mp l).eq
    omega
  let inc : H →g Γ := ⟨id,fun e => le e⟩
  let w : Γ.Walk x y := p.map inc
  have stays (z : V) (h : z ∈ w.support) : z ∈ P := by
    change z ∈ (p.map inc).support at h
    rw [Walk.support_map] at h
    change z ∈ p.support.map id at h
    rw [List.map_id] at h
    have d := trace_degree p hp distinct h
    have nz : ((traceGraph p).neighborSet z).ncard ≠ 0 := by
      rw [d]; split <;> decide
    obtain ⟨_,e⟩ := Set.nonempty_of_ncard_ne_zero nz
    exact inR (p.toSubgraph.spanningCoe_le e)
  refine ⟨⟨w,hp.map (show Function.Injective inc from Function.injective_id),?_,
    fun z h => zone _ (stays z h)⟩,stays⟩
  change 2 ≤ (p.map inc).length
  rwa [Walk.length_map]

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaLink

/- Lax983985Proofs.VistaCables -/
section PartVistaCables

/- # Combining disjoint families of actual exit paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
variable {U I R Q : Finset V} {f : V → Bool}

namespace Link

variable {p : Link Γ S x y} {q : Link Γ T u v}

lemma apart (p : Link Γ S x y) : x ≠ y := by
  intro h
  subst y
  have e := Walk.length_eq_zero_iff.mpr (Walk.isPath_iff_nil.mp p.simple)
  have a := p.len
  omega

lemma in_set (p : Link Γ S x y) (a : x ∈ X) (b : y ∈ X)
    (h : z ∈ p.path.support) : z ∈ X ∪ S := by
  rcases p.inside z h with rfl|rfl|c
  · exact mem_union_left _ a
  · exact mem_union_left _ b
  exact mem_union_right _ c

lemma disjoint (hx : x ∈ X) (hy : y ∈ X) (hu : u ∈ Y) (hv : v ∈ Y)
    (h : Disjoint (X ∪ S) (Y ∪ T)) :
    Disjoint p.path.support.toFinset q.path.support.toFinset := by
  refine Finset.disjoint_left.mpr fun z a b => ?_
  exact disjoint_left.mp h (p.in_set hx hy (List.mem_toFinset.mp a))
    (q.in_set hu hv (List.mem_toFinset.mp b))

def widen (p : Link Γ S x y) (inc : S ⊆ T) : Link Γ T x y where
  path := p.path
  simple := p.simple
  len := p.len
  inside z m := (p.inside z m).imp_right (Or.imp_right fun e => inc e)

end Link

/-- A pairing of precisely the vertices X by disjoint paths whose
interiors are nonempty and confined to S. -/
structure Cables (Γ : SimpleGraph V) (S X : Finset V) where
  Edge : Type
  [fin : Fintype Edge]
  l : Edge → V
  r : Edge → V
  covers : ∀ x, x ∈ X ↔ ∃ i, x = l i ∨ x = r i
  link : ∀ i, Link Γ S (l i) (r i)
  sep : ∀ i j, i ≠ j → Disjoint (link i).path.support.toFinset (link j).path.support.toFinset

attribute [instance] Cables.fin

namespace Cables
variable (C : Cables Γ S X)

def Flat (f : V → Bool) := ∀ i, f (C.l i) = f (C.r i)

lemma left (i : C.Edge) : C.l i ∈ X := (C.covers _).mpr ⟨i,Or.inl rfl⟩
lemma right (i : C.Edge) : C.r i ∈ X := (C.covers _).mpr ⟨i,Or.inr rfl⟩

def widen (inc : S ⊆ T) : Cables Γ T X where
  Edge := C.Edge
  l := C.l
  r := C.r
  covers := C.covers
  link i := (C.link i).widen inc
  sep := C.sep

def empty (Γ : SimpleGraph V) (S : Finset V) : Cables Γ S ∅ where
  Edge := Empty
  l := Empty.elim
  r := Empty.elim
  covers := by simp
  link i := Empty.elim i
  sep i := Empty.elim i

variable (D : Cables Γ T Y)

def join (d : Disjoint (X ∪ S) (Y ∪ T)) : Cables Γ (S ∪ T) (X ∪ Y) where
  Edge := C.Edge ⊕ D.Edge
  l := Sum.elim C.l D.l
  r := Sum.elim C.r D.r
  covers x := by
    rw [mem_union,C.covers,D.covers]
    constructor
    · rintro (⟨i,h⟩|⟨i,h⟩)
      · exact ⟨.inl i,h⟩
      exact ⟨.inr i,h⟩
    rintro ⟨i|i,h⟩
    · exact Or.inl ⟨i,h⟩
    exact Or.inr ⟨i,h⟩
  link := fun
    | .inl i => (C.link i).widen subset_union_left
    | .inr i => (D.link i).widen subset_union_right
  sep := by
    rintro (i|i) (j|j) ne
    · exact C.sep i j fun h => ne (congrArg Sum.inl h)
    · exact Link.disjoint (p := C.link i) (q := D.link j)
        (C.left i) (C.right i) (D.left j) (D.right j) d
    · exact (Link.disjoint (p := C.link j) (q := D.link i)
        (C.left j) (C.right j) (D.left i) (D.right i) d).symm
    exact D.sep i j fun h => ne (congrArg Sum.inr h)

lemma flat_join (d : Disjoint (X ∪ S) (Y ∪ T)) (h : (C.join D d).Flat f) :
    C.Flat f ∧ D.Flat f :=
  ⟨fun i => h (.inl i),fun i => h (.inr i)⟩

end Cables

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaCables

/- Lax983985Proofs.VistaParity -/
section PartVistaParity

/- # The unused exits still have even cardinality -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
variable {U I R Q : Finset V} {f : V → Bool}

namespace Cables

lemma of_pair (h : Pairing.Paired Γ S X) :
    ∃ C : Cables Γ S X, ∀ x ∈ X, ∃ y ∈ X, y ≠ x ∧ ∀ f, C.Flat f → f y = f x := by
  obtain ⟨A,B,d,rfl,e,perm,p,hp,dis⟩ := h
  let C : Cables Γ S (A ∪ B) := {
    Edge := ↥A
    l := fun i => i.val
    r := fun i => (e (perm i)).val
    covers := by
      intro x
      constructor
      · intro hx
        rcases mem_union.mp hx with ha|hb
        · exact ⟨⟨x,ha⟩,Or.inl rfl⟩
        exact ⟨perm.symm (e.symm ⟨x,hb⟩),Or.inr (by simp)⟩
      rintro ⟨i,hi|hi⟩
      · exact mem_union_left _ (hi.symm ▸ i.property)
      exact mem_union_right _ (hi.symm ▸ (e (perm i)).property)
    link := fun i => ⟨p i,(hp i).1,(hp i).2.1,(hp i).2.2⟩
    sep := dis }
  refine ⟨C,?_⟩
  intro x hx
  obtain ⟨i,rfl|rfl⟩ := (C.covers _).mp hx
  · exact ⟨_,C.right i,(C.link i).apart.symm,fun _ k => (k i).symm⟩
  exact ⟨_,C.left i,(C.link i).apart,fun _ k => k i⟩

variable (C : Cables Γ S X)
lemma touches {i : C.Edge} (h : x = C.l i ∨ x = C.r i) :
    x ∈ (C.link i).path.support.toFinset := by
  apply List.mem_toFinset.mpr
  rcases h with rfl|rfl
  · exact (C.link i).path.start_mem_support
  exact (C.link i).path.end_mem_support

lemma unique {i j : C.Edge} (h : x = C.l i ∨ x = C.r i) (k : x = C.l j ∨ x = C.r j) :
    i = j := by
  by_contra ne
  exact disjoint_left.mp (C.sep i j ne) (C.touches h) (C.touches k)

include C in
lemma even : Even X.card := by
  let ends := fun i : C.Edge => ({C.l i,C.r i} : Finset V)
  have eq : X = univ.biUnion ends := by
    ext x
    simp [C.covers,ends]
  have sep : (↑(univ : Finset C.Edge) : Set C.Edge).PairwiseDisjoint ends := by
    intro i _ j _ ne
    refine Finset.disjoint_left.mpr fun z h k => ne (C.unique (x := z) ?_ ?_)
    · simpa [ends] using h
    simpa [ends] using k
  have card (i) : (ends i).card = 2 := by simp [ends,(C.link i).apart]
  rw [eq,card_biUnion sep]
  simp_rw [card]
  simp

include C in
theorem remaining (inc : X ⊆ Z) (e : Even Z.card) : Even (Z \ X).card := by
  rw [card_sdiff_of_subset inc]
  obtain ⟨k,hk⟩ := C.even
  obtain ⟨n,hn⟩ := e
  exact ⟨n-k,by omega⟩

end Cables

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaParity

/- Lax983985Proofs.VistaStage -/
section PartVistaStage

/- # Free exits and compatible colorings after a partial pairing -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
variable {U I R Q : Finset V} {f : V → Bool}
namespace Groups
variable {base : (V → Bool) → Prop} {k n : ℕ}

/-- The groups are the classes of exits that every compatible Boolean
coloring gives the same color. No order of the switches is used. -/
structure Stage (Γ : SimpleGraph V) (X S : Finset V) (base : (V → Bool) → Prop) where
  used : Finset V
  sub : used ⊆ X
  paths : Cables Γ S used

namespace Stage
variable (A : Stage Γ X S base)

def Same (x y : V) := ∀ f, base f → A.paths.Flat f → f x = f y
def Done := ∀ x ∈ X, ∀ y ∈ X, A.Same x y
def free := X \ A.used
def block (x : V) := A.free.filter (A.Same x)
def Large (k : ℕ) := ∀ x ∈ X, k+2 ≤ (A.block x).card

lemma refl (x) : A.Same x x := fun _ _ _ => rfl
lemma symm (h : A.Same x y) : A.Same y x := fun _ b c => (h _ b c).symm
lemma trans (h : A.Same x y) (g : A.Same y z) : A.Same x z :=
  fun _ b c => (h _ b c).trans (g _ b c)

lemma eq (h : A.Same x y) : A.block x = A.block y := by
  ext z
  rw [block,block,mem_filter,mem_filter]
  exact and_congr_right fun _ => ⟨A.trans (A.symm h),A.trans h⟩

lemma different (h : ¬ A.Same x y) : Disjoint (A.block x) (A.block y) :=
  Finset.disjoint_left.mpr fun _ a b =>
    h (A.trans (mem_filter.mp a).2 (A.symm (mem_filter.mp b).2))

def reps (T : Finset V) : Prop :=
  T ⊆ A.free ∧ (∀ x ∈ X, ∃ y ∈ T, A.Same x y) ∧
  ∀ x ∈ T, ∀ y ∈ T, A.Same x y → x = y

theorem choose_reps (large : A.Large k) : ∃ T, A.reps T := by
  have one (x : ↥X) : (A.block x.val).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by omega) (large _ x.property))
  let pick (T : Finset V) (h : T.Nonempty) := Classical.choose h
  let chosen (x : ↥X) := pick _ (one x)
  have ok (x : ↥X) : chosen x ∈ A.block x.val := Classical.choose_spec (one x)
  refine ⟨univ.image chosen,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (ok i)).1
  · intro x hx
    exact ⟨chosen ⟨x,hx⟩,mem_image_of_mem _ (mem_univ _),(mem_filter.mp (ok ⟨x,hx⟩)).2⟩
  intro x hx y hy same
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have eq := A.eq (A.trans (mem_filter.mp (ok i)).2
    (A.trans same (A.symm (mem_filter.mp (ok j)).2)))
  have proof (C D : Finset V) (h : C.Nonempty) (g : D.Nonempty) (e : C = D) :
      pick C h = pick D g := by subst D; rfl
  exact proof _ _ _ _ eq

end Stage

end Groups

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaStage

/- Lax983985Proofs.VistaSkip -/
section PartVistaSkip

/- # Choosing an even number of representatives while protecting a pivot -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
variable {U I R Q : Finset V} {f : V → Bool}
namespace Groups
variable {base : (V → Bool) → Prop} {k n : ℕ}
namespace Stage
variable (A : Stage Γ X S base) {A' : Stage Γ X T base}

/-- A round skips at most the class of a specified pivot. -/
structure Picks (A : Stage Γ X S base) (pivot : V) (P : Finset V) : Prop where
  inc : P ⊆ A.free
  parity : Even P.card
  separate : ∀ x ∈ P, ∀ y ∈ P, A.Same x y → x = y
  cover : ∀ x ∈ X, ¬ A.Same x pivot → ∃ y ∈ P, A.Same x y

theorem picks (large : A.Large k) (hx : x ∈ X) : ∃ P, A.Picks x P := by
  obtain ⟨T,inc,cover,uniq⟩ := A.choose_reps large
  by_cases ev : Even T.card
  · exact ⟨T,inc,ev,uniq,fun y hy _ => cover y hy⟩
  obtain ⟨u,hu,su⟩ := cover _ hx
  have sub := erase_subset u T
  refine ⟨T.erase u,sub.trans inc,?_,fun _ i _ j e => uniq _ (sub i) _ (sub j) e,?_⟩
  · rw [card_erase_of_mem hu,Nat.even_iff]
    rw [Nat.even_iff] at ev
    omega
  intro y hy no
  obtain ⟨v,hv,sv⟩ := cover _ hy
  have diff : v ≠ u := fun e => no (A.trans (e ▸ sv) (A.symm su))
  exact ⟨v,mem_erase.mpr ⟨diff,hv⟩,sv⟩

lemma Picks.free_in {A : Stage Γ X S base} (p : A.Picks x P) : P ⊆ X :=
  p.inc.trans sdiff_subset

lemma after (h : A.Picks x P) (hy : y ∈ P) (e : A.Same z y) :
    A.block z \ P = (A.block z).erase y := by
  ext u
  rw [mem_sdiff,mem_erase]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun eq => b (eq.symm ▸ hy),a⟩
  rintro ⟨u0,a⟩
  exact ⟨a,fun b => u0 (h.separate _ b _ hy (A.trans (A.symm (mem_filter.mp a).2) e))⟩

lemma after_count (h : A.Picks x P) (large : A.Large k) (hz : z ∈ X)
    (hy : y ∈ P) (e : A.Same z y) : k+1 ≤ (A.block z \ P).card := by
  have m : y ∈ A.block z := mem_filter.mpr ⟨h.inc hy,e⟩
  rw [A.after h hy e,card_erase_of_mem m]
  have q := large _ hz
  omega

end Stage

end Groups

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaSkip

/- Lax983985Proofs.VistaGrowth -/
section PartVistaGrowth

/- # Counting the two contributions from paired classes -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
variable {U I R Q : Finset V} {f : V → Bool}
namespace Groups
variable {base : (V → Bool) → Prop} {k n : ℕ}
namespace Stage
variable (A : Stage Γ X S base) {A' : Stage Γ X T base}

structure Next (A : Stage Γ X S base) (A' : Stage Γ X T base) (P : Finset V) : Prop where
  used : A'.used = A.used ∪ P
  keep : ∀ x y, A.Same x y → A'.Same x y
  mate : ∀ x ∈ P, ∃ y ∈ P, y ≠ x ∧ A'.Same y x

lemma keep_block (step : A.Next A' P) (e : A'.Same x y) :
    A.block y \ P ⊆ A'.block x := by
  intro z hz
  obtain ⟨h,np⟩ := mem_sdiff.mp hz
  obtain ⟨free,same⟩ := mem_filter.mp h
  obtain ⟨m,n⟩ := mem_sdiff.mp free
  refine mem_filter.mpr ⟨?_,A'.trans e (step.keep _ _ same)⟩
  rw [Stage.free,step.used]
  exact mem_sdiff.mpr ⟨m,fun k => (not_or.mpr ⟨n,np⟩) (mem_union.mp k)⟩

theorem grows (large : A.Large k) (pick : A.Picks a P) (step : A.Next A' P)
    (hx : x ∈ X) (hy : y ∈ P) (s : A.Same x y) :
    2*k+2 ≤ (A'.block x).card := by
  obtain ⟨z,hz,diff,match'⟩ := step.mate _ hy
  have far : ¬ A.Same x z := fun e =>
    diff (pick.separate _ hz _ hy (A.trans (A.symm e) s))
  have no : Disjoint (A.block x \ P) (A.block z \ P) :=
    (A.different far).mono sdiff_subset sdiff_subset
  have inc := union_subset (A.keep_block step (A'.refl x))
    (A.keep_block step (A'.trans (step.keep _ _ s) (A'.symm match')))
  have count := card_le_card inc
  rw [card_union_of_disjoint no] at count
  have l := A.after_count pick large hx hy s
  have r := A.after_count pick large (pick.free_in hz) hz (A.refl z)
  omega

theorem size (large : A.Large k) (pick : A.Picks a P) (step : A.Next A' P)
    (hx : x ∈ X) :
    2*k+2 ≤ (A'.block x).card ∨ (A.Same x a ∧ (A.block x).card ≤ (A'.block x).card) := by
  by_cases h : ∃ y ∈ P, A.Same x y
  · obtain ⟨y,hy,s⟩ := h
    exact Or.inl (A.grows large pick step hx hy s)
  have same : A.Same x a := by by_contra n; exact h (pick.cover x hx n)
  refine Or.inr ⟨same,card_le_card ?_⟩
  intro y hy
  have no : y ∉ P := fun m => h ⟨y,m,(mem_filter.mp hy).2⟩
  exact A.keep_block step (A'.refl x) (mem_sdiff.mpr ⟨hy,no⟩)

theorem still_large (large : A.Large k) (pick : A.Picks a P) (step : A.Next A' P) :
    A'.Large k := by
  intro x hx
  rcases A.size large pick step hx with l|⟨_,l⟩
  · omega
  exact (large _ hx).trans l

end Stage

end Groups

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaGrowth

/- Lax983985Proofs.VistaTwice -/
section PartVistaTwice

/- # Two pairing rounds double the group-size parameter -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
variable {U I R Q : Finset V} {f : V → Bool}
namespace Groups
variable {base : (V → Bool) → Prop} {k n : ℕ}
namespace Stage
variable (A : Stage Γ X S base) {A' : Stage Γ X T base}

def Available (Γ : SimpleGraph V) (X T : Finset V) :=
  ∀ P ⊆ X, Even P.card → Pairing.Paired Γ T P

theorem next (available : Available Γ X T) (sep : Disjoint X (S ∪ T))
    (away : Disjoint S T) (pick : A.Picks a P) :
    ∃ A' : Stage Γ X (S ∪ T) base, A.Next A' P := by
  obtain ⟨C,partner⟩ := Cables.of_pair (available P pick.free_in pick.parity)
  have d : Disjoint (A.used ∪ S) (P ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    rcases mem_union.mp hx with u|s <;> rcases mem_union.mp hy with p|t
    · exact (mem_sdiff.mp (pick.inc p)).2 u
    · exact disjoint_left.mp sep (A.sub u) (mem_union_right _ t)
    · exact disjoint_left.mp sep (pick.free_in p) (mem_union_left _ s)
    exact disjoint_left.mp away s t
  let A' : Stage Γ X (S ∪ T) base :=
    ⟨A.used ∪ P,union_subset A.sub pick.free_in,A.paths.join C d⟩
  have parts (f) (flat : A'.paths.Flat f) : A.paths.Flat f ∧ C.Flat f :=
    A.paths.flat_join C d flat
  refine ⟨A',rfl,?_,?_⟩
  · intro x y h f b flat
    exact h f b (parts _ flat).1
  intro x hx
  obtain ⟨y,hy,no,uniq⟩ := partner _ hx
  exact ⟨y,hy,no,fun f _ flat => uniq f (parts _ flat).2⟩

def widen (inc : S ⊆ T) : Stage Γ X T base := ⟨A.used,A.sub,A.paths.widen inc⟩

theorem twice (first : Available Γ X T) (second : Available Γ X U)
    (sep : Disjoint X (S ∪ T ∪ U)) (one : Disjoint S T) (two : Disjoint (S ∪ T) U)
    (large : A.Large k) (non : X.Nonempty) :
    ∃ D : Stage Γ X (S ∪ T ∪ U) base, D.Done ∨ D.Large (2*k) := by
  obtain ⟨a,ha⟩ := non
  obtain ⟨P,pick⟩ := A.picks large ha
  obtain ⟨C,h⟩ := A.next first (sep.mono_right subset_union_left) one pick
  by_cases full : C.Done
  · exact ⟨C.widen subset_union_left,Or.inl full⟩
  have far : ∃ x ∈ X, ¬ A.Same x a := by
    by_contra bad
    push Not at bad
    exact full fun x hx y hy => h.keep _ _ (A.trans (bad x hx) (A.symm (bad y hy)))
  obtain ⟨b,hb,no⟩ := far
  have big := (A.size large pick h hb).resolve_right (fun z => no z.1)
  have sm := A.still_large large pick h
  obtain ⟨Q,pick'⟩ := C.picks sm hb
  obtain ⟨D,l⟩ := C.next second sep two pick'
  refine ⟨D,Or.inr ?_⟩
  intro x hx
  rcases C.size sm pick' l hx with good|⟨eq,up⟩
  · exact good
  rw [C.eq eq] at up
  exact big.trans up

end Stage

end Groups

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaTwice

/- Lax983985Proofs.VistaRounds -/
section PartVistaRounds

/- # Fitting all preliminary pairings into ten times the degree parameter -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
variable {U I R Q : Finset V} {f : V → Bool}
namespace Groups
variable {base : (V → Bool) → Prop} {k n : ℕ}
namespace Stage
variable (A : Stage Γ X S base) {A' : Stage Γ X T base}

/-- Every exit initially has the other two exits on its switch. -/
def Initial (X : Finset V) (base : (V → Bool) → Prop) :=
  ∀ x ∈ X, ∃ P ⊆ X, 3 ≤ P.card ∧ ∀ y ∈ P, ∀ f, base f → f x = f y

theorem start (init : Initial X base) :
    ∃ A : Stage Γ X ∅ base, A.Large 1 := by
  let A : Stage Γ X ∅ base := ⟨∅,empty_subset _,Cables.empty _ _⟩
  refine ⟨A,?_⟩
  intro x hx
  obtain ⟨P,sub,big,same⟩ := init x hx
  refine big.trans (card_le_card ?_)
  intro y hy
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub hy,notMem_empty _⟩,fun f h _ => same _ hy f h⟩

variable {ι : Type} {left right : ι → Finset V}
def area (left right : ι → Finset V) (i : ι) := left i ∪ right i

structure Rounds (Γ : SimpleGraph V) (X : Finset V) (left right : ι → Finset V) : Prop where
  apart : ∀ i j, i ≠ j → Disjoint (area left right i) (area left right j)
  inner : ∀ i, Disjoint (left i) (right i)
  avoid : ∀ i, Disjoint X (area left right i)
  first : ∀ i, Available Γ X (left i)
  second : ∀ i, Available Γ X (right i)

theorem many (init : Initial X base) (non : X.Nonempty)
    (r : Rounds Γ X left right) (D : Finset ι) :
    ∃ A : Stage Γ X (D.biUnion (area left right)) base, A.Done ∨ A.Large (2^D.card) := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [card_empty,pow_zero]
    obtain ⟨A,a⟩ := start (Γ := Γ) init
    exact ⟨A,Or.inr a⟩
  | @insert i D fresh ih =>
    let S := D.biUnion (area left right)
    have sep : Disjoint S (left i ∪ right i) := by
      refine Finset.disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨j,hj,m⟩ := mem_biUnion.mp hx
      exact disjoint_left.mp (r.apart j i (fun e => fresh (e ▸ hj))) m hy
    have inc : Disjoint X (S ∪ left i ∪ right i) := by
      refine Finset.disjoint_left.mpr fun x hx hy => ?_
      rw [union_assoc] at hy
      rcases mem_union.mp hy with y|y
      · obtain ⟨j,_,m⟩ := mem_biUnion.mp y
        exact disjoint_left.mp (r.avoid j) hx m
      exact disjoint_left.mp (r.avoid i) hx y
    have take : Disjoint (S ∪ left i) (right i) := by
      refine Finset.disjoint_left.mpr fun x hx hy => ?_
      rcases mem_union.mp hx with a|b
      · exact disjoint_left.mp sep a (mem_union_right _ hy)
      exact disjoint_left.mp (r.inner i) b hy
    rw [biUnion_insert,union_comm,area,← union_assoc,card_insert_of_notMem fresh,pow_succ']
    obtain ⟨A,done|large⟩ := ih
    · exact ⟨A.widen (subset_union_left.trans subset_union_left),Or.inl done⟩
    exact A.twice (r.first i) (r.second i) inc (sep.mono_right subset_union_left) take large non

lemma enough (p : 1 ≤ N) : 20*N ≤ 2^(5*N) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : N = 0
    · subst N; decide
    have q := ih (by omega)
    rw [Nat.mul_succ 5,pow_add]
    norm_num
    omega

theorem large_groups (init : Initial X base) (non : X.Nonempty) (pos : 1 ≤ N)
    {a b : Fin (5*N) → Finset V} (r : Rounds Γ X a b)
    (inc : ∀ i, area a b i ⊆ S) :
    ∃ A : Stage Γ X S base, A.Done ∨ A.Large (20*N) := by
  obtain ⟨A,h⟩ := many init non r univ
  have sub : univ.biUnion (area a b) ⊆ S := biUnion_subset.mpr (fun i _ => inc i)
  refine ⟨A.widen sub,?_⟩
  rcases h with done|large
  · exact Or.inl done
  rw [card_univ,Fintype.card_fin] at large
  exact Or.inr fun x hx => (Nat.add_le_add_right (enough pos) 2).trans (large x hx)

end Stage

end Groups

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaRounds

/- Lax983985Proofs.VistaIncident -/
section PartVistaIncident

/- # All links incident to an assigned exit come from at most two vertices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
namespace Tree
variable {A : Tree H X Y}
namespace Arms
variable (W : A.Arms G B) (dis : Disjoint X Y) (off : Disjoint (X ∪ Y) B)

variable [Fintype V] {N : ℕ}

lemma charge (pos : 1 ≤ N) (deg : ∀ z, (H.neighborSet z).ncard ≤ 3*N)
    (x : V) : (Exits.uses W.first W.last x).card ≤ 4*N := by
  let before := fun z => Exits.uses (Index.left (M := A.M) (P := A.marked)) Index.right z
  have count (z) : (before z).card ≤ (A.M.neighborSet z).ncard := Index.small A.low z
  have observe {i : A.Label} (h : i ∈ Exits.uses W.first W.last x) :
      ∃ z ∈ A.marked, W.aim z = x ∧ i ∈ before z := by
    rcases Exits.endpoint.mp (Exits.using_exit.mp h) with m|m
    · exact ⟨i.left,i.segment.left,m.symm,Exits.using_exit.mpr (Exits.endpoint.mpr (Or.inl rfl))⟩
    exact ⟨i.right,i.segment.right,m.symm,Exits.using_exit.mpr (Exits.endpoint.mpr (Or.inr rfl))⟩
  by_cases hx : x ∈ X
  · have low := (count x).trans (A.leaves _ hx)
    by_cases b : ∃ z ∈ A.hubs, W.aim z = x
    · obtain ⟨z,hz,aim⟩ := b
      have sub : Exits.uses W.first W.last x ⊆ before x ∪ before z := by
        intro i hi
        obtain ⟨v,_,e,m⟩ := observe hi
        by_cases k : v ∈ A.hubs
        · have eq := W.inj v k z hz (e.trans aim.symm)
          exact mem_union_right _ (eq ▸ m)
        rw [W.fixed _ k] at e
        exact mem_union_left _ (e ▸ m)
      have inc : A.M.neighborSet z ⊆ H.neighborSet z := fun _ e => A.sub e
      have high := (count z).trans ((Set.ncard_le_ncard inc).trans (deg z))
      exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
    have sub : Exits.uses W.first W.last x ⊆ before x := by
      intro i hi
      obtain ⟨v,_,e,m⟩ := observe hi
      have n : v ∉ A.hubs := fun h => b ⟨v,h,e⟩
      rw [W.fixed _ n] at e
      exact e ▸ m
    exact ((card_le_card sub).trans low).trans (by omega)
  have eq : Exits.uses W.first W.last x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨v,hv,e,_⟩ := observe hi
    exact hx (e ▸ W.marked_end hv)
  simp [eq]

include dis in
lemma connected (x) (hx : x ∈ X) (y) (hy : y ∈ X) (f : V → Bool)
    (flat : ∀ i : A.Label, f (W.first i) = f (W.last i)) : f x = f y := by
  have c := Index.chain (P := A.marked) (mem_union_left _ hx) (mem_union_left _ hy)
    (A.conn _ (A.contains hx) _ (A.contains hy)) (f ∘ W.aim) flat
  simpa only [Function.comp_apply,W.at_leaf dis hx,W.at_leaf dis hy] using c

end Arms

end Tree

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaIncident

/- Lax983985Proofs.VistaOffer -/
section PartVistaOffer

/- # A whole family of candidate paths from one pair of bands -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}

/-- The finitely many possible links from one pair of fresh bands.
The supports of any links selected with distinct exits are disjoint. -/
structure Offer (Γ : SimpleGraph V) (X S : Finset V) (N : ℕ) where
  Edge : Type
  [fin : Fintype Edge]
  l : Edge → V
  r : Edge → V
  loc : ∀ e, l e ∈ X ∧ r e ∈ X
  degree : ∀ x, (Exits.uses l r x).card ≤ 4*N
  across : ∀ x ∈ X, ∀ y ∈ X, ∀ f : V → Bool, (∀ i, f (l i) = f (r i)) → f x = f y
  zone : Edge → Finset V
  disjoint : ∀ i j, Disjoint (Exits.ends l r i) (Exits.ends l r j) → Disjoint (zone i) (zone j)
  route : ∀ i, l i ≠ r i → ∃ p : Link Γ S (l i) (r i), ∀ z ∈ p.path.support, z ∈ zone i

attribute [instance] Offer.fin

variable [Fintype V] {A : Tree H X Y}

theorem Tree.Arms.offer (W : A.Arms G B) (pos : 1 ≤ N) (deg : ∀ z, (H.neighborSet z).ncard ≤ 3*N)
    (le : H ⊔ G ≤ Γ) (dis : Disjoint X Y) (off : Disjoint (X ∪ Y) B)
    (indep : ∀ ⦃x y⦄, H.Adj x y → x ∈ X → y ∉ X) :
    Nonempty (Offer Γ X (Y ∪ B) N) := by
  refine ⟨{ Edge := A.Label
            l := W.first
            r := W.last
            loc := fun i => ⟨W.start_in i,W.final_in i⟩
            degree := W.charge pos deg
            across := W.connected dis
            zone := W.region
            disjoint := fun _ _ h => W.separate off h
            route := ?_ }⟩
  intro i ne
  exact link_of_track ((W.link_sub i).trans le) (W.link_reach i) ne
    (W.link_no dis off indep i (W.start_in i) (W.final_in i))
    (fun _ _ e => W.link_in e) (fun _ h => W.contains h)

variable {R : Weight V} {σ : V → ℝ} {D t w : ℝ}

/-- All assumptions here are properties of one pair of bands. -/
theorem offer (h : Access.Fresh Γ H G K L R σ T S Y B D t w)
    (pos : 1 ≤ N) (bound : D ≤ N) (sep : Disjoint S Y)
    (off : Disjoint (S ∪ Y) B) (ne : Y.Nonempty) (inc : X ⊆ S)
    {J : SimpleGraph V} (le : K ⊔ L ⊔ G ≤ J) :
    Nonempty (Offer J X (Y ∪ B) N) := by
  obtain ⟨A,paths⟩ := transfer h sep ne inc
  obtain ⟨W⟩ := A.arms paths
  have deg (z) : ((K ⊔ L).neighborSet z).ncard ≤ 3*N := by
    have b : (((K ⊔ L).neighborSet z).ncard:ℝ) ≤ 3*(N:ℝ) := by
      linarith only [h.degree z,bound]
    exact_mod_cast b
  refine W.offer pos deg le (sep.mono_left inc)
    (off.mono_left (union_subset_union inc (Subset.refl _))) ?_
  rintro u v (k|l) a b
  · exact disjoint_left.mp sep (inc a) (h.internal.inside k)
  rcases h.attachments.cross l with q|q
  · exact disjoint_left.mp sep (inc b) q.2
  exact disjoint_left.mp sep (inc a) q.1

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaOffer

/- Lax983985Proofs.VistaCopies -/
section PartVistaCopies

/- # Combining the link labels over the fresh band pairs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
namespace Family
variable {X₀ S₀ : Fin m → Finset V} {C : Type} {g : V → C}
variable (O : ∀ i, Offer Γ (X₀ i) (S₀ i) N)

abbrev Label := Σ i, (O i).Edge
def l (e : Label O) := (O e.1).l e.2
def r (e : Label O) := (O e.1).r e.2

def Separate (X S : Fin m → Finset V) :=
  ∀ i j, i ≠ j → Disjoint (X i ∪ S i) (X j ∪ S j)

lemma incident {w : V} {e : Label O} (h : e ∈ Exits.uses (l O) (r O) w) : w ∈ X₀ e.1 := by
  have p := (O e.1).loc e.2
  rcases Exits.endpoint.mp (Exits.using_exit.mp h) with a|a
  · rw [a]; exact p.1
  rw [a]; exact p.2

lemma cap (dis : Separate X₀ S₀) (w : V) : (Exits.uses (l O) (r O) w).card ≤ 4*N := by
  rcases eq_empty_or_nonempty (Exits.uses (l O) (r O) w) with z|⟨e,he⟩
  · simp [z]
  let i := e.1
  let add := fun z : (O i).Edge => (⟨i,z⟩ : Label O)
  have hw : w ∈ X₀ i := incident O he
  have sub : Exits.uses (l O) (r O) w ⊆
      (Exits.uses (O i).l (O i).r w).image add := by
    rintro ⟨j,k⟩ h
    have eq : j = i := by
      by_contra no
      exact disjoint_left.mp (dis j i no) (mem_union_left _ (incident O h)) (mem_union_left _ hw)
    subst j
    exact mem_image.mpr ⟨k,Exits.using_exit.mpr ((Exits.using_exit (l := l O) (r := r O) (e := ⟨i,k⟩)).mp h),rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans ((O i).degree w))

def Represents (X : Fin m → Finset V) (g : V → C) := ∀ i c, ∃ x ∈ X i, g x = c

lemma connected (reps : Represents X₀ g) (i : Fin m) :
    Exchange.Labels.Connected (g ∘ l O) (g ∘ r O) (Exits.copy Sigma.fst i) := by
  intro u v f flat
  obtain ⟨x,hx,rfl⟩ := reps i u
  obtain ⟨y,hy,rfl⟩ := reps i v
  exact (O i).across x hx y hy (f ∘ g)
    fun e => flat ⟨i,e⟩ (mem_filter.mpr ⟨mem_univ _,rfl⟩)

def endpoints (A : Finset (Label O)) := A.biUnion (Exits.ends (l O) (r O))

lemma covers (A : Finset (Label O)) (x : V) :
    x ∈ endpoints O A ↔ ∃ i : ↥A, x = l O i.val ∨ x = r O i.val := by
  rw [endpoints,mem_biUnion]
  constructor
  · rintro ⟨i,hi,k⟩
    exact ⟨⟨i,hi⟩,Exits.endpoint.mp k⟩
  rintro ⟨i,k⟩
  exact ⟨i.val,i.property,Exits.endpoint.mpr k⟩

lemma endpoints_sub (A : Finset (Label O)) (h : ∀ i, X₀ i ⊆ X) : endpoints O A ⊆ X := by
  intro z hz
  obtain ⟨e,_,k⟩ := mem_biUnion.mp hz
  exact h _ (incident O (e := e) (Exits.using_exit.mpr k))

end Family

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaCopies

/- Lax983985Proofs.VistaConnect -/
section PartVistaConnect

/- # Selecting a physically disjoint tree on the groups -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
namespace Family
variable {X₀ S₀ : Fin m → Finset V} {C : Type} {g : V → C}
variable (O : ∀ i, Offer Γ (X₀ i) (S₀ i) N)

lemma realize {A : Finset (Label O)} (ok : Exits.Unique (l O) (r O) A)
    (dis : Separate X₀ S₀) (inside : ∀ i, S₀ i ⊆ S) :
    ∃ p : Cables Γ S (endpoints O A),
      ∀ f, p.Flat f → ∀ e ∈ A, f (l O e) = f (r O e) := by
  have get (i : ↥A) : ∃ p : Link Γ (S₀ i.val.1) (l O i.val) (r O i.val),
      ∀ z ∈ p.path.support, z ∈ (O i.val.1).zone i.val.2 :=
    (O _).route i.val.2 (ok.1 i.val i.property)
  choose p support using get
  have separate (i j : ↥A) (ne : i ≠ j) :
      Disjoint (p i).path.support.toFinset (p j).path.support.toFinset := by
    by_cases h : i.val.1 = j.val.1
    · have nd : i.val ≠ j.val := fun e => ne (Subtype.ext e)
      have apart := ok.2 _ i.property _ j.property nd
      have pair (u v : Label O) (same : u.1 = v.1)
          (free : Disjoint (Exits.ends (l O) (r O) u) (Exits.ends (l O) (r O) v)) :
          Disjoint ((O u.1).zone u.2) ((O v.1).zone v.2) := by
        rcases u with ⟨k,u⟩
        rcases v with ⟨m,v⟩
        change k = m at same
        subst m
        exact (O k).disjoint u v free
      exact (pair _ _ h apart).mono
        (fun z hz => support i z (List.mem_toFinset.mp hz))
        (fun z hz => support j z (List.mem_toFinset.mp hz))
    exact Link.disjoint (p := p i) (q := p j) ((O _).loc i.val.2).1 ((O _).loc i.val.2).2
      ((O _).loc j.val.2).1 ((O _).loc j.val.2).2 (dis _ _ h)
  let P : Cables Γ S (endpoints O A) :=
    { Edge := ↥A
      l := fun i => l O i.val
      r := fun i => r O i.val
      covers := covers O A
      link := fun i => (p i).widen (inside _)
      sep := separate }
  exact ⟨P,fun _ flat e he => flat ⟨e,he⟩⟩

/-- One connected exterior on the groups is all the later argument needs.
We retain only the paths chosen by an actual labeled spanning tree. -/
def Across (p : Cables Γ S X) (g : V → C) : Prop :=
  ∀ f : C → Bool, p.Flat (f ∘ g) → ∀ i j, f i = f j

variable [UseExits] in
theorem connect {X₁ S₁ : Fin (20*N) → Finset V} (pos : 1 ≤ N) (O : ∀ i : Fin (20*N), Offer Γ (X₁ i) (S₁ i) N)
    (dis : Separate X₁ S₁) (inside : ∀ i, S₁ i ⊆ S) (use : ∀ i, X₁ i ⊆ X)
    (reps : Represents X₁ g) :
    ∃ B ⊆ X, ∃ p : Cables Γ S B, Across p g := by
  obtain ⟨A,tree,free⟩ := UseExits.apply pos Sigma.fst (connected O reps) (cap O dis)
  obtain ⟨p,h⟩ := realize O free dis inside
  refine ⟨_,endpoints_sub O A use,p,?_⟩
  intro f flat i j
  exact (tree.1 i j).joined f (h _ flat)

end Family

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaConnect

/- Lax983985Proofs.VistaBlocks -/
section PartVistaBlocks

/- # Offering a different exit of each group to each tree -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
variable {U I R Q : Finset V} {f : V → Bool}
namespace Groups
variable {base : (V → Bool) → Prop} {k n : ℕ}
namespace Stage
variable (A : Stage Γ X S base) {A' : Stage Γ X T base}

def blocks := X.image A.block
abbrev Class := ↥A.blocks

lemma block_mem (h : x ∈ X) : A.block x ∈ A.blocks := mem_image_of_mem _ h

lemma section_info (c : A.Class) : ∃ x ∈ X, A.block x = c.val := mem_image.mp c.property

lemma belongs (c : A.Class) (h : x ∈ c.val) : x ∈ A.free ∧ A.block x = c.val := by
  obtain ⟨y,_,e⟩ := A.section_info c
  rw [← e] at h ⊢
  exact ⟨(mem_filter.mp h).1,(A.eq (mem_filter.mp h).2).symm⟩

variable (non : X.Nonempty)

def group (non : X.Nonempty) (x : V) : A.Class :=
  if h : x ∈ X then ⟨A.block x,A.block_mem h⟩ else
    ⟨A.block (Classical.choose non),A.block_mem (Classical.choose_spec non)⟩

include non in
lemma group_eq (h : x ∈ X) : (A.group non x).val = A.block x := by simp [group,h]

include non in
lemma assigned (c : A.Class) (h : x ∈ c.val) : A.group non x = c := by
  obtain ⟨fr,eq⟩ := A.belongs c h
  exact Subtype.ext ((A.group_eq non (mem_sdiff.mp fr).1).trans eq)

lemma inhabited (large : A.Large k) (c : A.Class) : k+2 ≤ c.val.card := by
  obtain ⟨x,h,e⟩ := A.section_info c
  rw [← e]
  exact large x h

include non in
lemma group_same (large : A.Large k) (h : x ∈ X) (g : y ∈ X)
    (eq : A.group non x = A.group non y) : A.Same x y := by
  have e := congrArg Subtype.val eq
  rw [A.group_eq non h,A.group_eq non g] at e
  have pos := large _ h
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A.block x).card by omega)
  have t := (mem_filter.mp hz).2
  rw [e] at hz
  exact A.trans t (A.symm (mem_filter.mp hz).2)

include non in
theorem allocate (large : A.Large k) :
    ∃ X₀ : Fin k → Finset V, (∀ i, X₀ i ⊆ A.free) ∧
      (∀ i j, i ≠ j → Disjoint (X₀ i) (X₀ j)) ∧ Family.Represents X₀ (A.group non) := by
  have count (c : A.Class) : Fintype.card (Fin k) ≤ Fintype.card ↥c.val := by
    rw [Fintype.card_fin,Fintype.card_coe]
    have s := A.inhabited large c
    omega
  let e (c : A.Class) := Classical.choice (Trees.Branch.number (count c))
  let z (i : Fin k) (c : A.Class) := (e c i).val
  let T (i : Fin k) := univ.image (z i)
  have loc (i) (c : A.Class) : z i c ∈ c.val := (e c i).property
  refine ⟨T,?_,?_,?_⟩
  · intro i x h
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    exact (A.belongs _ (loc i c)).1
  · intro i j no
    refine Finset.disjoint_left.mpr fun x h k => ?_
    obtain ⟨c,_,hc⟩ := mem_image.mp h
    obtain ⟨d,_,hd⟩ := mem_image.mp k
    have eq : c = d := (A.assigned non c (hc ▸ loc i c)).symm.trans
      (A.assigned non d (hd ▸ loc j d))
    subst d
    exact no ((e c).injective (Subtype.ext (hc.trans hd.symm)))
  intro i c
  exact ⟨z i c,mem_image_of_mem _ (mem_univ _),A.assigned non c (loc i c)⟩

end Stage

end Groups

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaBlocks

/- Lax983985Proofs.VistaMerge -/
section PartVistaMerge

/- # Combining the selected tree with the earlier pairings -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
variable {U I R Q : Finset V} {f : V → Bool}
namespace Groups
variable {base : (V → Bool) → Prop} {k n : ℕ}
namespace Stage
variable (A : Stage Γ X S base) {A' : Stage Γ X T base}

theorem extend (non : X.Nonempty) (large : A.Large k)
    (sub : P ⊆ A.free) (C : Cables Γ T P)
    (sep : Disjoint X (S ∪ T)) (dis : Disjoint S T)
    (all : Family.Across C (A.group non)) :
    ∃ D : Stage Γ X (S ∪ T) base, D.Done := by
  have inc : P ⊆ X := sub.trans sdiff_subset
  have d : Disjoint (A.used ∪ S) (P ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    rcases mem_union.mp hx with u|s <;> rcases mem_union.mp hy with p|t
    · exact (mem_sdiff.mp (sub p)).2 u
    · exact disjoint_left.mp sep (A.sub u) (mem_union_right _ t)
    · exact disjoint_left.mp sep (inc p) (mem_union_left _ s)
    exact disjoint_left.mp dis s t
  let D : Stage Γ X (S ∪ T) base :=
    ⟨A.used ∪ P,union_subset A.sub inc,A.paths.join C d⟩
  refine ⟨D,?_⟩
  intro x hx y hy f baseF flat
  obtain ⟨l,r⟩ := A.paths.flat_join C d flat
  have rep (c : A.Class) : ∃ x ∈ X, A.group non x = c := by
    obtain ⟨z,hz,eq⟩ := A.section_info c
    exact ⟨z,hz,Subtype.ext ((A.group_eq non hz).trans eq)⟩
  choose vertex hv eq using rep
  let g (c : A.Class) := f (vertex c)
  have ge (z : V) (hz : z ∈ X) : g (A.group non z) = f z :=
    A.group_same non large (hv _) hz (eq _) f baseF l
  have cg : C.Flat (g ∘ A.group non) := by
    intro i
    simp only [Function.comp_apply,ge _ (inc (C.left i)),ge _ (inc (C.right i)),r i]
  exact (ge _ hx).symm.trans ((all _ cg _ _).trans (ge _ hy))

variable [UseExits] in
theorem join_groups (pos : 1 ≤ N) (non : X.Nonempty) (large : A.Large (20*N))
    {inside : Fin (20*N) → Finset V}
    (supports : ∀ i, inside i ⊆ T)
    (apart : ∀ i j, i ≠ j → Disjoint (inside i) (inside j))
    (offers : ∀ i, ∀ Q ⊆ X, Nonempty (Offer Γ Q (inside i) N))
    (sep : Disjoint X (S ∪ T)) (dis : Disjoint S T) :
    ∃ D : Stage Γ X (S ∪ T) base, D.Done := by
  obtain ⟨X₀,inc,diff,reps⟩ := A.allocate non large
  have x0 (i) : X₀ i ⊆ X := (inc i).trans sdiff_subset
  let O := fun i => Classical.choice (offers i _ (x0 i))
  have side : Disjoint X T := sep.mono_right subset_union_right
  have zones : Family.Separate X₀ inside := by
    intro i j ne
    refine Finset.disjoint_left.mpr fun x h m => ?_
    rcases mem_union.mp h with l|l <;> rcases mem_union.mp m with r|r
    · exact disjoint_left.mp (diff _ _ ne) l r
    · exact disjoint_left.mp side (x0 i l) (supports j r)
    · exact disjoint_left.mp side (x0 j r) (supports i l)
    exact disjoint_left.mp (apart _ _ ne) l r
  obtain ⟨P,sub,C,across⟩ := Family.connect pos O zones supports inc reps
  exact A.extend non large sub C sep dis across

def Complete (Γ : SimpleGraph V) (X S : Finset V) (base : (V → Bool) → Prop) : Prop :=
  ∃ C : Cables Γ S X, ∀ f, base f → C.Flat f → ∀ x ∈ X, ∀ y ∈ X, f x = f y

theorem finish (done : A.Done) (even : Even X.card) (last : Available Γ X T)
    (sep : Disjoint X (S ∪ T)) (dis : Disjoint S T) :
    Complete Γ X (S ∪ T) base := by
  obtain ⟨C,_⟩ := Cables.of_pair (last _ sdiff_subset (A.paths.remaining A.sub even))
  have d : Disjoint (A.used ∪ S) ((X \ A.used) ∪ T) := by
    refine Finset.disjoint_left.mpr fun x h k => ?_
    rcases mem_union.mp h with a|a <;> rcases mem_union.mp k with b|b
    · exact (mem_sdiff.mp b).2 a
    · exact disjoint_left.mp sep (A.sub a) (mem_union_right _ b)
    · exact disjoint_left.mp sep (mem_sdiff.mp b).1 (mem_union_left _ a)
    exact disjoint_left.mp dis a b
  let D := A.paths.join C d
  have all : ∀ f, base f → D.Flat f → ∀ x ∈ X, ∀ y ∈ X, f x = f y :=
    fun f b h x hx y hy => done _ hx _ hy f b (A.paths.flat_join C d h).1
  have eq : A.used ∪ (X \ A.used) = X := union_sdiff_of_subset A.sub
  have e : ∃ E : Cables Γ (S ∪ T) (A.used ∪ (X \ A.used)),
      ∀ f, base f → E.Flat f → ∀ x ∈ X, ∀ y ∈ X, f x = f y := ⟨D,all⟩
  rwa [eq] at e

end Stage

end Groups

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaMerge

/- Lax983985Proofs.VistaSlots -/
section PartVistaSlots

/- # A concrete allocation of the fresh band pairs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
variable {U I R Q : Finset V} {f : V → Bool}
namespace Groups
variable {base : (V → Bool) → Prop} {k n : ℕ}

open Stage

abbrev Jobs (N : ℕ) := ((Fin (5*N) × Bool) ⊕ Fin (20*N)) ⊕ Unit

def early (i : Fin (5*N)) (b : Bool) : Jobs N := .inl (.inl (i,b))
def middle (i : Fin (20*N)) : Jobs N := .inl (.inr i)
def finalSlot (N : ℕ) : Jobs N := .inr ()

lemma card_jobs (N : ℕ) : Fintype.card (Jobs N) = 30*N + 1 := by
  simp [Jobs,Fintype.card_sum,Fintype.card_prod]
  omega

lemma card_pairs (p : 1 ≤ N) : Fintype.card (Option (Jobs N)) ≤ 40*N := by
  rw [Fintype.card_option,card_jobs]
  omega

/-- Each fresh pair can either serve an arbitrary pairing or offer a
connected family of links. The two uses require separate bands. -/
structure Flexible (Γ : SimpleGraph V) (X Z : Finset V) (N : ℕ) : Prop where
  pair : Available Γ X Z
  links : ∀ P ⊆ X, Nonempty (Offer Γ P Z N)

variable (Zs : Jobs N → Finset V)

def firstBands := univ.biUnion fun i => area (fun i => Zs (early i false))
    (fun i => Zs (early i true)) i
def treeBands := univ.biUnion fun i => Zs (middle i)
def zones := firstBands Zs ∪ treeBands Zs ∪ Zs (finalSlot N)

lemma in_first (h : x ∈ firstBands Zs) : ∃ i b, x ∈ Zs (early i b) := by
  obtain ⟨i,_,k⟩ := mem_biUnion.mp h
  rcases mem_union.mp k with v|v
  · exact ⟨i,false,v⟩
  exact ⟨i,true,v⟩

lemma in_tree (h : x ∈ treeBands Zs) : ∃ i, x ∈ Zs (middle i) := by
  obtain ⟨i,_,k⟩ := mem_biUnion.mp h
  exact ⟨i,k⟩

lemma in_zones (h : x ∈ zones Zs) : ∃ i, x ∈ Zs i := by
  rcases mem_union.mp h with a|a
  · rcases mem_union.mp a with b|b
    · obtain ⟨i,t,h⟩ := in_first Zs b
      exact ⟨_,h⟩
    obtain ⟨i,h⟩ := in_tree Zs b
    exact ⟨_,h⟩
  exact ⟨_,a⟩

variable (apart : ∀ i j, i ≠ j → Disjoint (Zs i) (Zs j))
  (away : ∀ i, Disjoint X (Zs i))
  (supply : ∀ i, Flexible Γ X (Zs i) N)

include apart away supply in
lemma rounds : Rounds Γ X (fun i => Zs (early i false)) (fun i => Zs (early i true)) where
  apart := by
    intro i j ne
    refine Finset.disjoint_left.mpr fun x h m => ?_
    rcases mem_union.mp h with a|a <;> rcases mem_union.mp m with b|b
    · exact disjoint_left.mp (apart (early i false) (early j false) (by simp [early,ne])) a b
    · exact disjoint_left.mp (apart (early i false) (early j true) (by simp [early])) a b
    · exact disjoint_left.mp (apart (early i true) (early j false) (by simp [early])) a b
    exact disjoint_left.mp (apart (early i true) (early j true) (by simp [early,ne])) a b
  inner i := apart _ _ (by simp [early])
  avoid := fun i => Finset.disjoint_left.mpr fun _ h k =>
    (mem_union.mp k).elim (disjoint_left.mp (away (early i false)) h)
      (disjoint_left.mp (away (early i true)) h)
  first i := (supply _).pair
  second i := (supply _).pair

end Groups

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaSlots

/- Lax983985Proofs.VistaCompletion -/
section PartVistaCompletion

/- # Connected pairing of every exit with paths in fresh bands -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
variable {V : Type} {H G K L M : SimpleGraph V} {S T X Y Z P B : Finset V}
  {a b c u v x y z : V}
variable {N m : ℕ} {Γ : SimpleGraph V}
variable {U I R Q : Finset V} {f : V → Bool}
namespace Groups
variable {base : (V → Bool) → Prop} {k n : ℕ}
open Stage
variable (Zs : Jobs N → Finset V)
variable (apart : ∀ i j, i ≠ j → Disjoint (Zs i) (Zs j))
  (away : ∀ i, Disjoint X (Zs i))
  (supply : ∀ i, Flexible Γ X (Zs i) N)

variable [UseExits] in
include apart away supply in
theorem complete (pos : 1 ≤ N) (non : X.Nonempty) (even : Even X.card) (initial : Initial X base) :
    Complete Γ X (zones Zs) base := by
  have sep : Disjoint X (zones Zs) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i,h⟩ := in_zones Zs hy
    exact disjoint_left.mp (away i) hx h
  have st : Disjoint (firstBands Zs) (treeBands Zs) := by
    refine Finset.disjoint_left.mpr fun x a b => ?_
    obtain ⟨i,t,h⟩ := in_first Zs a
    obtain ⟨j,k⟩ := in_tree Zs b
    exact disjoint_left.mp (apart (early i t) (middle j) (by simp [early,middle])) h k
  have endSep : Disjoint (firstBands Zs ∪ treeBands Zs) (Zs (finalSlot N)) := by
    refine Finset.disjoint_left.mpr fun x a b => ?_
    rcases mem_union.mp a with l|l
    · obtain ⟨i,t,h⟩ := in_first Zs l
      exact disjoint_left.mp (apart (early i t) (finalSlot N) (by simp [early,finalSlot])) h b
    obtain ⟨i,h⟩ := in_tree Zs l
    exact disjoint_left.mp (apart (middle i) (finalSlot N) (by simp [middle,finalSlot])) h b
  obtain ⟨A,good⟩ := large_groups (S := firstBands Zs) initial non pos (rounds Zs apart away supply)
    (fun i => subset_biUnion_of_mem _ (mem_univ i))
  have finish : ∃ D : Stage Γ X (firstBands Zs ∪ treeBands Zs) base, D.Done := by
    rcases good with done|large
    · exact ⟨A.widen subset_union_left,done⟩
    apply A.join_groups (inside := fun i => Zs (middle i)) pos non large
      _ _ (fun i Q h => (supply _).links Q h) (sep.mono_right subset_union_left) st
    · exact fun i => subset_biUnion_of_mem (fun j => Zs (middle j)) (mem_univ i)
    exact fun i j no => apart (middle i) (middle j) (by simp [middle,no])
  obtain ⟨D,done⟩ := finish
  exact D.finish done even (supply _).pair sep endSep

end Groups

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaCompletion

/- Lax983985Proofs.VistaFlexible -/
section PartVistaFlexible

/- # Every fresh pair supplies all the choices needed for connecting switches -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph

theorem DisjointRoutes.lift {V I : Type} {G H : SimpleGraph V} {B Z : Finset V}
    {l r : I → V} (w : DisjointRoutes G B l r) (le : G ≤ H) (inc : B ⊆ Z) :
    DisjointRoutes H Z l r := by
  obtain ⟨perm,p,h,sep⟩ := w
  let incG : G →g H := ⟨id,fun e => le e⟩
  have eq (i) : ((p i).map incG).support = (p i).support := by
    rw [SimpleGraph.Walk.support_map]
    exact List.map_id _
  refine ⟨perm,fun i => (p i).map incG,?_,?_⟩
  · intro i
    refine ⟨(h i).1.map (show Function.Injective incG from Function.injective_id),?_,?_⟩
    · rw [SimpleGraph.Walk.length_map]; exact (h i).2.1
    intro z hz
    rw [eq] at hz
    exact ((h i).2.2 z hz).imp_right (Or.imp_right fun b => inc b)
  intro i j no
  rw [eq,eq]
  exact sep i j no

namespace Branches
open Groups
variable {V : Type} [Fintype V] {Γ H G K L J : SimpleGraph V} {N : ℕ}
  {X T S Y B : Finset V} {R : Weight V} {σ : V → ℝ} {D t w : ℝ}

theorem flexible (h : Access.Fresh Γ H G K L R σ T S Y B D t w)
    (pos : 1 ≤ N) (bound : D ≤ N) (sep : Disjoint S Y)
    (off : Disjoint (S ∪ Y) B) (ne : Y.Nonempty) (inc : X ⊆ S)
    (le : K ⊔ L ⊔ G ≤ J) : Flexible J X (Y ∪ B) N := by
  refine ⟨?_,fun Q sub => offer h pos bound sep off ne (sub.trans inc) le⟩
  intro P sub even
  obtain ⟨A,B',d,eq,e,paths⟩ := h.pair _ (sub.trans inc) even
  exact ⟨A,B',d,eq,e,paths.lift (le_sup_right.trans le) subset_union_right⟩

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaFlexible

/- Lax983985Proofs.VistaGates -/
section PartVistaGates

/- # A connected pairing of the three exits of each selected switch -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
open Groups
variable {V I : Type} {H G Γ : SimpleGraph V} {S T X Y Z : Finset V}
  {x y : V} {a b : I} {N : ℕ}

def exits (Q : Switch H) : Finset V := {Q.d,Q.mid false,Q.mid true}

lemma mid_in (Q : Switch H) (b : Bool) : Q.mid b ∈ Q.site :=
  (Q.cover b _).mpr (Or.inl (Q.left b).end_mem_support)

lemma mid_pair (Q : Switch H) : Q.mid false ≠ Q.mid true := by
  intro eq
  have h := (Q.left false).end_mem_support
  have k := Eq.mp (congrArg (fun z => z ∈ (Q.left false).support) eq) h
  exact Q.separate false _ k (Q.right false).end_mem_support

lemma outside (Q : Switch H) : Q.a ∉ exits Q := by
  have ad : Q.a ≠ Q.d := by
    intro eq
    have h := (Q.left false).start_mem_support
    have k := Eq.mp (congrArg (fun z => z ∈ (Q.left false).support) eq) h
    exact Q.separate false _ k (Q.right false).start_mem_support
  simp [exits,ad,Q.left_ne]

lemma terminal (Q : Switch H) : Q.terminal x ↔ x = Q.a ∨ x ∈ exits Q := by
  simp only [Switch.terminal,exits,Bool.exists_bool,mem_insert,mem_singleton]

lemma triplet (Q : Switch H) : (exits Q).card = 3 := by
  have f : Q.d ≠ Q.mid false := Q.right_ne true
  have t : Q.d ≠ Q.mid true := Q.right_ne false
  simp [exits,f,t,mid_pair Q]

lemma exits_in (Q : Switch H) (h : x ∈ exits Q) : x ∈ Q.site := by
  simp only [exits,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact Q.d_mem
  · exact mid_in _ _
  exact mid_in _ _

variable [Fintype I] (sw : I → Switch H)

def gates := univ.biUnion fun i => exits (sw i)
def constantOn (f : V → Bool) := ∀ i, ∀ x ∈ exits (sw i), ∀ y ∈ exits (sw i), f x = f y

lemma gate : x ∈ gates sw ↔ ∃ i, x ∈ exits (sw i) := by simp [gates]

lemma count_gates (sep : ∀ i j x, x ∈ (sw i).site → x ∈ (sw j).site → i = j) :
    (gates sw).card = Fintype.card I * 3 := by
  have d : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => exits (sw i)) := by
    intro i _ j _ no
    exact Finset.disjoint_left.mpr fun x u v => no (sep _ _ x (exits_in _ u) (exits_in _ v))
  rw [gates,card_biUnion d]
  simp [triplet]

lemma start_switches : Groups.Stage.Initial (gates sw) (constantOn sw) := by
  intro x hx
  obtain ⟨i,m⟩ := (gate sw).mp hx
  exact ⟨exits (sw i),fun _ k => (gate sw).mpr ⟨i,k⟩,(triplet _).ge,fun y h f b => b i x m y h⟩

variable [UseExits] in
theorem exit_pairing (pos : 1 ≤ N)
    (sep : ∀ i j x, x ∈ (sw i).site → x ∈ (sw j).site → i = j)
    (non : Nonempty I) (even : Even (Fintype.card I))
    (W : Jobs N → Finset V)
    (separate : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (away : ∀ i, Disjoint (gates sw) (W i))
    (supply : ∀ i, Flexible Γ (gates sw) (W i) N) :
    Groups.Stage.Complete Γ (gates sw) (zones W) (constantOn sw) := by
  obtain ⟨i⟩ := non
  have ne : (gates sw).Nonempty :=
    ⟨(sw i).d,(gate sw).mpr ⟨i,mem_insert_self _ _⟩⟩
  have ev : Even (gates sw).card := by
    rw [count_gates sw sep]
    exact even.mul_right _
  exact Groups.complete W separate away supply pos ne ev (start_switches _)

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaGates

/- Lax983985Proofs.VistaSwitchMap -/
section PartVistaSwitchMap

/- # Projecting a switch injectively only on its own support -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Projection
open SimpleGraph Branches
variable {V W I : Type} {G H Γ : SimpleGraph V} {K : SimpleGraph W}
  {f : G →g K} {x y z : V} {u v : W} {S U T : Set V}

lemma simple (p : G.Walk x y) (hp : p.IsPath)
    (inc : ∀ z ∈ p.support, z ∈ S) (inj : Set.InjOn f S) : (p.map f).IsPath := by
  rw [Walk.isPath_def,Walk.support_map]
  exact hp.support_nodup.map_on fun u a v b h => inj (inc u a) (inc v b) h

/-- The map need only be one-to-one on this switch, including the
vertices that are internal in just one of the two states. -/
def project (Q : Switch G) (f : G →g K) (inj : Set.InjOn f Q.site) : Switch K where
  site := f '' Q.site
  a := f Q.a
  d := f Q.d
  mid b := f (Q.mid b)
  left b := (Q.left b).map f
  right b := (Q.right b).map f
  left_path b := simple _ (Q.left_path b) (fun z h => (Q.cover b z).mpr (Or.inl h)) inj
  right_path b := simple _ (Q.right_path b) (fun z h => (Q.cover b z).mpr (Or.inr h)) inj
  left_ne b e := Q.left_ne b (inj Q.a_mem (mid_in Q _) e)
  right_ne b e := Q.right_ne b (inj Q.d_mem (mid_in Q _) e)
  separate b x := by
    simp only [Walk.support_map,List.mem_map]
    rintro ⟨a,ha,rfl⟩ ⟨d,hd,h⟩
    have eq := inj ((Q.cover b d).mpr (Or.inr hd)) ((Q.cover b a).mpr (Or.inl ha)) h
    exact Q.separate b a ha (eq ▸ hd)
  cover b x := by
    simp only [Set.mem_image,Walk.support_map,List.mem_map,Q.cover b]
    constructor
    · rintro ⟨v,h|h,rfl⟩
      · exact .inl ⟨v,h,rfl⟩
      · exact .inr ⟨v,h,rfl⟩
    · rintro (⟨v,h,rfl⟩|⟨v,h,rfl⟩)
      · exact ⟨v,.inl h,rfl⟩
      · exact ⟨v,.inr h,rfl⟩

lemma terminal_iff (Q : Switch G) (inj : Set.InjOn f Q.site) (hx : x ∈ Q.site) :
    (project Q f inj).terminal (f x) ↔ Q.terminal x := by
  simp only [Switch.terminal,project]
  constructor
  · rintro (h|h|⟨b,h⟩)
    · exact .inl (inj hx Q.a_mem h)
    · exact .inr (.inl (inj hx Q.d_mem h))
    exact .inr (.inr ⟨b,inj hx (mid_in Q b) h⟩)
  rintro (rfl|rfl|⟨b,rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr ⟨b,rfl⟩)

end Projection

end Lax983985Proofs.Ten.Layers
end

end PartVistaSwitchMap

/- Lax983985Proofs.VistaPush -/
section PartVistaPush

/- # Projecting the exterior without identifying any active vertex -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Projection
open SimpleGraph Branches
variable {V W I : Type} {G H Γ : SimpleGraph V} {K : SimpleGraph W}
  {f : G →g K} {x y z : V} {u v : W} {S U T : Set V}

variable (f : G →g K) (sub : H ≤ G)

/-- Project only edges of the supplied subgraph. In particular isolated
locations outside the selected set do not have to have distinct images. -/
def imageGraph (f : G →g K) (sub : H ≤ G) : SimpleGraph W where
  Adj a b := ∃ u v, H.Adj u v ∧ f u = a ∧ f v = b
  symm := ⟨by rintro _ _ ⟨u,v,e,rfl,rfl⟩; exact ⟨v,u,e.symm,rfl,rfl⟩⟩
  loopless := ⟨by rintro _ ⟨u,v,e,rfl,m⟩; exact (f.map_rel (sub e)).ne m.symm⟩

lemma image_sub : imageGraph f sub ≤ K := by
  rintro _ _ ⟨u,v,e,rfl,rfl⟩
  exact f.map_rel (sub e)

lemma image_reach (p : H.Reachable x y) : (imageGraph f sub).Reachable (f x) (f y) := by
  let g : H →g imageGraph f sub := ⟨f,fun {a b} e => ⟨a,b,e,rfl,rfl⟩⟩
  exact p.map g

variable (onS : ∀ ⦃x y⦄, H.Adj x y → x ∈ S) (inj : Set.InjOn f S)

include onS in
lemma image_active (e : (imageGraph f sub).Adj u v) : u ∈ f '' S := by
  obtain ⟨x,y,h,rfl,_⟩ := e
  exact ⟨x,onS h,rfl⟩

include onS inj in
lemma image_iff (hx : x ∈ S) (hy : y ∈ S) :
    (imageGraph f sub).Adj (f x) (f y) ↔ H.Adj x y := by
  constructor
  · rintro ⟨u,v,e,a,b⟩
    rwa [inj (onS e) hx a,inj (onS e.symm) hy b] at e
  exact fun e => ⟨x,y,e,rfl,rfl⟩

include onS inj in
lemma image_degree (hx : x ∈ S) :
    ((imageGraph f sub).neighborSet (f x)).ncard = (H.neighborSet x).ncard := by
  have eq : (imageGraph f sub).neighborSet (f x) = f '' (H.neighborSet x) := by
    ext v
    constructor
    · rintro ⟨a,b,e,h,rfl⟩
      have same := inj (onS e) hx h
      subst a
      exact ⟨b,e,rfl⟩
    rintro ⟨b,e,rfl⟩
    exact ⟨x,b,e,rfl,rfl⟩
  rw [eq]
  exact (inj.mono (show H.neighborSet x ⊆ S from fun _ e => onS (H.adj_symm e))).ncard_image

include onS in
lemma image_zero (hx : u ∉ f '' S) :
    ((imageGraph f sub).neighborSet u).ncard = 0 := by
  have empty : (imageGraph f sub).neighborSet u = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ e => hx (image_active f sub onS e)
  rw [empty,Set.ncard_empty]

end Projection

end Lax983985Proofs.Ten.Layers
end

end PartVistaPush

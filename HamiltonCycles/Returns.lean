module

public import HamiltonCycles.PathCovers

/-! # Returns, marked positions and scale choices -/

@[expose] public section

/- Lovasz.VistaSpacing -/
section PartVistaSpacing

/-! # Variable positions are separated around their cycle -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)

lemma same_ring {u v : ↥P.positions} (e : P.ringGraph.Adj u.val v.val) :
    P.level u = P.level v := congrArg Sigma.fst (P.stay _ _ e)

lemma local_edge {u v : ↥P.positions} (e : P.ringGraph.Adj u.val v.val)
    (m : P.level u = 0) : (P.frame 0).ring.traces.Adj u.val v.val := by
  obtain ⟨i,k,h⟩ := e
  have a : P.level u = i :=
    P.level_eq u i (mem_biUnion.mpr ⟨k.val,k.property,(P.frame i).ring.member_of_trace k h⟩)
  have b := a.symm.trans m
  rw [← b]
  exact ⟨k,h⟩

lemma terminal_spacing {u v : ↥P.positions} (m : P.variableEnd u) (n : P.variableEnd v)
    (diff : u ≠ v) : v.val ∉ Trees.twoSteps (P.frame 0).ring.traces u.val := by
  obtain ⟨i,rfl⟩ := m
  obtain ⟨j,rfl⟩ := n
  apply (P.frame 0).options.spaced ((P.frame 0).branch (P.selection 0) i)
    ((P.frame 0).branch (P.selection 0) j)
  intro e
  exact diff (Subtype.ext (congrArg (P.frame 0).options.dest e))

lemma spacing {u v : ↥P.positions} (m : P.variableEnd u) (diff : u ≠ v)
    (near : (∃ b, P.turns.turn b u = v) ∨ ∃ b c, P.turns.turn c (P.turns.turn b u) = v) :
    ¬P.variableEnd v := by
  intro n
  apply P.terminal_spacing m n diff
  have level := P.level_eq u 0 (P.variable_row m)
  rw [Trees.twoSteps_mem]
  rcases near with ⟨b,rfl⟩|⟨b,c,rfl⟩
  · exact Or.inr (Or.inl (P.local_edge (P.rotations_edge u b) level))
  have e := P.rotations_edge u b
  exact Or.inr (Or.inr ⟨_,P.local_edge e level,
    P.local_edge (P.rotations_edge _ c) ((P.same_ring e).symm.trans level)⟩)

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaSpacing

/- Lovasz.TenNetwork -/
section PartTenNetwork

/-! # Possible links, trial supports and short returns -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Lovasz.Nine.Returns
open Lovasz.Ten.Phase
variable {t : ℕ} {I : Fin t → Type} {X C L : Type} {S : Phase.System X C}

/-- Potential oriented links, with both directions allowed and all
insertion choices included. Different routes can have the same ports. -/
structure Network (S : Phase.System X C) (L : Type) (I : Fin t → Type) where
  src : L → X
  dst : L → X
  fixed : L → Bool
  trials : L → ∀ a, Finset (I a)
  variable_link : ∀ e, fixed e = false → S.label (src e) ≠ S.label (dst e)
  spacing : ∀ e f, S.Near (dst e) (src f) → fixed e = true ∨ fixed f = true
  chain : ∀ e, fixed e = true → ∃ a, 2 ≤ (trials e a).card
  whole : ∀ e a, (trials e a).Nonempty → 2 ≤ (trials e a).card

namespace Network
variable (N : Network S L I)

def edge (e : L) : Finset X := {N.src e,N.dst e}

inductive Route : X → List L → X → Prop
  | one (e : L) : Route (N.src e) [e] (N.dst e)
  | more {e : L} {y z : X} {l : List L} :
      S.Near (N.dst e) y → Route y l z → Route (N.src e) (e::l) z

def Separate (l : List L) := l.Pairwise (fun e f => ∀ a, Disjoint (N.trials e a) (N.trials f a))

def used (l : List L) (a : Fin t) := l.toFinset.biUnion (fun e => N.trials e a)

lemma mem_used {a : Fin t} {i : I a} {l : List L} :
    i ∈ N.used l a ↔ ∃ e ∈ l, i ∈ N.trials e a := by
  simp [used]

structure Return (n : ℕ) (x : X) (l : List L) (y : X) : Prop where
  route : N.Route x l y
  bound : l.length ≤ n
  distinct : (l.map N.edge).Nodup
  sep : N.Separate l
  same : S.label x = S.label y

variable {N} {l : List L} {x y : X} {n : ℕ}

lemma Route.positive (r : N.Route x l y) : 0 < l.length := by cases r <;> simp

lemma Route.start (r : N.Route x l y) : ∃ e u, l = e::u ∧ x = N.src e := by
  cases r <;> exact ⟨_,_,rfl,rfl⟩

lemma Route.spaced (r : N.Route x l y) : Spaced (l.map N.fixed) := by
  induction r with
  | one => trivial
  | more turn tail ih =>
    obtain ⟨f,u,rfl,rfl⟩ := tail.start
    exact ⟨N.spacing _ f turn,ih⟩

lemma Return.not_single (r : N.Return n x l y) : l.map N.fixed ≠ [false] := by
  have e := r.same
  cases r.route with
  | one i =>
    exact fun a => N.variable_link i (List.cons.inj a).1 e
  | more _ tail =>
    obtain ⟨f,u,rfl,_⟩ := tail.start
    simp

theorem Return.has_fixed (r : N.Return n x l y) : ∃ e ∈ l, N.fixed e = true := by
  let s := l.map N.fixed
  have ll : 0 < s.length := by simpa [s] using r.route.positive
  have m := (trial_count s r.route.spaced ll r.not_single (le_refl (2*ordinary s))).1
  have ne : (s.filter id) ≠ [] := by
    intro eq
    simp [ordinary,eq] at m
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨mem,tr⟩ := List.mem_filter.mp hb
  obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
  exact ⟨e,he,eq.trans tr⟩

lemma Return.active (r : N.Return n x l y) : ∃ a, (N.used l a).Nonempty := by
  obtain ⟨e,he,f⟩ := r.has_fixed
  obtain ⟨a,le⟩ := N.chain e f
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (N.trials e a).card by omega)
  exact ⟨a,i,N.mem_used.mpr ⟨e,he,hi⟩⟩

end Network

end Lovasz.Ten.Returns
end

end PartTenNetwork

/- Lovasz.TenStages -/
section PartTenStages

/-! # Preserving previous exclusions when fixing successive perfect matchings -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {t : ℕ} {I V U : Fin t → Type} [∀ a, Fintype (I a)]
  [∀ a, Fintype (V a)] [∀ a, Fintype (U a)] {J : Type} [Fintype J]

/-- A global possible return is assigned to its last active batch.
The index J can list all possibilities for the future insertion. -/
structure Family (I : Fin t → Type) (J : Type) where
  uses : J → ∀ a, Finset (I a)
  last : J → Fin t
  active : ∀ j, (uses j (last j)).Nonempty
  later : ∀ j a, last j < a → uses j a = ∅

namespace Family
variable (F : Family I J)
  (B : ∀ a, Batch (I a) (V a) (U a))
  (H : ∀ a, I a → ℝ)

def Hit (j : J) (a : Fin t) := ∃ i ∈ F.uses j a, H a i = 0

def Done (n : ℕ) :=
  (∀ a : Fin t, a.val < n → (B a).Good (H a)) ∧
    ∀ j, (F.last j).val < n → ∃ a, a ≤ F.last j ∧ F.Hit H j a

def current (a : Fin t) : Finset (Finset (I a)) :=
  (univ.filter (fun j => F.last j = a ∧ ∀ b, b < a → ¬ F.Hit H j b)).image
    (fun j => F.uses j a)

omit [∀ a, Fintype (I a)] in
lemma nonempty (a : Fin t) (s) (hs : s ∈ F.current H a) : s.Nonempty := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  rw [← (mem_filter.mp hj).2.1]
  exact F.active j

/-- Only the order and step data for sets of live trials in the current
batch need to be exhibited. The assignments outside the prefix are ignored. -/
def Feasible :=
  ∀ a : Fin t, ∀ G, F.Done B G a.val → (B a).Ready (F.current G a)

variable {F B H}

lemma extend {a : Fin t} {L : I a → ℝ} (done : F.Done B H a.val)
    (good : (B a).Good L) (avoid : ∀ s ∈ F.current H a, ∃ i ∈ s, L i = 0) :
    F.Done B (Function.update H a L) (a.val+1) := by
  have keep (b : Fin t) (lt : b < a) :
      Function.update H a L b = H b := Function.update_of_ne (ne_of_lt lt) _ _
  have pass (j) (b) (lt : b < a) (hit : F.Hit H j b) :
      F.Hit (Function.update H a L) j b := by
    unfold Hit at hit ⊢
    rw [keep b lt]
    exact hit
  constructor
  · intro b hb
    rcases lt_or_eq_of_le (show b ≤ a from Nat.le_of_lt_succ hb) with lt | rfl
    · rw [keep b lt]
      exact done.1 b lt
    · rwa [Function.update_self]
  · intro j hj
    rcases lt_or_eq_of_le (show F.last j ≤ a from Nat.le_of_lt_succ hj) with lt | eq
    · obtain ⟨b,hb,hit⟩ := done.2 j lt
      exact ⟨b,hb,pass j b (hb.trans_lt lt) hit⟩
    rw [eq]
    by_cases early : ∃ b, b < a ∧ F.Hit H j b
    · obtain ⟨b,hb,hit⟩ := early
      exact ⟨b,hb.le,pass j b hb hit⟩
    push Not at early
    have mem : F.uses j a ∈ F.current H a :=
      mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,eq,early⟩,rfl⟩
    refine ⟨a,le_rfl,?_⟩
    unfold Hit
    rw [Function.update_self]
    exact avoid _ mem

theorem choose (ready : F.Feasible B) :
    ∃ G, (∀ a, (B a).Good (G a)) ∧ ∀ j, ∃ a, F.Hit G j a := by
  have step (n : ℕ) (small : n ≤ t) : ∃ G, F.Done B G n := by
    induction n with
    | zero => exact ⟨fun _ _ => 0,by simp [Done]⟩
    | succ n ih =>
      obtain ⟨G,old⟩ := ih (by omega)
      let a : Fin t := ⟨n,small⟩
      obtain ⟨L,good,avoid⟩ := (B a).choose_matching (ready a G old)
      exact ⟨_,extend (a := a) old good avoid⟩
  obtain ⟨G,done⟩ := step t le_rfl
  refine ⟨G,fun a => done.1 a a.isLt,fun j => ?_⟩
  obtain ⟨a,_,hit⟩ := done.2 j (F.last j).isLt
  exact ⟨a,hit⟩

end Family

end Lovasz.Ten.Returns
end

end PartTenStages

/- Lovasz.TenEvents -/
section PartTenEvents

/-! # All forbidden trial sets are a finite family, including all future insertions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Lovasz.Nine.Returns
open Lovasz.Ten.Phase
variable {t : ℕ} {I : Fin t → Type} {X C L : Type} {S : Phase.System X C}

namespace Network
variable (N : Network S L I) (n : ℕ)

/-- One event for each global trial set that has a witness. This is
finite without choosing representatives for all geometric paths. -/
def Event := {w : ∀ a, Finset (I a) // ∃ x l y, N.Return n x l y ∧ N.used l = w}

variable [∀ a, Fintype (I a)]

instance eventsFinite : Fintype (N.Event n) := by unfold Event; infer_instance

def active (j : N.Event n) := univ.filter (fun a => (j.val a).Nonempty)

omit [∀ a, Fintype (I a)] in
lemma exists_active (j : N.Event n) : (N.active n j).Nonempty := by
  obtain ⟨w,x,l,y,r,rfl⟩ := j
  obtain ⟨a,ha⟩ := r.active
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩

def family : Family I (N.Event n) where
  uses j := j.val
  last j := (N.active n j).max' (N.exists_active n j)
  active j := (mem_filter.mp (max'_mem _ (N.exists_active n j))).2
  later j a ha := by
    by_contra hs
    have m : a ∈ N.active n j := mem_filter.mpr ⟨mem_univ _,nonempty_iff_ne_empty.mpr hs⟩
    exact (not_le_of_gt ha) (le_max' _ _ m)

variable {N n} {l : List L} {x y : X} {G : ∀ a, I a → ℝ}

def Selected (N : Network S L I) (G : ∀ a, I a → ℝ) (e : L) :=
  ∀ a, ∀ i ∈ N.trials e a, G a i ≠ 0

def Safe (N : Network S L I) (n : ℕ) (G : ∀ a, I a → ℝ) :=
  ∀ j, ∃ a, (N.family n).Hit G j a

omit [∀ a, Fintype (I a)] in
lemma Safe.blocks (safe : N.Safe n G) (r : N.Return n x l y)
    (sel : ∀ e ∈ l, N.Selected G e) : False := by
  obtain ⟨a,i,hi,miss⟩ := safe ⟨N.used l,x,l,y,r,rfl⟩
  obtain ⟨e,he,hi⟩ := N.mem_used.mp hi
  exact sel e he a i hi miss

variable {V U : Fin t → Type} [∀ a, Fintype (V a)] [∀ a, Fintype (U a)]
  {B : ∀ a, Batch (I a) (V a) (U a)}

theorem select (ready : (N.family n).Feasible B) :
    ∃ G, (∀ a, (B a).Good (G a)) ∧ N.Safe n G := Family.choose ready

end Network

end Lovasz.Ten.Returns
end

end PartTenEvents

/- Lovasz.TenFixed -/
section PartTenFixed

/-! # Short returns using only the fixed part of a partially specified pairing -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n : ℕ} {x y z a b : X} {l r : List X}

namespace System

/-- Only links in the fixed part are tested before the variable pairing is known. -/
def Restricted (live : X → Prop) (n : ℕ) :=
  ∀ x (l : List X) y, S.Trip x l y → l.length ≤ n → (∀ a ∈ l, live a) →
    (l.map S.key).Nodup → S.label x ≠ S.label y

variable {live : X → Prop}

lemma prefix_on (exclude : S.Restricted live n) (p : S.Trip x l y) (small : l.length ≤ n) (ok : ∀ a ∈ l, live a)
    (distinct : (l.map S.key).Nodup) (mem : b ∈ l) :
    S.label x ≠ S.label (S.link b) := by
  obtain ⟨r,e,sub⟩ := S.initial p mem
  exact exclude _ _ _ e (sub.length_le.trans small) (fun _ m => ok _ (sub.subset m)) (distinct.sublist (sub.map _))


lemma simple_on (exclude : S.Restricted live n) (p : S.Trip x l y) (small : l.length ≤ n) (ok : ∀ a ∈ l, live a) :
    (l.map S.key).Nodup := by
  induction p with
  | one => simp
  | @more x u v l t tail ih =>
    have le : l.length ≤ n := by simp at small; omega
    have act (a) (ha : a ∈ l) := ok a (List.mem_cons_of_mem _ ha)
    have ds := ih le act
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ds⟩
    intro m
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp m
    have who : b = x ∨ b = S.link x := by
      have z : b ∈ S.key x := by rw [← eq]; simp [key]
      simpa [key] using z
    have e := S.near_label t
    rcases who with rfl|rfl
    · exact S.prefix_on exclude tail le act ds hb e.symm
    · rcases S.ports tail hb with same|⟨a,ha,earlier⟩
      · exact t.1 same
      · exact S.prefix_on exclude tail le act ds ha (e.symm.trans earlier.symm)

theorem no_short_on (exclude : S.Restricted live n) (p : S.Trip x l y) (small : l.length ≤ n) (ok : ∀ a ∈ l, live a) :
    S.label x ≠ S.label y :=
  exclude x l y p small ok (S.simple_on exclude p small ok)


lemma reverse_on (stay : ∀ x, live x → live (S.link x))
    (p : S.Trip x l y) (ok : ∀ a ∈ l, live a) :
    ∃ r, S.Trip y r x ∧ r.length = l.length ∧ ∀ a ∈ r, live a := by
  have one (x) : S.Trip (S.link x) [S.link x] x := by
    simpa only [S.back _] using Trip.one (S := S) (S.link x)
  induction p with
  | one x =>
    refine ⟨_,one x,rfl,?_⟩
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact stay x (ok _ List.mem_cons_self)
  | @more x u v l t _ ih =>
    obtain ⟨r,k,e,o⟩ := ih fun a m => ok a (List.mem_cons_of_mem _ m)
    refine ⟨_,S.join k (S.near_symm t) (one x),by simp [e],?_⟩
    intro a ha
    rcases List.mem_append.mp ha with hi|hi
    · exact o _ hi
    rw [List.mem_singleton.mp hi]
    exact stay x (ok _ List.mem_cons_self)

end System

end Lovasz.Ten.Phase
end

end PartTenFixed

/- Lovasz.TenLiftRoutes -/
section PartTenLiftRoutes

/-! # Transferring one family of exclusions to ordinary links and every completion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Lovasz.Nine.Returns
open Lovasz.Ten.Phase
variable {t : ℕ} {I : Fin t → Type} {X C L : Type} {S : Phase.System X C}

namespace Network
variable {N : Network S L I} {G : ∀ a, I a → ℝ} {T : Phase.System X C}
  {live : X → Prop} {n m : ℕ} {x y : X} {l : List X}

/-- A realization is local data for single links and pairs of links.
It imposes no hypotheses on short walks or on the decision trees. -/
structure Realization (N : Network S L I) (G : ∀ a, I a → ℝ)
    (T : Phase.System X C) (live : X → Prop) where
  turns : ∀ b x, T.turn b x = S.turn b x
  labels : ∀ x, T.label x = S.label x
  pick : X → L
  start : ∀ x, live x → N.src (pick x) = x
  finish : ∀ x, live x → N.dst (pick x) = T.link x
  selected : ∀ x, live x → N.Selected G (pick x)
  apart : ∀ x y, live x → live y → T.key x ≠ T.key y →
    ∀ a, Disjoint (N.trials (pick x) a) (N.trials (pick y) a)

namespace Realization
variable (R : N.Realization G T live)

lemma lift (trip : T.Trip x l y) (all : ∀ u ∈ l, live u) :
    N.Route x (l.map R.pick) y := by
  induction trip with
  | one x =>
    have act := all x List.mem_cons_self
    simpa only [List.map_cons,List.map_nil,R.start x act,R.finish x act] using
      Route.one (N := N) (R.pick x)
  | @more x y z l near _ ih =>
    have act := all x List.mem_cons_self
    have turn : S.Near (N.dst (R.pick x)) y := by
      rw [R.finish x act]
      simpa only [Phase.System.Near,R.turns] using near
    have e := Route.more turn (ih fun _ hu => all _ (List.mem_cons_of_mem _ hu))
    rw [R.start x act] at e
    exact e

lemma keys (all : ∀ u ∈ l, live u) :
    (l.map R.pick).map N.edge = l.map T.key := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u hu
  simp only [Function.comp_apply,edge,Phase.System.key,R.start u (all u hu),R.finish u (all u hu)]

lemma separate (all : ∀ u ∈ l, live u) (distinct : (l.map T.key).Nodup) :
    N.Separate (l.map R.pick) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons u l ih =>
    rw [List.map_cons,List.nodup_cons] at distinct
    have rest (v) (hv : v ∈ l) := all v (List.mem_cons_of_mem _ hv)
    refine List.pairwise_cons.mpr ⟨?_,ih rest distinct.2⟩
    intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    exact R.apart u v (all u List.mem_cons_self) (rest _ hv)
      (fun eq => distinct.1 (List.mem_map.mpr ⟨v,hv,eq.symm⟩))

include R in
theorem restricted (safe : N.Safe n G) (small : m ≤ n) : T.Restricted live m := by
  intro x l y trip len all distinct eq
  have r : N.Return n x (l.map R.pick) y :=
    ⟨R.lift trip all,by simpa using len.trans small,by rw [R.keys all]; exact distinct,
      R.separate all distinct,by rw [← R.labels,← R.labels,eq]⟩
  refine safe.blocks r ?_
  intro e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
  exact R.selected _ (all u hu)

theorem exclude (R : N.Realization G T (fun _ => True)) (safe : N.Safe n G) :
    T.NoReturns n := by
  intro x l y trip len distinct
  exact R.restricted safe le_rfl _ _ _ trip len (fun _ _ => trivial) distinct

end Realization
end Network

end Lovasz.Ten.Returns
end

end PartTenLiftRoutes

/- Lovasz.VistaPassageNet -/
section PartVistaPassageNet

/-! # All possible links and variable completions form one return network -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m)

/-- Static labels and turns for the return network. The actual link
involution and marks are supplied by each realization. -/
def guide : Phase.System ↥P.positions P.Code where
  label := P.turns.label
  link := id
  back _ := rfl
  turn := P.turns.turn
  undo := P.turns.undo
  stay := P.turns.stay
  mark _ := False
  same _ := Iff.rfl

/-- A potential directed link. Members may come from different
matchings and variable completions. Only the trials on this component
are read, independently of the other components in its realization. -/
structure Passage (P : Pipeline J p s L a) where
  choices : P.Choices
  deleted : Finset V
  filling : P.Filled deleted
  src : ↥P.positions

def network : Returns.Network P.guide P.Passage (P.Test rank) where
  src e := e.src
  dst e := e.choices.mate e.filling e.src
  fixed e := decide (¬P.variableEnd e.src)
  trials e z := e.choices.requests rank e.src z
  variable_link := by
    intro e h
    exact e.choices.variable_distinct e.filling (by simpa using h)
  spacing := by
    intro e f near
    by_cases a : P.variableEnd e.src
    · have b := (e.choices.variable_iff e.filling).mpr a
      exact Or.inr (decide_eq_true (P.spacing b near.1 near.2))
    exact Or.inl (decide_eq_true a)
  chain e h := e.choices.active rank (of_decide_eq_true h)
  whole e z h := e.choices.entire rank z h

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaPassageNet

/- Lovasz.VistaRealization -/
section PartVistaRealization

/-! # Realization of every phase system by the same network -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable {m : ℕ} (rank : Option (Row d) → Fin m)

def realize {Q : Finset V} (B₀ : Cuts Γ (C.graph H) Q) :
    (P.network rank).Realization (C.present rank) (C.phase H B₀) (fun _ => True) where
  turns _ _ := rfl
  labels _ := rfl
  pick u := ⟨C,Z₀,H,u⟩
  start _ _ := rfl
  finish _ _ := rfl
  selected _ _ z _ h := ((C.reads rank z).mp h).2.1
  apart _ _ _ _ ne z := C.disjoint_requests H rank z B₀ ne

theorem safe_of_network (h : (P.network rank).Safe (32*k) (C.present rank)) :
    C.Safe k := by
  intro Z H Q B₀
  exact (C.realize H rank B₀).exclude h

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaRealization

/- Lovasz.TenCounts -/
section PartTenCounts

/-! # The trial count in both regimes of the short-return argument -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Lovasz.Nine.Returns
open Lovasz.Ten.Phase
variable {t : ℕ} {I : Fin t → Type} {X C L : Type} {S : Phase.System X C}

namespace Network
variable {N : Network S L I} {l : List L} {x y : X} {n : ℕ} {a : Fin t} {e : L}

lemma two_of_active (h : (N.used l a).Nonempty) : 2 ≤ (N.used l a).card := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨e,he,mem⟩ := N.mem_used.mp hi
  exact (N.whole e a ⟨_,mem⟩).trans (card_le_card fun j hj => N.mem_used.mpr ⟨_,he,hj⟩)

lemma Separate.count (h : N.Separate (e::l)) (a : Fin t) :
    (N.used (e::l) a).card = (N.trials e a).card + (N.used l a).card := by
  have d : Disjoint (N.trials e a) (N.used l a) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨f,hf,mem⟩ := N.mem_used.mp hj
    exact disjoint_left.mp ((List.pairwise_cons.mp h).1 f hf a) hi mem
  rw [← card_union_of_disjoint d]
  congr 1
  ext i
  simp [mem_used]

lemma Separate.upper (h : N.Separate l) (a : Fin t) (few : ∀ e ∈ l, (N.trials e a).card ≤ 2) :
    (N.used l a).card ≤ 2*l.length := by
  induction l with
  | nil => simp [used]
  | cons e l ih =>
    have le := ih (List.pairwise_cons.mp h).2 (fun f hf => few f (List.mem_cons_of_mem _ hf))
    have two := few e List.mem_cons_self
    rw [h.count a,List.length_cons]
    omega

lemma Separate.lower (h : N.Separate l) (a : Fin t)
    (all : ∀ e ∈ l, N.fixed e = true → 2 ≤ (N.trials e a).card) :
    2*ordinary (l.map N.fixed) ≤ (N.used l a).card := by
  induction l with
  | nil => simp [ordinary]
  | cons e l ih =>
    have le := ih (List.pairwise_cons.mp h).2 (fun f hf => all f (List.mem_cons_of_mem _ hf))
    have two := all e List.mem_cons_self
    rw [h.count a]
    cases he : N.fixed e <;> simp [ordinary,he] at le two ⊢ <;> omega

lemma Return.one (r : N.Return n x l y) (a : Fin t)
    (active : (N.used l a).Nonempty) (few : ∀ e ∈ l, (N.trials e a).card ≤ 2) :
    2 ≤ (N.used l a).card ∧ (N.used l a).card ≤ 2*l.length ∧
      l.length+(N.used l a).card ≤ 3*n := by
  have u := r.sep.upper a few
  have b := r.bound
  exact ⟨two_of_active active,u,by omega⟩

lemma Return.all (r : N.Return n x l y) (a : Fin t)
    (all : ∀ e ∈ l, N.fixed e = true → 2 ≤ (N.trials e a).card) :
    2 ≤ (N.used l a).card ∧ l.length ≤ (N.used l a).card+1 := by
  simpa only [List.length_map] using trial_count _ r.route.spaced
    (by simpa using r.route.positive) r.not_single (r.sep.lower a all)

end Network

end Lovasz.Ten.Returns
end

end PartTenCounts

/- Lovasz.VistaStageCounts -/
section PartVistaStageCounts

/-! # Counting current trials in the two sampling regimes -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)

lemma trial_limit (one : Function.Injective rank) (l : List P.Passage) :
    ((P.network rank).used l z).card ≤ 4*l.length := by
  induction l with
  | nil => simp [Returns.Network.used]
  | cons e l ih =>
    have each : ((P.network rank).trials e z).card ≤ 4 :=
      e.choices.four e.filling rank z one e.src
    have eq : (P.network rank).used (e :: l) z =
        (P.network rank).trials e z ∪ (P.network rank).used l z := by
      ext i
      simp [Returns.Network.mem_used]
    rw [eq,List.length_cons]
    exact (card_union_le _ _).trans (by omega)

theorem many_trials (all : ∀ b : Fin m, b = z) {x y : ↥P.positions} {l : List P.Passage}
    (r : (P.network rank).Return n x l y) :
    2 ≤ ((P.network rank).used l z).card ∧
      l.length ≤ ((P.network rank).used l z).card+1 := by
  apply r.all
  intro e _ fix
  obtain ⟨b,h⟩ := (P.network rank).chain e fix
  rwa [all b] at h

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaStageCounts

/- Lovasz.VistaPick -/
section PartVistaPick

/-! # Choosing one oriented cut edge per ordinary link -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}

/-- The chosen edge lies in a first matching of a chain. Its negative
endpoint is indexed by true, because it will get a positive root. -/
structure Pick (i : C.Link H) where
  c : Option (Row d)
  point : Bool → V
  physical : (C.first c).edges.Adj (point false) (point true)
  pos : point false ∈ p.A
  neg : point true ∉ p.A
  incident : ∀ u, C.name H u = some i → ∀ b, C.bare.Reachable u.val (point b)

lemma incident_of (i : C.Link H) (e : C.name H u = some i)
    (f : C.name H v = some i) : C.bare.Reachable v.val u.val := by
  rcases C.unique H u v i e f with rfl|rfl
  · exact .rfl
  exact (C.stable H ((C.named H i).mp e).1).symm

def pick (i : C.Link H) : C.Pick H i := by
  apply Classical.choice
  obtain ⟨u,e⟩ := C.full H i
  obtain ⟨c,x,y,_,_,edge,path⟩ := C.first_edge ((C.named H i).mp e).1
  have g := (C.first c).across.sub edge
  have a : C.bare.Adj x y := Or.inr ⟨c,Or.inl edge⟩
  have h (v) (f : C.name H v = some i) := (C.incident_of H i e f).trans path
  by_cases m : x ∈ p.A
  · refine ⟨⟨c,(fun b => if b then y else x),edge,m,(p.table.side x y g).mp m,?_⟩⟩
    intro v f b
    cases b
    · exact h v f
    exact (h v f).trans a.reachable
  refine ⟨⟨c,(fun b => if b then x else y),edge.symm,(p.table.side y x g.symm).mpr m,m,?_⟩⟩
  intro v f b
  cases b
  · exact (h v f).trans a.reachable
  exact h v f

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaPick

/- Lovasz.VistaPoints -/
section PartVistaPoints

/-! # The two endpoints of every chosen edge are all distinct -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}

def point (i : C.Link H) (b : Bool) := (C.pick H i).point b

lemma link_edge (i : C.Link H) : C.chains.Adj (C.point H i false) (C.point H i true) :=
  ⟨(C.pick H i).c,Or.inl (C.pick H i).physical⟩

lemma within (i : C.Link H) (b : Bool) : C.point H i b ∈ L.chainSpace p s := by
  have h := C.chain_profile.both (C.link_edge H i)
  cases b
  · exact h.1
  exact h.2

lemma polarity (i : C.Link H) (b : Bool) : C.point H i b ∈ p.A ↔ b = false := by
  cases b
  · simp [point,(C.pick H i).pos]
  simp [point,(C.pick H i).neg]

lemma point_inj : Function.Injective (fun z : C.Link H × Bool => C.point H z.1 z.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  change C.point H i b = C.point H j c at eq
  obtain ⟨u,e⟩ := C.full H i
  obtain ⟨v,f⟩ := C.full H j
  have a := (C.pick H i).incident u e b
  change C.bare.Reachable u.val (C.point H i b) at a
  rw [eq] at a
  have same := C.same_name H (a.trans ((C.pick H j).incident v f c).symm)
  rw [e,f] at same
  have ij := Option.some.inj same
  subst j
  have ne := (C.link_edge H i).ne
  cases b <;> cases c
  · rfl
  · exact (ne eq).elim
  · exact (ne eq.symm).elim
  rfl

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaPoints

/- Lovasz.VistaOffers -/
section PartVistaOffers

/-! # Matching every ordinary class pair to the root pool -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Chains
open TableOfBands

/-- Each ordinary class pair is matched to the same pair in the
ordinary pool. A different proposal is used for each class pair. -/
abbrev Class (L : Design D) := ↥(L.labels.gather univ)

structure Offers (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts))
    (L : Design D) (a : ℕ) where
  proposal : ∀ i : L.Class, Proposal Γ R (signs p.A) (strip p j s {i.val})
    (D.half p s false) a d (scale d) (ambient d) p.unitWidth
  choice : ∀ i, (proposal i).Choice

lemma in_class (m : x ∈ L.chainSpace p s) :
    ∃ i : L.Class, x ∈ strip p j s {i.val} := by
  obtain ⟨c,_,h⟩ := mem_biUnion.mp m
  obtain ⟨u,a,_⟩ := L.owner_of h
  obtain ⟨i,k,e⟩ := strip_iff.mp a
  have inc : i ∈ L.labels.gather univ := mem_biUnion.mpr ⟨u,mem_univ _,k⟩
  exact ⟨⟨i,inc⟩,strip_iff.mpr ⟨i,mem_singleton_self _,e⟩⟩

include pkg cnt prep in
theorem offers (L : Design D) : Nonempty (Offers p s L a) := by
  have h (i : L.Class) : Band p j s (strip p j s {i.val}) p.unitWidth := by
    have out : j ∉ ({i.val} : Finset (Fin q)) := fun m =>
      L.labels.ordinary _ ((mem_singleton.mp m).symm ▸ i.property)
    simpa using strip_band pkg cnt (singleton_nonempty _) out
  have pool : Band p j s (D.half p s false) p.unitWidth := by
    simpa only [TableOfBands.half,number,Nat.cast_one,one_mul] using
      TableOfBands.width pkg cnt D (.inl false)
  have d (i : L.Class) : Disjoint (strip p j s {i.val}) (D.half p s false) := by
    apply strip_disjoint
    refine disjoint_left.mpr fun x m b => mem_compl.mp (L.outside i.property) ?_
    rw [mem_singleton.mp m] at b
    exact mem_biUnion.mpr ⟨_,mem_univ _,b⟩
  let F := fun i => Chains.prepare pkg prep (h i) pool (d i)
  exact ⟨⟨F,fun i => Classical.choice (F i).choose⟩⟩

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaOffers

/- Lovasz.VistaCandidate -/
section PartVistaCandidate

/-! # Candidate root paths and uniqueness inside one class -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable (O : Offers p s L a)

def parcel (i : C.Link H) (b : Bool) : L.Class := (in_class (C.within H i b)).choose

lemma parcel_mem (i : C.Link H) (b : Bool) :
    C.point H i b ∈ strip p j s {(C.parcel H i b).val} :=
  (in_class (C.within H i b)).choose_spec

def root (i : C.Link H) (b : Bool) :=
  ((O.choice (C.parcel H i b)).across.next (C.parcel_mem H i b)).choose

lemma ordinary_root (i : C.Link H) (b : Bool) : C.root H O i b ∈ D.half p s false :=
  ((O.choice (C.parcel H i b)).across.next (C.parcel_mem H i b)).choose_spec.1

lemma offered (i : C.Link H) (b : Bool) :
    (O.choice (C.parcel H i b)).edges.Adj (C.root H O i b) (C.point H i b) := by
  apply Adj.symm
  have e := ((O.choice (C.parcel H i b)).across.next (C.parcel_mem H i b)).choose_spec.2
  change C.root H O i b ∈ (O.choice _).edges.neighborSet _
  rw [e]
  exact Set.mem_singleton _

lemma attach (i : C.Link H) (b : Bool) : Γ.Adj (C.root H O i b) (C.point H i b) :=
  (O.choice _).across.sub (C.offered H O i b)

lemma shore (i : C.Link H) (b : Bool) : C.root H O i b ∈ p.A ↔ b = true := by
  rw [p.table.side _ _ (C.attach H O i b),C.polarity]
  cases b <;> simp

lemma by_class {i k : C.Link H} {b c : Bool}
    (same : C.parcel H i b = C.parcel H k c)
    (eq : C.root H O i b = C.root H O k c) : i = k ∧ b = c := by
  have e := C.offered H O i b
  rw [same,eq] at e
  have a := C.offered H O k c
  obtain ⟨y,_,hy⟩ := (O.choice (C.parcel H k c)).across.symm.next (C.ordinary_root H O k c)
  have h (x) (f : (O.choice (C.parcel H k c)).edges.Adj (C.root H O k c) x) : x = y :=
    Set.mem_singleton_iff.mp (hy ▸ (show x ∈ (O.choice _).edges.neighborSet _ from f))
  have id : (i,b) = (k,c) := C.point_inj H ((h _ e).trans (h _ a).symm)
  exact Prod.mk.inj id

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaCandidate

/- Lovasz.CutMultiplicity -/
section PartCutMultiplicity

/-! # Root multiplicity and size of a pool block bound the number of conflicts -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Six.Cuts

open Real Lovasz.Selection Lovasz.Simplified
variable {I X : Type} [Fintype I] [Fintype X] {q L h : ℕ}

def touches (root : I → Bool → X) (x : X) :=
  univ.filter fun i => ∃ s, root i s = x

def members (ordinary : Set X) (block : X → ℕ) (b : ℕ) := univ.filter fun x => x ∈ ordinary ∧ block x = b

theorem links_bound (root : I → Bool → X) (block : X → ℕ)
    (ordinary : Set X) (inside : ∀ i s, root i s ∈ ordinary)
    (uses : ∀ x, (touches root x).card ≤ q) (size : ∀ b, (members ordinary block b).card ≤ L)
    (b : ℕ) : (links (fun i s => block (root i s)) b).card ≤ q*L := by
  have sub : links (fun i s => block (root i s)) b ⊆
      (members ordinary block b).biUnion (touches root) := by
    intro i hi
    obtain ⟨s,hs⟩ := (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨root i s,mem_filter.mpr ⟨mem_univ _,inside i s,hs⟩,
      mem_filter.mpr ⟨mem_univ _,s,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have total := sum_le_sum (s := members ordinary block b) (f := fun x => (touches root x).card)
    (g := fun _ => q) (fun x _ => uses x)
  rw [sum_const,smul_eq_mul,mul_comm] at total
  exact total.trans (Nat.mul_le_mul_left q (size b))

end Lovasz.Six.Cuts
end

end PartCutMultiplicity

/- Lovasz.VistaCapacity -/
section PartVistaCapacity

/-! # Counting root requests and locations in a switch part -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable (O : Offers p s L a)
open TableOfBands Lovasz.Six.Cuts Lovasz.Seven.Marks
variable (A₀ : Assignment J p j s D a)

lemma touches_bound (x : V) : (touches (C.root H O) x).card ≤ q := by
  let B := touches (C.root H O) x
  have flag (i : ↥B) : ∃ b, C.root H O i.val b = x := (mem_filter.mp i.property).2
  choose b hit using flag
  let f : ↥B → Fin q := fun i => (C.parcel H i.val (b i)).val
  have inj : Function.Injective f := fun i j h => Subtype.ext
    (C.by_class H O (Subtype.ext h) ((hit i).trans (hit j).symm)).1
  have m := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_fin] at m
  exact m

def code (x : V) : ℕ := (Fintype.equivFin (Option A₀.P.Index) (A₀.part x)).val

lemma code_iff (x y : V) : code A₀ x = code A₀ y ↔ A₀.part x = A₀.part y :=
  ⟨fun h => (Fintype.equivFin _).injective (Fin.ext h),fun h => by simp [code,h]⟩

lemma class_size (b : ℕ) :
    (members (D.half p s false : Set V) (code A₀) b).card ≤ Six.maxOrder a := by
  let B := members (D.half p s false : Set V) (code A₀) b
  by_cases ne : B.Nonempty
  · obtain ⟨x,m⟩ := ne
    simp only [B,members,mem_filter,mem_univ,true_and] at m
    obtain ⟨hx,e⟩ := m
    have sub : B ⊆ A₀.collisionSet x := by
      intro y k
      simp only [B,members,mem_filter,mem_univ,true_and] at k
      obtain ⟨hy,f⟩ := k
      exact mem_filter.mpr ⟨D.pool_of_half hy,(code_iff A₀ _ _).mp (f.trans e.symm)⟩
    exact (card_le_card sub).trans (A₀.collision_bound (D.pool_of_half hx))
  exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)).le.trans (Nat.zero_le _)

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaCapacity

/- Lovasz.VistaConflicts -/
section PartVistaConflicts

/-! # The conflict bound for the physical candidates -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable (O : Offers p s L a)
open TableOfBands Lovasz.Six.Cuts Lovasz.Seven.Marks
variable (A₀ : Assignment J p j s D a)

def block (i : C.Link H) (b : Bool) := code A₀ (C.root H O i b)

lemma distinct (i : C.Link H) : C.block H O A₀ i false ≠ C.block H O A₀ i true := by
  intro e
  have eq := (code_iff A₀ _ _).mp e
  have same := (A₀.agree (C.ordinary_root H O i false) (C.ordinary_root H O i true) eq).2
  simp [C.shore] at same

lemma near_le {I : Type} [Fintype I] (f : I → Bool → ℕ) {n : ℕ}
    (bound : ∀ b, (links f b).card ≤ n) (i : I) : (near f i).card ≤ 2 * n := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (bound _) (bound _))

lemma conflict_bound (i : C.Link H) :
    (near (C.block H O A₀) i).card ≤ 2*(q*Six.maxOrder a) := by
  have bound (b) := links_bound (C.root H O) (code A₀) (D.half p s false : Set V)
    (C.ordinary_root H O) (C.touches_bound H O) (class_size A₀) b
  exact near_le (C.block H O A₀) bound i

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaConflicts

/- Lovasz.VistaRootPairs -/
section PartVistaRootPairs

/-! # Matching the retained roots and indexing them without repetitions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

/-- Roots of the selected links, indexed before taking their image. -/
structure RootPairs (A : Finset V) (I : Type) where
  r : I → Bool → V
  inj : Function.Injective (fun z : I × Bool => r z.1 z.2)
  side : ∀ i b, r i b ∈ A ↔ b = true

namespace RootPairs
variable [Fintype I] (E : RootPairs A I)

def loc (z : I × Bool) := E.r z.1 z.2
def roots := univ.image E.loc

lemma mem (x : V) : x ∈ E.roots ↔ ∃ i b, E.r i b = x := by
  simp [roots,loc]

def matched : Access.MatchedRoots A E.roots where
  Index := I
  fin := inferInstance
  left i := E.r i true
  right i := E.r i false
  l_one := fun i j e => congrArg Prod.fst (@E.inj (i,true) (j,true) e)
  r_one := fun i j e => congrArg Prod.fst (@E.inj (i,false) (j,false) e)
  pos i := (E.side i true).mpr rfl
  neg i := fun m => Bool.false_ne_true ((E.side i false).mp m)
  all x := by
    rw [E.mem]
    constructor
    · rintro ⟨i,b,e⟩
      cases b
      · exact Or.inr ⟨i,e⟩
      exact Or.inl ⟨i,e⟩
    rintro (⟨i,e⟩|⟨i,e⟩)
    · exact ⟨i,true,e⟩
    exact ⟨i,false,e⟩

def index : (I × Bool) ≃ ↥E.roots :=
  Equiv.ofBijective (fun z => ⟨E.loc z,mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ h => E.inj (congrArg Subtype.val h),by
      intro i
      obtain ⟨z,_,e⟩ := mem_image.mp i.property
      exact ⟨z,Subtype.ext e⟩⟩

lemma val_index (z : I × Bool) : (E.index z).val = E.loc z := rfl

end RootPairs

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaRootPairs

/- Lovasz.VistaPairCuts -/
section PartVistaPairCuts

/-! # Turning a family of root pairs into simultaneous cuts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

namespace RootPairs
variable [Fintype I] (E : RootPairs A I)
  (point : I → Bool → V)
  (one : Function.Injective (fun z : I × Bool => point z.1 z.2))
  (old : ∀ i, G.Adj (point i false) (point i true))
  (attach : ∀ i b, Γ.Adj (E.r i b) (point i b))

def swap (z : ↥E.roots) := E.index ((E.index.symm z).1,!(E.index.symm z).2)

lemma swap_index (i : I) (b : Bool) : E.swap (E.index (i,b)) = E.index (i,!b) := by
  simp only [swap,Equiv.symm_apply_apply]

def cuts (one : Function.Injective (fun z : I × Bool => point z.1 z.2))
    (old : ∀ i, G.Adj (point i false) (point i true))
    (attach : ∀ i b, Γ.Adj (E.r i b) (point i b)) : Cuts Γ G E.roots where
  point z := point (E.index.symm z).1 (E.index.symm z).2
  unique := fun _ _ h => E.index.symm.injective (one h)
  swap := E.swap
  undo := by
    intro z
    obtain ⟨⟨i,b⟩,rfl⟩ := E.index.surjective z
    rw [swap_index,swap_index,Bool.not_not]
  edge := by
    intro z
    obtain ⟨⟨i,b⟩,rfl⟩ := E.index.surjective z
    simp only [swap_index,Equiv.symm_apply_apply]
    cases b
    · exact old i
    exact (old i).symm
  attach := by
    intro z
    obtain ⟨⟨i,b⟩,rfl⟩ := E.index.surjective z
    rw [Equiv.symm_apply_apply]
    exact attach i b

lemma marked (i : I) (e : G.Reachable x (point i false)) :
    (E.cuts point one old attach).marked x := by
  refine ⟨E.index (i,false),?_⟩
  simpa only [cuts,Equiv.symm_apply_apply] using e

end RootPairs

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaPairCuts

/- Lovasz.VistaIsolated -/
section PartVistaIsolated

/-! # Isolated flags yield eligible ordinary roots -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable (O : Offers p s L a)
open TableOfBands Lovasz.Six.Cuts Lovasz.Seven.Marks
variable (A₀ : Assignment J p j s D a)
variable (M : Set (C.Link H))

/-- A surviving set has no repeated switch part, even within one
candidate. All later constructions use the same set M. -/
def Isolated : Prop :=
  Function.Injective (fun v : M × Bool => C.block H O A₀ v.1.val v.2)

def pairs (sep : C.Isolated H O A₀ M) : RootPairs p.A M where
  r i b := C.root H O i.val b
  inj := by
    intro z w e
    exact sep (congrArg (code A₀) e)
  side i b := C.shore H O i.val b

variable (sep : C.Isolated H O A₀ M)

lemma eligible {I : Type} [Fintype I] (E : RootPairs p.A I)
    (inside : ∀ i b, E.r i b ∈ D.half p s false)
    (inj : Function.Injective (fun z => code A₀ (E.loc z))) : A₀.Eligible E.roots := by
  refine ⟨?_,E.matched.even,?_⟩
  · intro x hx
    obtain ⟨i,b,rfl⟩ := (E.mem x).mp hx
    exact inside i b
  intro x hx y hy e
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have h : i = j := inj ((code_iff A₀ _ _).mpr e)
  exact congrArg E.loc h

lemma allowed : A₀.Eligible (C.pairs H O A₀ M sep).roots :=
  eligible A₀ (C.pairs H O A₀ M sep) (fun i b => C.ordinary_root H O i.val b) sep

def cutPoint (i : M) (b : Bool) := C.point H i.val b

lemma cut_inj :
    Function.Injective (fun z : M × Bool => C.cutPoint H M z.1 z.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ e
  have same : (i.val,b) = (j.val,c) := C.point_inj H e
  obtain ⟨a,t⟩ := Prod.mk.inj same
  exact Prod.ext (Subtype.ext a) t

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaIsolated

/- Lovasz.VistaBeyond -/
section PartVistaBeyond

/-! # Crossing away from row zero through the left and right panels -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)

/-- Reach some position in a nonzero row along the fixed graph. -/
def Beyond (x : V) :=
  ∃ u : ↥P.positions, P.level u ≠ 0 ∧ C.bare.Reachable x u.val

lemma prolong (e : C.bare.Reachable x y) (r : C.Beyond y) : C.Beyond x := by
  obtain ⟨u,h,f⟩ := r
  exact ⟨u,h,e.trans f⟩

lemma ends_away (b : Bool) (m : x ∈ L.ordinaryEnd p s b) : C.Beyond x := by
  obtain ⟨k,h⟩ := (L.ordinaryEnd_iff b).mp m
  have w : x ∈ L.ends p s k.succ := by
    cases b
    · exact mem_union_left _ h
    exact mem_union_right _ h
  let i : ↥(L.ends p s k.succ) := ⟨x,w⟩
  refine ⟨P.destination _ i,?_,(P.path_to _ i).mono le_sup_left⟩
  rw [P.level_eq _ k.succ (P.destination_row _ i)]
  exact Fin.succ_ne_zero _

lemma over_left (m : x ∈ L.cell p s (matching 0 false)) : C.Beyond x := by
  have left : x ∈ L.target p s (some 0) := m
  obtain ⟨y,h,e⟩ := advance (C.last (some 0)).across.symm
    (C.first (some 0)).across.symm (mem_union_left _ left)
  have sub : (C.last (some 0)).edges ⊔ (C.first (some 0)).edges ≤ C.chains := by
    rw [sup_comm]
    exact fun _ _ a => ⟨some 0,a⟩
  exact C.prolong (e.mono (sub.trans le_sup_right)) (C.ends_away false h)

lemma crossing {c : Option (Row d)}
    (done : ∀ y ∈ L.target p s c, C.Beyond y)
    (m : x ∈ L.source p s c) : C.Beyond x := by
  obtain ⟨y,h,e⟩ := C.forward (i := c) (mem_union_left _ m)
  exact C.prolong (e.mono le_sup_right) (done y h)

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaBeyond

/- Lovasz.VistaLeave -/
section PartVistaLeave

/-! # Ordinary links cannot have two designated ends -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}

lemma towards_right (i : Row d) (ne : i ≠ 0)
    (more : ∀ y ∈ L.cell p s (matching i true), C.Beyond y) :
    ∀ x ∈ L.cell p s (matching i false), C.Beyond x := by
  intro x h
  obtain ⟨y,k,r⟩ := Mesh.Row.from_left _ _ (P.row_fits i) h
  have sub : P.rowInsert i ≤ C.bare := fun _ _ e => Or.inl ⟨i,Or.inr e⟩
  apply C.prolong (r.mono sub)
  rcases mem_union.mp k with l|l
  · exact more _ l
  exact ⟨⟨y,P.position i l⟩,by rw [P.level_eq _ i l]; exact ne,.rfl⟩

lemma over_right (i : Row d) : ∀ x ∈ L.cell p s (matching i true), C.Beyond x := by
  induction i using Fin.reverseInduction with
  | last =>
    intro x h
    exact C.crossing (c := none) (fun _ m => C.ends_away true m) h
  | cast k ih =>
    intro x h
    have src : x ∈ L.source p s (some k.succ) := by rw [L.after]; exact h
    exact C.crossing (c := some k.succ) (C.towards_right k.succ (Fin.succ_ne_zero _) ih) src

lemma depart (m : P.level u = 0) (ok : ¬P.variableEnd u) : C.Beyond u.val := by
  have a := P.at_level u
  rw [m] at a
  obtain ⟨y,b,e⟩ := P.port u a
  have r := e.mono (show P.rowGraph ≤ C.bare from le_sup_left)
  rcases mem_union.mp b with g|g
  · exact (ok (C.exposed ⟨y,g⟩ r)).elim
  exact C.prolong r ((mem_union.mp g).elim C.over_left (C.over_right 0 y))

lemma leaves (m : P.level u = 0) (ok : ¬P.variableEnd u) : P.level (C.mate H u) ≠ 0 := by
  obtain ⟨v,n,path⟩ := C.depart m ok
  have ne : u ≠ v := fun e => n (e ▸ m)
  rw [C.endpoints H ne path]
  exact n

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaLeave

/- Lovasz.CutReverse -/
section PartCutReverse

/-! # Reversing ordinary walks bounds the frequency of a last link -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Six.Cuts

open Real Lovasz.Selection Lovasz.Simplified
variable {X I : Type} {h : ℕ}

/-- The position after traversing an ordinary link is one of its two ends.
From this position a step can be reversed in at most two ways. -/
structure Steps (X I : Type) where
  choices : X → Finset I
  next : X → I → X
  ends : I → Finset X
  back : X → Finset X
  two : ∀ i, (ends i).card ≤ 2
  prev : ∀ x, (back x).card ≤ 2
  reverse : ∀ x i, i ∈ choices x → next x i ∈ ends i ∧ x ∈ back (next x i)
  one : ∀ x, 1 ≤ (choices x).card
  branch : ∀ x i, i ∈ choices x → (choices x).card = 1 → 2 ≤ (choices (next x i)).card

namespace Steps
variable (A : Steps X I)

/-- The indexing starts at zero for walks of one step. -/
def last : ℕ → X → Finset I
  | 0, x => A.choices x
  | n+1, x => (A.choices x).biUnion fun i => last n (A.next x i)

lemma previous (S : Finset X) :
    (S.biUnion A.back).card ≤ S.card * 2 := by
  refine (card_biUnion_le).trans ?_
  simpa using sum_le_sum (s := S) (f := fun x => (A.back x).card)
    (g := fun _ => 2) (fun x _ => A.prev x)

theorem frequency [Fintype X] (n : ℕ) (i : I) :
    freq (A.last n) i ≤ 2^(n+2) := by
  induction n with
  | zero =>
    have sub : (univ.filter fun x => i ∈ A.last 0 x) ⊆ (A.ends i).biUnion A.back := by
      intro x hx
      obtain ⟨u,v⟩ := A.reverse x i (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨_,u,v⟩
    exact (card_le_card sub).trans ((A.previous _).trans (Nat.mul_le_mul_right 2 (A.two i)))
  | succ n ih =>
    have sub : (univ.filter fun x => i ∈ A.last (n+1) x) ⊆
        (univ.filter fun y => i ∈ A.last n y).biUnion A.back := by
      intro x hx
      have h := (mem_filter.mp hx).2
      rw [last] at h
      obtain ⟨j,hj,hi⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hi⟩,(A.reverse x j hj).2⟩
    rw [show n+1+2 = n+2+1 by omega,pow_succ]
    exact (card_le_card sub).trans ((A.previous _).trans (Nat.mul_le_mul_right 2 ih))

end Steps

end Lovasz.Six.Cuts
end

end PartCutReverse

/- Lovasz.CutGrowth -/
section PartCutGrowth

/-! # Growth at least every second step in a tree of ordinary walks -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Six.Cuts

open Real Lovasz.Selection Lovasz.Simplified
variable {X I : Type} {h : ℕ}

namespace Steps
variable (A : Steps X I)

/-- Distinct first steps have disjoint sets of possible last links at the
specified depths. This is the tree property needed for the lower bound. -/
def Split (h : ℕ) : Prop :=
  ∀ n, n+2 ≤ h → ∀ x, (↑(A.choices x) : Set I).PairwiseDisjoint
    (fun i => A.last n (A.next x i))

theorem growth (split : A.Split h) (n : ℕ) (hn : n+1 ≤ h) (x : X) :
    2^((n+1)/2) ≤ (A.last n x).card ∧
    (2 ≤ (A.choices x).card → 2^((n+2)/2) ≤ (A.last n x).card) := by
  induction n generalizing x with
  | zero => exact ⟨A.one x,fun h => h⟩
  | succ n ih =>
    rw [last,card_biUnion (split n hn x)]
    have low := ih (by omega)
    by_cases double : 2 ≤ (A.choices x).card
    · have bnd : 2^((n+1+2)/2) ≤ ∑ i ∈ A.choices x, (A.last n (A.next x i)).card := by
        rw [show (n+1+2)/2 = (n+1)/2+1 by omega,pow_succ']
        refine (Nat.mul_le_mul_right _ double).trans ?_
        simpa using sum_le_sum (s := A.choices x) (f := fun _ => 2^((n+1)/2))
          (g := fun i => (A.last n (A.next x i)).card) (fun i _ => (low _).1)
      exact ⟨(Nat.pow_le_pow_right (by decide) (by omega)).trans bnd,fun _ => bnd⟩
    · have eq : (A.choices x).card = 1 := by have := A.one x; omega
      refine ⟨?_,fun e => False.elim (double e)⟩
      have le := sum_le_sum (s := A.choices x) (f := fun _ => 2^((n+2)/2))
        (g := fun i => (A.last n (A.next x i)).card)
        (fun i hi => (low _).2 (A.branch x i hi eq))
      simpa only [sum_const,eq,one_smul] using le

theorem list_bounds [Fintype X] (hh : 1 ≤ h) (split : A.Split h) :
    (∀ x, 2^(h/2) ≤ (A.last (h-1) x).card) ∧
    (∀ i, freq (A.last (h-1)) i ≤ 2^(h+1)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  exact ⟨fun x => (A.growth split n le_rfl x).1,A.frequency n⟩

end Steps

end Lovasz.Six.Cuts
end

end PartCutGrowth

/- Lovasz.CutTree -/
section PartCutTree

/-! # Distinct cycle labels in different branches separate their last links -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Six.Cuts

open Real Lovasz.Selection Lovasz.Simplified
variable {X I : Type} {h : ℕ}

namespace Steps
variable (A : Steps X I)

/-- Labels encountered in the tree of depth n, including its root. -/
def labels (cycle : X → ℕ) : ℕ → X → Finset ℕ
  | 0, x => {cycle x}
  | n+1, x => insert (cycle x) ((A.choices x).biUnion fun i => labels cycle n (A.next x i))

lemma marked_label (cycle : X → ℕ) (key : I → ℕ)
    (inc : ∀ x i, i ∈ A.choices x → key i = cycle x ∨ key i = cycle (A.next x i))
    (n : ℕ) (x : X) (i : I) (hi : i ∈ A.last n x) :
    key i ∈ A.labels cycle (n+1) x := by
  induction n generalizing x with
  | zero =>
    rw [labels]
    have h : i ∈ A.choices x := hi
    rcases inc x i h with e|e
    · exact mem_insert.mpr (Or.inl e)
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,h,by rw [labels]; exact mem_singleton.mpr e⟩)
  | succ n ih =>
    rw [last] at hi
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
    rw [labels]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,ih _ h⟩)

/-- Choose one endpoint cycle of each ordinary link as its key.
The geometry is used only to separate the labels below different first steps. -/
structure Tree (h : ℕ) where
  cycle : X → ℕ
  key : I → ℕ
  inc : ∀ x i, i ∈ A.choices x → key i = cycle x ∨ key i = cycle (A.next x i)
  apart : ∀ n, n+2 ≤ h → ∀ x, (↑(A.choices x) : Set I).PairwiseDisjoint
    (fun i => A.labels cycle (n+1) (A.next x i))

variable {A} in
theorem Tree.split (T : A.Tree h) : A.Split h := by
  intro n le x i hi j hj ne
  apply Finset.disjoint_left.mpr
  intro k hk hl
  exact Finset.disjoint_left.mp (T.apart n le x hi hj ne)
    (A.marked_label T.cycle T.key T.inc _ _ k hk) (A.marked_label T.cycle T.key T.inc _ _ k hl)

end Steps

end Lovasz.Six.Cuts
end

end PartCutTree

/- Lovasz.TenOrdinary -/
section PartTenOrdinary

/-! # Ordinary options at a position and branching off designated cycles -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

open Lovasz.Six.Cuts
variable {X I : Type} {k h n : ℕ} {S : System X (Fin k)}

/-- Variable ports have name none. Their temporary mates play no role
in the hypotheses on ordinary links and may be the ports themselves. -/
structure Ordinary (S : System X (Fin k)) (I : Type) (h : ℕ) where
  name : X → Option I
  respects : ∀ x, name (S.link x) = name x
  full : ∀ i, ∃ x, name x = some i
  unique : ∀ x y i, name x = some i → name y = some i → y = x ∨ y = S.link x
  neighbors : S.Neighbors
  designated : Fin k → Prop
  localize : ∀ x, name x = none → designated (S.label x)
  spacing : ∀ x y, S.Near x y → name x = none → name y ≠ none
  leaves : ∀ x, name x ≠ none → designated (S.label x) → ¬designated (S.label (S.link x))
  positive : 1 ≤ h
  exclude : S.Restricted (fun x => name x ≠ none) (2*h)

namespace Ordinary
variable (O : Ordinary S I h) {x y : X} {i j : I}


include O in
lemma two_turns (x : X) : S.Near (S.turn false x) (S.turn true x) :=
  ⟨fun eq => Bool.false_ne_true (O.neighbors.two x eq),
    Or.inr ⟨false,true,by rw [S.undo _ _]⟩⟩

lemma distinct (a : O.name x = some i) : S.label x ≠ S.label (S.link x) := by
  refine S.no_short_on O.exclude (.one x) ?_ ?_
  · have := O.positive
    simp; omega
  · intro y hy
    rw [List.mem_singleton.mp hy,a]
    simp

lemma names_differ (x : X) (a : O.name (S.turn false x) = some i)
    (b : O.name (S.turn true x) = some j) : i ≠ j := by
  rintro rfl
  rcases O.unique _ _ _ a b with same|opposite
  · exact (O.two_turns x).1 same.symm
  · apply O.distinct a
    rw [← opposite,S.stay,S.stay]

variable [Fintype I]

def options (x : X) := univ.filter fun i => ∃ b, O.name (S.turn b x) = some i

lemma option_iff : i ∈ O.options x ↔ ∃ b, O.name (S.turn b x) = some i := by
  simp [options]

lemma has_one (x : X) : 1 ≤ (O.options x).card := by
  apply card_pos.mpr
  cases a : O.name (S.turn false x) with
  | some i => exact ⟨i,O.option_iff.mpr ⟨false,a⟩⟩
  | none =>
    cases b : O.name (S.turn true x) with
    | some i => exact ⟨i,O.option_iff.mpr ⟨true,b⟩⟩
    | none => exact False.elim (O.spacing _ _ (O.two_turns x) a b)

lemma has_two (spare : ¬ O.designated (S.label x)) : 2 ≤ (O.options x).card := by
  have full (b) : ∃ i, O.name (S.turn b x) = some i := by
    cases e : O.name (S.turn b x) with
    | some i => exact ⟨_,rfl⟩
    | none => exact False.elim (spare (by simpa only [S.stay] using O.localize _ e))
  obtain ⟨i,a⟩ := full false
  obtain ⟨j,b⟩ := full true
  have incl : {i,j} ⊆ O.options x := by
    intro t ht
    rcases mem_insert.mp ht with rfl|r
    · exact O.option_iff.mpr ⟨false,a⟩
    · rw [mem_singleton.mp r]; exact O.option_iff.mpr ⟨true,b⟩
  simpa [O.names_differ x a b] using card_le_card incl

end Ordinary

end Lovasz.Ten.Phase
end

end PartTenOrdinary

/- Lovasz.TenOptions -/
section PartTenOptions

/-! # Reversible ordinary steps with two predecessors and growth every two steps -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

open Lovasz.Six.Cuts
variable {X I : Type} {k h n : ℕ} {S : System X (Fin k)}
namespace Ordinary
variable (O : Ordinary S I h) {x y : X} {i j : I}


variable [Fintype I]

def bit (x : X) (i : I) : Bool :=
  if m : i ∈ O.options x then Classical.choose (O.option_iff.mp m) else false

def depart (x : X) (i : I) := S.turn (O.bit x i) x

lemma tagged (m : i ∈ O.options x) : O.name (O.depart x i) = some i := by
  rw [depart,bit,dite_eq_left m]
  exact Classical.choose_spec (O.option_iff.mp m)

lemma named (m : i ∈ O.options x) : O.name (O.depart x i) ≠ none := by
  rw [O.tagged m]; simp

lemma distinct_ports (m : i ∈ O.options x) (w : j ∈ O.options x) (ne : i ≠ j) :
    S.Near (O.depart x i) (O.depart x j) := by
  refine ⟨?_,Or.inr ⟨O.bit x i,O.bit x j,?_⟩⟩
  · intro eq
    exact ne (Option.some.inj ((O.tagged m).symm.trans
      ((congrArg O.name eq).trans (O.tagged w))))
  · rw [depart,S.undo _ _,depart]

lemma move (m : i ∈ O.options x) (few : (O.options x).card = 1) :
    2 ≤ (O.options (S.link (O.depart x i))).card := by
  apply O.has_two
  apply O.leaves _ (O.named m)
  rw [depart,S.stay]
  by_contra free
  have := O.has_two free
  omega

variable [Fintype X]

def ends (i : I) := univ.filter (fun x => O.name x = some i)

omit [Fintype I] in
lemma ends_le (i : I) : (O.ends i).card ≤ 2 := by
  obtain ⟨x,e⟩ := O.full i
  have sub : O.ends i ⊆ {x,S.link x} := by
    intro y p
    simpa only [mem_insert,mem_singleton] using O.unique _ _ _ e (mem_filter.mp p).2
  exact (card_le_card sub).trans (card_le_two)

def steps : Steps X I where
  choices := O.options
  next x i := S.link (O.depart x i)
  ends := O.ends
  back y := (univ : Finset Bool).image (fun b => S.turn b (S.link y))
  two := O.ends_le
  prev := fun _ => card_image_le.trans (by simp)
  reverse := by
    intro x i hi
    refine ⟨mem_filter.mpr ⟨mem_univ _,(O.respects _).trans (O.tagged hi)⟩,
      mem_image.mpr ⟨O.bit x i,mem_univ _,?_⟩⟩
    rw [S.back _,depart,S.undo _ _]
  one := O.has_one
  branch := fun _ _ => O.move

end Ordinary

end Lovasz.Ten.Phase
end

end PartTenOptions

/- Lovasz.TenWitness -/
section PartTenWitness

/-! # Each ordinary branch has a trip to every label it visits -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

open Lovasz.Six.Cuts
variable {X I : Type} {k h n : ℕ} {S : System X (Fin k)}
namespace Ordinary
variable (O : Ordinary S I h) {x y : X} {i j : I}


variable [Fintype X] [Fintype I]

def tag (x : X) := (S.label x).val

/-- Every label in a branch is witnessed by a trip whose first port
is the indicated ordinary departure. -/
lemma witness (n : ℕ) (m : i ∈ O.options x) {c : ℕ}
    (yes : c ∈ O.steps.labels (tag (S := S)) n (S.link (O.depart x i))) :
    ∃ (l : List X) (y : X), S.Trip (O.depart x i) l y ∧ l.length ≤ n+1 ∧
      (∀ a ∈ l, O.name a ≠ none) ∧ (S.label y).val = c := by
  have start (x) (i) (m : i ∈ O.options x) (n : ℕ)
      (eq : c = (S.label (S.link (O.depart x i))).val) :
      ∃ (l : List X) (y : X), S.Trip (O.depart x i) l y ∧ l.length ≤ n+1 ∧
        (∀ a ∈ l, O.name a ≠ none) ∧ (S.label y).val = c := by
    refine ⟨_,_,.one _,by simp,?_,eq.symm⟩
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact O.named m
  induction n generalizing x i with
  | zero => rw [Steps.labels] at yes; exact start _ _ m _ (mem_singleton.mp yes)
  | succ n ih =>
    rw [Steps.labels] at yes
    rcases mem_insert.mp yes with first|below
    · exact start _ _ m _ first
    obtain ⟨j,w,r⟩ := mem_biUnion.mp below
    let z := S.link (O.depart x i)
    obtain ⟨l,y,t,le,ok,e⟩ := ih (x := z) (i := j) w r
    have turn : S.Near z (O.depart z j) :=
      ⟨(O.neighbors.diff _ _).symm,Or.inl ⟨_,rfl⟩⟩
    refine ⟨_,y,.more turn t,by rw [List.length_cons]; omega,?_,e⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|mem
    · exact O.named m
    exact ok a mem

lemma apart (n : ℕ) (bound : n+2 ≤ h) (x : X) (a : i ∈ O.options x) (b : j ∈ O.options x)
    (ne : i ≠ j) :
    Disjoint (O.steps.labels (tag (S := S)) (n+1) (O.steps.next x i))
             (O.steps.labels (tag (S := S)) (n+1) (O.steps.next x j)) := by
  refine Finset.disjoint_left.mpr ?_
  intro c p q
  obtain ⟨l,y,t,lt,cl,e⟩ := O.witness (n+1) a p
  obtain ⟨r,z,u,rt,cr,f⟩ := O.witness (n+1) b q
  have keep (x) (live : O.name x ≠ none) : O.name (S.link x) ≠ none :=
    by rw [O.respects]; exact live
  obtain ⟨v,g,len,cv⟩ := S.reverse_on (live := fun a => O.name a ≠ none) keep t cl
  have full := S.join g (O.distinct_ports a b ne) u
  refine S.no_short_on O.exclude full ?_ ?_ (Fin.ext (e.trans f.symm))
  · rw [List.length_append]; omega
  intro a mem
  exact (List.mem_append.mp mem).elim (cv a) (cr a)

end Ordinary

end Lovasz.Ten.Phase
end

end PartTenWitness

/- Lovasz.TenRealize -/
section PartTenRealize

/-! # A hit on the ordinary list survives every completion of the variable links -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

open Lovasz.Six.Cuts

variable {X C I : Type} {S : System X C} {A : Steps X I} {M : Set I} {h : ℕ}

/-- Every ordinary option can be realized by a turn and a link.
The completed system marks at least the selected ordinary links. -/
def Realizes (S : System X C) (A : Steps X I) (M : Set I) :=
  ∀ x i, i ∈ A.choices x → ∃ b, S.step x b = A.next x i ∧ (i ∈ M → S.mark (A.next x i))

theorem Realizes.walk (ok : Realizes S A M) (n : ℕ) (x : X) (i : I)
    (last : i ∈ A.last n x) (marked : i ∈ M) :
    ∃ l : List Bool, l.length = n+1 ∧ ¬S.Good x l := by
  induction n generalizing x with
  | zero =>
    obtain ⟨b,e,m⟩ := ok x i last
    refine ⟨[b],rfl,?_⟩
    rw [System.Good,e]
    exact fun h => h.1 (m marked)
  | succ n ih =>
    rw [Steps.last] at last
    obtain ⟨j,hj,r⟩ := mem_biUnion.mp last
    obtain ⟨b,e,_⟩ := ok x j hj
    obtain ⟨l,len,no⟩ := ih _ r
    refine ⟨b::l,by simp [len],?_⟩
    rw [System.Good,e]
    exact fun h => no h.2

theorem Realizes.hits (ok : Realizes S A M) (big : 1 ≤ h)
    (good : ∀ x, ∃ i ∈ A.last (h-1) x, i ∈ M) : S.Hits h := by
  intro x
  obtain ⟨i,m,b⟩ := good x
  obtain ⟨l,e,no⟩ := ok.walk _ _ i m b
  exact ⟨l,mem_words.mpr (by omega),no⟩

end Lovasz.Ten.Phase
end

end PartTenRealize

/- Lovasz.TenFamily -/
section PartTenFamily

/-! # The ordinary lists, their frequencies and compatibility with every completion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

open Lovasz.Six.Cuts
variable {X I : Type} {k h n : ℕ} {S : System X (Fin k)}
namespace Ordinary
variable (O : Ordinary S I h) {x y : X} {i j : I}


variable [Fintype X] [Fintype I]

omit [Fintype I] [Fintype X] in
def side (i : I) := Classical.choose (O.full i)

omit [Fintype I] [Fintype X] in
lemma side_spec (i : I) : O.name (O.side i) = some i :=
  Classical.choose_spec (O.full i)

omit [Fintype X] in
lemma incident (x : X) (i : I) (e : i ∈ O.options x) :
    S.label (O.side i) = S.label x ∨ S.label (O.side i) = S.label (S.link (O.depart x i)) := by
  rcases O.unique _ _ _ (O.tagged e) (O.side_spec i) with a|a
  · exact Or.inl (by rw [a,depart,S.stay])
  · exact Or.inr (congrArg S.label a)

/-- This gives the earlier list-growth theorem without a separate
tree hypothesis and without choosing any variable link. -/
def tree : O.steps.Tree h where
  cycle := tag (S := S)
  key i := (S.label (O.side i)).val
  inc := by
    intro x i hi
    exact (O.incident x i hi).imp (congrArg Fin.val) (congrArg Fin.val)
  apart := by
    intro n le x i hi j hj ne
    exact O.apart n le x hi hj ne

theorem counts :
    (∀ x, 2^(h/2) ≤ (O.steps.last (h-1) x).card) ∧
    (∀ i, freq (O.steps.last (h-1)) i ≤ 2^(h+1)) :=
  O.steps.list_bounds O.positive O.tree.split

/-- A completion may change the matching of the variable ports.
It preserves the ordinary moves and cuts the selected ordinary links. -/
structure Extends (T : System X (Fin k)) (M : Set I) : Prop where
  turns : ∀ b x, T.turn b x = S.turn b x
  fixed : ∀ x, O.name x ≠ none → T.link x = S.link x
  marked : ∀ x i, O.name x = some i → i ∈ M → T.mark x

variable {O} {T : System X (Fin k)} {M : Set I}

theorem Extends.realizes (ext : O.Extends T M) : Realizes T O.steps M := by
  intro x i hi
  have mem : i ∈ O.options x := hi
  refine ⟨O.bit x i,?_,?_⟩
  · rw [System.step,ext.turns]
    exact ext.fixed _ (O.named mem)
  · exact fun m => ext.marked (S.link (O.depart x i)) i
      ((O.respects _).trans (O.tagged mem)) m

end Ordinary

end Lovasz.Ten.Phase
end

end PartTenFamily

/- Lovasz.VistaFixedLinks -/
section PartVistaFixedLinks

/-! # Ordinary links supply the earlier walk-counting theorem -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}

def designated (c : P.Code) := (P.number.symm c).1 = 0

lemma designated_iff (u : ↥P.positions) :
    designated (P := P) ((C.base H).label u) ↔ P.level u = 0 := by
  change (P.number.symm (P.number (P.label u))).1 = 0 ↔ _
  rw [Equiv.symm_apply_apply]
  rfl

def ordinary (big : 8 ≤ k) (ok : C.Safe k) :
    Phase.Ordinary (C.base H) (C.Link H) k where
  name := C.name H
  respects := C.respects H
  full := C.full H
  unique := C.unique H
  neighbors := C.nearby H _
  designated := designated (P := P)
  localize := by
    intro u a
    exact (C.designated_iff H u).mpr (P.level_eq u 0 (P.variable_row ((C.absent H _).mp a)))
  spacing := by
    intro u v near miss m
    exact P.spacing ((C.absent H u).mp miss) near.1 near.2 ((C.absent H v).mp m)
  leaves := by
    intro u a m
    rw [C.designated_iff H] at m ⊢
    exact C.leaves H m (mt (C.absent H _).mpr a)
  positive := by omega
  exclude := fun x l y t h _ nd => ok H (noCuts Γ (C.graph H)) x l y t (by omega) nd

theorem extends_ordinary (big : 8 ≤ k) (ok : C.Safe k)
    (M : Set (C.Link H)) (H' : P.Filled Z₁) {Q : Finset V}
    (B₀ : Cuts Γ (C.graph H') Q)
    (hit : ∀ x i, C.name H x = some i → i ∈ M → B₀.marked x.val) :
    (C.ordinary H big ok).Extends (C.phase H' B₀) M :=
  ⟨fun _ _ => rfl,fun _ a => C.unchanged H H' (mt (C.absent H _).mpr a),hit⟩

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaFixedLinks

/- Lovasz.VistaInstalled -/
section PartVistaInstalled

/-! # Hits survive all variable insertions, with the prescribed root edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable (O : Offers p s L a)
open TableOfBands Lovasz.Six.Cuts Lovasz.Seven.Marks
variable (A₀ : Assignment J p j s D a)
variable (M : Set (C.Link H))

variable (sep : C.Isolated H O A₀ M) (H' : P.Filled Z₁)

def cuts : Cuts Γ (C.graph H') (C.pairs H O A₀ M sep).roots :=
  (C.pairs H O A₀ M sep).cuts (C.cutPoint H M) (C.cut_inj H M)
    (fun i => C.chain_sub H' (C.link_edge H i.val)) (fun i b => C.attach H O i.val b)

lemma cut_hit (x : ↥P.positions) (i : C.Link H) (e : C.name H x = some i) (m : i ∈ M) :
    (C.cuts H O A₀ M sep H').marked x.val := by
  unfold cuts
  apply RootPairs.marked _ _ _ _ _ (⟨i,m⟩ : M)
  exact ((C.pick H i).incident x e false).mono (C.bare_sub H')

def ListsHit (big : 8 ≤ k) (ok : C.Safe k) :=
  ∀ u, ∃ i ∈ (C.ordinary H big ok).steps.last (k-1) u, i ∈ M

lemma hits (big : 8 ≤ k) (ok : C.Safe k) (hit : C.ListsHit H M big ok) :
    (C.phase H' (C.cuts H O A₀ M sep H')).Hits k := by
  have ext := C.extends_ordinary H big ok M H' _ (C.cut_hit H O A₀ M sep H')
  exact ext.realizes.hits (by omega : 1 ≤ k) hit

include M sep in
theorem markable (E : Star p j s (D.idx true)) (big : 8 ≤ k) (ok : C.Safe k)
    (hit : C.ListsHit H M big ok) (cost : Affordable (C.pairs H O A₀ M sep).matched R d) :
    C.Markable A₀ E k := by
  refine ⟨_,_,C.allowed H O A₀ M sep,cost,?_⟩
  exact fun _ F => ⟨_,C.hits H O A₀ M sep F big ok hit⟩

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaInstalled

/- Lovasz.TenRates -/
section PartTenRates

/-! # Scaled concentration for rare flags in the tenth draft, lines 1838–1845 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten

open Lovasz.Eight.Pattern Lovasz.Eight.Pattern.Model

/-- The trial load is still measured with log Λ. Only the tail and counting
estimates use Λ/p. Thus p may be arbitrarily small at fixed Λ. -/
structure Rates (Λ e c A B p : ℝ) : Prop where
  lp : 0 < Λ
  large : 3 ≤ log Λ
  ep : 0 < e
  es : e ≤ 1
  pp : 0 < p
  ps : p ≤ 1
  an : 0 ≤ A
  b : 2 ≤ B
  cp : 16 ≤ c
  budget : 32*(exponent 33 A + B + 2) ≤ c

namespace Rates
variable {Λ e c A B p : ℝ} (r : Rates Λ e c A B p)
include r

lemma grows : Λ ≤ Λ/p :=
  (le_div_iff₀ r.pp).mpr (mul_le_of_le_one_right r.lp.le r.ps)
lemma pos : 0 < Λ/p := r.lp.trans_le r.grows
lemma big : 1 ≤ log (Λ/p) := le_trans (by linarith [r.large]) (Real.log_le_log r.lp r.grows)

lemma floor : (Λ/p)^(-A) ≤ Λ^(-A) :=
  Real.rpow_le_rpow_of_nonpos r.lp r.grows (neg_nonpos.mpr r.an)

lemma save : (Λ/p)^(-B) ≤ p^2 * Λ^(-B) := by
  rw [Real.div_rpow r.lp.le r.pp.le,Real.rpow_neg r.pp.le,div_inv_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg r.lp.le _)
  exact (Real.rpow_le_rpow_of_exponent_ge r.pp r.ps r.b).trans_eq (by norm_num)

lemma rare {K : ℝ} (two : 2 ≤ K) : 2 * (Λ/p)^(-(c*K/16)) < 1 := by
  have k : 2 ≤ c*K/16 := by
    linarith only [mul_le_mul_of_nonneg_right r.cp (show 0 ≤ K by linarith),two]
  rw [Real.rpow_def_of_pos r.pos,mul_neg,Real.exp_neg,← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _),one_mul]
  linarith only [Real.add_one_le_exp (log (Λ/p) * (c*K/16)), k,
    mul_le_mul_of_nonneg_right r.big (show 0 ≤ c*K/16 by linarith)]

end Rates

end Lovasz.Ten
end

end PartTenRates

/- Lovasz.SevenCount -/
section PartSevenCount

/-! # Counting kept flags, their dependencies and the surviving root blocks -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Seven.Marks

open Real Lovasz.Selection Lovasz.Simplified Lovasz.Six.Cuts Lovasz.Sample
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C] {p η : ℝ} {H h : ℕ}

variable (block : I → Bool → ℕ)

def marked (x : I → Bool) : Set I := {i | kept block i x}

lemma flagged (x : I → Bool) {i : I} (h : i ∈ marked block x) : x i = true :=
  h.1 i (mem_singleton_self _)

theorem separate (opp : ∀ i, block i false ≠ block i true) (x : I → Bool) :
    Function.Injective (fun v : marked block x × Bool => block v.1.val v.2) := by
  rintro ⟨⟨i,hi⟩,b⟩ ⟨⟨j,hj⟩,c⟩ e
  change block i b = block j c at e
  by_cases same : i = j
  · subst j
    cases b <;> cases c <;> first | rfl | exact False.elim (opp i e) | exact False.elim (opp i e.symm)
  · have h := hi.2 j (mem_erase.mpr ⟨Ne.symm same,(mem block i j).mpr ⟨b,c,e⟩⟩)
    rw [flagged block x hj] at h
    contradiction

def obs : Tests (fun _ : I => Bool) I where
  use := near block
  obs i x := if kept block i x then 1 else 0
  binary i x := by split <;> simp
  reads i x y eq := by simp only [depends block i x y eq]

def coeff (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

lemma load_le (S : Finset I) (i : I) :
    (obs block).load (coeff S) i ≤ ((near block i).card:ℝ) := by
  let U := univ.filter fun j => i ∈ near block j
  have sub : U ⊆ near block i := fun j hj => reverse block (mem_filter.mp hj).2
  have le : (∑ j ∈ U, |coeff S j|) ≤ ∑ _j ∈ U, (1:ℝ) := by
    apply sum_le_sum
    intro j _
    unfold coeff
    split <;> simp
  simp only [sum_const,nsmul_eq_mul,mul_one] at le
  exact le.trans (Nat.cast_le.mpr (card_le_card sub))

lemma average (S : Finset I) :
    E (toss p) ((obs block).total (coeff S)) = (obs block).mass (toss p) (coeff S) := by
  rw [Tests.total_E,Tests.mass]
  apply sum_congr rfl
  intro i _
  rw [abs_of_nonneg (show 0 ≤ coeff S i by unfold coeff; split <;> norm_num)]

lemma expected (pp : 0 < p) (ps : p ≤ 1) (small : ∀ i, p*((near block i).card:ℝ) ≤ 1/2)
    (S : Finset I) :
    (S.card:ℝ)*(p/2) ≤ (obs block).mass (toss p) (coeff S) := by
  rw [← average,Tests.total_E,← nsmul_eq_mul,← sum_const]
  have eq (i : I) : coeff S i * E (toss p) ((obs block).obs i) =
      if i ∈ S then prob (toss p) (kept block i) else 0 := by
    by_cases hi : i ∈ S <;> simp [coeff,hi,obs,E,prob,mul_ite]
  simp_rw [eq]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  exact sum_le_sum fun i _ => retention block pp ps i (small i)

def missed (S : Finset I) (x : I → Bool) := ¬∃ i ∈ S, i ∈ marked block x

lemma empty_total (S : Finset I) (x : I → Bool) (h : missed block S x) :
    (obs block).total (coeff S) x = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ S
  · have no : ¬kept block i x := fun he => h ⟨i,hi,he⟩
    simp [obs,no]
  · simp [coeff,hi]

end Lovasz.Seven.Marks
end

end PartSevenCount

/- Lovasz.SevenFrequency -/
section PartSevenFrequency

/-! # Number of flags used by a list and number of lists affected by a flag -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Seven.Marks

open Real Lovasz.Selection Lovasz.Simplified Lovasz.Six.Cuts Lovasz.Sample
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C] {p η : ℝ} {H h : ℕ}

variable (block : I → Bool → ℕ)

def flags (S : Finset I) := S.biUnion (near block)

lemma flags_ne {S : Finset I} (h : S.Nonempty) : (flags block S).Nonempty := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,mem_biUnion.mpr ⟨i,hi,self block i⟩⟩

lemma flags_size (small : ∀ i, (near block i).card ≤ H) (S : Finset I) :
    (flags block S).card ≤ S.card*H := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := S) (f := fun i => (near block i).card)
    (g := fun _ => H) (fun i _ => small i)

lemma flags_freq (small : ∀ i, (near block i).card ≤ H)
    (s : B → Finset I) (times : ∀ i, freq s i ≤ 2^(h+1)) (i : I) :
    freq (fun b => flags block (s b)) i ≤ H*2^(h+1) := by
  let uses := fun j : I => univ.filter (fun b => j ∈ s b)
  have sub : (univ.filter fun b => i ∈ flags block (s b)) ⊆
      (near block i).biUnion uses := by
    intro b hb
    obtain ⟨j,hj,e⟩ := mem_biUnion.mp (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨j,reverse block e,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have le := sum_le_sum (s := near block i) (f := fun j => (uses j).card)
    (g := fun _ => 2^(h+1)) (fun j _ => times j)
  rw [sum_const,smul_eq_mul] at le
  exact le.trans (Nat.mul_le_mul_right _ (small i))

structure Rates (h H : ℕ) (p η : ℝ) : Prop where
  pos : 0 < p
  cap : p ≤ 1
  degree : 0 < H
  rare : p*H ≤ 1/2
  budget : η ≤ 1/2
  active : 0 ≤ η
  penalty : 64*η*H^2 ≤ p
  total : ((H*2^(h+1) : ℕ):ℝ) * (2 * exp (-(2^(h/2):ℝ)*p/(32*H))) ≤ η/2

end Lovasz.Seven.Marks
end

end PartSevenFrequency

/- Lovasz.SevenMiss -/
section PartSevenMiss

/-! # Exponential bound on the probability of missing a list after conflict deletion -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Seven.Marks

open Real Lovasz.Selection Lovasz.Simplified Lovasz.Six.Cuts Lovasz.Sample
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C] {p η : ℝ} {H h : ℕ}

variable (block : I → Bool → ℕ)

lemma missed_dep (S : Finset I) : Depends (flags block S) (missed block S) := by
  intro x y eq
  apply not_congr
  apply exists_congr
  intro i
  refine and_congr_right fun hi => ?_
  exact depends block i x y fun j hj => eq j (mem_biUnion.mpr ⟨i,hi,hj⟩)

theorem miss_estimate (r : Rates h H p η) (few : ∀ i, (near block i).card ≤ H)
    (S : Finset I) (ne : S.Nonempty) :
    prob (toss p) (missed block S) ≤ 2 * exp (-((S.card:ℝ)*p)/(16*H)) := by
  have hp := law (I := I) r.pos.le r.cap
  have hp' : 0 < (H:ℝ) := by exact_mod_cast r.degree
  have pp := r.pos
  have low := expected block pp r.cap (fun i =>
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (few i)) pp.le).trans r.rare) S
  let M := (obs block).mass (toss p) (coeff S)
  have card : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have mp : 0 < M := lt_of_lt_of_le (by positivity) low
  let bad := fun x => M ≤ |(obs block).err (toss p) (coeff S) x|
  have le : prob (toss p) (missed block S) ≤ prob (toss p) bad := by
    apply sum_le_sum
    intro x _
    by_cases no : missed block S x
    · have yes : bad x := by
        unfold bad Tests.err
        rw [empty_total block S x no,zero_sub,abs_neg,average]
        exact le_abs_self M
      simp [no,yes]
    · rw [ite_eq_right no]
      split
      · exact joint_pos _ hp x
      · exact le_rfl
  have hi (i) : (obs block).load (coeff S) i ≤ (H:ℝ) :=
    (load_le block S i).trans (Nat.cast_le.mpr (few i))
  refine le.trans (((obs block).concentration hp (coeff S) hp' hi mp).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  change -M^2/(4*H*(M+M)) ≤ -((S.card:ℝ)*p)/(16*H)
  calc
    _ = -M/(8*H) := by field_simp; ring
    _ ≤ _ := by
      change (S.card:ℝ)*(p/2) ≤ M at low
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left low hp'.le]

theorem penalty (r : Rates h H p η) (few : ∀ i, (near block i).card ≤ H)
    (S : Finset I) (long : 2^(h/2) ≤ S.card) :
    prob (toss p) (missed block S) * exp (2*η*(flags block S).card) ≤
    2 * exp (-(2^(h/2):ℝ)*p/(32*H)) := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast r.degree
  have ne := card_pos.mp (lt_of_lt_of_le (by positivity) long)
  refine (mul_le_mul_of_nonneg_right (miss_estimate block r few S ne) (exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  have a : ((flags block S).card:ℝ) ≤ (S.card:ℝ)*H := by exact_mod_cast flags_size block few S
  have b : (2^(h/2):ℝ) ≤ S.card := by exact_mod_cast long
  have h1 := mul_le_mul_of_nonneg_left a (mul_nonneg r.active hp.le)
  have h2 := mul_le_mul_of_nonneg_left r.penalty (Nat.cast_nonneg (α := ℝ) S.card)
  have h3 := mul_le_mul_of_nonneg_right b r.pos.le
  field_simp
  linarith only [h1,h2,h3]

end Lovasz.Seven.Marks
end

end PartSevenMiss

/- Lovasz.SevenSelect -/
section PartSevenSelect

/-! # Selecting conflict-free marks jointly with additional cut tests -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Seven.Marks

open Real Lovasz.Selection Lovasz.Simplified Lovasz.Six.Cuts Lovasz.Sample
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C] {p η : ℝ} {H h : ℕ}

/-- Other bad events, e.g. the exceptional patterns of the simultaneous cut test.
The displayed budget is the part available after excluding missed lists. -/
structure Other (I C : Type) [Fintype I] [Fintype C] (p η : ℝ) where
  bad : C → (I → Bool) → Prop
  uses : C → Finset I
  dep : ∀ c, Depends (uses c) (bad c)
  ne : ∀ c, (uses c).Nonempty
  cost : ∀ i, (∑ c, if i ∈ uses c then
    prob (toss p) (bad c) * exp (2*η*(uses c).card) else 0) ≤ η/2

variable (block : I → Bool → ℕ)

theorem choose (r : Rates h H p η) (few : ∀ i, (near block i).card ≤ H)
    (opp : ∀ i, block i false ≠ block i true)
    (s : B → Finset I) (long : ∀ b, 2^(h/2) ≤ (s b).card)
    (times : ∀ i, freq s i ≤ 2^(h+1)) (T : Other I C p η) :
    ∃ x : I → Bool, (∀ b, ∃ i ∈ s b, i ∈ marked block x) ∧
      Function.Injective (fun v : marked block x × Bool => block v.1.val v.2) ∧
      ∀ c, ¬ T.bad c x := by
  have ne (b) := flags_ne block (card_pos.mp (lt_of_lt_of_le (by positivity) (long b)))
  let reads := fun b => flags block (s b)
  let cost := fun b => prob (toss p) (missed block (s b)) * exp (2*η*(reads b).card)
  have cap (i) : (∑ b, if i ∈ reads b then cost b else 0) ≤ η/2 := by
    refine (sum_cap reads i cost (fun b => penalty block r few (s b) (long b))).trans ?_
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (flags_freq block few s times i))
      (by positivity)).trans r.total
  let bad := Sum.elim (fun b => missed block (s b)) T.bad
  obtain ⟨x,_,ok⟩ := choices (toss p) (law r.pos.le r.cap) bad (Sum.elim reads T.uses)
    (by rintro (b|c); exact missed_dep _ _; exact T.dep c)
    (by rintro (b|c); exact ne b; exact T.ne c) r.budget (by
      intro i
      rw [Fintype.sum_sum_type]
      exact (add_le_add (cap i) (T.cost i)).trans (by linarith))
  exact ⟨x,fun b => Classical.byContradiction fun no => ok (.inl b) no,separate block opp x,fun c => ok (.inr c)⟩

end Lovasz.Seven.Marks
end

end PartSevenSelect

/- Lovasz.Spread -/
section PartSpread

/-! # Variation of the expanded list of pairs -/


noncomputable section
open Finset
namespace Lovasz.Weight
variable {V : Type*} [Fintype V] (R : Weight V)

def spread (J : V → ℝ) (x y : V) :=
  ∑ z, ∑ w, R.w x z * R.w y w * |J z - J w|

lemma spread_le (J : V → ℝ) (x y : V) :
    R.spread J x y ≤ |J x-J y| + (R.osc J x + R.osc J y) := by
  have row (z : V) :
      ∑ w, R.w x z * R.w y w * |J z-J w| ≤
        R.w x z * (|J x-J y| + |J x-J z| + R.osc J y) := by
    calc
      _ ≤ ∑ w, R.w x z * R.w y w * (|J x-J y| + |J x-J z| + |J y-J w|) := by
        refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (R.nn ..) (R.nn ..))
        linarith only [abs_sub_le (J z) (J x) (J w),abs_sub_le (J x) (J y) (J w),
          abs_sub_comm (J x) (J z)]
      _ = _ := by
        simp only [mul_assoc,← Finset.mul_sum]
        simp only [mul_add,sum_add_distrib,← sum_mul,R.stochastic,one_mul,osc]
  refine (sum_le_sum (s := univ) (fun z _ => row z)).trans_eq ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,R.stochastic,one_mul,osc]
  ring

end Lovasz.Weight

namespace Lovasz.Orientation
open Weight
variable {V E : Type*} [Fintype V] [Fintype E] (A : Orientation V E) (R : Weight V)

def expanded (Z : E → ℝ) (J : V → ℝ) :=
  ∑ e, Z e * R.spread J (A.tail e) (A.head e)

theorem expanded_bound {Z : E → ℝ} (nn : ∀ e, 0 ≤ Z e)
    {D : ℝ} (dn : 0 ≤ D) (cap : ∀ x, A.mass Z x ≤ D)
    {F : V → ℝ} (bin : Binary F) :
    A.expanded R Z (R.avg F) ≤ A.energy Z F + 4*D*gap F (R.avg F) := by
  let J := R.avg F
  have a : A.expanded R Z J ≤ A.tv Z J + D*R.TV J := by
    have upper : ∑ x, A.mass Z x * R.osc J x ≤ D * R.TV J := by
      unfold TV
      rw [Finset.mul_sum]
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (cap x)
        (sum_nonneg fun y _ => mul_nonneg (R.nn ..) (abs_nonneg _))
    refine le_trans ?_ (add_le_add le_rfl upper)
    rw [← A.sum_endpoints]
    unfold tv
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (R.spread_le J _ _) (nn e)
  have c : R.TV J ≤ 3*gap F J := by
    have h := R.TV_bound bin J
    rw [← R.gap_binary bin] at h
    unfold J at *
    linarith only [h]
  exact a.trans ((add_le_add (A.tv_bound nn cap bin J)
    (mul_le_mul_of_nonneg_left c dn)).trans_eq (by unfold J; ring))

end Lovasz.Orientation
end

end PartSpread

/- Lovasz.SevenWalkCost -/
section PartSevenWalkCost

/-! # Endpoint averaging and both walk-cost bounds, seventh draft, lines 640–649 -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Seven

open Real Lovasz.Orientation
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]

variable {E : Type} [Fintype E] (R : Weight W) (T : Orientation W E)

lemma spread_nn (F : W → ℝ) (x y : W) : 0 ≤ R.spread F x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (R.nn ..) (R.nn ..)) (abs_nonneg _)

lemma walk_diff (F : W → ℝ) (x y : W) :
    ∑ a, ∑ b, R.w x a * R.w y b * (F a-F b) = R.avg F x - R.avg F y := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,← Finset.mul_sum,R.stochastic,one_mul,
    mul_assoc,Weight.avg]

lemma spread_lower (F : W → ℝ) (x y : W) :
    |R.avg F x-R.avg F y| ≤ R.spread F x y := by
  rw [← walk_diff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro a _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro b _
  rw [abs_mul,abs_of_nonneg (mul_nonneg (R.nn x a) (R.nn y b))]

theorem walkcost_lower {Z : E → ℝ} (nn : ∀ e, 0 ≤ Z e) (F : W → ℝ) :
    T.tv Z (R.avg F) ≤ T.expanded R Z F :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (spread_lower R F _ _) (nn e)

theorem walkcost_upper {Z : E → ℝ} (nn : ∀ e, 0 ≤ Z e)
    {D : ℝ} (dn : 0 ≤ D) (cap : ∀ x, T.mass Z x ≤ D)
    {F : W → ℝ} (bin : Binary F) :
    T.expanded R Z F ≤ T.tv Z F + 2*D*R.energy F := by
  have upper : ∑ x, T.mass Z x * R.osc F x ≤ D * R.TV F := by
    unfold Weight.TV
    rw [Finset.mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (cap x)
      (sum_nonneg fun y _ => mul_nonneg (R.nn ..) (abs_nonneg _))
  have costs : R.TV F ≤ 2*R.energy F := by
    have g := R.TV_bound bin F
    simpa [Weight.gap] using g
  have total : ∑ x, T.mass Z x * R.osc F x ≤ 2*D*R.energy F :=
    upper.trans ((mul_le_mul_of_nonneg_left costs dn).trans_eq (by ring))
  refine le_trans ?_ (add_le_add le_rfl total)
  rw [← T.sum_endpoints]
  unfold Orientation.tv Orientation.expanded
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (R.spread_le F _ _) (nn e)

end Lovasz.Seven
end

end PartSevenWalkCost

/- Lovasz.CutRootsSix -/
section PartCutRootsSix

/-! # The ordinary roots chosen by the cuts are eligible and have small signed charge -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Six.Cuts

open Real Lovasz.Selection Lovasz.Simplified
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C] {t : ℝ} {n h : ℕ}

open SimpleGraph Lovasz.Orientation
variable {X W V : Type} [Fintype X] [Fintype W]
  {G : SimpleGraph V} {Γ : SimpleGraph W} {orig : Γ →g G} {d : ℕ}

lemma sum_range_inj (f : I → X) (inj : Function.Injective f) (g : X → ℝ) (s : Set X) (hs : s = Set.range f) :
    (∑ x, if x ∈ s then g x else 0) = ∑ i, g (f i) := by
  have eq : univ.filter (fun x => x ∈ s) = univ.image f := by ext; simp [hs]
  rw [← sum_filter,eq,sum_image inj.injOn]

def chosen (M : Set I) (roots : I → Bool → X) := Set.range fun p : M × Bool => roots p.1.val p.2

lemma charge_eq (M : Set I) (roots : I → Bool → X) (σ g : X → ℝ)
    (neg : ∀ i, σ (roots i false) = -1) (pos : ∀ i, σ (roots i true) = 1)
    (inj : Function.Injective (fun p : M × Bool => roots p.1.val p.2)) :
    chargeSet σ (chosen M roots) g =
      ∑ i : M, (g (roots i.val true) - g (roots i.val false)) := by
  unfold chargeSet chosen
  refine (sum_range_inj _ inj (fun x => σ x * g x) _ rfl).trans ?_
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [neg,pos]
  ring

variable (P : Pool orig)

lemma eligible (M : Set I) (roots : I → Bool → P.selected)
    (inside : ∀ i b, roots i b ∈ P.ordinary)
    (neg : ∀ i, P.sign (roots i false) = -1) (pos : ∀ i, P.sign (roots i true) = 1)
    (sep : Function.Injective (fun p : M × Bool => P.block (roots p.1.val p.2))) :
    P.Eligible (chosen M roots) := by
  have inj : Function.Injective (fun p : M × Bool => roots p.1.val p.2) :=
    fun _ _ e => sep (congrArg P.block e)
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact inside _ _
  · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ e
    exact congrArg (fun v : M × Bool => roots v.1.val v.2) (sep e)
  · simpa only [chargeSet,mul_one,sub_self,sum_const_zero] using
      charge_eq M roots P.sign (fun _ => 1) neg pos inj

lemma signed (R : Weight W) (M : Set I) (roots : I → Bool → P.selected)
    (neg : ∀ i, P.sign (roots i false) = -1) (pos : ∀ i, P.sign (roots i true) = 1)
    (sep : Function.Injective (fun p : M × Bool => P.block (roots p.1.val p.2)))
    (energy : ∀ F, Binary F →
        (∑ i, |R.avg F (roots i true).val - R.avg F (roots i false).val|) ≤
          priceAt d 90 * R.energy F) :
    Charge Subtype.val P.sign R (chosen M roots) d 90 := by
  have inj : Function.Injective (fun p : M × Bool => roots p.1.val p.2) :=
    fun _ _ e => sep (congrArg P.block e)
  intro F bin
  let g := fun i => |R.avg F (roots i true).val - R.avg F (roots i false).val|
  rw [charge_eq M roots P.sign _ neg pos inj]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (energy F bin))
  change (∑ i : M, g i.val) ≤ ∑ i, g i
  rw [← hit_sum]
  apply sum_le_sum
  intro i _
  by_cases e : i ∈ M
  · simp [hit,e]
  · simp [hit,e,g]

set_option exponentiation.threshold 1100 in
lemma block_size (hh : 140 ≤ h) (lim : n^1000 ≤ 2^h) : 4*(n:ℝ) ≤ base h := by
  have pow : (4*n)^1000 ≤ (2^(h/10))^1000 := by
    rw [mul_pow,← pow_mul]
    have eq : (4:ℕ)^1000 = 2^(2*1000) := by
      rw [pow_mul]
      exact congrArg (fun x : ℕ => x^1000) (show 4 = (2:ℕ)^2 by decide)
    rw [eq]
    refine (Nat.mul_le_mul_left _ lim).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have le : 4*n ≤ 2^(h/10) := le_of_not_gt fun bad =>
    (Nat.pow_lt_pow_left bad (by decide : 1000 ≠ 0)).not_ge pow
  unfold base
  exact_mod_cast le

end Lovasz.Six.Cuts
end

end PartCutRootsSix

/- Lovasz.SevenPaths -/
section PartSevenPaths

/-! # Only flagged links pay for the signed charge of the retained roots -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Seven.Marks

open Real Lovasz.Simplified Lovasz.Unified Lovasz.Six Lovasz.Orientation
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

open Lovasz.Six.Cuts
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C]
  {Γ : SimpleGraph W} {orig : Γ →g G} {P : Pool orig} {R : Weight W} {h : ℕ} {p η : ℝ}

/-- The three ordered edges traverse the path starting from the positive root. -/
def pathEdges (r : I → Bool → W) (x y : I → W) : Orientation W (I × Fin 3) where
  tail e := if e.2 = 0 then r e.1 true else if e.2 = 1 then y e.1 else x e.1
  head e := if e.2 = 0 then y e.1 else if e.2 = 1 then x e.1 else r e.1 false

def paid (z : I → Bool) (e : I × Fin 3) : ℝ := if z e.1 then 1 else 0

omit [Fintype I] in
lemma paid_nn (z : I → Bool) (e : I × Fin 3) : 0 ≤ paid z e := by
  unfold paid
  split <;> norm_num

omit [Fintype W] in
theorem paths_cost (r : I → Bool → W) (x y : I → W) (z : I → Bool)
    (M : Set I) (keep : ∀ i ∈ M, z i = true) (g : W → ℝ) :
    (∑ i : M, |g (r i true)-g (r i false)|) ≤ (pathEdges r x y).tv (paid z) g := by
  unfold Orientation.tv
  rw [Fintype.sum_prod_type,← hit_sum M (fun i => |g (r i true)-g (r i false)|)]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ M
  · simp [hit,hi,Fin.sum_univ_succ,paid,keep i hi,Orientation.grad,pathEdges]
    linarith only [abs_sub_le (g (r i true)) (g (y i)) (g (r i false)),
      abs_sub_le (g (y i)) (g (x i)) (g (r i false))]
  · simp only [hit,ite_eq_right hi,zero_mul]
    exact sum_nonneg fun j _ => mul_nonneg (paid_nn _ _) (abs_nonneg _)

omit [Fintype V] in
theorem selected_cost (P : Pool orig) (M : Set I) (r : I → Bool → P.selected)
    (x y : I → W) (z : I → Bool) (keep : ∀ i ∈ M, z i = true)
    (neg : ∀ i, P.sign (r i false) = -1) (pos : ∀ i, P.sign (r i true) = 1)
    (sep : Function.Injective (fun q : M × Bool => P.block (r q.1.val q.2)))
    (cost : ∀ F, Binary F →
      (pathEdges (fun i b => (r i b).val) x y).tv (paid z) (R.avg F) ≤
        priceAt d 2900 * R.energy F) :
    Charge Subtype.val P.sign R (chosen M r) d 2900 := by
  have inj : Function.Injective (fun q : M × Bool => r q.1.val q.2) :=
    fun _ _ eq => sep (congrArg P.block eq)
  intro F bin
  rw [charge_eq M r P.sign _ neg pos inj]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (paths_cost (fun i b => (r i b).val) x y z M keep (R.avg F)).trans (cost F bin)

end Lovasz.Seven.Marks
end

end PartSevenPaths

/- Lovasz.SevenWalkTest -/
section PartSevenWalkTest

/-! # Using the all-tuples version of the simultaneous walk test -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Seven.Marks

open Real Lovasz.Simplified Lovasz.Unified Lovasz.Six Lovasz.Orientation
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

open Lovasz.Six.Cuts
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C]
  {Γ : SimpleGraph W} {orig : Γ →g G} {P : Pool orig} {R : Weight W} {h : ℕ} {p η : ℝ}

/-- The path supplier gives the degree and cut estimates. The simultaneous
rounding argument must provide bad events guaranteeing the centered walk test.
The test is on independent flags, before any are discarded. -/
structure WalkTests (R : Weight W) (A : Orientation W (I × Fin 3))
    (C : Type) [Fintype C] (d : ℕ) (p η : ℝ) where
  tests : Other I C p η
  degree : ℝ
  cost : ℝ
  error : ℝ
  nn : 0 ≤ degree
  cap : ∀ x, A.mass (fun _ => 1) x ≤ degree
  base : ∀ F, Binary F → A.tv (fun _ => 1) F ≤ cost * R.energy F
  walk : ∀ z, (∀ c, ¬tests.bad c z) → ∀ F, Binary F →
    |A.expanded R (fun e => paid z e - p) F| ≤ error * R.energy F
  budget : p*(cost+2*degree)+error ≤ priceAt d 2900

variable {A : Orientation W (I × Fin 3)}

theorem WalkTests.bound (T : WalkTests R A C d p η) (pn : 0 ≤ p)
    (z : I → Bool) (ok : ∀ c, ¬T.tests.bad c z) (F : W → ℝ) (bin : Binary F) :
    A.tv (paid z) (R.avg F) ≤ priceAt d 2900 * R.energy F := by
  have eq : A.expanded R (fun e => paid z e - p) F =
      A.expanded R (paid z) F - p * A.expanded R (fun _ => 1) F := by
    simp only [Orientation.expanded,one_mul,sub_mul,sum_sub_distrib,Finset.mul_sum]
  have h := (le_abs_self _).trans (T.walk z ok F bin)
  rw [eq] at h
  have le : A.expanded R (fun _ => 1) F ≤ (T.cost+2*T.degree)*R.energy F := by
    rw [add_mul]
    exact (walkcost_upper R A (fun _ => zero_le_one) T.nn T.cap bin).trans
      (add_le_add (T.base F bin) le_rfl)
  refine (walkcost_lower R A (paid_nn z) F).trans ?_
  linarith only [h,mul_le_mul_of_nonneg_left le pn,
    mul_le_mul_of_nonneg_right T.budget (R.energy_nonneg F)]

end Lovasz.Seven.Marks
end

end PartSevenWalkTest

/- Lovasz.NineTuples -/
section PartNineTuples

/-! # Grouping the three-edge path tests by their two endpoint colors -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Orientation Lovasz.Eight.Pattern Lovasz.Seven Lovasz.Seven.Marks
open Lovasz.Sample Lovasz.Simplified
namespace Paths

variable {V I : Type} [Fintype V] [Fintype I] {m : ℕ}

structure Frame (V I : Type) [Fintype V] (m : ℕ) where
  W : Weight V
  A : Orientation V (I × Fin 3)
  color : V → Fin m
  upper : ∀ x i, (∑ y ∈ univ.filter (fun y => color y = i), W.w x y) ≤ 2/(m:ℝ)
  many : 0 < m

abbrev Tuple (V I : Type) := (I × Fin 3) × V × V

namespace Frame
variable (S : Frame V I m)

def ω (a : Tuple V I) := S.W.w (S.A.tail a.1) a.2.1 * S.W.w (S.A.head a.1) a.2.2

def key (a : Tuple V I) : Colors.Groups m := (S.color a.2.1,S.color a.2.2)

def group (k : Colors.Groups m) :=
  univ.filter fun a : Tuple V I => S.key a = k ∧ 0 < S.ω a

abbrev Index (k : Colors.Groups m) := ↥(S.group k)

def wt (k) (a : S.Index k) := S.ω a.val

lemma inside {k} (a : S.Index k) : S.key a.val = k ∧ 0 < S.ω a.val :=
  (mem_filter.mp a.property).2

omit [Fintype I] in
lemma wn (a : Tuple V I) : 0 ≤ S.ω a :=
  mul_nonneg (S.W.nn ..) (S.W.nn ..)

lemma regroup (f : Tuple V I → ℝ) :
    (∑ k, ∑ a : S.Index k, S.wt k a * f a.val) = ∑ a, S.ω a * f a := by
  have eq (k) : (∑ a : S.Index k, S.wt k a * f a.val) =
      ∑ a ∈ univ.filter (fun a => S.key a = k), S.ω a * f a := by
    unfold wt
    rw [← sum_subtype (S.group k) (fun _ => Iff.rfl) (fun a => S.ω a * f a)]
    refine sum_subset (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩) ?_
    intro a ha out
    have zero : S.ω a = 0 := le_antisymm
      (le_of_not_gt (fun h => out (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2,h⟩))) (S.wn a)
    rw [zero,zero_mul]
  simp_rw [eq]
  exact sum_fiberwise_of_maps_to (g := S.key) (s := univ) (t := univ)
    (fun _ _ => mem_univ _) (fun a => S.ω a * f a)

lemma regroup_walk (Z : I × Fin 3 → ℝ) (F : V → ℝ) :
    (∑ k, ∑ a : S.Index k, S.wt k a * (Z a.val.1 * |F a.val.2.1-F a.val.2.2|)) =
      S.A.expanded S.W Z F := by
  rw [S.regroup (fun a => Z a.1 * |F a.2.1-F a.2.2|)]
  simp only [Fintype.sum_prod_type,ω,Orientation.expanded,Weight.spread,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun b _ => ?_
  ring

end Frame

end Paths

end Lovasz.Nine
end

end PartNineTuples

/- Lovasz.NineBlock -/
section PartNineBlock

/-! # The total weight of one flag in any color pair is at most twelve times the energy scale -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Orientation Lovasz.Eight.Pattern Lovasz.Seven Lovasz.Seven.Marks
open Lovasz.Sample Lovasz.Simplified
namespace Paths

variable {V I : Type} [Fintype V] [Fintype I] {m : ℕ}

namespace Frame
variable (S : Frame V I m)

omit [Fintype I] in
lemma rectangle (k : Colors.Groups m) (v w : V) :
    (∑ x, ∑ y, if (S.color x,S.color y) = k then S.W.w v x * S.W.w w y else 0)
      ≤ (2/(m:ℝ))*(2/(m:ℝ)) := by
  refine le_trans ?_ (mul_le_mul (S.upper v k.1) (S.upper w k.2)
    (sum_nonneg (fun y _ => S.W.nn _ _)) (by positivity))
  rw [sum_mul,sum_filter]
  refine sum_le_sum fun x _ => ?_
  by_cases h : S.color x = k.1
  · rw [ite_eq_left h,Finset.mul_sum,sum_filter]
    exact le_of_eq (sum_congr rfl fun y _ => by
      cases k; simp_all)
  · have no (y) : (S.color x,S.color y) ≠ k := fun e => h (congrArg Prod.fst e)
    simp [h,no]

lemma flag_weight (k : Colors.Groups m) (t : I) :
    (∑ a ∈ univ.filter (fun a : S.Index k => t = a.val.1.1), S.wt k a)
      ≤ 3*((2/(m:ℝ))*(2/(m:ℝ))) := by
  let f (a : Tuple V I) := if t = a.1.1 then S.ω a else 0
  rw [sum_filter]
  refine (sum_subtype (S.group k) (fun _ => Iff.rfl) f).symm.trans_le ?_
  have sub : S.group k ⊆ univ.filter (fun a => S.key a = k) :=
    fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.1⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (f := f)
    (fun a _ _ => by unfold f; split; exact S.wn _; exact le_rfl)).trans ?_
  rw [sum_filter]
  simp only [Fintype.sum_prod_type]
  rw [sum_eq_single t]
  · have h := sum_le_sum (s := (univ : Finset (Fin 3)))
      (fun i _ => S.rectangle k (S.A.tail (t,i)) (S.A.head (t,i)))
    simpa [key,f,ω, nsmul_eq_mul] using h
  · intro i _ ne
    simp [f,Ne.symm ne]
  · simp

variable {τ : ℝ}

def μ (τ : ℝ) (k) (a : S.Index k) := Colors.norm τ m * S.wt k a

lemma load (tn : 0 ≤ τ) (k : Colors.Groups m) (t : I) :
    (∑ a ∈ univ.filter (fun a : S.Index k => t = a.val.1.1), S.μ τ k a) ≤ 12*τ := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast S.many
  unfold μ
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (S.flag_weight k t)
    (by unfold Colors.norm; positivity)).trans_eq ?_
  unfold Colors.norm
  field_simp
  ring

end Frame

end Paths

end Lovasz.Nine
end

end PartNineBlock

/- Lovasz.NinePathTest -/
section PartNinePathTest

/-! # Building tests for all candidate paths using the same flag for their three edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Orientation Lovasz.Eight.Pattern Lovasz.Seven Lovasz.Seven.Marks
open Lovasz.Sample Lovasz.Simplified
namespace Paths

variable {V I : Type} [Fintype V] [Fintype I] {m : ℕ}

namespace Frame
variable (S : Frame V I m)

variable {τ Λ e A B c p η : ℝ}

/-- Finite scale requirements on the weights of the length-three tuples. -/
structure Bounds (Λ e A τ η : ℝ) : Prop where
  big : 1 ≤ τ * m
  pos : 0 < τ
  cap : 12 * τ ≤ e^2/log Λ
  small : e^2/log Λ ≤ 1
  floor : ∀ a : Tuple V I, 0 < S.ω a → Λ^(-A) ≤ Colors.norm τ m * S.ω a
  smooth : ∀ a : Tuple V I, 0 < S.ω a → ∀ v,
    (S.W.avg v a.2.1 - S.W.avg v a.2.2)^2 ≤ τ * S.W.energy v
  light : 2*η ≤ Λ^(-A)
  active : 0 ≤ η

variable {S} (g : Bounds S Λ e A τ η)
include g

omit [Fintype I] in
lemma Bounds.norm_pos : 0 < Colors.norm τ m := by
  have mp := S.many
  have tp := g.pos
  unfold Colors.norm; positivity

lemma Bounds.nn (k) (i : S.Index k) : 0 ≤ S.μ τ k i :=
  mul_nonneg g.norm_pos.le (S.inside i).2.le

lemma Bounds.upper (k) (i : S.Index k) : S.μ τ k i ≤ 1 := by
  have le := (S.load g.pos.le k i.val.1.1).trans (g.cap.trans g.small)
  exact le_trans (single_le_sum (s := univ.filter (fun a : S.Index k => i.val.1.1 = a.val.1.1)) (f := S.μ τ k)
    (fun j _ => g.nn k j) (mem_filter.mpr ⟨mem_univ _,rfl⟩)) le

def Bounds.pairs (k) : Pairs (S.Index k) V where
  W := S.W
  a i := i.val.2.1
  b i := i.val.2.2
  μ := S.μ τ k
  τ := τ
  pos := g.pos
  nn := g.nn k
  small := g.upper k

def Bounds.test (k) : Test (fun _ : I => Bool) (S.Index k) where
  Z := ⟨fun a => {a.val.1.1},fun a z => Draw.pick (z a.val.1.1),
    fun _ _ => by unfold Draw.pick; split <;> simp,
    fun a _ _ eq => congrArg Draw.pick (eq _ (mem_singleton_self _))⟩
  ell := S.μ τ k
  nn := g.nn k
  sel := fun _ => univ
  check := fun _ => ∅
  knows := fun _ _ _ _ => Iff.rfl
  separate := by simp

lemma Bounds.mean (k) (a : S.Index k) (p : ℝ) :
    E (toss p) ((g.test k).Z.obs a) = p :=
  Draw.pick_E (fun _ : I => p) a.val.1.1

lemma Bounds.inputs (k) (ps : p ≤ 1) :
    (g.test k).Inputs (toss p) (fun _ => η) (g.pairs k) Λ e := by
  refine ⟨fun _ => g.active,?_,?_,?_⟩
  · intro t
    have eq (a : S.Index k) := abs_of_nonneg (g.nn k a)
    simpa [Tests.load,test,eq] using (S.load g.pos.le k t).trans g.cap
  · intro i
    rw [g.mean]
    exact mul_le_of_le_one_right (g.nn k i) ps
  · intro i
    have le := g.light.trans (g.floor i.val (S.inside i).2)
    simpa [Test.trials,test,pairs,μ,wt] using le

end Frame

end Paths

end Lovasz.Nine
end

end PartNinePathTest

/- Lovasz.NinePathData -/
section PartNinePathData

/-! # The two aggregated quantities needed to apply the grouped walk theorem -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Orientation Lovasz.Eight.Pattern Lovasz.Seven Lovasz.Seven.Marks
open Lovasz.Sample Lovasz.Simplified
namespace Paths

variable {V I : Type} [Fintype V] [Fintype I] {m : ℕ}

namespace Frame
variable (S : Frame V I m)

variable {τ Λ e A B c p η : ℝ}
variable {S} (g : Bounds S Λ e A τ η)
include g

lemma Bounds.prices (lp : 0 < Λ)
    (room : (m:ℝ)^2 * (2*Λ^(-B)) ≤ (η/2)*Λ^(-A)) (t : I) :
    (∑ k, 2 * (g.test k).price Λ B t) ≤ η/2 := by
  have charge (k) : (g.test k).price Λ B t * Λ^(-A) ≤ Λ^(-B) := by
    let R := univ.filter (fun a : S.Index k => t = a.val.1.1)
    have eq : (g.test k).positions t = R := by ext a; simp [Test.positions,Test.trials,test,R]
    have l : (R.card:ℝ) * Λ^(-A) ≤ 1 := by
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum (fun a _ => g.floor a.val (S.inside a).2)).trans
        ((S.load g.pos.le k t).trans (g.cap.trans g.small))
    rw [Test.price,eq,mul_right_comm]
    exact mul_le_of_le_one_left (by positivity) l
  apply le_of_mul_le_mul_right _ (show 0 < Λ^(-A) by positivity)
  rw [Finset.sum_mul]
  refine le_trans (b := ∑ _k : Colors.Groups m, 2*Λ^(-B)) ?_ ?_
  · exact sum_le_sum fun k _ => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (charge k) (by norm_num)
  · simpa [Colors.Groups,pow_two] using room

lemma Bounds.cost_eq (F : V → ℝ) :
    Colors.walkCost g.pairs S.wt F = S.A.expanded S.W (fun _ => 1) F := by
  simpa only [Colors.walkCost,pairs,Pairs.grad,one_mul] using S.regroup_walk (fun _ => 1) F

lemma Bounds.diff_eq (p : ℝ) (z : I → Bool) (F : V → ℝ) :
    Colors.difference g.pairs g.test (toss p) S.wt abs z F =
      S.A.expanded S.W (fun e => paid z e - p) F := by
  unfold Colors.difference
  simp_rw [g.mean]
  simpa only [test,pairs,Pairs.grad,paid,Draw.pick,mul_assoc] using
    S.regroup_walk (fun e => paid z e - p) F

lemma Bounds.data (ps : p ≤ 1) {L : ℝ}
    (up : ∀ F, Binary F → S.A.expanded S.W (fun _ => 1) F ≤ L*S.W.energy F) :
    Colors.Data g.pairs S.W g.test (toss p) (fun _ => η) S.wt Λ e A τ L := by
  refine ⟨⟨S.color,?_⟩,fun _ => rfl,fun _ => rfl,g.big,g.norm_pos,fun _ _ => rfl,
    fun _ _ => rfl,fun k => g.inputs k ps,?_,?_,?_⟩
  · intro k a
    exact ⟨congrArg Prod.fst (S.inside a).1,congrArg Prod.snd (S.inside a).1⟩
  · intro k a
    exact g.smooth a.val (S.inside a).2
  · intro k a
    exact g.floor a.val (S.inside a).2
  · intro F bin
    rw [g.cost_eq]
    exact up F bin

end Frame

end Paths

end Lovasz.Nine
end

end PartNinePathData

/- Lovasz.TenPrice -/
section PartTenPrice

/-! # The full p² improvement in each flag budget -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten

open Lovasz.Orientation Lovasz.Eight.Pattern Lovasz.Seven Lovasz.Seven.Marks
open Lovasz.Sample Lovasz.Simplified Lovasz.Nine Lovasz.Nine.Paths

variable {V I : Type} [Fintype V] [Fintype I] {m : ℕ}
  {τ Λ e A B c p η : ℝ}

namespace Flag
variable {S : Nine.Paths.Frame V I m} (g : S.Bounds Λ e A τ η)
include g

lemma prices (r : Ten.Rates Λ e c A B p)
    (room : (m:ℝ)^2 * (p^2*Λ^(-B)) ≤ (η/2)*Λ^(-A)) (t : I) :
    (∑ k, (g.test k).price (Λ/p) B t) ≤ η/2 := by
  have lp := r.lp
  have charge (k) : (g.test k).price (Λ/p) B t * Λ^(-A) ≤ p^2 * Λ^(-B) := by
    let R := univ.filter (fun a : S.Index k => t = a.val.1.1)
    have eq : (g.test k).positions t = R := by ext a; simp [Test.positions,Test.trials,Nine.Paths.Frame.Bounds.test,R]
    have l : (R.card:ℝ) * Λ^(-A) ≤ 1 := by
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum (fun a _ => g.floor a.val (S.inside a).2)).trans
        ((S.load g.pos.le k t).trans (g.cap.trans g.small))
    rw [Test.price,eq,mul_right_comm]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg r.pos.le _) l).trans r.save
  apply le_of_mul_le_mul_right _ (show 0 < Λ^(-A) by positivity)
  rw [Finset.sum_mul]
  refine le_trans (b := ∑ _k : Colors.Groups m, p^2*Λ^(-B)) ?_ ?_
  · exact sum_le_sum fun k _ => charge k
  · simpa [Colors.Groups,pow_two] using room

end Flag

end Lovasz.Ten
end

end PartTenPrice

/- Lovasz.TenTail -/
section PartTenTail

/-! # The probability gain from the true flag mean, including separate random sublists -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten

open Lovasz.Simplified Lovasz.Selection Lovasz.Sample Lovasz.Nine
open Lovasz.Eight.Pattern Lovasz.Eight.Pattern.Model
variable {I V T : Type} [Fintype I] [Fintype V] [Fintype T]
  {Q : T → Type} [∀ t, Fintype (Q t)] {p : (t : T) → Q t → ℝ}
  {η : T → ℝ} {P : Pairs I V} {Λ e c A B ρ : ℝ}
  {Z : Test Q I} {ψ : ℝ → ℝ} {D : Model I}

theorem tail (h : Z.Inputs p η P Λ e)
    (hp : ∀ t, p t ∈ laws (Q t)) (r : Ten.Rates Λ e c A B ρ)
    (sparse : ∀ i, Z.ell i * E p (Z.Z.obs i) ≤ ρ*P.μ i) (ctrl : Cost.Control P D)
    (form : ∀ x, |ψ x| = |x|) (u) (hu : u ∈ D.patterns) :
    prob p (D.failure (Z.piece p ψ) (c*e) u) ≤ 2 * (Λ/ρ)^(-(c*D.Q u/16)) := by
  let S := univ.biUnion Z.check
  have sel (x y) (same : ∀ t ∈ S, x t = y t) : Z.sel x = Z.sel y := by
    ext i
    exact Z.knows i x y fun t ht => same t (mem_biUnion.mpr ⟨i,mem_univ _,ht⟩)
  have sep (i t) (ht : t ∈ Z.Z.use i) : t ∉ S := by
    intro m
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp m
    exact disjoint_left.mp (Z.separate i j) ht hj
  have tri := ((D.member u).mp hu).1
  have mass : P.weight u ≤ D.Q u := by
    linarith only [ctrl.2.1 u D.root,sq_nonneg (u D.root)]
  have bound (J : Finset I) : Z.Z.mass p (Z.coeff ψ u J) ≤ ρ*D.Q u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left mass r.pp.le)
    rw [Pairs.weight,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ J
    · rw [Test.coeff,ite_eq_left hi,abs_mul,abs_of_nonneg (Z.nn i),(Test.shape form (tri i)).1,
        mul_right_comm,← mul_assoc ρ]
      exact mul_le_mul_of_nonneg_right (sparse i) (sq_nonneg _)
    · rw [Test.coeff,ite_eq_right hi,abs_zero,zero_mul]
      exact mul_nonneg r.pp.le (mul_nonneg (P.nn i) (sq_nonneg _))
  have res := Z.Z.sublist_tail (C := c) hp S Z.sel (Z.coeff ψ u) sel sep r.lp r.large
    r.pp r.ps r.ep r.es (hard_two hu) (by linarith [r.cp]) (h.load_bound form tri) bound
  change prob p (fun x => c*e*(D.Q u-1) ≤ |∑ i, Z.piece p ψ x i (u i)|) ≤ _
  simpa only [Test.err] using res

end Lovasz.Ten
end

end PartTenTail

/- Lovasz.TenPatterns -/
section PartTenPatterns

/-! # Pricing hard patterns and passing to all binary cuts at the improved scale -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten

open Lovasz.Simplified Lovasz.Selection Lovasz.Sample Lovasz.Nine
open Lovasz.Eight.Pattern Lovasz.Eight.Pattern.Model
variable {I V T : Type} [Fintype I] [Fintype V] [Fintype T]
  {Q : T → Type} [∀ t, Fintype (Q t)] {p : (t : T) → Q t → ℝ}
  {η : T → ℝ} {P : Pairs I V} {Λ e c A B ρ : ℝ}
  {Z : Test Q I} {ψ : ℝ → ℝ} {D : Model I}

theorem patterns (h : Z.Inputs p η P Λ e)
    (hp : ∀ t, p t ∈ laws (Q t)) (r : Ten.Rates Λ e c A B ρ)
    (sparse : ∀ i, Z.ell i * E p (Z.Z.obs i) ≤ ρ*P.μ i) (ctrl : Cost.Control P D)
    (floor : Λ^(-A) ≤ D.δ) (form : ∀ x, |ψ x| = |x|) :
    Guaranteed p η (Z.price (Λ/ρ) B)
      (fun x => ∀ u, (∀ i, ternary (u i)) → tested (Z.piece p ψ x) u ≤ c*e*D.Q u) := by
  have zero : ψ 0 = 0 := abs_eq_zero.mp ((form 0).trans abs_zero)
  let fail := D.failure (Z.piece p ψ) (c*e)
  have tail (u) (hu : u ∈ D.patterns) := Ten.tail h hp r sparse ctrl form u hu
  have pay (t : T) :
      (∑ u : D.patterns, if t ∈ Z.used u then prob p (fail u) *
        exp (2 * ∑ j ∈ Z.used u, η j) else 0) ≤ Z.price (Λ/ρ) B t := by
    have budget : 32*(exponent D.C A + B + 2) ≤ c := by
      rw [ctrl.2.2]; exact r.budget
    refine D.trial_sum hp η fail Z.used r.pos r.big (r.floor.trans floor)
      (by linarith [r.b]) (by linarith [r.cp]) budget ?_ ?_ t (Z.positions t) (fun _ _ hit => Z.touch hit)
    · intro u hu
      refine (h.penalty ((D.member u).mp hu).1).trans ?_
      linarith only [ctrl.2.1 u D.root,sq_nonneg (u D.root)]
    · intro u hu
      exact tail u hu
  have G := Guaranteed.allow_empty hp η (Z.price (Λ/ρ) B)
    (fun u : D.patterns => Z.used u) (fun u => fail u)
    (fun u => Z.reads p zero D _ _) (fun u => (tail _ u.property).trans_lt
      (r.rare (hard_two u.property))) pay
  refine G.weaken (fun _ => le_rfl) ?_
  intro x ok u tri
  have z (i) : Z.piece p ψ x i 0 = 0 := by simp [Test.piece,zero]
  by_cases nz : u = 0
  · subst u
    simp [tested,z]
  have pos := mul_nonneg (show 0 ≤ c by linarith [r.cp]) r.ep.le
  refine (D.split_test _ z _ pos ?_ u tri nz).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ zero_le_one) pos)
  intro v tern ne hard
  have mem := (D.member v).mpr ⟨tern,ne,hard⟩
  exact (lt_of_not_ge (ok ⟨v,mem⟩)).le


theorem cuts (h : Z.Inputs p η P Λ e) (hp : ∀ t, p t ∈ laws (Q t))
    (r : Ten.Rates Λ e c A B ρ)
    (sparse : ∀ i, Z.ell i * E p (Z.Z.obs i) ≤ ρ*P.μ i) (g : Cost.Smooth P) (low : ∀ i, Λ^(-A) ≤ P.μ i)
    {ψ : ℝ → ℝ} (form : ∀ x, |ψ x| = |x|) :
    Guaranteed p η (Z.price (Λ/ρ) B) (Z.Cut p P ψ (c*e)) := by
  have pos := mul_nonneg (show 0 ≤ c by linarith [r.cp]) r.ep.le
  have lp := r.lp
  cases isEmpty_or_nonempty I with
  | inl empty =>
    refine ⟨Empty,inferInstance,fun _ => ∅,fun _ _ => False,by simp,by simp,?_,?_⟩
    · intro t
      simp only [sum_empty,Finset.univ_eq_empty]
      unfold Test.price
      have := r.pp
      positivity
    · intro x _ F _
      have w := P.weight_nn (P.grad F)
      have b := Cost.residual_nn P F
      have e := mul_nonneg P.pos.le (P.W.energy_nonneg F)
      rw [Test.deviation_eq]
      simp only [tested,Finset.univ_eq_empty,sum_empty,abs_zero]
      exact mul_nonneg pos (add_nonneg w (mul_nonneg (by norm_num) (add_nonneg e b)))
  | inr ne =>
    obtain ⟨i⟩ := ne
    obtain ⟨D,_,delta,_,ctrl⟩ := Cost.make_model P g i (by positivity) low (le_refl 2)
    refine (Ten.patterns h hp r sparse ctrl delta.ge form).weaken (fun t => le_rfl) ?_
    intro x all F bin
    rw [Test.deviation_eq]
    exact (all _ (Test.ternary_grad P bin)).trans
      (mul_le_mul_of_nonneg_left (Cost.gradient P ctrl F) pos)

end Lovasz.Ten
end

end PartTenPatterns

/- Lovasz.NinePathMetric -/
section PartNinePathMetric

/-! # Verifying the tuple weight and smoothing bounds from the graph metric -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Orientation Lovasz.Eight.Pattern Lovasz.Seven Lovasz.Seven.Marks
open Lovasz.Sample Lovasz.Simplified
namespace Paths

variable {V I : Type} [Fintype V] [Fintype I] {m : ℕ}

namespace Frame
variable (S : Frame V I m)

variable {τ Λ e A B c p η : ℝ}

open SimpleGraph Lovasz.Metric
variable {G : SimpleGraph V} {d : ℝ}

omit [Fintype I] in
theorem of_metric (good : Good G d S.W) (low : Metric.Seven.Low G d S.W)
    (edges : ∀ j, G.Adj (S.A.tail j) (S.A.head j)) (dp : 0 < d)
    (big : 1 ≤ τ * m) (pos : 0 < τ) (cap : 12*τ ≤ e^2/log Λ) (small : e^2/log Λ ≤ 1)
    (floor : Λ^(-A) ≤ Colors.norm τ m * ((1/(2*d))*(1/(2*d))))
    (tight : 36*d^(-(1:ℝ)/2) ≤ τ)
    (light : 2*η ≤ Λ^(-A)) (active : 0 ≤ η) :
    S.Bounds Λ e A τ η := by
  have ends (a : Tuple V I) (nz : 0 < S.ω a) :
      G.Adj (S.A.tail a.1) a.2.1 ∧ G.Adj (S.A.head a.1) a.2.2 := by
    constructor
    · by_contra no
      simp [ω,good.supp _ _ no] at nz
    · by_contra no
      simp [ω,good.supp _ _ no] at nz
  refine ⟨big,pos,cap,small,?_,?_,light,active⟩
  · intro a ha
    obtain ⟨u,v⟩ := ends a ha
    exact floor.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (good.lower _ _ u) (good.lower _ _ v) (by positivity) (S.W.nn ..))
      (by unfold Colors.norm; positivity))
  · intro a ha v
    obtain ⟨l,r⟩ := ends a ha
    let x := S.W.avg v a.2.1
    let y := S.W.avg v (S.A.tail a.1)
    let z := S.W.avg v (S.A.head a.1)
    let t := S.W.avg v a.2.2
    have chain : (x-t)^2 ≤ 3*((y-x)^2 + (y-z)^2 + (z-t)^2) := by
      linarith only [sq_nonneg ((x-y)-(y-z)),sq_nonneg ((y-z)-(z-t)),sq_nonneg ((x-y)-(z-t))]
    unfold x y z t at chain
    linarith only [chain,low _ _ l v,low _ _ (edges a.1) v,low _ _ r v,
      mul_le_mul_of_nonneg_right tight (S.W.energy_nonneg v)]

end Frame

end Paths

end Lovasz.Nine
end

end PartNinePathMetric

/- Lovasz.NinePaid -/
section PartNinePaid

/-! # Using all three flagged edges to bound variation before conflict deletion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Orientation Lovasz.Eight.Pattern Lovasz.Seven Lovasz.Seven.Marks
open Lovasz.Sample Lovasz.Simplified
namespace Paths

variable {V I : Type} [Fintype V] [Fintype I] {m : ℕ}

namespace Frame
variable (S : Frame V I m)

variable {τ Λ e A B c p η : ℝ}
variable {S} (g : Bounds S Λ e A τ η)
include g

theorem Bounds.guarantee (r : Nine.Rates Λ e c A B)
    (pn : 0 ≤ p) (ps : p ≤ 1)
    (room : (m:ℝ)^2 * (2*Λ^(-B)) ≤ (η/2)*Λ^(-A))
    {degree cost fee : ℝ} (dn : 0 ≤ degree)
    (cap : ∀ x, S.A.mass (fun _ => 1) x ≤ degree)
    (base : ∀ F, Binary F → S.A.tv (fun _ => 1) F ≤ cost * S.W.energy F)
    (budget : p*(cost+2*degree)+c*e*(cost+2*degree+160) ≤ fee) :
    Guaranteed (toss p) (fun _ => η) (fun _ => η/2)
      (fun z => ∀ F, Binary F → S.A.tv (paid z) (S.W.avg F) ≤ fee*S.W.energy F) := by
  have up (F) (b : Binary F) :
      S.A.expanded S.W (fun _ => 1) F ≤ (cost+2*degree)*S.W.energy F := by
    rw [add_mul]
    exact (walkcost_upper S.W S.A (fun _ => zero_le_one) dn cap b).trans
      (add_le_add (base F b) le_rfl)
  have both := (g.data ps up).guarantee (law pn ps) r le_rfl
  refine both.weaken (g.prices r.lp room) ?_
  intro z ok F b
  have h := (le_abs_self _).trans (ok.2 F b)
  have eq : S.A.expanded S.W (fun a => paid z a - p) F =
      S.A.expanded S.W (paid z) F - p * S.A.expanded S.W (fun _ => 1) F := by
    simp only [Orientation.expanded,one_mul,sub_mul,sum_sub_distrib,Finset.mul_sum]
  rw [g.diff_eq,eq] at h
  refine (walkcost_lower S.W S.A (paid_nn z) F).trans ?_
  linarith only [h,mul_le_mul_of_nonneg_left (up F b) pn,
    mul_le_mul_of_nonneg_right budget (S.W.energy_nonneg F)]

end Frame

structure Supply (R : Weight V) (D : Orientation V (I × Fin 3)) (p η fee : ℝ) where
  m : ℕ
  frame : Frame V I m
  weight : frame.W = R
  edges : frame.A = D
  Λ : ℝ
  e : ℝ
  A : ℝ
  B : ℝ
  τ : ℝ
  c : ℝ
  rates : Nine.Rates Λ e c A B
  bounds : frame.Bounds Λ e A τ η
  room : (m:ℝ)^2 * (2*Λ^(-B)) ≤ (η/2)*Λ^(-A)
  degree : ℝ
  cost : ℝ
  dn : 0 ≤ degree
  cap : ∀ x, D.mass (fun _ => 1) x ≤ degree
  base : ∀ F, Binary F → D.tv (fun _ => 1) F ≤ cost * R.energy F
  budget : p*(cost+2*degree)+c*e*(cost+2*degree+160) ≤ fee

theorem Supply.guarantee {R : Weight V} {D : Orientation V (I × Fin 3)}
    {p η fee : ℝ} (T : Supply R D p η fee) (pn : 0 ≤ p) (ps : p ≤ 1) :
    Guaranteed (toss p) (fun _ => η) (fun _ => η/2)
      (fun z => ∀ F, Binary F → D.tv (paid z) (R.avg F) ≤ fee*R.energy F) := by
  rcases T with ⟨m,frame,ew,ed,Λ,e,A,B,τ,c,rates,bounds,room,deg,cost,dn,cap,base,budget⟩
  subst R D
  exact bounds.guarantee rates pn ps room dn cap base budget

end Paths

end Lovasz.Nine
end

end PartNinePaid

/- Lovasz.TenPaid -/
section PartTenPaid

/-! # One round of rare flags controls the three edges of each candidate path -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten

open Lovasz.Orientation Lovasz.Eight.Pattern Lovasz.Seven Lovasz.Seven.Marks
open Lovasz.Sample Lovasz.Simplified Lovasz.Nine Lovasz.Nine.Paths

variable {V I : Type} [Fintype V] [Fintype I] {m : ℕ}
  {τ Λ e A B c p η : ℝ}

namespace Flag
variable {S : Nine.Paths.Frame V I m} (g : S.Bounds Λ e A τ η)
include g

theorem guarantee (r : Ten.Rates Λ e c A B p)
    (room : (m:ℝ)^2 * (p^2*Λ^(-B)) ≤ (η/2)*Λ^(-A))
    {degree cost fee : ℝ} (dn : 0 ≤ degree)
    (cap : ∀ x, S.A.mass (fun _ => 1) x ≤ degree)
    (base : ∀ F, Binary F → S.A.tv (fun _ => 1) F ≤ cost * S.W.energy F)
    (budget : p*(cost+2*degree)+c*e*(cost+2*degree+160) ≤ fee) :
    Guaranteed (toss p) (fun _ => η) (fun _ => η/2)
      (fun z => ∀ F, Binary F → S.A.tv (paid z) (S.W.avg F) ≤ fee*S.W.energy F) := by
  have up (F) (b : Binary F) :
      S.A.expanded S.W (fun _ => 1) F ≤ (cost+2*degree)*S.W.energy F := by
    rw [add_mul]
    exact (walkcost_upper S.W S.A (fun _ => zero_le_one) dn cap b).trans
      (add_le_add (base F b) le_rfl)
  have pn := r.pp.le
  have data := g.data r.ps up
  have sparse (k) (a : S.Index k) :
      (g.test k).ell a * E (toss p) ((g.test k).Z.obs a) ≤ p*(g.pairs k).μ a := by
    rw [g.mean,mul_comm]
    exact le_rfl
  have each (k) := Ten.cuts (data.inputs k) (law pn r.ps) r (sparse k) (data.smooth k)
    (data.low k) (ψ := abs) abs_abs
  refine (Guaranteed.family univ _ _ each).weaken (prices g r room) ?_
  intro z ok F b
  have nonneg := mul_nonneg (show 0 ≤ c by linarith [r.cp]) r.ep.le
  have h := (le_abs_self _).trans (data.merge nonneg le_rfl z
    (ψ := abs) (fun k => ok k (mem_univ _)) F b)
  have eq : S.A.expanded S.W (fun a => paid z a - p) F =
      S.A.expanded S.W (paid z) F - p * S.A.expanded S.W (fun _ => 1) F := by
    simp only [Orientation.expanded,one_mul,sub_mul,sum_sub_distrib,Finset.mul_sum]
  rw [g.diff_eq,eq] at h
  refine (walkcost_lower S.W S.A (paid_nn z) F).trans ?_
  linarith only [h,mul_le_mul_of_nonneg_left (up F b) pn,
    mul_le_mul_of_nonneg_right budget (S.W.energy_nonneg F)]

end Flag

structure Supply (R : Weight V) (D : Orientation V (I × Fin 3)) (p η fee : ℝ) where
  m : ℕ
  frame : Nine.Paths.Frame V I m
  weight : frame.W = R
  edges : frame.A = D
  Λ : ℝ
  e : ℝ
  A : ℝ
  B : ℝ
  τ : ℝ
  c : ℝ
  rates : Ten.Rates Λ e c A B p
  bounds : frame.Bounds Λ e A τ η
  room : (m:ℝ)^2 * (p^2*Λ^(-B)) ≤ (η/2)*Λ^(-A)
  degree : ℝ
  cost : ℝ
  dn : 0 ≤ degree
  cap : ∀ x, D.mass (fun _ => 1) x ≤ degree
  base : ∀ F, Binary F → D.tv (fun _ => 1) F ≤ cost * R.energy F
  budget : p*(cost+2*degree)+c*e*(cost+2*degree+160) ≤ fee

theorem Supply.guarantee {R : Weight V} {D : Orientation V (I × Fin 3)}
    {p η fee : ℝ} (T : Supply R D p η fee) :
    Guaranteed (toss p) (fun _ => η) (fun _ => η/2)
      (fun z => ∀ F, Binary F → D.tv (paid z) (R.avg F) ≤ fee*R.energy F) := by
  rcases T with ⟨m,frame,ew,ed,Λ,e,A,B,τ,c,rates,bounds,room,deg,cost,dn,cap,base,budget⟩
  subst R D
  exact Flag.guarantee bounds rates room dn cap base budget

end Lovasz.Ten
end

end PartTenPaid

/- Lovasz.SevenMarks -/
section PartSevenMarks

/-! # Choosing ordinary cuts from local test events, with one insertion in the seventh draft -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Seven.Marks

open Real Lovasz.Simplified Lovasz.Unified Lovasz.Six Lovasz.Orientation
variable {V W Ω : Type} [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

open Lovasz.Six.Cuts
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C]
  {Γ : SimpleGraph W} {orig : Γ →g G} {P : Pool orig} {R : Weight W} {h : ℕ} {p η : ℝ}

structure Data (P : Pool orig) (R : Weight W) (d h : ℕ) (I B C : Type) [Fintype I] [Fintype B] [Fintype C] where
  walk : Steps B I
  tree : walk.Tree h
  roots : I → Bool → P.selected
  x : I → W
  y : I → W
  inside : ∀ i b, roots i b ∈ P.ordinary
  neg : ∀ i, P.sign (roots i false) = -1
  pos : ∀ i, P.sign (roots i true) = 1
  opp : ∀ i, P.block (roots i false) ≠ P.block (roots i true)
  q : ℕ
  L : ℕ
  uses : ∀ x, (touches roots x).card ≤ q
  size : ∀ b, (members P.ordinary P.block b).card ≤ L
  one : 1 ≤ h
  p : ℝ
  η : ℝ
  rates : Rates h (2*(q*L)) p η
  tests : WalkTests R (pathEdges (fun i b => (roots i b).val) x y) C d p η
  large : 4 ≤ scale d
  zone : Charge Subtype.val P.sign R P.zone d 2800

namespace Data
variable (D : Data P R d h I B C)

def blocks (i : I) (b : Bool) := P.block (D.roots i b)

lemma small (i : I) : (near D.blocks i).card ≤ 2*(D.q*D.L) := by
  have count (b) := links_bound D.roots P.block P.ordinary D.inside D.uses D.size b
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (count _) (count _))

def Hits (M : Set I) := ∀ b, ∃ i ∈ D.walk.last (h-1) b, i ∈ M
def Separate (M : Set I) :=
  Function.Injective (fun v : M × Bool => P.block (D.roots v.1.val v.2))

theorem select :
    ∃ M : Set I, D.Hits M ∧ D.Separate M ∧ P.Eligible (chosen M D.roots) ∧
      Charge Subtype.val P.sign R (chosen M D.roots) d 2900 := by
  obtain ⟨long,times⟩ := D.walk.list_bounds D.one D.tree.split
  obtain ⟨z,hit,sep,ok⟩ := Marks.choose D.blocks D.rates D.small D.opp
    (D.walk.last (h-1)) long times D.tests.tests
  let M := marked D.blocks z
  exact ⟨M,hit,sep,eligible P M D.roots D.inside D.neg D.pos sep,
    selected_cost P M D.roots D.x D.y z (fun _ hi => flagged D.blocks z hi)
      D.neg D.pos sep (D.tests.bound D.rates.pos.le z ok)⟩

/-- The variable links and alternating matchings must produce the forest
for every allowed set of demand-two vertices in the zone. -/
def Completion : Prop :=
  ∀ M : Set I, D.Hits M → D.Separate M →
    ∀ Z : Set P.selected, chosen M D.roots ⊆ Z → Z ⊆ P.zone →
    (∀ F, Binary F → |2 * chargeSet P.sign (P.zone \ Z) (R.avg F ∘ Subtype.val)| ≤
      priceAt d 2799 * R.energy F) →
    Nonempty (Forest (Γ.induce P.selected) Zᶜ (chosen M D.roots))

theorem cover (finish : D.Completion) : RootCovering P R d := by
  obtain ⟨M,hit,sep,el,sg⟩ := D.select
  exact ⟨_,el,sg,fun Z inside sub del =>
    finish M hit sep Z inside sub (insertion D.large _ sub D.zone del)⟩

end Data

open Filter

def ConstructionFromMarks : Prop :=
  ∀ k : ℕ, ∀ᶠ d : ℕ in atTop, ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (Γ T : SimpleGraph W) (orig : Γ →g G) (U : Set V) (R : Weight W),
    Seven.Prepared G Γ T orig U R d k →
      ∃ (P : Pool orig) (I B C : Type) (_ : Fintype I) (_ : Fintype B) (_ : Fintype C)
        (h : ℕ) (D : Data P R d h I B C), D.Completion ∧ Seven.Access P R d

theorem construction (build : ConstructionFromMarks) : Seven.Construction := by
  intro k
  filter_upwards [build k] with d step V W fv fw G Γ T orig U R prepared
  obtain ⟨P,I,B,C,fi,fb,fc,h,D,finish,access⟩ := step V W G Γ T orig U R prepared
  exact ⟨P,D.cover finish,access⟩

theorem main_of_marks (build : ConstructionFromMarks) : MainStatement :=
  Seven.main_of_construction (construction build)

end Lovasz.Seven.Marks
end

end PartSevenMarks

/- Lovasz.TenMarks -/
section PartTenMarks

/-! # Hitting the long lists and paying for roots with one round of flags -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten

open SimpleGraph Lovasz.Simplified Lovasz.Unified Lovasz.Six Lovasz.Orientation
variable {V W Ω : Type} [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

open Lovasz.Six.Cuts Lovasz.Seven Lovasz.Seven.Marks
variable {I B : Type} [Fintype I] [Fintype B]
  {Γ : SimpleGraph W} {orig : Γ →g G} {P : Pool orig} {R : Weight W} {h : ℕ} {p η : ℝ}

structure Data (P : Pool orig) (R : Weight W) (d h : ℕ) (I B : Type) [Fintype I] [Fintype B] where
  walk : Steps B I
  tree : walk.Tree h
  roots : I → Bool → P.selected
  x : I → W
  y : I → W
  inside : ∀ i b, roots i b ∈ P.ordinary
  neg : ∀ i, P.sign (roots i false) = -1
  pos : ∀ i, P.sign (roots i true) = 1
  opp : ∀ i, P.block (roots i false) ≠ P.block (roots i true)
  q : ℕ
  L : ℕ
  uses : ∀ x, (touches roots x).card ≤ q
  size : ∀ b, (members P.ordinary P.block b).card ≤ L
  one : 1 ≤ h
  p : ℝ
  η : ℝ
  rates : Seven.Marks.Rates h (2*(q*L)) p η
  supply : Ten.Supply R (pathEdges (fun i b => (roots i b).val) x y) p η (priceAt d 2900)
  large : 4 ≤ scale d
  zone : Charge Subtype.val P.sign R P.zone d 2800

namespace Data
variable (D : Data P R d h I B)

def blocks (i : I) (b : Bool) := P.block (D.roots i b)

lemma small (i : I) : (near D.blocks i).card ≤ 2*(D.q*D.L) := by
  have count (b) := links_bound D.roots P.block P.ordinary D.inside D.uses D.size b
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (count _) (count _))

def Hits (M : Set I) := ∀ b, ∃ i ∈ D.walk.last (h-1) b, i ∈ M
def Separate (M : Set I) :=
  Function.Injective (fun v : M × Bool => P.block (D.roots v.1.val v.2))

theorem select :
    ∃ M : Set I, D.Hits M ∧ D.Separate M ∧ P.Eligible (chosen M D.roots) ∧
      Charge Subtype.val P.sign R (chosen M D.roots) d 2900 := by
  obtain ⟨long,times⟩ := D.walk.list_bounds D.one D.tree.split
  obtain ⟨C,fc,uses,bad,dep,ne,pay,ok⟩ := D.supply.guarantee
  have cost (i : I) : (∑ c, if i ∈ uses c then
      Selection.prob (toss D.p) (bad c) * exp (2*D.η*(uses c).card) else 0) ≤ D.η/2 := by
    simpa only [sum_const,nsmul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using pay i
  let T : Other I C D.p D.η := ⟨bad,uses,dep,ne,cost⟩
  obtain ⟨z,hit,sep,avoid⟩ := Seven.Marks.choose D.blocks D.rates D.small D.opp
    (D.walk.last (h-1)) long times T
  let M := marked D.blocks z
  exact ⟨M,hit,sep,eligible P M D.roots D.inside D.neg D.pos sep,
    selected_cost P M D.roots D.x D.y z (fun _ hi => flagged D.blocks z hi)
      D.neg D.pos sep (ok z avoid)⟩

/-- The variable links and alternating matchings must produce the forest
for every allowed set of demand-two vertices in the zone. -/
def Completion : Prop :=
  ∀ M : Set I, D.Hits M → D.Separate M →
    ∀ Z : Set P.selected, chosen M D.roots ⊆ Z → Z ⊆ P.zone →
    (∀ F, Binary F → |2 * chargeSet P.sign (P.zone \ Z) (R.avg F ∘ Subtype.val)| ≤
      priceAt d 2799 * R.energy F) →
    Nonempty (Forest (Γ.induce P.selected) Zᶜ (chosen M D.roots))

theorem cover (finish : D.Completion) : RootCovering P R d := by
  obtain ⟨M,hit,sep,el,sg⟩ := D.select
  exact ⟨_,el,sg,fun Z inside sub del =>
    finish M hit sep Z inside sub (insertion D.large _ sub D.zone del)⟩

end Data

open Filter

def ConstructionFromMarks : Prop :=
  ∀ k : ℕ, ∀ᶠ d : ℕ in atTop, ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (Γ T : SimpleGraph W) (orig : Γ →g G) (U : Set V) (R : Weight W),
    Seven.Prepared G Γ T orig U R d k →
      ∃ (P : Pool orig) (I B : Type) (_ : Fintype I) (_ : Fintype B)
        (h : ℕ) (D : Data P R d h I B), D.Completion ∧ Seven.Access P R d

theorem construction (build : ConstructionFromMarks) : Seven.Construction := by
  intro k
  filter_upwards [build k] with d step V W fv fw G Γ T orig U R prepared
  obtain ⟨P,I,B,fi,fb,h,D,finish,access⟩ := step V W G Γ T orig U R prepared
  exact ⟨P,D.cover finish,access⟩

theorem main_of_marks (build : ConstructionFromMarks) : MainStatement :=
  Seven.main_of_construction (construction build)

end Lovasz.Ten
end

end PartTenMarks

/- Lovasz.VistaFlags -/
section PartVistaFlags

/-! # Choosing isolated marks by one round of joint flag tests -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable (O : Offers p s L a)
open Lovasz.Sample Lovasz.Simplified
open TableOfBands Lovasz.Six.Cuts Lovasz.Seven.Marks
variable (A₀ : Assignment J p j s D a)

def candidates := pathEdges (C.root H O) (fun i => C.point H i false) (fun i => C.point H i true)

def Tests (k : ℕ) :=
  ∃ pr η : ℝ, Seven.Marks.Rates k (2*(q*Six.maxOrder a)) pr η ∧
    Nonempty (Lovasz.Ten.Supply R (C.candidates H O) pr η (1/scale d^2500))

theorem choose_flags (big : 8 ≤ k) (ok : C.Safe k) (test : C.Tests H O k) :
    ∃ (M : Set (C.Link H)) (sep : C.Isolated H O A₀ M),
      C.ListsHit H M big ok ∧ Affordable (C.pairs H O A₀ M sep).matched R d := by
  obtain ⟨pr,η,rates,⟨supply⟩⟩ := test
  obtain ⟨long,times⟩ := (C.ordinary H big ok).counts
  obtain ⟨I,fi,uses,bad,dep,ne,pay,good⟩ := supply.guarantee
  let T : Other (C.Link H) I pr η := ⟨bad,uses,dep,ne,by
    intro i
    simpa only [sum_const,nsmul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using pay i⟩
  obtain ⟨z,hit,sep,avoid⟩ := Seven.Marks.choose (C.block H O A₀) rates
    (C.conflict_bound H O A₀) (C.distinct H O A₀)
    ((C.ordinary H big ok).steps.last (k-1)) long times T
  let M := marked (C.block H O A₀) z
  refine ⟨M,sep,hit,?_⟩
  intro f bin
  exact (paths_cost (C.root H O) (fun i => C.point H i false) (fun i => C.point H i true)
    z M (fun _ hi => flagged (C.block H O A₀) z hi) (R.avg f)).trans (good z avoid f bin)

include O H in
theorem selection (E : Star p j s (D.idx true)) (big : 8 ≤ k)
    (bound : Six.maxOrder a ≤ 2^k) (ok : C.Safe k) (test : C.Tests H O k) :
    P.Selection A₀ E := by
  obtain ⟨M,sep,hit,cost⟩ := C.choose_flags H O A₀ big ok test
  exact ⟨k,C,big,bound,ok,C.markable H O A₀ M sep E big ok hit cost⟩

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaFlags

/- Lovasz.VistaVariation -/
section PartVistaVariation

/-! # Comparing raw and averaged tests on paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample Lovasz.Seven.Marks
variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
  {G H Γ : SimpleGraph V} {R : Weight V} {S T : Finset V}
  {σ : V → ℝ} {a d D Λ t b B : ℝ} {f : V → ℝ}
namespace Charges

lemma tv_center (A : Orientation V E) (cap : ∀ x, A.mass (fun _ => 1) x ≤ B)
    (bin : Binary f) : A.tv (fun _ => 1) f ≤
    A.tv (fun _ => 1) (R.avg f) + B*(2*R.energy f) := by
  let δ := fun x => |f x - R.avg f x|
  have cost : ∑ x, A.mass (fun _ => 1) x * δ x ≤ B * (2*R.energy f) := by
    rw [← R.gap_binary bin,Weight.gap,Finset.mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (cap x) (abs_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl cost)
  rw [← A.sum_endpoints]
  unfold Orientation.tv
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  let x := A.tail e
  let y := A.head e
  simp only [one_mul]
  change |f x-f y| ≤ |R.avg f x-R.avg f y| + (|f x-R.avg f x| + |f y-R.avg f y|)
  linarith only [abs_sub_le (f x) (R.avg f x) (f y),abs_sub_le (R.avg f x) (R.avg f y) (f y),
    abs_sub_comm (R.avg f y) (f y)]

lemma cost_union (G H : SimpleGraph V) (f : V → ℝ) :
    edgeCost (G ⊔ H) f ≤ edgeCost G f + edgeCost H f := by
  unfold edgeCost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have nn : 0 ≤ gap f x y := abs_nonneg _
  simp only [sup_adj]
  by_cases a : G.Adj x y <;> by_cases b : H.Adj x y <;> simp [a,b,nn]

end Charges

end Lovasz.Ten.Layers
end

end PartVistaVariation

/- Lovasz.VistaFlagMass -/
section PartVistaFlagMass

/-! # Upper bound on incidence of all candidate paths at a single vertex -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample Lovasz.Seven.Marks
variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
  {G H Γ : SimpleGraph V} {R : Weight V} {S T : Finset V}
  {σ : V → ℝ} {a d D Λ t b B : ℝ} {f : V → ℝ}
namespace Charges

omit [Fintype V] in
lemma point_hits (x : I → V) (a : Function.Injective x) (v : V) :
    (∑ i, if x i = v then (1:ℝ) else 0) ≤ 1 := by
  by_cases m : ∃ i, x i = v
  · obtain ⟨i,rfl⟩ := m
    simp [a.eq_iff]
  simp [not_exists.mp m]

omit [Fintype V] in
lemma root_hits (r : I → Bool → V) {q : ℕ} (uses : ∀ v, (Six.Cuts.touches r v).card ≤ q)
    (b : Bool) (v : V) : (∑ i, if r i b = v then (1:ℝ) else 0) ≤ q := by
  have sub : (univ.filter fun i => r i b = v) ⊆ Six.Cuts.touches r v := by
    intro i a
    exact mem_filter.mpr ⟨mem_univ _,b,(mem_filter.mp a).2⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr ((card_le_card sub).trans (uses v))

lemma path_mass (r : I → Bool → V) (x y : I → V)
    (one : Function.Injective x) (two : Function.Injective y)
    {q : ℕ} (uses : ∀ v, (Six.Cuts.touches r v).card ≤ q) (v : V) :
    (pathEdges r x y).mass (fun _ => 1) v ≤ 2*q+4 := by
  let g := fun u => if u = v then (1:ℝ) else 0
  have h := (pathEdges r x y).sum_endpoints (fun _ => 1) g
  have u (f : V → ℝ) : (∑ z, f z * g z) = f v := by simp [g]
  rw [u, Fintype.sum_prod_type] at h
  rw [← h]
  simp only [Fin.sum_univ_succ,pathEdges,Fin.succ_zero_eq_one,one_mul]
  have a := point_hits x one v
  have b := point_hits y two v
  have c := root_hits r uses true v
  have d := root_hits r uses false v
  simp [g,sum_add_distrib] at a b c d ⊢
  norm_cast
  omega

end Charges

end Lovasz.Ten.Layers
end

end PartVistaFlagMass

/- Lovasz.VistaUnitCost -/
section PartVistaUnitCost

/-! # Summing the candidate costs without counting an edge twice per endpoint -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample Lovasz.Seven.Marks
variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
  {G H Γ : SimpleGraph V} {R : Weight V} {S T : Finset V}
  {σ : V → ℝ} {a d D Λ t b B : ℝ} {f : V → ℝ}
namespace Charges

lemma choice_cost {P : Chains.Proposal Γ R σ S T a d D Λ t}
    (C : P.Choice) (bin : Binary f) : edgeCost C.edges (R.avg f) ≤ 200*D*t*R.energy f := by
  obtain ⟨x,y,l,r,h⟩ := C.support
  refine (cost_mono h _).trans ((cost_union _ _ _).trans ?_)
  rw [edgeCost_eq,edgeCost_eq]
  linarith only [P.left.linkenergy P.rate l bin,P.right.linkenergy P.rate r bin]

lemma individual {P : Chains.Proposal Γ R σ S T a d D Λ t}
    (C : P.Choice) (bin : Binary f) : edgeCost C.edges (R.avg f) ≤ 200*D*R.energy f := by
  have nn := P.rate.pos
  exact (choice_cost C bin).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) P.left.row.ts) (R.energy_nonneg f))

lemma single_charge (x y : I → V) (inj : Function.Injective x)
    (used : ∀ i, G.Adj (x i) (y i)) (f : V → ℝ) :
    (∑ i, |f (x i)-f (y i)|) ≤ edgeCost G f := by
  let c (u : V) := ∑ v, travel G f u v
  have sub : (∑ i, c (x i)) ≤ ∑ u, c u := by
    rw [← sum_image inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      sum_nonneg fun _ _ => travel_nn _ _ _ _)
  refine le_trans (sum_le_sum ?_) sub
  intro i _
  calc
    _ = travel G f (x i) (y i) := (ite_eq_left (used i)).symm
    _ ≤ c (x i) := single_le_sum (f := fun v => travel G f (x i) v)
      (fun _ _ => travel_nn _ _ _ _) (mem_univ _)

lemma path_tv (r : I → Bool → V) (x y : I → V) (f : V → ℝ)
    (one : Function.Injective x) (two : Function.Injective y)
    (left : ∀ i, G.Adj (y i) (r i true)) (right : ∀ i, G.Adj (x i) (r i false))
    (middle : ∀ i, H.Adj (y i) (x i)) :
    (pathEdges r x y).tv (fun _ => 1) f ≤ 2*edgeCost G f + edgeCost H f := by
  unfold Orientation.tv
  rw [Fintype.sum_prod_type]
  simp [pathEdges,Orientation.grad,Fin.sum_univ_succ,Finset.sum_add_distrib]
  have a := single_charge y (fun i => r i true) two left f
  have b := single_charge x (fun i => r i false) one right f
  have c := single_charge y x two middle f
  have eq (i) := abs_sub_comm (f (y i)) (f (r i true))
  simp_rw [eq] at a
  linarith only [a,b,c]

end Charges

end Lovasz.Ten.Layers
end

end PartVistaUnitCost

/- Lovasz.VistaOfferCost -/
section PartVistaOfferCost

/-! # Summing costs over the first matchings and the ordinary pool proposals -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable (O : Offers p s L a)
open TableOfBands Lovasz.Six.Cuts Lovasz.Seven.Marks
variable (A₀ : Assignment J p j s D a)
variable {f : V → ℝ}
open Charges

lemma class_count : Fintype.card L.Class ≤ q := by
  rw [Fintype.card_coe]
  exact (card_le_univ _).trans (Fintype.card_fin _).le

include cnt in
lemma chain_count (big : 81 ≤ scale d) : Fintype.card (Option (Row d)) ≤ q := by
  have b : 81 ≤ sizeD d := by unfold scale at big; exact_mod_cast big
  have sub : Fintype.card (Slot d) ≤ ∑ i, take d q i := by
    simpa using (sum_le_sum (s := univ) (f := fun _ => (1:ℕ)) (g := take d q)
      fun i _ => Nat.mul_pos (factor_range b i).1 (budget big cnt).1)
  rw [taken,card_slots] at sub
  have a := (budget big cnt).2.2.2
  rw [Fintype.card_option,Fintype.card_fin]
  omega

lemma offer_cost (bin : Binary f) :
    edgeCost (Trees.unite fun i => (O.choice i).edges) (R.avg f) ≤
      q * (200*scale d*R.energy f) := by
  refine (Trees.unite_cost _ _).trans ((sum_le_sum (fun i _ =>
    individual (O.choice i) bin)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have dn : 0 ≤ scale d := Nat.cast_nonneg _
  have nn := R.energy_nonneg f
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (class_count (L := L))) (by positivity)

include cnt in
lemma first_cost (big : 81 ≤ scale d) (bin : Binary f) :
    edgeCost (Trees.unite fun c => (C.first c).edges) (R.avg f) ≤
      q * (200*scale d*R.energy f) := by
  refine (Trees.unite_cost _ _).trans ((sum_le_sum (fun i _ =>
    individual (C.first i) bin)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have nn := R.energy_nonneg f
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (chain_count cnt big)) (by positivity)

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaOfferCost

/- Lovasz.VistaCandidateCost -/
section PartVistaCandidateCost

/-! # Actual degree and cut tests for the family of candidate triples -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable (O : Offers p s L a)
open TableOfBands Lovasz.Six.Cuts Lovasz.Seven.Marks
variable (A₀ : Assignment J p j s D a)
variable {f : V → ℝ}
open Charges

lemma point_one (b : Bool) : Function.Injective fun i => C.point H i b := by
  intro i j eq
  have h : (i,b) = (j,b) := C.point_inj H eq
  exact congrArg Prod.fst h

lemma load (x : V) : (C.candidates H O).mass (fun _ => 1) x ≤ 2*q+4 :=
  path_mass (C.root H O) _ _ (C.point_one H false) (C.point_one H true)
    (C.touches_bound H O) x

include cnt in
lemma avg_cost (big : 81 ≤ scale d) (bin : Binary f) :
    (C.candidates H O).tv (fun _ => 1) (R.avg f) ≤
      600*q*scale d*R.energy f := by
  let K := Trees.unite fun i => (O.choice i).edges
  let T := Trees.unite fun c => (C.first c).edges
  have endpt (b : Bool) (i : C.Link H) : K.Adj (C.point H i b) (C.root H O i b) :=
    ⟨_,(C.offered H O i b).symm⟩
  have mid (i : C.Link H) : T.Adj (C.point H i true) (C.point H i false) :=
    ⟨_,(C.pick H i).physical.symm⟩
  refine (path_tv (C.root H O) _ _ (R.avg f) (C.point_one H false) (C.point_one H true)
    (endpt true) (endpt false) mid).trans ?_
  have l : edgeCost K (R.avg f) ≤ _ := offer_cost O bin
  have r : edgeCost T (R.avg f) ≤ _ := C.first_cost cnt big bin
  linarith only [l,r]

include cnt in
theorem all_cost (big : 81 ≤ scale d) (bin : Binary f) :
    (C.candidates H O).tv (fun _ => 1) f ≤
      (600*q*scale d+2*(2*q+4))*R.energy f := by
  refine (tv_center (R := R) _ (C.load H O) bin).trans ?_
  linarith only [C.avg_cost cnt H O big bin]

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaCandidateCost

/- Lovasz.VistaFlagParameters -/
section PartVistaFlagParameters

/-! # The logarithmic depth and the flag probability -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Eight.Pattern.Model
namespace FlagBounds
variable {d q h m : ℕ} {Λ pr : ℝ} (w : Window d Λ)

def eta (Λ pr : ℝ) := pr^2 * gauge Λ 70000
def prob (h : ℕ) : ℝ := 1/(h:ℝ)^3
def depth (h : ℕ) : ℕ := 16 * (Nat.log 2 h + 1)

lemma depth_big (h : ℕ) : 8 ≤ depth h := by unfold depth; omega

lemma depth_small (h : ℕ) : depth h ≤ 16*(h+1) :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_le_self _ _) _)

lemma depth_power (h : ℕ) : h^8 ≤ 2^(depth h/2) := by
  have a : h < 2^(Nat.log 2 h + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have b := Nat.pow_le_pow_left a.le 8
  rw [← pow_mul] at b
  rw [show depth h/2 = (Nat.log 2 h + 1)*8 by unfold depth; omega]
  exact b

lemma depth_covers (h : ℕ) : h ≤ 2^depth h := by
  have a : h < 2^(Nat.log 2 h + 1) := Nat.lt_pow_succ_log_self (by decide) _
  exact a.le.trans (Nat.pow_le_pow_right (by decide) (by unfold depth; omega))

lemma prob_bounds (big : 64 ≤ (h:ℝ)) : 0 < prob h ∧ prob h ≤ 1 ∧ prob h*h ≤ 1/2 := by
  have high : 1 ≤ (h:ℝ) := by linarith
  have hp : 0 < (h:ℝ) := by linarith
  unfold prob
  refine ⟨by positivity,div_le_one_of_le₀ (one_le_pow₀ high) (by positivity),?_⟩
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have m : 2 ≤ (h:ℝ)^2 := le_trans (by linarith) (le_self_pow₀ high (by decide))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left m hp.le

lemma penalty (big : 64 ≤ (h:ℝ)) (lp : 1 ≤ Λ) : 64*eta Λ (prob h)*h^2 ≤ prob h := by
  have hp : 0 < (h:ℝ) := by linarith
  have g : gauge Λ 70000 ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ lp) (zero_le_one.trans (one_le_pow₀ lp))
  unfold eta
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (sq_nonneg _) g) (by norm_num)) (sq_nonneg _)) ?_
  unfold prob
  field_simp
  linarith

end FlagBounds

end Lovasz.Ten.Layers
end

end PartVistaFlagParameters

/- Lovasz.VistaTupleScale -/
section PartVistaTupleScale

/-! # Weight and smoothness scales for the three-edge tests -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Eight.Pattern.Model
namespace FlagBounds
variable {d q h m : ℕ} {Λ pr : ℝ} (w : Window d Λ)

def tolerance (Λ : ℝ) := 9*(1/Λ^1000)
include w

lemma big_palette : 1 ≤ tolerance Λ * hues Λ := by
  have lp := w.lp
  have lb : Λ^1500 ≤ (hues Λ:ℝ) := Nat.le_ceil _
  have e : Λ^1000 ≤ (hues Λ:ℝ) := (pow_le_pow_right₀ w.one (by decide)).trans lb
  unfold tolerance
  rw [mul_assoc,one_div,inv_mul_eq_div]
  linarith only [(one_le_div (by positivity : 0 < Λ^1000)).mpr e]

lemma capped : 12*tolerance Λ ≤ (1/Λ^200)^2/log Λ := by
  have lp := w.lp
  have up : 108 ≤ Λ^10 * Λ^10 := by
    have a : Λ ≤ Λ^10 := le_self_pow₀ w.one (by decide)
    have b := mul_le_mul_of_nonneg_left (one_le_pow₀ w.one : 1 ≤ Λ^10)
      (pow_nonneg lp.le 10)
    linarith only [w.large,a,b]
  have v : 0 < 1/Λ^1000 := by positivity
  unfold tolerance
  linarith only [w.load,mul_le_mul_of_nonneg_left up v.le,v]

lemma tight : 36*(d:ℝ)^(-(1:ℝ)/2) ≤ tolerance Λ := by
  unfold tolerance
  linarith only [w.smooth]

lemma floor : Λ^(-(65000:ℝ)) ≤ Nine.Colors.norm (tolerance Λ) (hues Λ) *
    ((1/(2*d))*(1/(2*d))) := by
  have dp := w.dp'
  have lp := w.lp
  have m : Λ^1500 ≤ (hues Λ:ℝ) := Nat.le_ceil _
  have t : 1/(2*d:ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith [w.dp]) (by positivity)
  refine (w.entry m).trans (mul_le_mul ?_ ?_ (by positivity) ?_)
  · unfold Nine.Colors.norm tolerance
    exact mul_le_mul_of_nonneg_left (by linarith [show 0 < 1/Λ^1000 by positivity])
      (sq_nonneg _)
  · exact mul_le_of_le_one_left (by positivity) t
  unfold Nine.Colors.norm tolerance
  positivity

end FlagBounds

end Lovasz.Ten.Layers
end

end PartVistaTupleScale

/- Lovasz.VistaFlagColors -/
section PartVistaFlagColors

/-! # Coloring the candidate path frame on the same locations -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable (O : Offers p s L a)
open TableOfBands Lovasz.Six.Cuts Lovasz.Seven.Marks
variable (A₀ : Assignment J p j s D a)
open FlagBounds
variable (w₀ : Window d (ambient d))

lemma real_edge (a : C.Link H × Fin 3) :
    Γ.Adj ((C.candidates H O).tail a) ((C.candidates H O).head a) := by
  rcases a with ⟨i,l⟩
  fin_cases l
  · exact C.attach H O i true
  · exact C.chain_profile.sub (C.link_edge H i).symm
  exact (C.attach H O i false).symm

include pkg cnt prep w₀ in
lemma colors :
    ∃ c : V → Fin (hues (ambient d)), ∀ x i,
      (∑ y ∈ univ.filter (fun y => c y = i), R.w x y) ≤ 2/(hues (ambient d):ℝ) := by
  obtain ⟨g,col⟩ := p.table.painted prep (pkg.len cnt) p.cap w₀.toReserve
  refine ⟨fun x => g (p.addr.key x),fun x i => ?_⟩
  have k := col x i
  rw [Fintype.card_fin] at k
  rw [sum_filter]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) k
  intro y _
  by_cases e : g (p.addr.key y) = i <;> simp only [e,↓reduceIte]

include pkg cnt prep w₀ in
lemma frame_exists : ∃ B : Nine.Paths.Frame V (C.Link H) (hues (ambient d)),
    B.W = R ∧ B.A = C.candidates H O := by
  obtain ⟨c,col⟩ := colors pkg cnt prep w₀
  exact ⟨⟨R,C.candidates H O,c,col,w₀.palette.1⟩,rfl,rfl⟩

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaFlagColors

/- Lovasz.VistaFlagScale -/
section PartVistaFlagScale

/-! # The same small flag allowance pays for all test groups -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Eight.Pattern.Model
namespace FlagBounds
variable {d q h m : ℕ} {Λ pr : ℝ} (w : Window d Λ)

include w

lemma log_large : 3 ≤ log Λ := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [one_div,Real.log_inv] at a
  have b := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [w.big] : 2 ≤ scale d)
  linarith only [a,b,w.wide]

lemma test_rates (pn : 0 < pr) (ps : pr ≤ 1) :
    Lovasz.Ten.Rates Λ (1/Λ^200) slope 65000 150000 pr := by
  have lp := w.lp
  have a : 100 ≤ slope := le_add_of_nonneg_right (abs_nonneg _)
  have b : |64*(exponent 33 65000 + 150000 + 2)| ≤ slope := by unfold slope; linarith
  refine ⟨lp,log_large w,by positivity,div_le_one_of_le₀ (one_le_pow₀ w.one)
    (by positivity),pn,ps,by norm_num,by norm_num,by linarith,?_⟩
  linarith only [(le_abs_self _).trans b,a]

lemma light_eta (pn : 0 < pr) (ps : pr ≤ 1) : 2*eta Λ pr ≤ Λ^(-(65000:ℝ)) := by
  have lp := w.lp
  have g : 0 ≤ gauge Λ 70000 := by unfold gauge; positivity
  have a := mul_le_of_le_one_left g (pow_le_one₀ pn.le ps : pr^2 ≤ 1)
  unfold eta
  linarith only [w.incidence,a,g]

lemma price_room (pn : 0 < pr) :
    (hues Λ:ℝ)^2 * (pr^2*Λ^(-(150000:ℝ))) ≤ (eta Λ pr/2)*Λ^(-(65000:ℝ)) := by
  have lp := w.lp
  have hp : 0 < (hues Λ:ℝ) := by exact_mod_cast w.palette.1
  have upper := Real.log_le_log hp w.palette.2.1
  rw [Real.log_pow] at upper
  unfold eta gauge
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow lp,Real.log_rpow lp]
  simp only [one_div,log_inv,Real.log_pow]
  push_cast at upper ⊢
  linarith only [upper,w.lg,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end FlagBounds

end Lovasz.Ten.Layers
end

end PartVistaFlagScale

/- Lovasz.VistaFlagPrice -/
section PartVistaFlagPrice

/-! # The price test at the available insertion budget -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Eight.Pattern.Model
namespace FlagBounds
variable {d q h m : ℕ} {Λ pr : ℝ} (w : Window d Λ)

/-- An upper bound for both coefficients in the total cost test. -/
lemma price_le (w : Window d Λ) (cnt : q = qCount (scale d)) :
    slope * (1/Λ^200) ≤ 1/(q:ℝ)^3 := by
  have dp := scale_pos d
  have lp := w.lp
  have eq : (q:ℝ) = scale d ^ 12000 := by
    unfold scale at cnt ⊢
    rw [cnt,qCount,← Nat.cast_pow,Nat.ceil_natCast,Nat.cast_pow]
  rw [eq]
  refine (mul_le_mul_of_nonneg_right w.enough (by positivity)).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity)]
  simp only [one_div,log_inv,Real.log_pow]
  push_cast
  linarith only [w.wide,w.lg]

lemma price_simple {D u : ℝ} (big : 81 ≤ D) (one : 1 ≤ u) :
    600*u*D+2*(2*u+4)+2*(2*u+4)+160 ≤ 1000*u*D := by
  linarith only [one,mul_le_mul_of_nonneg_left big (by linarith : 0 ≤ u)]

lemma price_final (big : 81 ≤ scale d) (cnt : q = qCount (scale d)) :
    1/(q:ℝ)^3*(1000*q*scale d) + 1/(q:ℝ)^3*(1000*q*scale d) ≤ 1/scale d^2500 := by
  have dp := scale_pos d
  have one : 1 ≤ scale d := by linarith
  have ql : scale d^12000 ≤ (q:ℝ) := by rw [cnt]; exact Nat.le_ceil _
  have qp : 0 < (q:ℝ) := (by positivity : 0 < scale d^12000).trans_le ql
  have hi : 2000 ≤ scale d^2 :=
    (show (2000:ℝ) ≤ 81^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) big _)
  have sq : 2000*scale d^2501 ≤ (q:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_right hi (by positivity)).trans ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ one (by decide : 2+2501 ≤ 12000)).trans
      (ql.trans (le_self_pow₀ ((one_le_pow₀ one).trans ql) (by decide)))
  field_simp
  linarith only [sq]

end FlagBounds

end Lovasz.Ten.Layers
end

end PartVistaFlagPrice

/- Lovasz.VistaFlagFee -/
section PartVistaFlagFee

/-! # The two sources of error fit the same budget -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Eight.Pattern.Model
namespace FlagBounds
variable {d q h m : ℕ} {Λ pr : ℝ} (w : Window d Λ)

include w in
theorem fee (cnt : q = qCount (scale d)) (lo : q ≤ h) :
    prob h * (600*q*scale d+2*(2*q+4)+2*(2*q+4)) +
      slope * (1/Λ^200) * (600*q*scale d+2*(2*q+4)+2*(2*q+4)+160) ≤
        1/scale d^2500 := by
  have dp := scale_pos d
  have ql : scale d^12000 ≤ (q:ℝ) := by rw [cnt]; exact Nat.le_ceil _
  have qm : 1 ≤ (q:ℝ) := (one_le_pow₀ (by linarith [w.big])).trans ql
  have qp : 0 < (q:ℝ) := by linarith
  have small : prob h ≤ 1/(q:ℝ)^3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ qp.le (by exact_mod_cast lo) _)
  have b := price_simple w.big qm
  refine le_trans (add_le_add ?_ ?_) (price_final w.big cnt)
  · exact mul_le_mul small (by linarith only [b]) (by positivity) (by positivity)
  exact mul_le_mul (price_le w cnt) b (by positivity) (by positivity)

end FlagBounds

end Lovasz.Ten.Layers
end

end PartVistaFlagFee

/- Lovasz.VistaFlagSupply -/
section PartVistaFlagSupply

/-! # A complete supply for the joint flag tests -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable (O : Offers p s L a)
open TableOfBands Lovasz.Six.Cuts Lovasz.Seven.Marks
variable (A₀ : Assignment J p j s D a)
open FlagBounds
variable (w₀ : Window d (ambient d))

include pkg cnt prep w₀ in
theorem flag_supply {h : ℕ} (big : 1000 ≤ (h:ℝ)) (lo : q ≤ h) :
    Nonempty (Lovasz.Ten.Supply R (C.candidates H O)
      (FlagBounds.prob h) (eta (ambient d) (FlagBounds.prob h)) (1/scale d^2500)) := by
  let Λ := ambient d
  let pr := FlagBounds.prob h
  have lp : 0 < Λ := w₀.lp
  obtain ⟨pp,ps,_⟩ := prob_bounds (h := h) (by linarith)
  obtain ⟨B,wb,ab⟩ := C.frame_exists pkg cnt prep H O w₀
  have metric : Lovasz.Metric.Good Γ d B.W := by rw [wb]; exact prep.metric
  have low : Lovasz.Metric.Seven.Low Γ d B.W := by rw [wb]; exact prep.low
  have edges : ∀ j, Γ.Adj (B.A.tail j) (B.A.head j) := by rw [ab]; exact C.real_edge H O
  have bd := B.of_metric metric low edges w₀.dp' (big_palette w₀)
    (by unfold FlagBounds.tolerance; have := w₀.lp; positivity) (capped w₀) w₀.light
    (FlagBounds.floor w₀) (tight w₀) (light_eta w₀ pp ps)
    (by unfold eta gauge; have := w₀.lp; positivity)
  exact ⟨⟨_,B,wb,ab,Λ,1/Λ^200,65000,150000,FlagBounds.tolerance Λ,slope,
    test_rates w₀ pp ps,bd,price_room w₀ pp,2*q+4,600*q*scale d+2*(2*q+4),
    by positivity,C.load H O,fun _ bin => C.all_cost cnt H O w₀.big bin,fee w₀ cnt lo⟩⟩

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaFlagSupply

/- Lovasz.VistaMissBudget -/
section PartVistaMissBudget

/-! # The probability of missing one of the lists fits the flag allowance -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Eight.Pattern.Model
namespace FlagBounds
variable {d q h m : ℕ} {Λ pr : ℝ} (w : Window d Λ)

lemma exponent_lower (big : 1000 ≤ (h:ℝ)) :
    80000*h ≤ ((2:ℝ)^(depth h/2)*prob h)/(32*h) := by
  have hp : 0 < (h:ℝ) := by linarith
  have high : (h:ℝ)^8 ≤ 2^(depth h/2) := by exact_mod_cast depth_power h
  have t : 2560000 ≤ (h:ℝ)^3 :=
    le_trans (by norm_num : (2560000:ℝ) ≤ 1000^3) (pow_le_pow_left₀ (by norm_num) big _)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right high (by unfold prob; positivity))
  unfold prob
  field_simp
  linarith only [t]

lemma total (big : 1000 ≤ (h:ℝ)) (lp : 0 < Λ) (small : log Λ ≤ h) :
    ((h*2^(depth h+1) : ℕ):ℝ) * (2 * exp (-(2^(depth h/2):ℝ)*prob h/(32*h))) ≤
      eta Λ (prob h)/2 := by
  have hp : 0 < (h:ℝ) := by linarith
  have a := Real.log_le_sub_one_of_pos hp
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have dep : (depth h:ℝ) ≤ 16*(h+1:ℝ) := by exact_mod_cast depth_small h
  have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (depth h:ℝ)+1)
  have cost := exponent_lower big
  rw [neg_mul,neg_div]
  unfold eta prob gauge
  push_cast
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity),Real.log_exp]
  simp only [one_div,log_inv,Real.log_pow,Nat.cast_add,Nat.cast_one]
  push_cast
  unfold prob at cost
  simp only [one_div] at cost
  linarith only [cost,a,b,c,small,dep,big]

include w in
lemma mark_rates (big : 1000 ≤ (h:ℝ)) (small : log Λ ≤ h) :
    Seven.Marks.Rates (depth h) h (prob h) (eta Λ (prob h)) := by
  have hb : 64 ≤ (h:ℝ) := by linarith
  obtain ⟨pp,ps,rare⟩ := prob_bounds hb
  have pen := penalty hb w.one
  have nn : 0 ≤ eta Λ (prob h) := by
    have lp := w.lp
    unfold eta gauge; positivity
  have cap : 1 ≤ (h:ℝ)^2 := one_le_pow₀ (by linarith)
  refine ⟨pp,ps,by exact_mod_cast (show 0 < (h:ℝ) by linarith),rare,
    ?_,nn,pen,total big w.lp small⟩
  linarith only [pen,ps,nn,mul_le_mul_of_nonneg_left cap nn]

end FlagBounds

end Lovasz.Ten.Layers
end

end PartVistaMissBudget

/- Lovasz.VistaHorizon -/
section PartVistaHorizon

/-! # Choosing the actual depth of the marking lists -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
open TableOfBands
variable (A₀ : Assignment J p j s D a) (E : Star p j s (D.idx true))
open FlagBounds
variable (w₀ : Window d (ambient d)) (lg : log (ambient d) ≤ scale d)

/-- A sufficient choice of the number of steps in the marking lists.
The use of floor(log₂ s)+1 can add one block when s is a power of two. -/
def horizon (q a : ℕ) := FlagBounds.depth (2*(q*Six.maxOrder a))

include A₀ E in
lemma order_positive : 0 < Six.maxOrder a := by
  have m : E.x ∈ D.pool p s :=
    D.pool_of_half (Assignment.star_half E (mem_insert_self _ _))
  have h : (A₀.collisionSet E.x).Nonempty := ⟨E.x,mem_filter.mpr ⟨m,rfl⟩⟩
  exact (card_pos.mpr h).trans_le (A₀.collision_bound m)

include cnt w₀ lg A₀ E in
lemma enough :
    let h := 2*(q*Six.maxOrder a)
    1000 ≤ (h:ℝ) ∧ q ≤ h ∧ log (ambient d) ≤ h ∧ Six.maxOrder a ≤ 2^horizon q a := by
  let h := 2*(q*Six.maxOrder a)
  have qp : scale d^12000 ≤ (q:ℝ) := by rw [cnt]; exact Nat.le_ceil _
  have one : 1 ≤ scale d := by linarith [w₀.big]
  have high : scale d ≤ (q:ℝ) := (le_self_pow₀ one (by decide)).trans qp
  have pn : 0 < q := by exact_mod_cast (show 0 < (q:ℝ) by linarith)
  have lo : q ≤ h := by
    have t := Nat.mul_le_mul_left q (order_positive A₀ E)
    unfold h
    omega
  have sm : Six.maxOrder a ≤ h := by
    have t := Nat.mul_le_mul_right (Six.maxOrder a) pn
    unfold h
    omega
  have b : 1000 ≤ (q:ℝ) :=
    calc
      _ ≤ (81:ℝ)^2 := by norm_num
      _ ≤ scale d^2 := pow_le_pow_left₀ (by norm_num) w₀.big _
      _ ≤ _ := (pow_le_pow_right₀ one (by decide)).trans qp
  have r : (q:ℝ) ≤ h := by exact_mod_cast lo
  exact ⟨b.trans r,lo,(lg.trans high).trans r,sm.trans (depth_covers h)⟩

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaHorizon

/- Lovasz.VistaLogOrder -/
section PartVistaLogOrder

/-! # Polynomial bound for the number of labels in the first range -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count
open Design.Pipeline
namespace ReturnBounds
variable {D : ℝ} {a h d : ℕ}
set_option exponentiation.threshold 30000

lemma log_order (big : 1001 ≤ D) (small : log (a:ℝ) ≤ D^3000) :
    (Six.maxOrder a:ℝ) ≤ D^12005 := by
  have one : 1 ≤ D := by linarith
  have dp : 0 < D := by linarith
  have b : 1 ≤ D^3000 := one_le_pow₀ one
  have c : 0 ≤ log (8*(a:ℝ)) ∧ log (8*(a:ℝ)) ≤ D^3001 := by
    by_cases e : a = 0
    · simp [e,show 0 ≤ D^3001 by positivity]
    have aa : 1 ≤ (a:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
    have ap : 0 < (a:ℝ) := by linarith
    refine ⟨Real.log_nonneg (by linarith),?_⟩
    rw [Real.log_mul (by norm_num) ap.ne',pow_succ]
    linarith only [b,small,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),
      mul_le_mul_of_nonneg_left big (show 0 ≤ D^3000 by positivity)]
  have e := pow_le_pow_left₀ c.1 c.2 4
  rw [← pow_mul, show 3001*4 = (12004:ℕ) by decide] at e
  have cap : (Six.maxOrder a:ℝ) < 1000*log (8*(a:ℝ))^4+1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [pow_succ D 12004]
  linarith only [e,cap,one_le_pow₀ (n := 12004) one,
    mul_le_mul_of_nonneg_left big (show 0 ≤ D^12004 by positivity)]

lemma log_names (big : 1001 ≤ D) (small : log (a:ℝ) ≤ D^3000) :
    (2:ℝ)*(qCount D * (Six.maxOrder a:ℝ)) ≤ D^24007 := by
  have dp : 0 < D := by linarith
  have lo : 1 ≤ D^(12000:ℕ) := one_le_pow₀ (by linarith)
  have q : (qCount D:ℝ) ≤ D^12001 := by
    have h : (qCount D:ℝ) < D^12000+1 := Nat.ceil_lt_add_one (by positivity)
    rw [pow_succ D 12000]
    linarith only [h,lo,mul_le_mul_of_nonneg_left big (pow_nonneg dp.le 12000)]
  refine (mul_le_mul (by linarith : (2:ℝ) ≤ D)
    (mul_le_mul q (log_order big small) (by positivity) (by positivity))
    (by positivity) dp.le).trans ?_
  rw [← pow_add,← pow_succ']

end ReturnBounds

end Layout

end Lovasz.Ten.Layers
end

end PartVistaLogOrder

/- Lovasz.VistaLogDepth -/
section PartVistaLogDepth

/-! # The logarithmic horizon for sequential sampling -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count
open Design.Pipeline
namespace ReturnBounds
variable {D : ℝ} {a h d : ℕ}
set_option exponentiation.threshold 30000

lemma half_log_two : (1:ℝ)/2 ≤ log 2 := by
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0:ℝ) < 2))
  rw [Real.log_inv] at a
  linarith

lemma log_depth (big : 1001 ≤ D) (small : (h:ℝ) ≤ D^24007) :
    (FlagBounds.depth h:ℝ) ≤ 800000 * log D := by
  have lb := half_log_two.trans (Real.log_le_log (by norm_num) (by linarith : (2:ℝ) ≤ D))
  by_cases zero : h = 0
  · simp [zero,FlagBounds.depth]
    linarith
  have cmp : (2:ℝ)^Nat.log 2 h ≤ (h:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 zero
  have b := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 h) (cmp.trans small)
  rw [Real.log_pow,Real.log_pow] at b
  unfold FlagBounds.depth
  push_cast at b ⊢
  linarith only [lb,b,mul_le_mul_of_nonneg_left half_log_two
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 h))]

theorem short_horizon (big : 1001 ≤ D) (small : log (a:ℝ) ≤ D^3000) :
    (horizon (qCount D) a:ℝ) ≤ 800000 * log D := by
  apply log_depth big
  push_cast
  exact log_names big small

end ReturnBounds

end Layout

end Lovasz.Ten.Layers
end

end PartVistaLogDepth

/- Lovasz.VistaRegimes -/
section PartVistaRegimes

/-! # Scheduling chains according to the size of the selected graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count
open Design.Pipeline
namespace ReturnBounds
variable {D : ℝ} {a h d : ℕ}
set_option exponentiation.threshold 30000

/-- The two schedules for the two size ranges. -/
def Ranked {m : ℕ} (a : ℕ) (rank : Option (Row d) → Fin m) :=
  if log (a:ℝ) ≤ scale d^3000 then Function.Injective rank else Subsingleton (Fin m)

theorem ranks (a d : ℕ) :
    ∃ (m : ℕ) (rank : Option (Row d) → Fin m), Ranked a rank := by
  unfold Ranked
  by_cases b : log (a:ℝ) ≤ scale d^3000
  · exact ⟨_,Fintype.equivFin _,by rw [ite_eq_left b]; exact (Fintype.equivFin _).injective⟩
  exact ⟨1,fun _ => 0,by rw [ite_eq_right b]; infer_instance⟩

def power (a d : ℕ) : ℝ :=
  if log (a:ℝ) ≤ scale d^3000 then scale d^2 else scale d^(-32:ℝ)

def Room (d : ℕ) : Prop :=
  1 ≤ (d:ℝ) ∧ 1001 ≤ scale d ∧ 113*log (scale d) ≤ (2/25)*log (d:ℝ) ∧
    ∀ x : ℝ, x ≤ 128000000*log (scale d) →
      14*x*log (scale d) ≤ (9/100)*log (d:ℝ)

theorem eventual : ∀ᶠ d in atTop, Room d := by
  filter_upwards [eventually_room 128000000 1001 (by norm_num)] with d h
  exact ⟨h.1,h.2.2.1,h.2.2.2.2⟩

end ReturnBounds

end Layout

end Lovasz.Ten.Layers
end

end PartVistaRegimes

/- Lovasz.VistaStagePower -/
section PartVistaStagePower

/-! # Quantitative room in both regimes for the actual network -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)

open ReturnBounds

def lengthLimit (q a : ℕ) := 32*horizon q a

theorem regime (room : ReturnBounds.Room d) (chosen : Ranked a rank)
    {x y : ↥P.positions} {l : List P.Passage}
    (r : (P.network rank).Return (lengthLimit (qCount (scale d)) a) x l y) :
    let N := ((P.network rank).used l z).card
    (power a d = scale d^2 ∧
      14*((l.length:ℝ)+N)*log (scale d) ≤ (9/100)*log (d:ℝ)) ∨
    (power a d = scale d^(-32:ℝ) ∧ l.length ≤ N+1 ∧
      113*log (scale d) ≤ (2/25)*log (d:ℝ)) := by
  unfold Ranked at chosen
  by_cases h : log (a:ℝ) ≤ scale d^3000
  · rw [ite_eq_left h] at chosen
    refine Or.inl ⟨ite_eq_left h,room.2.2.2 _ ?_⟩
    have lim := P.trial_limit rank z chosen l
    have len := r.bound
    unfold lengthLimit at len
    have up : l.length + ((P.network rank).used l z).card ≤
        160*horizon (qCount (scale d)) a := by omega
    have cap := short_horizon room.2.1 h
    have e : (l.length:ℝ) + ((P.network rank).used l z).card ≤
        160*(horizon (qCount (scale d)) a:ℝ) := by exact_mod_cast up
    linarith only [cap,e]
  rw [ite_eq_right h] at chosen
  exact Or.inr ⟨ite_eq_right h,(P.many_trials rank z (fun b => @Subsingleton.elim _ chosen b z) r).2,
    room.2.2.1⟩

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaStagePower

/- Lovasz.ModelLongHorizon -/
section PartModelLongHorizon

/-! # Controlling the return horizon by the square root of log order -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count
open Design.Pipeline
namespace ReturnBounds
variable {D X : ℝ} {a d r : ℕ}
set_option exponentiation.threshold 30000

lemma expanded (many : D^3000 < log (a:ℝ)) :
    D^1500 < √(log (a:ℝ)) := by
  apply Real.lt_sqrt_of_sq_lt
  rw [← pow_mul]
  exact many

lemma long_horizon (big : 1001 ≤ D) (many : D^3000 < log (a:ℝ)) :
    (lengthLimit (qCount D) a:ℝ) ≤ 25600000 * √(log (a:ℝ)) := by
  let X := √(log (a:ℝ))
  have le : D ≤ X := (le_self_pow₀ (by linarith) (by decide : (1500:ℕ) ≠ 0)).trans
    (expanded many).le
  have u : 1001 ≤ X := big.trans le
  have v : log (a:ℝ) ≤ X^3000 := by
    calc
      _ = X^2 := (Real.sq_sqrt (le_trans (by positivity : 0 ≤ D^3000) many.le)).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have q : qCount D ≤ qCount X :=
    Nat.ceil_mono (pow_le_pow_left₀ (by linarith) le _)
  have h : (horizon (qCount D) a:ℝ) ≤ 800000 * log X := by
    apply log_depth u
    refine le_trans ?_ (log_names u v)
    push_cast
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) (Nat.cast_nonneg _)) (by norm_num)
  unfold lengthLimit
  push_cast
  change 32*(horizon (qCount D) a:ℝ) ≤ 25600000*X
  linarith only [h,Real.log_le_sub_one_of_pos (show 0 < X by linarith)]

end ReturnBounds

end Layout

end Lovasz.Ten.Layers
end

end PartModelLongHorizon

/- Lovasz.ModelRadius -/
section PartModelRadius

/-! # The length budget fits the logarithmic volume bound -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count
open Design.Pipeline
namespace ReturnBounds
variable {D X : ℝ} {a d r : ℕ}
set_option exponentiation.threshold 30000

lemma cost_of_radius (big : 26000000 ≤ D) (large : D^1500 < X)
    (length : (r:ℝ) ≤ 25600000*X) :
    (D^1250*r+3)*D < X^2 := by
  have one : 1 ≤ D := by linarith
  have dp : 0 < D := by linarith
  have xp : 1 ≤ X := (one_le_pow₀ one).trans large.le
  have top : 1 ≤ D^1250*X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) xp
  have cap : D^1250*r+3 ≤ D^(1251:ℕ)*X := by
    rw [pow_succ,mul_right_comm]
    linarith only [mul_le_mul_of_nonneg_left length (by positivity : 0 ≤ D^1250),top,
      mul_le_mul_of_nonneg_left big (by linarith : 0 ≤ D^1250*X)]
  calc
    _ ≤ D^1251*X*D := mul_le_mul_of_nonneg_right cap dp.le
    _ = D^1252*X := by rw [mul_right_comm,← pow_succ]
    _ < X^2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_right ((pow_le_pow_right₀ one (by decide :
        (1252:ℕ) ≤ 1500)).trans_lt large) (by linarith)

theorem long_room (big : 26000000 ≤ scale d) (many : scale d^3000 < log (a:ℝ))
    (cheap : log ((d:ℝ)+2) ≤ scale d)
    (length : r ≤ lengthLimit (qCount (scale d)) a) :
    ((lengthBudget d r:ℝ)+3)*log ((d:ℝ)+2) < log (a:ℝ) := by
  have hi : 1001 ≤ scale d := by linarith
  have ln := (Nat.cast_le.mpr length : (r:ℝ) ≤ _).trans (long_horizon hi many)
  have a0 : 0 ≤ log (a:ℝ) := (show 0 ≤ scale d^3000 by have := scale_pos d; positivity).trans many.le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left cheap (by positivity))
  rw [scale_budget]
  exact (cost_of_radius big (expanded many) ln).trans_eq (Real.sq_sqrt a0)

end ReturnBounds

end Layout

end Lovasz.Ten.Layers
end

end PartModelRadius

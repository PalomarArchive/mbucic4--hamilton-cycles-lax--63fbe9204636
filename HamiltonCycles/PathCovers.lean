module

public import HamiltonCycles.Layout

/-! # From chains to ordinary path covers -/

@[expose] public section

/- Lovasz.VistaStageTrial -/
section PartVistaStageTrial

/-! # Both matchings of every chain belong to the same stage -/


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

abbrev PairTrial (c : Option (Row d)) := (P.first c).Trial ⊕ (P.last c).Trial

abbrev Group {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m) :=
  {c : Option (Row d) // rank c = z}

abbrev Test := Σ c : Group rank z, P.PairTrial c.val

def tail (c : Option (Row d)) : P.PairTrial c → V :=
  Sum.elim (P.first c).tail (P.last c).tail

def head (c : Option (Row d)) : P.PairTrial c → V :=
  Sum.elim (P.first c).head (P.last c).head

namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)

def indicator (c : Option (Row d)) : P.PairTrial c → ℝ :=
  Sum.elim (C.first c).vote (C.last c).vote

def present (i : P.Test rank z) := C.indicator i.1.val i.2

lemma actual {c : Option (Row d)} {i : P.PairTrial c} (on : C.indicator c i ≠ 0) :
    (C.segment c).Adj (P.tail c i) (P.head c i) := by
  cases i with
  | inl i => exact Or.inl ((C.first c).selected_edge i on)
  | inr i => exact Or.inr ((C.last c).selected_edge i on)

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaStageTrial

/- Lovasz.VistaRowGraph -/
section PartVistaRowGraph

/-! # The degrees contributed by the boundary paths and the inserted paths in one row -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}
open Insertion
namespace Row
variable {J : SimpleGraph V} {a d : ℕ}
  (F : Trees.Frame Γ J T S d a) (z : F.Selection)
  (h : Fits G A B S (F.demand z))

def graph (G : SimpleGraph V) := F.legs z ⊔ G

lemma leg_in (e : (F.legs z).Adj x y) : x ∈ T ∪ S := by
  obtain ⟨i,a⟩ := e
  exact F.covers_subset z ⟨i,Walk.mem_support_of_adj_toSubgraph a⟩

include h in
lemma no_common (away : Disjoint (T ∪ S) (A ∪ B)) (e : (F.legs z).Adj x y)
    (f : G.Adj x y) : False := by
  have l := disjoint_left.mp away (leg_in F z e)
  have r := disjoint_left.mp away (leg_in F z e.symm)
  rcases h.edge f with u|u|u|u
  · exact l (mem_union_left _ u.1)
  · exact r (mem_union_left _ u.2)
  · exact r u.2
  exact l u.2

include h in
theorem profile (sub : G ≤ Γ) (apart : Disjoint T S)
    (away : Disjoint (T ∪ S) (A ∪ B)) :
    Profile Γ (graph F z G) (T ∪ S ∪ (A ∪ B)) (F.ring.positions ∪ (T ∪ (A ∪ B))) := by
  have ports := F.ring.subset
  refine ⟨sup_le ((F.legs_le z).trans F.sub) sub,?_,?_⟩
  · intro x m
    rcases mem_union.mp m with a|a
    · exact mem_union_left _ (mem_union_right _ (ports a))
    rcases mem_union.mp a with l|r
    · exact mem_union_left _ (mem_union_left _ l)
    exact mem_union_right _ r
  intro x
  rw [graph,degree_sup (fun _ _ => no_common F z h away),F.legs_degree z apart]
  by_cases inS : x ∈ S
  · have m : x ∉ T := disjoint_right.mp apart inS
    have n : x ∉ A ∪ B := disjoint_left.mp away (mem_union_right _ inS)
    rw [h.amount x inS]
    by_cases r : x ∈ F.ring.positions <;> by_cases e : F.covered z x <;>
      simp only [mem_union] at n
    all_goals simp [Trees.Frame.demand,m,inS,r,e,n]
  have no : x ∉ F.ring.positions := fun a => inS (ports a)
  by_cases t : x ∈ T
  · have n : x ∉ A ∪ B := disjoint_left.mp away (mem_union_left _ t)
    simp [h.inactive x n inS,F.covers_source z t,t]
  have nc : ¬ F.covered z x :=
    fun a => not_or.mpr ⟨t,inS⟩ (mem_union.mp (F.covers_subset z a))
  by_cases b : x ∈ A ∪ B
  · rw [h.outer x b]
    simp [no,nc,b,t]
  simp [h.inactive x b inS,no,nc,b,t,inS]

end Row

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaRowGraph

/- Lovasz.VistaAdvance -/
section PartVistaAdvance

/-! # From an insertion step one reaches a position or the next matching -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}
open Insertion
namespace Row
variable {J : SimpleGraph V} {a d : ℕ}
  (F : Trees.Frame Γ J T S d a) (z : F.Selection)
  (h : Fits G A B S (F.demand z))

/-- A covered point follows its boundary path to a position. -/
lemma leg_out {K : SimpleGraph V} (sub : F.legs z ≤ K) (a : F.covered z x) :
    ∃ w ∈ F.ring.positions, K.Reachable x w := by
  obtain ⟨i,m⟩ := a
  have le : traceGraph (F.leg z i) ≤ K := fun _ _ e => sub ⟨i,e⟩
  have l := trace_reach _ le m
  have r := trace_reach _ le (F.leg z i).end_mem_support
  exact ⟨_,F.options.terminal _,l.symm.trans r⟩

include h in
lemma from_inner (a : x ∈ S) (nc : ¬ F.covered z x) :
    x ∈ F.ring.positions ∨ ∃ y ∈ B, G.Adj x y := by
  by_cases m : x ∈ F.ring.positions
  · exact Or.inl m
  have two : F.demand z x = 2 := by simp [Trees.Frame.demand,m,nc]
  obtain ⟨u,_,y,b,e⟩ := h.through x a two
  exact Or.inr ⟨y,b,show y ∈ G.neighborSet x by rw [e]; simp⟩

include h in
lemma from_left (a : x ∈ A) :
    ∃ w ∈ B ∪ F.ring.positions, G.Reachable x w := by
  obtain ⟨y,k⟩ := Set.ncard_eq_one.mp (h.outer x (mem_union_left _ a))
  have e : G.Adj x y := show y ∈ G.neighborSet x by rw [k]; simp
  have no := disjoint_left.mp h.sep.su a
  rcases h.edge e with m|m|m|m
  · exact ⟨y,mem_union_left _ m.2,e.reachable⟩
  · exact (disjoint_left.mp h.sep.st a m.1).elim
  · exact (no m.1).elim
  have nc : ¬ F.covered z y := by
    intro b
    have k := h.amount y m.1
    rw [Trees.Frame.demand,ite_eq_left b] at k
    have t := Set.ncard_le_ncard (show ({x}:Set V) ⊆ G.neighborSet y from
      Set.singleton_subset_iff.mpr e.symm)
    rw [Set.ncard_singleton,k] at t
    omega
  rcases from_inner F z h m.1 nc with y'|⟨w,r,f⟩
  · exact ⟨y,mem_union_right _ y',e.reachable⟩
  exact ⟨w,mem_union_left _ r,e.reachable.trans f.reachable⟩

end Row

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaAdvance

/- Lovasz.VistaRowEdges -/
section PartVistaRowEdges

/-! # The actual row edges have all positions and attachment points as endpoints -/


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

abbrev frame (i : Row d) := P.fixed.row i
abbrev selection (i : Row d) : (P.frame i).Selection := P.fixed.picks i

/-- The ordinary insertion paths use the same picks as the shortcuts.
This choice does not depend on access or the variable insertion. -/
def rowInsert (i : Row d) := (P.fixed.insert i (P.selection i)).choose
def localGraph (i : Row d) := Mesh.Row.graph (P.frame i) (P.selection i) (P.rowInsert i)
def rowGraph := Trees.unite P.localGraph
def positions := univ.biUnion fun i => (P.frame i).ring.positions

lemma position (i : Row d) : (P.frame i).ring.positions ⊆ P.positions :=
  fun _ m => mem_biUnion.mpr ⟨i,mem_univ _,m⟩

lemma row_sub (i : Row d) : P.rowInsert i ≤ Γ :=
  ((P.fixed.insert i (P.selection i)).choose_spec.1).trans (P.fixed.station i).sub

lemma row_fits (i : Row d) :
    Fits (P.rowInsert i) (L.cell p s (matching i false)) (L.cell p s (matching i true))
      (L.cycles p s i) ((P.frame i).demand (P.selection i)) :=
  (P.fixed.insert i (P.selection i)).choose_spec.2.1

lemma local_profile (i : Row d) :
    Profile Γ (P.localGraph i) (L.box p s i) ((P.frame i).ring.positions ∪ L.ports p s i) :=
  Mesh.Row.profile _ _ (P.row_fits i) (P.row_sub i) (L.by_row i) (L.panel_clear i)

lemma row_profile : Profile Γ P.rowGraph (L.allRows p s) (P.positions ∪ L.seam p s) := by
  have h := Profile.many P.local_profile L.box_disjoint
  have eq : univ.biUnion (fun i => (P.frame i).ring.positions ∪ L.ports p s i) =
      P.positions ∪ L.seam p s := by
    ext x
    simp only [positions,seam,mem_union,mem_biUnion,mem_univ,true_and]
    grind only
  rw [eq] at h
  exact h

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaRowEdges

/- Lovasz.VistaCatalog -/
section PartVistaCatalog

/-! # The graph and labels of the disjoint cycles in all rows -/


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

open Trees

abbrev Cycle := Frame.Label P.fixed.row

def ringGraph := unite fun i => (P.frame i).ring.traces

lemma ringProfile : Profile Γ P.ringGraph P.positions ∅ := by
  have h (i) : Profile Γ (P.frame i).ring.traces (P.frame i).ring.positions ∅ := by
    refine ⟨(P.frame i).ring.trace_sub.trans ((P.frame i).use.trans (P.frame i).sub),
      empty_subset _,?_⟩
    intro x
    simp only [(P.frame i).ring_degree,notMem_empty,↓reduceIte]
  have dis (i k) (ne : i ≠ k) : Disjoint (P.frame i).ring.positions (P.frame k).ring.positions :=
    disjoint_left.mpr fun _ x y => disjoint_left.mp (L.rows i k ne)
      (mem_union_right _ ((P.frame i).ring.subset x))
      (mem_union_right _ ((P.frame k).ring.subset y))
  have a := Profile.many h dis
  have eq : univ.biUnion (fun _ : Row d => (∅ : Finset V)) = ∅ := by ext; simp
  rw [eq] at a
  exact a

lemma hasLabel (x : ↥P.positions) : ∃ l : P.Cycle, x.val ∈ l.2.val := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp x.property
  obtain ⟨c,k,m⟩ := mem_biUnion.mp h
  exact ⟨⟨i,c,k⟩,m⟩

def label (x : ↥P.positions) : P.Cycle := (P.hasLabel x).choose

lemma labeled (x : ↥P.positions) : x.val ∈ (P.label x).2.val := (P.hasLabel x).choose_spec

lemma identify (x : ↥P.positions) (l : P.Cycle) (m : x.val ∈ l.2.val) : P.label x = l := by
  by_contra ne
  exact disjoint_left.mp ((Frame.allSites P.fixed.row L.rows).separate _ _ ne)
    (P.labeled x) m

lemma stay (x y : ↥P.positions) (e : P.ringGraph.Adj x.val y.val) :
    P.label x = P.label y := by
  obtain ⟨i,k,a⟩ := e
  exact (P.identify x ⟨i,k⟩ ((P.frame i).ring.member_of_trace k a)).trans
    (P.identify y ⟨i,k⟩ ((P.frame i).ring.member_of_trace k a.symm)).symm

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaCatalog

/- Lovasz.VistaHalves -/
section PartVistaHalves

/-! # Two matchings on a bipartite graph of degree two -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

open Insertion

lemma half_cover (h : Profile Γ G S ∅) (left : V → Prop)
    (bip : ∀ x y, Γ.Adj x y → (left x ↔ ¬ left y)) :
    ∃ M : SimpleGraph V, M ≤ G ∧ Profile Γ M S S := by
  let B : Board V :=
    { w := fun x y => (if G.Adj x y then 1 else 0) / 2
      nn := by intro x y; split <;> norm_num
      symm := by intro x y; rw [show G.Adj x y ↔ G.Adj y x from adj_comm G x y] }
  have row (x : V) : B.row x = if x ∈ S then 1 else 0 := by
    change (∑ y, (if G.Adj x y then (1:ℝ) else 0)/2) = _
    rw [← Finset.sum_div]
    change amount G x univ / 2 = _
    rw [amount_all,h.degree]
    by_cases a : x ∈ S <;> norm_num [a]
  have pos (x y : V) (e : B.w x y ≠ 0) : G.Adj x y := by
    by_contra no
    exact e (by simp [B,no])
  obtain ⟨M,m,edge⟩ := B.round row left (fun x y e => bip x y (h.sub (pos x y e)))
  have sub : M ≤ G := fun x y e => pos x y (edge x y e)
  refine ⟨M,sub,sub.trans h.sub,Subset.rfl,?_⟩
  intro x
  rw [m]
  by_cases t : x ∈ S <;> simp [t]

lemma other_half (h : Profile Γ G S ∅) (m : Profile Γ H S S) (sub : H ≤ G) :
    ∃ K : SimpleGraph V, K ≤ G ∧ Profile Γ K S S ∧ ∀ x y, H.Adj x y → ¬K.Adj x y := by
  let K : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ ¬ H.Adj x y
      symm := ⟨by rintro _ _ ⟨a,b⟩; exact ⟨a.symm,fun t => b t.symm⟩⟩
      loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  have diff : ∀ x y, H.Adj x y → ¬ K.Adj x y := fun _ _ e f => f.2 e
  have eq : H ⊔ K = G := by
    ext x y
    exact ⟨fun e => Or.elim e (fun he => sub he) (fun k => k.1),
      fun e => or_iff_not_imp_left.mpr fun n => ⟨e,n⟩⟩
  have le : K ≤ G := fun _ _ e => e.1
  refine ⟨K,le,⟨le.trans h.sub,Subset.rfl,?_⟩,diff⟩
  intro x
  have b := degree_sup diff x
  rw [eq,h.degree,m.degree] at b
  by_cases t : x ∈ S <;> simp [t] at * <;> omega

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaHalves

/- Lovasz.VistaReplace -/
section PartVistaReplace

/-! # Cutting disjoint edges and attaching two prescribed roots per cut -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}
variable {z : V}

/-- Each new root attaches to a different location of the graph.
The involution records the two ends of each removed edge. -/
structure Cuts (Γ G : SimpleGraph V) (Q : Finset V) where
  point : ↥Q → V
  unique : Function.Injective point
  swap : ↥Q → ↥Q
  undo : Function.Involutive swap
  edge : ∀ i, G.Adj (point i) (point (swap i))
  attach : ∀ i, Γ.Adj i.val (point i)

namespace Cuts
variable (C : Cuts Γ G Q)

def removed : SimpleGraph V where
  Adj x y := ∃ i, C.point i = x ∧ C.point (C.swap i) = y
  symm := ⟨by
    rintro _ _ ⟨i,rfl,rfl⟩
    exact ⟨C.swap i,rfl,by rw [C.undo]⟩⟩
  loopless := ⟨by rintro _ ⟨i,rfl,a⟩; exact (C.edge i).ne a.symm⟩

def added : SimpleGraph V where
  Adj x y := ∃ i : ↥Q, (i.val = x ∧ C.point i = y) ∨ (i.val = y ∧ C.point i = x)
  symm := ⟨by rintro _ _ ⟨i,e⟩; exact ⟨i,e.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨i,a|a⟩ <;> exact (C.attach i).ne (a.1.trans a.2.symm)⟩

lemma deleted : C.removed ≤ G := by
  rintro _ _ ⟨i,rfl,rfl⟩
  exact C.edge i

lemma allowed : C.added ≤ Γ := by
  rintro _ _ ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact C.attach i
  exact (C.attach i).symm

def kept : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ C.removed.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun a => h.2 a.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma recover : C.kept ⊔ C.removed = G := by
  ext a b
  constructor
  · rintro (e|e)
    · exact e.1
    exact C.deleted e
  intro e
  by_cases h : C.removed.Adj a b
  · exact Or.inr h
  exact Or.inl ⟨e,h⟩

def changed := C.kept ⊔ C.added

lemma sub (h : G ≤ Γ) : C.changed ≤ Γ :=
  sup_le (fun _ _ e => h e.1) C.allowed

lemma attached (i : ↥Q) : C.changed.Adj i.val (C.point i) :=
  Or.inr ⟨i,Or.inl ⟨rfl,rfl⟩⟩

end Cuts

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaReplace

/- Lovasz.VistaCutEnds -/
section PartVistaCutEnds

/-! # Local neighbors at every new root and every cut point -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}
variable {z : V}
namespace Cuts
variable (C : Cuts Γ G Q) (h : Profile Γ G S T) (away : Disjoint S Q)

include h in
lemma point_in (i : ↥Q) : C.point i ∈ S := h.inside (C.edge i)

include h away

lemma out (i : ↥Q) : C.point i ∉ Q := disjoint_left.mp away (C.point_in h i)

lemma disjoint_edges (a b) (e : C.kept.Adj a b) (f : C.added.Adj a b) : False := by
  obtain ⟨i,⟨rfl,_⟩|⟨rfl,_⟩⟩ := f
  · exact disjoint_left.mp away (h.inside e.1) i.property
  exact disjoint_left.mp away (h.inside e.1.symm) i.property

lemma leaves (i : ↥Q) : C.added.neighborSet i.val = {C.point i} := by
  ext z
  constructor
  · rintro ⟨j,⟨a,b⟩|⟨_,a⟩⟩
    · have e : j = i := Subtype.ext a
      subst j
      exact b.symm
    exact (C.out h away j (a.symm ▸ i.property)).elim
  intro e
  rw [Set.mem_singleton_iff] at e
  subst z
  exact ⟨i,Or.inl ⟨rfl,rfl⟩⟩

lemma extra_point (i : ↥Q) : C.added.neighborSet (C.point i) = {i.val} := by
  ext z
  constructor
  · rintro ⟨j,⟨a,_⟩|⟨b,a⟩⟩
    · exact (C.out h away i (a ▸ j.property)).elim
    have e := C.unique a
    subst j
    exact b.symm
  intro e
  rw [Set.mem_singleton_iff] at e
  subst z
  exact ⟨i,Or.inr ⟨rfl,rfl⟩⟩

omit h away [Fintype V] in
lemma old_point (i : ↥Q) : C.removed.neighborSet (C.point i) = {C.point (C.swap i)} := by
  ext z
  constructor
  · rintro ⟨j,a,b⟩
    have e := C.unique a
    subst j
    exact b.symm
  intro e
  rw [Set.mem_singleton_iff] at e
  subst z
  exact ⟨i,rfl,rfl⟩

end Cuts

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaCutEnds

/- Lovasz.VistaCutDegrees -/
section PartVistaCutDegrees

/-! # Cutting changes precisely the degrees of the added roots -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}
variable {z : V}
namespace Cuts
variable (C : Cuts Γ G Q) (h : Profile Γ G S T) (away : Disjoint S Q)

include h away

lemma gained (x : V) : (C.added.neighborSet x).ncard = (C.removed.neighborSet x).ncard +
    if x ∈ Q then 1 else 0 := by
  by_cases q : x ∈ Q
  · have none : C.removed.neighborSet x = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ e =>
        disjoint_left.mp away (h.inside (C.deleted e)) q
    rw [none,Set.ncard_empty,ite_eq_left q,C.leaves h away ⟨x,q⟩,Set.ncard_singleton]
  rw [ite_eq_right q,add_zero]
  by_cases m : ∃ i, C.point i = x
  · obtain ⟨i,rfl⟩ := m
    rw [C.extra_point h away i,C.old_point i,Set.ncard_singleton,Set.ncard_singleton]
  have none : C.removed.neighborSet x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨i,a,_⟩
    exact m ⟨i,a⟩
  have empty : C.added.neighborSet x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨i,⟨rfl,_⟩|⟨_,e⟩⟩
    · exact q i.property
    exact m ⟨i,e⟩
  rw [none,empty]

lemma count (x : V) : (C.changed.neighborSet x).ncard = (G.neighborSet x).ncard +
    if x ∈ Q then 1 else 0 := by
  have old (x y) (e : C.kept.Adj x y) (f : C.removed.Adj x y) := e.2 f
  have b := degree_sup old x
  rw [C.recover] at b
  rw [changed,degree_sup (C.disjoint_edges h away),C.gained h away,← add_assoc,b]

theorem profile : Profile Γ C.changed (S ∪ Q) (Q ∪ T) := by
  refine ⟨C.sub h.sub,union_subset subset_union_right (h.roots.trans subset_union_left),?_⟩
  intro x
  rw [C.count h away,h.degree]
  by_cases q : x ∈ Q
  · have a := disjoint_right.mp away q
    have n : x ∉ T := fun b => a (h.roots b)
    simp [q,n,a]
  simp [q]

end Cuts

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaCutDegrees

/- Lovasz.VistaCutEscape -/
section PartVistaCutEscape

/-! # Every position on a cut link can reach an attached root -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}
variable {z : V}
namespace Cuts
variable (C : Cuts Γ G Q) (h : Profile Γ G S T) (away : Disjoint S Q)

def marked (x : V) := ∃ i : ↥Q, G.Reachable x (C.point i)

def exits (x : V) := ∃ y ∈ Q, C.changed.Reachable x y

omit [Fintype V] in
lemma hit (i : ↥Q) (e : C.changed.Reachable x (C.point i)) : C.exits x :=
  ⟨i.val,i.property,e.trans (C.attached i).symm.reachable⟩

omit [Fintype V] in
lemma lift (w : G.Reachable x y) (ok : ¬C.exits x ∨ ¬C.marked x) :
    C.changed.Reachable x y := by
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => exact .rfl
  | @tail a b path e ih =>
    by_cases d : C.removed.Adj a b
    · obtain ⟨i,k,_⟩ := d
      subst a
      rcases ok with no|no
      · exact (no (C.hit i ih)).elim
      exact (no ⟨i,by rw [reachable_iff_reflTransGen]; exact path⟩).elim
    exact ih.trans (show C.changed.Adj a b from Or.inl ⟨e,d⟩).reachable

omit [Fintype V] in
theorem cut (m : C.marked x) : C.exits x := by
  by_contra no
  obtain ⟨i,r⟩ := m
  exact no (C.hit i (C.lift r (Or.inl no)))

omit [Fintype V] in
lemma same (e : G.Reachable x y) : C.marked x ↔ C.marked y :=
  ⟨fun ⟨i,h⟩ => ⟨i,e.symm.trans h⟩,fun ⟨i,h⟩ => ⟨i,e.trans h⟩⟩

omit [Fintype V] in
lemma escape (esc : ∀ x ∈ S, ∃ y ∈ T, G.Reachable x y)
    (a : x ∈ S) : ∃ y ∈ Q ∪ T, C.changed.Reachable x y := by
  by_cases m : C.marked x
  · obtain ⟨y,k,e⟩ := C.cut m
    exact ⟨y,mem_union_left _ k,e⟩
  obtain ⟨y,k,e⟩ := esc x a
  exact ⟨y,mem_union_right _ k,C.lift e (Or.inr m)⟩

end Cuts

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaCutEscape

/- Lovasz.TenEscape -/
section PartTenEscape

/-! # In a graph of maximum degree two, escape to an endpoint rules out every cycle -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

open SimpleGraph

variable {W : Type} {G H : SimpleGraph W} {U Q : Set W}

lemma reachable_closed {x y : W} (R : W → Prop) (inside : R x)
    (closed : ∀ u v, R u → G.Adj u v → R v) (reach : G.Reachable x y) : R y := by
  obtain ⟨p⟩ := reach
  induction p with
  | nil => exact inside
  | cons e _ ih => exact ih (closed _ _ inside e)

variable [Fintype W]

lemma acyclic_of_escape (deg : ∀ v, (G.neighborSet v).ncard = needed U Q v)
    (sep : Disjoint U Q)
    (escape : ∀ v ∈ U, ∃ w ∈ Q, G.Reachable v w) : G.IsAcyclic := by
  intro v p cycle
  have inner (x) (hx : x ∈ p.support) :
      x ∈ U ∧ p.toSubgraph.neighborSet x = G.neighborSet x := by
    have sub : p.toSubgraph.neighborSet x ⊆ G.neighborSet x :=
      fun _ e => p.toSubgraph.adj_sub e
    have two := cycle.ncard_neighborSet_toSubgraph_eq_two hx
    have ge := Set.ncard_le_ncard sub
    rw [two,deg,needed] at ge
    have inU : x ∈ U := by
      by_contra out
      rw [ite_eq_right out] at ge
      split at ge <;> omega
    exact ⟨inU,Set.eq_of_subset_of_ncard_le sub (by rw [deg,needed,ite_eq_left inU,two])⟩
  obtain ⟨y,hy,r⟩ := escape v (inner v p.start_mem_support).1
  have close (x y) (hx : x ∈ p.support) (e : G.Adj x y) : y ∈ p.support := by
    have adj : y ∈ p.toSubgraph.neighborSet x := by rw [(inner x hx).2]; exact e
    exact Walk.mem_support_of_adj_toSubgraph (show p.toSubgraph.Adj x y from adj).symm
  have hit := reachable_closed (fun x => x ∈ p.support) p.start_mem_support close r
  exact Set.disjoint_left.mp sep (inner y hit).1 hy

end Lovasz.Ten.Phase
end

end PartTenEscape

/- Lovasz.VistaCutForest -/
section PartVistaCutForest

/-! # The cut forest, with positions and new roots as its endpoints -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

def embed (T : Finset V) : ↥T ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype V] in
lemma image_embed (T : Finset V) : Set.range (embed T) = (T : Set V) := by
  ext x
  exact ⟨by rintro ⟨i,rfl⟩; exact i.property,fun m => ⟨⟨x,m⟩,rfl⟩⟩

namespace Cuts
variable (C : Cuts Γ G Q) (h : Profile Γ G S T) (away : Disjoint S Q)
  (esc : ∀ x ∈ S, ∃ y ∈ T, G.Reachable x y)

include away h in
lemma degree (x : V) :
    (C.changed.neighborSet x).ncard = needed ((S : Set V) \ Set.range (embed T))
      ((Q : Set V) ∪ Set.range (embed T)) x := by
  rw [(C.profile h away).degree,needed,image_embed]
  by_cases t : x ∈ T
  · simp [t]
  by_cases q : x ∈ Q
  · simp [t,q,disjoint_right.mp away q]
  simp [t,q]

def forest (h : Profile Γ G S T) (away : Disjoint S Q) (esc : ∀ x ∈ S, ∃ y ∈ T, G.Reachable x y) :
    Six.Forest Γ ((S : Set V) \ Set.range (embed T))
      ((Q : Set V) ∪ Set.range (embed T)) where
  paths := C.changed
  allowed := C.sub h.sub
  degree := C.degree h away
  acyclic := by
    apply Phase.acyclic_of_escape (C.degree h away)
    · rw [image_embed]
      exact Set.disjoint_left.mpr fun _ a b =>
        b.elim (disjoint_left.mp away a.1) a.2
    rw [image_embed]
    intro x hx
    obtain ⟨y,hy,e⟩ := C.escape esc hx.1
    exact ⟨y,mem_union.mp hy,e⟩

include away in
omit [Fintype V] in
lemma original (hx : x ∈ S) (hy : y ∈ S) (e : C.changed.Adj x y) : G.Adj x y := by
  rcases e with k|⟨i,⟨rfl,_⟩|⟨rfl,_⟩⟩
  · exact k.1
  · exact (disjoint_left.mp away hx i.property).elim
  exact (disjoint_left.mp away hy i.property).elim

end Cuts

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaCutForest

/- Lovasz.VistaSecond -/
section PartVistaSecond

/-! # Each path endpoint has a different endpoint in the same component -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

namespace Profile

variable (h : Profile Γ G S T)
include h

/-- The second odd-degree vertex can be found in the same component. -/
lemma second (a : x ∈ T) : ∃ y ∈ T, x ≠ y ∧ G.Reachable x y := by
  let B := {z | G.Reachable x z}
  let i : B := ⟨x,Reachable.rfl⟩
  have deg (v : B) : (G.induce B).degree v = (G.neighborSet v.val).ncard := by
    have eq : (Subtype.val : B → V) '' (G.induce B).neighborSet v = G.neighborSet v.val := by
      ext u
      constructor
      · rintro ⟨z,e,rfl⟩; exact e
      intro e
      have r : G.Reachable x v.val := v.property
      exact ⟨⟨u,r.trans (Adj.reachable e)⟩,e,rfl⟩
    rw [← eq,Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun v => v ∈ B)),
      ncard_neighborSet]
  have odd : Odd ((G.induce B).degree i) := by
    rw [deg,h.degree,ite_eq_left (show i.val ∈ T from a)]
    exact odd_one
  obtain ⟨j,ne,k⟩ := (G.induce B).exists_ne_odd_degree_of_exists_odd_degree i odd
  refine ⟨j.val,?_,fun e => ne (Subtype.ext e.symm),j.property⟩
  rw [deg,h.degree] at k
  by_contra no
  rw [ite_eq_right no] at k
  rcases k with ⟨t,h⟩
  split at h <;> omega

end Profile

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaSecond

/- Lovasz.VistaSaturated -/
section PartVistaSaturated

/-! # A path between two endpoints is the entire component -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

namespace Profile
variable (h : Profile Γ G S T) {z u : V}
  (l : x ∈ T) (r : y ∈ T) (ne : x ≠ y) {p : G.Walk x y} (hp : p.IsPath)

include h l r ne hp

lemma saturated (m : z ∈ p.support) :
    (traceGraph p).neighborSet z = G.neighborSet z := by
  apply Set.eq_of_subset_of_ncard_le (show (traceGraph p).neighborSet z ⊆ G.neighborSet z from fun _ e => e.adj_sub)
  rw [trace_degree p hp ne m,h.degree]
  by_cases k : z = x ∨ z = y
  · have inT : z ∈ T := by rcases k with rfl|rfl <;> assumption
    rw [ite_eq_left k,ite_eq_left inT]
  rw [ite_eq_right k]
  split_ifs <;> decide

lemma all_reached (e : G.Reachable x z) : z ∈ p.support := by
  rw [reachable_iff_reflTransGen] at e
  induction e with
  | refl => exact p.start_mem_support
  | @tail u v _ a ih =>
    have b : v ∈ (traceGraph p).neighborSet u := by rw [h.saturated l r ne hp ih]; exact a
    have edge : (traceGraph p).Adj u v := b
    exact Walk.mem_support_of_adj_toSubgraph edge.symm

omit hp in
lemma unique_other (e : G.Reachable x y) (a : G.Reachable x z) (m : z ∈ T) (diff : x ≠ z) :
    z = y := by
  obtain ⟨p⟩ := e
  have q := p.toPath
  have hit := h.all_reached l r ne q.property a
  have b := congrArg Set.ncard (h.saturated l r ne q.property hit)
  rw [trace_degree _ q.property ne hit,h.degree,ite_eq_left m] at b
  split at b
  · exact Or.resolve_left (by assumption) diff.symm
  contradiction

lemma only_ends (e : G.Reachable x z) (m : z ∈ T) : z = x ∨ z = y := by
  have a := h.all_reached l r ne hp e
  have k := congrArg Set.ncard (h.saturated l r ne hp a)
  rw [trace_degree _ hp ne a,h.degree,ite_eq_left m] at k
  split at k
  · assumption
  contradiction

end Profile

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaSaturated

/- Lovasz.VistaMate -/
section PartVistaMate

/-! # The endpoint involution of the physical link graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

namespace Profile

variable (h : Profile Γ G S T)

def mate (i : ↥T) : ↥T :=
  ⟨(h.second i.property).choose,(h.second i.property).choose_spec.1⟩

lemma ne (i : ↥T) : i ≠ h.mate i :=
  fun e => (h.second i.property).choose_spec.2.1 (congrArg Subtype.val e)

lemma reaches (i : ↥T) : G.Reachable i.val (h.mate i).val :=
  (h.second i.property).choose_spec.2.2

lemma paired {i j : ↥T} (diff : i ≠ j) (e : G.Reachable i.val j.val) : h.mate i = j :=
  Subtype.ext (h.unique_other i.property j.property
    (fun k => diff (Subtype.ext k)) e (h.reaches i) (h.mate i).property
      (fun k => h.ne i (Subtype.ext k)))

lemma twice : Function.Involutive h.mate :=
  fun i => h.paired (h.ne i).symm (h.reaches i).symm

end Profile

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaMate

/- Lovasz.TenWords -/
section PartTenWords

/-! # Finite binary decision strings -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => ((univ : Finset Bool) ×ˢ words n).image (fun p => p.1 :: p.2)

@[simp] lemma mem_words {l : List Bool} {n : ℕ} : l ∈ words n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [words]
  | succ n ih => cases l <;> simp [words,ih]

@[simp] lemma card_words (n : ℕ) : (words n).card = 2^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have inj : Function.Injective (fun p : Bool × List Bool => p.1 :: p.2) := by
      rintro ⟨a,l⟩ ⟨b,r⟩ e
      exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2
    rw [words,card_image_of_injective _ inj,card_product,ih,pow_succ']
    simp

lemma split_words (A : Finset (List Bool)) (B : List Bool → Finset (List Bool))
    (m : ℕ) (R : Finset (List Bool))
    (split : ∀ l ∈ R, l.take m ∈ A ∧ l.drop m ∈ B (l.take m)) :
    R.card ≤ ∑ l ∈ A, (B l).card := by
  let P := A.biUnion fun l => (B l).image (fun u => l ++ u)
  have sub : R ⊆ P := by
    intro l hl
    obtain ⟨a,b⟩ := split l hl
    exact mem_biUnion.mpr ⟨_,a,mem_image.mpr ⟨_,b,List.take_append_drop m l⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

end Lovasz.Ten.Phase
end

end PartTenWords

/- Lovasz.TenSystem -/
section PartTenSystem

/-! # Positions with their cycle labels, links, and two cycle matchings -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

/-- A turn is a choice of alternating matching on the cycle.
Each link is represented by the involution pairing its two positions. -/
structure System (X C : Type) where
  label : X → C
  link : X → X
  back : Function.Involutive link
  turn : Bool → X → X
  undo : ∀ b, Function.Involutive (turn b)
  stay : ∀ b x, label (turn b x) = label x
  mark : X → Prop
  same : ∀ x, mark (link x) ↔ mark x

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


namespace System

def step (x : X) (b : Bool) := S.link (S.turn b x)

def go (x : X) : List Bool → X
  | [] => x
  | b :: l => go (S.step x b) l

def Good (x : X) : List Bool → Prop
  | [] => True
  | b :: l => ¬S.mark (S.step x b) ∧ Good (S.step x b) l

def Tree (h : ℕ) : Prop :=
  ∀ x (u v : List Bool), u.length ≤ 16*h → v.length ≤ 16*h →
    S.label (S.go x u) = S.label (S.go x v) → u = v

def Hits (h : ℕ) : Prop :=
  ∀ x, ∃ l ∈ words h, ¬ S.Good x l

lemma go_append (x : X) (u v : List Bool) :
    S.go x (u ++ v) = S.go (S.go x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih => exact ih _

lemma good_append (x : X) (u v : List Bool) :
    S.Good x (u ++ v) ↔ S.Good x u ∧ S.Good (S.go x u) v := by
  induction u generalizing x with
  | nil => simp [Good,go]
  | cons b u ih => simp only [List.cons_append,Good,go,ih,and_assoc]

lemma good_split (a : S.Good x l) (n : ℕ) :
    S.Good x (l.take n) ∧ S.Good (S.go x (l.take n)) (l.drop n) :=
  (S.good_append _ _ _).mp (by simpa using a)

lemma long (tree : S.Tree h) (ne : l ≠ []) (same : S.label (S.go x l) = S.label x) :
    16*h < l.length := by
  by_contra! short
  exact ne (tree x l [] short (by simp) (by simpa [go] using same))

def front (x : X) (n : ℕ) := (words n).filter (S.Good x)

@[simp] lemma mem_front : l ∈ S.front x n ↔ l.length = n ∧ S.Good x l := by
  simp [front]

lemma at_most (hits : S.Hits h) (x : X) : (S.front x h).card + 1 ≤ 2^h := by
  rw [← card_words]
  obtain ⟨l,hl,no⟩ := hits x
  exact card_lt_card ⟨filter_subset _ _,fun le => no (mem_filter.mp (le hl)).2⟩

end System

end Lovasz.Ten.Phase
end

end PartTenSystem

/- Lovasz.TenTrip -/
section PartTenTrip

/-! # Returns with one or two cycle edges between links, lines 1442–1455 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n : ℕ} {x y z a b : X} {l r : List X}

namespace System

/-- Each position has two distinct neighbors on its own cycle. -/
structure Neighbors : Prop where
  diff : ∀ x b, S.turn b x ≠ x
  two : ∀ x, Function.Injective (fun b => S.turn b x)

/-- A one-edge or two-edge turn on a cycle, with distinct endpoints. -/
def Near (x y : X) :=
  x ≠ y ∧ ((∃ b, S.turn b x = y) ∨ ∃ b c, S.turn c (S.turn b x) = y)

lemma near_symm (a : S.Near x y) : S.Near y x := by
  refine ⟨a.1.symm,?_⟩
  rcases a.2 with ⟨b,rfl⟩|⟨b,c,rfl⟩
  · exact Or.inl ⟨b,S.undo b x⟩
  · exact Or.inr ⟨c,b,by rw [S.undo _ _,S.undo _ _]⟩

lemma near_label (a : S.Near x y) : S.label x = S.label y := by
  rcases a.2 with ⟨b,rfl⟩|⟨b,c,rfl⟩ <;> simp [S.stay]

/-- List the departure port of every traversed link. The two endpoints
of the trip are the first departure and the final arrival. -/
inductive Trip : X → List X → X → Prop
  | one (x : X) : Trip x [x] (S.link x)
  | more {x y z : X} {l : List X} : S.Near (S.link x) y → Trip y l z → Trip x (x::l) z

lemma join (left : S.Trip x l y) (middle : S.Near y a) (right : S.Trip a r b) :
    S.Trip x (l ++ r) b := by
  induction left with
  | one => exact .more middle right
  | more turn _ ih => exact .more turn (ih middle)

lemma reverse (p : S.Trip x l y) : ∃ r, S.Trip y r x ∧ r.length = l.length := by
  induction p with
  | one x =>
    refine ⟨[S.link x],?_,rfl⟩
    simpa only [S.back _] using Trip.one (S := S) (S.link x)
  | @more x u v l t _ ih =>
    obtain ⟨r,k,e⟩ := ih
    have step : S.Trip (S.link x) [S.link x] x := by
      simpa only [S.back _] using Trip.one (S := S) (S.link x)
    exact ⟨_,S.join k (S.near_symm t) step,by simp [e]⟩

def key (x : X) : Finset X := {x,S.link x}

/-- This is the only return exclusion imposed on the position system. -/
def NoReturns (n : ℕ) :=
  ∀ x (l : List X) y, S.Trip x l y → l.length ≤ n →
    (l.map S.key).Nodup → S.label x ≠ S.label y

end System

end Lovasz.Ten.Phase
end

end PartTenTrip

/- Lovasz.VistaTurns -/
section PartVistaTurns

/-! # The induced phase system on the cycle positions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

/-- The two alternating matchings of each packed cycle. The cycle label
does not depend on which matching is used. -/
structure Turns (Γ : SimpleGraph V) (T : Finset V) (I : Type) where
  label : ↥T → I
  turn : Bool → ↥T → ↥T
  undo : ∀ b, Function.Involutive (turn b)
  stay : ∀ b i, label (turn b i) = label i
  two : ∀ i, Function.Injective fun b => turn b i
  edge : ∀ i b, Γ.Adj i.val (turn b i).val

namespace Cuts
variable (C : Cuts Γ G Q) (h : Profile Γ G S T) (R : Turns Γ T I)

def system : Phase.System ↥T I where
  label := R.label
  link := h.mate
  back := h.twice
  turn := R.turn
  undo := R.undo
  stay := R.stay
  mark i := C.marked i.val
  same i := (C.same (h.reaches i)).symm

lemma neighbors : (C.system h R).Neighbors where
  diff i b := fun e => (R.edge i b).ne (congrArg Subtype.val e.symm)
  two := R.two

lemma free (away : Disjoint S Q) {n : ℕ} (one : 1 ≤ n)
    (avoid : (C.system h R).NoReturns n) (i : ↥T) (b : Bool) :
    ¬C.changed.Adj i.val (R.turn b i).val := by
  intro e
  have old := C.original away (h.roots i.property) (h.roots (R.turn b i).property) e
  have eq : h.mate i = R.turn b i :=
    h.paired (fun k => old.ne (congrArg Subtype.val k)) old.reachable
  exact avoid i [i] _ (.one i) one (by simp)
    ((R.stay b i).symm.trans (congrArg R.label eq.symm))

end Cuts

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaTurns

/- Lovasz.VistaAlternate -/
section PartVistaAlternate

/-! # The two turns at every position are distinct involutions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

lemma Profile.singleton (m : Profile Γ G S S) (i : ↥S) : G.Adj i.val (m.mate i).val := by
  have one : (G.neighborSet i.val).ncard = 1 := by rw [m.degree,ite_eq_left i.property]
  obtain ⟨y,a⟩ := Set.ncard_eq_one.mp one
  have e : G.Adj i.val y := show y ∈ G.neighborSet i.val from a.symm ▸ Set.mem_singleton y
  let j : ↥S := ⟨y,m.inside e.symm⟩
  have eq : m.mate i = j :=
    m.paired (fun k => e.ne (congrArg Subtype.val k)) e.reachable
  rw [eq]
  exact e

theorem alternate (h : Profile Γ G S ∅) (left : V → Prop)
    (bip : ∀ x y, Γ.Adj x y → (left x ↔ ¬ left y)) (label : ↥S → I)
    (stay : ∀ i j : ↥S, G.Adj i.val j.val → label i = label j) :
    ∃ R : Turns Γ S I, R.label = label ∧ ∀ i b, G.Adj i.val (R.turn b i).val := by
  obtain ⟨M,m₀,m⟩ := half_cover h left bip
  obtain ⟨K,k₀,k,diff⟩ := other_half h m m₀
  let turn : Bool → ↥S → ↥S := fun b => if b then k.mate else m.mate
  have use (i : ↥S) (b : Bool) : G.Adj i.val (turn b i).val := by
    cases b
    · exact m₀ (m.singleton i)
    exact k₀ (k.singleton i)
  have two (i : ↥S) : m.mate i ≠ k.mate i := by
    intro eq
    have e := m.singleton i
    rw [eq] at e
    exact diff _ _ e (k.singleton i)
  refine ⟨⟨label,turn,?_,fun b i => (stay i _ (use i b)).symm,?_,
    fun i b => h.sub (use i b)⟩,rfl,use⟩
  · intro b
    cases b
    · exact m.twice
    exact k.twice
  intro i b c eq
  cases b <;> cases c
  · rfl
  · exact (two i eq).elim
  · exact (two i eq.symm).elim
  rfl

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaAlternate

/- Lovasz.VistaRotations -/
section PartVistaRotations

/-! # Cycle lengths and alternating matchings for the assembled rows -/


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

lemma cycle_size (l : P.Cycle) : l.2.val.card ≤ Six.maxOrder a := by
  let c := (P.frame l.1).ring.cycle l.2
  rw [← Set.ncard_coe_finset,← c.site,Short.foot_count c.cycle]
  exact c.short.trans c.order

lemma size_at (l : P.Cycle) :
    (univ.filter fun i => P.label i = l).card ≤ Six.maxOrder a := by
  refine (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans (P.cycle_size l)
  intro i hi
  have eq := (mem_filter.mp hi).2
  rw [← eq]
  exact P.labeled i

lemma alternating :
    ∃ B : Turns Γ P.positions P.Cycle, B.label = P.label ∧
      ∀ i b, P.ringGraph.Adj i.val (B.turn b i).val := by
  exact alternate P.ringProfile (fun x => x ∈ p.A) p.table.side P.label P.stay

def rotations := P.alternating.choose

lemma rotations_label : P.rotations.label = P.label := P.alternating.choose_spec.1

lemma rotations_edge (i : ↥P.positions) (b : Bool) :
    P.ringGraph.Adj i.val (P.rotations.turn b i).val :=
  P.alternating.choose_spec.2 i b

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaRotations

/- Lovasz.VistaEncode -/
section PartVistaEncode

/-! # Numbering cycles while retaining the actual turns -/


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

/-- Number the cycles only to interface with the earlier list theorem. -/
abbrev Code := Fin (Fintype.card P.Cycle)
def number : P.Cycle ≃ P.Code := Fintype.equivFin _

def turns : Turns Γ P.positions P.Code where
  label x := P.number (P.label x)
  turn := P.rotations.turn
  undo := P.rotations.undo
  stay := by
    intro b x
    exact congrArg P.number (P.stay _ _ (P.rotations_edge x b).symm)
  two := P.rotations.two
  edge := P.rotations.edge

lemma small (c : P.Code) : (univ.filter fun x => P.turns.label x = c).card ≤ Six.maxOrder a := by
  obtain ⟨l,rfl⟩ := P.number.surjective c
  simpa only [turns,P.number.injective.eq_iff] using P.size_at l

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaEncode

/- Lovasz.VistaRowEnds -/
section PartVistaRowEnds

/-! # Row positions avoid the attachment points and boundary paths do not join two sources -/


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

lemma positions_clear : Disjoint P.positions (L.seam p s) := by
  refine disjoint_left.mpr fun x h m => ?_
  obtain ⟨i,_,b⟩ := mem_biUnion.mp h
  obtain ⟨k,_,e⟩ := mem_biUnion.mp m
  have c := (P.frame i).ring.subset b
  have same : i = k := by
    by_contra ne
    exact disjoint_left.mp (L.box_disjoint i k ne)
      (mem_union_left _ (mem_union_right _ c)) (L.into_box k e)
  subst k
  rcases mem_union.mp e with l|r
  · exact disjoint_left.mp (L.by_row i) l c
  exact disjoint_left.mp (L.panel_clear i) (mem_union_right _ c) r

lemma row_avoids (e : P.rowGraph.Adj x y)
    (hx : x ∈ L.ends p s 0) (hy : y ∈ L.ends p s 0) : False := by
  obtain ⟨i,h⟩ := e
  have same : i = 0 := by
    by_contra ne
    exact disjoint_left.mp (L.box_disjoint i 0 ne)
      ((P.local_profile i).inside h) (mem_union_left _ (mem_union_left _ hx))
  subst i
  rcases h with g|g
  · obtain ⟨j,m⟩ := g
    have entry {z : V} (l : z ∈ L.ends p s 0)
        (r : z ∈ ((P.frame 0).leg (P.selection 0) j).support) : z = j.val := by
      rcases (P.frame 0).options.internal ((P.frame 0).branch (P.selection 0) j) z r with a|a|a
      · exact a
      · exact (disjoint_left.mp (L.by_row 0) l
          (by rw [a]; exact (P.frame 0).in_band _)).elim
      exact (disjoint_left.mp (L.by_row 0) l ((P.frame 0).ring.remaining_subset a)).elim
    exact m.adj_sub.ne ((entry hx (Walk.mem_support_of_adj_toSubgraph m)).trans
      (entry hy (Walk.mem_support_of_adj_toSubgraph m.symm)).symm)
  have no : x ∉ L.panels p s 0 := disjoint_left.mp (L.panel_clear 0) (mem_union_left _ hx)
  have out := (P.row_fits 0).inactive x no (disjoint_left.mp (L.by_row 0) hx)
  have t : y ∈ (P.rowInsert 0).neighborSet x := g
  rw [out] at t
  exact t

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaRowEnds

/- Lovasz.VistaVariablePiece -/
section PartVistaVariablePiece

/-! # The final insertion only uses the unoccupied reserve -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

open Insertion
variable (h : Fits G A B U (Charges.rest Z))
include h

omit [Fintype V] in
lemma variable_profile (sub : G ≤ Γ) :
    Profile Γ G ((A ∪ B) ∪ (U \ Z)) (A ∪ B) := by
  refine ⟨sub,subset_union_left,?_⟩
  intro x
  by_cases m : x ∈ A ∪ B
  · rw [h.outer _ m,ite_eq_left m]
  rw [ite_eq_right m]
  by_cases n : x ∈ U
  · rw [h.amount x n]
    by_cases k : x ∈ Z
    · have out : x ∉ (A ∪ B) ∪ (U \ Z) :=
        fun v => (mem_sdiff.mp ((mem_union.mp v).resolve_left m)).2 k
      rw [Charges.rest,ite_eq_left k,ite_eq_right out]
    have a : x ∈ (A ∪ B) ∪ (U \ Z) := mem_union_right _ (mem_sdiff.mpr ⟨n,k⟩)
    rw [Charges.rest,ite_eq_right k,ite_eq_left a]
  have b : x ∉ (A ∪ B) ∪ (U \ Z) := by
    intro k
    exact n (mem_sdiff.mp ((mem_union.mp k).resolve_left m)).1
  rw [h.inactive x m n,Set.ncard_empty,ite_eq_right b]

omit [Fintype V] in
lemma variable_exit (m : x ∈ U \ Z) : ∃ y ∈ B, G.Adj x y := by
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  have two : Charges.rest Z x = 2 := by simp [Charges.rest,b]
  obtain ⟨z,_,y,k,eq⟩ := h.through x a two
  exact ⟨y,k,show y ∈ G.neighborSet x by rw [eq]; simp⟩

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaVariablePiece

/- Lovasz.VistaFilled -/
section PartVistaFilled

/-! # Instantiating the variable insertion after any eligible network -/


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

/-- An actual realization of the variable insertion graph on the
remaining locations. The set Z contains exactly the network vertices. -/
structure Filled (P : Pipeline J p s L a) (Z : Finset V) where
  graph : SimpleGraph V
  inside : Z ⊆ L.rest p s
  supported : graph ≤ P.flexible.graph
  fits : Fits graph (L.cell p s (boundary 0 false)) (L.cell p s (boundary 0 true))
    (L.rest p s) (Charges.rest Z)

open TableOfBands

theorem fill (A : Assignment J p j s D a) (E : Star p j s (D.idx true))
    (Q : Finset V) (M : MatchedRoots p.A Q) (h : A.Eligible Q) (cost : Affordable M R d)
    (N : A.Run (Q ∪ E.pair)) : Nonempty (P.Filled N.vertices) := by
  obtain ⟨H,sub,f,_⟩ := P.flexible.insert A E Q M h cost N
  exact ⟨⟨H,N.reserved.trans L.covers,sub,f⟩⟩

namespace Filled
variable {P : Pipeline J p s L a} {Z₀ : Finset V} (H : P.Filled Z₀)

lemma support : Profile Γ H.graph (L.ends p s 0 ∪ (L.rest p s \ Z₀)) (L.ends p s 0) :=
  variable_profile H.fits (H.supported.trans P.flexible.station.sub)

lemma reaches (h : x ∈ L.rest p s \ Z₀) :
    ∃ y ∈ L.ends p s 0, H.graph.Adj x y := by
  obtain ⟨y,m,e⟩ := variable_exit H.fits h
  exact ⟨y,mem_union_right _ m,e⟩

end Filled

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaFilled

/- Lovasz.VistaParallel -/
section PartVistaParallel

/-! # Combining two degree profiles on disjoint supports -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

namespace Profile

lemma parallel (h : Profile Γ G S T) (k : Profile Γ H U A) (d : Disjoint S U) :
    Profile Γ (G ⊔ H) (S ∪ U) (T ∪ A) := by
  refine ⟨sup_le h.sub k.sub,union_subset_union h.roots k.roots,?_⟩
  intro x
  have diff (x y) (e : G.Adj x y) (f : H.Adj x y) :=
    disjoint_left.mp d (h.inside e) (k.inside f)
  rw [degree_sup diff,h.degree,k.degree]
  by_cases l : x ∈ S
  · have no : x ∉ U := disjoint_left.mp d l
    have out : x ∉ A := fun b => no (k.roots b)
    simp [l,no,out]
  have out : x ∉ T := fun b => l (h.roots b)
  simp [l,out]

end Profile

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaParallel

/- Lovasz.VistaStitch -/
section PartVistaStitch

/-! # Gluing the chosen chains, row edges and variable edges -/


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

def outside := C.chains ⊔ H.graph
def graph := P.rowGraph ⊔ C.outside H

def extra (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) (L : Design D)
    (Z : Finset V) :=
  L.chainSpace p s ∪ (L.ends p s 0 ∪ (L.rest p s \ Z))

lemma outside_profile :
    Profile Γ (C.outside H) (extra p s L Z₀) (L.seam p s) := by
  rw [L.split_ports]
  exact C.chain_profile.parallel H.support
    (L.clean.mono_right (union_subset_union (Subset.refl _) sdiff_subset))

lemma joint : L.allRows p s ∩ extra p s L Z₀ ⊆ L.seam p s := by
  intro z h
  obtain ⟨m,k⟩ := mem_inter.mp h
  rcases mem_union.mp k with l|r
  · rw [L.components] at l
    rcases mem_union.mp l with a|a
    · exact L.border_sub a
    obtain ⟨i,_,e⟩ := mem_biUnion.mp a
    exact (disjoint_left.mp (L.off_rows i) m e).elim
  rcases mem_union.mp r with b|b
  · exact L.ends_here 0 b
  exact (disjoint_left.mp L.leftover m (mem_sdiff.mp b).1).elim

lemma row_twice (m : x ∈ L.allRows p s)
    (n : x ∈ L.ends p s 0 ∪ (L.rest p s \ Z₀)) : x ∈ L.ends p s 0 :=
  (mem_union.mp n).resolve_right (fun h => disjoint_left.mp L.leftover m (mem_sdiff.mp h).1)

lemma separate (x y) (e : P.rowGraph.Adj x y) (f : (C.outside H).Adj x y) : False := by
  obtain ⟨a,b⟩ := P.row_profile.both e
  rcases f with l|r
  · exact (C.cross l).elim (fun n => n a) (fun n => n b)
  obtain ⟨m,n⟩ := H.support.both r
  exact P.row_avoids e (row_twice a m) (row_twice b n)

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaStitch

/- Lovasz.VistaLinkDegree -/
section PartVistaLinkDegree

/-! # Exact degrees of the entire physical link graph -/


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

include H in
lemma all_selected : L.allRows p s ∪ extra p s L Z₀ = p.addr.chosen j s \ Z₀ := by
  have away : Disjoint (L.allRows p s ∪ L.chainSpace p s) (L.rest p s) :=
    disjoint_union_left.mpr ⟨L.leftover,L.clean.mono_right subset_union_right⟩
  have inc : L.ends p s 0 ⊆ L.allRows p s := (L.ends_here _).trans L.into_rows
  rw [← L.full,extra,← union_assoc,← union_assoc,union_eq_left.mpr (inc.trans subset_union_left)]
  refine Subset.antisymm ?_ ?_
  · intro x m
    rcases mem_union.mp m with h|h
    · exact mem_sdiff.mpr ⟨mem_union_left _ h,fun b => disjoint_left.mp away h (H.inside b)⟩
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_union_right _ a,b⟩
  intro x m
  obtain ⟨h,b⟩ := mem_sdiff.mp m
  rcases mem_union.mp h with l|r
  · exact mem_union_left _ l
  exact mem_union_right _ (mem_sdiff.mpr ⟨r,b⟩)

/-- The link paths cover precisely the remaining selected locations,
with degree one at every position and degree two everywhere else. -/
theorem profile :
    Profile Γ (C.graph H) (p.addr.chosen j s \ Z₀) P.positions := by
  have a := P.row_profile.glue (C.outside_profile H) joint P.positions_clear (C.separate H)
  rw [all_selected H] at a
  exact a

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaLinkDegree

/- Lovasz.VistaFindEnd -/
section PartVistaFindEnd

/-! # Following a boundary path or a pair of matchings to an endpoint -/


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

def EndsAtPosition (x : V) := ∃ y ∈ P.positions, (C.graph H).Reachable x y

lemma chain_sub : C.chains ≤ C.graph H := le_sup_left.trans le_sup_right
lemma insert_sub (i : Row d) : P.rowInsert i ≤ C.graph H := by
  intro x y e
  exact Or.inl ⟨i,Or.inr e⟩
lemma legs_sub (i : Row d) : (P.frame i).legs (P.selection i) ≤ C.graph H := by
  intro x y e
  exact Or.inl ⟨i,Or.inl e⟩

lemma extend (e : (C.graph H).Reachable x y) (h : C.EndsAtPosition H y) :
    C.EndsAtPosition H x := by
  obtain ⟨z,hz,k⟩ := h
  exact ⟨z,hz,e.trans k⟩

lemma leg {i} (m : (P.frame i).covered (P.selection i) x) : C.EndsAtPosition H x := by
  obtain ⟨z,a,b⟩ := Mesh.Row.leg_out _ _ (C.legs_sub H i) m
  exact ⟨z,P.position i a,b⟩

lemma at_boundary {i} (m : x ∈ L.ends p s i) : C.EndsAtPosition H x :=
  C.leg H ((P.frame i).covers_source (P.selection i) m)

lemma at_outer (b : Bool) (m : x ∈ L.ordinaryEnd p s b) : C.EndsAtPosition H x := by
  obtain ⟨i,h⟩ := (L.ordinaryEnd_iff b).mp m
  apply C.at_boundary H (i := i.succ)
  cases b
  · exact mem_union_left _ h
  exact mem_union_right _ h

lemma at_chain {c : Option (Row d)}
    (done : ∀ y ∈ L.target p s c, C.EndsAtPosition H y)
    (m : x ∈ L.source p s c ∪ L.cell p s (middle c)) : C.EndsAtPosition H x := by
  obtain ⟨y,my,p⟩ := C.forward m
  exact C.extend H (p.mono (C.chain_sub H)) (done y my)

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaFindEnd

/- Lovasz.VistaReachRows -/
section PartVistaReachRows

/-! # Reverse induction along the chain order -/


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

lemma across_row (i : Row d)
    (more : ∀ y ∈ L.cell p s (matching i true), C.EndsAtPosition H y) :
    ∀ x ∈ L.cell p s (matching i false), C.EndsAtPosition H x := by
  intro x h
  obtain ⟨y,k,r⟩ := Mesh.Row.from_left _ _ (P.row_fits i) h
  apply C.extend H (r.mono (C.insert_sub H i))
  rcases mem_union.mp k with l|l
  · exact more _ l
  exact ⟨y,P.position i l,.rfl⟩

lemma right (i : Row d) : ∀ x ∈ L.cell p s (matching i true), C.EndsAtPosition H x := by
  induction i using Fin.reverseInduction with
  | last =>
    intro x h
    exact C.at_chain H (c := none) (fun y m => C.at_outer H true m) (mem_union_left _ h)
  | cast k ih =>
    intro x h
    have a : x ∈ L.source p s (some k.succ) := by rw [L.after]; exact h
    exact C.at_chain H (c := some k.succ) (C.across_row H k.succ ih) (mem_union_left _ a)

lemma left (i : Row d) : ∀ x ∈ L.cell p s (matching i false), C.EndsAtPosition H x :=
  C.across_row H i (C.right H i)

lemma target_done (c) : ∀ y ∈ L.target p s c, C.EndsAtPosition H y := by
  cases c with
  | none => exact fun y h => C.at_outer H true h
  | some i => exact C.left H i

lemma at_cycle (i : Row d) (h : x ∈ L.cycles p s i) : C.EndsAtPosition H x := by
  by_cases m : (P.frame i).covered (P.selection i) x
  · exact C.leg H m
  rcases Mesh.Row.from_inner _ _ (P.row_fits i) h m with a|⟨y,u,k⟩
  · exact ⟨x,P.position i a,.rfl⟩
  exact C.extend H (k.reachable.mono (C.insert_sub H i)) (C.right H i y u)

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaReachRows

/- Lovasz.VistaEndAtPosition -/
section PartVistaEndAtPosition

/-! # Every component of the assembled link graph contains a cycle position -/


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

lemma at_row (m : x ∈ L.allRows p s) : C.EndsAtPosition H x := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp m
  rcases mem_union.mp h with k|k
  · rcases mem_union.mp k with l|l
    · exact C.at_boundary H l
    exact C.at_cycle H i l
  rcases mem_union.mp k with l|l
  · exact C.left H i x l
  exact C.right H i x l

/-- Every component on the selected locations outside the network
contains a position. Reverse induction gives a terminating walk even
for paths that cross many matching layers. -/
theorem escapes (m : x ∈ p.addr.chosen j s \ Z₀) : C.EndsAtPosition H x := by
  rw [← all_selected H] at m
  rcases mem_union.mp m with a|a
  · exact C.at_row H a
  rcases mem_union.mp a with k|k
  · rw [L.components] at k
    rcases mem_union.mp k with b|b
    · exact C.at_row H (L.into_rows (L.border_sub b))
    obtain ⟨i,_,h⟩ := mem_biUnion.mp b
    exact C.at_chain H (C.target_done H i) (mem_union_right _ h)
  rcases mem_union.mp k with m|m
  · exact C.at_boundary H m
  obtain ⟨y,l,e⟩ := H.reaches m
  exact C.extend H (e.reachable.mono (le_sup_right.trans le_sup_right)) (C.at_boundary H l)

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaEndAtPosition

/- Lovasz.VistaAcyclic -/
section PartVistaAcyclic

/-! # From the degree profile and component endpoints to a forest -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

namespace Profile

variable (h : Profile Γ G S T)
include h in
omit [Fintype V] in
lemma needed_degrees (x : V) :
    (G.neighborSet x).ncard = needed ((S : Set V) \ (T : Set V)) (T : Set V) x := by
  rw [h.degree,needed]
  by_cases t : x ∈ T
  · simp [t]
  by_cases s : x ∈ S <;> simp [s,t]

def forest (h : Profile Γ G S T)
    (esc : ∀ x ∈ S, ∃ y ∈ T, G.Reachable x y) :
    Six.Forest Γ ((S : Set V) \ (T : Set V)) (T : Set V) where
  paths := G
  allowed := h.sub
  degree := h.needed_degrees
  acyclic := Lovasz.Ten.Phase.acyclic_of_escape h.needed_degrees
    (Set.disjoint_left.mpr fun _ a b => a.2 b) (fun x hx => esc x hx.1)

end Profile

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaAcyclic

/- Lovasz.VistaLinkForest -/
section PartVistaLinkForest

/-! # The actual link graph is a forest before the cuts -/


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

/-- Acyclic link graph on the actual locations. Its endpoints are
all positions. The marked cuts and alternating matching edges are
still to be handled after this step. -/
def linkForest : Six.Forest Γ (((p.addr.chosen j s \ Z₀ : Finset V) : Set V) \
    (P.positions : Set V)) (P.positions : Set V) :=
  (C.profile H).forest (fun _ h => C.escapes H h)

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaLinkForest

/- Lovasz.TenSpeed -/
section PartTenSpeed

/-! # Explicit exponential bounds for missing one mark in every block -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

def gap (h : ℕ) : ℝ := 1/2^h
def speed (h : ℕ) : ℝ := gap h / h
def allow (h n : ℕ) (z : ℝ) := (2:ℝ)^n * exp (z*gap h - n*speed h)

variable {h n : ℕ}

lemma gap_pos (h : ℕ) : 0 < gap h := by unfold gap; positivity
lemma speed_pos (hp : 0 < h) : 0 < speed h := div_pos (gap_pos _) (by positivity)
lemma pay (hp : 0 < h) : (h:ℝ)*speed h = gap h := by
  have : 0 < (h:ℝ) := by positivity
  unfold speed
  field_simp

lemma allow_pos (h n : ℕ) (z : ℝ) : 0 < allow h n z := by unfold allow; positivity
lemma allow_add (h n m : ℕ) (z w : ℝ) :
    allow h (n+m) (z+w) = allow h n z * allow h m w := by
  unfold allow
  rw [Nat.cast_add,pow_add,show (z+w)*gap h-((n:ℝ)+m)*speed h =
    (z*gap h-n*speed h)+(w*gap h-m*speed h) by ring,Real.exp_add]
  ring

lemma allow_mono (h n : ℕ) {z w : ℝ} (le : z ≤ w) : allow h n z ≤ allow h n w :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (sub_le_sub (mul_le_mul_of_nonneg_right le (gap_pos _).le) le_rfl)) (by positivity)

lemma allow_short (hp : 0 < h) (short : n ≤ h) : (2:ℝ)^n ≤ allow h n 1 := by
  have le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr short) (speed_pos hp).le
  rw [pay hp] at le
  unfold allow
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith))

lemma allow_last (hp : 0 < h) : (2:ℝ)^(8*h) = allow h (8*h) 8 := by
  unfold allow
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc (8:ℝ),pay hp,sub_self,Real.exp_zero,mul_one]

lemma allow_block (hp : 0 < h) : (2:ℝ)^h-1 ≤ allow h h 0 := by
  unfold allow
  rw [pay hp,zero_mul,zero_sub]
  calc
    _ = (2:ℝ)^h * (-gap h+1) := by unfold gap; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

end Lovasz.Ten.Phase
end

end PartTenSpeed

/- Lovasz.TenFront -/
section PartTenFront

/-! # Counting forward arms by full blocks and a prescribed last label -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


namespace System

lemma split_front (x : X) (i j : ℕ) :
    (S.front x (i+j)).card ≤ ∑ l ∈ S.front x i, (S.front (S.go x l) j).card := by
  apply split_words (S.front x i) (fun u => S.front (S.go x u) j) i
  intro l hl
  obtain ⟨len,g⟩ := S.mem_front.mp hl
  obtain ⟨a,b⟩ := S.good_split g i
  simp [len,a,b]

lemma front_le (hp : 0 < h) (hits : S.Hits h) (x : X) (n : ℕ) :
    ((S.front x n).card:ℝ) ≤ allow h n 1 := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases small : n ≤ h
    · refine le_trans ?_ (allow_short hp small)
      exact_mod_cast (card_le_card (filter_subset (S.Good x) (words n))).trans_eq (card_words n)
    let j := n-h
    have lt : j < n := by unfold j; omega
    have len : n = h+j := by unfold j; omega
    have a : ((S.front x h).card:ℝ) ≤ (2:ℝ)^h-1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast S.at_most hits x
    rw [len,show (1:ℝ) = 0+1 by norm_num,allow_add]
    refine le_trans (Nat.cast_le.mpr (S.split_front x h j)) ?_
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _l ∈ S.front x h, allow h j 1 := sum_le_sum fun l _ => ih j lt (S.go x l)
      _ = ((S.front x h).card:ℝ) * allow h j 1 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (a.trans (allow_block hp)) (allow_pos _ _ _).le

def toLabel (x : X) (n : ℕ) (c : C) :=
  (S.front x n).filter fun u => S.label (S.go x u) = c

lemma toLabel_bound (tree : S.Tree h) (x : X) (c : C) (l : 8*h ≤ n) :
    (S.toLabel x n c).card ≤ (S.front x (n-8*h)).card := by
  let k := n-8*h
  refine card_le_card_of_injOn (fun u => List.take k u) ?_ ?_
  · intro u hu
    obtain ⟨len,g⟩ := S.mem_front.mp (mem_filter.mp hu).1
    exact S.mem_front.mpr ⟨by rw [List.length_take,len,min_eq_left (Nat.sub_le _ _)],
      (S.good_split g k).1⟩
  · intro u hu v hv eq
    change u.take k = v.take k at eq
    obtain ⟨a,r⟩ := mem_filter.mp hu
    obtain ⟨b,s⟩ := mem_filter.mp hv
    have la := (S.mem_front.mp a).1
    have lb := (S.mem_front.mp b).1
    have go (w : List Bool) : S.go (S.go x (w.take k)) (w.drop k) = S.go x w := by
      rw [← go_append,List.take_append_drop]
    have d := tree (S.go x (u.take k)) (u.drop k) (v.drop k)
      (by rw [List.length_drop,la]; unfold k; omega)
      (by rw [List.length_drop,lb]; unfold k; omega)
      (by rw [go,eq,go,r,s])
    exact (List.take_append_drop k u).symm.trans ((congrArg₂ List.append eq d).trans
      (List.take_append_drop k v))

lemma toLabel_le (hp : 0 < h) (hits : S.Hits h) (tree : S.Tree h)
    (x : X) (c : C) (l : 8*h ≤ n) :
    ((S.toLabel x n c).card:ℝ) * 2^(8*h) ≤ allow h n 9 := by
  calc
    _ ≤ allow h (n-8*h) 1 * 2^(8*h) := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (S.toLabel_bound tree x c l)).trans (S.front_le hp hits _ _)) (by positivity)
    _ = _ := by rw [allow_last hp,← allow_add,Nat.sub_add_cancel l]; norm_num

end System

end Lovasz.Ten.Phase
end

end PartTenFront

/- Lovasz.TenBack -/
section PartTenBack

/-! # Reversing a walk at a fixed position and accounting for its missing first link -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


namespace System

/-- Backwards travel first follows the incident link. The last matching
choice affects the final position but leaves the label unchanged. -/
def prior (x : X) (l : List Bool) := S.link (S.go (S.link x) l)

lemma step_back (x : X) (b : Bool) : S.step (S.link (S.step x b)) b = S.link x := by
  simp only [step,S.back _,S.undo _ _]

lemma back_go (x : X) (l : List Bool) :
    S.go (S.link (S.go x l)) l.reverse = S.link x := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    rw [go, List.reverse_cons,go_append,ih,go,go,step_back]

lemma prior_go (x : X) (l : List Bool) :
    S.prior (S.go x l) l.reverse = x := by rw [prior,back_go,S.back _]

lemma prior_last (x : X) (u : List Bool) (b : Bool) :
    S.label (S.prior x (u ++ [b])) = S.label (S.go (S.link x) u) := by
  rw [prior,go_append,go,go,step,S.back _,S.stay]

lemma reverse_good (g : S.Good x l) (alive : ¬ S.mark x) :
    S.Good (S.link (S.go x l)) l.reverse := by
  induction l generalizing x with
  | nil => trivial
  | cons b l ih =>
    rw [Good] at g
    rw [List.reverse_cons,good_append,go,back_go,Good,step_back,S.same]
    exact ⟨ih g.2 g.1,alive,by trivial⟩

def rear (x : X) : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (S.front (S.link x) n ×ˢ (univ : Finset Bool)).image (fun p => p.1 ++ [p.2])

lemma rear_mem (g : S.Good x l) : l.reverse ∈ S.rear (S.go x l) l.length := by
  cases l with
  | nil => simp [rear]
  | cons b l =>
    rw [Good] at g
    rw [List.length_cons,rear,List.reverse_cons,go]
    refine mem_image.mpr ⟨(l.reverse,b),mem_product.mpr ⟨?_,mem_univ _⟩,rfl⟩
    rw [mem_front]
    exact ⟨List.length_reverse,S.reverse_good g.2 g.1⟩

end System

end Lovasz.Ten.Phase
end

end PartTenBack

/- Lovasz.TenRear -/
section PartTenRear

/-! # Counting backward arms and conditioning on the opposite cycle -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


namespace System

def fromLabel (x : X) (n : ℕ) (c : C) :=
  (S.rear x n).filter fun u => S.label (S.prior x u) = c

lemma rear_step (x : X) (n : ℕ) :
    (S.rear x (n+1)).card ≤ (S.front (S.link x) n).card*2 := by
  rw [rear]
  exact card_image_le.trans (by rw [card_product]; simp)

lemma fromLabel_step (x : X) (n : ℕ) (c : C) :
    (S.fromLabel x (n+1) c).card ≤ (S.toLabel (S.link x) n c).card*2 := by
  let T := (S.toLabel (S.link x) n c) ×ˢ (univ : Finset Bool)
  have sub : S.fromLabel x (n+1) c ⊆ T.image (fun p => p.1 ++ [p.2]) := by
    intro l hl
    obtain ⟨a,b⟩ := mem_filter.mp hl
    rw [rear] at a
    obtain ⟨⟨w,t⟩,m,rfl⟩ := mem_image.mp a
    change S.label (S.prior x (w ++ [t])) = c at b
    rw [prior_last] at b
    exact mem_image.mpr ⟨(w,t),mem_product.mpr
      ⟨mem_filter.mpr ⟨(mem_product.mp m).1,b⟩,mem_univ _⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp [T]))

lemma rear_le (hp : 0 < h) (hits : S.Hits h) (x : X) (n : ℕ) :
    ((S.rear x n).card:ℝ) ≤ allow h n 2 := by
  cases n with
  | zero =>
    rw [rear,card_singleton,Nat.cast_one]
    simpa using (allow_short hp (Nat.zero_le h)).trans (allow_mono h 0 (by norm_num : (1:ℝ) ≤ 2))
  | succ n =>
    rw [show (2:ℝ) = 1+1 by norm_num,allow_add]
    have one : (2:ℝ) ≤ allow h 1 1 := by simpa using allow_short hp (show 1 ≤ h from hp)
    refine le_trans (Nat.cast_le.mpr (S.rear_step x n)) ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul (S.front_le hp hits _ _) one (by norm_num) (allow_pos _ _ _).le

lemma fromLabel_le (hp : 0 < h) (hits : S.Hits h) (tree : S.Tree h)
    (x : X) (c : C) (l : 8*h < n) :
    ((S.fromLabel x n c).card:ℝ) * 2^(8*h) ≤ allow h n 10 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [show (10:ℝ) = 9+1 by norm_num,allow_add]
    have one : (2:ℝ) ≤ allow h 1 1 := by simpa using allow_short hp (show 1 ≤ h from hp)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (S.fromLabel_step x n c))
      (by positivity : 0 ≤ (2:ℝ)^(8*h))).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_right_comm]
    exact mul_le_mul (S.toLabel_le hp hits tree _ _ (by omega)) one
      (by norm_num) (allow_pos _ _ _).le

end System

end Lovasz.Ten.Phase
end

end PartTenRear

/- Lovasz.TenArms -/
section PartTenArms

/-! # Counting both arms from a decision with a common endpoint label -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


namespace System

def pairs (x : X) (i j : ℕ) :=
  (S.rear x i ×ˢ S.front x j).filter fun p =>
    S.label (S.go x p.2) = S.label (S.prior x p.1)

lemma count_left (x : X) (i j : ℕ) :
    ((S.pairs x i j).card:ℝ) =
      ∑ u ∈ S.rear x i, ((S.toLabel x j (S.label (S.prior x u))).card:ℝ) := by
  have eq (s : Finset (List Bool)) : (s.card:ℝ) = ∑ _ ∈ s, (1:ℝ) := by simp
  rw [show ((S.pairs x i j).card:ℝ) = ∑ _ ∈ S.pairs x i j, (1:ℝ) by simp,
    pairs,sum_filter,sum_product]
  exact sum_congr rfl fun u _ => by rw [eq,toLabel,sum_filter]

lemma count_right (x : X) (i j : ℕ) :
    ((S.pairs x i j).card:ℝ) =
      ∑ u ∈ S.front x j, ((S.fromLabel x i (S.label (S.go x u))).card:ℝ) := by
  have eq (s : Finset (List Bool)) : (s.card:ℝ) = ∑ _ ∈ s, (1:ℝ) := by simp
  rw [show ((S.pairs x i j).card:ℝ) = ∑ _ ∈ S.pairs x i j, (1:ℝ) by simp,
    pairs,sum_filter,sum_product,sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [eq,fromLabel,sum_filter]
  exact sum_congr rfl fun v _ => by simp [eq_comm]

theorem pairs_le (hp : 0 < h) (hits : S.Hits h) (tree : S.Tree h) (x : X)
    (long : 16*h < i+j) :
    ((S.pairs x i j).card:ℝ) * 2^(8*h) ≤ allow h (i+j) 11 := by
  by_cases last : 8*h ≤ j
  · rw [count_left,Finset.sum_mul,show (11:ℝ) = 2+9 by norm_num,allow_add]
    refine (sum_le_sum (fun u _ => S.toLabel_le hp hits tree x (S.label (S.prior x u)) last)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (S.rear_le hp hits _ _) (allow_pos _ _ _).le
  · have far : 8*h < i := by omega
    rw [count_right,Finset.sum_mul,show (11:ℝ) = 10+1 by norm_num,allow_add]
    refine (sum_le_sum (fun u _ => S.fromLabel_le hp hits tree x (S.label (S.go x u)) far)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (S.front_le hp hits _ _) (allow_pos _ _ _).le

end System

end Lovasz.Ten.Phase
end

end PartTenArms

/- Lovasz.TenTrace -/
section PartTenTrace

/-! # Events that prescribe one matching choice on each visited cycle -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


open Lovasz.Simplified Lovasz.Selection Lovasz.Seven.Marks Lovasz.Six.Cuts

namespace System

def seen (x : X) : List Bool → List C
  | [] => []
  | b :: l => S.label x :: seen (S.step x b) l

def Fits (x : X) : List Bool → (C → Bool) → Prop
  | [], _ => True
  | b :: l, z => z (S.label x) = b ∧ Fits (S.step x b) l z

@[simp] lemma seen_length (x : X) (l : List Bool) :
    (S.seen x l).length = l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => simp [seen,ih]

lemma seen_append (x : X) (u v : List Bool) :
    S.seen x (u ++ v) = S.seen x u ++ S.seen (S.go x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih => simp [seen,go,ih]

lemma fits_append (x : X) (u v : List Bool) (z : C → Bool) :
    S.Fits x (u ++ v) z ↔ S.Fits x u z ∧ S.Fits (S.go x u) v z := by
  induction u generalizing x with
  | nil => simp [Fits,go]
  | cons b u ih => simp [Fits,go,ih,and_assoc]

lemma visit {c : C} (inWalk : c ∈ S.seen x l) :
    ∃ u v, l = u ++ v ∧ v ≠ [] ∧ S.label (S.go x u) = c := by
  induction l generalizing x with
  | nil => simp [seen] at inWalk
  | cons b l ih =>
    rw [seen,List.mem_cons] at inWalk
    rcases inWalk with a|a
    · exact ⟨[],b::l,rfl,by simp,a.symm⟩
    obtain ⟨u,v,m,ne,hc⟩ := ih a
    exact ⟨b::u,v,by rw [m,List.cons_append],ne,hc⟩

lemma fits_dep (x : X) (l : List Bool) :
    Depends (S.seen x l).toFinset (S.Fits x l) := by
  induction l generalizing x with
  | nil => intro z w _; rfl
  | cons b l ih =>
    intro z w eq
    rw [Fits,Fits,eq _ (by simp [seen])]
    exact and_congr Iff.rfl (ih _ z w fun c h => eq c (by simp [seen,h]))

lemma fair [Fintype C] (nd : (S.seen x l).Nodup) :
    prob (toss (1/2)) (S.Fits x l) = (1/2:ℝ)^l.length := by
  have law' := law (I := C) (p := 1/2) (by norm_num) (by norm_num)
  induction l generalizing x with
  | nil => simpa [prob,Fits] using joint_total _ law'
  | cons b l ih =>
    rw [seen,List.nodup_cons] at nd
    have dis (z w : C → Bool) (eq : ∀ c, c ∉ ({S.label x} : Finset C) → z c = w c) :=
      S.fits_dep (S.step x b) l z w (fun c hc => eq c (by
        intro a
        exact nd.1 (by rw [← mem_singleton.mp a]; exact List.mem_toFinset.mp hc)))
    have eq : S.Fits x (b::l) = fun z => allSet {S.label x} b z ∧ S.Fits (S.step x b) l z := by
      funext z
      simp [Fits,allSet]
    rw [eq,factor _ law' _ _ _ (reads _ b) dis,flag_prob,ih nd.2,List.length_cons,pow_succ']
    cases b <;> norm_num

end System

end Lovasz.Ten.Phase
end

end PartTenTrace

/- Lovasz.TenRooted -/
section PartTenRooted

/-! # Covering label-simple returns by pairs of arms at a prescribed decision -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


namespace System

structure Loop (x : X) (l : List Bool) : Prop where
  pos : l ≠ []
  good : S.Good x l
  closed : S.label (S.go x l) = S.label x
  fresh : (S.seen x l).Nodup

variable [Fintype X]

def events (n : ℕ) : Finset (X × List Bool) :=
  (univ ×ˢ words n).filter fun a => S.Loop a.1 a.2

def spots (c : C) := univ.filter fun x => S.label x = c
def through (n : ℕ) (c : C) :=
  (S.events n).filter fun a => c ∈ S.seen a.1 a.2

@[simp] lemma mem_events {a : X × List Bool} :
    a ∈ S.events n ↔ a.2.length = n ∧ S.Loop a.1 a.2 := by
  simp [events]

def merge (x : X) (p : List Bool × List Bool) :=
  (S.prior x p.1, p.1.reverse ++ p.2)

def atIndex (n i : ℕ) (c : C) :=
  (S.spots c).biUnion fun x => (S.pairs x i (n-i)).image (S.merge x)

lemma through_sub (c : C) (n : ℕ) :
    S.through n c ⊆ (range n).biUnion fun i => S.atIndex n i c := by
  rintro ⟨x,l⟩ h
  obtain ⟨m,visit⟩ := mem_filter.mp h
  obtain ⟨len,bad⟩ := S.mem_events.mp m
  change l.length = n at len
  change S.Loop x l at bad
  obtain ⟨a,b,rfl,ne,e⟩ := S.visit visit
  rw [List.length_append] at len
  have pos : 0 < b.length := List.length_pos_iff.mpr ne
  have ok := (S.good_append _ _ _).mp bad.good
  refine mem_biUnion.mpr ⟨a.length,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨S.go x a,mem_filter.mpr ⟨mem_univ _,e⟩,mem_image.mpr ⟨(a.reverse,b),?_,?_⟩⟩⟩
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨S.rear_mem ok.1,
      S.mem_front.mpr ⟨show b.length = n-a.length by omega,ok.2⟩⟩,?_⟩
    change S.label (S.go (S.go x a) b) = S.label (S.prior (S.go x a) a.reverse)
    rw [prior_go,← go_append,bad.closed]
  · simp only [merge,prior_go,List.reverse_reverse]

end System

end Lovasz.Ten.Phase
end

end PartTenRooted

/- Lovasz.TenThrough -/
section PartTenThrough

/-! # Summing over positions of one cycle and all indices of a decision -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


namespace System

variable [Fintype X]

def Short (h : ℕ) := ∀ c, (S.spots c).card ≤ 2^h

lemma atIndex_le (hp : 0 < h) (hits : S.Hits h) (tree : S.Tree h)
    (short : S.Short h) (c : C) (long : 16*h < n) (idx : i < n) :
    ((S.atIndex n i c).card:ℝ)*2^(8*h) ≤ 2^h * allow h n 11 := by
  have base (x : X) :
      (((S.pairs x i (n-i)).image (S.merge x)).card:ℝ)*2^(8*h) ≤ allow h n 11 := by
    have bound := S.pairs_le (i := i) (j := n-i) hp hits tree x (by omega)
    rw [Nat.add_sub_of_le idx.le] at bound
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le)
      (by positivity)).trans bound
  unfold atIndex
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le)
      (by positivity : 0 ≤ (2:ℝ)^(8*h))).trans ?_
  rw [Nat.cast_sum,Finset.sum_mul]
  refine (sum_le_sum (fun x _ => base x)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast short c) (allow_pos _ _ _).le

theorem through_le (hp : 0 < h) (hits : S.Hits h) (tree : S.Tree h)
    (short : S.Short h) (c : C) (n : ℕ) :
    ((S.through n c).card:ℝ)*2^(8*h) ≤ n * (2^h * allow h n 11) := by
  by_cases long : 16*h < n
  · have le := (card_le_card (S.through_sub c n)).trans card_biUnion_le
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
      (by positivity : 0 ≤ (2:ℝ)^(8*h))).trans ?_
    rw [Nat.cast_sum,Finset.sum_mul]
    refine (sum_le_sum (fun i hi => S.atIndex_le hp hits tree short c long
      (mem_range.mp hi))).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]
  · have emp : S.through n c = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨len,bad⟩ := S.mem_events.mp (mem_filter.mp ha).1
      exact long (len ▸ S.long tree bad.pos bad.closed)
    rw [emp,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (allow_pos _ _ _).le)

end System

end Lovasz.Ten.Phase
end

end PartTenThrough

/- Lovasz.TenRate -/
section PartTenRate

/-! # Cycle bit charges for h at least eight -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

def fee (h : ℕ) : ℝ := (gap h)^3

variable {h : ℕ}

lemma scale (big : 8 ≤ h) : 16*(h:ℝ) ≤ (2:ℝ)^h := by
  induction h, big using Nat.le_induction with
  | base => norm_num
  | succ n large ih =>
    rw [Nat.cast_succ,pow_succ]
    have : (8:ℝ) ≤ n := by exact_mod_cast large
    linarith

lemma gap_small (big : 8 ≤ h) : 22*gap h ≤ 1 := by
  unfold gap
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  have z : (8:ℝ) ≤ h := by exact_mod_cast big
  linarith [scale big]

lemma speed_le (big : 8 ≤ h) : speed h ≤ 1 := by
  have hp : (8:ℝ) ≤ h := by exact_mod_cast big
  unfold speed
  rw [div_le_iff₀ (by linarith : (0:ℝ) < h)]
  linarith [gap_small big]

lemma fee_le (big : 8 ≤ h) : 2*fee h ≤ speed h/2 := by
  have hp : (8:ℝ) ≤ h := by exact_mod_cast big
  have hi := scale big
  have low : (1:ℝ) ≤ 2^h := by linarith
  have pos : 0 < (h:ℝ) := by linarith
  unfold speed fee gap
  field_simp
  nlinarith only [low,hi,hp]

lemma fee_half (big : 8 ≤ h) : fee h ≤ 1/2 := by
  linarith [speed_le big,fee_le big]

lemma exp_small (big : 8 ≤ h) : exp (11*gap h) ≤ 2 := by
  rw [← neg_neg (11*gap h),Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (-(11*gap h)),gap_small big]

lemma total_small (big : 8 ≤ h) :
    (2^h*2)*(4/speed h)^2 ≤ fee h * 2^(8*h) := by
  have hp : 0 < h := by omega
  have hi := pow_le_pow_left₀ (by positivity) (scale big) 2
  have hh := sq_nonneg (h:ℝ)
  rw [mul_comm 8 h,pow_mul]
  unfold speed fee gap
  field_simp
  linarith only [hi,hh]

end Lovasz.Ten.Phase
end

end PartTenRate

/- Lovasz.TenSeries -/
section PartTenSeries

/-! # An explicit finite bound on the length-weighted exponential series -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

lemma series_identity (a : ℝ) (m : ℕ) :
    (1-a)^2 * (∑ n ∈ range m, (n:ℝ)*a^n) +
      (1-a)*m*a^m = a-a^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_succ,pow_succ a (m+1),pow_succ a m]
    rw [pow_succ a m] at ih
    linarith only [ih]

lemma series_bound {a t : ℝ} (nn : 0 ≤ a) (pos : 0 < t) (small : t ≤ 1-a) (m : ℕ) :
    (∑ n ∈ range m, (n:ℝ)*a^n) ≤ (1/t)^2 := by
  have keep : 0 ≤ 1-a := pos.le.trans small
  rw [div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le small 2)
    (sum_nonneg fun n _ => by positivity)) ?_
  linarith only [series_identity a m,keep,pow_nonneg nn (m+1),
    (show 0 ≤ (1-a)*m*a^m by positivity)]

lemma deficit {x : ℝ} (small : x ≤ 1) (nn : 0 ≤ x) :
    x/2 ≤ 1-exp (-x) := by
  rw [Real.exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  have high : 0 ≤ 1-x/2 := by linarith
  have z := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) high
  nlinarith

lemma decay {w : ℝ} (pos : 0 < w) (small : w ≤ 1) (m : ℕ) :
    (∑ n ∈ range m, (n:ℝ)*exp (-(w/2)*n)) ≤ (4/w)^2 := by
  have far : w/4 ≤ 1-exp (-(w/2)) := by
    linarith only [deficit (show w/2 ≤ 1 by linarith) (by positivity)]
  have le := series_bound (exp_pos _).le (by positivity) far m
  rw [show 1/(w/4) = 4/w by field_simp] at le
  refine le_trans (le_of_eq (sum_congr rfl ?_)) le
  intro n _
  rw [← Real.exp_nat_mul,mul_comm (n:ℝ) (-(w/2))]

end Lovasz.Ten.Phase
end

end PartTenSeries

/- Lovasz.TenExpense -/
section PartTenExpense

/-! # Including the exponential penalty from the weighted local lemma -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

def price (h n : ℕ) := (1/2:ℝ)^n * exp (2 * fee h * n)

lemma price_nonneg (h n : ℕ) : 0 ≤ price h n := by unfold price; positivity

variable {h : ℕ}

lemma allow_price (big : 8 ≤ h) (n : ℕ) :
    allow h n 11 * price h n ≤ 2 * exp (-(speed h/2)*n) := by
  unfold allow price
  rw [mul_mul_mul_comm,← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_small big) (exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (fee_le big) (Nat.cast_nonneg (α := ℝ) n)]

lemma total_price (big : 8 ≤ h) (m : ℕ) :
    (∑ n ∈ range m, (n:ℝ)*(2^h * allow h n 11) * price h n) ≤ fee h * 2^(8*h) := by
  have hp : 0 < h := by omega
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (decay (speed_pos hp) (speed_le big) m)
    (by positivity : 0 ≤ (2:ℝ)^h*2)).trans (total_small big))
  rw [Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (allow_price big n)
    (by positivity : 0 ≤ (n:ℝ) * 2^h)]

end Lovasz.Ten.Phase
end

end PartTenExpense

/- Lovasz.TenBits -/
section PartTenBits

/-! # Exact per-label charge for a fixed length of prescribed returns -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


open Lovasz.Nine Lovasz.Selection Lovasz.Seven.Marks

namespace System
variable [Fintype X] [Fintype C]

def unitCost (h : ℕ) (a : X × List Bool) : ℝ :=
  prob (toss (1/2)) (S.Fits a.1 a.2) * exp (2*(∑ _ ∈ (S.seen a.1 a.2).toFinset, fee h))

omit [Fintype X] in
lemma unit_eq (h : ℕ) {a : X × List Bool} (size : a.2.length = n)
    (bad : S.Loop a.1 a.2) : S.unitCost h a = price h n := by
  rw [unitCost,S.fair bad.fresh,sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup bad.fresh,
    seen_length,size,price]
  ring_nf

lemma pay_length (n h : ℕ) (c : C) :
    (∑ a : S.events n, if c ∈ (S.seen a.val.1 a.val.2).toFinset then
      S.unitCost h a.val else 0) = (S.through n c).card * price h n := by
  let cost (a : X × List Bool) := if c ∈ (S.seen a.1 a.2).toFinset then S.unitCost h a else 0
  refine (sum_subtype (S.events n) (fun _ => Iff.rfl) cost).symm.trans ?_
  unfold cost
  simp only [List.mem_toFinset]
  rw [← sum_filter,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨e,b⟩ := S.mem_events.mp (mem_filter.mp ha).1
  exact S.unit_eq h e b

theorem by_length (h n : ℕ) :
    Guaranteed (toss (1/2)) (fun _ : C => fee h)
      (fun c => (S.through n c).card * price h n)
      (fun z => ∀ a ∈ S.events n, ¬ S.Fits a.1 a.2 z) := by
  refine ⟨S.events n,inferInstance,
    fun a => (S.seen a.val.1 a.val.2).toFinset,
    fun a => S.Fits a.val.1 a.val.2,fun a => S.fits_dep _ _,?_,
    fun c => (S.pay_length n h c).le,fun _ ok a ha => ok ⟨a,ha⟩⟩
  intro a
  have ne := (S.mem_events.mp a.property).2.pos
  have hlen := List.length_pos_iff.mpr ne
  apply card_pos.mp
  rw [List.toFinset_card_of_nodup (S.mem_events.mp a.property).2.fresh,seen_length]
  exact hlen

end System

end Lovasz.Ten.Phase
end

end PartTenBits

/- Lovasz.TenClean -/
section PartTenClean

/-! # Trimming a repeated cycle and proving the surviving walks are all short -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


namespace System

/-- Every unmarked matching walk has distinct decision labels. -/
def Clear (z : C → Bool) :=
  ∀ x l, S.Good x l → S.Fits x l z → (S.seen x l).Nodup

lemma fresh (z : C → Bool) (g : S.Good x l) (f : S.Fits x l z)
    (earlier : ∀ y (w : List Bool), w.length < l.length → S.Good y w →
      S.Fits y w z → w ≠ [] → S.label (S.go y w) ≠ S.label y) :
    (S.seen x l).Nodup := by
  induction l generalizing x with
  | nil => simp [seen]
  | cons b l ih =>
    rw [seen,List.nodup_cons]
    constructor
    · intro hit
      obtain ⟨a,r,eq,ne,close⟩ := S.visit hit
      subst l
      have size : (b::a).length < (b::(a++r)).length := by
        have := List.length_pos_iff.mpr ne
        rw [List.length_cons,List.length_cons,List.length_append]
        omega
      exact earlier x (b::a) size ((S.good_append x (b::a) r).mp g).1
        ((S.fits_append x (b::a) r z).mp f).1 (by simp) close
    · rw [Good] at g
      rw [Fits] at f
      exact ih g.2 f.2 fun y w lt => earlier y w (by simp; omega)

theorem no_return (z : C → Bool) (avoid : ∀ y w, S.Loop y w → ¬ S.Fits y w z)
    (g : S.Good x l) (f : S.Fits x l z) (nonempty : l ≠ []) :
    S.label (S.go x l) ≠ S.label x := by
  induction l using WellFounded.induction (measure List.length).wf generalizing x with
  | h l ih =>
    intro eq
    apply avoid x l ⟨nonempty,g,eq,?_⟩ f
    exact S.fresh z g f (fun y w lt => ih w lt)

theorem clear (z : C → Bool) (avoid : ∀ y w, S.Loop y w → ¬ S.Fits y w z) :
    S.Clear z := fun _ _ g f => S.fresh z g f fun _ _ _ => S.no_return z avoid

lemma length_le [Fintype C] (z : C → Bool) (clear : S.Clear z) (g : S.Good x l)
    (f : S.Fits x l z) : l.length ≤ Fintype.card C := by
  have le := card_le_univ (S.seen x l).toFinset
  rwa [List.toFinset_card_of_nodup (clear _ _ g f),seen_length] at le

end System

end Lovasz.Ten.Phase
end

end PartTenClean

/- Lovasz.TenMatch -/
section PartTenMatch

/-! # The matching criterion for every finite system satisfying the distinct-label condition -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


open Lovasz.Nine Lovasz.Selection Lovasz.Seven.Marks

namespace System
variable [Fintype X]

lemma budget (big : 8 ≤ h) (hits : S.Hits h) (tree : S.Tree h)
    (short : S.Short h) (c : C) (m : ℕ) :
    (∑ n ∈ range m, (S.through n c).card * price h n) ≤ fee h := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(8*h))
  rw [Finset.sum_mul]
  refine le_trans ?_ (total_price big m)
  apply sum_le_sum
  intro n _
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (S.through_le (by omega) hits tree short c n)
    (price_nonneg h n)

variable [Fintype C]

/-- A single bit per cycle suffices. Every uncut walk with these choices
has distinct decision labels and length at most the number of cycles. -/
theorem choose (big : 8 ≤ h) (hits : S.Hits h) (tree : S.Tree h)
    (short : S.Short h) : ∃ z : C → Bool, S.Clear z := by
  let m := Fintype.card C + 1
  have all := Guaranteed.family (range m) _ _ (S.by_length h)
  obtain ⟨z,_,ok⟩ := all.realize (law (by norm_num) (by norm_num))
    (fun _ => fee_half big) (fun c => S.budget big hits tree short c m)
  refine ⟨z,S.clear z ?_⟩
  intro x l bad
  have le := card_le_univ (S.seen x l).toFinset
  rw [List.toFinset_card_of_nodup bad.fresh,seen_length] at le
  exact ok l.length (mem_range.mpr (Nat.lt_succ_of_le le)) (x,l)
    (S.mem_events.mpr ⟨rfl,bad⟩)

end System

end Lovasz.Ten.Phase
end

end PartTenMatch

/- Lovasz.TenFollow -/
section PartTenFollow

/-! # Clear matching choices force every orbit to hit a marked link -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


namespace System
def next (z : C → Bool) (x : X) := S.turn (z (S.label x)) x

lemma next_involutive (z : C → Bool) : Function.Involutive (S.next z) := by
  intro x
  rw [next,next,S.stay,S.undo _ _]

theorem no_trap [Fintype C] {z : C → Bool} (clear : S.Clear z) (A : X → Prop)
    (closed : ∀ x, A x → ¬S.mark (S.next z x) ∧ A (S.link (S.next z x))) :
    ∀ x, ¬A x := by
  have walk (n : ℕ) (x : X) (a : A x) :
      ∃ l : List Bool, l.length = n ∧ S.Good x l ∧ S.Fits x l z := by
    induction n generalizing x with
    | zero => exact ⟨[],rfl,trivial,trivial⟩
    | succ n ih =>
      obtain ⟨keep,inside⟩ := closed x a
      obtain ⟨l,e,g,f⟩ := ih _ inside
      refine ⟨z (S.label x) :: l,by simp [e],?_,?_⟩
      · rw [Good]
        exact ⟨fun m => keep ((S.same _).mp m),g⟩
      · rw [Fits]; exact ⟨rfl,f⟩
  intro x a
  obtain ⟨l,e,g,f⟩ := walk (Fintype.card C + 1) x a
  have le := S.length_le z clear g f
  omega

end System

end Lovasz.Ten.Phase
end

end PartTenFollow

/- Lovasz.TenLayout -/
section PartTenLayout

/-! # Adding one of the two given matchings on each cycle of positions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

open SimpleGraph Lovasz.Six

variable {X C W : Type} {S : System X C} {G : SimpleGraph W} {U Q : Set W}


/-- The link paths after cutting the selected edges and attaching roots.
Their endpoints are exactly the marked roots and the cycle positions.
No alternating matching has yet been chosen. -/
structure Layout (S : System X C) (G : SimpleGraph W) (U Q : Set W) where
  pos : X ↪ W
  inside : ∀ x, pos x ∈ U
  sep : Disjoint U Q
  links : Forest G (U \ Set.range pos) (Q ∪ Set.range pos)
  cycle : ∀ x b, G.Adj (pos x) (pos (S.turn b x))
  free : ∀ x b, ¬links.paths.Adj (pos x) (pos (S.turn b x))
  cut : ∀ x, S.mark x → ∃ y ∈ Q, links.paths.Reachable (pos x) y
  whole : ∀ x, ¬S.mark x → links.paths.Reachable (pos x) (pos (S.link x))

namespace Layout
variable (D : Layout S G U Q)

def matching (z : C → Bool) : SimpleGraph W where
  Adj u v := ∃ x, u = D.pos x ∧ v = D.pos (S.next z x)
  symm := ⟨by
    rintro u v ⟨x,rfl,rfl⟩
    exact ⟨_,rfl,congrArg D.pos (S.next_involutive z x).symm⟩⟩
  loopless := ⟨by
    rintro u ⟨x,rfl,eq⟩
    exact (D.cycle x (z (S.label x))).ne eq⟩

lemma on_positions (z : C → Bool) : MatchingOn (D.matching z) (Set.range D.pos) := by
  intro u
  by_cases h : u ∈ Set.range D.pos
  · rw [ite_eq_left h]
    obtain ⟨x,rfl⟩ := h
    have eq : (D.matching z).neighborSet (D.pos x) = {D.pos (S.next z x)} := by
      ext y
      constructor
      · rintro ⟨w,e,rfl⟩
        rw [D.pos.injective e]
        exact rfl
      · intro e
        exact ⟨x,rfl,e⟩
    rw [eq,Set.ncard_singleton]
  · have eq : (D.matching z).neighborSet u = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨x,e,_⟩
      exact h ⟨x,e.symm⟩
    rw [eq,Set.ncard_empty,ite_eq_right h]

def graph (z : C → Bool) := D.links.paths ⊔ D.matching z

lemma allowed (z : C → Bool) : D.graph z ≤ G := by
  refine sup_le D.links.allowed ?_
  rintro u v ⟨x,rfl,rfl⟩
  exact D.cycle _ _

lemma degree [Fintype W] (z : C → Bool) (v : W) :
    ((D.graph z).neighborSet v).ncard = needed U Q v := by
  have dis (u w : W) (e : D.links.paths.Adj u w) : ¬ (D.matching z).Adj u w := by
    rintro ⟨x,rfl,rfl⟩
    exact D.free x (z (S.label x)) e
  rw [graph,degree_sup dis,D.links.degree,D.on_positions z]
  by_cases h : v ∈ Set.range D.pos
  · have inU : v ∈ U := by obtain ⟨x,rfl⟩ := h; exact D.inside x
    simp [needed,h,inU]
  · simp [needed,h]

end Layout

end Lovasz.Ten.Phase
end

end PartTenLayout

/- Lovasz.TenForest -/
section PartTenForest

/-! # The alternating choices give a path cover on the original selected locations -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

open SimpleGraph Lovasz.Six

variable {X C W : Type} {S : System X C} {G : SimpleGraph W} {U Q : Set W}


namespace Layout
variable (D : Layout S G U Q) {z : C → Bool} [Fintype C]

theorem position_escapes (clear : S.Clear z) (x : X) :
    ∃ y ∈ Q, (D.graph z).Reachable (D.pos x) y := by
  let A (u : X) := ¬ ∃ y ∈ Q, (D.graph z).Reachable (D.pos u) y
  have base : D.links.paths ≤ D.graph z := le_sup_left
  have close (u : X) (bad : A u) : ¬S.mark (S.next z u) ∧ A (S.link (S.next z u)) := by
    have edge : (D.graph z).Adj (D.pos u) (D.pos (S.next z u)) := Or.inr ⟨u,rfl,rfl⟩
    have safe : ¬S.mark (S.next z u) := by
      intro cut
      obtain ⟨y,hy,r⟩ := D.cut _ cut
      exact bad ⟨y,hy,edge.reachable.trans (r.mono base)⟩
    refine ⟨safe,?_⟩
    rintro ⟨y,hy,r⟩
    exact bad ⟨y,hy,edge.reachable.trans (((D.whole _ safe).mono base).trans r)⟩
  exact Classical.byContradiction (S.no_trap clear A close x)

variable [Fintype W]

theorem escapes (clear : S.Clear z) (v : W) (inside : v ∈ U) :
    ∃ y ∈ Q, (D.graph z).Reachable v y := by
  by_cases here : v ∈ Set.range D.pos
  · obtain ⟨x,rfl⟩ := here
    exact D.position_escapes clear x
  obtain ⟨w,hw,path⟩ := D.links.escapes v ⟨inside,here⟩
  have first : (D.graph z).Reachable v w := path.mono le_sup_left
  rcases hw with h|⟨x,rfl⟩
  · exact ⟨w,h,first⟩
  obtain ⟨y,hy,reach⟩ := D.position_escapes clear x
  exact ⟨y,hy,first.trans reach⟩

def finish (clear : S.Clear z) : Forest G U Q where
  paths := D.graph z
  allowed := D.allowed z
  degree := D.degree z
  acyclic := acyclic_of_escape (D.degree z) D.sep (D.escapes clear)

include D in
theorem forest [Fintype X] {h : ℕ} (big : 8 ≤ h) (hits : S.Hits h)
    (tree : S.Tree h) (short : S.Short h) : Nonempty (Forest G U Q) := by
  obtain ⟨z,clear⟩ := S.choose big hits tree short
  exact ⟨D.finish clear⟩

end Layout

end Lovasz.Ten.Phase
end

end PartTenForest

/- Lovasz.TenSimple -/
section PartTenSimple

/-! # Distinct-link exclusions already rule out all short returns -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n : ℕ} {x y z a b : X} {l r : List X}

namespace System

lemma ports (p : S.Trip x l y) (mem : b ∈ l) :
    b = x ∨ ∃ a ∈ l, S.label (S.link a) = S.label b := by
  induction p with
  | one x => exact Or.inl (List.mem_singleton.mp mem)
  | @more x u v l t _ ih =>
    rcases List.mem_cons.mp mem with h|h
    · exact Or.inl h
    rcases ih h with rfl|⟨a,ha,e⟩
    · exact Or.inr ⟨x,List.mem_cons_self,S.near_label t⟩
    · exact Or.inr ⟨a,List.mem_cons_of_mem _ ha,e⟩

lemma initial (p : S.Trip x l y) (mem : b ∈ l) :
    ∃ r, S.Trip x r (S.link b) ∧ r.Sublist l := by
  induction p with
  | one x =>
    rw [List.mem_singleton] at mem
    subst b
    exact ⟨[x],.one _,List.Sublist.refl _⟩
  | @more x u v l t _ ih =>
    rcases List.mem_cons.mp mem with eq|h
    · subst b
      exact ⟨[x],.one _,List.Sublist.cons_cons _ (List.nil_sublist _)⟩
    obtain ⟨r,e,sub⟩ := ih h
    exact ⟨x::r,.more t e,List.Sublist.cons_cons _ sub⟩

lemma open_prefix (exclude : S.NoReturns n) (p : S.Trip x l y) (small : l.length ≤ n)
    (distinct : (l.map S.key).Nodup) (mem : b ∈ l) :
    S.label x ≠ S.label (S.link b) := by
  obtain ⟨r,e,sub⟩ := S.initial p mem
  exact exclude _ _ _ e (sub.length_le.trans small) (distinct.sublist (sub.map _))

/-- In a shortest repeated-link obstruction, departing the same port
forces a return in the suffix. Departing its mate does so as well unless
one immediately turns back, which the definition of Near excludes. -/
lemma simple (exclude : S.NoReturns n) (p : S.Trip x l y) (small : l.length ≤ n) :
    (l.map S.key).Nodup := by
  induction p with
  | one => simp
  | @more x u v l t tail ih =>
    have le : l.length ≤ n := by simp at small; omega
    have ds := ih le
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ds⟩
    intro m
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp m
    have who : b = x ∨ b = S.link x := by
      have z : b ∈ S.key x := by rw [← eq]; simp [key]
      simpa [key] using z
    have e := S.near_label t
    rcases who with rfl|rfl
    · exact S.open_prefix exclude tail le ds hb e.symm
    · rcases S.ports tail hb with same|⟨a,ha,earlier⟩
      · exact t.1 same
      · exact S.open_prefix exclude tail le ds ha (e.symm.trans earlier.symm)

theorem no_short (exclude : S.NoReturns n) (p : S.Trip x l y) (small : l.length ≤ n) :
    S.label x ≠ S.label y :=
  exclude x l y p small (S.simple exclude p small)

end System

end Lovasz.Ten.Phase
end

end PartTenSimple

/- Lovasz.TenTree -/
section PartTenTree

/-! # A single family of forbidden returns implies injective labels on the whole tree -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


namespace System

lemma straight (nb : S.Neighbors) (x : X) (b : Bool) (l : List Bool) :
    ∃ r : List X, S.Trip (S.turn b x) r (S.go x (b::l)) ∧ r.length = l.length+1 := by
  induction l generalizing x b with
  | nil => exact ⟨[S.turn b x],.one _,rfl⟩
  | cons d l ih =>
    obtain ⟨r,t,e⟩ := ih (S.step x b) d
    have near : S.Near (S.link (S.turn b x)) (S.turn d (S.step x b)) :=
      ⟨(nb.diff _ _).symm,Or.inl ⟨d,rfl⟩⟩
    exact ⟨S.turn b x :: r,.more near t,by rw [List.length_cons,e,List.length_cons]⟩

lemma not_root (nb : S.Neighbors) (ex : S.NoReturns (32*h)) (x : X) (b : Bool)
    (short : (b::l).length ≤ 16*h) : S.label (S.go x (b::l)) ≠ S.label x := by
  obtain ⟨r,t,e⟩ := S.straight nb x b l
  rw [List.length_cons] at short
  have a := S.no_short ex t (by omega)
  rw [S.stay] at a
  exact a.symm

lemma separate (nb : S.Neighbors) (ex : S.NoReturns (32*h)) (x : X) (b d : Bool)
    (ne : b ≠ d) (a : (b::u).length ≤ 16*h) (f : (d::v).length ≤ 16*h) :
    S.label (S.go x (b::u)) ≠ S.label (S.go x (d::v)) := by
  obtain ⟨l,t,i⟩ := S.straight nb x b u
  obtain ⟨r,p,j⟩ := S.straight nb x d v
  obtain ⟨s,q,k⟩ := S.reverse t
  have turn : S.Near (S.turn b x) (S.turn d x) :=
    ⟨fun eq => ne (nb.two x eq),Or.inr ⟨b,d,by rw [S.undo b x]⟩⟩
  rw [List.length_cons] at a f
  exact S.no_short ex (S.join q turn p) (by rw [List.length_append]; omega)

/-- Different depths and different branches are both covered. -/
theorem tree (nb : S.Neighbors) (ex : S.NoReturns (32*h)) : S.Tree h := by
  intro x a
  induction a generalizing x with
  | nil =>
    intro w _ f eq
    cases w with
    | nil => rfl
    | cons d v => exact False.elim (S.not_root nb ex x d f eq.symm)
  | cons b u ih =>
    intro w a f eq
    cases w with
    | nil => exact False.elim (S.not_root nb ex x b a eq)
    | cons d v =>
      by_cases ne : b = d
      · subst d
        rw [List.length_cons] at a f
        exact congrArg (b :: ·) (ih (S.step x b) v (by omega) (by omega) eq)
      exact False.elim (S.separate nb ex x b d ne a f eq)

end System

end Lovasz.Ten.Phase
end

end PartTenTree

/- Lovasz.VistaPhaseCover -/
section PartVistaPhaseCover

/-! # Reducing the actual root cover to exclusion and hitting -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}
variable {z : V}
namespace Cuts
variable (C : Cuts Γ G Q) (h : Profile Γ G S T) (away : Disjoint S Q)
variable (R : Turns Γ T I) {k : ℕ} (esc : ∀ x ∈ S, ∃ y ∈ T, G.Reachable x y)

def layout (away : Disjoint S Q) (esc : ∀ x ∈ S, ∃ y ∈ T, G.Reachable x y)
    (big : 8 ≤ k) (avoid : (C.system h R).NoReturns (32*k)) :
    Phase.Layout (C.system h R) Γ (S : Set V) (Q : Set V) where
  pos := embed T
  inside i := h.roots i.property
  sep := Finset.disjoint_coe.mpr away
  links := C.forest h away esc
  cycle := R.edge
  free := C.free h R away (by omega) avoid
  cut _ marked := C.cut marked
  whole i no := C.lift (h.reaches i) (Or.inr no)

include away esc in
theorem cover [Fintype I] (big : 8 ≤ k)
    (avoid : (C.system h R).NoReturns (32*k)) (hits : (C.system h R).Hits k)
    (short : (C.system h R).Short k) : Nonempty (RootCover Γ (S : Set V) (Q : Set V)) := by
  have tree := (C.system h R).tree (C.neighbors h R) avoid
  obtain ⟨F⟩ := (C.layout h R away esc big avoid).forest big hits tree short
  exact ⟨⟨F.paths,F.allowed,F.degree,F.escapes⟩⟩

end Cuts

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaPhaseCover

/- Lovasz.VistaLinkCover -/
section PartVistaLinkCover

/-! # The concrete link graph and its final cover criterion -/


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
variable {Q : Finset V} (B₀ : Cuts Γ (C.graph H) Q)

def phase : Phase.System ↥P.positions P.Code :=
  B₀.system (C.profile H) P.turns

lemma nearby : (C.phase H B₀).Neighbors :=
  B₀.neighbors (C.profile H) P.turns

lemma short (bound : Six.maxOrder a ≤ 2^k) : (C.phase H B₀).Short k := by
  intro c
  have eq : (C.phase H B₀).spots c = univ.filter (fun x => P.turns.label x = c) := by
    ext x
    simp only [Phase.System.spots,mem_filter]
    rfl
  rw [eq]
  exact (P.small c).trans bound

/-- Positions, labels, link involution, marks, turns and root adjacency
are now derived from the actual graph and the chosen cut edges. -/
theorem cover (inc : Q ⊆ Z₀) (big : 8 ≤ k) (bound : Six.maxOrder a ≤ 2^k)
    (avoid : (C.phase H B₀).NoReturns (32*k)) (hits : (C.phase H B₀).Hits k) :
    Nonempty (RootCover Γ ((p.addr.chosen j s : Set V) \ (Z₀ : Set V)) (Q : Set V)) := by
  have dis : Disjoint (p.addr.chosen j s \ Z₀) Q :=
    disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 (inc m)
  have cov := B₀.cover (C.profile H) dis P.turns (fun _ h => C.escapes H h)
    big avoid hits (C.short H B₀ bound)
  rw [coe_sdiff] at cov
  exact cov

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaLinkCover

/- Lovasz.VistaPushCover -/
section PartVistaPushCover

/-! # Projecting the ordinary cover and separating the omitted original -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Projection
open SimpleGraph Branches
variable {V W I : Type} {G H Γ : SimpleGraph V} {K : SimpleGraph W}
  {f : G →g K} {x y z : V} {u v : W} {S U T : Set V}
variable {Q : Set V}

theorem push_cover [Fintype V] (C : RootCover G U Q)
    (f : G →g K) (inc : U ∪ Q ⊆ S) (inj : Set.InjOn f S) :
    Nonempty (RootCover K (f '' U) (f '' Q)) := by
  have onS : ∀ ⦃x y⦄, C.paths.Adj x y → x ∈ S := fun _ _ h => inc (active C h)
  refine ⟨⟨imageGraph f C.allowed,image_sub _ _,?_,?_⟩⟩
  · intro v
    by_cases hit : v ∈ f '' S
    · obtain ⟨x,hx,rfl⟩ := hit
      have same (A : Set V) (sub : A ⊆ S) : f x ∈ f '' A ↔ x ∈ A := by
        constructor
        · rintro ⟨y,hy,e⟩
          exact inj (sub hy) hx e ▸ hy
        exact fun h => ⟨x,h,rfl⟩
      rw [image_degree f C.allowed onS inj hx,C.degree,needed,needed]
      simp only [same U (Set.subset_union_left.trans inc),same Q (Set.subset_union_right.trans inc)]
    have hu : v ∉ f '' U := fun h => hit (Set.image_mono (Set.subset_union_left.trans inc) h)
    have hq : v ∉ f '' Q := fun h => hit (Set.image_mono (Set.subset_union_right.trans inc) h)
    rw [image_zero f C.allowed onS hit,needed,ite_eq_right hu,ite_eq_right hq]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,m,p⟩ := C.escapes x hx
  exact ⟨f y,⟨y,m,rfl⟩,image_reach f C.allowed p⟩

lemma split_unused (sub : U ⊆ S) (inj : Set.InjOn f S) :
    (f '' U)ᶜ = f '' (S \ U) ∪ (f '' S)ᶜ ∧ Disjoint (f '' (S \ U)) (f '' S)ᶜ := by
  constructor
  · ext v
    constructor
    · intro h
      by_cases m : v ∈ f '' S
      · obtain ⟨x,hx,rfl⟩ := m
        exact Or.inl ⟨x,⟨hx,fun k => h ⟨x,k,rfl⟩⟩,rfl⟩
      exact Or.inr m
    rintro (⟨x,hx,rfl⟩|n) ⟨y,hy,e⟩
    · exact hx.2 (inj (sub hy) hx.1 e ▸ hy)
    exact n ⟨y,sub hy,e⟩
  exact Set.disjoint_left.mpr fun _ h k => k (Set.image_mono (show S \ U ⊆ S from fun _ h => h.1) h)

lemma split_roots (sub : Q ∪ T ⊆ S) (dis : Disjoint Q T) (inj : Set.InjOn f S) :
    Disjoint (f '' Q) (f '' T) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have eq := inj (sub (Or.inr hy)) (sub (Or.inl hx)) e
  subst y
  exact Set.disjoint_left.mp dis hx hy

end Projection

end Lovasz.Ten.Layers
end

end PartVistaPushCover

/- Lovasz.VistaMapSites -/
section PartVistaMapSites

/-! # Disjointness of all projected sites and identification of the projected roots -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Projection
open SimpleGraph Branches
variable {V W I : Type} {G H Γ : SimpleGraph V} {K : SimpleGraph W}
  {f : G →g K} {x y z : V} {u v : W} {S U T : Set V}
variable [Fintype I] [Fintype V] {B Z : Finset V} {sw : I → Switch H} {root : I → V}
  {D : Deployment G sw root B Z}
open Branches.Deployment
namespace Transport
variable (E : Harness D) (φ : G →g K) (inj : Set.InjOn φ (E.used:Set V)) {i j : I}

lemma supported : ∀ ⦃x y⦄, E.cables.graph.Adj x y → x ∈ (E.used:Set V) :=
  fun _ _ e => mem_union_left _ (E.cables.used e)

lemma contains (i : I) : (sw i).site ⊆ (E.used:Set V) :=
  fun _ h => mem_union_right _ ((sites_iff sw).mpr ⟨i,h⟩)

abbrev skel := imageGraph φ E.cables.sub
abbrev used := φ '' (E.used:Set V)

def toAmbient (φ : G →g K) (sub : H ≤ G) : H →g K := ⟨φ,fun h => φ.map_rel (sub h)⟩

def mapped (E : Harness D) (φ : G →g K) (inj : Set.InjOn φ (E.used:Set V)) (i : I) : Switch K :=
  project (sw i) (toAmbient φ D.sub) (inj.mono (contains E i))

lemma mapped_site (i : I) : (mapped E φ inj i).site = φ '' (sw i).site := rfl

lemma mapped_term (h : x ∈ (sw i).site) :
    (mapped E φ inj i).terminal (φ x) ↔ (sw i).terminal x :=
  terminal_iff _ _ h

lemma includes : φ '' (startSet root:Set V) ⊆ used E φ :=
  Set.image_mono (show (startSet root:Set V) ⊆ (E.used:Set V) from E.includes)

lemma separates : Disjoint (used E φ)ᶜ (φ '' (startSet root:Set V)) :=
  Set.disjoint_left.mpr fun _ h a => h (includes E φ a)

include inj in
lemma in_roots (hx : x ∈ E.used) : φ x ∈ φ '' (startSet root:Set V) ↔ x ∈ startSet root := by
  constructor
  · rintro ⟨y,hy,e⟩
    have eq := inj (E.includes hy) hx e
    exact eq ▸ hy
  exact fun h => ⟨_,h,rfl⟩

lemma image_sites (hx : u ∈ (mapped E φ inj i).site) : u ∈ used E φ := by
  rw [mapped_site] at hx
  exact Set.image_mono (contains E i) hx

lemma disjoint_sites (a : u ∈ (mapped E φ inj i).site) (b : u ∈ (mapped E φ inj j).site) :
    i = j := by
  rw [mapped_site] at a b
  obtain ⟨x,h,rfl⟩ := a
  obtain ⟨y,k,e⟩ := b
  have eq := inj (contains E _ k) (contains E _ h) e
  subst y
  exact D.sites_dis i j x h k

end Transport

end Projection

end Lovasz.Ten.Layers
end

end PartVistaMapSites

/- Lovasz.VistaMapEdges -/
section PartVistaMapEdges

/-! # Separating projected path edges, switch states and any later cover -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Projection
open SimpleGraph Branches
variable {V W I : Type} {G H Γ : SimpleGraph V} {K : SimpleGraph W}
  {f : G →g K} {x y z : V} {u v : W} {S U T : Set V}
variable [Fintype I] [Fintype V] {B Z : Finset V} {sw : I → Switch H} {root : I → V}
  {D : Deployment G sw root B Z}
open Branches.Deployment
namespace Transport
variable (E : Harness D) (φ : G →g K) (inj : Set.InjOn φ (E.used:Set V)) {i j : I}

lemma separates_roots (h : u ∈ (mapped E φ inj i).site) :
    u ∉ φ '' (startSet root:Set V) := by
  rw [mapped_site] at h
  obtain ⟨x,h,rfl⟩ := h
  rw [in_roots E φ inj (contains E i h)]
  exact disjoint_right.mp D.roots_dis ((sites_iff sw).mpr ⟨i,h⟩)

lemma outside_edge (h : u ∈ (mapped E φ inj i).site) (k : v ∈ (mapped E φ inj j).site) :
    ¬ (skel E φ).Adj u v := by
  rw [mapped_site] at h k
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,k,rfl⟩ := k
  intro e
  have m := (image_iff φ E.cables.sub (supported E) inj
    (contains E i h) (contains E j k)).mp e
  exact E.disjoint ((sites_iff sw).mpr ⟨i,h⟩) ((sites_iff sw).mpr ⟨j,k⟩) m

def rest (E : Harness D) (φ : G →g K) :=
  allowed K ((used E φ)ᶜ ∪ φ '' (startSet root:Set V))

lemma avoid (i : I) (b : Bool) (e : (skel E φ ⊔ rest E φ).Adj u v)
    (m : ((mapped E φ inj i).state b).Adj u v) : False := by
  have h := (mapped E φ inj i).mem_of_adj m
  rcases e with p|q
  · exact outside_edge E φ inj h ((mapped E φ inj i).mem_of_adj m.symm) p
  rcases q.2.1 with n|root
  · exact n (image_sites E φ inj h)
  exact separates_roots E φ inj h root

include inj in
lemma edge_diff (e : (skel E φ).Adj u v) (m : (rest E φ).Adj u v) : False := by
  obtain ⟨x,y,a,rfl,rfl⟩ := e
  have active {x} (h : x ∈ E.used)
      (mem : φ x ∈ (used E φ)ᶜ ∪ φ '' (startSet root:Set V)) : x ∈ startSet root :=
    (in_roots E φ inj h).mp (Or.resolve_left mem (fun hn => hn ⟨x,h,rfl⟩))
  have p := active (supported E a) m.2.1
  have q := active (supported E a.symm) m.2.2
  exact E.cables.no_direct (mem_union_left _ (mem_union_left _ p))
    (mem_union_left _ (mem_union_left _ q)) a

end Transport

end Projection

end Lovasz.Ten.Layers
end

end PartVistaMapEdges

/- Lovasz.VistaMapDegrees -/
section PartVistaMapDegrees

/-! # Degree and reachability in the projected graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Projection
open SimpleGraph Branches
variable {V W I : Type} {G H Γ : SimpleGraph V} {K : SimpleGraph W}
  {f : G →g K} {x y z : V} {u v : W} {S U T : Set V}
variable [Fintype I] [Fintype V] {B Z : Finset V} {sw : I → Switch H} {root : I → V}
  {D : Deployment G sw root B Z}
open Branches.Deployment
namespace Transport
variable (E : Harness D) (φ : G →g K) (inj : Set.InjOn φ (E.used:Set V)) {i j : I}

lemma on_site (h : u ∈ (mapped E φ inj i).site) :
    ((skel E φ).neighborSet u).ncard + needed (used E φ)ᶜ (φ '' (startSet root:Set V)) u =
      if (mapped E φ inj i).terminal u then 1 else 0 := by
  have inA := image_sites E φ inj h
  have notR := separates_roots E φ inj h
  have n : u ∉ (used E φ)ᶜ := fun m => m inA
  rw [needed,ite_eq_right n,ite_eq_right notR,add_zero]
  rw [mapped_site] at h
  obtain ⟨x,h,rfl⟩ := h
  rw [skel,image_degree φ E.cables.sub (supported E) inj (contains E i h),E.on_site h]
  simp only [mapped_term E φ inj h]

lemma off_site (h : ∀ i, u ∉ (mapped E φ inj i).site) :
    ((skel E φ).neighborSet u).ncard + needed (used E φ)ᶜ (φ '' (startSet root:Set V)) u = 2 := by
  by_cases active : u ∈ used E φ
  · have n : u ∉ (used E φ)ᶜ := fun m => m active
    rw [needed,ite_eq_right n]
    obtain ⟨x,hx,rfl⟩ := active
    have no : x ∉ sites sw := by
      intro k
      obtain ⟨i,l⟩ := (sites_iff sw).mp k
      exact h i ⟨x,l,rfl⟩
    rw [skel,image_degree φ E.cables.sub (supported E) inj hx,E.off_site no,
      ite_eq_left (show x ∈ E.used from hx)]
    by_cases m : x ∈ startSet root
    · rw [ite_eq_left m,ite_eq_left ((in_roots E φ inj hx).mpr m)]
    rw [ite_eq_right m,ite_eq_right (mt (in_roots E φ inj hx).mp m)]
  rw [skel,image_zero φ E.cables.sub (supported E) active,needed,
    ite_eq_left (show u ∈ (used E φ)ᶜ from active),zero_add]

lemma meets (h : u ∉ (used E φ)ᶜ) :
    ∃ i, ∃ v ∈ (mapped E φ inj i).site, (skel E φ).Reachable u v := by
  have m : u ∈ used E φ := by simpa using h
  obtain ⟨x,hx,rfl⟩ := m
  obtain ⟨i,y,k,p⟩ := E.access hx
  exact ⟨i,φ y,⟨y,k,rfl⟩,image_reach φ E.cables.sub p⟩

lemma linked (a b : I) :
    Relation.ReflTransGen (Lovasz.Linked (mapped E φ inj) (skel E φ)) a b := by
  have h := D.linked E.covers a b
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨x,m,y,n,p⟩ := e
    exact ih.tail ⟨φ x,⟨x,m,rfl⟩,φ y,⟨y,n,rfl⟩,image_reach φ E.cables.sub p⟩

end Transport

end Projection

end Lovasz.Ten.Layers
end

end PartVistaMapDegrees

/- Lovasz.VistaMapFrame -/
section PartVistaMapFrame

/-! # From the actual projected network to a Hamilton cycle given a root cover -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Projection
open SimpleGraph Branches
variable {V W I : Type} {G H Γ : SimpleGraph V} {K : SimpleGraph W}
  {f : G →g K} {x y z : V} {u v : W} {S U T : Set V}
variable [Fintype I] [Fintype V] {B Z : Finset V} {sw : I → Switch H} {root : I → V}
  {D : Deployment G sw root B Z}
open Branches.Deployment
namespace Transport
variable (E : Harness D) (φ : G →g K) (inj : Set.InjOn φ (E.used:Set V)) {i j : I}

include inj in
theorem ready : Ready K I (used E φ)ᶜ (φ '' (startSet root:Set V)) := by
  let F : Lovasz.Frame K I :=
    { sw := mapped E φ inj
      fixed := skel E φ
      K := rest E φ
      unused := (used E φ)ᶜ
      roots := φ '' (startSet root:Set V)
      separate := separates E φ
      fixed_le := image_sub _ _
      K_le := allowed_le _ _
      sites := fun _ _ _ a b => disjoint_sites E φ inj a b
      avoid := fun i b _ _ e => avoid E φ inj i b e
      distinct := fun _ _ e => edge_diff E φ inj e
      on_site := fun _ _ h => on_site E φ inj h
      off_site := fun _ h => off_site E φ inj h
      access := fun _ h => meets E φ inj h
      exits := linked E φ inj }
  exact ⟨F,rfl,rfl,rfl⟩

include inj in
theorem tour [Fintype W] [Nonempty W]
    (C : RootCover K (used E φ)ᶜ (φ '' (startSet root:Set V))) : HasTour K :=
  (ready E φ inj).tour C

end Transport

end Projection

end Lovasz.Ten.Layers
end

end PartVistaMapFrame

/- Lovasz.VistaImplication -/
section PartVistaImplication

/-! # From the two projected covers to a tour of the original graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Projection
open SimpleGraph Branches
variable {V W I : Type} {G H Γ : SimpleGraph V} {K : SimpleGraph W}
  {f : G →g K} {x y z : V} {u v : W} {S U T : Set V}
variable [Fintype I] [Fintype V] {B Z : Finset V} {sw : I → Switch H} {root : I → V}
  {D : Deployment G sw root B Z}
open Branches.Deployment
namespace Transport
variable (E : Harness D) (φ : G →g K) (inj : Set.InjOn φ (E.used:Set V)) {i j : I}

variable {A Q P : Set V}

theorem ordinary [Fintype W] (inc : (E.used:Set V) ⊆ A) (one : Set.InjOn φ A)
    (eq : (startSet root:Set V) = Q ∪ P) (dis : Disjoint Q P)
    (special : RootCover K (φ '' A)ᶜ (φ '' P)) :
    Ready K I (φ '' (A \ (E.used:Set V))) (φ '' Q) := by
  have frame := ready E φ (one.mono inc)
  have roots : Q ∪ P ⊆ A := by
    rw [← eq]
    exact fun _ h => inc (E.includes h)
  obtain ⟨rest,sep⟩ := split_unused inc one
  have union : φ '' (startSet root:Set V) = φ '' Q ∪ φ '' P := by rw [eq,Set.image_union]
  exact frame.fix rest sep union (split_roots roots dis one) special

/-- This is the implication in lines 1377–1388 with a concrete network
on the location graph. The ordinary cover can live on the larger graph Γ. -/
theorem tour_of_cover [Fintype W] [Nonempty W] (sub : G ≤ Γ) (orig : Γ →g K)
    (inc : (E.used:Set V) ⊆ A) (one : Set.InjOn orig A)
    (eq : (startSet root:Set V) = Q ∪ P) (dis : Disjoint Q P)
    (special : RootCover K (orig '' A)ᶜ (orig '' P))
    (cover : RootCover Γ (A \ (E.used:Set V)) Q) : HasTour K := by
  let φ : G →g K := ⟨orig,fun e => orig.map_rel (sub e)⟩
  have frame := ordinary E φ inc one eq dis special
  have all : (A \ (E.used:Set V)) ∪ Q ⊆ A := by
    rintro x (h|h)
    · exact h.1
    have m : x ∈ (startSet root:Set V) := by rw [eq]; exact Or.inl h
    exact inc (E.includes m)
  obtain ⟨C⟩ := push_cover cover orig all one
  exact frame.tour C

end Transport

end Projection

end Lovasz.Ten.Layers
end

end PartVistaImplication

/- Lovasz.VistaTurn -/
section PartVistaTurn

/-! # The cover proposition suffices once the special roots have been chosen -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {C : Finset V}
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
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
namespace Access
variable {i : Fin q}
namespace TableOfBands
open Branches Trees
variable {D : TableOfBands j d}
namespace Assignment
variable (A : Assignment J p j s D a) {Q₀ : Finset V} {b c : Bool}
variable (E : Star p j s (D.idx true))

/-- The ordinary roots are chosen before the routing. The cover may
depend on the resulting network. -/
def OrdinaryCover : Prop :=
  ∃ Q : Finset V, A.Eligible Q ∧ ∀ M : A.Run (Q ∪ E.pair),
    Nonempty (RootCover Γ ((p.addr.chosen j s : Set V) \ (M.vertices : Set V)) (Q : Set V))

theorem tour [Nonempty U] (one : Set.InjOn orig (p.addr.chosen j s : Set V))
    (cover : A.OrdinaryCover E) : HasTour G := by
  obtain ⟨Q,h,step⟩ := cover
  obtain ⟨M⟩ := A.build E h
  obtain ⟨K⟩ := step M
  have incl : (M.paths.used : Set V) ⊆ (p.addr.chosen j s : Set V) := M.selected
  have dis : Disjoint (Q : Set V) (E.pair : Set V) := by
    exact Finset.disjoint_coe.mpr (A.star_disjoint E h)
  refine Projection.Transport.tour_of_cover M.paths A.arena.sub orig incl one ?_ dis E.cover K
  rw [Run.roots,coe_union]

end Assignment

end TableOfBands

end Access

end Lovasz.Ten.Layers
end

end PartVistaTurn

/- Lovasz.VistaSelection -/
section PartVistaSelection

/-! # Reduction to choosing matchings and hitting marks -/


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

namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)

/-- Exclusion is uniform over the variable completion. The marks play
no role in a return, which only refers to links, turns and labels. -/
def Safe (k : ℕ) : Prop :=
  ∀ {Z₀} (H : P.Filled Z₀) {Q} (B₀ : Cuts Γ (C.graph H) Q),
    (C.phase H B₀).NoReturns (32*k)

/-- The marks must give admissible and inexpensive roots before routing.
The hits must persist after the variable graph is filled. -/
def Markable (A : Assignment J p j s D a) (E : Star p j s (D.idx true)) (k : ℕ) :=
  ∃ (Q : Finset V) (M : MatchedRoots p.A Q), A.Eligible Q ∧ Affordable M R d ∧
    ∀ (N : A.Run (Q ∪ E.pair)) (H : P.Filled N.vertices),
      ∃ B₀ : Cuts Γ (C.graph H) Q, (C.phase H B₀).Hits k

include C in
theorem finish (big : 8 ≤ k) (bound : Six.maxOrder a ≤ 2^k)
    (ok : C.Safe k) (marks : C.Markable A₀ E k) : A₀.OrdinaryCover E := by
  obtain ⟨Q,M,h,cost,cut⟩ := marks
  refine ⟨Q,h,fun N => ?_⟩
  obtain ⟨H⟩ := P.fill A₀ E Q M h cost N
  obtain ⟨B₀,hits⟩ := cut N H
  exact C.cover H B₀ (subset_union_left.trans N.includes) big bound (ok H B₀) hits

end Choices

def Selection (A : Assignment J p j s D a) (E : Star p j s (D.idx true)) :=
  ∃ (k : ℕ) (C : P.Choices), 8 ≤ k ∧ Six.maxOrder a ≤ 2^k ∧ C.Safe k ∧ C.Markable A E k

theorem ordinary_cover (sel : P.Selection A₀ E) : A₀.OrdinaryCover E := by
  obtain ⟨k,C,h,b,f,g⟩ := sel
  exact C.finish A₀ E h b f g

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaSelection

/- Lovasz.VistaInitial -/
section PartVistaInitial

/-! # A starting completion with no ordinary roots -/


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

def noRoots (A : Finset V) : MatchedRoots A ∅ where
  Index := Empty
  fin := inferInstance
  left := Empty.elim
  right := Empty.elim
  l_one := fun i => i.elim
  r_one := fun i => i.elim
  pos := fun i => i.elim
  neg := fun i => i.elim
  all := by simp

lemma empty_eligible : A₀.Eligible ∅ :=
  ⟨empty_subset _,by simp,by simp⟩

lemma cost_free : Affordable (noRoots p.A) R d := by
  intro f _
  have nn := R.energy_nonneg f
  simp only [noRoots,Charges.extras]
  exact mul_nonneg (by positivity) nn

include A₀ E in
theorem first_fill : ∃ Z₀, Nonempty (P.Filled Z₀) := by
  obtain ⟨N⟩ := A₀.build E (empty_eligible A₀)
  exact ⟨N.vertices,P.fill A₀ E _ (noRoots p.A) (empty_eligible A₀) cost_free N⟩

def noCuts (Γ G : SimpleGraph V) : Cuts Γ G ∅ where
  point i := (notMem_empty _ i.property).elim
  unique i := (notMem_empty _ i.property).elim
  swap := id
  undo _ := rfl
  edge i := (notMem_empty _ i.property).elim
  attach i := (notMem_empty _ i.property).elim

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaInitial

/- Lovasz.VistaBare -/
section PartVistaBare

/-! # Extra endpoints before adding the variable insertion -/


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

/-- The graph before adding the variable insertion. Its extra endpoints
are precisely the sources of the boundary paths in row zero. -/
def bare := P.rowGraph ⊔ C.chains
def tips (P : Pipeline J p s L a) := P.positions ∪ L.ends p s 0

lemma bare_sub {Z₀} (H : P.Filled Z₀) : C.bare ≤ C.graph H :=
  sup_le le_sup_left (C.chain_sub H)

lemma bare_profile :
    Profile Γ C.bare (L.allRows p s ∪ L.chainSpace p s) (tips P) := by
  have row := P.row_profile
  rw [L.split_ports,union_comm (L.borders p s),← union_assoc] at row
  have dis : Disjoint (tips P) (L.borders p s) :=
    disjoint_union_left.mpr ⟨P.positions_clear.mono_right L.border_sub,L.zero_disjoint.symm⟩
  apply row.glue C.chain_profile _ dis
  · intro x y e f
    obtain ⟨a,b⟩ := P.row_profile.both e
    exact (C.cross f).elim (fun n => n a) (fun n => n b)
  intro x hx
  obtain ⟨h,g⟩ := mem_inter.mp hx
  rw [L.components] at g
  rcases mem_union.mp g with l|l
  · exact l
  obtain ⟨i,_,m⟩ := mem_biUnion.mp l
  exact (disjoint_left.mp (L.off_rows i) h m).elim

lemma fixed_tip (m : x ∈ P.positions) : x ∈ tips P := mem_union_left _ m
lemma boundary_tip (m : x ∈ L.ends p s 0) : x ∈ tips P := mem_union_right _ m

lemma from_boundary (m : x ∈ L.ends p s 0) (y₀ : y ∈ P.positions) : x ≠ y :=
  fun e => disjoint_right.mp P.positions_clear (L.ends_here 0 m) (e.symm ▸ y₀)

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaBare

/- Lovasz.VistaDestination -/
section PartVistaDestination

/-! # The sources, destinations and rows of boundary paths -/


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

def destination (i : Row d) (u : ↥(L.ends p s i)) : ↥P.positions :=
  let b := (P.frame i).branch (P.selection i) u
  ⟨(P.frame i).options.dest b,P.position i ((P.frame i).options.terminal b)⟩

lemma destination_row (i : Row d) (u : ↥(L.ends p s i)) :
    (P.destination i u).val ∈ (P.frame i).ring.positions :=
  (P.frame i).options.terminal _

lemma path_to (i : Row d) (u : ↥(L.ends p s i)) :
    P.rowGraph.Reachable u.val (P.destination i u).val := by
  have sub : traceGraph ((P.frame i).leg (P.selection i) u) ≤ P.rowGraph :=
    fun _ _ e => ⟨i,Or.inl ⟨u,e⟩⟩
  exact trace_reach _ sub ((P.frame i).leg (P.selection i) u).end_mem_support

/-- Exactly these positions are endpoints of the variable links. -/
def variableEnd (x : ↥P.positions) : Prop :=
  ∃ u, P.destination 0 u = x

lemma variable_row {x : ↥P.positions} (m : P.variableEnd x) :
    x.val ∈ (P.frame 0).ring.positions := by
  obtain ⟨u,rfl⟩ := m
  exact P.destination_row 0 u

def level (x : ↥P.positions) := (P.label x).1

lemma level_eq (x : ↥P.positions) (i : Row d) (m : x.val ∈ (P.frame i).ring.positions) :
    P.level x = i :=
  L.rows.eq (Trees.Frame.label_mem P.fixed.row (P.label x) (P.labeled x))
    ((P.frame i).ring.subset m)

lemma at_level (x : ↥P.positions) : x.val ∈ (P.frame (P.level x)).ring.positions :=
  mem_biUnion.mpr ⟨_,(P.label x).2.property,P.labeled x⟩

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaDestination

/- Lovasz.VistaStable -/
section PartVistaStable

/-! # Ordinary links are preserved under every completion -/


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

def mate (u : ↥P.positions) : ↥P.positions := (C.profile H).mate u

lemma mate_twice : Function.Involutive (C.mate H) := (C.profile H).twice

lemma mate_ne (u : ↥P.positions) : u ≠ C.mate H u := (C.profile H).ne u

lemma endpoints (diff : u ≠ v) (path : C.bare.Reachable u.val v.val) : C.mate H u = v :=
  (C.profile H).paired diff (path.mono (C.bare_sub H))

lemma exposed (w : ↥(L.ends p s 0)) (path : C.bare.Reachable u.val w.val) :
    P.variableEnd u := by
  have m : w.val ∈ tips P := boundary_tip w.property
  have ne := from_boundary w.property u.property
  have new := (P.path_to 0 w).mono (show P.rowGraph ≤ C.bare from le_sup_left)
  exact ⟨w,Subtype.ext (C.bare_profile.unique_other m (fixed_tip u.property) ne
    path.symm new (fixed_tip (P.destination 0 w).property)
      (from_boundary w.property (P.destination 0 w).property))⟩

lemma stable (a : ¬P.variableEnd u) :
    C.bare.Reachable u.val (C.mate H u).val := by
  obtain ⟨y,hy,ne,r⟩ := C.bare_profile.second (fixed_tip u.property)
  rcases mem_union.mp hy with m|m
  · let v : ↥P.positions := ⟨y,m⟩
    have e : C.mate H u = v :=
      C.endpoints H (fun e => ne (congrArg Subtype.val e)) r
    rw [e]
    exact r
  exact (a (C.exposed ⟨y,m⟩ r)).elim

lemma unchanged (H' : P.Filled Z₁) (a : ¬P.variableEnd u) :
    C.mate H' u = C.mate H u :=
  C.endpoints H' (C.mate_ne H u) (C.stable H a)

lemma ordinary_other (a : ¬P.variableEnd u) : ¬P.variableEnd (C.mate H u) := by
  rintro ⟨w,e⟩
  apply a
  apply C.exposed w
  have path := C.stable H a
  rw [← e] at path
  exact path.trans ((P.path_to 0 w).symm.mono le_sup_left)

lemma variable_iff : P.variableEnd (C.mate H u) ↔ P.variableEnd u := by
  constructor
  · exact fun b => Classical.byContradiction fun a => C.ordinary_other H a b
  intro b
  by_contra a
  have h := C.ordinary_other H a
  rw [C.mate_twice H u] at h
  exact h b

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaStable

/- Lovasz.VistaNaming -/
section PartVistaNaming

/-! # Names for ordinary links independent of their orientation -/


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

def base := C.phase H (noCuts Γ (C.graph H))

def names := (univ.filter fun u => ¬P.variableEnd u).image (C.base H).key

abbrev Link := ↥(C.names H)

lemma listed (a : ¬P.variableEnd u) : (C.base H).key u ∈ C.names H :=
  mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩

def name (u : ↥P.positions) : Option (C.Link H) :=
  if h : ¬P.variableEnd u then some ⟨_,C.listed H h⟩ else none

lemma absent (u : ↥P.positions) : C.name H u = none ↔ P.variableEnd u := by
  by_cases a : P.variableEnd u <;> simp [name,a]

lemma named (i : C.Link H) :
    C.name H u = some i ↔ ¬P.variableEnd u ∧ (C.base H).key u = i.val := by
  by_cases a : P.variableEnd u
  · simp [name,a]
  simp only [name,dite_eq_left a,Option.some.injEq,and_iff_right a]
  exact Subtype.ext_iff

lemma respects (u : ↥P.positions) : C.name H ((C.base H).link u) = C.name H u := by
  change C.name H (C.mate H u) = _
  by_cases a : P.variableEnd u
  · rw [(C.absent H u).mpr a,(C.absent H _).mpr ((C.variable_iff H).mpr a)]
  rw [show C.name H u = some ⟨_,C.listed H a⟩ from dite_eq_left a]
  apply (C.named H _).mpr
  refine ⟨C.ordinary_other H a,?_⟩
  change (C.base H).key ((C.base H).link u) = (C.base H).key u
  ext v
  simp only [Phase.System.key,(C.base H).back u,mem_insert,mem_singleton,or_comm]

lemma full (i : C.Link H) : ∃ u, C.name H u = some i := by
  obtain ⟨u,m,e⟩ := mem_image.mp i.property
  exact ⟨u,(C.named H i).mpr ⟨(mem_filter.mp m).2,e⟩⟩

lemma unique (u v : ↥P.positions) (i : C.Link H) (e : C.name H u = some i)
    (f : C.name H v = some i) : v = u ∨ v = C.mate H u := by
  have same := ((C.named H i).mp e).2.trans ((C.named H i).mp f).2.symm
  have m : v ∈ (C.base H).key u := by rw [same]; simp [Phase.System.key]
  simp only [Phase.System.key,mem_insert,mem_singleton] at m
  exact m

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaNaming

/- Lovasz.VistaPort -/
section PartVistaPort

/-! # Every position reaches a port in its own row -/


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

lemma reach_insertion {i : Row d} {u : ↥P.positions}
    (m : u.val ∈ (P.frame i).ring.positions)
    (no : ¬ (P.frame i).covered (P.selection i) u.val) :
    ∃ y ∈ L.panels p s i, P.rowGraph.Reachable u.val y := by
  have h := (P.row_fits i).amount u.val ((P.frame i).ring.subset m)
  rw [Trees.Frame.demand,ite_eq_right no,ite_eq_left m] at h
  obtain ⟨y,hy⟩ := Set.ncard_eq_one.mp h
  have e : (P.rowInsert i).Adj u.val y :=
    show y ∈ (P.rowInsert i).neighborSet u.val by rw [hy]; simp
  refine ⟨y,?_,(show P.rowGraph.Adj u.val y from ⟨i,Or.inr e⟩).reachable⟩
  rcases (P.row_fits i).edge e with a|a|a|a
  · exact mem_union_right _ a.2
  · exact mem_union_left _ a.2
  · exact a.2
  exact (disjoint_left.mp (L.panel_clear i) (mem_union_right _ ((P.frame i).ring.subset m)) a.2).elim

lemma port (u : ↥P.positions) {i : Row d} (m : u.val ∈ (P.frame i).ring.positions) :
    ∃ y ∈ L.ports p s i, P.rowGraph.Reachable u.val y := by
  by_cases h : (P.frame i).covered (P.selection i) u.val
  · obtain ⟨j,k⟩ := h
    have le : traceGraph ((P.frame i).leg (P.selection i) j) ≤ P.rowGraph :=
      fun _ _ e => ⟨i,Or.inl ⟨j,e⟩⟩
    exact ⟨_,mem_union_left _ j.property,(trace_reach _ le k).symm⟩
  obtain ⟨y,a,b⟩ := P.reach_insertion m h
  exact ⟨y,mem_union_right _ a,b⟩

lemma at_seam (u : ↥P.positions) : ∃ y ∈ L.seam p s, P.rowGraph.Reachable u.val y := by
  obtain ⟨y,a,b⟩ := P.port u (P.at_level u)
  exact ⟨y,mem_biUnion.mpr ⟨_,mem_univ _,a⟩,b⟩

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaPort

/- Lovasz.VistaLocate -/
section PartVistaLocate

/-! # Locating a chain edge on every ordinary link -/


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

lemma meets_chain (a : ¬P.variableEnd u) :
    ∃ y ∈ L.borders p s, C.bare.Reachable u.val y := by
  obtain ⟨y,h,r⟩ := P.at_seam u
  rw [L.split_ports] at h
  have w := r.mono (show P.rowGraph ≤ C.bare from le_sup_left)
  rcases mem_union.mp h with b|b
  · exact ⟨y,b,w⟩
  exact (a (C.exposed ⟨y,b⟩ w)).elim

lemma to_source {c : Option (Row d)} (m : x ∈ L.sides p s c) :
    ∃ y ∈ L.source p s c, C.bare.Reachable x y := by
  rcases mem_union.mp m with b|b
  · exact ⟨x,b,.rfl⟩
  obtain ⟨y,h,e⟩ := advance (C.last c).across.symm
    (C.first c).across.symm (mem_union_left _ b)
  have sub : (C.last c).edges ⊔ (C.first c).edges ≤ C.chains := by
    rw [sup_comm]
    exact fun _ _ a => ⟨c,a⟩
  exact ⟨y,h,e.mono (sub.trans le_sup_right)⟩

lemma first_edge (a : ¬P.variableEnd u) :
    ∃ c x y, x ∈ L.source p s c ∧ y ∈ L.cell p s (middle c) ∧
      (C.first c).edges.Adj x y ∧ C.bare.Reachable u.val x := by
  obtain ⟨v,b,r⟩ := C.meets_chain a
  obtain ⟨c,_,m⟩ := mem_biUnion.mp b
  obtain ⟨x,h,k⟩ := C.to_source m
  obtain ⟨y,t,e⟩ := (C.first c).across.next h
  exact ⟨c,x,y,h,t,show y ∈ (C.first c).edges.neighborSet x by rw [e]; simp,r.trans k⟩

lemma same_name (e : C.bare.Reachable u.val v.val) : C.name H u = C.name H v := by
  by_cases h : u = v
  · rw [h]
  have p := C.respects H u
  change C.name H (C.mate H u) = _ at p
  rw [C.endpoints H h e] at p
  exact p.symm

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaLocate

/- Lovasz.VistaRequests -/
section PartVistaRequests

/-! # Trial coordinates read by a fixed link -/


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
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)

def requests (u : ↥P.positions) (z : Fin m) : Finset (P.Test rank z) :=
  univ.filter fun i => ¬P.variableEnd u ∧ C.present rank z i ≠ 0 ∧
    C.bare.Reachable u.val (P.tail i.1.val i.2)

lemma reads {i : P.Test rank z} :
    i ∈ C.requests rank u z ↔ ¬P.variableEnd u ∧ C.present rank z i ≠ 0 ∧
        C.bare.Reachable u.val (P.tail i.1.val i.2) := by
  simp [requests]

lemma at_middle {c : Option (Row d)} {i : P.PairTrial c}
    (on : C.indicator c i ≠ 0) (e : C.bare.Reachable u.val (P.tail c i)) :
    ∃ x ∈ L.cell p s (middle c), C.bare.Reachable u.val x := by
  have a := C.actual on
  have f : C.bare.Adj (P.tail c i) (P.head c i) := Or.inr ⟨c,a⟩
  have b := e.trans f.reachable
  rcases a with l|r
  · rcases (C.first c).across.cross l with h|h
    · exact ⟨_,h.2,b⟩
    exact ⟨_,h.1,e⟩
  rcases (C.last c).across.cross r with h|h
  · exact ⟨_,h.1,e⟩
  exact ⟨_,h.2,b⟩

lemma common {i : P.Test rank z} (a : i ∈ C.requests rank u z) (b : i ∈ C.requests rank v z) :
    C.bare.Reachable u.val v.val := by
  obtain ⟨_,_,l⟩ := (C.reads rank z).mp a
  obtain ⟨_,_,r⟩ := (C.reads rank z).mp b
  exact l.trans r.symm

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaRequests

/- Lovasz.VistaBothTrials -/
section PartVistaBothTrials

/-! # A chain passage always involves both independent matchings -/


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
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)

lemma two_requests (c : Group rank z) (ordinary : ¬P.variableEnd u)
    (m : x ∈ L.cell p s (middle c.val)) (e : C.bare.Reachable u.val x) :
    2 ≤ (C.requests rank u z).card := by
  obtain ⟨y,_,r⟩ := (C.first c.val).across.symm.next m
  obtain ⟨w,_,t⟩ := (C.last c.val).across.next m
  have a : (C.first c.val).edges.Adj x y := show y ∈ (C.first c.val).edges.neighborSet x by
    rw [r]; simp
  have b : (C.last c.val).edges.Adj x w := show w ∈ (C.last c.val).edges.neighborSet x by
    rw [t]; simp
  obtain ⟨i,h,l⟩ := (C.first c.val).uses a
  obtain ⟨j,k,g⟩ := (C.last c.val).uses b
  let I : P.Test rank z := ⟨c,.inl i⟩
  let J₀ : P.Test rank z := ⟨c,.inr j⟩
  have p : I ∈ C.requests rank u z := by
    apply (C.reads rank z).mpr
    refine ⟨ordinary,h,?_⟩
    change C.bare.Reachable u.val ((P.first c.val).tail i)
    rcases l with l|l
    · rw [l]; exact e
    rw [l]
    exact e.trans (show C.bare.Adj x y from Or.inr ⟨c.val,Or.inl a⟩).reachable
  have q : J₀ ∈ C.requests rank u z := by
    apply (C.reads rank z).mpr
    refine ⟨ordinary,k,?_⟩
    change C.bare.Reachable u.val ((P.last c.val).tail j)
    rcases g with g|g
    · rw [g]; exact e
    rw [g]
    exact e.trans (show C.bare.Adj x w from Or.inr ⟨c.val,Or.inr b⟩).reachable
  have ne : I ≠ J₀ := by simp [I,J₀]
  have sub : ({I,J₀} : Finset (P.Test rank z)) ⊆ C.requests rank u z := by
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact p
    rwa [mem_singleton.mp h]
  exact (card_pair ne).ge.trans (card_le_card sub)

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaBothTrials

/- Lovasz.VistaFullTrial -/
section PartVistaFullTrial

/-! # Each active stage uses two trials and distinct links use disjoint trials -/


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
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)

lemma active (h : ¬P.variableEnd u) : ∃ z, 2 ≤ (C.requests rank u z).card := by
  obtain ⟨c,x,y,_,m,a,b⟩ := C.first_edge h
  have path : C.bare.Reachable u.val y :=
    b.trans (show C.bare.Adj x y from Or.inr ⟨c,Or.inl a⟩).reachable
  exact ⟨rank c,C.two_requests rank (rank c) ⟨c,rfl⟩ h m path⟩

lemma entire (h : (C.requests rank u z).Nonempty) : 2 ≤ (C.requests rank u z).card := by
  obtain ⟨i,m⟩ := h
  obtain ⟨a,b,e⟩ := (C.reads rank z).mp m
  obtain ⟨x,t,g⟩ := C.at_middle (c := i.1.val) (i := i.2) b e
  exact C.two_requests rank z i.1 a t g

lemma disjoint_requests {Q : Finset V} (B₀ : Cuts Γ (C.graph H) Q)
    (ne : (C.phase H B₀).key u ≠ (C.phase H B₀).key v) :
    Disjoint (C.requests rank u z) (C.requests rank v z) := by
  refine disjoint_left.mpr fun i a b => ne ?_
  by_cases e : u = v
  · rw [e]
  have eq : (C.phase H B₀).link u = v := C.endpoints H e (C.common rank z a b)
  rw [← eq]
  ext w
  simp only [Phase.System.key,(C.phase H B₀).back u,mem_insert,mem_singleton,or_comm]

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaFullTrial

/- Lovasz.VistaSubprofile -/
section PartVistaSubprofile

/-! # Leaves in a subgraph of a system of paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

namespace Profile
variable (h : Profile Γ G S T) (sub : H ≤ G) {z : V}

def leaves (H : SimpleGraph V) := univ.filter fun x => (H.neighborSet x).ncard = 1

include h sub in
lemma reduced :
    Profile Γ H (univ.filter fun x => 0 < (H.neighborSet x).ncard) (leaves H) := by
  refine ⟨sub.trans h.sub,?_,?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hi).2]; decide⟩
  intro i
  have l := Set.ncard_le_ncard (show H.neighborSet i ⊆ G.neighborSet i from fun _ e => sub e)
  rw [h.degree] at l
  simp only [leaves,mem_filter,mem_univ,true_and]
  split_ifs at * <;> omega

include h sub in
lemma cap (a : x ∈ T) : (H.neighborSet x).ncard ≤ 1 := by
  have l := Set.ncard_le_ncard (show H.neighborSet x ⊆ G.neighborSet x from fun _ e => sub e)
  rwa [h.degree,ite_eq_left a] at l

lemma is_leaf (a : (H.neighborSet x).ncard ≤ 1) (ne : x ≠ y) (e : H.Reachable x y) :
    x ∈ leaves H := by
  obtain ⟨p⟩ := e
  cases p with
  | nil => exact (ne rfl).elim
  | cons f p =>
    have l := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr
      (show _ ∈ H.neighborSet x from f))
    rw [Set.ncard_singleton] at l
    exact mem_filter.mpr ⟨mem_univ _,le_antisymm a l⟩

include h sub in
lemma same_leaf (a : x ∈ T) (low : (H.neighborSet y).ncard ≤ 1)
    (small : (H.neighborSet z).ncard ≤ 1) (ne : x ≠ y) (diff : x ≠ z)
    (e : H.Reachable x y) (f : H.Reachable x z) : z = y :=
  (h.reduced sub).unique_other (is_leaf (h.cap sub a) ne e)
    (is_leaf low ne.symm e.symm) ne e f (is_leaf small diff.symm f.symm) diff

end Profile

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaSubprofile

/- Lovasz.VistaTrim -/
section PartVistaTrim

/-! # Opening one chain isolates all its middle vertices -/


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

/-- Open the chosen chain immediately before its middle layer. -/
def trim (c : Option (Row d)) := C.bare \ (C.first c).edges

variable {c i : Option (Row d)}

lemma trim_sub (c : Option (Row d)) : C.trim c ≤ C.bare := fun _ _ e => e.1

lemma trim_row (c : Option (Row d)) : P.rowGraph ≤ C.trim c := by
  intro x y h
  refine ⟨Or.inl h,fun f => ?_⟩
  obtain ⟨a,b⟩ := P.row_profile.both h
  exact (C.cross (show C.chains.Adj x y from ⟨c,Or.inl f⟩)).elim
    (fun m => m a) (fun m => m b)

lemma trim_chain (diff : i ≠ c) : C.segment i ≤ C.trim c := by
  intro x y h
  refine ⟨Or.inr ⟨i,h⟩,fun f => ?_⟩
  have a := (joined (C.first i).across (C.last i).across (L.columns i)).inside h
  have b := (joined (C.first c).across (C.last c).across (L.columns c)).inside (Or.inl f)
  exact disjoint_left.mp (L.tracks i c diff) a b

lemma trim_last (c : Option (Row d)) : (C.last c).edges ≤ C.trim c := by
  intro x y e
  refine ⟨Or.inr ⟨c,Or.inr e⟩,fun h => ?_⟩
  have l := (C.first c).across
  rcases l.cross h with a|a <;> rcases (C.last c).across.cross e with b|b
  · exact disjoint_left.mp l.dis a.1 b.1
  · exact disjoint_left.mp (L.columns c) a.1 b.1
  · exact disjoint_left.mp (L.columns c) a.2 b.2
  exact disjoint_left.mp l.dis a.2 b.2

lemma middle_cap (m : x ∈ L.cell p s (middle c)) : ((C.trim c).neighborSet x).ncard ≤ 1 := by
  obtain ⟨y,_,e⟩ := (C.first c).across.symm.next m
  have a : (C.first c).edges.Adj x y :=
    show y ∈ (C.first c).edges.neighborSet x by rw [e]; simp
  have sub : (C.trim c).neighborSet x ⊂ C.bare.neighborSet x := by
    refine ⟨fun _ f => C.trim_sub c f,fun k => ?_⟩
    exact (k (show y ∈ C.bare.neighborSet x from Or.inr ⟨c,Or.inl a⟩)).2 a
  have cnt := Set.ncard_lt_ncard sub
  rw [C.bare_profile.degree] at cnt
  split_ifs at cnt <;> omega

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaTrim

/- Lovasz.VistaAhead -/
section PartVistaAhead

/-! # Reaching a position without recrossing the opened chain -/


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

def index : Option (Row d) → ℕ
  | some i => i.val
  | none => count d + 1

def Ahead (c : Option (Row d)) (x : V) :=
  ∃ y ∈ P.positions, (C.trim c).Reachable x y

variable {c i : Option (Row d)}

lemma extend_ahead (a : (C.trim c).Reachable x y) (b : C.Ahead c y) : C.Ahead c x := by
  obtain ⟨w,h,e⟩ := b
  exact ⟨w,h,a.trans e⟩

lemma ahead_end (m : x ∈ L.ordinaryEnd p s true) : C.Ahead c x := by
  obtain ⟨i,h⟩ := (L.ordinaryEnd_iff true).mp m
  let u : ↥(L.ends p s i.succ) := ⟨x,mem_union_right _ h⟩
  exact ⟨_,(P.destination _ u).property,(P.path_to _ u).mono (C.trim_row c)⟩

lemma ahead_chain (diff : i ≠ c) (done : ∀ y ∈ L.target p s i, C.Ahead c y)
    (m : x ∈ L.source p s i) : C.Ahead c x := by
  obtain ⟨y,h,e⟩ := advance (C.first i).across (C.last i).across (mem_union_left _ m)
  exact C.extend_ahead (e.mono (C.trim_chain diff)) (done y h)

lemma ahead_row (i : Row d)
    (more : ∀ y ∈ L.cell p s (matching i true), C.Ahead c y)
    (m : x ∈ L.cell p s (matching i false)) : C.Ahead c x := by
  obtain ⟨y,k,r⟩ := Mesh.Row.from_left _ _ (P.row_fits i) m
  have sub : P.rowInsert i ≤ P.rowGraph := fun _ _ h => ⟨i,Or.inr h⟩
  apply C.extend_ahead (r.mono (sub.trans (C.trim_row c)))
  rcases mem_union.mp k with a|a
  · exact more _ a
  exact ⟨y,P.position i a,.rfl⟩

lemma ahead_right (i : Row d) (le : index c ≤ i.val) :
    ∀ x ∈ L.cell p s (matching i true), C.Ahead c x := by
  induction i using Fin.reverseInduction with
  | last =>
    intro x h
    have ne : none ≠ c := by
      rintro rfl
      simp [index] at le
    exact C.ahead_chain ne (fun _ => C.ahead_end) h
  | cast k ih =>
    intro x h
    have a : x ∈ L.source p s (some k.succ) := by rw [L.after]; exact h
    have lt : index c < k.succ.val := Nat.lt_succ_of_le le
    have ne : some k.succ ≠ c := by
      rintro rfl
      exact (lt_irrefl _) lt
    exact C.ahead_chain ne (fun _ => C.ahead_row k.succ (ih lt.le)) a

lemma ahead (m : x ∈ L.cell p s (middle c)) : C.Ahead c x := by
  obtain ⟨y,h,w⟩ := (C.last c).across.next m
  have e : (C.last c).edges.Adj x y :=
    show y ∈ (C.last c).edges.neighborSet x by rw [w]; simp
  apply C.extend_ahead (e.reachable.mono (C.trim_last c))
  cases c with
  | none => exact C.ahead_end h
  | some i => exact C.ahead_row i (C.ahead_right i le_rfl) h

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaAhead

/- Lovasz.VistaMiddleTip -/
section PartVistaMiddleTip

/-! # A middle vertex is identified by its forward endpoint -/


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
variable {c : Option (Row d)} {u : ↥P.positions}

lemma middle_away (m : x ∈ L.cell p s (middle c)) (h : y ∈ P.positions) : y ≠ x := by
  rintro rfl
  exact disjoint_left.mp (L.off_rows c) (P.row_profile.roots (mem_union_left _ h)) m

lemma only_middle (a : x ∈ L.cell p s (middle c)) (b : y ∈ L.cell p s (middle c))
    (e : (C.trim c).Reachable u.val x) (f : (C.trim c).Reachable u.val y) : x = y :=
  C.bare_profile.same_leaf (C.trim_sub c) (fixed_tip u.property) (C.middle_cap b)
    (C.middle_cap a) (middle_away b u.property) (middle_away a u.property) f e

variable {Z₀ : Finset V} (H : P.Filled Z₀)

def tipOf (u : ↥P.positions) (b : Bool) := if b then C.mate H u else u

lemma middle_end (a : x ∈ L.cell p s (middle c))
    (e : C.bare.Reachable u.val x) :
    ∃ b, (C.trim c).Reachable (C.tipOf H u b).val x := by
  obtain ⟨y,h,f⟩ := C.ahead a
  let v : ↥P.positions := ⟨y,h⟩
  by_cases eq : u = v
  · exact ⟨false,show (C.trim c).Reachable u.val x by rw [eq]; exact f.symm⟩
  have l := C.endpoints H eq (e.trans (f.mono (C.trim_sub c)))
  exact ⟨true,show (C.trim c).Reachable (C.mate H u).val x by rw [l]; exact f.symm⟩

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaMiddleTip

/- Lovasz.VistaIncidentTrial -/
section PartVistaIncidentTrial

/-! # Each endpoint determines a unique chosen trial in a layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Ten.Returns Lovasz.Unified
open Lovasz.Nine Lovasz.Nine.Interface Lovasz.Simplified Lovasz.Selection Lovasz.Sample
open Insertion
namespace Chains
variable {V : Type} [Fintype V] {Γ H G : SimpleGraph V} {R : Weight V}
  {S T B : Finset V} {σ : V → ℝ} {f : ↥(arcs R S σ) → ℝ} {x y : V}
  {a d D Λ t k : ℝ}

namespace Proposal
variable {P : Proposal Γ R σ S T a d D Λ t} {i j : P.Trial}

lemma tail_pos (i : P.Trial) : σ (P.tail i) = 1 := by
  cases i with
  | inl i => exact (arc_data i).2.1
  | inr i => exact (arc_data i).2.1

lemma trial_inj (l : P.tail i = P.tail j) (r : P.head i = P.head j) : i = j := by
  have dis : Disjoint (mixed σ S T) (mixed σ T S) :=
    (mixed_separate (show Separate S T ∅ from ⟨P.dis,by simp,by simp⟩)).st
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext l r))
  · change i.val.1 = j.val.1 at l
    exact (disjoint_left.mp dis (l ▸ (arc_data i).1.1) (arc_data j).1.1).elim
  · change i.val.1 = j.val.1 at l
    exact (disjoint_left.mp dis (arc_data j).1.1 (l ▸ (arc_data i).1.1)).elim
  exact congrArg Sum.inr (Subtype.ext (Prod.ext l r))

namespace Choice
variable (C : P.Choice)

lemma ordered (h : C.vote i ≠ 0) (a : P.tail i = x ∨ P.head i = x)
    (one : C.edges.neighborSet x = {y}) :
    (P.tail i = x ∧ P.head i = y) ∨ (P.tail i = y ∧ P.head i = x) := by
  have e := C.selected_edge i h
  rcases a with a|a
  · have k : P.head i ∈ C.edges.neighborSet x := a ▸ e
    rw [one] at k
    exact Or.inl ⟨a,k⟩
  have k : P.tail i ∈ C.edges.neighborSet x := a ▸ e.symm
  rw [one] at k
  exact Or.inr ⟨k,a⟩

lemma incident (h : C.vote i ≠ 0) (g : C.vote j ≠ 0)
    (a : P.tail i = x ∨ P.head i = x) (b : P.tail j = x ∨ P.head j = x)
    (one : C.edges.neighborSet x = {y}) : i = j := by
  have r := C.ordered h a one
  have s := C.ordered g b one
  have l := tail_pos i
  have m := tail_pos j
  have n := P.opposite (C.across.sub (C.selected_edge i h))
  apply trial_inj <;> grind

end Choice
end Proposal
end Chains

end Lovasz.Ten.Layers
end

end PartVistaIncidentTrial

/- Lovasz.VistaChainIdentity -/
section PartVistaChainIdentity

/-! # Identifying a trial from its layer and middle endpoint -/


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
variable {c : Option (Row d)} {u : ↥P.positions}

def lane (i : P.PairTrial c) : Bool := Sum.elim (fun _ => false) (fun _ => true) i

def Touch (i : P.PairTrial c) (x : V) :=
  x ∈ L.cell p s (middle c) ∧ (P.tail c i = x ∨ P.head c i = x)

lemma determined {i j₁ : P.PairTrial c} (a : C.indicator c i ≠ 0) (b : C.indicator c j₁ ≠ 0)
    (h : Touch (P := P) i x) (g : Touch (P := P) j₁ x)
    (same : lane (P := P) i = lane (P := P) j₁) : i = j₁ := by
  rcases i with i|i <;> rcases j₁ with j₁|j₁
  · obtain ⟨_,_,one⟩ := (C.first c).across.symm.next h.1
    exact congrArg Sum.inl ((C.first c).incident a b h.2 g.2 one)
  · contradiction
  · contradiction
  obtain ⟨_,_,one⟩ := (C.last c).across.next h.1
  exact congrArg Sum.inr ((C.last c).incident a b h.2 g.2 one)

lemma contact {i : P.PairTrial c} (a : C.indicator c i ≠ 0)
    (e : C.bare.Reachable u.val (P.tail c i)) :
    ∃ x, Touch (P := P) i x ∧ C.bare.Reachable u.val x := by
  have edge := C.actual a
  have f : C.bare.Adj (P.tail c i) (P.head c i) := Or.inr ⟨c,edge⟩
  have b := e.trans f.reachable
  rcases edge with l|r
  · rcases (C.first c).across.cross l with h|h
    · exact ⟨_,⟨h.2,Or.inr rfl⟩,b⟩
    exact ⟨_,⟨h.1,Or.inl rfl⟩,e⟩
  rcases (C.last c).across.cross r with h|h
  · exact ⟨_,⟨h.1,Or.inl rfl⟩,e⟩
  exact ⟨_,⟨h.2,Or.inr rfl⟩,b⟩

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaChainIdentity

/- Lovasz.VistaFourTrials -/
section PartVistaFourTrials

/-! # A uniform bound when a single chain is being sampled -/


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
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)

def Address (i : P.Test rank z) (u : ↥P.positions) (b : Bool × Bool) :=
  lane (P := P) (c := i.1.val) i.2 = b.1 ∧
    ∃ x, Touch (P := P) (c := i.1.val) i.2 x ∧
      (C.trim i.1.val).Reachable (C.tipOf H u b.2).val x

lemma encode_end (i : P.Test rank z) (m : i ∈ C.requests rank u z) :
    ∃ b, C.Address H rank z i u b := by
  obtain ⟨_,a,e⟩ := (C.reads rank z).mp m
  obtain ⟨x,h,f⟩ := C.contact (c := i.1.val) (i := i.2) a e
  obtain ⟨b,k⟩ := C.middle_end H h.1 f
  exact ⟨⟨_,b⟩,rfl,x,h,k⟩

set_option maxHeartbeats 650000 in
lemma key_eq (one : Function.Injective rank) (i j : P.Test rank z)
    (m : i ∈ C.requests rank u z) (n : j ∈ C.requests rank u z) (b : Bool × Bool)
    (h : C.Address H rank z i u b) (g : C.Address H rank z j u b) : i = j := by
  obtain ⟨c,i⟩ := i
  obtain ⟨a,j⟩ := j
  have eq : c = a := Subtype.ext (one (c.property.trans a.property.symm))
  subst a
  obtain ⟨l,x,k,f⟩ := h
  obtain ⟨r,y,t,w⟩ := g
  have same : x = y := C.only_middle k.1 t.1 f w
  subst y
  have p := ((C.reads rank z).mp m).2.1
  have q := ((C.reads rank z).mp n).2.1
  exact congrArg (Sigma.mk c) (C.determined (c := c.val) (i := i) (j₁ := j)
    p q k t (l.trans r.symm))

include H in
theorem four (one : Function.Injective rank) (u : ↥P.positions) :
    (C.requests rank u z).card ≤ 4 := by
  choose f h using fun i : ↥(C.requests rank u z) => C.encode_end H rank z i.val i.property
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext (C.key_eq H rank z one i.val j.val i.property j.property
      (f j) (e ▸ h i) (h j))
  simpa using Fintype.card_le_of_injective f inj

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaFourTrials

/- Lovasz.VistaPartColor -/
section PartVistaPartColor

/-! # Boundary destinations and every cycle preserve the prescribed color -/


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

open Trees

lemma keeps (i : Row d) (e : (P.frame i).H.Adj x y) :
    L.color p s i x = L.color p s i y := by
  obtain ⟨H,_,eq,_⟩ := P.fixed.certified i
  change (P.fixed.row i).H.Adj x y at e
  rw [eq] at e
  exact e.2

lemma same_color (i : Row d) (e : (P.frame i).H.Reachable x y) :
    L.color p s i x = L.color p s i y :=
  Phase.reachable_closed (fun z => L.color p s i x = L.color p s i z)
    rfl (fun _ _ h g => h.trans (P.keeps i g)) e

lemma dest_color (i : Row d) (u : ↥(L.ends p s i)) :
    L.color p s i u.val = L.color p s i (P.destination i u).val :=
  P.same_color i ⟨(P.frame i).leg (P.selection i) u⟩

lemma part_color (i : Row d) (b : ↥(P.frame i).ring.parts) (h : x ∈ b.val) :
    L.color p s i ((P.frame i).ring.cycle b).base = L.color p s i x := by
  let c := (P.frame i).ring.cycle b
  have m : x ∈ Lovasz.Short.foot c.walk := by rw [c.site]; exact h
  have le : traceGraph c.walk ≤ (P.frame i).H :=
    fun _ _ e => (P.frame i).use e.adj_sub
  exact P.same_color _ (trace_reach _ le m)

lemma label_color (u v : ↥P.positions) (i : Row d) (m : P.level u = i)
    (eq : P.turns.label u = P.turns.label v) :
    L.color p s i u.val = L.color p s i v.val := by
  have same : P.label u = P.label v := P.number.injective eq
  have r := P.labeled v
  rw [← same] at r
  subst i
  exact (P.part_color _ (P.label u).2 (P.labeled u)).symm.trans (P.part_color _ _ r)

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaPartColor

/- Lovasz.VistaCrossEnd -/
section PartVistaCrossEnd

/-! # A variable insertion joins opposite boundaries in one or two steps -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

open Insertion

def Crossing (A B : Finset V) (x y : V) :=
  (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)

theorem cross_end (h : Fits G A B U (Charges.rest Z)) (m : x ∈ A ∪ B) :
    ∃ y, Crossing A B x y ∧ G.Reachable x y ∧
      (G.Adj x y ∨ ∃ z ∈ U, G.Adj x z ∧ G.Adj z y) := by
  obtain ⟨z,r⟩ := Set.ncard_eq_one.mp (h.outer _ m)
  have e : G.Adj x z := show z ∈ G.neighborSet x by rw [r]; simp
  rcases h.edge e with a|a|a|a
  · exact ⟨z,Or.inl a,e.reachable,Or.inl e⟩
  · exact ⟨z,Or.inr a,e.reachable,Or.inl e⟩
  · exact (mem_union.mp m).elim (fun l => (disjoint_left.mp h.sep.su l a.1).elim)
      (fun l => (disjoint_left.mp h.sep.tu l a.1).elim)
  have two : Charges.rest Z z = 2 := by
    have nn := Set.ncard_ne_zero_of_mem (show x ∈ G.neighborSet z from e.symm)
    rw [h.amount z a.1] at nn
    by_cases l : z ∈ Z
    · simp [Charges.rest,l] at nn
    simp [Charges.rest,l]
  obtain ⟨l,sl,t,st,k⟩ := h.through z a.1 two
  rcases mem_union.mp m with left|right
  · have f : G.Adj z t := show t ∈ G.neighborSet z by rw [k]; simp
    exact ⟨t,Or.inl ⟨left,st⟩,e.reachable.trans f.reachable,Or.inr ⟨z,a.1,e,f⟩⟩
  have f : G.Adj z l := show l ∈ G.neighborSet z by rw [k]; simp
  exact ⟨l,Or.inr ⟨right,sl⟩,e.reachable.trans f.reachable,Or.inr ⟨z,a.1,e,f⟩⟩

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaCrossEnd

/- Lovasz.VistaDifferent -/
section PartVistaDifferent

/-! # A variable link always joins different cycles -/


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

lemma boundary_color (x y : ↥(L.ends p s 0))
    (cross : Crossing (L.cell p s (boundary 0 false)) (L.cell p s (boundary 0 true))
      x.val y.val) :
    L.color p s 0 x.val ≠ L.color p s 0 y.val := by
  rcases cross with a|a <;> rw [L.of_boundary a.1,L.of_boundary a.2] <;> decide

lemma other_cycle (x y : ↥(L.ends p s 0))
    (cross : Crossing (L.cell p s (boundary 0 false)) (L.cell p s (boundary 0 true))
      x.val y.val) :
    P.turns.label (P.destination 0 x) ≠ P.turns.label (P.destination 0 y) := by
  intro eq
  have r := P.level_eq _ _ (P.destination_row 0 x)
  exact boundary_color x y cross ((P.dest_color 0 x).trans
    ((P.label_color _ _ 0 r eq).trans (P.dest_color 0 y).symm))

def CrossingPath (P : Pipeline J p s L a) (x y : V) :=
  P.flexible.graph.Adj x y ∨ ∃ z ∈ L.rest p s,
    P.flexible.graph.Adj x z ∧ P.flexible.graph.Adj z y

include C H in
lemma direct (x : ↥(L.ends p s 0)) :
    ∃ y : ↥(L.ends p s 0), P.turns.label (P.destination 0 x) ≠ P.turns.label (P.destination 0 y) ∧
      C.mate H (P.destination 0 x) = P.destination 0 y ∧ CrossingPath (P := P) x.val y.val := by
  obtain ⟨v,m,h,form⟩ := cross_end H.fits x.property
  let y : ↥(L.ends p s 0) := ⟨v,m.elim (fun a => mem_union_right _ a.2)
    (fun a => mem_union_left _ a.2)⟩
  have ne := other_cycle (P := P) x y m
  have le : H.graph ≤ C.graph H := le_sup_right.trans le_sup_right
  have path := ((P.path_to 0 x).symm.mono (show P.rowGraph ≤ C.graph H from le_sup_left)).trans
    ((h.mono le).trans ((P.path_to 0 y).mono le_sup_left))
  refine ⟨y,ne,(C.profile H).paired (fun e => ne (congrArg P.turns.label e)) path,?_⟩
  rcases form with e|⟨z,hz,e,f⟩
  · exact Or.inl (H.supported e)
  exact Or.inr ⟨z,hz,H.supported e,H.supported f⟩

lemma variable_distinct (m : P.variableEnd u) :
    P.turns.label u ≠ P.turns.label (C.mate H u) := by
  obtain ⟨x,rfl⟩ := m
  obtain ⟨y,n,e,_⟩ := C.direct H x
  rw [e]
  exact n

end Choices

end Pipeline

end Design

end Layout

end Lovasz.Ten.Layers
end

end PartVistaDifferent

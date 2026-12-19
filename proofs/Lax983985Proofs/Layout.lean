import Lax983985Proofs.Access

/-! # Complementary paths, chains and ordinary covers -/

/- Lax983985Proofs.VistaReady -/
section PartVistaReady

/- # A frame for arbitrary covers of the unused original vertices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

/-- The output of the path construction, before choosing any switch states. -/
def Assembled {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (I : Type) (_ : Finite I) (F : Lax983985Proofs.Frame G I),
    Nonempty (RootCover F.K F.unused F.roots)

/-- One threshold gives switch networks at every larger degree. -/
def ConstructionStatement : Prop :=
  ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
    G.Connected → VertexTransitive G → Regular G d → d₀ ≤ d → Assembled G

namespace Projection
open SimpleGraph Branches
variable {V W I : Type} {G H Γ : SimpleGraph V} {K : SimpleGraph W}
  {f : G →g K} {x y z : V} {u v : W} {S U T : Set V}

def allowed (G : SimpleGraph V) (Z : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ Z ∧ y ∈ Z
  symm := ⟨by rintro x y ⟨e,h,k⟩; exact ⟨e.symm,k,h⟩⟩
  loopless := ⟨by rintro x ⟨e,_⟩; exact e.ne rfl⟩

lemma allowed_le (G : SimpleGraph V) (Z : Set V) : allowed G Z ≤ G :=
  fun _ _ e => e.1

/-- A frame that permits all original edges between the vertices
that remain to be covered. -/
def Ready (G : SimpleGraph V) (I : Type) (U R : Set V) : Prop :=
  ∃ F : Lax983985Proofs.Frame G I, F.unused = U ∧ F.roots = R ∧ F.K = allowed G (U ∪ R)

variable {Q Z : Set V}

lemma active [Finite V] (C : RootCover G U Q) (e : C.paths.Adj x y) : x ∈ U ∪ Q := by
  have k := Set.ncard_ne_zero_of_mem (show y ∈ C.paths.neighborSet x from e)
  rw [C.degree,needed] at k
  by_contra h
  simp [(not_or.mp h).1,(not_or.mp h).2] at k

def restrict [Finite V] (C : RootCover G U Q) (inc : U ∪ Q ⊆ Z) :
    RootCover (allowed G Z) U Q where
  paths := C.paths
  degree := C.degree
  escapes := C.escapes
  allowed := fun _ _ e => ⟨C.allowed e,inc (active C e),inc (active C e.symm)⟩

theorem Ready.assemble [Fintype V] [Finite I] (h : Ready G I U Q)
    (C : RootCover G U Q) : Assembled G := by
  obtain ⟨F,rfl,rfl,k⟩ := h
  have c : Nonempty (RootCover F.K F.unused F.roots) := by
    rw [k]
    exact ⟨restrict C (fun _ h => h)⟩
  obtain ⟨P⟩ := c
  exact ⟨I,inferInstance,F,⟨P⟩⟩

end Projection

end Lax983985Proofs.Ten.Layers
end

end PartVistaReady

/- Lax983985Proofs.VistaFix -/
section PartVistaFix

/- # Reserving a cover of the special pair before the ordinary cover -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Projection
open SimpleGraph Branches
variable {V W I : Type} {G H Γ : SimpleGraph V} {K : SimpleGraph W}
  {f : G →g K} {x y z : V} {u v : W} {S U T : Set V}
variable [Fintype V] {Q R Z A B : Set V}

omit [Fintype V] in
lemma pieces (eq : U = A ∪ B) (no : Disjoint A B)
    (rs : Q = R ∪ T) (apart : Disjoint R T) (sep : Disjoint U Q) (x : V) :
    needed U Q x = needed A R x + needed B T x := by
  have a : x ∈ A → x ∉ B := fun h => Set.disjoint_left.mp no h
  have b : x ∈ R → x ∉ T := fun h => Set.disjoint_left.mp apart h
  have c : x ∈ U → x ∉ Q := fun h => Set.disjoint_left.mp sep h
  subst U Q
  simp only [needed,Set.mem_union] at c ⊢
  split_ifs <;> grind only

omit [Fintype V] in
lemma disjoint_pieces (eq : U = A ∪ B) (no : Disjoint A B)
    (rs : Q = R ∪ T) (apart : Disjoint R T) (sep : Disjoint U Q) :
    Disjoint (A ∪ R) (B ∪ T) := by
  subst U Q
  refine Set.disjoint_left.mpr fun x p q => ?_
  rcases p with h|h <;> rcases q with k|k
  · exact Set.disjoint_left.mp no h k
  · exact Set.disjoint_left.mp sep (Or.inl h) (Or.inr k)
  · exact Set.disjoint_left.mp sep (Or.inr k) (Or.inl h)
  exact Set.disjoint_left.mp apart h k

/-- Fix a cover of one part of the roots in advance. Here this part
is the two special roots and possibly the one omitted original. -/
theorem Ready.fix (h : Ready G I U Q) (eq : U = A ∪ B) (no : Disjoint A B)
    (rs : Q = R ∪ T) (apart : Disjoint R T) (C : RootCover G B T) :
    Ready G I A R := by
  obtain ⟨F,rfl,rfl,k⟩ := h
  have dis := disjoint_pieces eq no rs apart F.separate
  have b : B ∪ T ⊆ F.unused ∪ F.roots := by
    rw [eq,rs]
    exact Set.union_subset_union Set.subset_union_right Set.subset_union_right
  have a : A ∪ R ⊆ F.unused ∪ F.roots := by
    rw [eq,rs]
    exact Set.union_subset_union Set.subset_union_left Set.subset_union_left
  have sub : C.paths ≤ F.K := by rw [k]; exact (restrict C b).allowed
  have more : allowed G (A ∪ R) ≤ F.K := by
    rw [k]
    exact fun _ _ e => ⟨e.1,a e.2.1,a e.2.2⟩
  have d (x y) (p : F.fixed.Adj x y) (e : C.paths.Adj x y) := F.distinct _ _ p (sub e)
  have deg (x) : ((F.fixed ⊔ C.paths).neighborSet x).ncard + needed A R x =
      (F.fixed.neighborSet x).ncard + needed F.unused F.roots x := by
    rw [degree_sup d,C.degree,pieces eq no rs apart F.separate]
    omega
  have reach (x) (hx : x ∉ F.unused) :
      ∃ i, ∃ y ∈ (F.sw i).site, (F.fixed ⊔ C.paths).Reachable x y := by
    obtain ⟨i,y,m,p⟩ := F.access _ hx
    exact ⟨i,y,m,p.mono le_sup_left⟩
  have expanded : F.fixed ⊔ C.paths ⊔ allowed G (A ∪ R) ≤ F.fixed ⊔ F.K :=
    sup_le (sup_le le_sup_left (sub.trans le_sup_right)) (more.trans le_sup_right)
  refine ⟨{ sw := F.sw
            fixed := F.fixed ⊔ C.paths
            K := allowed G (A ∪ R)
            unused := A
            roots := R
            separate := F.separate.mono (by rw [eq]; exact Set.subset_union_left)
              (by rw [rs]; exact Set.subset_union_left)
            fixed_le := sup_le F.fixed_le C.allowed
            K_le := allowed_le _ _
            sites := F.sites
            avoid := fun i b x y e => F.avoid i b x y (expanded e)
            distinct := ?_
            on_site := fun i x m => (deg x).trans (F.on_site i x m)
            off_site := fun x m => (deg x).trans (F.off_site x m)
            access := ?_
            exits := ?_ },rfl,rfl,rfl⟩
  · rintro x y (e|e) q
    · exact F.distinct _ _ e (more q)
    exact Set.disjoint_left.mp dis q.2.1 (active C e)
  · intro x hx
    by_cases m : x ∈ F.unused
    · have xb : x ∈ B := by rw [eq] at m; exact Or.resolve_left m hx
      obtain ⟨y,hy,p⟩ := C.escapes _ xb
      have root : y ∈ F.roots := by rw [rs]; exact Or.inr hy
      obtain ⟨i,z,a,q⟩ := reach _ (Set.disjoint_right.mp F.separate root)
      exact ⟨i,z,a,(p.mono le_sup_right).trans q⟩
    exact reach x m
  intro i j
  have chain := F.exits i j
  induction chain with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨x,hx,y,hy,p⟩ := e
    exact ih.tail ⟨x,hx,y,hy,p.mono le_sup_left⟩

end Projection

end Lax983985Proofs.Ten.Layers
end

end PartVistaFix

/- Lax983985Proofs.VistaAcross -/
section PartVistaAcross

/- # A matching across two paired bands from the two opposite-shore problems -/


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

structure Across (Γ G : SimpleGraph V) (S T : Finset V) : Prop where
  dis : Disjoint S T
  sub : G ≤ Γ
  exact_degree : Covers G (S ∪ T)
  cross : ∀ ⦃x y⦄, G.Adj x y → (x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S)

lemma Covers.join (a : Covers H S) (b : Covers G T) (d : Disjoint S T) :
    Covers (H ⊔ G) (S ∪ T) := by
  intro x
  have ne (x y) (e : H.Adj x y) (f : G.Adj x y) :=
    disjoint_left.mp d (a.inside e) (b.inside f)
  rw [degree_sup ne,a,b]
  by_cases h : x ∈ S
  · simp [h,disjoint_left.mp d h]
  simp [h]

lemma combine (sign : ∀ x, σ x = 1 ∨ σ x = -1) (dis : Disjoint S T)
    (a : Covers H (mixed σ S T)) (b : Covers G (mixed σ T S))
    (h : H ≤ Γ) (g : G ≤ Γ) (op : Opposite Γ σ) : Across Γ (H ⊔ G) S T := by
  have sep : Separate S T ∅ := ⟨dis,by simp,by simp⟩
  refine ⟨dis,sup_le h g,?_,?_⟩
  · rw [← mixed_union sign]
    exact a.join b (mixed_separate sep).st
  rintro x y (e|e)
  · exact mixed_edge (a.inside e) (a.inside e.symm) (op (h e))
  exact (mixed_edge (b.inside e) (b.inside e.symm) (op (g e))).symm

omit [Fintype V] in
lemma Across.next (p : Across Γ G S T) (hx : x ∈ S) :
    ∃ y ∈ T, G.neighborSet x = {y} := by
  have e := p.exact_degree x
  rw [if_pos (mem_union_left _ hx)] at e
  obtain ⟨y,h⟩ := Set.ncard_eq_one.mp e
  have z : G.Adj x y := show y ∈ G.neighborSet x by rw [h]; simp
  exact ⟨y,((p.cross z).resolve_right fun a => disjoint_left.mp p.dis hx a.1).2,h⟩

omit [Fintype V] in
lemma Across.symm (p : Across Γ G S T) : Across Γ G T S :=
  ⟨p.dis.symm,p.sub,by rw [union_comm]; exact p.exact_degree,fun _ _ e => (p.cross e).symm⟩

end Chains

end Lax983985Proofs.Ten.Layers
end

end PartVistaAcross

/- Lax983985Proofs.VistaTrialChoice -/
section PartVistaTrialChoice

/- # Matching vectors obtained with or without forbidden returns -/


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

variable (L : Layer R S σ a d D Λ t) (law : Admissible d D Λ k)
  (metric : Lax983985Proofs.Metric.Good Γ d R) (low : Lax983985Proofs.Metric.Seven.Low Γ d R)

/-- This supplies a default choice when no exclusion is imposed.
The same realization theorem accepts a vector from a return schedule. -/
theorem free : ∃ f, (L.batch law metric low).Good f := by
  obtain ⟨w,pos,_,h⟩ := L.select (J := Empty) law metric low (fun _ _ => False)
    (fun _ => ∅) (fun j => j.elim) (fun j => j.elim)
    (fun i => by simpa using (div_nonneg (L.weights.positive i).le (by norm_num : (0:ℝ) ≤ 4)))
  obtain ⟨f,bin,one,sub⟩ := h.matching
  exact ⟨f,bin,one,w,pos,h,sub⟩

lemma supported {w : ↥(arcs R S σ) → Bool} (sign : Sides R σ) (bin : Binary f)
    (incl : ∀ i, Interface.kept w i = 0 → f i = 0) : graph (select f) sign ≤ graph w sign := by
  have part (u v) : oriented (select f) u v ≤ oriented w u v := by
    unfold oriented
    split
    next e =>
      rw [selected bin]
      let i : ↥(arcs R S σ) := ⟨(u,v),e⟩
      rcases Interface.is_binary w i with h|h
      · exact le_of_eq ((incl i h).trans h.symm)
      change f i ≤ Interface.kept w i
      rw [h]
      rcases bin i with a|a <;> norm_num [a]
    exact le_rfl
  intro u v e
  change entry (select f) u v = 1 at e
  have le : entry (select f) u v ≤ entry w u v := add_le_add (part _ _) (part _ _)
  rcases entry_bits w sign u v with z|z
  · linarith only [e,z,le]
  exact z

theorem realize (good : (L.batch law metric low).Good f) :
    Covers (graph (select f) L.signs) S ∧ graph (select f) L.signs ≤ Γ ∧
      ∃ w, Rounded (ori R S σ) L.weights.X k (error Λ k) w ∧
        graph (select f) L.signs ≤ graph w L.signs := by
  obtain ⟨bin,one,w,_,h,sub⟩ := good
  exact ⟨matching _ bin one,graph_le _ _ metric,w,h,supported _ bin sub⟩

end Chains

end Lax983985Proofs.Ten.Layers
end

end PartVistaTrialChoice

/- Lax983985Proofs.VistaProposal -/
section PartVistaProposal

/- # The pair of opposite-shore batches for a matching step -/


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

/-- Both directions of the shore split are sampled at the same
multiplier. Each one retains its actual batch for subsequent exclusions. -/
structure Proposal (Γ : SimpleGraph V) (R : Weight V) (σ : V → ℝ)
    (S T : Finset V) (a d D Λ t : ℝ) where
  dis : Disjoint S T
  metric : Lax983985Proofs.Metric.Good Γ d R
  low : Lax983985Proofs.Metric.Seven.Low Γ d R
  rate : Admissible d D Λ D
  left : Layer R (mixed σ S T) σ a d D Λ t
  right : Layer R (mixed σ T S) σ a d D Λ t
  opposite : Opposite Γ σ

namespace Proposal
variable (P : Proposal Γ R σ S T a d D Λ t)

abbrev positive := P.left.batch P.rate P.metric P.low
abbrev negative := P.right.batch P.rate P.metric P.low

structure Choice (P : Proposal Γ R σ S T a d D Λ t) where
  forward : ↥(arcs R (mixed σ S T) σ) → ℝ
  back : ↥(arcs R (mixed σ T S) σ) → ℝ
  first : P.positive.Good forward
  second : P.negative.Good back

theorem choose : Nonempty P.Choice := by
  obtain ⟨f,h⟩ := free P.left P.rate P.metric P.low
  obtain ⟨g,k⟩ := free P.right P.rate P.metric P.low
  exact ⟨⟨f,g,h,k⟩⟩

namespace Choice
variable {P : Proposal Γ R σ S T a d D Λ t} (C : P.Choice)

def edges := graph (select C.forward) P.left.signs ⊔ graph (select C.back) P.right.signs

theorem across : Across Γ C.edges S T := by
  obtain ⟨l,s,_⟩ := realize P.left P.rate P.metric P.low C.first
  obtain ⟨r,t,_⟩ := realize P.right P.rate P.metric P.low C.second
  exact combine P.left.signs.sign P.dis l r s t P.opposite

theorem support :
    ∃ (x : ↥(arcs R (mixed σ S T) σ) → Bool) (y : ↥(arcs R (mixed σ T S) σ) → Bool),
      Rounded (ori R (mixed σ S T) σ) P.left.weights.X D (error Λ D) x ∧
      Rounded (ori R (mixed σ T S) σ) P.right.weights.X D (error Λ D) y ∧
      C.edges ≤ graph x P.left.signs ⊔ graph y P.right.signs := by
  obtain ⟨_,_,x,h,s⟩ := realize P.left P.rate P.metric P.low C.first
  obtain ⟨_,_,y,k,t⟩ := realize P.right P.rate P.metric P.low C.second
  exact ⟨x,y,h,k,sup_le_sup s t⟩

end Choice
end Proposal

end Chains

end Lax983985Proofs.Ten.Layers
end

end PartVistaProposal

/- Lax983985Proofs.VistaProbe -/
section PartVistaProbe

/- # The oriented trial of every selected matching edge -/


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

/-- The actual oriented trial for either direction of a chosen edge. -/
lemma probe (s : Sides R σ) (bin : Binary f) (e : (graph (select f) s).Adj x y) :
    ∃ i : ↥(arcs R S σ), f i ≠ 0 ∧ (i.val.1 = x ∨ i.val.1 = y) := by
  change entry (select f) x y = 1 at e
  by_cases h : (x,y) ∈ arcs R S σ
  · refine ⟨⟨(x,y),h⟩,?_,Or.inl rfl⟩
    simp only [entry,oriented,dif_pos h,dif_neg (reverse_absent s h),
      add_zero,selected bin] at e
    exact ne_zero_of_eq_one e
  by_cases k : (y,x) ∈ arcs R S σ
  · refine ⟨⟨(y,x),k⟩,?_,Or.inr rfl⟩
    simp only [entry,oriented,dif_pos k,dif_neg h,zero_add,selected bin] at e
    exact ne_zero_of_eq_one e
  simp [entry,oriented,h,k] at e

namespace Proposal
variable (P : Proposal Γ R σ S T a d D Λ t)

abbrev Trial (_P : Proposal Γ R σ S T a d D Λ t) :=
  ↥(arcs R (mixed σ S T) σ) ⊕ ↥(arcs R (mixed σ T S) σ)

def tail : P.Trial → V := Sum.elim (fun i => i.val.1) (fun i => i.val.1)
def head : P.Trial → V := Sum.elim (fun i => i.val.2) (fun i => i.val.2)

namespace Choice
variable {P} (C : P.Choice)

def vote : P.Trial → ℝ := Sum.elim C.forward C.back

lemma uses (e : C.edges.Adj x y) :
    ∃ i : P.Trial, C.vote i ≠ 0 ∧ (P.tail i = x ∨ P.tail i = y) := by
  rcases e with h|h
  · obtain ⟨i,u,k⟩ := probe _ C.first.1 h
    exact ⟨.inl i,u,k⟩
  obtain ⟨i,u,k⟩ := probe _ C.second.1 h
  exact ⟨.inr i,u,k⟩

end Choice
end Proposal
end Chains

end Lax983985Proofs.Ten.Layers
end

end PartVistaProbe

/- Lax983985Proofs.VistaChosenTrial -/
section PartVistaChosenTrial

/- # Reading the two endpoints of a nonzero trial -/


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

lemma chosen_edge (s : Sides R σ) (bin : Binary f) (i : ↥(arcs R S σ)) (on : f i ≠ 0) :
    (graph (select f) s).Adj i.val.1 i.val.2 := by
  obtain ⟨⟨x,y⟩,m⟩ := i
  change entry (select f) x y = 1
  simp only [entry,oriented,dif_pos m,dif_neg (reverse_absent s m),
    add_zero,selected bin]
  exact (bin _).resolve_left on

namespace Proposal
variable {P : Proposal Γ R σ S T a d D Λ t}

lemma Choice.selected_edge (C : P.Choice) (i : P.Trial) (on : C.vote i ≠ 0) :
    C.edges.Adj (P.tail i) (P.head i) := by
  cases i with
  | inl i => exact Or.inl (chosen_edge _ C.first.1 i on)
  | inr i => exact Or.inr (chosen_edge _ C.second.1 i on)

end Proposal
end Chains

end Lax983985Proofs.Ten.Layers
end

end PartVistaChosenTrial

/- Lax983985Proofs.VistaExpense -/
section PartVistaExpense

/- # One variation budget for every candidate in the reserve -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Unified Lax983985Proofs.Orientation
open Branches Branches.Groups
namespace Access
variable {V : Type} [Fintype V] {Γ H G K L J : SimpleGraph V}
  {R : Weight V} {σ : V → ℝ} {T S Y B : Finset V} {t w D : ℝ} {d N : ℕ}

lemma Slim.narrow (sl : Slim D t w) (big : 1 ≤ D) (tp : 0 ≤ t) (wp : 0 ≤ w) :
    t ≤ w ∧ D^1080*t ≤ w := by
  have lo := le_mul_of_one_le_left tp (show 1 ≤ D^1080 from one_le_pow₀ big)
  have r : Insertion.ratio ≤ 1 := by unfold Insertion.ratio Insertion.accuracy; norm_num
  have h := mul_le_mul_of_nonneg_right r wp
  unfold Slim at sl
  constructor <;> linarith only [tp,lo,h,sl]

lemma Fresh.total (h : Fresh Γ H G K L R σ T S Y B D t w) (sl : Slim D t w)
    (big : 1 ≤ D) (tp : 0 ≤ t) (wp : 0 ≤ w) {f : V → ℝ} (hf : Binary f) :
    edgeCost (K ⊔ L ⊔ G) (R.avg f) ≤ 401*D*w*R.energy f := by
  have le := (sl.narrow big tp wp).1
  have base := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le
    (zero_le_one.trans big)) (R.energy_nonneg f)
  refine (edge_union _ _ _).trans
    ((add_le_add ((edge_union _ _ _).trans (add_le_add (h.internal.cost f hf)
      (h.attachments.cost f hf))) (h.service.cost f hf)).trans ?_)
  linarith only [base]

lemma Fresh.le (h : Fresh Γ H G K L R σ T S Y B D t w) : K ⊔ L ⊔ G ≤ Γ :=
  sup_le (sup_le h.internal.sub h.attachments.sub) h.service.sub
variable {ι : Type} [Fintype ι]

lemma expense (support : ι → SimpleGraph V) (big : 1 ≤ D) (wp : 0 ≤ w)
    (count : (Fintype.card ι:ℝ) ≤ 40*D)
    (first : ∀ f, Binary f → edgeCost H (R.avg f) ≤ 104*w*R.energy f)
    (others : ∀ i f, Binary f → edgeCost (support i) (R.avg f) ≤ 401*D*w*R.energy f)
    {f : V → ℝ} (hf : Binary f) :
    edgeCost (H ⊔ Trees.unite support) (R.avg f) ≤ 16200*D^2*w*R.energy f := by
  have e := R.energy_nonneg f
  have dn := zero_le_one.trans big
  have sum : edgeCost (Trees.unite support) (R.avg f) ≤ Fintype.card ι * (401*D*w*R.energy f) := by
    refine (Trees.unite_cost _ _).trans ?_
    have q := sum_le_sum (s := univ) fun i _ => others i f hf
    simpa using q
  have size := sum.trans (mul_le_mul_of_nonneg_right count (by positivity))
  have widen := mul_le_mul_of_nonneg_right (show 1 ≤ D^2 from one_le_pow₀ big) (mul_nonneg wp e)
  refine (edge_union _ _ _).trans ((add_le_add (first f hf) size).trans ?_)
  linarith only [widen,mul_nonneg wp e]

abbrev Days (d : ℕ) := Option (Jobs (sizeD d))

lemma day_count (big : 1 ≤ scale d) : (Fintype.card (Days d):ℝ) ≤ 40*scale d := by
  unfold scale at big ⊢
  have p : 1 ≤ sizeD d := by exact_mod_cast big
  exact_mod_cast card_pairs p

theorem account (support : Days d → SimpleGraph V) (big : 1 ≤ scale d)
    (tp : 0 ≤ t) (wp : 0 ≤ w) (sl : Slim (scale d) t w)
    (first : ∀ f, Binary f → edgeCost H (R.avg f) ≤ 104*scale d^1080*t*R.energy f)
    (others : ∀ i f, Binary f → edgeCost (support i) (R.avg f) ≤ 401*scale d*w*R.energy f)
    {f : V → ℝ} (hf : Binary f) :
    edgeCost (H ⊔ Trees.unite support) (R.avg f) ≤ 16200*scale d^2*w*R.energy f := by
  refine expense support big wp (day_count big) ?_ others hf
  intro g hg
  have p := mul_le_mul_of_nonneg_right (sl.narrow big tp wp).2 (R.energy_nonneg g)
  linarith only [p,first g hg]

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaExpense

/- Lax983985Proofs.VistaProfile -/
section PartVistaProfile

/- # Exact degree profiles and gluing at a common set of endpoints -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

/-- Exact degrees on a support, including isolated vertices outside
the support. Cycles are excluded later by reachability. -/
structure Profile (Γ G : SimpleGraph V) (S T : Finset V) : Prop where
  sub : G ≤ Γ
  roots : T ⊆ S
  degree : ∀ x, (G.neighborSet x).ncard = if x ∈ T then 1 else if x ∈ S then 2 else 0

namespace Profile

lemma inside (h : Profile Γ G S T) (e : G.Adj x y) : x ∈ S := by
  by_contra no
  have l := Set.ncard_le_ncard (show ({y}:Set V) ⊆ G.neighborSet x from
    Set.singleton_subset_iff.mpr e)
  rw [Set.ncard_singleton,h.degree,if_neg (mt (@h.roots x) no),if_neg no] at l
  omega

lemma both (h : Profile Γ G S T) (e : G.Adj x y) : x ∈ S ∧ y ∈ S :=
  ⟨h.inside e,h.inside e.symm⟩

lemma glue (h : Profile Γ G S (P ∪ T)) (k : Profile Γ H U T)
    (ov : S ∩ U ⊆ T) (sep : Disjoint P T)
    (diff : ∀ a b, G.Adj a b → H.Adj a b → False) : Profile Γ (G ⊔ H) (S ∪ U) P := by
  refine ⟨sup_le h.sub k.sub,subset_union_left.trans (h.roots.trans subset_union_left),?_⟩
  intro x
  rw [degree_sup diff,h.degree,k.degree]
  by_cases m : x ∈ T
  · simp [m,disjoint_right.mp sep m,k.roots m]
  have no (l : x ∈ S) : x ∉ U := fun r => m (ov (mem_inter.mpr ⟨l,r⟩))
  by_cases n : x ∈ P
  · have l := h.roots (mem_union_left _ n)
    simp [m,n,no l]
  by_cases l : x ∈ S
  · simp [l,n,m,no l]
  simp [l,n,m]

end Profile

end Mesh

end Lax983985Proofs.Ten.Layers
end

end PartVistaProfile

/- Lax983985Proofs.VistaChainPiece -/
section PartVistaChainPiece

/- # Two matching graphs joined through one intermediate layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

open Chains
variable (l : Chains.Across Γ G S U) (r : Chains.Across Γ H U T)

include l r

lemma joined (dis : Disjoint S T) : Profile Γ (G ⊔ H) ((S ∪ T) ∪ U) (S ∪ T) := by
  refine ⟨sup_le l.sub r.sub,subset_union_left,?_⟩
  intro z
  have diff (x y) (e : G.Adj x y) (f : H.Adj x y) : False := by
    rcases l.cross e with a|a <;> rcases r.cross f with b|b
    · exact disjoint_left.mp l.dis a.1 b.1
    · exact disjoint_left.mp dis a.1 b.1
    · exact disjoint_left.mp dis a.2 b.2
    exact disjoint_left.mp l.dis a.2 b.2
  rw [degree_sup diff,l.exact_degree,r.exact_degree]
  by_cases a : z ∈ S
  · simp [a,disjoint_left.mp dis a,disjoint_left.mp l.dis a]
  by_cases b : z ∈ T
  · simp [a,b,disjoint_right.mp r.dis b]
  by_cases c : z ∈ U <;> simp [a,b,c]

omit [Fintype V] in
lemma advance (a : x ∈ S ∪ U) : ∃ y ∈ T, (G ⊔ H).Reachable x y := by
  have bridge (u) (m : u ∈ U) : ∃ y ∈ T, H.Adj u y := by
    obtain ⟨y,h,eq⟩ := r.next m
    exact ⟨y,h,show y ∈ H.neighborSet u by rw [eq]; simp⟩
  rcases mem_union.mp a with k|k
  · obtain ⟨u,m,eq⟩ := l.next k
    have e : G.Adj x u := show u ∈ G.neighborSet x by rw [eq]; simp
    obtain ⟨y,h,f⟩ := bridge u m
    exact ⟨y,h,(e.reachable.mono le_sup_left).trans (f.reachable.mono le_sup_right)⟩
  obtain ⟨y,h,f⟩ := bridge x k
  exact ⟨y,h,f.reachable.mono le_sup_right⟩

end Mesh

end Lax983985Proofs.Ten.Layers
end

end PartVistaChainPiece

/- Lax983985Proofs.VistaStrip -/
section PartVistaStrip

/- # Paired unions indexed by the same set of ordinary classes -/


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
namespace Access
variable {i : Fin q}

def strip (p : Plan R orig q (ambient d)) (j : Fin q) (s : Draw (Positions p.parts))
    (L : Finset (Fin q)) := p.pos j s L ∪ p.neg j s L

lemma strip_iff : x ∈ strip p j s L ↔ ∃ i ∈ L, p.addr.assigned j s x = some (p.addr.tag x,i) := by
  by_cases h : x ∈ p.A <;>
    simp [strip,Plan.pos,Plan.neg,Address.bundle_iff,Address.cls_iff,h]

lemma strip_all : strip p j s univ = p.addr.chosen j s := by
  ext z
  simp [strip_iff,Address.chosen_iff]

lemma strip_sub : strip p j s L ⊆ p.addr.chosen j s := by
  intro x h
  obtain ⟨i,_,e⟩ := strip_iff.mp h
  exact (p.addr.chosen_iff j s).mpr ⟨i,e⟩

lemma strip_disjoint (a : Disjoint L M) : Disjoint (strip p j s L) (strip p j s M) := by
  refine disjoint_left.mpr fun x l r => ?_
  obtain ⟨i,hi,e⟩ := strip_iff.mp l
  obtain ⟨k,hk,f⟩ := strip_iff.mp r
  have eq : i = k := congrArg Prod.snd (Option.some.inj (e.symm.trans f))
  exact disjoint_left.mp a (eq ▸ hi) hk

lemma strip_union : strip p j s (L ∪ M) = strip p j s L ∪ strip p j s M := by
  unfold strip
  rw [Plan.pos_union,Plan.neg_union]
  ac_rfl

lemma strip_biUnion {I : Type} (A : Finset I) (f : I → Finset (Fin q)) :
    strip p j s (A.biUnion f) = A.biUnion (fun i => strip p j s (f i)) := by
  ext z
  simp only [strip_iff,mem_biUnion]
  constructor
  · rintro ⟨i,⟨k,m,h⟩,e⟩; exact ⟨k,m,i,h,e⟩
  rintro ⟨k,m,i,h,e⟩; exact ⟨i,⟨k,m,h⟩,e⟩

lemma strip_one : strip p j s {i} = p.addr.cls j s p.A i ∪ p.addr.cls j s p.Aᶜ i := by
  simp [strip,Plan.pos,Plan.neg,Address.bundle]

include pkg cnt in
lemma strip_band (ne : L.Nonempty) (out : j ∉ L) :
    Band p j s (strip p j s L) (L.card*p.unitWidth) := by
  have len := pkg.len cnt
  obtain ⟨l,r⟩ := p.numbers (L := L) (M := L) j s len
  rw [seats_eq,if_neg out,add_zero] at l r
  refine ⟨L,L,?_,l.trans r.symm,rfl,?_⟩
  · rw [← card_pos,l]
    exact Nat.mul_pos (card_pos.mpr ne) (len.roles.trans_le (len.role_square p.table.left.size))
  rw [l,Nat.cast_mul,Plan.unitWidth,mul_div_assoc]

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaStrip

/- Lax983985Proofs.VistaRoster -/
section PartVistaRoster

/- # Disjoint finite allocations with a prescribed number of class pairs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Unified Lax983985Proofs.Ten.Returns
namespace Access
variable {I : Type} {q d : ℕ} {j : Fin q} {m : I → ℕ} {u v : I}

/-- Supply a prescribed number of pairs to each label, leaving the
exceptional class pair out of the allocation. -/
structure Roster (j : Fin q) (m : I → ℕ) where
  atLabel : I → Finset (Fin q)
  size : ∀ i, (atLabel i).card = m i
  separate : ∀ i k, i ≠ k → Disjoint (atLabel i) (atLabel k)
  omitLast : ∀ i, j ∉ atLabel i

theorem roster [Fintype I] (j : Fin q) (m : I → ℕ) (room : ∑ i, m i < q) :
    Nonempty (Roster j m) := by
  let F := univ.erase j
  have size : Fintype.card (Σ i, Fin (m i)) ≤ Fintype.card ↥F := by
    simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe,F,
      card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let pick := fun i (x : Fin (m i)) => (e ⟨i,x⟩).val
  have inj (i k) (x : Fin (m i)) (y : Fin (m k)) (h : pick i x = pick k y) :
      (⟨i,x⟩ : Σ i, Fin (m i)) = ⟨k,y⟩ := e.injective (Subtype.ext h)
  refine ⟨⟨fun i => univ.image (pick i),?_,?_,?_⟩⟩
  · intro i
    have one : Function.Injective (pick i) := by
      intro x y h
      exact eq_of_heq (Sigma.mk.inj (inj _ _ _ _ h)).2
    rw [card_image_of_injective _ one,card_univ,Fintype.card_fin]
  · intro i k ne
    refine disjoint_left.mpr fun t a b => ?_
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    obtain ⟨y,_,h⟩ := mem_image.mp b
    exact ne (congrArg Sigma.fst (inj _ _ _ _ h.symm))
  intro i a
  obtain ⟨x,_,h⟩ := mem_image.mp a
  exact (mem_erase.mp (e ⟨i,x⟩).property).1 h

namespace Roster

variable (D : Roster j m)

def gather (K : Finset I) := K.biUnion D.atLabel

lemma gathered (K : Finset I) : (D.gather K).card = ∑ i ∈ K, m i := by
  rw [gather,card_biUnion (fun i _ k _ ne => D.separate i k ne)]
  simp only [D.size]

lemma ordinary (K : Finset I) : j ∉ D.gather K := by
  intro h
  obtain ⟨i,_,a⟩ := mem_biUnion.mp h
  exact D.omitLast _ a

end Roster

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaRoster

/- Lax983985Proofs.VistaQuota -/
section PartVistaQuota

/- # Counting the class pairs used by all access bands -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Unified Lax983985Proofs.Ten.Returns
namespace Access
variable {q d : ℕ} {j : Fin q} {N : ℕ} {D z ρ : ℝ}

set_option exponentiation.threshold 13000

abbrev Tint := Bool × Bool

/-- Two pool classes, four switch quarters, and the two bands used
on each day of the routing construction. -/
abbrev Field (d : ℕ) := Bool ⊕ Tint ⊕ (Days d × Bool)

def number (d : ℕ) : Field d → ℕ
  | .inl _ => 1
  | .inr (.inl _) => sizeD d ^ 1200
  | .inr (.inr (_,false)) => 4 * sizeD d ^ 1200
  | .inr (.inr (_,true)) => sizeD d ^ 9000

lemma field_count (big : 81 ≤ scale d) : Fintype.card (Field d) ≤ 86 * sizeD d := by
  have b : 1 ≤ scale d := by linarith
  have r := day_count b
  unfold scale at b r
  have n : 1 ≤ sizeD d := by exact_mod_cast b
  have c : Fintype.card (Days d) ≤ 40 * sizeD d := by exact_mod_cast r
  simp only [Field,Tint,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  omega

lemma four_le (h : 81 ≤ N) : 4 * N ^ 1200 ≤ N ^ 9000 := by
  calc
    _ ≤ N * N ^ 1200 := Nat.mul_le_mul_right _ (by omega)
    _ = N ^ 1201 := (pow_succ' N 1200).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (show 1201 ≤ 9000 by decide)

lemma quota (big : 81 ≤ scale d) (i : Field d) :
    0 < number d i ∧ number d i ≤ sizeD d ^ 9000 := by
  unfold scale at big
  have n : 81 ≤ sizeD d := by exact_mod_cast big
  have p : 0 < sizeD d := by omega
  rcases i with _ | (_ | ⟨_, _ | _⟩)
  · exact ⟨Nat.zero_lt_one, show 0 < sizeD d ^ 9000 from pow_pos p _⟩
  · exact ⟨pow_pos p _,Nat.pow_le_pow_right p (show 1200 ≤ 9000 by decide)⟩
  · exact ⟨Nat.mul_pos (by decide) (pow_pos p _),four_le n⟩
  exact ⟨pow_pos p _,le_rfl⟩

lemma usage (big : 81 ≤ scale d) :
    ∑ i, number d i ≤ 86 * sizeD d * sizeD d ^ 9000 := by
  have a := sum_le_sum (s := univ) fun i _ => (quota big i).2
  rw [sum_const,card_univ,smul_eq_mul] at a
  exact a.trans (Nat.mul_le_mul_right _ (field_count big))

lemma spare (big : 81 ≤ N) : 86 * N * N ^ 9000 < N ^ 12000 := by
  have p : 0 < N := by omega
  have lt : 86 < N ^ 2 := by nlinarith
  calc
    _ < N ^ 2 * N * N ^ 9000 :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right lt p) (pow_pos p _)
    _ = N ^ 9003 := by rw [← pow_succ,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right p (show 9003 ≤ 12000 by decide)

lemma allocate (j : Fin q) (cnt : q = qCount (scale d)) (big : 81 ≤ scale d) :
    Nonempty (Roster j (number d)) := by
  apply roster
  refine lt_of_le_of_lt (usage big) ?_
  unfold scale at big cnt
  have b : 81 ≤ sizeD d := by exact_mod_cast big
  rw [cnt,qCount,← Nat.cast_pow,Nat.ceil_natCast]
  exact spare b

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaQuota

/- Lax983985Proofs.VistaRowPlan -/
section PartVistaRowPlan

/- # Counting the slots in the sequence of ordinary links -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Unified Lax983985Proofs.Ten.Returns
open Access
namespace Layout
variable {I : Type} {d q h N k n u m : ℕ} {j : Fin q}

set_option exponentiation.threshold 13000

/-- One row per cycle layer. The two boundary layers and the two
halves of the cycle layer are kept separate in every row. -/
def count (d : ℕ) := sizeD d ^ 1200
abbrev Row (d : ℕ) := Fin (count d + 1)
abbrev Slot (d : ℕ) := (Row d × (Bool ⊕ Bool ⊕ Bool)) ⊕ Option (Row d)

def boundary (i : Row d) (b : Bool) : Slot d := .inl (i,.inl b)
def ringHalf (i : Row d) (b : Bool) : Slot d := .inl (i,.inr (.inl b))
def matching (i : Row d) (b : Bool) : Slot d := .inl (i,.inr (.inr b))
def middle (i : Option (Row d)) : Slot d := .inr i

def factor (d : ℕ) : Slot d → ℕ
  | .inl (_,.inl _) => 1
  | .inl (_,.inr (.inl _)) => sizeD d
  | .inl (_,.inr (.inr _)) => count d
  | .inr _ => count d

/-- The number of ordinary pairs one unit of boundary width costs. -/
def total (d : ℕ) := ∑ i, factor d i
def accessSize (d : ℕ) := ∑ i, Access.number d i
def units (d q : ℕ) := (q - accessSize d - 1) / total d
def take (d q : ℕ) (i : Slot d) := factor d i * units d q

lemma card_slots (d : ℕ) : Fintype.card (Slot d) = 7 * count d + 8 := by
  simp only [Slot,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fin,Fintype.card_bool]
  omega

lemma factor_range (big : 81 ≤ sizeD d) (i : Slot d) :
    0 < factor d i ∧ factor d i ≤ count d := by
  have p : 0 < sizeD d := by omega
  have a : 0 < count d := pow_pos p _
  rcases i with ⟨_,_ | (_|_)⟩ | _
  · exact ⟨Nat.zero_lt_one,a⟩
  · exact ⟨p,le_self_pow₀ p (show (1200:ℕ) ≠ 0 by decide)⟩
  · exact ⟨a,le_rfl⟩
  exact ⟨a,le_rfl⟩

lemma total_range (big : 81 ≤ sizeD d) :
    0 < total d ∧ total d ≤ 15 * sizeD d ^ 2400 := by
  have p : 0 < sizeD d := by omega
  have c : 0 < count d := pow_pos p _
  constructor
  · exact sum_pos (fun i _ => (factor_range big i).1) univ_nonempty
  have a := sum_le_sum (s := univ) fun i _ => (factor_range big i).2
  rw [sum_const,card_univ,smul_eq_mul,card_slots] at a
  refine a.trans ((Nat.mul_le_mul_right (count d) (show 7*count d+8 ≤ 15*count d by omega)).trans ?_)
  rw [mul_assoc,count,← pow_add]

lemma taken : ∑ i, take d q i = total d * units d q := by
  rw [total,sum_mul]; rfl

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaRowPlan

/- Lax983985Proofs.VistaArithmetic -/
section PartVistaArithmetic

/- # How many whole units of boundary width fit after reserving access -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Unified Lax983985Proofs.Ten.Returns
open Access
namespace Layout
variable {I : Type} {d q h N k n u m : ℕ} {j : Fin q}

set_option exponentiation.threshold 13000

lemma compared (big : 81 ≤ N) :
    5 * (86 * N * N ^ 9000 + 15 * N ^ 2400 + 1) ≤ N ^ 12000 ∧
    86 * N * N ^ 9000 + 15 * N ^ 2400 + 2 ≤ 103 * N ^ 9001 := by
  have p : 0 < N := by omega
  have e : 86 * N * N ^ 9000 = 86 * N ^ 9001 := by rw [mul_assoc,← pow_succ']
  rw [e]
  have le : N^2400 ≤ N^9001 := Nat.pow_le_pow_right p (by decide)
  have lo : 0 < N^9001 := pow_pos p _
  have cap : 515 ≤ N^2999 := by
    have c : 515 ≤ N^2 := by nlinarith
    exact c.trans (Nat.pow_le_pow_right p (by decide))
  have room : 515*N^9001 ≤ N^12000 := by
    refine (Nat.mul_le_mul_right (N^9001) cap).trans ?_
    rw [← pow_add]
  constructor <;> omega

lemma quotient (uq : 5 * (u + m + 1) ≤ q) (pos : 0 < m) :
    4 * q ≤ 5 * (m * ((q-u-1)/m)) ∧
    q - m * ((q-u-1)/m) ≤ u + m + 1 := by
  have eq := Nat.mod_add_div (q-u-1) m
  have lt := Nat.mod_lt (q-u-1) pos
  omega

lemma budget (big : 81 ≤ scale d) (cnt : q = qCount (scale d)) :
    0 < units d q ∧ 4 * q ≤ sizeD d ^ 2401 * units d q ∧
    q - total d * units d q + 1 ≤ 103 * sizeD d ^ 9001 ∧
    total d * units d q ≤ q - accessSize d - 1 := by
  have reserve : accessSize d ≤ 86 * sizeD d * sizeD d^9000 := usage big
  unfold scale at big cnt
  have b : 81 ≤ sizeD d := by exact_mod_cast big
  rw [qCount,← Nat.cast_pow,Nat.ceil_natCast] at cnt
  have qp : 0 < q := cnt.symm ▸ pow_pos (by omega : 0 < sizeD d) _
  obtain ⟨pos,cap⟩ := total_range b
  obtain ⟨small,less⟩ := compared b
  have h : 5 * (accessSize d + total d + 1) ≤ q := by omega
  obtain ⟨a,c⟩ := quotient h pos
  change 4 * q ≤ 5 * (total d * units d q) at a
  have up : 5 * total d ≤ sizeD d ^ 2401 := by
    have w := Nat.mul_le_mul_right (sizeD d ^ 2400) (show 75 ≤ sizeD d by omega)
    rw [← pow_succ',show 2400 + 1 = (2401 : ℕ) from rfl] at w
    omega
  rw [← mul_assoc] at a
  have l := a.trans (Nat.mul_le_mul_right _ up)
  have zp : 0 < units d q := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at l
    omega
  refine ⟨zp,l,?_,Nat.mul_div_le _ _⟩
  unfold units
  omega

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaArithmetic

/- Lax983985Proofs.VistaTable -/
section PartVistaTable

/- # Using the reserved packet classes as layers -/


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
namespace Access
variable {i : Fin q}

abbrev TableOfBands (j : Fin q) (d : ℕ) := Roster j (number d)

namespace TableOfBands
variable (D : TableOfBands j d) (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts))

def block (u : Field d) := strip p j s (D.atLabel u)
def half (b : Bool) := block D p s (.inl b)
def pool := univ.biUnion (half D p s)
def patch (c : Tint) := block D p s (.inr (.inl c))
def switches := univ.biUnion (patch D p s)
def aux (i : Days d) := block D p s (.inr (.inr (i,false)))
def receive (i : Days d) := block D p s (.inr (.inr (i,true)))
def reserve := strip p j s (D.gather univ)

variable {p s}
variable {u v : Field d}

lemma unique_block (l : x ∈ block D p s u) (r : x ∈ block D p s v) : u = v := by
  by_contra ne
  exact disjoint_left.mp (strip_disjoint (D.separate _ _ ne)) l r

lemma subset (u : Field d) : block D p s u ⊆ reserve D p s := by
  rw [reserve,Roster.gather,strip_biUnion]
  exact subset_biUnion_of_mem _ (mem_univ u)

lemma selected : reserve D p s ⊆ p.addr.chosen j s := strip_sub

lemma singleton (b : Bool) : ∃ i, D.atLabel (.inl b) = {i} :=
  card_eq_one.mp (D.size _)

def idx (b : Bool) := (singleton D b).choose

lemma half_eq (b : Bool) : half D p s b =
    p.addr.cls j s p.A (idx D b) ∪ p.addr.cls j s p.Aᶜ (idx D b) := by
  rw [half,block,(singleton D b).choose_spec,strip_one,idx]

lemma pool_of_half {b} (m : x ∈ half D p s b) : x ∈ pool D p s :=
  mem_biUnion.mpr ⟨b,mem_univ _,m⟩

lemma block_pool (m : x ∈ pool D p s) : ∃ b, x ∈ block D p s (.inl b) := by
  obtain ⟨b,_,a⟩ := mem_biUnion.mp m
  exact ⟨b,a⟩

lemma block_switch (m : x ∈ switches D p s) : ∃ c, x ∈ block D p s (.inr (.inl c)) := by
  obtain ⟨c,_,a⟩ := mem_biUnion.mp m
  exact ⟨c,a⟩

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaTable

/- Lax983985Proofs.VistaDesign -/
section PartVistaDesign

/- # Allocating all rows from outside the reserve -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Unified Lax983985Proofs.Ten.Returns
open Access
namespace Layout
variable {I : Type} {d q h N k n u m : ℕ} {j : Fin q}

theorem inside [Fintype I] (j : Fin q) (F : Finset (Fin q)) (m : I → ℕ)
    (room : ∑ i, m i ≤ (F.erase j).card) :
    ∃ L : Roster j m, L.gather univ ⊆ F := by
  have size : Fintype.card (Σ i, Fin (m i)) ≤ Fintype.card ↥(F.erase j) := by
    simpa only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe] using room
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let pick := fun i (x : Fin (m i)) => (e ⟨i,x⟩).val
  have inj (i k) (x : Fin (m i)) (y : Fin (m k)) (h : pick i x = pick k y) :
      (⟨i,x⟩ : Σ i, Fin (m i)) = ⟨k,y⟩ := e.injective (Subtype.ext h)
  refine ⟨⟨fun i => univ.image (pick i),?_,?_,?_⟩,?_⟩
  · intro i
    have one : Function.Injective (pick i) := by
      intro x y h
      exact eq_of_heq (Sigma.mk.inj (inj _ _ _ _ h)).2
    rw [card_image_of_injective _ one,card_univ,Fintype.card_fin]
  · intro i k ne
    refine disjoint_left.mpr fun t a b => ?_
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    obtain ⟨y,_,h⟩ := mem_image.mp b
    exact ne (congrArg Sigma.fst (inj _ _ _ _ h.symm))
  · intro i a
    obtain ⟨x,_,h⟩ := mem_image.mp a
    exact (mem_erase.mp (e ⟨i,x⟩).property).1 h
  intro t ht
  obtain ⟨i,_,m⟩ := mem_biUnion.mp ht
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  exact (mem_erase.mp (e ⟨i,x⟩).property).2

/-- All rows are outside the reserve. The unused classes, including
the exceptional one, will all go into the variable demand. -/
structure Design (D : TableOfBands j d) where
  labels : Roster j (take d q)
  outside : labels.gather univ ⊆ (D.gather univ)ᶜ

theorem design (D : TableOfBands j d) (big : 81 ≤ scale d) (cnt : q = qCount (scale d)) :
    Nonempty (Design D) := by
  have room := (budget big cnt).2.2.2
  have jmem : j ∈ (D.gather univ)ᶜ := mem_compl.mpr (D.ordinary _)
  have cap : ∑ i, take d q i ≤ ((D.gather univ)ᶜ.erase j).card := by
    rw [taken,card_erase_of_mem jmem,card_compl,D.gathered,Fintype.card_fin]
    exact room
  obtain ⟨E,h⟩ := inside j _ _ cap
  exact ⟨⟨E,h⟩⟩

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaDesign

/- Lax983985Proofs.VistaUnitBound -/
section PartVistaUnitBound

/- # A lower bound on a whole class and the ordinary boundary width -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout

lemma unit_lower {b q m : ℕ} (pos : 0 < b*q) (cap : b ≤ 2) (size : b*q ≤ m/(b*q)) :
    m ≤ (4*q)*(m/(b*q)) := by
  have hp := pos.trans_le size
  have p : 1 ≤ m/(b*q) := hp
  have a : b*q ≤ b*q*(m/(b*q)) := Nat.le_mul_of_pos_right _ p
  have c : b*q*(m/(b*q)) ≤ (2*q)*(m/(b*q)) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cap)
  have r := Nat.mod_lt m pos
  have t := Nat.mod_add_div m (b*q)
  rw [mul_assoc 2] at c
  rw [mul_assoc 4]
  omega

include pkg cnt in
lemma lower : 1 ≤ 4 * (q:ℝ) * p.unitWidth := by
  have len := pkg.len cnt
  have np := len.kp.trans_le p.table.left.size
  have card : 0 < (p.A.card:ℝ) := by exact_mod_cast np
  have b := unit_lower len.roles p.cap (len.role_square p.table.left.size)
  rw [Plan.unitWidth,← mul_div_assoc,le_div_iff₀ card,one_mul]
  exact_mod_cast b

def width (p : Plan R orig q (ambient d)) := units d q * p.unitWidth

include pkg cnt in
lemma width_lower : 1 ≤ scale d ^ 2401 * width p := by
  have a := (budget pkg.2.2.2.1.big cnt).2.1
  have b : 4 * (q:ℝ) ≤ scale d ^ 2401 * (units d q:ℝ) := by
    unfold scale; exact_mod_cast a
  rw [width,← mul_assoc]
  exact (lower pkg cnt).trans (mul_le_mul_of_nonneg_right b (pkg.unit_pos cnt).le)

include pkg cnt in
lemma positive : 0 < width p :=
  mul_pos (by exact_mod_cast (budget pkg.2.2.2.1.big cnt).1) (pkg.unit_pos cnt)

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaUnitBound

/- Lax983985Proofs.VistaAllocated -/
section PartVistaAllocated

/- # Separating the access paths from all exit paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Unified Lax983985Proofs.Orientation
open Branches Branches.Groups
namespace Access
variable {V : Type} [Fintype V] {Γ H G K L J : SimpleGraph V}
  {R : Weight V} {σ : V → ℝ} {T S Y B : Finset V} {t w D : ℝ} {d N : ℕ}
open Trees
variable {C : Type} {color : V → C} {a : ℕ}
   {Y₀ B₀ : Days d → Finset V}
   {G₀ K₀ L₀ : Days d → SimpleGraph V}

def zone (Y B : Days d → Finset V) (i : Days d) := Y i ∪ B i

structure Allocated (T S : Finset V) (Y B : Days d → Finset V) : Prop where
  sep : ∀ i, Disjoint (T ∪ S) (Y i)
  apart : ∀ i, Disjoint (T ∪ S ∪ Y i) (B i)
  nonempty : ∀ i, (Y i).Nonempty
  different : ∀ i j, i ≠ j → Disjoint (zone Y B i) (zone Y B j)

omit [Fintype V] in
lemma Allocated.clear (e : Allocated T S Y₀ B₀) (i : Days d) :
    Disjoint (T ∪ S) (zone Y₀ B₀ i) := by
  refine Finset.disjoint_left.mpr fun x a b => ?_
  rcases mem_union.mp b with l|r
  · exact disjoint_left.mp (e.sep i) a l
  exact disjoint_left.mp (e.apart i) (mem_union_left _ a) r

omit [Fintype V] in
lemma Allocated.side (e : Allocated T S Y₀ B₀) (i : Days d) :
    Disjoint (S ∪ Y₀ i) (B₀ i) := (e.apart i).mono_left (union_subset_union subset_union_right
      (Subset.refl _))

def betweenBands (Y B : Days d → Finset V) (i : Jobs (sizeD d)) := zone Y B (some i)

def occupied (Y B : Days d → Finset V) := zones (betweenBands Y B)

omit [Fintype V] in
lemma Allocated.avoid (e : Allocated T S Y₀ B₀) : Disjoint (T ∪ S) (occupied Y₀ B₀) := by
  refine Finset.disjoint_left.mpr fun _ a b => ?_
  obtain ⟨i,h⟩ := in_zones (betweenBands Y₀ B₀) b
  exact disjoint_left.mp (e.clear _) a h

omit [Fintype V] in
lemma Allocated.first (e : Allocated T S Y₀ B₀) : Disjoint (B₀ none) (occupied Y₀ B₀) := by
  refine Finset.disjoint_left.mpr fun _ a b => ?_
  obtain ⟨i,h⟩ := in_zones (betweenBands Y₀ B₀) b
  exact disjoint_left.mp (e.different none (some i) (by simp)) (mem_union_right _ a) h

structure Arena (Γ G : SimpleGraph V) (R : Weight V) (w : ℝ) (P : Pool J H T S a color)
    (Y B : Days d → Finset V) : Prop where
  sub : G ≤ Γ
  switches : H ≤ G
  cost : ∀ f, Binary f → edgeCost G (R.avg f) ≤ 16200*scale d^2*w*R.energy f
  first : ∀ (I : Type) [Fintype I] (roots : I → ↥T), Function.Injective (P.part ∘ roots) →
    DisjointRoutes G (B none) (fun i => (roots i).val) (P.terminal ∘ roots)
  flexible : ∀ i, Flexible G S (betweenBands Y B i) (sizeD d)

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaAllocated

/- Lax983985Proofs.VistaClear -/
section PartVistaClear

/- # The switch bands and the routing bands are disjoint -/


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
namespace Access
variable {i : Fin q}
namespace TableOfBands
variable (D : TableOfBands j d)

lemma different_blocks {u v : Field d} (h : u ≠ v) :
    Disjoint (block D p s u) (block D p s v) :=
  disjoint_left.mpr fun _ l r => h (D.unique_block l r)

lemma halves : Disjoint (half D p s false) (half D p s true) :=
  D.different_blocks (by simp)

lemma pool_switch : Disjoint (pool D p s) (switches D p s) := by
  refine disjoint_left.mpr fun x a b => ?_
  obtain ⟨c,l⟩ := D.block_pool a
  obtain ⟨i,r⟩ := D.block_switch b
  cases D.unique_block l r

lemma unused (i : Days d) (b : Bool) :
    Disjoint (pool D p s ∪ switches D p s) (block D p s (.inr (.inr (i,b)))) := by
  refine disjoint_left.mpr fun x a r => ?_
  rcases mem_union.mp a with h|h
  · obtain ⟨c,l⟩ := D.block_pool h
    cases D.unique_block l r
  obtain ⟨c,l⟩ := D.block_switch h
  cases D.unique_block l r

lemma several {i k : Days d} (ne : i ≠ k) :
    Disjoint (zone (aux D p s) (receive D p s) i) (zone (aux D p s) (receive D p s) k) := by
  unfold zone aux receive
  simp only [disjoint_union_left,disjoint_union_right]
  exact ⟨⟨D.different_blocks (by simp [ne]),D.different_blocks (by simp)⟩,
    ⟨D.different_blocks (by simp),D.different_blocks (by simp [ne])⟩⟩

lemma reserve_covers : pool D p s ∪ switches D p s ⊆ reserve D p s := by
  intro x h
  rcases mem_union.mp h with m|m
  · obtain ⟨b,l⟩ := D.block_pool m
    exact D.subset _ l
  obtain ⟨c,l⟩ := D.block_switch m
  exact D.subset _ l

lemma zone_sub (k : Days d) :
    zone (aux D p s) (receive D p s) k ⊆ reserve D p s :=
  union_subset (D.subset _) (D.subset _)

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaClear

/- Lax983985Proofs.VistaUniformBands -/
section PartVistaUniformBands

/- # Combining equally many class pairs across distinct labels -/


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
namespace Access
variable {i : Fin q}

variable {I L' : Type} {m : I → ℕ} {z : ℕ}

include pkg cnt in
lemma uniform_bands [Fintype L'] (D : Roster j m)
    (good : ∀ u, 0 < m u) (f : L' → I) [Nonempty L'] (one : Function.Injective f)
    (sizes : ∀ i, m (f i) = z) :
    Band p j s (univ.biUnion (fun i => strip p j s (D.atLabel (f i))))
      ((Fintype.card L':ℝ) * z * p.unitWidth) := by
  let K := univ.image f
  have sz : (D.gather K).card = Fintype.card L' * z := by
    rw [D.gathered,sum_image one.injOn]
    simp [sizes]
  have zp : 0 < z := by
    obtain ⟨i⟩ := ‹Nonempty L'›
    rw [← sizes i]
    exact good _
  have ne : (D.gather K).Nonempty := card_pos.mp (by rw [sz]; exact Nat.mul_pos Fintype.card_pos zp)
  have band := strip_band pkg cnt ne (D.ordinary K)
  rw [sz,Nat.cast_mul,Roster.gather,strip_biUnion] at band
  have eq : K.biUnion (fun i => strip p j s (D.atLabel i)) =
      univ.biUnion (fun i => strip p j s (D.atLabel (f i))) := by
    ext x
    simp [K,mem_biUnion]
  rwa [eq] at band

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaUniformBands

/- Lax983985Proofs.VistaSizes -/
section PartVistaSizes

/- # Exact widths of the reserve bands -/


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
namespace Access
variable {i : Fin q}
namespace TableOfBands
variable (D : TableOfBands j d)

include pkg cnt

lemma width (u : Field d) : Band p j s (block D p s u) ((number d u:ℝ)*p.unitWidth) := by
  have pos := (quota pkg.2.2.2.1.big u).1
  have ne : (D.atLabel u).Nonempty := card_pos.mp (by rw [D.size]; exact pos)
  simpa only [block,D.size] using strip_band pkg cnt ne (D.omitLast u)

lemma pool_width : Band p j s (pool D p s) (2*p.unitWidth) := by
  have b := uniform_bands pkg cnt D (fun i => (quota pkg.2.2.2.1.big i).1)
    (fun i : Bool => Sum.inl i) Sum.inl_injective (z := 1) (fun _ => rfl)
  simp only [Fintype.card_bool,Nat.cast_ofNat,Nat.cast_one,mul_one] at b
  exact b

lemma switch_width : Band p j s (switches D p s) (4*scale d^1200*p.unitWidth) := by
  have b := uniform_bands pkg cnt D (fun i => (quota pkg.2.2.2.1.big i).1)
    (fun i : Tint => Sum.inr (Sum.inl i))
      (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) (z := sizeD d ^ 1200) (fun _ => rfl)
  have eq : Fintype.card Tint = 4 := by simp [Tint]
  simp only [eq,Nat.cast_ofNat,Nat.cast_pow] at b
  exact b

lemma patch_width (c : Tint) :
    Band p j s (patch D p s c) (scale d^1200*p.unitWidth) := by
  simpa only [patch,number,scale,Nat.cast_pow] using width pkg cnt D (.inr (.inl c))

lemma aux_width (i : Days d) :
    Band p j s (aux D p s i) (4*scale d^1200*p.unitWidth) := by
  simpa only [aux,number,scale,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
    width pkg cnt D (.inr (.inr (i,false)))

lemma receive_width (i : Days d) :
    Band p j s (receive D p s i) (scale d^9000*p.unitWidth) := by
  simpa only [receive,number,scale,Nat.cast_pow] using width pkg cnt D (.inr (.inr (i,true)))

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaSizes

/- Lax983985Proofs.VistaWidths -/
section PartVistaWidths

/- # Width comparisons for the access layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Unified Lax983985Proofs.Ten.Returns
namespace Access
variable {q d : ℕ} {j : Fin q} {N : ℕ} {D z ρ : ℝ}

open Insertion

lemma switch_widths (big : 81 ≤ D) (zn : 0 ≤ z) (room : 1 ≤ ρ * D) :
    2*z ≤ ρ*(4*D^1200*z) ∧ 2*z ≤ 4*D^1200*z ∧
    Slim D (4*D^1200*z) (D^9000*z) := by
  have lo : 1 ≤ D := by linarith
  have dp : 0 < D := by linarith
  have rp : 0 ≤ ρ := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h dp
    linarith
  have a : D ≤ D^1200 := le_self_pow₀ lo (by decide)
  have b := room.trans (mul_le_mul_of_nonneg_left a rp)
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right b zn,zn]
  · linarith only [mul_le_mul_of_nonneg_right (lo.trans a) zn,zn]
  have rn : 0 ≤ ratio := by unfold ratio accuracy; norm_num
  have lower : 12 ≤ ratio*D^6720 := by
    have pow : (81:ℝ)^10 ≤ D^6720 :=
      (pow_le_pow_left₀ (by norm_num) big 10).trans
        (pow_le_pow_right₀ lo (show 10 ≤ 6720 by decide))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left pow rn)
    unfold ratio accuracy
    norm_num
  unfold Slim
  calc
    _ = 12 * (D^2280*z) := by rw [show D^2280 = D^1080*D^1200 from pow_add D 1080 1200]; ring
    _ ≤ (ratio*D^6720) * (D^2280*z) := mul_le_mul_of_nonneg_right lower
      (mul_nonneg (pow_nonneg dp.le 2280) zn)
    _ = _ := by rw [show D^9000 = D^6720*D^2280 from pow_add D 6720 2280]; ring

lemma quarter (z D : ℝ) : (1/4)*(4*D^1200*z) = D^1200*z := by ring

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaWidths

/- Lax983985Proofs.VistaPaint -/
section PartVistaPaint

/- # The four equal switch quarters remember shore and pool half -/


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
namespace Access
variable {i : Fin q}
namespace TableOfBands
variable (D : TableOfBands j d)

open Trees

def paint (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) (x : V) : Tint :=
  if h : ∃ c, x ∈ D.patch p s c then h.choose
    else (decide (x ∈ D.half p s true),decide (x ∈ p.A))

lemma on_patch {c} (m : x ∈ D.patch p s c) : D.paint p s x = c := by
  have h : ∃ i, x ∈ D.patch p s i := ⟨c,m⟩
  rw [paint,dif_pos h]
  exact Sum.inl.inj (Sum.inr.inj (D.unique_block h.choose_spec m))

lemma painted (c) : piece (D.switches p s) (D.paint p s) c = D.patch p s c := by
  ext x
  simp only [piece,mem_filter]
  constructor
  · intro a
    obtain ⟨m,h⟩ := a
    obtain ⟨b,_,k⟩ := mem_biUnion.mp m
    rw [← h,D.on_patch k]
    exact k
  exact fun h => ⟨mem_biUnion.mpr ⟨c,mem_univ _,h⟩,D.on_patch h⟩

lemma on_half {b} (m : x ∈ D.half p s b) :
    D.paint p s x = (b,decide (x ∈ p.A)) := by
  have no : ¬ ∃ c, x ∈ D.patch p s c := by
    rintro ⟨c,k⟩
    cases D.unique_block m k
  rw [paint,dif_neg no]
  cases b
  · have z := disjoint_left.mp D.halves m
    simp [z]
  simp [m]

include pkg cnt in
lemma division : Division p j s (D.switches p s) (4*scale d^1200*p.unitWidth)
    (1/4) (D.paint p s) := by
  intro c
  rw [D.painted,quarter]
  exact ⟨_,patch_width pkg cnt D c,le_rfl⟩

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaPaint

/- Lax983985Proofs.VistaArena -/
section PartVistaArena

/- # Selecting all access graphs before choosing the roots -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Unified Lax983985Proofs.Orientation
open Branches Branches.Groups
namespace Access
variable {V : Type} [Fintype V] {Γ H G K L J : SimpleGraph V}
  {R : Weight V} {σ : V → ℝ} {T S Y B : Finset V} {t w D : ℝ} {d N : ℕ}
open Trees
variable {C : Type} {color : V → C} {a : ℕ}
   {Y₀ B₀ : Days d → Finset V}
   {G₀ K₀ L₀ : Days d → SimpleGraph V}

theorem arena (P : Pool J H T S a color) (plan : Allocated T S Y₀ B₀)
    (sub : H ≤ Γ) (bill : ∀ f, Binary f → edgeCost H (R.avg f) ≤ 104*scale d^1080*t*R.energy f)
    (big : 1 ≤ scale d) (tp : 0 ≤ t) (wp : 0 ≤ w) (sl : Slim (scale d) t w)
    (fresh : ∀ i, Fresh Γ H (G₀ i) (K₀ i) (L₀ i) R σ T S (Y₀ i) (B₀ i) (scale d) t w) :
    ∃ M, Arena Γ M R w P Y₀ B₀ := by
  let supp (i : Days d) := K₀ i ⊔ L₀ i ⊔ G₀ i
  let M := H ⊔ unite supp
  have inc (i) : supp i ≤ M := fun _ _ e => Or.inr ⟨i,e⟩
  have pos : 1 ≤ sizeD d := by unfold scale at big; exact_mod_cast big
  refine ⟨M,sup_le sub (unite_sub fun i => (fresh i).le),le_sup_left,?_,?_,?_⟩
  · intro f hf
    exact account supp big tp wp sl bill (fun i _ h => (fresh i).total sl big tp wp h) hf
  · intro I fi roots one
    have e := P.access one subset_union_left (fresh none).service (fresh none).pool_cost
    exact e.lift (le_sup_right.trans (inc none)) (Subset.refl _)
  intro i
  exact Branches.flexible (fresh (some i)) pos le_rfl ((plan.sep _).mono_left subset_union_right)
    (plan.side _) (plan.nonempty _) (Subset.refl _) (inc _)

variable {P : Pool J H T S a color}

variable [UseExits] in
theorem Arena.pair (A : Arena Γ G R w P Y₀ B₀) (plan : Allocated T S Y₀ B₀)
    {I : Type} [Fintype I] (sw : I → Switch P.B)
    (sep : ∀ i j x, x ∈ (sw i).site → x ∈ (sw j).site → i = j)
    (non : Nonempty I) (even : Even (Fintype.card I)) (inc : gates sw ⊆ S) :
    Groups.Stage.Complete G (gates sw) (occupied Y₀ B₀) (constantOn sw) := by
  have pos : 1 ≤ sizeD d := Nat.ceil_pos.mpr (exp_pos _)
  refine exit_pairing sw pos sep non even (betweenBands Y₀ B₀) ?_ ?_ ?_
  · exact fun i j no => plan.different _ _ (fun e => no (Option.some.inj e))
  · exact fun i => (plan.clear _).mono_left (inc.trans subset_union_right)
  intro i
  exact ⟨fun Q h => (A.flexible i).pair Q (h.trans inc),
    fun Q h => (A.flexible i).links Q (h.trans inc)⟩

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaArena

/- Lax983985Proofs.VistaStarts -/
section PartVistaStarts

/- # A prescribed pool, followed by an arbitrary collection of fresh band pairs -/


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
open Pairing Lax983985Proofs.Ten.Layers.Access
variable (pkg : Packets J d a p j s W F) (prep : Seven.Prepared G Γ J orig Z R d n)

def Starts (J : SimpleGraph V) (p : Plan R orig q (ambient d)) (j : Fin q)
    (s : Draw (Positions p.parts)) (a : ℕ) (c ρ : ℝ) :=
  ∀ (S T : Finset V) (t v : ℝ) (I : Type) [Fintype I] (color : V → I),
    Band p j s S t → Band p j s T v → Disjoint T S → v ≤ ρ*t → v ≤ t →
    Division p j s S t c color → Fintype.card I ≤ 4 →
    ∃ H : SimpleGraph V, H ≤ Γ ∧
      (∀ f, Binary f → edgeCost H (R.avg f) ≤ 104*scale d^1080*t*R.energy f) ∧
      ∃ P : Pool J H T S a color,
      ∀ (Y B : Finset V) (w : ℝ), Band p j s Y t → Band p j s B w →
        Disjoint (T ∪ S) Y → Disjoint (T ∪ S ∪ Y) B → Slim (scale d) t w →
        ∃ G K L, Fresh Γ H G K L R (signs p.A) T S Y B (scale d) t w ∧
          ∀ (X : Type) [Fintype X] (roots : X → ↥T), Function.Injective (P.part ∘ roots) →
            DisjointRoutes G B (fun i => (roots i).val) (P.terminal ∘ roots)

include pkg prep in
theorem starts (paths : PathsToPacking J p j s a c ρ) (srv : Services p j s) :
    Starts J p j s a c ρ := by
  intro S T t v I fi color sw src dis thin small pieces four
  obtain ⟨H,sub,cost,alt⟩ := paths _ _ sw _ _ src dis thin I color pieces
  obtain ⟨P⟩ := alt.pool dis
  have bill (f) (hf : Binary f) :
      edgeCost H (R.avg f) ≤ 104*scale d^1080*t*R.energy f := by
    have bound : 100+(Fintype.card I:ℝ) ≤ 104 := by
      have e : (Fintype.card I:ℝ) ≤ 4 := by exact_mod_cast four
      linarith only [e]
    exact (cost f hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound (pow_nonneg (scale_pos d).le _))
        (sw.positive pkg).le) (R.energy_nonneg f))
  refine ⟨H,sub,bill,P,?_⟩
  intro Y B w aux recv apart away sl
  obtain ⟨G,K,L,e⟩ := pkg.fresh prep srv src sw small dis bill aux recv apart away sl
  exact ⟨G,K,L,e,fun X _ roots one => P.access one subset_union_left e.service e.pool_cost⟩

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaStarts

/- Lax983985Proofs.VistaExtras -/
section PartVistaExtras

/- # Endpoints of the temporary edges with multiplicity -/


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
variable {I : Type} [Fintype I] {l r' : I → V} {Z Q : Finset V} {x y : V}

/-- The temporary edges are indexed, so coincidences with an actual
network edge cannot silently lower a degree. -/
def incidence (l r : I → V) (x : V) : ℝ :=
  ∑ i, ((if l i = x then (1:ℝ) else 0) + (if r i = x then 1 else 0))

def extras (l r : I → V) (g : V → ℝ) := ∑ i, gap g (l i) (r i)

lemma test_incidence (l r : I → V) (σ g : V → ℝ) :
    (∑ x, σ x*incidence l r x*g x) = ∑ i, (σ (l i)*g (l i) + σ (r i)*g (r i)) := by
  unfold incidence
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    simp [mul_add,add_mul,sum_add_distrib,ite_mul,mul_ite]

theorem extras_bound (s : ∀ x, σ x = 1 ∨ σ x = -1)
    (op : ∀ i, σ (l i) = -σ (r' i)) (g : V → ℝ) :
    |∑ x, σ x*incidence l r' x*g x| ≤ extras l r' g := by
  rw [test_incidence]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have h : σ (r' i) = -σ (l i) := by rw [op i,neg_neg]
  rw [h,neg_mul,← sub_eq_add_neg,← mul_sub,abs_mul]
  rcases s (l i) with a|a <;> simp [a,gap]

end Charges

end Lax983985Proofs.Ten.Layers
end

end PartVistaExtras

/- Lax983985Proofs.VistaComplete -/
section PartVistaComplete

/- # Testing the reserve after subtracting a completed network -/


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
variable {I : Type} [Fintype I] {l r' : I → V} {Z Q : Finset V} {x y : V}

/-- A degree certificate for the network on Z. Only actual network
edges must belong to Γ. The additional pairs can be arbitrary. -/
structure Completion (G : SimpleGraph V) (Z : Finset V) (σ : V → ℝ)
    (l r : I → V) : Prop where
  network : Opposite G σ
  pairs : ∀ i, σ (l i) = -σ (r i)
  two : ∀ x, ((G.neighborSet x).ncard:ℝ) + incidence l r x =
    if x ∈ Z then 2 else 0

theorem Completion.test (h : Completion G Z σ l r') (g : V → ℝ) :
    degreeTest σ g G + (∑ x, σ x*incidence l r' x*g x) = 2*signed σ g Z := by
  have eq : (univ.filter fun x => x ∈ Z) = Z := by ext; simp
  unfold signed degreeTest
  rw [← sum_add_distrib,← eq,sum_filter,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← add_mul,← mul_add,h.two]
  split <;> ring

theorem Completion.estimate (h : Completion G Z σ l r') (s : ∀ x, σ x = 1 ∨ σ x = -1)
    (g : V → ℝ) : 2*|signed σ g Z| ≤ edgeCost G g/2 + extras l r' g := by
  have e := h.test g
  have cost := degree_bound s h.network g
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num),← abs_mul,← e,abs_of_pos
    (show (0:ℝ) < 2 by norm_num)]
  exact (abs_add_le _ _).trans (add_le_add (by linarith only [cost])
    (extras_bound s h.pairs g))

def rest (Z : Finset V) (x : V) : ℕ := if x ∈ Z then 0 else 2

omit [Fintype V] in
lemma rest_le (S Z : Finset V) : Demand S (rest Z) := by
  intro x _
  unfold rest
  split <;> decide

omit [Fintype V] in
lemma rest_sum (inc : Z ⊆ S) (σ g : V → ℝ) :
    (∑ x ∈ S, σ x*(rest Z x:ℝ)*g x) = 2*signed σ g S - 2*signed σ g Z := by
  have eq : (S.filter fun x => x ∈ Z) = Z := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun h => inc h))
  unfold signed
  have e : (∑ x ∈ Z, σ x*g x) = ∑ x ∈ S, if x ∈ Z then σ x*g x else 0 := by
    rw [← sum_filter,eq]
  rw [e,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : x ∈ Z <;> simp [rest,e]
  ring

end Charges

end Lax983985Proofs.Ten.Layers
end

end PartVistaComplete

/- Lax983985Proofs.VistaReserve -/
section PartVistaReserve

/- # Separating the variation budgets for marked and special root pairs -/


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
variable {I : Type} [Fintype I] {l r' : I → V} {Z Q : Finset V} {x y : V}
variable {l₀ r₀ : Option I → V}

/-- The charge left after paying for all marked links, the special
pair, and the real network. -/
def Cheap (R : Weight V) (σ : V → ℝ) (S Z : Finset V) (v w : ℝ) : Prop :=
  Z ⊆ S ∧ ∃ (G : SimpleGraph V) (I : Type) (_ : Fintype I) (l r : I → V),
    Completion G Z σ l r ∧ ∀ f, Binary f →
      edgeCost G (R.avg f)/2 + extras l r (R.avg f) ≤ (chargeLimit*w-50*v)*R.energy f

lemma Cheap.balanced (h : Cheap R σ S Z t w) (L : Layer R S σ a d D Λ t)
    (room : Room d D Λ) : Balanced R σ S (rest Z) w chargeLimit := by
  obtain ⟨inc,G,I,fi,l,r,deg,cost⟩ := h
  intro f hf
  rw [rest_sum inc]
  have p := band_bound L room hf
  have q := (deg.estimate L.signs.sign (R.avg f)).trans (cost f hf)
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [p,q,neg_le_abs (signed σ (R.avg f) S),le_abs_self (signed σ (R.avg f) Z)]
  linarith only [p,q,le_abs_self (signed σ (R.avg f) S),neg_le_abs (signed σ (R.avg f) Z)]

lemma cheap_of_parts (inc : Z ⊆ S) (h : Completion G Z σ (I := Option I) l₀ r₀)
    (cost : ∀ f, Binary f → edgeCost G (R.avg f) ≤ 2*δ*R.energy f)
    (marked : ∀ f, Binary f → extras (fun i => l₀ (some i)) (fun i => r₀ (some i)) (R.avg f) ≤
      α*R.energy f)
    (special : ∀ f, Binary f → gap (R.avg f) (l₀ none) (r₀ none) ≤ b*R.energy f)
    (room : 50*t+δ+α+b ≤ chargeLimit*w) : Cheap R σ S Z t w := by
  refine ⟨inc,G,Option I,inferInstance,l₀,r₀,h,?_⟩
  intro f hf
  unfold extras
  rw [Fintype.sum_option]
  have c := marked f hf
  unfold extras at c
  linarith only [cost f hf,c,special f hf,mul_le_mul_of_nonneg_right room (R.energy_nonneg f)]

end Charges

end Lax983985Proofs.Ten.Layers
end

end PartVistaReserve

/- Lax983985Proofs.VistaVariable -/
section PartVistaVariable

/- # The variable insertion graph can be fixed before the network -/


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
open Charges
variable {D₁ D₂ : Finset V} (ins : Insertions p j s)

include pkg ins in
theorem variable_station (src : Band p j s S v)
    (left : Band p j s D₁ w) (right : Band p j s D₂ w) (sep : Separate D₁ D₂ S)
    (thin : v ≤ ratio*w) :
    ∃ H, Station Γ H R (signs p.A) D₁ D₂ S (scale d) w chargeLimit ∧
      ∀ A : Finset V, Cheap R (signs p.A) S A v w → Inserted H D₁ D₂ S (rest A) := by
  obtain ⟨H,st⟩ := ins D₁ D₂ w left right S v src sep thin
  exact ⟨H,st,fun A h => st.serve _ (rest_le _ _) (h.balanced (src.layer pkg) pkg.2.2.2.1)⟩

end Lax983985Proofs.Ten.Layers
end

end PartVistaVariable

/- Lax983985Proofs.VistaInstall -/
section PartVistaInstall

/- # Both types of insertion for one assignment -/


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

include pkg prep ins in
theorem ordinary_layer (cert : E.Certified R (2*scale d*w) color)
    (src : Band p j s T (2*w)) (tgt : Band p j s S (2*scale d*w)) (dis : Disjoint T S)
    (two : Fintype.card I ≤ 2)
    (left : Band p j s D₁ (scale d^1200*w)) (right : Band p j s D₂ (scale d^1200*w))
    (sep : Separate D₁ D₂ S) :
    ∃ H, Station Γ H R (signs p.A) D₁ D₂ S (scale d) (scale d^1200*w) chargeLimit ∧
      ∀ z : E.Selection, Inserted H D₁ D₂ S (E.demand z) := by
  have h := pkg.2.2.2.1.big
  have pos : 0 ≤ w := by linarith only [src.positive pkg]
  have small : 2*w ≤ 2*scale d*w :=
    mul_le_mul_of_nonneg_right (by linarith only [h]) pos
  exact ordinary_station pkg prep ins cert src tgt dis small two (tiny_width h pos) left right sep

/-- Both promises on the same class assignment. In particular the
graphs are selected before any choice of the boundary paths or the
network on the reserve. -/
def Stations (J : SimpleGraph V) (p : Plan R orig q (ambient d)) (j : Fin q)
    (s : Draw (Positions p.parts)) (a : ℕ) :=
  (∀ (S T D₁ D₂ : Finset V) (w : ℝ) (I : Type) [Fintype I] (color : V → I)
      (E : Trees.Frame Γ J T S d a), E.Certified R (2*scale d*w) color →
      Band p j s T (2*w) → Band p j s S (2*scale d*w) → Disjoint T S →
      Fintype.card I ≤ 2 → Band p j s D₁ (scale d^1200*w) →
      Band p j s D₂ (scale d^1200*w) → Separate D₁ D₂ S →
      ∃ H, Station Γ H R (signs p.A) D₁ D₂ S (scale d) (scale d^1200*w) chargeLimit ∧
        ∀ z : E.Selection, Inserted H D₁ D₂ S (E.demand z)) ∧
  ∀ (S D₁ D₂ : Finset V) (v w : ℝ), Band p j s S v →
    Band p j s D₁ w → Band p j s D₂ w → Separate D₁ D₂ S → v ≤ ratio*w →
    ∃ H, Station Γ H R (signs p.A) D₁ D₂ S (scale d) w chargeLimit ∧
      ∀ A : Finset V, Cheap R (signs p.A) S A v w → Inserted H D₁ D₂ S (rest A)

include pkg prep ins in
theorem stations : Stations J p j s a := by
  constructor
  · intro S T D₁ D₂ w I fi color E
    exact ordinary_layer pkg prep ins
  intro S D₁ D₂ v w
  exact variable_station pkg ins

end Lax983985Proofs.Ten.Layers
end

end PartVistaInstall

/- Lax983985Proofs.VistaSegments -/
section PartVistaSegments

/- # Passing from the suppressed trees to distinct exits -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Exits
open Exchange
variable {E X K : Type} [Fintype E] {D m : ℕ} {l r : E → X} {g : X → K}
  {A : Finset E} {e f : E} {x y : X}

variable {B : Type} {p q : E → X ⊕ B} {a : B → X}

def assign (a : B → X) : X ⊕ B → X := Sum.elim id a

end Exits

end Lax983985Proofs.Ten.Layers
end

end PartVistaSegments

/- Lax983985Proofs.VistaFacilities -/
section PartVistaFacilities

/- # Inserting vertices, reaching switches and pairing exits on one assignment -/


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

structure Facilities (J : SimpleGraph V) (p : Plan R orig q (ambient d)) (j : Fin q)
    (s : Draw (Positions p.parts)) (a : ℕ) (W F : Weight V) (c ρ : ℝ) : Prop where
  packets : Packets J d a p j s W F
  routing : Routing p j s a
  frequent : FrequentLinks J p j s a
  paths : PathsToPacking J p j s a c ρ
  boundaries : Boundaries J p j s a c ρ
  insertions : Insertion.Insertions p j s
  stations : Stations J p j s a
  services : Pairing.Services p j s
  starts : Starts J p j s a c ρ

variable [UseFlow] [UseChoices] [UseTrees] [UseTransfer] in
theorem eventually_facilities (n : ℕ) (cp : 0 < c) (cs : c ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (U V : Type) [Fintype U] [Fintype V] (G : SimpleGraph U) (Γ J : SimpleGraph V)
        (orig : Γ →g G) (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n →
        ∃ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
          (s : Draw (Positions p.parts)) (W F : Weight V), Facilities J p j s Z.ncard W F c ρ := by
  obtain ⟨ρ,rp,all⟩ := eventually_systems n cp cs
  refine ⟨ρ,rp,?_⟩
  filter_upwards [all,eventually_shortcuts,eventually_ge_atTop 1,Insertion.eventually_cheap]
    with d h room big err U V fu fv G Γ J orig Z R prep
  obtain ⟨p,j,s,W,F,pkg,rt,links,paths⟩ := h U V G Γ J orig Z R prep
  have ins := Insertion.insertions pkg rfl prep err
  have srv := Pairing.services rt err
  exact ⟨p,j,s,W,F,pkg,rt,links,paths,paths.boundaries big prep.degrees room,ins,
    stations pkg prep ins,srv,starts pkg prep paths srv⟩

variable [UseFlow] [UseChoices] [UseSwitches] [UseWeights] [UseTrees] [UseTransfer] in
theorem facilities_graphs (cp : 0 < c) (cs : c ≤ 1) :
    ∃ (n : ℕ) (ρ : ℝ), 0 < n ∧ 0 < ρ ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (U : Type) [Fintype U] (G : SimpleGraph U), G.Connected →
        VertexTransitive G → Regular G d →
        ∃ (V : Type) (_ : Fintype V) (Γ J : SimpleGraph V) (orig : Γ →g G)
          (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n ∧
          ∃ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
            (s : Draw (Positions p.parts)) (W F : Weight V), Facilities J p j s Z.ncard W F c ρ := by
  obtain ⟨n,np,input⟩ := UseSwitches.apply
  obtain ⟨ρ,rp,all⟩ := eventually_facilities n cp cs
  refine ⟨n,ρ,np,rp,?_⟩
  filter_upwards [Seven.prepare input,all] with d first last U fu G conn vt reg
  obtain ⟨V,fv,Γ,J,orig,Z,R,data⟩ := first U G conn vt reg
  exact ⟨V,fv,Γ,J,orig,Z,R,data,last U V G Γ J orig Z R data⟩

end Trees

end Lax983985Proofs.Ten.Layers
end

end PartVistaFacilities

/- Lax983985Proofs.VistaProvide -/
section PartVistaProvide

/- # One reserve supports every eligible set of roots -/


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

namespace Access
open Trees

def PreparedBands (p : Plan R orig q (ambient d)) (j : Fin q)
    (s : Draw (Positions p.parts)) (T S : Finset V)
    (Y B : Days d → Finset V) (t w : ℝ) : Prop :=
  Allocated T S Y B ∧ (∀ i, Band p j s (Y i) t) ∧
    (∀ i, Band p j s (B i) w) ∧ Slim (scale d) t w

variable {Y₀ B₀ : Days d → Finset V} {I : Type} [Fintype I] {color : V → I}
  {c ρ : ℝ}

theorem provide (all : Facilities J p j s a W F c ρ) (src : Band p j s T v)
    (sw : Band p j s S t) (dis : Disjoint T S) (thin : v ≤ ρ*t) (small : v ≤ t)
    (pieces : Division p j s S t c color) (four : Fintype.card I ≤ 4)
    (bands : PreparedBands p j s T S Y₀ B₀ t w) :
    ∃ (H G : SimpleGraph V) (P : Pool J H T S a color), Arena Γ G R w P Y₀ B₀ := by
  obtain ⟨plan,aux,recv,sl⟩ := bands
  obtain ⟨H,sub,bill,P,use⟩ := all.starts S T t v I color sw src dis thin small pieces four
  have one (i) := use _ _ _ (aux i) (recv i) (plan.sep _) (plan.apart _) sl
  choose G K L facts using one
  have big : 1 ≤ scale d := by linarith only [all.packets.2.2.2.1.big]
  obtain ⟨M,h⟩ := arena P plan sub bill big (sw.positive all.packets).le
    ((recv none).positive all.packets).le sl (fun i => (facts i).1)
  exact ⟨H,M,P,h⟩

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaProvide

/- Lax983985Proofs.VistaAssignment -/
section PartVistaAssignment

/- # Simultaneous assignment with explicit reserve bands -/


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
namespace Access
variable {i : Fin q}
namespace TableOfBands
variable (D : TableOfBands j d)

open Trees

include pkg cnt in
lemma allocated : Allocated (D.pool p s) (D.switches p s) (D.aux p s) (D.receive p s) where
  sep i := D.unused i false
  apart i := disjoint_union_left.mpr ⟨D.unused i true,
    D.different_blocks (by simp)⟩
  nonempty i := (aux_width pkg cnt D i).nonempty
  different _ _ ne := D.several ne

/-- All switches and access options can be fixed on the same packet
assignment as the boundary and insertion choices. -/
structure Assignment (J : SimpleGraph V) (p : Plan R orig q (ambient d))
    (j : Fin q) (s : Draw (Positions p.parts)) (D : TableOfBands j d) (a : ℕ) where
  H : SimpleGraph V
  graph : SimpleGraph V
  P : Pool J H (D.pool p s) (D.switches p s) a (D.paint p s)
  arena : Arena Γ graph R (scale d^9000*p.unitWidth) P (D.aux p s) (D.receive p s)
  plan : Allocated (D.pool p s) (D.switches p s) (D.aux p s) (D.receive p s)

variable {ρ : ℝ}

include cnt in
theorem assign (all : Facilities J p j s a W F (1/4) ρ)
    (room : 1 ≤ ρ * scale d) : Nonempty (Assignment J p j s D a) := by
  have lp := all.packets
  have plan := allocated lp cnt D
  obtain ⟨thin,small,sl⟩ := switch_widths lp.2.2.2.1.big (lp.unit_pos cnt).le room
  have four : Fintype.card Tint ≤ 4 := by simp [Tint]
  have ready : PreparedBands p j s (D.pool p s) (D.switches p s) (D.aux p s)
      (D.receive p s) (4*scale d^1200*p.unitWidth) (scale d^9000*p.unitWidth) :=
    ⟨plan,aux_width lp cnt D,receive_width lp cnt D,sl⟩
  obtain ⟨H,K,P,arena⟩ := provide all (pool_width lp cnt D) (switch_width lp cnt D)
    D.pool_switch thin small (division lp cnt D) four ready
  exact ⟨⟨H,K,P,arena,plan⟩⟩

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaAssignment

/- Lax983985Proofs.VistaParts -/
section PartVistaParts

/- # Each part of the root pool lies on one shore in one half -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
namespace Access
variable {i : Fin q}
namespace TableOfBands
open Branches Trees
variable {D : TableOfBands j d}
namespace Assignment
variable (A : Assignment J p j s D a) {Q₀ : Finset V} {b c : Bool}

def part (x : V) : Option A.P.Index :=
  if h : x ∈ D.pool p s then some (A.P.part ⟨x,h⟩) else none

lemma of_pool (hx : x ∈ D.pool p s) : A.part x = some (A.P.part ⟨x,hx⟩) := by
  rw [part,dif_pos hx]

lemma same (hx : x ∈ D.pool p s) (hy : y ∈ D.pool p s) (eq : A.part x = A.part y) :
    D.paint p s x = D.paint p s y := by
  rw [A.of_pool hx,A.of_pool hy] at eq
  exact A.P.same_color _ _ (Option.some.inj eq)

lemma agree (hx : x ∈ D.half p s b) (hy : y ∈ D.half p s c) (eq : A.part x = A.part y) :
    b = c ∧ (x ∈ p.A ↔ y ∈ p.A) := by
  have k := A.same (D.pool_of_half hx) (D.pool_of_half hy) eq
  rw [D.on_half hx,D.on_half hy] at k
  exact ⟨congrArg Prod.fst k,by simpa using congrArg Prod.snd k⟩

def collisionSet (x : V) :=
  (D.pool p s).filter fun y => A.part y = A.part x

lemma collision_bound (hx : x ∈ D.pool p s) :
    (A.collisionSet x).card ≤ Six.maxOrder a := by
  let i := A.P.part ⟨x,hx⟩
  have sub : A.collisionSet x ⊆ (A.P.fiber i).image Subtype.val := by
    intro y hy
    obtain ⟨m,h⟩ := mem_filter.mp hy
    rw [A.of_pool m,A.of_pool hx] at h
    exact mem_image.mpr ⟨⟨y,m⟩,mem_filter.mpr ⟨mem_univ _,Option.some.inj h⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (A.P.fiber_size i))

/-- The ordinary choices must be made in the first half, at most one
per part. Balance will imply the separate parity requirement. -/
structure Eligible (Q : Finset V) : Prop where
  ordinary : Q ⊆ D.half p s false
  even : Even Q.card
  distinct : Set.InjOn A.part (Q : Set V)

end Assignment

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaParts

/- Lax983985Proofs.VistaClassNeighbor -/
section PartVistaClassNeighbor

/- # Every location has an actual neighbor in each opposite class -/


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
namespace Access
variable {i : Fin q}

include pkg cnt in
theorem opposite_neighbor (x : V) (i : Fin q) :
    ∃ y ∈ p.addr.cls j s (other p.A x) i, Γ.Adj x y := by
  let r := pkg.2.2.2.1
  have large : 1 < ambient d := by linarith only [r.large]
  have len := pkg.len cnt
  have err := pkg.2.2.1.relative len (by linarith) i x W (by simp)
  have pos : 0 < (↑(p.b * q : ℕ) : ℝ) := by exact_mod_cast len.roles
  have small : 1 / ambient d ^ 999 < 1 := by
    exact (div_lt_one (pow_pos (show 0 < ambient d by linarith) 999)).mpr
      (one_lt_pow₀ large (by decide))
  by_contra! h
  have zero : W.mass x (p.addr.cls j s (other p.A x) i) = 0 :=
    sum_eq_zero fun y hy => pkg.2.2.1.walks.ordinary.supp x y (h y hy)
  rw [zero,zero_sub,abs_neg,abs_of_pos (by positivity)] at err
  exact (not_lt_of_ge err) (mul_lt_of_lt_one_left (by positivity) small)

lemma chosen_of_class {D : Finset V} (h : x ∈ p.addr.cls j s D i) :
    x ∈ p.addr.chosen j s :=
  (p.addr.chosen_iff j s).mpr ⟨i,(mem_filter.mp h).2⟩

lemma separate_classes (l : x ∈ p.addr.cls j s p.A i) (r : y ∈ p.addr.cls j s p.Aᶜ i) :
    x ≠ y := by
  rintro rfl
  exact mem_compl.mp (mem_filter.mp r).1 (mem_filter.mp l).1

include pkg cnt prep in
lemma adjacent_pair (i : Fin q) :
    ∃ x ∈ p.addr.cls j s p.A i, ∃ y ∈ p.addr.cls j s p.Aᶜ i, Γ.Adj x y := by
  obtain ⟨z⟩ := prep.linked.nonempty
  obtain ⟨u,hu,zu⟩ := opposite_neighbor pkg cnt z i
  obtain ⟨v,hv,uv⟩ := opposite_neighbor pkg cnt u i
  by_cases hz : z ∈ p.A
  · have m := (p.table.side _ _ zu).mp hz
    simp only [other,if_pos hz,if_neg m] at hu hv
    exact ⟨v,hv,u,hu,uv.symm⟩
  have m := (p.table.side _ _ zu.symm).mpr hz
  simp only [other,if_neg hz,if_pos m] at hu hv
  exact ⟨u,hu,v,hv,uv⟩

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaClassNeighbor

/- Lax983985Proofs.VistaTwoLifts -/
section PartVistaTwoLifts

/- # In odd order every original has lifts on both prescribed shores -/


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
namespace Access
variable {i : Fin q}

include prep in
lemma opposite_lifts (p : Plan R orig q (ambient d)) (odd : Fintype.card U % 2 = 1)
    (u : U) : (∃ x ∈ p.A, orig x = u) ∧ (∃ y ∉ p.A, orig y = u) := by
  rcases prep.locations with ⟨_,c,_⟩|⟨_,c,h⟩
  · have eq := card_add_card_compl p.A
    rw [← p.table.equal] at eq
    have tot := Fintype.card_congr c.toEquiv
    omega
  let l := c.symm (Sum.inl u)
  let r := c.symm (Sum.inr u)
  have first : c l = Sum.inl u := c.apply_symm_apply _
  have last : c r = Sum.inr u := c.apply_symm_apply _
  have lhs : orig l = u := by rw [h,first]; rfl
  have rhs : orig r = u := by rw [h,last]; rfl
  let pos : U ⊕ U → Prop := Sum.elim (fun _ => True) (fun _ => False)
  have cross : ∀ a b, G.bipartiteDoubleCover.Adj a b → (pos a ↔ ¬ pos b) := by
    rintro (a|a) (b|b) e
    · exact False.elim e
    · simp [pos]
    · simp [pos]
    exact False.elim e
  let good := fun x => (x ∈ p.A ↔ (pos (c x) ↔ l ∈ p.A))
  have step (x y) (e : Γ.Adj x y) (g : good x) : good y := by
    have f := p.table.side _ _ e
    have t := cross _ _ (c.map_rel_iff.mpr e)
    unfold good at g ⊢
    grind only
  have beginL : good l := by unfold good; rw [first]; simp [pos]
  obtain ⟨w⟩ := prep.linked l r
  have opp : r ∈ p.A ↔ l ∉ p.A := by
    have k := walk_closed good step w beginL
    unfold good at k
    rw [last] at k
    simpa [pos] using k
  by_cases m : l ∈ p.A
  · exact ⟨⟨l,m,lhs⟩,⟨r,fun n => opp.mp n m,rhs⟩⟩
  exact ⟨⟨r,opp.mpr m,rhs⟩,⟨l,m,lhs⟩⟩

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaTwoLifts

/- Lax983985Proofs.VistaSpecial -/
section PartVistaSpecial

/- # The special root cover for even and odd order -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Projection
open SimpleGraph Branches
variable {V W I : Type} {G H Γ : SimpleGraph V} {K : SimpleGraph W}
  {f : G →g K} {x y z : V} {u v : W} {S U T : Set V}

lemma single (p : G.Walk x y) (hp : p.IsPath) (ne : x ≠ y)
    (ends : x ∉ U ∧ y ∉ U)
    (used : ∀ z, z ∈ p.support ↔ z ∈ U ∨ z = x ∨ z = y) :
    Nonempty (RootCover G U {x,y}) := by
  refine ⟨⟨traceGraph p,p.toSubgraph.spanningCoe_le,?_,?_⟩⟩
  · intro z
    by_cases h : z ∈ p.support
    · rw [trace_degree _ hp ne h,needed]
      by_cases m : z ∈ U
      · have n : ¬ (z = x ∨ z = y) := by
          rintro (rfl|rfl)
          · exact ends.1 m
          exact ends.2 m
        rw [if_pos m,if_neg n]
      have k := ((used z).mp h).resolve_left m
      rw [if_pos k,if_neg m,if_pos (show z ∈ ({x,y}:Set V) from k)]
    have empty : (traceGraph p).neighborSet z = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ e => h (Walk.mem_support_of_adj_toSubgraph e)
    have no := not_or.mp (mt (used z).mpr h)
    rw [empty,Set.ncard_empty,needed,if_neg no.1,
      if_neg (show z ∉ ({x,y}:Set V) from no.2)]
  intro z hz
  exact ⟨x,Or.inl rfl,(trace_reach _ le_rfl ((used z).mpr (Or.inl hz))).symm⟩

/-- No omitted original. The two roots are adjacent. -/
theorem direct (e : G.Adj x y) : Nonempty (RootCover G ∅ {x,y}) :=
  single e.toWalk (by simp [Walk.isPath_def,e.ne]) e.ne (by simp) (by simp)

/-- One omitted original z, reached from the two special roots. -/
theorem detour (ne : x ≠ y) (l : G.Adj x z) (r : G.Adj z y) :
    Nonempty (RootCover G {z} {x,y}) := by
  let p := Walk.cons l (Walk.cons r Walk.nil)
  refine single p ?_ ne ?_ ?_
  · simp [p,Walk.isPath_def,l.ne,r.ne,ne]
  · simp [l.ne,r.ne.symm]
  intro v
  simp only [p,Walk.support_cons,Walk.support_nil,List.mem_cons,
    Set.mem_singleton_iff,List.not_mem_nil,or_false]
  grind only

end Projection

end Lax983985Proofs.Ten.Layers
end

end PartVistaSpecial

/- Lax983985Proofs.VistaStar -/
section PartVistaStar

/- # Choosing the prescribed special pair before the network -/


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
namespace Access
variable {i : Fin q}

/-- The two special roots already come with the path on originals
that absorbs the one omission, when there is one. -/
structure Star (p : Plan R orig q (ambient d)) (j : Fin q)
    (s : Draw (Positions p.parts)) (i : Fin q) where
  x : V
  y : V
  left : x ∈ p.addr.cls j s p.A i
  right : y ∈ p.addr.cls j s p.Aᶜ i
  path : RootCover G (orig '' (p.addr.chosen j s : Set V))ᶜ (orig '' {x,y})

namespace Star

variable (D : Star p j s i)

lemma ne : D.x ≠ D.y := separate_classes D.left D.right

def pair := ({D.x,D.y} : Finset V)

lemma two : D.pair.card = 2 := card_pair D.ne

def cover : RootCover G (orig '' (p.addr.chosen j s : Set V))ᶜ
    (orig '' (D.pair : Set V)) := by
  simpa only [pair,coe_insert,coe_singleton] using D.path

end Star

include pkg cnt prep in
theorem choose_star (i : Fin q) : Nonempty (Star p j s i) := by
  let H := (p.addr.chosen j s).image orig
  have coeH : (orig '' (p.addr.chosen j s : Set V))ᶜ = (↑(Hᶜ) : Set U) := by
    simp only [H,coe_compl,coe_image]
  have eq : Hᶜ.card = Fintype.card U % 2 := pkg.2.2.1.missed
  by_cases odd : Fintype.card U % 2 = 1
  · obtain ⟨u,hu⟩ := card_eq_one.mp (eq.trans odd)
    obtain ⟨⟨v,hv,hv'⟩,⟨w,hw,hw'⟩⟩ := opposite_lifts prep p odd u
    obtain ⟨x,hx,wx⟩ := opposite_neighbor pkg cnt w i
    obtain ⟨y,hy,vy⟩ := opposite_neighbor pkg cnt v i
    rw [other,if_neg hw] at hx
    rw [other,if_pos hv] at hy
    have ne := separate_classes hx hy
    have diff : orig x ≠ orig y := fun e =>
      ne (pkg.2.2.1.different (chosen_of_class hx) (chosen_of_class hy) e)
    have l : G.Adj (orig x) u := hw' ▸ orig.map_rel wx.symm
    have r : G.Adj u (orig y) := hv' ▸ orig.map_rel vy
    obtain ⟨C⟩ := Projection.detour diff l r
    refine ⟨⟨x,y,hx,hy,?_⟩⟩
    rw [coeH,hu,coe_singleton,Set.image_pair]
    exact C
  have empty : Hᶜ = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨x,hx,y,hy,e⟩ := adjacent_pair pkg cnt prep i
  obtain ⟨C⟩ := Projection.direct (orig.map_rel e)
  refine ⟨⟨x,y,hx,hy,?_⟩⟩
  rw [coeH,empty,coe_empty,Set.image_pair]
  exact C

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaStar

/- Lax983985Proofs.VistaCombineRoots -/
section PartVistaCombineRoots

/- # Special and ordinary roots use distinct switches -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
namespace Access
variable {i : Fin q}
namespace TableOfBands
open Branches Trees
variable {D : TableOfBands j d}
namespace Assignment
variable (A : Assignment J p j s D a) {Q₀ : Finset V} {b c : Bool}
variable (E : Star p j s (D.idx true))

lemma star_half : E.pair ⊆ D.half p s true := by
  rw [D.half_eq]
  intro z h
  rcases mem_insert.mp h with rfl|h
  · exact mem_union_left _ E.left
  rw [mem_singleton.mp h]
  exact mem_union_right _ E.right

lemma star_disjoint (h : A.Eligible Q₀) : Disjoint Q₀ E.pair :=
  D.halves.mono h.ordinary (star_half E)

lemma distinct_star : A.part E.x ≠ A.part E.y := by
  intro eq
  have l : E.x ∈ E.pair := mem_insert_self _ _
  have r : E.y ∈ E.pair := mem_insert_of_mem (mem_singleton_self _)
  have t := (A.agree (star_half E l) (star_half E r) eq).2
  exact mem_compl.mp (mem_filter.mp E.right).1 (t.mp (mem_filter.mp E.left).1)

lemma unique_star : Set.InjOn A.part (E.pair : Set V) := by
  have diff := A.distinct_star E
  intro x hx y hy eq
  simp only [Star.pair,mem_coe,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rfl
  · exact (diff eq).elim
  · exact (diff eq.symm).elim
  rfl

lemma unique_all (h : A.Eligible Q₀) : Set.InjOn A.part (↑(Q₀ ∪ E.pair) : Set V) := by
  have diff {x y} (hx : x ∈ Q₀) (hy : y ∈ E.pair) : A.part x ≠ A.part y := by
    intro eq
    have bad := (A.agree (h.ordinary hx) (star_half E hy) eq).1
    contradiction
  intro x hx y hy e
  rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
  · exact h.distinct a b e
  · exact (diff a b e).elim
  · exact (diff b a e.symm).elim
  exact A.unique_star E a b e

lemma in_pool (h : A.Eligible Q₀) : Q₀ ∪ E.pair ⊆ D.pool p s := by
  intro z hz
  rcases mem_union.mp hz with l|r
  · exact D.pool_of_half (h.ordinary l)
  exact D.pool_of_half (star_half E r)

lemma even_all (h : A.Eligible Q₀) : Even (Q₀ ∪ E.pair).card := by
  rw [card_union_of_disjoint (A.star_disjoint E h),E.two]
  exact h.even.add even_two

end Assignment

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaCombineRoots

/- Lax983985Proofs.VistaDeployment -/
section PartVistaDeployment

/- # The data of the actual root paths and exit paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
open Groups
variable {V I : Type} {H G Γ : SimpleGraph V} {S T X Y Z : Finset V}
  {x y : V} {a b : I} {N : ℕ}
variable [Fintype V] [Fintype I] {R : Weight V} {B U : Finset V}
    {sw : I → Switch H} {root : I → V}

def sites (sw : I → Switch H) := univ.biUnion fun i => (sw i).site.toFinset
def startSet (root : I → V) := univ.image root
def terminals (sw : I → Switch H) := univ.image fun i => (sw i).a

structure Deployment (G : SimpleGraph V) (sw : I → Switch H) (root : I → V)
    (B Z : Finset V) where
  sub : H ≤ G
  sites_dis : ∀ i j x, x ∈ (sw i).site → x ∈ (sw j).site → i = j
  injective : Function.Injective root
  roots_dis : Disjoint (startSet root) (sites sw)
  free : Disjoint (startSet root ∪ sites sw) (B ∪ Z)
  sep : Disjoint B Z
  access : DisjointRoutes G B root (fun i => (sw i).a)
  outside : Cables G Z (gates sw)
  connected : ∀ f, constantOn sw f → outside.Flat f →
    ∀ x ∈ gates sw, ∀ y ∈ gates sw, f x = f y

lemma sites_iff (sw : I → Switch H) : x ∈ sites sw ↔ ∃ i, x ∈ (sw i).site := by simp [sites]

lemma gates_sub (sw : I → Switch H) : gates sw ⊆ sites sw := by
  intro x hx
  obtain ⟨i,h⟩ := (gate sw).mp hx
  exact (sites_iff sw).mpr ⟨i,exits_in _ h⟩

lemma terminal_sub (sw : I → Switch H) : terminals sw ⊆ sites sw := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact (sites_iff sw).mpr ⟨i,(sw i).a_mem⟩

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaDeployment

/- Lax983985Proofs.VistaLaunch -/
section PartVistaLaunch

/- # Every eligible set of roots gives a deployment -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Unified Lax983985Proofs.Orientation
open Branches Branches.Groups
namespace Access
variable {V : Type} [Fintype V] {Γ H G K L J : SimpleGraph V}
  {R : Weight V} {σ : V → ℝ} {T S Y B : Finset V} {t w D : ℝ} {d N : ℕ}
open Trees
variable {C : Type} {color : V → C} {a : ℕ}
   {Y₀ B₀ : Days d → Finset V}
   {G₀ K₀ L₀ : Days d → SimpleGraph V}

variable (P : Pool J H T S a color)
variable {I : Type} [Fintype I] (roots : I → ↥T)

abbrev chosen (i : I) := P.switches (P.part (roots i))

variable [UseExits] in
theorem launch (A : Arena Γ G R w P Y₀ B₀) (plan : Allocated T S Y₀ B₀)
    (non : Nonempty I) (even : Even (Fintype.card I))
    (one : Function.Injective (P.part ∘ roots)) :
    Nonempty (Deployment G (chosen P roots) (fun i => (roots i).val) (B₀ none) (occupied Y₀ B₀)) := by
  let sw := chosen P roots
  have distinct (i j : I) (x : V) (a : x ∈ (sw i).site) (b : x ∈ (sw j).site) : i = j := by
    simp only [sw,chosen,P.site,Finset.mem_coe] at a b
    apply one
    by_contra bad
    exact disjoint_left.mp (P.site_dis bad) a b
  have sub : sites sw ⊆ S := by
    intro x hx
    obtain ⟨i,h⟩ := (sites_iff sw).mp hx
    rw [show (sw i).site = _ from P.site (P.part (roots i))] at h
    exact P.site_in _ h
  have inc : startSet (fun i => (roots i).val) ⊆ T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (roots i).property
  obtain ⟨C,h⟩ := A.pair plan sw distinct non even ((gates_sub sw).trans sub)
  refine ⟨⟨(P.use.trans (within_le _ _)).trans A.switches,distinct,P.left_injective one,
    P.dis.mono inc sub,?_,plan.first,A.first I roots one,C,h⟩⟩
  refine (show Disjoint (T ∪ S) (B₀ none ∪ occupied Y₀ B₀) from ?_).mono_left
    (union_subset_union inc sub)
  refine Finset.disjoint_left.mpr fun x a b => ?_
  rcases mem_union.mp b with l|r
  · exact disjoint_left.mp (plan.apart none) (mem_union_left _ a) l
  exact disjoint_left.mp plan.avoid a r

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaLaunch

/- Lax983985Proofs.VistaExterior -/
section PartVistaExterior

/- # The graph formed by disjoint paths and its exact degrees -/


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
variable (C : Cables Γ S X) {i j : C.Edge}

def support := univ.biUnion fun i => (C.link i).path.support.toFinset
def graph : SimpleGraph V where
  Adj x y := ∃ i, (C.link i).path.toSubgraph.Adj x y
  symm := ⟨by rintro x y ⟨i,h⟩; exact ⟨i,h.symm⟩⟩
  loopless := ⟨by rintro x ⟨_,e⟩; exact e.adj_sub.ne rfl⟩

lemma sub : C.graph ≤ Γ := by rintro x y ⟨i,e⟩; exact e.adj_sub

lemma member : x ∈ C.support ↔ ∃ i, x ∈ (C.link i).path.support := by
  simp [support]

lemma subset : C.support ⊆ X ∪ S := by
  intro x hx
  obtain ⟨i,h⟩ := C.member.mp hx
  exact (C.link i).in_set (C.left i) (C.right i) h

lemma touched : X ⊆ C.support := by
  intro x hx
  obtain ⟨i,h⟩ := (C.covers x).mp hx
  exact C.member.mpr ⟨i,List.mem_toFinset.mp (C.touches h)⟩

lemma used (e : C.graph.Adj x y) : x ∈ C.support := by
  obtain ⟨i,hi⟩ := e
  exact C.member.mpr ⟨i,Walk.mem_support_of_adj_toSubgraph hi⟩

lemma only_one (p : x ∈ (C.link i).path.support) (q : x ∈ (C.link j).path.support) :
    i = j := by
  by_contra ne
  exact disjoint_left.mp (C.sep i j ne) (List.mem_toFinset.mpr p) (List.mem_toFinset.mpr q)

lemma end_iff (h : x ∈ (C.link i).path.support) :
    x = C.l i ∨ x = C.r i ↔ x ∈ X := by
  refine ⟨fun k => (C.covers _).mpr ⟨i,k⟩,?_⟩
  intro m
  obtain ⟨j,hj⟩ := (C.covers _).mp m
  have eq := C.only_one h (List.mem_toFinset.mp (C.touches hj))
  subst j
  exact hj

lemma no_direct (a : x ∈ X) (b : y ∈ X) : ¬ C.graph.Adj x y := by
  rintro ⟨i,e⟩
  have m := (C.end_iff (i := i) (Walk.mem_support_of_adj_toSubgraph e)).mpr a
  have n := (C.end_iff (i := i) (Walk.mem_support_of_adj_toSubgraph e.symm)).mpr b
  have edge : (C.link i).path.toSubgraph.Adj (C.l i) (C.r i) := by
    rcases m with m|m <;> rcases n with n|n
    · exact (e.adj_sub.ne (m.trans n.symm)).elim
    · subst x; subst y; exact e
    · subst x; subst y; exact e.symm
    exact (e.adj_sub.ne (m.trans n.symm)).elim
  have one := (C.link i).simple.length_eq_one_of_mem_edges
    (Walk.adj_toSubgraph_iff_mem_edges.mp edge)
  have len := (C.link i).len
  omega

lemma degree (x : V) : (C.graph.neighborSet x).ncard =
    if x ∈ X then 1 else if x ∈ C.support then 2 else 0 := by
  by_cases inside : x ∈ C.support
  · obtain ⟨i,h⟩ := C.member.mp inside
    have eq : C.graph.neighborSet x = (traceGraph (C.link i).path).neighborSet x := by
      ext y
      constructor
      · rintro ⟨j,e⟩
        have same := C.only_one h (Walk.mem_support_of_adj_toSubgraph e)
        subst j; exact e
      exact fun e => ⟨i,e⟩
    rw [eq,trace_degree _ (C.link i).simple (C.link i).apart h,if_pos inside]
    simp only [C.end_iff h]
  have n : x ∉ X := fun k => inside (C.touched k)
  have none : C.graph.neighborSet x = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ k => inside (C.used k)
  simp [none,n,inside]

lemma connected (i : C.Edge) (h : x ∈ (C.link i).path.support) :
    C.graph.Reachable (C.l i) x :=
  trace_reach _ (fun _ _ e => ⟨i,e⟩) h

lemma through (i : C.Edge) : C.graph.Reachable (C.l i) (C.r i) :=
  C.connected i (C.link i).path.end_mem_support

end Cables

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaExterior

/- Lax983985Proofs.VistaAccessEnds -/
section PartVistaAccessEnds

/- # External degrees at the four distinct terminals -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
open Groups
variable {V I : Type} {H G Γ : SimpleGraph V} {S T X Y Z : Finset V}
  {x y : V} {a b : I} {N : ℕ}
variable [Fintype V] [Fintype I] {R : Weight V} {B U : Finset V}
    {sw : I → Switch H} {root : I → V}
namespace Deployment
variable (D : Deployment G sw root B Z)

include D in
lemma entry_iff (h : x ∈ (sw a).site) : x ∈ terminals sw ↔ x = (sw a).a := by
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    have e : x ∈ (sw i).site := hi ▸ (sw i).a_mem
    have eq := D.sites_dis a i x h e
    subst i
    exact hi.symm
  intro eq
  exact mem_image.mpr ⟨a,mem_univ _,eq.symm⟩

include D in
lemma exits_iff (h : x ∈ (sw a).site) : x ∈ gates sw ↔ x ∈ exits (sw a) := by
  rw [gate]
  constructor
  · rintro ⟨i,m⟩
    have eq := D.sites_dis a i x h (exits_in _ m)
    subst i
    exact m
  exact fun m => ⟨a,m⟩

include D in
lemma access_routes :
    ∃ C : Cables G B (startSet root ∪ terminals sw),
      (∀ i, ∃ j, C.l i = root j) ∧ (∀ i, ∃ j, C.r i = (sw j).a) := by
  obtain ⟨perm,p,hp,sep⟩ := D.access
  let C : Cables G B (startSet root ∪ terminals sw) := {
    Edge := I
    l := root
    r := fun i => (sw (perm i)).a
    covers := by
      intro x
      simp only [mem_union,startSet,terminals,mem_image,mem_univ,true_and]
      constructor
      · rintro (⟨i,e⟩|⟨i,e⟩)
        · exact ⟨i,Or.inl e.symm⟩
        exact ⟨perm.symm i,Or.inr (by simpa using e.symm)⟩
      rintro ⟨i,h|h⟩
      · exact Or.inl ⟨i,h.symm⟩
      exact Or.inr ⟨perm i,h.symm⟩
    link := fun i => ⟨p i,(hp i).1,(hp i).2.1,(hp i).2.2⟩
    sep := sep }
  exact ⟨C,fun i => ⟨i,rfl⟩,fun i => ⟨perm i,rfl⟩⟩

end Deployment

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaAccessEnds

/- Lax983985Proofs.VistaLinked -/
section PartVistaLinked

/- # Connecting the selected switches through the exit paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
open Groups
variable {V I : Type} {H G Γ : SimpleGraph V} {S T X Y Z : Finset V}
  {x y : V} {a b : I} {N : ℕ}
variable [Fintype V] [Fintype I] {R : Weight V} {B U : Finset V}
    {sw : I → Switch H} {root : I → V}
namespace Deployment
variable (D : Deployment G sw root B Z)

include D in
theorem linked {K : SimpleGraph V} (sub : D.outside.graph ≤ K) (a b : I) :
    Relation.ReflTransGen (Lax983985Proofs.Linked sw K) a b := by
  let Join (x : V) := ∃ i, x ∈ (sw i).site ∧ Relation.ReflTransGen (Lax983985Proofs.Linked sw K) a i
  let f (x) := decide (Join x)
  have extend (u v : V) (hu : u ∈ gates sw) (hv : v ∈ gates sw) (p : K.Reachable u v)
      (hit : Join u) : Join v := by
    obtain ⟨i,ui,r⟩ := hit
    obtain ⟨j,vj⟩ := (gate sw).mp hv
    have vs := exits_in _ vj
    exact ⟨j,vs,r.tail (show Lax983985Proofs.Linked sw K i j from ⟨u,ui,v,vs,p⟩)⟩
  have same (i : I) (x : V) (hx : x ∈ (sw i).site) :
      Join x ↔ Relation.ReflTransGen (Lax983985Proofs.Linked sw K) a i := by
    refine ⟨?_,fun p => ⟨i,hx,p⟩⟩
    rintro ⟨j,hj,q⟩
    have eq := D.sites_dis i j x hx hj
    subst j
    exact q
  have consistent : constantOn sw f := by
    intro i x hx y hy
    simp only [f,same i x (exits_in _ hx),same i y (exits_in _ hy)]
  have flat : D.outside.Flat f := by
    intro i
    have l := D.outside.left i
    have r := D.outside.right i
    have p := (D.outside.through i).mono sub
    have iff : Join (D.outside.l i) ↔ Join (D.outside.r i) :=
      ⟨extend _ _ l r p,extend _ _ r l p.symm⟩
    simp only [f,iff]
  have d_mem (i) : (sw i).d ∈ gates sw := (gate sw).mpr ⟨i,mem_insert_self _ _⟩
  have equality := D.connected f consistent flat _ (d_mem a) _ (d_mem b)
  have source : Join (sw a).d := ⟨a,(sw a).d_mem,.refl⟩
  exact (same _ _ (sw b).d_mem).mp
    (of_decide_eq_true (equality.symm.trans (decide_eq_true source)))

def ends (sw : I → Switch H) (root : I → V) :=
  startSet root ∪ terminals sw ∪ gates sw

include D in
lemma ends_only (h : x ∈ (sw a).site) : x ∈ ends sw root ↔ (sw a).terminal x := by
  have no := disjoint_right.mp D.roots_dis ((sites_iff sw).mpr ⟨a,h⟩)
  rw [ends,mem_union,mem_union,or_iff_right no,D.entry_iff h,D.exits_iff h,terminal]

include D in
lemma groups_disjoint : Disjoint (startSet root ∪ terminals sw ∪ B) (gates sw ∪ Z) := by
  have same : Disjoint (startSet root ∪ terminals sw) (gates sw) := by
    refine Finset.disjoint_left.mpr fun x hx h => ?_
    rcases mem_union.mp hx with u|u
    · exact disjoint_left.mp D.roots_dis u (gates_sub _ h)
    obtain ⟨i,m⟩ := (gate sw).mp h
    have eq := (D.entry_iff (exits_in _ m)).mp u
    exact Branches.outside _ (eq ▸ m)
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
  · exact disjoint_left.mp same a b
  · exact disjoint_left.mp D.free (union_subset_union (Subset.refl _) (terminal_sub _) a)
      (mem_union_right _ b)
  · exact disjoint_left.mp D.free (mem_union_right _ (gates_sub _ b)) (mem_union_left _ a)
  exact disjoint_left.mp D.sep a b

end Deployment

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaLinked

/- Lax983985Proofs.VistaHarness -/
section PartVistaHarness

/- # Assembling all exterior paths and checking the interface at every switch -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
open Groups
variable {V I : Type} {H G Γ : SimpleGraph V} {S T X Y Z : Finset V}
  {x y : V} {a b : I} {N : ℕ}
variable [Fintype V] [Fintype I] {R : Weight V} {B U : Finset V}
    {sw : I → Switch H} {root : I → V}
namespace Deployment
variable (D : Deployment G sw root B Z)

/-- All the exterior paths fit together. From either side of an access
path or exit path, its right endpoint is on a selected switch. -/
structure Harness (D : Deployment G sw root B Z) where
  cables : Cables G (B ∪ Z) (ends sw root)
  lands : ∀ i, ∃ j, cables.r i ∈ (sw j).site
  covers : D.outside.graph ≤ cables.graph

theorem harness : Nonempty (Harness D) := by
  obtain ⟨C,_,rc⟩ := D.access_routes
  let E := C.join D.outside D.groups_disjoint
  refine ⟨⟨E,?_,?_⟩⟩
  · rintro (i|i)
    · obtain ⟨j,h⟩ := rc i
      change ∃ j, C.r i ∈ (sw j).site
      exact ⟨j,h.symm ▸ (sw j).a_mem⟩
    exact (sites_iff sw).mp (gates_sub _ (D.outside.right i))
  rintro x y ⟨i,h⟩
  exact ⟨.inr i,h⟩

namespace Harness
variable {D : Deployment G sw root B Z} (E : Harness D)

def used := E.cables.support ∪ sites sw

lemma includes : startSet root ⊆ E.used :=
  fun _ h => mem_union_left _ (E.cables.touched (mem_union_left _ (mem_union_left _ h)))

lemma inside : E.used ⊆ startSet root ∪ sites sw ∪ (B ∪ Z) := by
  intro x h
  rcases mem_union.mp h with k|k
  · rcases mem_union.mp (E.cables.subset k) with m|m
    · refine mem_union_left _ ?_
      rcases mem_union.mp m with a|a
      · exact union_subset_union (Subset.refl _) (terminal_sub sw) a
      exact mem_union_right _ (gates_sub _ a)
    exact mem_union_right _ m
  exact mem_union_left _ (mem_union_right _ k)

lemma access (hx : x ∈ E.used) :
    ∃ i, ∃ y ∈ (sw i).site, E.cables.graph.Reachable x y := by
  rcases mem_union.mp hx with u|u
  · obtain ⟨i,h⟩ := E.cables.member.mp u
    obtain ⟨j,s⟩ := E.lands i
    exact ⟨j,_,s,(E.cables.connected i h).symm.trans (E.cables.through i)⟩
  obtain ⟨i,m⟩ := (sites_iff sw).mp u
  exact ⟨i,x,m,.rfl⟩

lemma ends_in (hx : x ∈ E.cables.support) (m : x ∈ sites sw) : x ∈ ends sw root :=
  (mem_union.mp (E.cables.subset hx)).resolve_right
    (disjoint_left.mp D.free (mem_union_right _ m))

lemma disjoint (hx : x ∈ sites sw) (hy : y ∈ sites sw) :
    ¬ E.cables.graph.Adj x y := by
  intro e
  exact E.cables.no_direct (E.ends_in (E.cables.used e) hx)
    (E.ends_in (E.cables.used e.symm) hy) e

lemma on_site (hx : x ∈ (sw a).site) :
    (E.cables.graph.neighborSet x).ncard = if (sw a).terminal x then 1 else 0 := by
  have m := (sites_iff sw).mpr ⟨a,hx⟩
  rw [E.cables.degree]
  simp only [D.ends_only hx]
  split
  · rfl
  next no => exact if_neg (fun k => no ((D.ends_only hx).mp (E.ends_in k m)))

lemma off_site (hx : x ∉ sites sw) : (E.cables.graph.neighborSet x).ncard =
    if x ∈ startSet root then 1 else if x ∈ E.used then 2 else 0 := by
  have n : x ∉ terminals sw := fun h => hx (terminal_sub sw h)
  have o : x ∉ gates sw := fun h => hx (gates_sub sw h)
  rw [E.cables.degree]
  simp [used,ends,n,o,hx]
  congr 2

end Harness

end Deployment

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaHarness

/- Lax983985Proofs.VistaRun -/
section PartVistaRun

/- # Routing from the selected roots all the way through the switches -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
namespace Access
variable {i : Fin q}
namespace TableOfBands
open Branches Trees
variable {D : TableOfBands j d}
namespace Assignment
variable (A : Assignment J p j s D a) {Q₀ : Finset V} {b c : Bool}

/-- A realization keeps all routing paths along with the
vertex set and degree equations. The index type is the root set. -/
structure Run (C : Finset V) where
  label : ↥C → ↥(D.pool p s)
  label_eq : ∀ i, (label i).val = i.val
  deployment : Deployment A.graph (chosen A.P label) (fun i => i.val)
    (D.receive p s none) (occupied (D.aux p s) (D.receive p s))
  paths : deployment.Harness

variable [UseExits] in
theorem route (sub : C ⊆ D.pool p s) (non : C.Nonempty) (even : Even C.card)
    (one : Set.InjOn A.part (C : Set V)) : Nonempty (A.Run C) := by
  let root : ↥C → ↥(D.pool p s) := fun i => ⟨i.val,sub i.property⟩
  have inj : Function.Injective (A.P.part ∘ root) := by
    intro i k eq
    have same : A.part i.val = A.part k.val := by
      rw [A.of_pool (sub i.property),A.of_pool (sub k.property)]
      exact congrArg some eq
    exact Subtype.ext (one i.property k.property same)
  have e : Even (Fintype.card ↥C) := by rw [Fintype.card_coe]; exact even
  obtain ⟨D₁⟩ := launch A.P root A.arena A.plan non.to_subtype e inj
  obtain ⟨E⟩ := D₁.harness
  exact ⟨⟨root,fun _ => rfl,D₁,E⟩⟩

variable [UseExits] in
theorem build (E : Star p j s (D.idx true)) (h : A.Eligible Q₀) :
    Nonempty (A.Run (Q₀ ∪ E.pair)) := by
  have pos : E.pair.Nonempty := card_pos.mp (by rw [E.two]; decide)
  exact A.route (A.in_pool E h) (pos.mono subset_union_right) (A.even_all E h) (A.unique_all E h)

end Assignment

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaRun

/- Lax983985Proofs.VistaVisit -/
section PartVistaVisit

/- # The network lies in the reserve and meets its pool exactly in the roots -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {C : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
namespace Access
variable {i : Fin q}
namespace TableOfBands
open Branches Trees
variable {D : TableOfBands j d}
namespace Assignment
variable {A : Assignment J p j s D a} {Q₀ : Finset V} {b c : Bool}
namespace Run
variable (M : A.Run C)

def vertices := M.paths.used

omit [Fintype V] in
lemma roots (C : Finset V) : startSet (fun i : ↥C => i.val) = C := by
  ext x
  simp [startSet]

lemma includes : C ⊆ M.vertices := by
  have h := M.paths.includes
  rw [roots] at h
  exact h

include M in
lemma pool_contains : C ⊆ D.pool p s := by
  intro x hx
  let i : ↥C := ⟨x,hx⟩
  have eq : (M.label i).val = x := M.label_eq i
  rw [← eq]
  exact (M.label i).property

lemma locations : sites (chosen A.P M.label) ⊆ D.switches p s := by
  intro z hz
  obtain ⟨k,m⟩ := (sites_iff _).mp hz
  rw [show (chosen A.P M.label k).site = _ from A.P.site _] at m
  exact A.P.site_in _ m

abbrev extra (D : TableOfBands j d) (p : Plan R orig q (ambient d))
    (s : Draw (Positions p.parts)) :=
  D.receive p s none ∪ occupied (D.aux p s) (D.receive p s)

lemma inside : M.vertices ⊆ C ∪ D.switches p s ∪ extra D p s := by
  have h := M.paths.inside
  rw [roots] at h
  exact h.trans (union_subset_union (union_subset_union (Subset.refl _) M.locations) (Subset.refl _))

lemma reserved : M.vertices ⊆ D.reserve p s := by
  refine M.inside.trans (union_subset ((union_subset_union M.pool_contains (Subset.refl _)).trans
    D.reserve_covers) ?_)
  refine union_subset (D.subset _) ?_
  intro z h
  obtain ⟨i,k⟩ := Groups.in_zones (betweenBands (D.aux p s) (D.receive p s)) h
  exact D.zone_sub (some i) k

lemma selected : M.vertices ⊆ p.addr.chosen j s := M.reserved.trans D.selected

lemma meets_pool : M.vertices ∩ D.pool p s = C := by
  refine Subset.antisymm ?_ (subset_inter M.includes M.pool_contains)
  intro x h
  obtain ⟨m,k⟩ := mem_inter.mp h
  rcases mem_union.mp (M.inside m) with a|b
  · exact (mem_union.mp a).resolve_right (disjoint_left.mp D.pool_switch k)
  have in₁ := mem_union_left (D.switches p s) k
  rcases mem_union.mp b with l|r
  · exact (disjoint_left.mp (A.plan.apart none) (mem_union_left _ in₁) l).elim
  exact (disjoint_left.mp A.plan.avoid in₁ r).elim

end Run

end Assignment

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaVisit

/- Lax983985Proofs.VistaNetwork -/
section PartVistaNetwork

/- # Exact degrees in every simultaneous choice of switch states -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Branches
open SimpleGraph
open Groups
variable {V I : Type} {H G Γ : SimpleGraph V} {S T X Y Z : Finset V}
  {x y : V} {a b : I} {N : ℕ}
variable [Fintype V] [Fintype I] {R : Weight V} {B U : Finset V}
    {sw : I → Switch H} {root : I → V}
namespace Deployment
variable (D : Deployment G sw root B Z)

namespace Harness
variable {D : Deployment G sw root B Z} (E : Harness D)

def network (state : I → Bool) := E.cables.graph ⊔ Trees.unite (fun i => (sw i).state (state i))

lemma sub (state : I → Bool) : E.network state ≤ G :=
  sup_le E.cables.sub (Trees.unite_sub fun i => ((sw i).state_le (state i)).trans D.sub)

theorem degree (state : I → Bool) (x : V) :
    ((E.network state).neighborSet x).ncard =
      if x ∈ startSet root then 1 else if x ∈ E.used then 2 else 0 := by
  by_cases h : x ∈ sites sw
  · have no := disjoint_right.mp D.roots_dis h
    have yes : x ∈ E.used := mem_union_right _ h
    obtain ⟨i,hx⟩ := (sites_iff sw).mp h
    have eq : (E.network state).neighborSet x =
        (E.cables.graph ⊔ (sw i).state (state i)).neighborSet x := by
      ext y
      constructor
      · rintro (e|⟨j,e⟩)
        · exact Or.inl e
        have same := D.sites_dis j i x ((sw j).mem_of_adj e) hx
        subst j
        exact Or.inr e
      exact fun e => Or.imp id (fun k => ⟨i,k⟩) e
    have avoid (u v : V) (e : E.cables.graph.Adj u v) (s : ((sw i).state (state i)).Adj u v) :
        False :=
      E.disjoint ((sites_iff sw).mpr ⟨i,(sw i).mem_of_adj s⟩)
        ((sites_iff sw).mpr ⟨i,(sw i).mem_of_adj s.symm⟩) e
    rw [eq,degree_sup avoid,E.on_site hx,(sw i).degree _ hx,if_neg no,if_pos yes]
    split <;> decide
  have eq : (E.network state).neighborSet x = E.cables.graph.neighborSet x := by
    ext y
    constructor
    · rintro (e|⟨j,e⟩)
      · exact e
      exact (h ((sites_iff sw).mpr ⟨j,(sw j).mem_of_adj e⟩)).elim
    exact Or.inl
  rw [eq,E.off_site h]

end Harness

end Deployment

end Branches

end Lax983985Proofs.Ten.Layers
end

end PartVistaNetwork

/- Lax983985Proofs.VistaCost -/
section PartVistaCost

/- # All switch states obey the variation bound with exponent 2998 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
namespace Access
variable {i : Fin q}
namespace TableOfBands
open Branches Trees
variable {D : TableOfBands j d}
namespace Assignment
variable {A : Assignment J p j s D a} {Q₀ : Finset V} {b c : Bool}
namespace Run
variable (M : A.Run C)

def network (state : ↥C → Bool) := M.paths.network state

lemma degree (state : ↥C → Bool) (x) :
    ((M.network state).neighborSet x).ncard =
      if x ∈ C then 1 else if x ∈ M.vertices then 2 else 0 := by
  have h := M.paths.degree state x
  rw [roots] at h
  exact h

lemma sub (state : ↥C → Bool) : M.network state ≤ Γ :=
  (M.paths.sub state).trans A.arena.sub

lemma cost (state : ↥C → Bool) (f : V → ℝ) (hf : Binary f) :
    edgeCost (M.network state) (R.avg f) ≤
      16200*scale d^2*(scale d^9000*p.unitWidth)*R.energy f :=
  (Charges.cost_mono (M.paths.sub state) _).trans (A.arena.cost f hf)

include pkg cnt in
lemma unit_bound : scale d ^ 12000 * p.unitWidth ≤ 1 := by
  have big : scale d ^ 12000 ≤ (q:ℝ) := by rw [cnt]; exact Nat.le_ceil _
  have np := (pkg.len cnt).kp.trans_le p.table.left.size
  have card : 0 < (p.A.card:ℝ) := by exact_mod_cast np
  have small : q * (p.A.card / (p.b*q)) ≤ p.A.card := by
    have cap : q ≤ p.b*q := by simpa using Nat.mul_le_mul_right q p.bp
    exact (Nat.mul_le_mul_right _ cap).trans (Nat.mul_div_le _ _)
  refine (mul_le_mul_of_nonneg_right big (pkg.unit_pos cnt).le).trans ?_
  rw [Plan.unitWidth,← mul_div_assoc,div_le_iff₀ card,one_mul]
  exact_mod_cast small

include pkg cnt in
theorem variation (state : ↥C → Bool) (f : V → ℝ) (hf : Binary f) :
    scale d^2998 * edgeCost (M.network state) (R.avg f) ≤ 16200*R.energy f := by
  have pos : 0 ≤ scale d := by linarith only [pkg.2.2.2.1.big]
  refine (mul_le_mul_of_nonneg_left (M.cost state f hf) (pow_nonneg pos _)).trans ?_
  have a := mul_le_mul_of_nonneg_right (unit_bound pkg cnt) (R.energy_nonneg f)
  rw [show scale d ^ 12000 = scale d ^ 2998 * scale d ^ 2 * scale d ^ 9000 by
    rw [← pow_add,← pow_add]] at a
  linarith only [a]

end Run

end Assignment

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaCost

/- Lax983985Proofs.VistaRemainder -/
section PartVistaRemainder

/- # The exceptional and unused class pairs give one thin layer -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}

def rateOf (p : Plan R orig q (ambient d)) (j : Fin q) (K : Finset (Fin q)) :=
  (seats p.b j p.A.card K : ℝ) / p.A.card

include pkg cnt in
lemma arbitrary_strip (ne : K.Nonempty) :
    Band p j s (strip p j s K) (rateOf p j K) := by
  have len := pkg.len cnt
  obtain ⟨l,r⟩ := p.numbers (L := K) (M := K) j s len
  refine ⟨K,K,?_,l.trans r.symm,rfl,?_⟩
  · rw [← card_pos,l]
    exact (len.roles.trans_le (len.role_square p.table.left.size)).trans_le (seats_floor ne)
  rw [l,rateOf]

namespace Design

variable (L : Design D)

def unused := (L.labels.gather univ)ᶜ

lemma exceptional : j ∈ L.unused := mem_compl.mpr (L.labels.ordinary _)

def rest (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) :=
  strip p j s L.unused

lemma covers : D.reserve p s ⊆ L.rest p s := by
  intro z h
  obtain ⟨i,m,e⟩ := strip_iff.mp h
  exact strip_iff.mpr ⟨i,mem_compl.mpr fun a => mem_compl.mp (L.outside a) m,e⟩

include pkg cnt

lemma rest_band : Band p j s (L.rest p s) (rateOf p j L.unused) :=
  arbitrary_strip pkg cnt ⟨j,L.exceptional⟩

lemma rest_bound : scale d ^ 2999 * rateOf p j L.unused ≤ 103 := by
  have l := pkg.len cnt
  have upper := seats_spare (j := j) (L := L.unused) l p.table.left.size
  have c := (budget pkg.2.2.2.1.big cnt).2.2.1
  have num : (L.unused.erase j).card+2 ≤ 103 * sizeD d ^ 9001 := by
    have e := card_erase_add_one L.exceptional
    rw [unused,card_compl,L.labels.gathered,taken,Fintype.card_fin] at e
    unfold unused
    omega
  have h : rateOf p j L.unused ≤ (103*scale d^9001)*p.unitWidth := by
    rw [rateOf,Plan.unitWidth,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have t := Nat.mul_le_mul_right (p.A.card / (p.b*q)) num
    rw [add_mul] at t
    unfold scale
    exact_mod_cast upper.trans t
  have dp : 0 ≤ scale d := by linarith only [pkg.2.2.2.1.big]
  have le := TableOfBands.Assignment.Run.unit_bound pkg cnt
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg dp 2999)).trans ?_
  rw [show scale d ^ 12000 = scale d ^ 2999 * scale d ^ 9001 from pow_add _ 2999 9001] at le
  linarith only [le]

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaRemainder

/- Lax983985Proofs.VistaPartition -/
section PartVistaPartition

/- # The rows, the intermediate matching layers and the leftover set partition the locations -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)

def cell (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) (u : Slot d) :=
  strip p j s (L.labels.atLabel u)

def ends (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) (i : Row d) :=
  L.cell p s (boundary i false) ∪ L.cell p s (boundary i true)

def cycles (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) (i : Row d) :=
  L.cell p s (ringHalf i false) ∪ L.cell p s (ringHalf i true)

lemma apart {u v : Slot d} (ne : u ≠ v) :
    Disjoint (L.cell p s u) (L.cell p s v) := strip_disjoint (L.labels.separate _ _ ne)

lemma rest_apart (u : Slot d) : Disjoint (L.cell p s u) (L.rest p s) := by
  apply strip_disjoint
  refine disjoint_left.mpr fun i a b => mem_compl.mp b ?_
  exact mem_biUnion.mpr ⟨u,mem_univ _,a⟩

lemma partition : univ.biUnion (L.cell p s) ∪ L.rest p s = p.addr.chosen j s := by
  have e := strip_biUnion (p := p) (j := j) (s := s) univ L.labels.atLabel
  unfold rest unused Roster.gather
  rw [show univ.biUnion (L.cell p s) = _ from e.symm,← strip_union,union_compl,strip_all]

lemma variable_disjoint : Separate (L.cell p s (boundary 0 false)) (L.cell p s (boundary 0 true))
    (L.rest p s) := by
  exact ⟨L.apart (by simp [boundary]),L.rest_apart _,L.rest_apart _⟩

lemma by_row (i : Row d) : Disjoint (L.ends p s i) (L.cycles p s i) := by
  unfold ends cycles
  simp only [disjoint_union_left,disjoint_union_right]
  repeat' first | apply And.intro | exact L.apart (by simp [boundary,ringHalf])

lemma rows : Trees.Frame.Apart (L.ends p s) (L.cycles p s) := by
  intro i k ne
  unfold ends cycles
  simp only [disjoint_union_left,disjoint_union_right]
  repeat' first | apply And.intro | exact L.apart (by simp [boundary,ringHalf,ne])

lemma ordinary_disjoint (i : Row d) : Separate (L.cell p s (matching i false))
    (L.cell p s (matching i true)) (L.cycles p s i) := by
  unfold cycles
  constructor
  · exact L.apart (by simp [matching])
  all_goals
    rw [disjoint_union_right]
    exact ⟨L.apart (by simp [matching,ringHalf]),L.apart (by simp [matching,ringHalf])⟩

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaPartition

/- Lax983985Proofs.VistaCellBands -/
section PartVistaCellBands

/- # Widths of the boundary, cycle, matching and intermediate layers -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)

include pkg cnt

lemma sized (u : Slot d) : Band p j s (L.cell p s u) ((factor d u:ℝ)*width p) := by
  have big := pkg.2.2.2.1.big
  have N : 81 ≤ sizeD d := by unfold scale at big; exact_mod_cast big
  have pos : 0 < take d q u := Nat.mul_pos (factor_range N u).1 (budget big cnt).1
  have ne : (L.labels.atLabel u).Nonempty := card_pos.mp (by rw [L.labels.size]; exact pos)
  simpa only [cell,L.labels.size,take,width,Nat.cast_mul,mul_assoc] using
    strip_band pkg cnt ne (L.labels.omitLast u)

lemma boundary_width (i : Row d) (b : Bool) :
    Band p j s (L.cell p s (boundary i b)) (width p) := by
  simpa only [boundary,factor,Nat.cast_one,one_mul] using sized pkg cnt L (boundary i b)

lemma half_width (i : Row d) (b : Bool) :
    Band p j s (L.cell p s (ringHalf i b)) (scale d*width p) := by
  simpa only [ringHalf,factor,scale] using sized pkg cnt L (ringHalf i b)

lemma match_width (i : Row d) (b : Bool) :
    Band p j s (L.cell p s (matching i b)) (scale d^1200*width p) := by
  simpa only [matching,factor,count,Nat.cast_pow,scale] using sized pkg cnt L (matching i b)

lemma middle_width (i : Option (Row d)) :
    Band p j s (L.cell p s (middle i)) (scale d^1200*width p) := by
  simpa only [middle,factor,count,Nat.cast_pow,scale] using sized pkg cnt L (middle i)

lemma ends_width (i : Row d) : Band p j s (L.ends p s i) (2*width p) := by
  rw [two_mul]
  exact (boundary_width pkg cnt L i false).join (boundary_width pkg cnt L i true)
    (L.apart (by simp [boundary]))

lemma cycle_width (i : Row d) : Band p j s (L.cycles p s i) (2*scale d*width p) := by
  rw [mul_assoc,two_mul]
  exact (half_width pkg cnt L i false).join (half_width pkg cnt L i true)
    (L.apart (by simp [ringHalf]))

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaCellBands

/- Lax983985Proofs.VistaCommonEnd -/
section PartVistaCommonEnd

/- # The union of the ordinary boundaries has exactly the width of a matching layer -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)

def ordinaryEnd (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) (b : Bool) :=
  univ.biUnion fun i : Fin (count d) => L.cell p s (boundary i.succ b)

lemma ordinaryEnd_iff (b : Bool) : x ∈ L.ordinaryEnd p s b ↔
    ∃ i : Fin (count d), x ∈ L.cell p s (boundary i.succ b) := by
  simp only [ordinaryEnd,mem_biUnion,mem_univ,true_and]

include pkg cnt in
lemma ordinaryEnd_band (b : Bool) :
    Band p j s (L.ordinaryEnd p s b) (scale d^1200*width p) := by
  have big := pkg.2.2.2.1.big
  have n : 81 ≤ sizeD d := by unfold scale at big; exact_mod_cast big
  have c : 0 < count d := by rw [count]; exact pow_pos (by omega) _
  let _ : Nonempty (Fin (count d)) := ⟨⟨0,c⟩⟩
  have z := (budget big cnt).1
  have all (u : Slot d) : 0 < take d q u := Nat.mul_pos (factor_range n u).1 z
  have one : Function.Injective (fun i : Fin (count d) => boundary i.succ b) := by
    intro i k e
    exact Fin.succ_injective _ (congrArg Prod.fst (Sum.inl.inj e))
  have n₁ (i : Fin (count d)) : take d q (boundary i.succ b) = units d q := by
    change 1 * units d q = _
    exact one_mul _
  have h := uniform_bands pkg cnt L.labels all _ one n₁
  have e : (Fintype.card (Fin (count d)):ℝ) = scale d ^ 1200 := by
    rw [Fintype.card_fin]
    exact Nat.cast_pow (sizeD d) 1200
  rw [e,mul_assoc] at h
  exact h

lemma middle_boundary (c : Option (Row d)) (b : Bool) :
    Disjoint (L.cell p s (middle c)) (L.ordinaryEnd p s b) := by
  refine disjoint_left.mpr fun x m k => ?_
  obtain ⟨i,h⟩ := (L.ordinaryEnd_iff b).mp k
  exact disjoint_left.mp (L.apart (by simp [middle,boundary])) m h

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaCommonEnd

/- Lax983985Proofs.VistaOrder -/
section PartVistaOrder

/- # The two ends of every chain in their linear order -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)

attribute [local irreducible] Layout.count
variable (p s)

/-- The chain designated by some i ends at the left column of row i.
The extra chain goes from the final right column to the Y boundary. -/
def source : Option (Row d) → Finset V
  | none => L.cell p s (matching (Fin.last _) true)
  | some i => Fin.cases (L.ordinaryEnd p s false)
      (fun k => L.cell p s (matching k.castSucc true)) i

def target : Option (Row d) → Finset V
  | none => L.ordinaryEnd p s true
  | some i => L.cell p s (matching i false)

variable {p s}

lemma first : L.source p s (some 0) = L.ordinaryEnd p s false := rfl
lemma after (i : Fin (count d)) :
    L.source p s (some i.succ) = L.cell p s (matching i.castSucc true) := by
  simp [source]

lemma first_clear (c : Option (Row d)) :
    Disjoint (L.source p s c) (L.cell p s (middle c)) := by
  cases c with
  | none => exact L.apart (by simp [middle,matching])
  | some i =>
    cases i using Fin.cases with
    | zero => exact (L.middle_boundary _ _).symm
    | succ k =>
      rw [L.after]
      exact L.apart (by simp [middle,matching])

lemma last_clear (c : Option (Row d)) :
    Disjoint (L.cell p s (middle c)) (L.target p s c) := by
  cases c with
  | none => exact L.middle_boundary _ _
  | some i => exact L.apart (by simp [middle,matching])

include pkg cnt

lemma source_band (c : Option (Row d)) :
    Band p j s (L.source p s c) (scale d^1200*width p) := by
  cases c with
  | none => exact match_width pkg cnt L (Fin.last _) true
  | some i =>
    cases i using Fin.cases with
    | zero => exact ordinaryEnd_band pkg cnt L false
    | succ k => rw [L.after]; exact match_width pkg cnt L k.castSucc true

lemma target_band (c : Option (Row d)) :
    Band p j s (L.target p s c) (scale d^1200*width p) := by
  cases c with
  | none => exact ordinaryEnd_band pkg cnt L true
  | some i => exact match_width pkg cnt L i false

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaOrder

/- Lax983985Proofs.VistaBoxes -/
section PartVistaBoxes

/- # Rows partition all slots other than the intermediate matching layers -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000

def panels (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) (i : Row d) :=
  L.cell p s (matching i false) ∪ L.cell p s (matching i true)

def ports (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) (i : Row d) :=
  L.ends p s i ∪ L.panels p s i

def box (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) (i : Row d) :=
  L.ends p s i ∪ L.cycles p s i ∪ L.panels p s i

def seam (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) :=
  univ.biUnion (L.ports p s)

def allRows (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) :=
  univ.biUnion (L.box p s)

lemma label_unique {i k : Slot d} (h : x ∈ L.cell p s i) (g : x ∈ L.cell p s k) : i = k := by
  by_contra ne
  exact disjoint_left.mp (L.apart ne) h g

lemma panel_clear (i : Row d) :
    Disjoint (L.ends p s i ∪ L.cycles p s i) (L.panels p s i) := by
  unfold ends cycles panels
  simp only [disjoint_union_left,disjoint_union_right]
  repeat' first | apply And.intro | exact L.apart (by simp [boundary,matching,ringHalf])

lemma box_iff (i : Row d) :
    x ∈ L.box p s i ↔ ∃ k, x ∈ L.cell p s (Sum.inl (i,k)) := by
  simp only [box,ends,panels,cycles,mem_union,boundary,matching,ringHalf]
  constructor
  · rintro (((a|a)|(a|a))|(a|a)) <;> exact ⟨_,a⟩
  rintro ⟨(b|(b|b)),h⟩ <;> cases b <;> grind only

lemma box_disjoint (i k : Row d) (ne : i ≠ k) : Disjoint (L.box p s i) (L.box p s k) := by
  refine disjoint_left.mpr fun x h g => ?_
  obtain ⟨_,a⟩ := (L.box_iff _).mp h
  obtain ⟨_,b⟩ := (L.box_iff _).mp g
  exact ne (congrArg Prod.fst (Sum.inl.inj (L.label_unique a b)))

lemma into_box (i : Row d) : L.ports p s i ⊆ L.box p s i :=
  union_subset_union subset_union_left (Subset.refl _)

lemma into_rows : L.seam p s ⊆ L.allRows p s := by
  intro z h
  obtain ⟨i,m,k⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨i,m,L.into_box i k⟩

lemma off_rows (i : Option (Row d)) : Disjoint (L.allRows p s) (L.cell p s (middle i)) := by
  refine disjoint_left.mpr fun x h g => ?_
  obtain ⟨k,_,m⟩ := mem_biUnion.mp h
  obtain ⟨w,l⟩ := (L.box_iff _).mp m
  cases L.label_unique l g

lemma leftover : Disjoint (L.allRows p s) (L.rest p s) := by
  refine disjoint_left.mpr fun x h g => ?_
  obtain ⟨k,_,m⟩ := mem_biUnion.mp h
  obtain ⟨w,l⟩ := (L.box_iff _).mp m
  exact disjoint_left.mp (L.rest_apart _) l g

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaBoxes

/- Lax983985Proofs.VistaOwner -/
section PartVistaOwner

/- # A unique chain owns every matching column it uses -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000

/-- Read the matching step following a right column. -/
def successor (i : Row d) : Option (Row d) :=
  Fin.lastCases none (fun k => some k.succ) i

/-- Every chain occupies its two ends and exactly one intermediate
layer. The tags are independent of any choices of matchings. -/
def owner : Slot d → Option (Row d)
  | .inr c => c
  | .inl (_,.inl false) => some 0
  | .inl (_,.inl true) => none
  | .inl (i,.inr (.inr true)) => successor i
  | .inl (i,.inr (.inr false)) => some i
  | .inl (_,.inr (.inl _)) => none

def leftColumn : Slot d → Bool
  | .inl (_,.inl b) => !b
  | .inl (_,.inr (.inr b)) => b
  | _ => false

variable {c : Option (Row d)}

lemma source_loc (m : x ∈ L.source p s c) :
    ∃ u, x ∈ L.cell p s u ∧ owner u = c ∧ leftColumn u = true := by
  cases c with
  | none =>
    exact ⟨matching (Fin.last _) true,m,by simp [matching,owner,successor],rfl⟩
  | some i =>
    cases i using Fin.cases with
    | zero =>
      rw [L.first] at m
      obtain ⟨k,a⟩ := (L.ordinaryEnd_iff false).mp m
      exact ⟨_,a,rfl,rfl⟩
    | succ k =>
      rw [L.after] at m
      exact ⟨_,m,by simp [matching,owner,successor],rfl⟩

lemma target_loc (m : x ∈ L.target p s c) :
    ∃ u, x ∈ L.cell p s u ∧ owner u = c ∧ leftColumn u = false := by
  cases c with
  | none =>
    change x ∈ L.ordinaryEnd p s true at m
    obtain ⟨k,a⟩ := (L.ordinaryEnd_iff true).mp m
    exact ⟨_,a,rfl,rfl⟩
  | some i => exact ⟨matching i false,m,rfl,rfl⟩

lemma columns (c) : Disjoint (L.source p s c) (L.target p s c) := by
  refine disjoint_left.mpr fun x m n => ?_
  obtain ⟨i,a,_,l⟩ := L.source_loc m
  obtain ⟨k,b,_,r⟩ := L.target_loc n
  rw [L.label_unique a b,r] at l
  contradiction

def sides (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) (c) :=
  L.source p s c ∪ L.target p s c

def track (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) (c) :=
  L.sides p s c ∪ L.cell p s (middle c)

lemma owner_of (m : x ∈ L.track p s c) : ∃ u, x ∈ L.cell p s u ∧ owner u = c := by
  rcases mem_union.mp m with a|a
  · rcases mem_union.mp a with b|b
    · obtain ⟨i,k,h,_⟩ := L.source_loc b
      exact ⟨i,k,h⟩
    obtain ⟨i,k,h,_⟩ := L.target_loc b
    exact ⟨i,k,h⟩
  exact ⟨_,a,rfl⟩

lemma tracks (c k) (ne : c ≠ k) : Disjoint (L.track p s c) (L.track p s k) := by
  refine disjoint_left.mpr fun x m n => ?_
  obtain ⟨i,a,h⟩ := L.owner_of m
  obtain ⟨j,b,t⟩ := L.owner_of n
  exact ne (h.symm.trans ((congrArg owner (L.label_unique a b)).trans t))

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaOwner

/- Lax983985Proofs.VistaBorders -/
section PartVistaBorders

/- # The endpoints owned by ordinary matching chains exclude the variable boundary -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000

def borders (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) :=
  univ.biUnion (L.sides p s)

lemma panel_source (i : Row d) :
    L.source p s (successor i) = L.cell p s (matching i true) := by
  cases i using Fin.lastCases with
  | last => simp [successor,source]
  | cast k => simp [successor,source]

lemma borders_in {c} (m : x ∈ L.sides p s c) :
    ∃ i, x ∈ L.ports p s i ∧ (i = 0 → x ∈ L.panels p s i) := by
  have m_panel (i : Row d) (h : x ∈ L.panels p s i) :
      ∃ i, x ∈ L.ports p s i ∧ (i = 0 → x ∈ L.panels p s i) :=
    ⟨i,mem_union_right _ h,fun _ => h⟩
  have m_end (k : Fin (count d)) (b : Bool) (h : x ∈ L.cell p s (boundary k.succ b)) :
      x ∈ L.ports p s k.succ ∧ (k.succ = 0 → x ∈ L.panels p s k.succ) := by
    refine ⟨mem_union_left _ ?_,fun e => (Fin.succ_ne_zero _ e).elim⟩
    cases b
    · exact mem_union_left _ h
    exact mem_union_right _ h
  rcases mem_union.mp m with a|a
  · cases c with
    | none => exact m_panel (Fin.last _) (mem_union_right _ a)
    | some i =>
      cases i using Fin.cases with
      | zero =>
        obtain ⟨k,b⟩ := (L.ordinaryEnd_iff false).mp a
        exact ⟨_,m_end k false b⟩
      | succ k =>
        rw [L.after] at a
        exact m_panel k.castSucc (mem_union_right _ a)
  cases c with
  | none =>
    obtain ⟨k,b⟩ := (L.ordinaryEnd_iff true).mp a
    exact ⟨_,m_end k true b⟩
  | some i => exact m_panel i (mem_union_left _ a)

lemma border_sub : L.borders p s ⊆ L.seam p s := by
  intro x h
  obtain ⟨c,_,m⟩ := mem_biUnion.mp h
  obtain ⟨i,l,_⟩ := L.borders_in m
  exact mem_biUnion.mpr ⟨i,mem_univ _,l⟩

lemma zero_disjoint : Disjoint (L.borders p s) (L.ends p s 0) := by
  refine disjoint_left.mpr fun x a b => ?_
  obtain ⟨c,_,m⟩ := mem_biUnion.mp a
  obtain ⟨i,l,h⟩ := L.borders_in m
  have e : i = 0 := by
    by_contra ne
    exact disjoint_left.mp (L.box_disjoint i 0 ne)
      (L.into_box i l) (mem_union_left _ (mem_union_left _ b))
  subst i
  exact disjoint_left.mp (L.panel_clear 0) (mem_union_left _ b) (h rfl)

lemma ends_here (i : Row d) : L.ends p s i ⊆ L.seam p s :=
  fun _ m => mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ m⟩

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaBorders

/- Lax983985Proofs.VistaSeam -/
section PartVistaSeam

/- # All attachment points belong to exactly one of the two families -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000

lemma split_ports : L.seam p s = L.borders p s ∪ L.ends p s 0 := by
  refine Subset.antisymm ?_ (union_subset L.border_sub (L.ends_here _))
  intro x h
  obtain ⟨i,_,l⟩ := mem_biUnion.mp h
  rcases mem_union.mp l with a|a
  · cases i using Fin.cases with
    | zero => exact mem_union_right _ a
    | succ k =>
      refine mem_union_left _ ?_
      rcases mem_union.mp a with l|r
      · have m := (L.ordinaryEnd_iff false).mpr ⟨k,l⟩
        exact mem_biUnion.mpr ⟨some 0,mem_univ _,mem_union_left _ m⟩
      have m := (L.ordinaryEnd_iff true).mpr ⟨k,r⟩
      exact mem_biUnion.mpr ⟨none,mem_univ _,mem_union_right _ m⟩
  refine mem_union_left _ ?_
  rcases mem_union.mp a with l|r
  · exact mem_biUnion.mpr ⟨some i,mem_univ _,mem_union_right _ l⟩
  have m : x ∈ L.source p s (successor i) := by rw [L.panel_source]; exact r
  exact mem_biUnion.mpr ⟨successor i,mem_univ _,mem_union_left _ m⟩

def chainSpace (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) :=
  univ.biUnion (L.track p s)

lemma components : L.chainSpace p s =
    L.borders p s ∪ univ.biUnion (fun i => L.cell p s (middle i)) := by
  ext x
  simp only [chainSpace,borders,mem_union,mem_biUnion,track,mem_univ,true_and]
  grind only

lemma clean : Disjoint (L.chainSpace p s) (L.ends p s 0 ∪ L.rest p s) := by
  refine disjoint_left.mpr fun x h m => ?_
  rcases mem_union.mp m with l|r
  · rw [L.components] at h
    rcases mem_union.mp h with b|b
    · exact disjoint_left.mp L.zero_disjoint b l
    obtain ⟨i,_,u⟩ := mem_biUnion.mp b
    exact disjoint_left.mp (L.off_rows i) (L.into_rows (L.ends_here 0 l)) u
  obtain ⟨c,_,b⟩ := mem_biUnion.mp h
  obtain ⟨u,k,_⟩ := L.owner_of b
  exact disjoint_left.mp (L.rest_apart _) k r

lemma full : L.allRows p s ∪ L.chainSpace p s ∪ L.rest p s = p.addr.chosen j s := by
  rw [L.components,← union_assoc,union_eq_left.mpr (L.border_sub.trans L.into_rows),← L.partition]
  congr 1
  ext x
  simp only [allRows,mem_union,mem_biUnion,mem_univ,true_and,L.box_iff]
  constructor
  · rintro (⟨i,b,m⟩|⟨c,m⟩) <;> exact ⟨_,m⟩
  rintro ⟨(⟨i,b⟩|c),m⟩
  · exact Or.inl ⟨i,b,m⟩
  exact Or.inr ⟨c,m⟩

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaSeam

/- Lax983985Proofs.VistaCellColors -/
section PartVistaCellColors

/- # Splitting the cycle layer between the two boundaries -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)

open Trees
variable {i : Row d} {b : Bool}

/-- Split both the sources and the cycles in two. This gives the
required split at row zero and is harmless on ordinary rows. -/
def color (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) (i : Row d) (x : V) :=
  decide (x ∈ L.cell p s (boundary i true) ∪ L.cell p s (ringHalf i true))

lemma of_boundary (h : x ∈ L.cell p s (boundary i b)) : L.color p s i x = b := by
  cases b
  · have dis : Disjoint (L.cell p s (boundary i false))
        (L.cell p s (boundary i true) ∪ L.cell p s (ringHalf i true)) :=
      disjoint_union_right.mpr ⟨L.apart (by simp [boundary]),L.apart (by simp [boundary,ringHalf])⟩
    exact decide_eq_false (disjoint_left.mp dis h)
  exact decide_eq_true (mem_union_left _ h)

lemma of_half (h : x ∈ L.cell p s (ringHalf i b)) : L.color p s i x = b := by
  cases b
  · have dis : Disjoint (L.cell p s (ringHalf i false))
        (L.cell p s (boundary i true) ∪ L.cell p s (ringHalf i true)) :=
      disjoint_union_right.mpr ⟨L.apart (by simp [boundary,ringHalf]),L.apart (by simp [ringHalf])⟩
    exact decide_eq_false (disjoint_left.mp dis h)
  exact decide_eq_true (mem_union_right _ h)

lemma piece_eq (i : Row d) (b : Bool) :
    piece (L.cycles p s i) (L.color p s i) b = L.cell p s (ringHalf i b) := by
  ext x
  simp only [piece,mem_filter]
  constructor
  · rintro ⟨m,rfl⟩
    rcases mem_union.mp m with h|h <;> rw [L.of_half h] <;> exact h
  intro h
  refine ⟨?_,L.of_half h⟩
  cases b
  · exact mem_union_left _ h
  exact mem_union_right _ h

include pkg cnt in
lemma divide (i : Row d) :
    Division p j s (L.cycles p s i) (2*scale d*width p) (1/4) (L.color p s i) := by
  intro b
  rw [L.piece_eq]
  refine ⟨_,half_width pkg cnt L i b,?_⟩
  linarith only [(half_width pkg cnt L i b).positive pkg]

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaCellColors

/- Lax983985Proofs.VistaRings -/
section PartVistaRings

/- # Choosing paths and cycles for every row simultaneously -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)

open Trees
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000

/-- One family of cycle packings, boundary paths, and shortcuts on
the common assignment. The simultaneous ball bound is retained. -/
structure Rings (J : SimpleGraph V) (p : Plan R orig q (ambient d))
    (s : Draw (Positions p.parts)) (L : Design D) (a : ℕ) where
  row : ∀ i, Trees.Frame Γ J (L.ends p s i) (L.cycles p s i) d a
  certified : ∀ i, (row i).Certified R (2*scale d*width p) (L.color p s i)
  picks : Trees.Frame.Picks row
  degree : ∀ x, ((Trees.Frame.augmented row L.rows picks).neighborSet x).ncard ≤ d+1
  balls : BallCount (Trees.Frame.allSites row L.rows) (Trees.Frame.augmented row L.rows picks)

variable {ρ : ℝ}

include cnt in
theorem rings (all : Facilities J p j s a W F (1/4) ρ) (room : 1 ≤ ρ*scale d) :
    Nonempty (Rings J p s L a) := by
  have lp := all.packets
  have pay : 2*width p ≤ ρ*(2*scale d*width p) := by
    linarith only [mul_le_mul_of_nonneg_right room (positive lp cnt).le]
  obtain ⟨row,c,f,deg,balls⟩ := all.boundaries (Row d) (L.ends p s) (L.cycles p s)
    (fun _ => 2*width p) (fun _ => 2*scale d*width p)
    (fun _ => Bool) (L.color p s) (cycle_width lp cnt L) (ends_width lp cnt L)
    L.by_row (fun _ => pay) (divide lp cnt L) L.rows
  exact ⟨⟨row,c,f,deg,balls⟩⟩

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaRings

/- Lax983985Proofs.VistaOrdinaryRows -/
section PartVistaOrdinaryRows

/- # All ordinary insertions on the chosen layout -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)

open Trees
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
variable {ρ : ℝ}

structure Ordinary (J : SimpleGraph V) (p : Plan R orig q (ambient d))
    (s : Draw (Positions p.parts)) (L : Design D) (a : ℕ) extends Rings J p s L a where
  graph : Row d → SimpleGraph V
  station : ∀ i, Station Γ (graph i) R (signs p.A) (L.cell p s (matching i false))
    (L.cell p s (matching i true)) (L.cycles p s i) (scale d) (scale d^1200*width p) chargeLimit
  insert : ∀ i, ∀ z : (row i).Selection, Inserted (graph i) (L.cell p s (matching i false))
    (L.cell p s (matching i true)) (L.cycles p s i) ((row i).demand z)

include cnt in
theorem ordinary (all : Facilities J p j s a W F (1/4) ρ) (room : 1 ≤ ρ*scale d) :
    Nonempty (Ordinary J p s L a) := by
  obtain ⟨C⟩ := rings cnt L all room
  have lp := all.packets
  have h (i : Row d) := all.stations.1 _ _ _ _ (width p) Bool _ _ (C.certified i)
    (ends_width lp cnt L i) (cycle_width lp cnt L i) (L.by_row i) (by simp)
    (match_width lp cnt L i false) (match_width lp cnt L i true) (L.ordinary_disjoint i)
  choose H good using h
  exact ⟨⟨C,H,fun i => (good i).1,fun i => (good i).2⟩⟩

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaOrdinaryRows

/- Lax983985Proofs.VistaPay -/
section PartVistaPay

/- # Paying for all three kinds of edges at the variable insertion layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Unified Lax983985Proofs.Ten.Returns
namespace Layout
variable {I : Type} {d q h N k n u m : ℕ} {j : Fin q}

open Insertion

variable {D w v : ℝ}

lemma ratios (big : 81 ≤ D) (lo : 1 ≤ D^2401*w) :
    15000 ≤ chargeLimit * w * D^2500 ∧ 103 ≤ ratio * w * D^2500 := by
  have b : 1 ≤ D := by linarith
  have a : (81:ℝ)^10 ≤ D^99 :=
    (pow_le_pow_left₀ (by norm_num) big 10).trans (pow_le_pow_right₀ b (by decide))
  have h : (81:ℝ)^10 ≤ w * D^2500 := by
    rw [show D^2500 = D^2401 * D^99 from pow_add D 2401 99]
    linarith only [mul_le_mul_of_nonneg_right lo (zero_le_one.trans (one_le_pow₀ b : 1 ≤ D^99)),a]
  constructor
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by unfold chargeLimit accuracy; norm_num))
    unfold chargeLimit accuracy; norm_num
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h ratio_pos.le)
  unfold ratio accuracy; norm_num

theorem pay (big : 81 ≤ D) (lo : 1 ≤ D^2401*w) (hi : D^2999*v ≤ 103)
    (nn : 0 ≤ v) :
    v ≤ ratio*w ∧ 50*v + 8100/D^2998 + 1/D^2500 + 1/D^2900 ≤ chargeLimit*w := by
  have b : 1 ≤ D := by linarith
  have dp : 0 < D := by linarith
  have zp : 0 < D^2500 := pow_pos dp _
  obtain ⟨a,c⟩ := ratios big lo
  have cap : v * D^2500 ≤ 103 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b (by decide)) nn).trans hi
  have h : 8100/D^2998 ≤ 8100/D^2500 :=
    div_le_div_of_nonneg_left (by norm_num) zp (pow_le_pow_right₀ b (by decide))
  have e : 1/D^2900 ≤ 1/D^2500 :=
    one_div_le_one_div_of_le zp (pow_le_pow_right₀ b (by decide))
  refine ⟨le_of_mul_le_mul_right (cap.trans c) zp,?_⟩
  have s : v ≤ 103/D^2500 := (le_div_iff₀ zp).mpr cap
  have r : 15000/D^2500 ≤ chargeLimit*w := (div_le_iff₀ zp).mpr a
  have g := one_div_pos.mpr zp
  simp only [div_eq_mul_inv] at s r h e g ⊢
  linarith only [s,r,h,e,g]

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaPay

/- Lax983985Proofs.VistaMatchedRoots -/
section PartVistaMatchedRoots

/- # The paired ordinary roots have exactly one temporary incidence each -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Access
open Roles
variable {V : Type} {A Q₁ : Finset V}

/-- One endpoint on each shore per marked link, with no repetitions
among endpoints. The two maps are oriented positive to negative. -/
structure MatchedRoots (A Q : Finset V) where
  Index : Type
  fin : Fintype Index
  left : Index → V
  right : Index → V
  l_one : Function.Injective left
  r_one : Function.Injective right
  pos : ∀ i, left i ∈ A
  neg : ∀ i, right i ∉ A
  all : ∀ x, x ∈ Q ↔ (∃ i, left i = x) ∨ (∃ i, right i = x)

attribute [instance] MatchedRoots.fin

namespace MatchedRoots
variable (M : MatchedRoots A Q₁)

lemma different (i j) : M.left i ≠ M.right j := by
  intro e
  exact M.neg j (e ▸ M.pos i)

lemma union : Q₁ = univ.image M.left ∪ univ.image M.right := by
  ext y; simp [M.all]

lemma dis : Disjoint (univ.image M.left) (univ.image M.right) := by
  refine disjoint_left.mpr fun x l r => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp l
  obtain ⟨j,_,e⟩ := mem_image.mp r
  exact M.different _ _ e.symm

include M in
lemma even : Even Q₁.card := by
  rw [M.union,card_union_of_disjoint M.dis,card_image_of_injective _ M.l_one,
    card_image_of_injective _ M.r_one]
  exact ⟨_,rfl⟩

lemma cross (i) : signs A (M.left i) = - signs A (M.right i) := by
  simp [signs,M.pos i,M.neg i]

lemma count (x : V) :
    Charges.incidence M.left M.right x = if x ∈ Q₁ then 1 else 0 := by
  unfold Charges.incidence
  rw [sum_add_distrib]
  by_cases hx : x ∈ Q₁
  · rw [if_pos hx]
    rcases (M.all x).mp hx with ⟨i,rfl⟩|⟨i,rfl⟩
    · simp [M.l_one.eq_iff,fun j => (M.different i j).symm]
    simp [M.r_one.eq_iff,fun j => M.different j i]
  have h := not_or.mp (mt (M.all x).mpr hx)
  simp [hx,not_exists.mp h.1,not_exists.mp h.2]

end MatchedRoots

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaMatchedRoots

/- Lax983985Proofs.VistaTemporary -/
section PartVistaTemporary

/- # Counting both types of temporary edges -/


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
namespace Access
variable {i : Fin q}
namespace Star
variable {Q₁ : Finset V} (E : Star p j s i) (M : MatchedRoots p.A Q₁)

def first : Option M.Index → V := fun i => i.elim E.x M.left
def last : Option M.Index → V := fun i => i.elim E.y M.right

lemma opposite (i : Option M.Index) :
    signs p.A (first E M i) = -signs p.A (last E M i) := by
  cases i with
  | some k => exact M.cross k
  | none =>
    have l : E.x ∈ p.A := (mem_filter.mp E.left).1
    have r : E.y ∉ p.A := mem_compl.mp (mem_filter.mp E.right).1
    change signs p.A E.x = -signs p.A E.y
    simp [signs,l,r]

lemma pair_one (x : V) :
    ((if E.x = x then 1 else 0) + (if E.y = x then 1 else 0) : ℝ) =
      if x ∈ E.pair then 1 else 0 := by
  have := E.ne
  simp only [Star.pair,mem_insert,mem_singleton]
  split_ifs <;> grind

lemma temporary (dis : Disjoint Q₁ E.pair) (x : V) :
    Charges.incidence (first E M) (last E M) x =
      if x ∈ Q₁ ∪ E.pair then 1 else 0 := by
  unfold Charges.incidence
  rw [Fintype.sum_option]
  change ((if E.x = x then 1 else 0) + (if E.y = x then 1 else 0) : ℝ) +
    Charges.incidence M.left M.right x = _
  rw [pair_one E,M.count]
  by_cases h : x ∈ Q₁
  · simp [h,disjoint_left.mp dis h]
  simp [h]

end Star

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaTemporary

/- Lax983985Proofs.VistaAccount -/
section PartVistaAccount

/- # One extra incidence at each root completes the degree count -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {C : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V}  {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
namespace Access
variable {i : Fin q}
namespace TableOfBands
open Branches Trees
variable {D : TableOfBands j d}
namespace Assignment
variable {A : Assignment J p j s D a} {Q₀ : Finset V} {b c : Bool}
namespace Run
open Charges Insertion
variable (E : Star p j s (D.idx true)) (M : MatchedRoots p.A Q₀)
  (N₀ : A.Run (Q₀ ∪ E.pair))

theorem completed (h : A.Eligible Q₀) (state : ↥(Q₀ ∪ E.pair) → Bool) :
    Completion (N₀.network state) N₀.vertices (signs p.A) (E.first M) (E.last M) := by
  refine ⟨?_,E.opposite M,?_⟩
  · intro x y e
    have cross := p.table.side x y (N₀.sub state e)
    by_cases m : y ∈ p.A
    · have n := (p.table.side _ _ (N₀.sub state e).symm).mp m
      simp [signs,m,n]
    simp [signs,m,cross.mpr m]
  intro x
  rw [N₀.degree,E.temporary M (A.star_disjoint E h)]
  by_cases k : x ∈ Q₀ ∪ E.pair
  · rw [if_pos k,if_pos k,if_pos (N₀.includes k)]
    norm_num
  rw [if_neg k,if_neg k]
  split <;> norm_num

end Run

end Assignment

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaAccount

/- Lax983985Proofs.VistaSettle -/
section PartVistaSettle

/- # The marked and special costs suffice to absorb the unused reserve -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {C : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V}  {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
namespace Access
variable {i : Fin q}
namespace TableOfBands
open Branches Trees
variable {D : TableOfBands j d}
namespace Assignment
variable {A : Assignment J p j s D a} {Q₀ : Finset V} {b c : Bool}
namespace Run
open Charges Insertion
variable (E : Star p j s (D.idx true)) (M : MatchedRoots p.A Q₀)
  (N₀ : A.Run (Q₀ ∪ E.pair))

include pkg cnt in
lemma fee (state : ↥(Q₀ ∪ E.pair) → Bool) (f : V → ℝ) (hf : Binary f) :
    edgeCost (N₀.network state) (R.avg f) ≤ 2*(8100 / scale d^2998)*R.energy f := by
  have dp : 0 < scale d := by linarith only [pkg.2.2.2.1.big]
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [N₀.variation pkg cnt state f hf]

include pkg cnt prep in
theorem cheap (h : A.Eligible Q₀) (sub : D.reserve p s ⊆ S)
    (marked : ∀ f, Binary f → extras M.left M.right (R.avg f) ≤ α*R.energy f)
    (room : 50*v + 8100 / scale d^2998 + α + Six.priceAt d 2900 ≤ chargeLimit*w) :
    Cheap R (signs p.A) S N₀.vertices v w := by
  let state := fun _ : ↥(Q₀ ∪ E.pair) => false
  exact cheap_of_parts (N₀.reserved.trans sub) (completed E M N₀ h state)
    (fee pkg cnt E N₀ state) marked (fun f hf => prep.special f hf E.x E.y) room

end Run

end Assignment

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaSettle

/- Lax983985Proofs.VistaAbsorb -/
section PartVistaAbsorb

/- # The variable insertion graph works for every affordable choice of marks and subsequent network -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)

attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Trees Charges TableOfBands
variable {ρ : ℝ}

/-- This budget is deliberately weaker than the one aimed at by the
flag tests. It does not mention any graph chosen for access. -/
def Affordable {A Q : Finset V} (M : MatchedRoots A Q) (R : Weight V) (d : ℕ) :=
  ∀ f, Binary f → extras M.left M.right (R.avg f) ≤ 1 / scale d^2500 * R.energy f

structure Variable (J : SimpleGraph V) (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts))
    (L : Design D) (a : ℕ) where
  graph : SimpleGraph V
  station : Station Γ graph R (signs p.A) (L.cell p s (boundary 0 false))
    (L.cell p s (boundary 0 true)) (L.rest p s) (scale d) (width p) chargeLimit
  insert : ∀ (A : Assignment J p j s D a)
      (E : Star p j s (D.idx true)) (Q : Finset V) (M : MatchedRoots p.A Q),
    A.Eligible Q → Affordable M R d → ∀ N : A.Run (Q ∪ E.pair),
      Inserted graph (L.cell p s (boundary 0 false)) (L.cell p s (boundary 0 true))
        (L.rest p s) (Charges.rest N.vertices)

include cnt prep in
theorem variable_layer (all : Facilities J p j s a W F (1/4) ρ) :
    Nonempty (Variable J p s L a) := by
  have lp := all.packets
  have b := rest_band lp cnt L
  obtain ⟨thin,room⟩ := pay lp.2.2.2.1.big (width_lower lp cnt) (rest_bound lp cnt L)
    (b.positive lp).le
  obtain ⟨K,st,ins⟩ := all.stations.2 _ _ _ _ _ b (boundary_width lp cnt L 0 false)
    (boundary_width lp cnt L 0 true) L.variable_disjoint thin
  refine ⟨⟨K,st,?_⟩⟩
  intro A E Q M h cost N
  apply ins
  exact Assignment.Run.cheap (α := 1 / scale d^2500) (v := rateOf p j L.unused)
    (w := width p) lp cnt prep E M N h L.covers cost room

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaAbsorb

/- Lax983985Proofs.VistaMakeProposal -/
section PartVistaMakeProposal

/- # Supplying a matching step from a pair of equal width bands -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Chains

lemma signs_opposite (p : Plan R orig q (ambient d)) : Opposite Γ (signs p.A) := by
  intro x y e
  have h := p.table.side x y e
  by_cases m : y ∈ p.A
  · simp [signs,m,(p.table.side y x e.symm).mp m]
  simp [signs,m,h.mpr m]

def prepare (pkg : Packets J d a p j s W F) (prep : Seven.Prepared G Γ J orig Z R d n)
    (l : Band p j s S t) (r : Band p j s T t) (dis : Disjoint S T) :
    Proposal Γ R (signs p.A) S T a d (scale d) (ambient d) t :=
  ⟨dis,prep.metric,prep.low,pkg.base_rate,(l.mixed r).layer pkg,(r.mixed l).layer pkg,
    signs_opposite p⟩

end Chains

end Lax983985Proofs.Ten.Layers
end

end PartVistaMakeProposal

/- Lax983985Proofs.VistaPipeline -/
section PartVistaPipeline

/- # Simultaneous layout for all ordinary and variable links -/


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
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable (L : Design D)

attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Chains Trees

/-- All class sets, cycle choices, insertion graphs and matching
batches are fixed before sampling any matching or selecting any root. -/
structure Pipeline (J : SimpleGraph V) (p : Plan R orig q (ambient d))
    (s : Draw (Positions p.parts)) (L : Design D) (a : ℕ) where
  fixed : Ordinary J p s L a
  flexible : Variable J p s L a
  first : ∀ c, Proposal Γ R (signs p.A) (L.source p s c) (L.cell p s (middle c))
    a d (scale d) (ambient d) (scale d^1200*width p)
  last : ∀ c, Proposal Γ R (signs p.A) (L.cell p s (middle c)) (L.target p s c)
    a d (scale d) (ambient d) (scale d^1200*width p)

variable {ρ : ℝ}

include cnt prep in
theorem pipeline (all : Facilities J p j s a W F (1/4) ρ) (room : 1 ≤ ρ*scale d) :
    Nonempty (Pipeline J p s L a) := by
  obtain ⟨O⟩ := ordinary cnt L all room
  obtain ⟨V₀⟩ := variable_layer cnt prep L all
  have b := all.packets
  exact ⟨⟨O,V₀,fun c => Chains.prepare b prep (source_band b cnt L c)
    (middle_width b cnt L c) (L.first_clear c),fun c => Chains.prepare b prep
      (middle_width b cnt L c) (target_band b cnt L c) (L.last_clear c)⟩⟩

namespace Pipeline
variable {L : Design D} (P : Pipeline J p s L a)

structure Choices (P : Pipeline J p s L a) where
  first : ∀ c, (P.first c).Choice
  last : ∀ c, (P.last c).Choice

/-- Nonemptiness here imposes no restriction on short returns. -/
theorem choices : Nonempty P.Choices :=
  ⟨⟨fun c => Classical.choice (P.first c).choose,fun c => Classical.choice (P.last c).choose⟩⟩

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaPipeline

/- Lax983985Proofs.VistaManyProfiles -/
section PartVistaManyProfiles

/- # Combining disjoint graph profiles over finitely many layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

namespace Profile

variable [Fintype I] {part : I → SimpleGraph V} {cells ends : I → Finset V}

lemma many (h : ∀ i, Profile Γ (part i) (cells i) (ends i))
    (diff : ∀ i j, i ≠ j → Disjoint (cells i) (cells j)) :
    Profile Γ (Trees.unite part) (univ.biUnion cells) (univ.biUnion ends) := by
  refine ⟨Trees.unite_sub (fun i => (h i).sub),?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,u⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨_,hi,(h i).roots u⟩
  intro x
  by_cases m : x ∈ univ.biUnion cells
  · obtain ⟨i,hi,u⟩ := mem_biUnion.mp m
    have eq (j : I) (v : x ∈ cells j) : i = j := by
      by_contra ne
      exact disjoint_left.mp (diff i j ne) u v
    have same : (Trees.unite part).neighborSet x = (part i).neighborSet x := by
      ext y
      constructor
      · rintro ⟨j,e⟩
        have := eq j ((h j).inside e)
        subst j; exact e
      exact fun e => ⟨i,e⟩
    have right : x ∈ univ.biUnion ends ↔ x ∈ ends i := by
      constructor
      · intro a
        obtain ⟨j,_,v⟩ := mem_biUnion.mp a
        rw [eq j ((h j).roots v)]
        exact v
      exact fun a => mem_biUnion.mpr ⟨i,hi,a⟩
    rw [same,(h i).degree,if_pos m,if_pos u]
    simp only [right]
  have no : (Trees.unite part).neighborSet x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨i,e⟩
    exact m (mem_biUnion.mpr ⟨i,mem_univ _,(h i).inside e⟩)
  have out : x ∉ univ.biUnion ends := by
    intro a
    obtain ⟨i,hi,v⟩ := mem_biUnion.mp a
    exact m (mem_biUnion.mpr ⟨i,hi,(h i).roots v⟩)
  rw [no,Set.ncard_empty,if_neg out,if_neg m]

end Profile

end Mesh

end Lax983985Proofs.Ten.Layers
end

end PartVistaManyProfiles

/- Lax983985Proofs.VistaChainEdges -/
section PartVistaChainEdges

/- # The chosen matchings form chains with all their internal degrees equal to two -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

abbrev segment (c : Option (Row d)) := (C.first c).edges ⊔ (C.last c).edges
def chains := Trees.unite C.segment

lemma chain_profile : Profile Γ C.chains (L.chainSpace p s) (L.borders p s) :=
  Profile.many (fun c => joined (C.first c).across (C.last c).across (L.columns c)) L.tracks

lemma cross (e : C.chains.Adj x y) : x ∉ L.allRows p s ∨ y ∉ L.allRows p s := by
  obtain ⟨i,h|h⟩ := e
  · rcases (C.first i).across.cross h with a|a
    · exact Or.inr (disjoint_right.mp (L.off_rows i) a.2)
    exact Or.inl (disjoint_right.mp (L.off_rows i) a.1)
  rcases (C.last i).across.cross h with a|a
  · exact Or.inl (disjoint_right.mp (L.off_rows i) a.1)
  exact Or.inr (disjoint_right.mp (L.off_rows i) a.2)

lemma forward {i} (a : x ∈ L.source p s i ∪ L.cell p s (middle i)) :
    ∃ y ∈ L.target p s i, C.chains.Reachable x y := by
  obtain ⟨y,m,e⟩ := advance (C.first i).across (C.last i).across a
  exact ⟨y,m,e.mono (fun _ _ h => ⟨i,h⟩)⟩

end Choices

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaChainEdges

/- Lax983985Proofs.VistaStageTrial -/
section PartVistaStageTrial

/- # Both matchings of every chain belong to the same stage -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaStageTrial

/- Lax983985Proofs.VistaRowGraph -/
section PartVistaRowGraph

/- # The degrees contributed by the boundary paths and the inserted paths in one row -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

end Lax983985Proofs.Ten.Layers
end

end PartVistaRowGraph

/- Lax983985Proofs.VistaAdvance -/
section PartVistaAdvance

/- # From an insertion step one reaches a position or the next matching -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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
    rw [Trees.Frame.demand,if_pos b] at k
    have t := Set.ncard_le_ncard (show ({x}:Set V) ⊆ G.neighborSet y from
      Set.singleton_subset_iff.mpr e.symm)
    rw [Set.ncard_singleton,k] at t
    omega
  rcases from_inner F z h m.1 nc with y'|⟨w,r,f⟩
  · exact ⟨y,mem_union_right _ y',e.reachable⟩
  exact ⟨w,mem_union_left _ r,e.reachable.trans f.reachable⟩

end Row

end Mesh

end Lax983985Proofs.Ten.Layers
end

end PartVistaAdvance

/- Lax983985Proofs.VistaRowEdges -/
section PartVistaRowEdges

/- # The actual row edges have all positions and attachment points as endpoints -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaRowEdges

/- Lax983985Proofs.VistaCatalog -/
section PartVistaCatalog

/- # The graph and labels of the disjoint cycles in all rows -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaCatalog

/- Lax983985Proofs.VistaHalves -/
section PartVistaHalves

/- # Two matchings on a bipartite graph of degree two -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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
  rw [eq,h.degree,m.degree,if_neg (Finset.notMem_empty x)] at b
  by_cases t : x ∈ S
  · simp only [if_pos t] at b ⊢
    omega
  · simp only [if_neg t] at b ⊢
    omega

end Mesh

end Lax983985Proofs.Ten.Layers
end

end PartVistaHalves

/- Lax983985Proofs.VistaReplace -/
section PartVistaReplace

/- # Cutting disjoint edges and attaching two prescribed roots per cut -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

end Lax983985Proofs.Ten.Layers
end

end PartVistaReplace

/- Lax983985Proofs.VistaCutEnds -/
section PartVistaCutEnds

/- # Local neighbors at every new root and every cut point -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

end Lax983985Proofs.Ten.Layers
end

end PartVistaCutEnds

/- Lax983985Proofs.VistaCutDegrees -/
section PartVistaCutDegrees

/- # Cutting changes precisely the degrees of the added roots -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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
    rw [none,Set.ncard_empty,if_pos q,C.leaves h away ⟨x,q⟩,Set.ncard_singleton]
  rw [if_neg q,add_zero]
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaCutDegrees

/- Lax983985Proofs.VistaCutEscape -/
section PartVistaCutEscape

/- # Every position on a cut link can reach an attached root -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

end Lax983985Proofs.Ten.Layers
end

end PartVistaCutEscape

/- Lax983985Proofs.TenEscape -/
section PartTenEscape

/- # In a graph of maximum degree two, escape to an endpoint rules out every cycle -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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
      rw [if_neg out] at ge
      split at ge <;> omega
    exact ⟨inU,Set.eq_of_subset_of_ncard_le sub (by rw [deg,needed,if_pos inU,two])⟩
  obtain ⟨y,hy,r⟩ := escape v (inner v p.start_mem_support).1
  have close (x y) (hx : x ∈ p.support) (e : G.Adj x y) : y ∈ p.support := by
    have adj : y ∈ p.toSubgraph.neighborSet x := by rw [(inner x hx).2]; exact e
    exact Walk.mem_support_of_adj_toSubgraph (show p.toSubgraph.Adj x y from adj).symm
  have hit := reachable_closed (fun x => x ∈ p.support) p.start_mem_support close r
  exact Set.disjoint_left.mp sep (inner y hit).1 hy

end Lax983985Proofs.Ten.Phase
end

end PartTenEscape

/- Lax983985Proofs.VistaCutForest -/
section PartVistaCutForest

/- # The cut forest, with positions and new roots as its endpoints -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

end Lax983985Proofs.Ten.Layers
end

end PartVistaCutForest

/- Lax983985Proofs.VistaSecond -/
section PartVistaSecond

/- # Each path endpoint has a different endpoint in the same component -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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
    rw [deg,h.degree,if_pos (show i.val ∈ T from a)]
    exact odd_one
  obtain ⟨j,ne,k⟩ := (G.induce B).exists_ne_odd_degree_of_exists_odd_degree i odd
  refine ⟨j.val,?_,fun e => ne (Subtype.ext e.symm),j.property⟩
  rw [deg,h.degree] at k
  by_contra no
  rw [if_neg no] at k
  rcases k with ⟨t,h⟩
  split at h <;> omega

end Profile

end Mesh

end Lax983985Proofs.Ten.Layers
end

end PartVistaSecond

/- Lax983985Proofs.VistaSaturated -/
section PartVistaSaturated

/- # A path between two endpoints is the entire component -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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
    rw [if_pos k,if_pos inT]
  rw [if_neg k]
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
  rw [trace_degree _ q.property ne hit,h.degree,if_pos m] at b
  split at b
  · exact Or.resolve_left (by assumption) diff.symm
  contradiction

end Profile

end Mesh

end Lax983985Proofs.Ten.Layers
end

end PartVistaSaturated

/- Lax983985Proofs.VistaMate -/
section PartVistaMate

/- # The endpoint involution of the physical link graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

end Lax983985Proofs.Ten.Layers
end

end PartVistaMate

/- Lax983985Proofs.TenWords -/
section PartTenWords

/- # Finite binary decision strings -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenWords

/- Lax983985Proofs.TenSystem -/
section PartTenSystem

/- # Positions with their cycle labels, links, and two cycle matchings -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenSystem

/- Lax983985Proofs.TenTrip -/
section PartTenTrip

/- # Returns with one or two cycle edges between links -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenTrip

/- Lax983985Proofs.VistaTurns -/
section PartVistaTurns

/- # The induced phase system on the cycle positions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

end Lax983985Proofs.Ten.Layers
end

end PartVistaTurns

/- Lax983985Proofs.VistaAlternate -/
section PartVistaAlternate

/- # The two turns at every position are distinct involutions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}

lemma Profile.singleton (m : Profile Γ G S S) (i : ↥S) : G.Adj i.val (m.mate i).val := by
  have one : (G.neighborSet i.val).ncard = 1 := by rw [m.degree,if_pos i.property]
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaAlternate

/- Lax983985Proofs.VistaRotations -/
section PartVistaRotations

/- # Cycle lengths and alternating matchings for the assembled rows -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

lemma rotations_edge (i : ↥P.positions) (b : Bool) :
    P.ringGraph.Adj i.val (P.rotations.turn b i).val :=
  P.alternating.choose_spec.2 i b

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaRotations

/- Lax983985Proofs.VistaEncode -/
section PartVistaEncode

/- # Numbering cycles while retaining the actual turns -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaEncode

/- Lax983985Proofs.VistaRowEnds -/
section PartVistaRowEnds

/- # Row positions avoid the attachment points and boundary paths do not join two sources -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaRowEnds

/- Lax983985Proofs.VistaVariablePiece -/
section PartVistaVariablePiece

/- # The final insertion only uses the unoccupied reserve -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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
  · rw [h.outer _ m,if_pos m]
  rw [if_neg m]
  by_cases n : x ∈ U
  · rw [h.amount x n]
    by_cases k : x ∈ Z
    · have out : x ∉ (A ∪ B) ∪ (U \ Z) :=
        fun v => (mem_sdiff.mp ((mem_union.mp v).resolve_left m)).2 k
      rw [Charges.rest,if_pos k,if_neg out]
    have a : x ∈ (A ∪ B) ∪ (U \ Z) := mem_union_right _ (mem_sdiff.mpr ⟨n,k⟩)
    rw [Charges.rest,if_neg k,if_pos a]
  have b : x ∉ (A ∪ B) ∪ (U \ Z) := by
    intro k
    exact n (mem_sdiff.mp ((mem_union.mp k).resolve_left m)).1
  rw [h.inactive x m n,Set.ncard_empty,if_neg b]

omit [Fintype V] in
lemma variable_exit (m : x ∈ U \ Z) : ∃ y ∈ B, G.Adj x y := by
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  have two : Charges.rest Z x = 2 := by simp [Charges.rest,b]
  obtain ⟨z,_,y,k,eq⟩ := h.through x a two
  exact ⟨y,k,show y ∈ G.neighborSet x by rw [eq]; simp⟩

end Mesh

end Lax983985Proofs.Ten.Layers
end

end PartVistaVariablePiece

/- Lax983985Proofs.VistaFilled -/
section PartVistaFilled

/- # Instantiating the variable insertion after any eligible network -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaFilled

/- Lax983985Proofs.VistaParallel -/
section PartVistaParallel

/- # Combining two degree profiles on disjoint supports -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

end Lax983985Proofs.Ten.Layers
end

end PartVistaParallel

/- Lax983985Proofs.VistaStitch -/
section PartVistaStitch

/- # Gluing the chosen chains, row edges and variable edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaStitch

/- Lax983985Proofs.VistaLinkDegree -/
section PartVistaLinkDegree

/- # Exact degrees of the entire physical link graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaLinkDegree

/- Lax983985Proofs.VistaFindEnd -/
section PartVistaFindEnd

/- # Following a boundary path or a pair of matchings to an endpoint -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaFindEnd

/- Lax983985Proofs.VistaReachRows -/
section PartVistaReachRows

/- # Reverse induction along the chain order -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaReachRows

/- Lax983985Proofs.VistaEndAtPosition -/
section PartVistaEndAtPosition

/- # Every component of the assembled link graph contains a cycle position -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaEndAtPosition

/- Lax983985Proofs.VistaAcyclic -/
section PartVistaAcyclic

/- # From the degree profile and component endpoints to a forest -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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
  acyclic := Lax983985Proofs.Ten.Phase.acyclic_of_escape h.needed_degrees
    (Set.disjoint_left.mpr fun _ a b => a.2 b) (fun x hx => esc x hx.1)

end Profile

end Mesh

end Lax983985Proofs.Ten.Layers
end

end PartVistaAcyclic

/- Lax983985Proofs.VistaLinkForest -/
section PartVistaLinkForest

/- # The actual link graph is a forest before the cuts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaLinkForest

/- Lax983985Proofs.TenSpeed -/
section PartTenSpeed

/- # Explicit exponential bounds for missing one mark in every block -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenSpeed

/- Lax983985Proofs.TenFront -/
section PartTenFront

/- # Counting forward arms by full blocks and a prescribed last label -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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
  | h n ih =>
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

end Lax983985Proofs.Ten.Phase
end

end PartTenFront

/- Lax983985Proofs.TenBack -/
section PartTenBack

/- # Reversing a walk at a fixed position and accounting for its missing first link -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenBack

/- Lax983985Proofs.TenRear -/
section PartTenRear

/- # Counting backward arms and conditioning on the opposite cycle -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenRear

/- Lax983985Proofs.TenArms -/
section PartTenArms

/- # Counting both arms from a decision with a common endpoint label -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenArms

/- Lax983985Proofs.TenTrace -/
section PartTenTrace

/- # Events that prescribe one matching choice on each visited cycle -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Seven.Marks Lax983985Proofs.Six.Cuts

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

end Lax983985Proofs.Ten.Phase
end

end PartTenTrace

/- Lax983985Proofs.TenRooted -/
section PartTenRooted

/- # Covering label-simple returns by pairs of arms at a prescribed decision -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenRooted

/- Lax983985Proofs.TenThrough -/
section PartTenThrough

/- # Summing over positions of one cycle and all indices of a decision -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenThrough

/- Lax983985Proofs.TenRate -/
section PartTenRate

/- # Cycle bit charges for h at least eight -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenRate

/- Lax983985Proofs.TenSeries -/
section PartTenSeries

/- # An explicit finite bound on the length-weighted exponential series -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenSeries

/- Lax983985Proofs.TenExpense -/
section PartTenExpense

/- # Including the exponential penalty from the weighted local lemma -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenExpense

/- Lax983985Proofs.TenBits -/
section PartTenBits

/- # Exact per-label charge for a fixed length of prescribed returns -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


open Lax983985Proofs.Nine Lax983985Proofs.Selection Lax983985Proofs.Seven.Marks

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

end Lax983985Proofs.Ten.Phase
end

end PartTenBits

/- Lax983985Proofs.TenClean -/
section PartTenClean

/- # Trimming a repeated cycle and proving the surviving walks are all short -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenClean

/- Lax983985Proofs.TenMatch -/
section PartTenMatch

/- # The matching criterion for every finite system satisfying the distinct-label condition -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

variable {X C : Type} (S : System X C) {h n i j : ℕ} {x : X} {l u v : List Bool}


open Lax983985Proofs.Nine Lax983985Proofs.Selection Lax983985Proofs.Seven.Marks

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

variable [UseChoices] in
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

end Lax983985Proofs.Ten.Phase
end

end PartTenMatch

namespace Lax983985Proofs
open scoped Classical

class UseCycles : Prop where
  apply : ∀ {X C : Type} (S : Ten.Phase.System X C) {h : ℕ} [Fintype X] [Fintype C],
    8 ≤ h → S.Hits h → S.Tree h → S.Short h → ∃ z : C → Bool, S.Clear z

end Lax983985Proofs

/- Lax983985Proofs.TenFollow -/
section PartTenFollow

/- # Clear matching choices force every orbit to hit a marked link -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenFollow

/- Lax983985Proofs.TenLayout -/
section PartTenLayout

/- # Adding one of the two given matchings on each cycle of positions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

open SimpleGraph Lax983985Proofs.Six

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
  · rw [if_pos h]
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
    rw [eq,Set.ncard_empty,if_neg h]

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

end Lax983985Proofs.Ten.Phase
end

end PartTenLayout

/- Lax983985Proofs.TenForest -/
section PartTenForest

/- # The alternating choices give a path cover on the original selected locations -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

open SimpleGraph Lax983985Proofs.Six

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

variable [UseCycles] in
include D in
theorem forest [Fintype X] {h : ℕ} (big : 8 ≤ h) (hits : S.Hits h)
    (tree : S.Tree h) (short : S.Short h) : Nonempty (Forest G U Q) := by
  obtain ⟨z,clear⟩ := UseCycles.apply S big hits tree short
  exact ⟨D.finish clear⟩

end Layout

end Lax983985Proofs.Ten.Phase
end

end PartTenForest

namespace Lax983985Proofs
open scoped Classical

class UseCover : Prop where
  apply : ∀ {X C W : Type} {S : Ten.Phase.System X C} {G : SimpleGraph W} {U Q : Set W}
    (_D : Ten.Phase.Layout S G U Q) [Fintype C] [Fintype W] [Fintype X] {h : ℕ},
    8 ≤ h → S.Hits h → S.Neighbors → S.NoReturns (32*h) → S.Short h →
    Nonempty (Six.Forest G U Q)

end Lax983985Proofs

/- Lax983985Proofs.TenSimple -/
section PartTenSimple

/- # Distinct-link exclusions already rule out all short returns -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenSimple

/- Lax983985Proofs.TenTree -/
section PartTenTree

/- # A single family of forbidden returns implies injective labels on the whole tree -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Phase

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

end Lax983985Proofs.Ten.Phase
end

end PartTenTree

/- Lax983985Proofs.VistaPhaseCover -/
section PartVistaPhaseCover

/- # Reducing the actual root cover to exclusion and hitting -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

variable [UseCover] in
include away esc in
theorem cover [Fintype I] (big : 8 ≤ k)
    (avoid : (C.system h R).NoReturns (32*k)) (hits : (C.system h R).Hits k)
    (short : (C.system h R).Short k) : Nonempty (RootCover Γ (S : Set V) (Q : Set V)) := by
  obtain ⟨F⟩ := UseCover.apply (C.layout h R away esc big avoid) big hits
    (C.neighbors h R) avoid short
  exact ⟨⟨F.paths,F.allowed,F.degree,F.escapes⟩⟩

end Cuts

end Mesh

end Lax983985Proofs.Ten.Layers
end

end PartVistaPhaseCover

/- Lax983985Proofs.VistaLinkCover -/
section PartVistaLinkCover

/- # The concrete link graph and its final cover criterion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

variable [UseCover] in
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaLinkCover

/- Lax983985Proofs.VistaPushCover -/
section PartVistaPushCover

/- # Projecting the ordinary cover and separating the omitted original -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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
    rw [image_zero f C.allowed onS hit,needed,if_neg hu,if_neg hq]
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaPushCover

/- Lax983985Proofs.VistaMapSites -/
section PartVistaMapSites

/- # Disjointness of all projected sites and identification of the projected roots -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

end Lax983985Proofs.Ten.Layers
end

end PartVistaMapSites

/- Lax983985Proofs.VistaMapEdges -/
section PartVistaMapEdges

/- # Separating projected path edges, switch states and any later cover -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

end Lax983985Proofs.Ten.Layers
end

end PartVistaMapEdges

/- Lax983985Proofs.VistaMapDegrees -/
section PartVistaMapDegrees

/- # Degree and reachability in the projected graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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
  rw [needed,if_neg n,if_neg notR,add_zero]
  rw [mapped_site] at h
  obtain ⟨x,h,rfl⟩ := h
  rw [skel,image_degree φ E.cables.sub (supported E) inj (contains E i h),E.on_site h]
  simp only [mapped_term E φ inj h]

lemma off_site (h : ∀ i, u ∉ (mapped E φ inj i).site) :
    ((skel E φ).neighborSet u).ncard + needed (used E φ)ᶜ (φ '' (startSet root:Set V)) u = 2 := by
  by_cases active : u ∈ used E φ
  · have n : u ∉ (used E φ)ᶜ := fun m => m active
    rw [needed,if_neg n]
    obtain ⟨x,hx,rfl⟩ := active
    have no : x ∉ sites sw := by
      intro k
      obtain ⟨i,l⟩ := (sites_iff sw).mp k
      exact h i ⟨x,l,rfl⟩
    rw [skel,image_degree φ E.cables.sub (supported E) inj hx,E.off_site no,
      if_pos (show x ∈ E.used from hx)]
    by_cases m : x ∈ startSet root
    · rw [if_pos m,if_pos ((in_roots E φ inj hx).mpr m)]
    rw [if_neg m,if_neg (mt (in_roots E φ inj hx).mp m)]
  rw [skel,image_zero φ E.cables.sub (supported E) active,needed,
    if_pos (show u ∈ (used E φ)ᶜ from active),zero_add]

lemma meets (h : u ∉ (used E φ)ᶜ) :
    ∃ i, ∃ v ∈ (mapped E φ inj i).site, (skel E φ).Reachable u v := by
  have m : u ∈ used E φ := by simpa using h
  obtain ⟨x,hx,rfl⟩ := m
  obtain ⟨i,y,k,p⟩ := E.access hx
  exact ⟨i,φ y,⟨y,k,rfl⟩,image_reach φ E.cables.sub p⟩

lemma linked (a b : I) :
    Relation.ReflTransGen (Lax983985Proofs.Linked (mapped E φ inj) (skel E φ)) a b := by
  have h := D.linked E.covers a b
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨x,m,y,n,p⟩ := e
    exact ih.tail ⟨φ x,⟨x,m,rfl⟩,φ y,⟨y,n,rfl⟩,image_reach φ E.cables.sub p⟩

end Transport

end Projection

end Lax983985Proofs.Ten.Layers
end

end PartVistaMapDegrees

/- Lax983985Proofs.VistaMapFrame -/
section PartVistaMapFrame

/- # From the actual projected network to a Hamilton cycle given a root cover -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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
  let F : Lax983985Proofs.Frame K I :=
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

end Transport

end Projection

end Lax983985Proofs.Ten.Layers
end

end PartVistaMapFrame

/- Lax983985Proofs.VistaImplication -/
section PartVistaImplication

/- # From the two projected covers to a network in the original graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

/-- Combine a network on the location graph with both covers. The ordinary cover can live on the larger graph Γ. -/
theorem assemble_cover [Fintype W] (sub : G ≤ Γ) (orig : Γ →g K)
    (inc : (E.used:Set V) ⊆ A) (one : Set.InjOn orig A)
    (eq : (startSet root:Set V) = Q ∪ P) (dis : Disjoint Q P)
    (special : RootCover K (orig '' A)ᶜ (orig '' P))
    (cover : RootCover Γ (A \ (E.used:Set V)) Q) : Assembled K := by
  let φ : G →g K := ⟨orig,fun e => orig.map_rel (sub e)⟩
  have frame := ordinary E φ inc one eq dis special
  have all : (A \ (E.used:Set V)) ∪ Q ⊆ A := by
    rintro x (h|h)
    · exact h.1
    have m : x ∈ (startSet root:Set V) := by rw [eq]; exact Or.inl h
    exact inc (E.includes m)
  obtain ⟨C⟩ := push_cover cover orig all one
  exact frame.assemble C

end Transport

end Projection

end Lax983985Proofs.Ten.Layers
end

end PartVistaImplication

/- Lax983985Proofs.VistaTurn -/
section PartVistaTurn

/- # The cover proposition suffices once the special roots have been chosen -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

variable [UseExits] in
theorem assemble (one : Set.InjOn orig (p.addr.chosen j s : Set V))
    (cover : A.OrdinaryCover E) : Assembled G := by
  obtain ⟨Q,h,step⟩ := cover
  obtain ⟨M⟩ := A.build E h
  obtain ⟨K⟩ := step M
  have incl : (M.paths.used : Set V) ⊆ (p.addr.chosen j s : Set V) := M.selected
  have dis : Disjoint (Q : Set V) (E.pair : Set V) := by
    exact Finset.disjoint_coe.mpr (A.star_disjoint E h)
  refine Projection.Transport.assemble_cover M.paths A.arena.sub orig incl one ?_ dis E.cover K
  rw [Run.roots,coe_union]

end Assignment

end TableOfBands

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaTurn

/- Lax983985Proofs.VistaSelection -/
section PartVistaSelection

/- # Reduction to choosing matchings and hitting marks -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

variable [UseCover] in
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

variable [UseCover] in
theorem ordinary_cover (sel : P.Selection A₀ E) : A₀.OrdinaryCover E := by
  obtain ⟨k,C,h,b,f,g⟩ := sel
  exact C.finish A₀ E h b f g

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaSelection

/- Lax983985Proofs.VistaInitial -/
section PartVistaInitial

/- # A starting completion with no ordinary roots -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

variable [UseExits] in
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaInitial

/- Lax983985Proofs.VistaBare -/
section PartVistaBare

/- # Extra endpoints before adding the variable insertion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaBare

/- Lax983985Proofs.VistaDestination -/
section PartVistaDestination

/- # The sources, destinations and rows of boundary paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaDestination

/- Lax983985Proofs.VistaStable -/
section PartVistaStable

/- # Ordinary links are preserved under every completion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaStable

/- Lax983985Proofs.VistaNaming -/
section PartVistaNaming

/- # Names for ordinary links independent of their orientation -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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
  simp only [name,dif_pos a,Option.some.injEq,and_iff_right a]
  exact Subtype.ext_iff

lemma respects (u : ↥P.positions) : C.name H ((C.base H).link u) = C.name H u := by
  change C.name H (C.mate H u) = _
  by_cases a : P.variableEnd u
  · rw [(C.absent H u).mpr a,(C.absent H _).mpr ((C.variable_iff H).mpr a)]
  rw [show C.name H u = some ⟨_,C.listed H a⟩ from dif_pos a]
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaNaming

/- Lax983985Proofs.VistaPort -/
section PartVistaPort

/- # Every position reaches a port in its own row -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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
  rw [Trees.Frame.demand,if_neg no,if_pos m] at h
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaPort

/- Lax983985Proofs.VistaLocate -/
section PartVistaLocate

/- # Locating a chain edge on every ordinary link -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaLocate

/- Lax983985Proofs.VistaRequests -/
section PartVistaRequests

/- # Trial coordinates read by a fixed link -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaRequests

/- Lax983985Proofs.VistaBothTrials -/
section PartVistaBothTrials

/- # A chain passage always involves both independent matchings -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaBothTrials

/- Lax983985Proofs.VistaFullTrial -/
section PartVistaFullTrial

/- # Each active stage uses two trials and distinct links use disjoint trials -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaFullTrial

/- Lax983985Proofs.VistaSubprofile -/
section PartVistaSubprofile

/- # Leaves in a subgraph of a system of paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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
  rwa [h.degree,if_pos a] at l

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

end Lax983985Proofs.Ten.Layers
end

end PartVistaSubprofile

/- Lax983985Proofs.VistaTrim -/
section PartVistaTrim

/- # Opening one chain isolates all its middle vertices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaTrim

/- Lax983985Proofs.VistaAhead -/
section PartVistaAhead

/- # Reaching a position without recrossing the opened chain -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaAhead

/- Lax983985Proofs.VistaMiddleTip -/
section PartVistaMiddleTip

/- # A middle vertex is identified by its forward endpoint -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaMiddleTip

/- Lax983985Proofs.VistaIncidentTrial -/
section PartVistaIncidentTrial

/- # Each endpoint determines a unique chosen trial in a layer -/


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

end Lax983985Proofs.Ten.Layers
end

end PartVistaIncidentTrial

/- Lax983985Proofs.VistaChainIdentity -/
section PartVistaChainIdentity

/- # Identifying a trial from its layer and middle endpoint -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaChainIdentity

/- Lax983985Proofs.VistaFourTrials -/
section PartVistaFourTrials

/- # A uniform bound when a single chain is being sampled -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaFourTrials

/- Lax983985Proofs.VistaPartColor -/
section PartVistaPartColor

/- # Boundary destinations and every cycle preserve the prescribed color -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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
  have m : x ∈ Lax983985Proofs.Short.foot c.walk := by rw [c.site]; exact h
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaPartColor

/- Lax983985Proofs.VistaCrossEnd -/
section PartVistaCrossEnd

/- # A variable insertion joins opposite boundaries in one or two steps -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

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

end Lax983985Proofs.Ten.Layers
end

end PartVistaCrossEnd

/- Lax983985Proofs.VistaDifferent -/
section PartVistaDifferent

/- # A variable link always joins different cycles -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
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
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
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

end Lax983985Proofs.Ten.Layers
end

end PartVistaDifferent

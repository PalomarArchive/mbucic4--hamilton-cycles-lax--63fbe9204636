module

public import HamiltonCycles.Access

/-! # Complementary paths and chains -/

@[expose] public section

/- Lovasz.VistaReady -/
section PartVistaReady

/-! # A frame for arbitrary covers of the unused original vertices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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
  ∃ F : Lovasz.Frame G I, F.unused = U ∧ F.roots = R ∧ F.K = allowed G (U ∪ R)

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

theorem Ready.tour [Fintype V] [Nonempty V] [Finite I] (h : Ready G I U Q)
    (C : RootCover G U Q) : HasTour G := by
  obtain ⟨F,rfl,rfl,k⟩ := h
  have c : Nonempty (RootCover F.K F.unused F.roots) := by
    rw [k]
    exact ⟨restrict C (fun _ h => h)⟩
  obtain ⟨P⟩ := c
  exact (F.complete P).hasTour

end Projection

end Lovasz.Ten.Layers
end

end PartVistaReady

/- Lovasz.VistaFix -/
section PartVistaFix

/-! # Reserving a cover of the special pair before the ordinary cover -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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

end Lovasz.Ten.Layers
end

end PartVistaFix

/- Lovasz.VistaAcross -/
section PartVistaAcross

/-! # A matching across two paired bands from the two opposite-shore problems -/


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
  rw [ite_eq_left (mem_union_left _ hx)] at e
  obtain ⟨y,h⟩ := Set.ncard_eq_one.mp e
  have z : G.Adj x y := show y ∈ G.neighborSet x by rw [h]; simp
  exact ⟨y,((p.cross z).resolve_right fun a => disjoint_left.mp p.dis hx a.1).2,h⟩

omit [Fintype V] in
lemma Across.symm (p : Across Γ G S T) : Across Γ G T S :=
  ⟨p.dis.symm,p.sub,by rw [union_comm]; exact p.exact_degree,fun _ _ e => (p.cross e).symm⟩

end Chains

end Lovasz.Ten.Layers
end

end PartVistaAcross

/- Lovasz.VistaTrialChoice -/
section PartVistaTrialChoice

/-! # Matching vectors obtained with or without forbidden returns -/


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

variable (L : Layer R S σ a d D Λ t) (law : Admissible d D Λ k)
  (metric : Lovasz.Metric.Good Γ d R) (low : Lovasz.Metric.Seven.Low Γ d R)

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

end Lovasz.Ten.Layers
end

end PartVistaTrialChoice

/- Lovasz.VistaProposal -/
section PartVistaProposal

/-! # The pair of opposite-shore batches for a matching step -/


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

/-- Both directions of the shore split are sampled at the same
multiplier. Each one retains its actual batch for subsequent exclusions. -/
structure Proposal (Γ : SimpleGraph V) (R : Weight V) (σ : V → ℝ)
    (S T : Finset V) (a d D Λ t : ℝ) where
  dis : Disjoint S T
  metric : Lovasz.Metric.Good Γ d R
  low : Lovasz.Metric.Seven.Low Γ d R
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

end Lovasz.Ten.Layers
end

end PartVistaProposal

/- Lovasz.VistaProbe -/
section PartVistaProbe

/-! # The oriented trial of every selected matching edge -/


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

/-- The actual oriented trial for either direction of a chosen edge. -/
lemma probe (s : Sides R σ) (bin : Binary f) (e : (graph (select f) s).Adj x y) :
    ∃ i : ↥(arcs R S σ), f i ≠ 0 ∧ (i.val.1 = x ∨ i.val.1 = y) := by
  change entry (select f) x y = 1 at e
  by_cases h : (x,y) ∈ arcs R S σ
  · refine ⟨⟨(x,y),h⟩,?_,Or.inl rfl⟩
    simp only [entry,oriented,dite_eq_left h,dite_eq_right (reverse_absent s h),
      add_zero,selected bin] at e
    exact ne_zero_of_eq_one e
  by_cases k : (y,x) ∈ arcs R S σ
  · refine ⟨⟨(y,x),k⟩,?_,Or.inr rfl⟩
    simp only [entry,oriented,dite_eq_left k,dite_eq_right h,zero_add,selected bin] at e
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

end Lovasz.Ten.Layers
end

end PartVistaProbe

/- Lovasz.VistaChosenTrial -/
section PartVistaChosenTrial

/-! # Reading the two endpoints of a nonzero trial -/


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

lemma chosen_edge (s : Sides R σ) (bin : Binary f) (i : ↥(arcs R S σ)) (on : f i ≠ 0) :
    (graph (select f) s).Adj i.val.1 i.val.2 := by
  obtain ⟨⟨x,y⟩,m⟩ := i
  change entry (select f) x y = 1
  simp only [entry,oriented,dite_eq_left m,dite_eq_right (reverse_absent s m),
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

end Lovasz.Ten.Layers
end

end PartVistaChosenTrial

/- Lovasz.VistaExpense -/
section PartVistaExpense

/-! # One variation budget for every candidate in the reserve -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Unified Lovasz.Orientation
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

end Lovasz.Ten.Layers
end

end PartVistaExpense

/- Lovasz.VistaProfile -/
section PartVistaProfile

/-! # Exact degree profiles and gluing at a common set of endpoints -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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
  rw [Set.ncard_singleton,h.degree,ite_eq_right (mt (@h.roots x) no),ite_eq_right no] at l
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

end Lovasz.Ten.Layers
end

end PartVistaProfile

/- Lovasz.VistaChainPiece -/
section PartVistaChainPiece

/-! # Two matching graphs joined through one intermediate layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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

end Lovasz.Ten.Layers
end

end PartVistaChainPiece

/- Lovasz.VistaStrip -/
section PartVistaStrip

/-! # Paired unions indexed by the same set of ordinary classes -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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
  rw [seats_eq,ite_eq_right out,add_zero] at l r
  refine ⟨L,L,?_,l.trans r.symm,rfl,?_⟩
  · rw [← card_pos,l]
    exact Nat.mul_pos (card_pos.mpr ne) (len.roles.trans_le (len.role_square p.table.left.size))
  rw [l,Nat.cast_mul,Plan.unitWidth,mul_div_assoc]

end Access

end Lovasz.Ten.Layers
end

end PartVistaStrip

/- Lovasz.VistaRoster -/
section PartVistaRoster

/-! # Disjoint finite allocations with a prescribed number of class pairs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Unified Lovasz.Ten.Returns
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

lemma unique {i : Fin q} (a : i ∈ D.atLabel u) (b : i ∈ D.atLabel v) : u = v := by
  by_contra ne
  exact disjoint_left.mp (D.separate _ _ ne) a b

end Roster

end Access

end Lovasz.Ten.Layers
end

end PartVistaRoster

/- Lovasz.VistaQuota -/
section PartVistaQuota

/-! # Counting the class pairs used by all access bands -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Unified Lovasz.Ten.Returns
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

end Lovasz.Ten.Layers
end

end PartVistaQuota

/- Lovasz.VistaRowPlan -/
section PartVistaRowPlan

/-! # Counting the slots in the sequence of ordinary links -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Unified Lovasz.Ten.Returns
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

end Lovasz.Ten.Layers
end

end PartVistaRowPlan

/- Lovasz.VistaArithmetic -/
section PartVistaArithmetic

/-! # How many whole units of boundary width fit after reserving access -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Unified Lovasz.Ten.Returns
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

end Lovasz.Ten.Layers
end

end PartVistaArithmetic

/- Lovasz.VistaTable -/
section PartVistaTable

/-! # Using the reserved packet classes as layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaTable

/- Lovasz.VistaDesign -/
section PartVistaDesign

/-! # Allocating all rows from outside the reserve -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Unified Lovasz.Ten.Returns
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

end Lovasz.Ten.Layers
end

end PartVistaDesign

/- Lovasz.VistaUnitBound -/
section PartVistaUnitBound

/-! # A lower bound on a whole class and the ordinary boundary width -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaUnitBound

/- Lovasz.VistaAllocated -/
section PartVistaAllocated

/-! # Separating the access paths from all exit paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Unified Lovasz.Orientation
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

end Lovasz.Ten.Layers
end

end PartVistaAllocated

/- Lovasz.VistaClear -/
section PartVistaClear

/-! # The switch bands and the routing bands are disjoint -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaClear

/- Lovasz.VistaUniformBands -/
section PartVistaUniformBands

/-! # Combining equally many class pairs across distinct labels -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaUniformBands

/- Lovasz.VistaSizes -/
section PartVistaSizes

/-! # Exact widths of the reserve bands -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaSizes

/- Lovasz.VistaWidths -/
section PartVistaWidths

/-! # Width comparisons for the access layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Unified Lovasz.Ten.Returns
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
    _ ≤ (ratio*D^6720) * (D^2280*z) := mul_le_mul_of_nonneg_right lower (by positivity)
    _ = _ := by rw [show D^9000 = D^6720*D^2280 from pow_add D 6720 2280]; ring

lemma quarter (z D : ℝ) : (1/4)*(4*D^1200*z) = D^1200*z := by ring

end Access

end Lovasz.Ten.Layers
end

end PartVistaWidths

/- Lovasz.VistaPaint -/
section PartVistaPaint

/-! # The four equal switch quarters remember shore and pool half -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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
  rw [paint,dite_eq_left h]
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
  rw [paint,dite_eq_right no]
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

end Lovasz.Ten.Layers
end

end PartVistaPaint

/- Lovasz.VistaArena -/
section PartVistaArena

/-! # Selecting all access graphs before choosing the roots -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Unified Lovasz.Orientation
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

end Lovasz.Ten.Layers
end

end PartVistaArena

/- Lovasz.VistaStarts -/
section PartVistaStarts

/-! # A prescribed pool, followed by an arbitrary collection of fresh band pairs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lovasz.Nine Lovasz.Nine.Interface

open Lovasz.Simplified Lovasz.Six

variable {ρ : ℝ}
open Pairing Lovasz.Ten.Layers.Access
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

end Lovasz.Ten.Layers
end

end PartVistaStarts

/- Lovasz.VistaExtras -/
section PartVistaExtras

/-! # Endpoints of the temporary edges with multiplicity -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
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

end Lovasz.Ten.Layers
end

end PartVistaExtras

/- Lovasz.VistaComplete -/
section PartVistaComplete

/-! # Testing the reserve after subtracting a completed network -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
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

end Lovasz.Ten.Layers
end

end PartVistaComplete

/- Lovasz.VistaReserve -/
section PartVistaReserve

/-! # Separating the variation budgets for marked and special root pairs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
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

end Lovasz.Ten.Layers
end

end PartVistaReserve

/- Lovasz.VistaVariable -/
section PartVistaVariable

/-! # The variable insertion graph can be fixed before the network -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaVariable

/- Lovasz.VistaInstall -/
section PartVistaInstall

/-! # Both types of insertion for one assignment, lines 1505–1554 and 1590–1599 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaInstall

/- Lovasz.VistaSegments -/
section PartVistaSegments

/-! # Passing from the suppressed trees to distinct exits -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exits
open Exchange
variable {E X K : Type} [Fintype E] {D m : ℕ} {l r : E → X} {g : X → K}
  {A : Finset E} {e f : E} {x y : X}

variable {B : Type} {p q : E → X ⊕ B} {a : B → X}

def assign (a : B → X) : X ⊕ B → X := Sum.elim id a

omit [Fintype E] in
lemma lift_hit (x : X)
    (hit : x ∈ ends (assign a ∘ p) (assign a ∘ q) e) :
    Sum.inl x ∈ ends p q e ∨ ∃ b, a b = x ∧ Sum.inr b ∈ ends p q e := by
  rw [endpoint,Function.comp_apply,Function.comp_apply] at hit
  rcases hit with rfl|rfl
  · cases k : p e with
    | inl y => exact Or.inl (endpoint.mpr (Or.inl k.symm))
    | inr b => exact Or.inr ⟨b,rfl,endpoint.mpr (Or.inl k.symm)⟩
  cases k : q e with
  | inl y => exact Or.inl (endpoint.mpr (Or.inr k.symm))
  | inr b => exact Or.inr ⟨b,rfl,endpoint.mpr (Or.inr k.symm)⟩

lemma load (pos : 1 ≤ D) (inj : Function.Injective a)
    (leaves : ∀ x, (uses p q (.inl x)).card ≤ 1)
    (branches : ∀ b, (uses p q (.inr b)).card ≤ 3*D) (x : X) :
    (uses (assign a ∘ p) (assign a ∘ q) x).card ≤ 4*D := by
  by_cases h : ∃ b, a b = x
  · obtain ⟨b,rfl⟩ := h
    have sub : uses (assign a ∘ p) (assign a ∘ q) (a b) ⊆
        uses p q (.inl (a b)) ∪ uses p q (.inr b) := by
      intro e he
      rcases lift_hit _ (using_exit.mp he) with le|⟨k,eq,m⟩
      · exact mem_union_left _ (using_exit.mpr le)
      have kb := inj eq
      subst k
      exact mem_union_right _ (using_exit.mpr m)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    have u := leaves (a b)
    have v := branches b
    omega
  have sub : uses (assign a ∘ p) (assign a ∘ q) x ⊆ uses p q (.inl x) := by
    intro e he
    rcases lift_hit _ (using_exit.mp he) with m|⟨b,k,_⟩
    · exact using_exit.mpr m
    exact (h ⟨b,k⟩).elim
  exact ((card_le_card sub).trans (leaves x)).trans (by omega)

theorem of_segments (pos : 1 ≤ D) (owner : E → Fin (20*D))
    (inj : Function.Injective a)
    (leaves : ∀ x, (uses p q (.inl x)).card ≤ 1)
    (branches : ∀ b, (uses p q (.inr b)).card ≤ 3*D)
    (reach : ∀ i u v, ∃ x y, g x = u ∧ g y = v ∧
      Labels.Joined p q (copy owner i) (.inl x) (.inl y)) :
    ∃ A, Labels.Tree (g ∘ (assign a ∘ p)) (g ∘ (assign a ∘ q)) A ∧
      Unique (assign a ∘ p) (assign a ∘ q) A := by
  apply select pos owner _ (load pos inj leaves branches)
  intro i u v b flat
  obtain ⟨x,y,rfl,rfl,joined⟩ := reach i u v
  exact joined (b ∘ g ∘ assign a) flat

end Exits

end Lovasz.Ten.Layers
end

end PartVistaSegments

/- Lovasz.VistaFacilities -/
section PartVistaFacilities

/-! # Inserting vertices, reaching switches and pairing exits on one assignment -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lovasz.Nine Lovasz.Nine.Interface

open Lovasz.Simplified Lovasz.Six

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

theorem facilities_graphs (cp : 0 < c) (cs : c ≤ 1) :
    ∃ (n : ℕ) (ρ : ℝ), 0 < n ∧ 0 < ρ ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (U : Type) [Fintype U] (G : SimpleGraph U), G.Connected →
        VertexTransitive G → Regular G d →
        ∃ (V : Type) (_ : Fintype V) (Γ J : SimpleGraph V) (orig : Γ →g G)
          (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n ∧
          ∃ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
            (s : Draw (Positions p.parts)) (W F : Weight V), Facilities J p j s Z.ncard W F c ρ := by
  obtain ⟨n,np,input⟩ := Short.switchinput
  obtain ⟨ρ,rp,all⟩ := eventually_facilities n cp cs
  refine ⟨n,ρ,np,rp,?_⟩
  filter_upwards [Seven.prepare input,all] with d first last U fu G conn vt reg
  obtain ⟨V,fv,Γ,J,orig,Z,R,data⟩ := first U G conn vt reg
  exact ⟨V,fv,Γ,J,orig,Z,R,data,last U V G Γ J orig Z R data⟩

end Trees

end Lovasz.Ten.Layers
end

end PartVistaFacilities

/- Lovasz.VistaProvide -/
section PartVistaProvide

/-! # One reserve supports every eligible set of roots -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaProvide

/- Lovasz.VistaAssignment -/
section PartVistaAssignment

/-! # Simultaneous assignment with explicit reserve bands -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaAssignment

/- Lovasz.VistaParts -/
section PartVistaParts

/-! # Each part of the root pool lies on one shore in one half -/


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

def part (x : V) : Option A.P.Index :=
  if h : x ∈ D.pool p s then some (A.P.part ⟨x,h⟩) else none

lemma of_pool (hx : x ∈ D.pool p s) : A.part x = some (A.P.part ⟨x,hx⟩) := by
  rw [part,dite_eq_left hx]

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

end Lovasz.Ten.Layers
end

end PartVistaParts

/- Lovasz.VistaClassNeighbor -/
section PartVistaClassNeighbor

/-! # Every location has an actual neighbor in each opposite class -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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
    simp only [other,ite_eq_left hz,ite_eq_right m] at hu hv
    exact ⟨v,hv,u,hu,uv.symm⟩
  have m := (p.table.side _ _ zu.symm).mpr hz
  simp only [other,ite_eq_right hz,ite_eq_left m] at hu hv
  exact ⟨u,hu,v,hv,uv⟩

end Access

end Lovasz.Ten.Layers
end

end PartVistaClassNeighbor

/- Lovasz.VistaTwoLifts -/
section PartVistaTwoLifts

/-! # In odd order every original has lifts on both prescribed shores -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaTwoLifts

/- Lovasz.VistaSpecial -/
section PartVistaSpecial

/-! # The special root cover for even and odd order -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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
        rw [ite_eq_left m,ite_eq_right n]
      have k := ((used z).mp h).resolve_left m
      rw [ite_eq_left k,ite_eq_right m,ite_eq_left (show z ∈ ({x,y}:Set V) from k)]
    have empty : (traceGraph p).neighborSet z = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ e => h (Walk.mem_support_of_adj_toSubgraph e)
    have no := not_or.mp (mt (used z).mpr h)
    rw [empty,Set.ncard_empty,needed,ite_eq_right no.1,
      ite_eq_right (show z ∉ ({x,y}:Set V) from no.2)]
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

end Lovasz.Ten.Layers
end

end PartVistaSpecial

/- Lovasz.VistaStar -/
section PartVistaStar

/-! # Choosing the prescribed special pair before the network -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

lemma selected : D.pair ⊆ p.addr.chosen j s := by
  intro z h
  rcases mem_insert.mp h with rfl|h
  · exact chosen_of_class D.left
  rw [mem_singleton.mp h]
  exact chosen_of_class D.right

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
    rw [other,ite_eq_right hw] at hx
    rw [other,ite_eq_left hv] at hy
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

end Lovasz.Ten.Layers
end

end PartVistaStar

/- Lovasz.VistaCombineRoots -/
section PartVistaCombineRoots

/-! # Special and ordinary roots use distinct switches -/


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

end Lovasz.Ten.Layers
end

end PartVistaCombineRoots

/- Lovasz.VistaDeployment -/
section PartVistaDeployment

/-! # The data of the actual root paths and exit paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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

omit [Fintype V] in
lemma start_mem (root : I → V) (i : I) : root i ∈ startSet root :=
  mem_image_of_mem _ (mem_univ i)

end Branches

end Lovasz.Ten.Layers
end

end PartVistaDeployment

/- Lovasz.VistaLaunch -/
section PartVistaLaunch

/-! # Every eligible set of roots gives a deployment -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Unified Lovasz.Orientation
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

end Lovasz.Ten.Layers
end

end PartVistaLaunch

/- Lovasz.VistaExterior -/
section PartVistaExterior

/-! # The graph formed by disjoint paths and its exact degrees -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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
    rw [eq,trace_degree _ (C.link i).simple (C.link i).apart h,ite_eq_left inside]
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

end Lovasz.Ten.Layers
end

end PartVistaExterior

/- Lovasz.VistaAccessEnds -/
section PartVistaAccessEnds

/-! # External degrees at the four distinct terminals -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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

end Lovasz.Ten.Layers
end

end PartVistaAccessEnds

/- Lovasz.VistaLinked -/
section PartVistaLinked

/-! # Connecting the selected switches through the exit paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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
    Relation.ReflTransGen (Lovasz.Linked sw K) a b := by
  let Join (x : V) := ∃ i, x ∈ (sw i).site ∧ Relation.ReflTransGen (Lovasz.Linked sw K) a i
  let f (x) := decide (Join x)
  have extend (u v : V) (hu : u ∈ gates sw) (hv : v ∈ gates sw) (p : K.Reachable u v)
      (hit : Join u) : Join v := by
    obtain ⟨i,ui,r⟩ := hit
    obtain ⟨j,vj⟩ := (gate sw).mp hv
    have vs := exits_in _ vj
    exact ⟨j,vs,r.tail (show Lovasz.Linked sw K i j from ⟨u,ui,v,vs,p⟩)⟩
  have same (i : I) (x : V) (hx : x ∈ (sw i).site) :
      Join x ↔ Relation.ReflTransGen (Lovasz.Linked sw K) a i := by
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

end Lovasz.Ten.Layers
end

end PartVistaLinked

/- Lovasz.VistaHarness -/
section PartVistaHarness

/-! # Assembling all exterior paths and checking the interface at every switch -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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
  next no => exact ite_eq_right (fun k => no ((D.ends_only hx).mp (E.ends_in k m)))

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

end Lovasz.Ten.Layers
end

end PartVistaHarness

/- Lovasz.VistaRun -/
section PartVistaRun

/-! # Routing from the selected roots all the way through the switches -/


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

/-- A realization keeps all routing paths along with the
vertex set and degree equations. The index type is the root set. -/
structure Run (C : Finset V) where
  label : ↥C → ↥(D.pool p s)
  label_eq : ∀ i, (label i).val = i.val
  deployment : Deployment A.graph (chosen A.P label) (fun i => i.val)
    (D.receive p s none) (occupied (D.aux p s) (D.receive p s))
  paths : deployment.Harness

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

theorem build (E : Star p j s (D.idx true)) (h : A.Eligible Q₀) :
    Nonempty (A.Run (Q₀ ∪ E.pair)) := by
  have pos : E.pair.Nonempty := card_pos.mp (by rw [E.two]; decide)
  exact A.route (A.in_pool E h) (pos.mono subset_union_right) (A.even_all E h) (A.unique_all E h)

end Assignment

end TableOfBands

end Access

end Lovasz.Ten.Layers
end

end PartVistaRun

/- Lovasz.VistaVisit -/
section PartVistaVisit

/-! # The network lies in the reserve and meets its pool exactly in the roots -/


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
  {W F : Weight V} {a : ℕ}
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

end Lovasz.Ten.Layers
end

end PartVistaVisit

/- Lovasz.VistaNetwork -/
section PartVistaNetwork

/-! # Exact degrees in every simultaneous choice of switch states -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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
    rw [eq,degree_sup avoid,E.on_site hx,(sw i).degree _ hx,ite_eq_right no,ite_eq_left yes]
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

end Lovasz.Ten.Layers
end

end PartVistaNetwork

/- Lovasz.VistaCost -/
section PartVistaCost

/-! # All switch states obey the variation bound with exponent 2998 -/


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

end Lovasz.Ten.Layers
end

end PartVistaCost

/- Lovasz.VistaRemainder -/
section PartVistaRemainder

/-! # The exceptional and unused class pairs give one thin layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaRemainder

/- Lovasz.VistaPartition -/
section PartVistaPartition

/-! # The rows, the intermediate matching layers and the leftover set partition the locations -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaPartition

/- Lovasz.VistaCellBands -/
section PartVistaCellBands

/-! # Widths of the boundary, cycle, matching and intermediate layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaCellBands

/- Lovasz.VistaCommonEnd -/
section PartVistaCommonEnd

/-! # The union of the ordinary boundaries has exactly the width of a matching layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaCommonEnd

/- Lovasz.VistaOrder -/
section PartVistaOrder

/-! # The two ends of every chain in their linear order -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaOrder

/- Lovasz.VistaBoxes -/
section PartVistaBoxes

/-! # Rows partition all slots other than the intermediate matching layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaBoxes

/- Lovasz.VistaOwner -/
section PartVistaOwner

/-! # A unique chain owns every matching column it uses -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaOwner

/- Lovasz.VistaBorders -/
section PartVistaBorders

/-! # The endpoints owned by ordinary matching chains exclude the variable boundary -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaBorders

/- Lovasz.VistaSeam -/
section PartVistaSeam

/-! # All attachment points belong to exactly one of the two families -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaSeam

/- Lovasz.VistaCellColors -/
section PartVistaCellColors

/-! # Splitting the cycle layer between the two boundaries -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaCellColors

/- Lovasz.VistaRings -/
section PartVistaRings

/-! # Choosing paths and cycles for every row simultaneously -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaRings

/- Lovasz.VistaOrdinaryRows -/
section PartVistaOrdinaryRows

/-! # All ordinary insertions on the chosen layout -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaOrdinaryRows

/- Lovasz.VistaPay -/
section PartVistaPay

/-! # Paying for all three kinds of edges at the variable insertion layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Unified Lovasz.Ten.Returns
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

end Lovasz.Ten.Layers
end

end PartVistaPay

/- Lovasz.VistaMatchedRoots -/
section PartVistaMatchedRoots

/-! # The paired ordinary roots have exactly one temporary incidence each -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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
  · rw [ite_eq_left hx]
    rcases (M.all x).mp hx with ⟨i,rfl⟩|⟨i,rfl⟩
    · simp [M.l_one.eq_iff,fun j => (M.different i j).symm]
    simp [M.r_one.eq_iff,fun j => M.different j i]
  have h := not_or.mp (mt (M.all x).mpr hx)
  simp [hx,not_exists.mp h.1,not_exists.mp h.2]

end MatchedRoots

end Access

end Lovasz.Ten.Layers
end

end PartVistaMatchedRoots

/- Lovasz.VistaTemporary -/
section PartVistaTemporary

/-! # Counting both types of temporary edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaTemporary

/- Lovasz.VistaAccount -/
section PartVistaAccount

/-! # One extra incidence at each root completes the degree count -/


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
  {W F : Weight V}  {a : ℕ}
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
  · rw [ite_eq_left k,ite_eq_left k,ite_eq_left (N₀.includes k)]
    norm_num
  rw [ite_eq_right k,ite_eq_right k]
  split <;> norm_num

end Run

end Assignment

end TableOfBands

end Access

end Lovasz.Ten.Layers
end

end PartVistaAccount

/- Lovasz.VistaSettle -/
section PartVistaSettle

/-! # The marked and special costs suffice to absorb the unused reserve -/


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
  {W F : Weight V}  {a : ℕ}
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

end Lovasz.Ten.Layers
end

end PartVistaSettle

/- Lovasz.VistaAbsorb -/
section PartVistaAbsorb

/-! # The variable insertion graph works for every affordable choice of marks and subsequent network -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaAbsorb

/- Lovasz.VistaMakeProposal -/
section PartVistaMakeProposal

/-! # Supplying a matching step from a pair of equal width bands -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaMakeProposal

/- Lovasz.VistaPipeline -/
section PartVistaPipeline

/-! # Simultaneous layout for all ordinary and variable links -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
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
open Lovasz.Nine Lovasz.Nine.Interface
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

end Lovasz.Ten.Layers
end

end PartVistaPipeline

/- Lovasz.VistaManyProfiles -/
section PartVistaManyProfiles

/-! # Combining disjoint graph profiles over finitely many layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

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
    rw [same,(h i).degree,ite_eq_left m,ite_eq_left u]
    simp only [right]
  have no : (Trees.unite part).neighborSet x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨i,e⟩
    exact m (mem_biUnion.mpr ⟨i,mem_univ _,(h i).inside e⟩)
  have out : x ∉ univ.biUnion ends := by
    intro a
    obtain ⟨i,hi,v⟩ := mem_biUnion.mp a
    exact m (mem_biUnion.mpr ⟨i,hi,(h i).roots v⟩)
  rw [no,Set.ncard_empty,ite_eq_right out,ite_eq_right m]

end Profile

end Mesh

end Lovasz.Ten.Layers
end

end PartVistaManyProfiles

/- Lovasz.VistaChainEdges -/
section PartVistaChainEdges

/-! # The chosen matchings form chains with all their internal degrees equal to two -/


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

end Lovasz.Ten.Layers
end

end PartVistaChainEdges

import Lax983985Proofs.Enumeration

/-! # Construction and the Hamilton cycle theorem -/

/- Lax983985Proofs.VistaReduction -/
section PartVistaReduction

/- # Reduction of the original Hamilton cycle statement to the ordinary cover -/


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

open Trees TableOfBands

variable {ρ : ℝ}

variable [UseExits] in
include cnt prep in
theorem realized (all : Facilities J p j s a W F (1/4) ρ) (room : 1 ≤ ρ * scale d) :
    ∃ (D : TableOfBands j d) (A : Assignment J p j s D a)
      (E : Star p j s (D.idx true)), A.OrdinaryCover E → Assembled G := by
  obtain ⟨D⟩ := allocate j cnt all.packets.2.2.2.1.big
  obtain ⟨A⟩ := assign cnt D all room
  obtain ⟨E⟩ := choose_star all.packets cnt prep (TableOfBands.idx D true)
  exact ⟨D,A,E,A.assemble E all.packets.2.2.1.different⟩

/-- The remaining proposition on ordinary roots and the path cover.
Preparation, access and the special roots are supplied. -/
def CoverStep : Prop :=
  ∀ n : ℕ, ∀ ρ : ℝ, 0 < ρ → ∀ᶠ d : ℕ in atTop,
    ∀ (U V : Type) [Fintype U] [Fintype V] (G : SimpleGraph U) (Γ J : SimpleGraph V)
      (orig : Γ →g G) (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n →
      ∀ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
        (s : Draw (Positions p.parts)) (W F : Weight V), Facilities J p j s Z.ncard W F (1/4) ρ →
          ∀ (D : TableOfBands j d) (A : Assignment J p j s D Z.ncard)
            (E : Star p j s (D.idx true)), A.OrdinaryCover E

lemma eventually_room (rp : 0 < ρ) : ∀ᶠ d : ℕ in atTop, 1 ≤ ρ * scale d := by
  filter_upwards [scale_grows.eventually (eventually_ge_atTop (1/ρ))] with d h
  rw [mul_comm]
  exact (div_le_iff₀ rp).mp h

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaReduction

/- Lax983985Proofs.VistaGuarantee -/
section PartVistaGuarantee

/- # Access for every eligible root set, starting from the original graph -/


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

open Trees TableOfBands

/-- The assignment works simultaneously for every admissible set of
roots and every choice of the states of its switches. -/
def Guarantee {D : TableOfBands j d} (A : Assignment J p j s D a) : Prop :=
  (∀ x ∈ D.pool p s, (A.collisionSet x).card ≤ Six.maxOrder a) ∧
  ∀ C : Finset V, C ⊆ D.pool p s → C.Nonempty → Even C.card →
    Set.InjOn A.part (C : Set V) →
    ∃ M : A.Run C, M.vertices ⊆ D.reserve p s ∧ M.vertices ∩ D.pool p s = C ∧
      ∀ state : ↥C → Bool, M.network state ≤ Γ ∧
        (∀ x, ((M.network state).neighborSet x).ncard =
          if x ∈ C then 1 else if x ∈ M.vertices then 2 else 0) ∧
        ∀ f, Binary f → scale d^2998 * edgeCost (M.network state) (R.avg f) ≤
          16200*R.energy f

variable [UseExits] in
include pkg cnt in
lemma guaranteed {D : TableOfBands j d} (A : Assignment J p j s D a) : Guarantee A := by
  refine ⟨fun _ hx => A.collision_bound hx,?_⟩
  intro C sub non e one
  obtain ⟨M⟩ := A.route sub non e one
  exact ⟨M,M.reserved,M.meets_pool,fun state =>
    ⟨M.sub state,M.degree state,M.variation pkg cnt state⟩⟩

variable [UseFlow] [UseChoices] [UseSwitches] [UseWeights] [UseTrees] [UseExits] [UseTransfer] in
/-- Unconditional existence of the access data and special path for
every sufficiently high degree graph in the main statement. -/
theorem access_graphs :
    ∃ (n : ℕ) (ρ : ℝ), 0 < n ∧ 0 < ρ ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (U : Type) [Fintype U] (G : SimpleGraph U), G.Connected →
        VertexTransitive G → Regular G d →
        ∃ (V : Type) (_ : Fintype V) (Γ J : SimpleGraph V) (orig : Γ →g G)
          (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n ∧
          ∃ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
            (s : Draw (Positions p.parts)) (W F : Weight V),
            Facilities J p j s Z.ncard W F (1/4) ρ ∧ 1 ≤ ρ * scale d ∧
            ∃ (D : TableOfBands j d) (A : Assignment J p j s D Z.ncard)
              (E : Star p j s (D.idx true)), Guarantee A ∧ (A.OrdinaryCover E → Assembled G) := by
  obtain ⟨k,ρ,kp,rp,all⟩ := facilities_graphs (c := 1/4) (by norm_num) (by norm_num)
  refine ⟨k,ρ,kp,rp,?_⟩
  filter_upwards [all,eventually_room rp] with d src room U fu G conn vt reg
  obtain ⟨V,fv,Γ,J,orig,Z,R,prep,p,j,s,W,F,pkg⟩ := src U G conn vt reg
  obtain ⟨D,A,E,last⟩ := realized rfl prep pkg room
  exact ⟨V,fv,Γ,J,orig,Z,R,prep,p,j,s,W,F,pkg,room,D,A,E,guaranteed pkg.packets rfl A,last⟩

end Access

end Lax983985Proofs.Ten.Layers
end

end PartVistaGuarantee

/- Lax983985Proofs.VistaLayoutGraphs -/
section PartVistaLayoutGraphs

/- # Full layout and links before the return and marking steps -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count

variable [UseFlow] [UseChoices] [UseSwitches] [UseWeights] [UseTrees] [UseExits] [UseTransfer] [UseCover] in
/-- All the graph data prior to excluding short returns and choosing
the marks, simultaneously for the matchings and admissible demands. -/
theorem layout_graphs :
    ∃ (n : ℕ) (ρ : ℝ), 0 < n ∧ 0 < ρ ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (U : Type) [Fintype U] (G : SimpleGraph U), G.Connected →
        VertexTransitive G → Regular G d →
        ∃ (V : Type) (_ : Fintype V) (Γ J : SimpleGraph V) (orig : Γ →g G)
          (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n ∧
          ∃ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
            (s : Draw (Positions p.parts)) (W F : Weight V),
            Facilities J p j s Z.ncard W F (1/4) ρ ∧ 1 ≤ ρ * scale d ∧
            ∃ (D : TableOfBands j d) (A : Assignment J p j s D Z.ncard)
              (E : Star p j s (D.idx true)) (L : Design D) (P : Design.Pipeline J p s L Z.ncard),
              Guarantee A ∧ P.Realized A E ∧ (P.Selection A E → Assembled G) := by
  obtain ⟨n,ρ,np,rp,all⟩ := access_graphs
  refine ⟨n,ρ,np,rp,?_⟩
  filter_upwards [all] with d src U fu G conn vt reg
  obtain ⟨V,fv,Γ,J,orig,Z,R,prep,p,j,s,W,F,pkg,room,D,A,E,valid,last⟩ := src U G conn vt reg
  obtain ⟨L⟩ := design D pkg.packets.2.2.2.1.big rfl
  obtain ⟨P⟩ := Design.pipeline rfl prep L pkg room
  exact ⟨V,fv,Γ,J,orig,Z,R,prep,p,j,s,W,F,pkg,room,D,A,E,L,P,valid,P.realized A E,
    fun sel => last (P.ordinary_cover A E sel)⟩

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaLayoutGraphs

/- Lax983985Proofs.VistaMainSelection -/
section PartVistaMainSelection

/- # Hamilton cycle reduction to the return and marking choices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count

/-- Remaining choices for an already constructed layout. -/
def SelectionStep : Prop :=
  ∀ n : ℕ, ∀ ρ : ℝ, 0 < n → 0 < ρ → ∀ᶠ d : ℕ in atTop,
    ∀ (U V : Type) [Fintype U] [Fintype V] (G : SimpleGraph U) (Γ J : SimpleGraph V)
      (orig : Γ →g G) (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n →
      ∀ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
        (s : Draw (Positions p.parts)) (W F : Weight V), Facilities J p j s Z.ncard W F (1/4) ρ →
          1 ≤ ρ * scale d →
          ∀ (D : TableOfBands j d) (A : Assignment J p j s D Z.ncard)
            (E : Star p j s (D.idx true)) (L : Design D) (P : Design.Pipeline J p s L Z.ncard),
            Guarantee A → P.Realized A E → P.Selection A E

variable [UseFlow] [UseChoices] [UseSwitches] [UseWeights] [UseTrees] [UseExits] [UseTransfer] [UseCover] in
theorem main_of_selection (step : SelectionStep) : ConstructionStatement := by
  obtain ⟨n,ρ,np,rp,all⟩ := layout_graphs
  have h : ∀ᶠ d : ℕ in atTop, ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
      G.Connected → VertexTransitive G → Regular G d → Assembled G := by
    filter_upwards [all,step n ρ np rp] with d src pick U fu G conn vt reg
    obtain ⟨V,fv,Γ,J,orig,Z,R,prep,p,j,s,W,F,pkg,room,D,A,E,L,P,r,f,last⟩ := src U G conn vt reg
    exact last (pick U V G Γ J orig Z R prep p j s W F pkg room D A E L P r f)
  obtain ⟨d₀,bound⟩ := eventually_atTop.1 h
  exact ⟨d₀,fun U _ G d conn vt reg hd => bound d hd U G conn vt reg⟩

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaMainSelection

/- Lax983985Proofs.VistaMainReturns -/
section PartVistaMainReturns

/- # Reduction of the Hamilton cycle theorem to short return exclusion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count

open Design.Pipeline

/-- Short returns must be excluded uniformly in the completion of the
variable row. All choices of marks and terminal roots are handled later. -/
def ReturnStep : Prop :=
  ∀ n : ℕ, ∀ ρ : ℝ, 0 < n → 0 < ρ → ∀ᶠ d : ℕ in atTop,
    ∀ (U V : Type) [Fintype U] [Fintype V] (G : SimpleGraph U) (Γ J : SimpleGraph V)
      (orig : Γ →g G) (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n →
      ∀ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
        (s : Draw (Positions p.parts)) (W F : Weight V), Facilities J p j s Z.ncard W F (1/4) ρ →
          1 ≤ ρ * scale d →
          ∀ (D : TableOfBands j d) (L : Design D) (P : Design.Pipeline J p s L Z.ncard),
            ∃ C : P.Choices, C.Safe (horizon (qCount (scale d)) Z.ncard)

variable [UseExits] [UseMarks] in
theorem selection_of_returns (step : ReturnStep) : SelectionStep := by
  intro n ρ np rp
  filter_upwards [step n ρ np rp,eventually_window,cost_room 1 (by norm_num)] with d pick w lg
  intro U V fu fv G Γ J orig Z R prep p j s W F all room D A E L P _ _
  obtain ⟨C,ok⟩ := pick U V G Γ J orig Z R prep p j s W F all room D L P
  exact P.of_safe all.packets rfl prep A E w (by simpa using lg) C ok

variable [UseFlow] [UseChoices] [UseSwitches] [UseWeights] [UseTrees] [UseExits] [UseTransfer] [UseMarks] [UseCover] in
theorem main_of_returns (step : ReturnStep) : ConstructionStatement :=
  main_of_selection (selection_of_returns step)

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaMainReturns

/- Lax983985Proofs.VistaMainEstimate -/
section PartVistaMainEstimate

/- # Reduction of the Hamilton cycle theorem to a return counting estimate -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count

open Design.Pipeline

/-- The remaining numerical estimate for live return sets. -/
def EstimateStep : Prop :=
  ∀ n : ℕ, ∀ ρ : ℝ, 0 < n → 0 < ρ → ∀ᶠ d : ℕ in atTop,
    ∀ (U V : Type) [Fintype U] [Fintype V] (G : SimpleGraph U) (Γ J : SimpleGraph V)
      (orig : Γ →g G) (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n →
      ∀ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
        (s : Draw (Positions p.parts)) (W F : Weight V), Facilities J p j s Z.ncard W F (1/4) ρ →
          1 ≤ ρ * scale d →
          ∀ (D : TableOfBands j d) (L : Design D) (P : Design.Pipeline J p s L Z.ncard),
            ∃ (m : ℕ) (rank : Option (Row d) → Fin m),
              P.Counted rank (32*horizon (qCount (scale d)) Z.ncard)

theorem returns_of_estimate (step : EstimateStep) : ReturnStep := by
  intro n ρ np rp
  filter_upwards [step n ρ np rp] with d pick
  intro U V fu fv G Γ J orig Z R prep p j s W F all room D L P
  obtain ⟨m,rank,h⟩ := pick U V G Γ J orig Z R prep p j s W F all room D L P
  exact P.safe_of_estimate rank h

variable [UseFlow] [UseChoices] [UseSwitches] [UseWeights] [UseTrees] [UseExits] [UseTransfer] [UseMarks] [UseCover] in
theorem main_of_estimate (step : EstimateStep) : ConstructionStatement :=
  main_of_returns (returns_of_estimate step)

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaMainEstimate

/- Lax983985Proofs.VistaMainModel -/
section PartVistaMainModel

/- # Reduction to local walks on the actual chain network -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count

open Design.Pipeline

/-- A concrete encoding problem on the chain network. The probability,
counting and matrix product estimates follow from this representation. -/
def ModelStep : Prop :=
  ∀ n : ℕ, ∀ ρ : ℝ, 0 < n → 0 < ρ → ∀ᶠ d : ℕ in atTop,
    ∀ (U V : Type) [Fintype U] [Fintype V] (G : SimpleGraph U) (Γ J : SimpleGraph V)
      (orig : Γ →g G) (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n →
      ∀ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
        (s : Draw (Positions p.parts)) (W F : Weight V), Facilities J p j s Z.ncard W F (1/4) ρ →
          1 ≤ ρ * scale d →
          ∀ (D : TableOfBands j d) (L : Design D) (P : Design.Pipeline J p s L Z.ncard),
            ∃ (m : ℕ) (rank : Option (Row d) → Fin m) (big : 2 ≤ scale d),
              Joint.Compressed (P.network rank) (32*horizon (qCount (scale d)) Z.ncard)
                (P.stage rank) big

theorem estimate_of_model (step : ModelStep) : EstimateStep := by
  intro n ρ np rp
  filter_upwards [step n ρ np rp] with d pick
  intro U V fu fv G Γ J orig Z R prep p j s W F all room D L P
  obtain ⟨m,rank,big,h⟩ := pick U V G Γ J orig Z R prep p j s W F all room D L P
  exact ⟨m,rank,Joint.Compressed.counted big h⟩

variable [UseFlow] [UseChoices] [UseSwitches] [UseWeights] [UseTrees] [UseExits] [UseTransfer] [UseMarks] [UseCover] in
theorem main_of_model (step : ModelStep) : ConstructionStatement :=
  main_of_estimate (estimate_of_model step)

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaMainModel

/- Lax983985Proofs.VistaMainLocal -/
section PartVistaMainLocal

/- # A local step criterion for the Hamilton cycle theorem -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count

open Design.Pipeline

open ReturnBounds

/-- Local link, turn and closing steps, with matrix estimates.
The rank schedule and choice of norm regime are already prescribed. -/
def LocalStep : Prop :=
  ∀ n : ℕ, ∀ ρ : ℝ, 0 < n → 0 < ρ → ∀ᶠ d : ℕ in atTop,
    ∀ (U V : Type) [Fintype U] [Fintype V] (G : SimpleGraph U) (Γ J : SimpleGraph V)
      (orig : Γ →g G) (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n →
      ∀ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
        (s : Draw (Positions p.parts)) (W F : Weight V), Facilities J p j s Z.ncard W F (1/4) ρ →
          1 ≤ ρ * scale d →
          ∀ (D : TableOfBands j d) (L : Design D) (P : Design.Pipeline J p s L Z.ncard),
            ∀ (m : ℕ) (rank : Option (Row d) → Fin m) (big : 2 ≤ scale d),
              Ranked Z.ncard rank → P.LocalMoves rank big

theorem model_of_local (step : LocalStep) : ModelStep := by
  intro n ρ np rp
  filter_upwards [step n ρ np rp,ReturnBounds.eventual] with d pick window
  intro U V fu fv G Γ J orig Z R prep p j s W F all room D L P
  obtain ⟨m,rank,chosen⟩ := ranks Z.ncard d
  have big : 2 ≤ scale d := by linarith [window.2.1]
  have h := pick U V G Γ J orig Z R prep p j s W F all room D L P m rank big chosen
  exact ⟨m,rank,big,P.compressed rank big window chosen h⟩

variable [UseFlow] [UseChoices] [UseSwitches] [UseWeights] [UseTrees] [UseExits] [UseTransfer] [UseMarks] [UseCover] in
theorem main_of_local (step : LocalStep) : ConstructionStatement :=
  main_of_model (model_of_local step)

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaMainLocal

/- Lax983985Proofs.VistaMainLinkModel -/
section PartVistaMainLinkModel

/- # Reduction to the compressed stretches making up each link -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count

open Design.Pipeline

open ReturnBounds

/-- The remaining geometric construction on the actual links. -/
def LinkStep : Prop :=
  ∀ n : ℕ, ∀ ρ : ℝ, 0 < n → 0 < ρ → ∀ᶠ d : ℕ in atTop,
    ∀ (U V : Type) [Fintype U] [Fintype V] (G : SimpleGraph U) (Γ J : SimpleGraph V)
      (orig : Γ →g G) (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n →
      ∀ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
        (s : Draw (Positions p.parts)) (W F : Weight V), Facilities J p j s Z.ncard W F (1/4) ρ →
          1 ≤ ρ * scale d →
          ∀ (D : TableOfBands j d) (L : Design D) (P : Design.Pipeline J p s L Z.ncard),
            ∀ (m : ℕ) (rank : Option (Row d) → Fin m) (big : 2 ≤ scale d),
              Ranked Z.ncard rank → P.LinkModel rank big

theorem local_of_links (step : LinkStep) : LocalStep := by
  intro n ρ np rp
  filter_upwards [step n ρ np rp,Trees.eventually_closing,eventually_ge_atTop (1:ℕ)] with d pick w dp
  intro U V fu fv G Γ J orig Z R prep p j s W F all room D L P m rank big chosen
  exact P.moves_of_links rank big dp w
    (pick U V G Γ J orig Z R prep p j s W F all room D L P m rank big chosen)

variable [UseFlow] [UseChoices] [UseSwitches] [UseWeights] [UseTrees] [UseExits] [UseTransfer] [UseMarks] [UseCover] in
theorem main_of_link_model (step : LinkStep) : ConstructionStatement :=
  main_of_local (local_of_links step)

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaMainLinkModel

/- Lax983985Proofs.VistaMainOrdinary -/
section PartVistaMainOrdinary

/- # Hamilton cycles from the remaining ordinary link estimates -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count

open Design.Pipeline

open ReturnBounds

/-- The remaining geometric construction on the actual links. -/
def OrdinaryStep : Prop :=
  ∀ n : ℕ, ∀ ρ : ℝ, 0 < n → 0 < ρ → ∀ᶠ d : ℕ in atTop,
    ∀ (U V : Type) [Fintype U] [Fintype V] (G : SimpleGraph U) (Γ J : SimpleGraph V)
      (orig : Γ →g G) (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n →
      ∀ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
        (s : Draw (Positions p.parts)) (W F : Weight V), Facilities J p j s Z.ncard W F (1/4) ρ →
          1 ≤ ρ * scale d →
          ∀ (D : TableOfBands j d) (L : Design D) (P : Design.Pipeline J p s L Z.ncard),
            ∀ (m : ℕ) (rank : Option (Row d) → Fin m) (big : 2 ≤ scale d),
              Ranked Z.ncard rank → P.OrdinaryModel rank big

theorem links_of_ordinary (step : OrdinaryStep) : LinkStep := by
  intro n ρ np rp
  filter_upwards [step n ρ np rp] with d pick
  intro U V fu fv G Γ J orig Z R prep p j s W F all room D L P m rank big chosen
  exact P.links_of_ordinary rank big
    (pick U V G Γ J orig Z R prep p j s W F all room D L P m rank big chosen)

variable [UseFlow] [UseChoices] [UseSwitches] [UseWeights] [UseTrees] [UseExits] [UseTransfer] [UseMarks] [UseCover] in
theorem main_of_ordinary (step : OrdinaryStep) : ConstructionStatement :=
  main_of_link_model (links_of_ordinary step)

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaMainOrdinary

/- Lax983985Proofs.VistaMainStretch -/
section PartVistaMainStretch

/- # A sufficient local model for individual ordinary links -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count

open Design.Pipeline

open ReturnBounds

/-- The remaining geometric construction on the actual links. -/
def StretchStep : Prop :=
  ∀ n : ℕ, ∀ ρ : ℝ, 0 < n → 0 < ρ → ∀ᶠ d : ℕ in atTop,
    ∀ (U V : Type) [Fintype U] [Fintype V] (G : SimpleGraph U) (Γ J : SimpleGraph V)
      (orig : Γ →g G) (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n →
      ∀ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
        (s : Draw (Positions p.parts)) (W F : Weight V), Facilities J p j s Z.ncard W F (1/4) ρ →
          1 ≤ ρ * scale d →
          ∀ (D : TableOfBands j d) (L : Design D) (P : Design.Pipeline J p s L Z.ncard),
            ∀ (m : ℕ) (rank : Option (Row d) → Fin m) (big : 2 ≤ scale d),
              Ranked Z.ncard rank → P.StretchModel rank big

theorem ordinary_of_stretches (step : StretchStep) : OrdinaryStep := by
  intro n ρ np rp
  filter_upwards [step n ρ np rp,ReturnBounds.eventual] with d pick w
  intro U V fu fv G Γ J orig Z R prep p j s W F all room D L P m rank big chosen
  exact P.ordinary_of_stretches rank big (by linarith [w.2.1])
    (pick U V G Γ J orig Z R prep p j s W F all room D L P m rank big chosen)

variable [UseFlow] [UseChoices] [UseSwitches] [UseWeights] [UseTrees] [UseExits] [UseTransfer] [UseMarks] [UseCover] in
theorem main_of_stretches (step : StretchStep) : ConstructionStatement :=
  main_of_ordinary (ordinary_of_stretches step)

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaMainStretch

/- Lax983985Proofs.ModelDischarge -/
section PartModelDischarge

/- # Unconditional construction of the ordinary link model -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Roles
open Shuffle (Draw)
namespace Layout
open Access Access.TableOfBands Trees
set_option maxRecDepth 6000
attribute [local irreducible] Layout.count

open Design.Pipeline

lemma cheap_degree : ∀ᶠ d : ℕ in atTop, log ((d:ℝ)+2) ≤ scale d := by
  filter_upwards [eventually_ready,cost_room 20002 (by norm_num)] with d room small
  calc
    _ ≤ log ((d:ℝ)*3) := Real.log_le_log (by positivity) (by linarith [room.dp])
    _ ≤ scale d := by
      rw [Real.log_mul room.dp'.ne' (by norm_num)]
      linarith only [small,room.ratio,room.lg,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

variable [Ten.Layers.Stretches.UseStretches] in
theorem stretch_step : StretchStep := by
  intro n ρ _ _
  filter_upwards [eventually_ge_atTop (1:ℕ),cheap_degree,
    scale_grows.eventually (eventually_ge_atTop 26000000),
    scale_grows.eventually (eventually_ge_atTop letters),
    scale_grows.eventually (eventually_ge_atTop (4*72^4:ℝ))] with d dp cheap big size cost
  intro U V fu fv G Γ J orig Z R prep p j s W F all room D L P m rank two chosen
  exact P.local_model rank two size cost (P.volume dp big cheap)

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartModelDischarge

/- Lax983985Proofs.ModelHamilton -/
section PartModelHamilton

/- # Hamilton cycles in connected vertex-transitive graphs of large degree -/


open SimpleGraph

namespace Lax983985Proofs

variable [UseFlow] [UseChoices] [UseSwitches] [UseWeights] [UseTrees] [UseExits] [UseTransfer] [UseMarks] [UseCover] [Ten.Layers.Stretches.UseStretches] in
/-- At this point the exterior and the two states of every switch are fixed. -/
theorem frame_construction : Ten.Layers.ConstructionStatement :=
  Ten.Layers.Layout.main_of_stretches Ten.Layers.Layout.stretch_step

/-- Specialize the separate arguments to their proofs. This route does not
use any statement from the archive. -/
theorem network_construction :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
      G.Connected → VertexTransitive G → Regular G d → d₀ ≤ d →
      ∃ (I : Type) (_ : Finite I), Nonempty (Network G I) := by
  let _ : UseFlow := ⟨@Orientation.cut_criterion⟩
  let _ : UseChoices := ⟨@Selection.weighted_choices⟩
  let _ : UseSwitches := ⟨Short.switchinput⟩
  let _ : UseWeights := ⟨@Metric.Seven.regular_metric⟩
  let _ : UseTrees := ⟨@Ten.Layers.Exchange.select⟩
  let _ : UseExits := ⟨by
    intro E X K fe D l r g pos owner conn low
    exact Ten.Layers.Exits.select (g := g) (l := l) (r := r) pos owner conn low⟩
  let _ : UseTransfer := ⟨@Transfer.transfer⟩
  let _ : UseMarks := ⟨by
    intro I B C fi fb fc p η H h block r few opp s len times T
    exact Seven.Marks.choose block r few opp s len times T⟩
  let _ : UseCycles := ⟨by
    intro X C S h fx fc big hits tree short
    exact S.choose big hits tree short⟩
  let _ : UseCover := ⟨by
    intro X C W S G U Q D fc fw fx h big hits nb ex short
    exact D.forest big hits (S.tree nb ex) short⟩
  let _ : Ten.Layers.Stretches.UseStretches := ⟨@Ten.Layers.Stretches.unique⟩
  obtain ⟨d₀,h⟩ := frame_construction
  refine ⟨d₀,?_⟩
  intro V ft G d conn vt reg hd
  obtain ⟨I,fin,F,⟨P⟩⟩ := h V G d conn vt reg hd
  exact ⟨I,fin,⟨F.complete P⟩⟩

/-- The main theorem. A single degree threshold works for every graph order. -/
theorem hamilton_cycles : MainStatement := by
  obtain ⟨d₀,build⟩ := network_construction
  refine ⟨d₀,?_⟩
  intro V ft G d conn vt reg hd
  let _ : Nonempty V := conn.nonempty
  obtain ⟨I,fin,⟨net⟩⟩ := build V G d conn vt reg hd
  exact net.hasTour

universe u

/-- An equivalent formulation in Mathlib's graph language, valid on finite
vertex types in any universe. The degree hypothesis is only a lower bound.
Transitivity implies equality of degrees. -/
theorem exists_hamiltonian_cycle :
    ∃ d₀ : ℕ, ∀ (V : Type u) [Finite V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
      (∀ v : V, d₀ ≤ (G.neighborSet v).ncard) →
      ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle := by
  classical
  obtain ⟨d₀,main⟩ := hamilton_cycles
  refine ⟨d₀,?_⟩
  intro V fin dec G conn tr large
  let := Fintype.ofFinite V
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let f : H ≃g G := Iso.comap e G
  have hc : H.Connected := f.connected_iff.mpr conn
  have ht : VertexTransitive H := by
    intro x y
    obtain ⟨φ,h⟩ := tr (f x) (f y)
    refine ⟨f.trans (φ.trans f.symm),?_⟩
    change f.symm (φ (f x)) = y
    rw [h,f.symm_apply_apply]
  obtain ⟨x⟩ := hc.nonempty
  have minDeg : d₀ ≤ (H.neighborSet x).ncard := by
    have h := large (f x)
    rw [ncard_neighborSet] at h ⊢
    rwa [f.degree_eq] at h
  obtain ⟨v,p,h⟩ := hasTour_iff.mp (main _ H _ hc ht (ht.regular x) minDeg)
  exact ⟨f v,p.map f.toHom,h.map f.toEquiv.bijective⟩

end Lax983985Proofs

end PartModelHamilton

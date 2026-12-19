import Lax983985.RootedCover
import Lax983985.AnyPairing
import Lax983985.Construction
import Lax983985Proofs.CycleOpening

open SimpleGraph Lax983985 Finset
open scoped Classical
namespace Lax983985Proofs.Results
noncomputable section

variable {V I : Type} {G : SimpleGraph V}

def showFrame (F : Frame G I) : Roots.Frame G I :=
  ⟨fun i => displaySwitch (F.sw i),F.fixed,F.K,F.unused,F.roots,F.separate,F.fixed_le,F.K_le,
    F.sites,F.avoid,F.distinct,F.on_site,F.off_site,F.access,F.exits⟩

def readFrame (F : Roots.Frame G I) : Frame G I :=
  ⟨fun i => readSwitch (F.sw i),F.fixed,F.K,F.unused,F.roots,F.separate,F.fixed_le,F.K_le,
    F.sites,F.avoid,F.distinct,F.on_site,F.off_site,F.access,F.exits⟩

/--
---
conclusion: Lax983985.RootedCover.exists_frame
assumptions:
  - Lax983985.Flow.cut_criterion
  - Lax983985.Choices.avoid
  - Lax983985.ShortSwitch.exists_short
  - Lax983985.Weights.invariant
  - Lax983985.Exchange.select
  - Lax983985.ExitTree.select
  - Lax983985.Transfer.disjoint_paths
  - Lax983985.Marking.hit_lists
  - Lax983985.PathCover.open_cycles
  - Lax983985.FixedPaths.unique_end
---
Reserve space for switches and for the connections to their
terminals. The cut and weighting estimates allow paths to be routed
through the layers. Select a tree of connections using distinct
exits.

The cuts in the cycle packing determine the roots. In controlling
short returns, each segment of fixed edges has at most one possible
other end. Choose separated marks and open the cycles into paths.
Complete the last insertion once the unused part of the reserve
is known. This gives a cover without specifying a pairing of roots.
-/
theorem build_frame :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
      G.Connected → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
      (∀ v : V, (G.neighborSet v).ncard = d) → d₀ ≤ d →
      ∃ (I : Type) (_ : Finite I) (F : Roots.Frame G I),
        Nonempty (Roots.Cover F.K F.unused F.roots) := by
  let _ := signedFlows
  let _ := independentChoices
  let _ := shortSwitches
  let _ := invariantWeights
  let _ := spanning
  let _ := exits
  let _ := transferred
  let _ := marks
  let _ := opening
  let _ := fixed
  obtain ⟨d₀,h⟩ := frame_construction
  refine ⟨d₀,?_⟩
  intro V ft G d conn vt reg hd
  obtain ⟨I,fin,F,⟨P⟩⟩ := h V G d conn vt reg hd
  exact ⟨I,fin,showFrame F,⟨⟨P.paths,P.allowed,P.degree,P.escapes⟩⟩⟩

/--
---
conclusion: Lax983985.AnyPairing.complete
assumptions:
---
Add the covering paths to the fixed edges. Their degrees fill
exactly the deficits at the roots and at unused vertices. Every
unused vertex can reach a root, and each root already has access to
a site. The links between sites are preserved.
-/
theorem complete_exterior :
    ∀ (V I : Type) [Finite V] (G : SimpleGraph V) (F : Roots.Frame G I)
      (P : Roots.Cover F.K F.unused F.roots),
      ∃ N : Switching.Network G I, N.sw = F.sw ∧ N.ext = F.fixed ⊔ P.paths := by
  intro V I fv G F P
  let N := (readFrame F).complete ⟨P.paths,P.allowed,P.degree,P.escapes⟩
  exact ⟨displayNetwork N,rfl,rfl⟩

/--
---
conclusion: Lax983985.Construction.exists_network
assumptions:
  - Lax983985.RootedCover.exists_frame
  - Lax983985.AnyPairing.complete
---
Choose a frame together with a rooted path cover. Complete the
exterior with this cover. The pairing produced by the cover is
immaterial, so all switch states remain available.
-/
theorem build_network :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
      G.Connected → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
      (∀ v : V, (G.neighborSet v).ncard = d) → d₀ ≤ d →
      ∃ (I : Type) (_ : Finite I), Nonempty (Switching.Network G I) := by
  obtain ⟨d₀,h⟩ := Lax983985.RootedCover.exists_frame
  refine ⟨d₀,?_⟩
  intro V ft G d conn vt reg hd
  obtain ⟨I,fin,F,⟨P⟩⟩ := h V G d conn vt reg hd
  obtain ⟨N,_,_⟩ := Lax983985.AnyPairing.complete V I G F P
  exact ⟨I,fin,⟨N⟩⟩

end
end Lax983985Proofs.Results

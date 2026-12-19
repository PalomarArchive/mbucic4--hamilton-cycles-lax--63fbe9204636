import Lax983985.ReturnTree
import Lax983985.Alternating
import Lax983985.PathCover
import Lax983985Proofs.Routing

open SimpleGraph Lax983985 Finset
open scoped Classical
namespace Lax983985Proofs.Results
noncomputable section

variable {X C : Type}

def readSystem (S : Positions.System X C) : Ten.Phase.System X C :=
  ⟨S.label,S.link,S.back,S.turn,S.undo,S.stay,S.mark,S.same⟩

def showSystem (S : Ten.Phase.System X C) : Positions.System X C :=
  ⟨S.label,S.link,S.back,S.turn,S.undo,S.stay,S.mark,S.same⟩

section
variable (S : Positions.System X C)

lemma sameWalk (x : X) (l : List Bool) : (readSystem S).go x l = S.go x l := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => exact ih (S.step x b)

lemma sameGood (x : X) (l : List Bool) : (readSystem S).Good x l ↔ S.unmarked x l := by
  induction l generalizing x with
  | nil => exact Iff.rfl
  | cons b l ih => exact and_congr Iff.rfl (ih (S.step x b))

lemma sameLabels (x : X) (l : List Bool) : (readSystem S).seen x l = S.labels x l := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => exact congrArg (List.cons (S.label x)) (ih (S.step x b))

lemma sameTurns (x : X) (l : List Bool) (z : C → Bool) :
    (readSystem S).Fits x l z ↔ S.follows x l z := by
  induction l generalizing x with
  | nil => exact Iff.rfl
  | cons b l ih => exact and_congr Iff.rfl (ih (S.step x b))

lemma sameHits (h : ℕ) : (readSystem S).Hits h ↔ S.hits h := by
  simp only [Ten.Phase.System.Hits,Positions.System.hits,Ten.Phase.mem_words,sameGood]

lemma sameTree (h : ℕ) : (readSystem S).Tree h ↔ S.tree h := by
  simp only [Ten.Phase.System.Tree,Positions.System.tree,sameWalk]
  exact Iff.rfl

lemma sameClear (z : C → Bool) : (readSystem S).Clear z ↔ S.clear z := by
  simp only [Ten.Phase.System.Clear,Positions.System.clear,sameGood,sameTurns,sameLabels]

lemma sameTrips (x : X) (l : List X) (y : X) :
    (readSystem S).Trip x l y ↔ ReturnTree.Trip S x l y := by
  constructor
  · intro t
    induction t with
    | one a => exact .one _
    | more n _ ih => exact .more n ih
  · intro t
    induction t with
    | one a => exact .one _
    | more n _ ih => exact .more n ih

lemma sameReturns (m : ℕ) : (readSystem S).NoReturns m ↔ ReturnTree.avoids S m := by
  simp only [Ten.Phase.System.NoReturns,ReturnTree.avoids,sameTrips]
  exact Iff.rfl

end

open Lax983985.ReturnTree in
/--
---
conclusion: Lax983985.ReturnTree.tree_of_no_returns
assumptions:
---
Suppose two short words reach the same cycle label. Cancel their
common beginning. The remaining branches give a short return, after
removing repeated links. The two possible turns at the branching
point are distinct, so the return cannot be trivial.
-/
theorem distinct_branches :
    ∀ (X C : Type) (S : Positions.System X C) (h : ℕ),
      distinctTurns S → avoids S (32*h) → S.tree h := by
  intro X C S h nb ex
  exact (sameTree S h).mp ((readSystem S).tree ⟨nb.1,nb.2⟩ ((sameReturns S _).mpr ex))

/--
---
conclusion: Lax983985.Alternating.choose
assumptions:
  - Lax983985.Choices.avoid
---
Choose one bit for each cycle. A bad event specifies a walk following
those bits which avoids marks and repeats a label. Use the tree and
hitting conditions to bound the costs of these events. The weighted
choice lemma gives a simultaneous choice avoiding them.
-/
theorem matching_choices :
    ∀ (X C : Type) [Fintype X] [Fintype C] (S : Positions.System X C) (h : ℕ),
      8 ≤ h → S.hits h → S.tree h → S.short h → ∃ z : C → Bool, S.clear z := by
  intro X C fx fc S h big hits tree short
  let _ := independentChoices
  obtain ⟨z,clear⟩ := (readSystem S).choose big ((sameHits S _).mpr hits)
    ((sameTree S _).mpr tree) short
  exact ⟨z,(sameClear S z).mp clear⟩

theorem matchings : UseCycles := ⟨by
  intro X C S h fx fc big hits tree short
  obtain ⟨z,clear⟩ := Lax983985.Alternating.choose X C (showSystem S) h big
    ((sameHits (showSystem S) h).mp hits) ((sameTree (showSystem S) h).mp tree) short
  exact ⟨z,(sameClear (showSystem S) z).mpr clear⟩⟩

open Lax983985.PathCover in
/--
---
conclusion: Lax983985.PathCover.open_cycles
assumptions:
  - Lax983985.ReturnTree.tree_of_no_returns
  - Lax983985.Alternating.choose
---
The short return condition gives the tree of possible walks. Select
the alternating matchings and add their edges to the links. The
degrees are now correct. Any cycle would give an unmarked walk
repeating a label, which the choice of matchings excludes.
-/
theorem open_cycles :
    ∀ (X C V : Type) [Fintype X] [Fintype C] [Fintype V]
      (S : Positions.System X C) (G : SimpleGraph V) (U Q : Set V),
      Layout S G U Q → ∀ h : ℕ, 8 ≤ h → S.hits h →
      ReturnTree.distinctTurns S → ReturnTree.avoids S (32*h) → S.short h →
      Nonempty (Forest G U Q) := by
  intro X C V fx fc fv S G U Q D h big hits nb ex short
  let _ := matchings
  have tree := Lax983985.ReturnTree.tree_of_no_returns X C S h nb ex
  let F : Ten.Phase.Layout (readSystem S) G U Q :=
    ⟨D.pos,D.inside,D.disjoint,⟨D.links.paths,D.links.sub,D.links.degree,D.links.acyclic⟩,
      D.cycle,D.free,D.cut,D.whole⟩
  obtain ⟨R⟩ := F.forest big ((sameHits S h).mpr hits) ((sameTree S h).mpr tree) short
  exact ⟨⟨R.paths,R.allowed,R.degree,R.acyclic⟩⟩

theorem opening : UseCover := ⟨by
  intro X C W S G U Q D fc fw fx h big hits nb ex short
  obtain ⟨F⟩ := Lax983985.PathCover.open_cycles X C W (showSystem S) G U Q
    ⟨D.pos,D.inside,D.sep,⟨D.links.paths,D.links.allowed,D.links.degree,D.links.acyclic⟩,
      D.cycle,D.free,D.cut,D.whole⟩ h big ((sameHits (showSystem S) h).mp hits)
    ⟨nb.diff,nb.two⟩ ((sameReturns (showSystem S) _).mp ex) short
  exact ⟨⟨F.paths,F.sub,F.degree,F.acyclic⟩⟩⟩

end
end Lax983985Proofs.Results

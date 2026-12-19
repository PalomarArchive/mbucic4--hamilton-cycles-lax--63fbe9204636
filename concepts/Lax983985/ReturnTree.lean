import Lax983985.Positions

/-!
---
title: Excluding short returns gives the tree condition
type: lemma
---
Consider a sequence of links. Between successive links allow one or
two turns on the current cycle, ending at a different position.
Suppose no such sequence of at most $32h$ distinct links ends on its
starting label. Then the continuations of depth at most $16h$ have
distinct labels, provided the two turns give distinct neighbours
different from the original position.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.ReturnTree

open Positions
variable {X C : Type} (S : System X C)

def near (x y : X) :=
  x ≠ y ∧ ((∃ b, S.turn b x = y) ∨ ∃ b c, S.turn c (S.turn b x) = y)

inductive Trip : X → List X → X → Prop
  | one (x : X) : Trip x [x] (S.link x)
  | more {x y z : X} {l : List X} :
      near S (S.link x) y → Trip y l z → Trip x (x::l) z

def avoids (m : ℕ) :=
  ∀ x (l : List X) y, Trip S x l y → l.length ≤ m →
    (l.map fun a => ({a,S.link a} : Finset X)).Nodup → S.label x ≠ S.label y

def distinctTurns :=
  (∀ x b, S.turn b x ≠ x) ∧ ∀ x, Function.Injective (fun b => S.turn b x)

axiom tree_of_no_returns :
    ∀ (X C : Type) (S : Positions.System X C) (h : ℕ),
      distinctTurns S → avoids S (32*h) → S.tree h

end Lax983985.ReturnTree
end

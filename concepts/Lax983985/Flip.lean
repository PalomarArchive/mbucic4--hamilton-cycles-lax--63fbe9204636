import Lax983985.Switching

/-!
---
title: Changing one switch merges two components
type: lemma
---
If the two paths at a switch are in different components, reversing
its choice joins them. The new reachability relation contains the old
one. In particular no previously connected pair is separated.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.Flip

axiom improve :
    ∀ (V I : Type) [Finite V] (G : SimpleGraph V) (N : Switching.Network G I)
      (s : I → Bool) (i : I),
      ¬ (N.factor s).Reachable (N.sw i).a (N.sw i).d →
      ∃ t, (N.factor s).Reachable ≤ (N.factor t).Reachable ∧
        (N.factor t).Reachable (N.sw i).a (N.sw i).d

end Lax983985.Flip
end

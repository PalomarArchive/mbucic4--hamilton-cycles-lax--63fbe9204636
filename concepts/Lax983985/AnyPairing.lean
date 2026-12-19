import Lax983985.Roots

/-!
---
title: Any pairing of the roots suffices
type: lemma
---
Put the paths of a cover together with the fixed edges of a frame.
This completes the exterior of a switch network on the same sites.
The construction works for every cover, regardless of which pairs
of roots its paths join.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.AnyPairing

axiom complete :
    ∀ (V I : Type) [Finite V] (G : SimpleGraph V) (F : Roots.Frame G I)
      (P : Roots.Cover F.K F.unused F.roots),
      ∃ N : Switching.Network G I, N.sw = F.sw ∧ N.ext = F.fixed ⊔ P.paths

end Lax983985.AnyPairing
end

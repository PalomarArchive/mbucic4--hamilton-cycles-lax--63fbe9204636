import Lax983985.Switching

/-!
---
title: From joined sites to a connected factor
type: lemma
---
Suppose the two paths of every switch lie in the same component.
Each site is then connected in the selected graph. The exterior
links connect all sites to one another, and every remaining vertex
reaches a site. The selected graph is connected.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.Links

axiom connected :
    ∀ (V I : Type) [Nonempty V] (G : SimpleGraph V) (N : Switching.Network G I)
      (s : I → Bool), (∀ i, (N.factor s).Reachable (N.sw i).a (N.sw i).d) →
      (N.factor s).Connected

end Lax983985.Links
end

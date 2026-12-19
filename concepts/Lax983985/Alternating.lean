import Lax983985.Positions

/-!
---
title: One alternating matching per cycle
type: lemma
---
Let $h\geq 8$. Suppose the tree condition holds, every position can
reach a marked link in at most $h$ steps and each label occurs at most
$2^h$ times. One can choose a single bit per label so that every
walk respecting the choices and avoiding the marked links uses
distinct decision labels. In particular, an uncut circuit cannot
survive.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.Alternating

axiom choose :
    ∀ (X C : Type) [Fintype X] [Fintype C] (S : Positions.System X C) (h : ℕ),
      8 ≤ h → S.hits h → S.tree h → S.short h → ∃ z : C → Bool, S.clear z

end Lax983985.Alternating
end

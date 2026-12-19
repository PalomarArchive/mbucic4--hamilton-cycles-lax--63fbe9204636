import Lax983985.Flow
import Lax983985.Choices
import Lax983985.ShortSwitch
import Lax983985.Weights
import Lax983985Proofs.Conclusion

open SimpleGraph Lax983985 Finset
open scoped Classical
namespace Lax983985Proofs.Results
noncomputable section

variable {V I : Type} {G : SimpleGraph V}

/- The public structures use only Mathlib. These maps preserve the vertices,
walks, exterior graph and proofs of the local conditions field by field. -/
def displaySwitch (S : Switch G) : Switching.Switch G :=
  ⟨S.site,S.a,S.d,S.mid,S.left,S.right,S.left_path,S.right_path,
    S.left_ne,S.right_ne,S.separate,S.cover⟩

def displayNetwork (N : Network G I) : Switching.Network G I where
  sw i := displaySwitch (N.sw i)
  ext := N.ext
  ext_le := N.ext_le
  disjoint := N.disjoint
  edge_disjoint := N.edge_disjoint
  on_site := N.on_site
  off_site := N.off_site
  meets := N.meets
  links := N.links

def readSwitch (S : Switching.Switch G) : Switch G :=
  ⟨S.site,S.a,S.d,S.mid,S.left,S.right,S.left_path,S.right_path,
    S.left_ne,S.right_ne,S.separate,S.cover⟩

def readNetwork (N : Switching.Network G I) : Network G I where
  sw i := readSwitch (N.sw i)
  ext := N.ext
  ext_le := N.ext_le
  disjoint := N.disjoint
  edge_disjoint := N.edge_disjoint
  on_site := N.on_site
  off_site := N.off_site
  meets := N.meets
  links := N.links

section Weights
variable [Fintype V]

def presentWeight (W : Weight V) : Weights.Kernel V :=
  ⟨W.w,W.nn,W.symm,W.stochastic⟩

def takeWeight (W : Weights.Kernel V) : Weight V :=
  ⟨W.w,W.nn,W.symm,W.total⟩

end Weights

open Lax983985.Flow in
/--
---
conclusion: Lax983985.Flow.cut_criterion
assumptions:
---
Minimize the squared discrepancy between the target and the actual
divergence in the box of feasible flows. A level set of the residual
would violate a cut inequality unless the minimum is zero. Summing
a feasible flow over a cut proves the converse.
-/
theorem signed_flow :
    ∀ (V E : Type) [Fintype E] [Fintype V] (s t : E → V)
      (h : V → ℝ) (J : E → ℝ) (δ : ℝ), (∀ e, 0 ≤ J e) → 0 ≤ δ →
      ((∃ l, Flow.div s t l = h ∧ ∀ e, |l e| ≤ δ * J e) ↔
       ∀ f : V → ℝ, (∀ v, f v = 0 ∨ f v = 1) →
         |∑ v, h v * f v| ≤ δ * cut s t J f) := by
  intro V E fe fv s t
  exact (Orientation.mk s t).cut_criterion

open Lax983985.Choices in
/--
---
conclusion: Lax983985.Choices.avoid
assumptions:
---
Give each event a charge equal to its probability times the exponential
penalty. Sum the charges of events sharing a coordinate. Induction on
the number of events excluded shows that the surviving mass is positive.
-/
theorem independent_choices :
    ∀ (B I : Type) [Fintype B] (Q : I → Type) [Fintype I] [∀ i, Fintype (Q i)]
      (p : (i : I) → Q i → ℝ), (∀ i, (∀ a, 0 ≤ p i a) ∧ ∑ a, p i a = 1) →
      ∀ (bad : B → (∀ i, Q i) → Prop) (uses : B → Finset I),
      (∀ b, reads (uses b) (bad b)) → (∀ b, (uses b).Nonempty) →
      ∀ η : I → ℝ, (∀ i, η i ≤ 1/2) →
      (∀ i, (∑ b : B, if i ∈ uses b then
        prob p (bad b) * Real.exp (2 * ∑ j ∈ uses b, η j) else 0) ≤ η i) →
      ∃ x, 0 < mass p x ∧ ∀ b, ¬ bad b x := by
  intro B I fb Q fi fq p hp bad uses dep ne η small budget
  exact Selection.weighted_choices p hp bad uses dep ne small budget

/--
---
conclusion: Lax983985.ShortSwitch.exists_short
assumptions:
---
Pass to a dense subgraph whose density is maximal after a logarithmic
correction. Expansion supplies short paths and cycles. The two possible
routings of the four terminals use the same vertices.
-/
theorem short_switch :
    ∃ k : ℕ, 0 < k ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Nonempty V → G.IsBipartite → k * Fintype.card V ≤ G.edgeSet.ncard →
      ∃ S : Switching.Switch G,
        (S.site.ncard : ℝ) ≤ 1000 * Real.log (4 * (Fintype.card V : ℝ)) ^ 4 := by
  obtain ⟨k,h,pos⟩ := Short.switchinput
  refine ⟨k,h,?_⟩
  intro V ft G ne bip many
  obtain ⟨S,small⟩ := pos V G ne bip many
  exact ⟨displaySwitch S,small⟩

open Lax983985.Weights in
/--
---
conclusion: Lax983985.Weights.invariant
assumptions:
---
Optimize the edge estimates over invariant perturbations of the
uniform walk. Transitivity transfers a bound at one vertex to every
vertex. The mixing coefficient gives the lower and upper entry bounds.
-/
theorem invariant_weight :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
      G.Connected → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
      (∀ v, (G.neighborSet v).ncard = d) → 4 ≤ d →
      ∃ P W X : Kernel V, supported G P ∧
        (∀ x y, G.Adj x y → P.w x y = 1/(d:ℝ)) ∧ Bounds G d W ∧
        ∀ x y, W.w x y = (1 - (d:ℝ)^(-(1:ℝ)/2)) * P.w x y +
          (d:ℝ)^(-(1:ℝ)/2) * X.w x y := by
  intro V ft G d conn vt reg large
  obtain ⟨P,W,u,g,⟨X,hn,hs,eq⟩,lo⟩ := Metric.Seven.regular_metric conn vt reg large
  refine ⟨presentWeight P,presentWeight W,presentWeight X,u.supp,u.edge,
    ⟨g.supp,g.positive,g.inv,g.lower,g.cap,g.remainder,lo,g.raw⟩,?_⟩
  intro x y
  subst W
  rfl

theorem shortSwitches : UseSwitches := ⟨by
  obtain ⟨k,h,get⟩ := Lax983985.ShortSwitch.exists_short
  refine ⟨k,h,?_⟩
  intro V ft G ne bip many
  obtain ⟨S,small⟩ := get V G ne bip many
  exact ⟨readSwitch S,small⟩⟩

theorem invariantWeights : UseWeights := ⟨by
  intro V ft G d conn vt reg large
  obtain ⟨P,W,X,supp,edge,g,mix⟩ := Lax983985.Weights.invariant V G d conn vt reg large
  have big : (4 : ℝ) ≤ d := by exact_mod_cast large
  have dp : 0 < (d : ℝ) := by linarith
  let c := (d:ℝ)^(-(1:ℝ)/2)
  have cp : 0 < c := by unfold c; positivity
  have cs : c ≤ 1/2 := by
    have degree : 1/(d:ℝ) = c^2 := by
      unfold c
      rw [pow_two,← Real.rpow_add dp,show -(1:ℝ)/2 + -1/2 = -1 by norm_num,
        Real.rpow_neg_one,one_div]
    have h : 1/(d:ℝ) ≤ 1/4 := by rw [div_le_iff₀ dp]; linarith
    nlinarith only [h,degree]
  refine ⟨takeWeight P,takeWeight W,⟨dp,edge,supp⟩,
    ⟨g.support,g.positive,g.invariant,g.lower,g.upper,g.error,?_,g.raw⟩,
    ⟨takeWeight X,cp.le,cs,?_⟩,g.smooth⟩
  · intro x y adj f
    have le : c ≤ (d:ℝ)^(-(1:ℝ)/4) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact (g.smooth x y adj f).trans
      (mul_le_mul_of_nonneg_right (show 4*c ≤ 1284*(d:ℝ)^(-(1:ℝ)/4) by linarith only [le,cp])
        ((takeWeight W).energy_nonneg _))
  · have eq : (takeWeight W).w =
        (Metric.mix (takeWeight P) (takeWeight X) cp.le cs).w := funext fun x => funext (mix x)
    have unique {A B : Weight V} (k : A.w = B.w) : A = B := by
      cases A
      cases B
      cases k
      rfl
    exact unique eq⟩

theorem signedFlows : UseFlow := ⟨by
  intro V E A fe fv
  exact Lax983985.Flow.cut_criterion V E A.tail A.head⟩

theorem independentChoices : UseChoices := ⟨by
  intro B I fb Q fi fq p hp bad uses dep ne η
  exact Lax983985.Choices.avoid B I Q p hp bad uses dep ne η⟩

end
end Lax983985Proofs.Results

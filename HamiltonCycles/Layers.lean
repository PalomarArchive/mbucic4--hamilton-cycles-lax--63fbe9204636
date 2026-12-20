module

public import HamiltonCycles.Switches

/-! # Rounding and balanced classes -/

@[expose] public section

/- Lovasz.SevenFinish -/
section PartSevenFinish

/-! # Combining access and the cover with the seventh-draft prices -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Seven

open Real Lovasz.Simplified Lovasz.Unified Lovasz.Six Lovasz.Orientation
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

variable {Γ : SimpleGraph W} {orig : Γ →g G} {R : Weight W}
variable (P : Pool orig)

def RootCovering (R : Weight W) (d : ℕ) : Prop :=
  ∃ Q, P.Eligible Q ∧ Charge Subtype.val P.sign R Q d 2900 ∧
    ∀ Z, Q ⊆ Z → Z ⊆ P.zone → Charge Subtype.val P.sign R Z d 2800 →
      Nonempty (Forest (Γ.induce P.selected) Zᶜ Q)

/-- The fixed graph of the frame already includes the special path.
The orientation counts only the edges of the network, in one arbitrary state. -/
structure Realization (R : Weight W) (d : ℕ) (Q : Set P.selected) where
  used : Set P.selected
  contains : Q ⊆ used
  inside : used ⊆ P.zone
  edges : ℕ
  A : Orientation P.selected (Fin edges)
  shores : A.Shores P.sign
  degrees : Profile A used Q P.pos P.neg
  variation : ∀ F, Binary F →
    ∑ e, |A.grad (R.avg F ∘ Subtype.val) e| ≤ priceAt d 2900 * R.energy F
  switches : ℕ
  frame : Frame G (Fin switches)
  unused : frame.unused = P.proj '' usedᶜ
  roots : frame.roots = P.proj '' Q
  allowed : ∀ x ∈ usedᶜ ∪ Q, ∀ y ∈ usedᶜ ∪ Q,
    (Γ.induce P.selected).Adj x y → frame.K.Adj (P.proj x) (P.proj y)

def Access (R : Weight W) (d : ℕ) : Prop :=
  ∀ Q, P.Eligible Q → Nonempty (Realization P R d Q)

theorem finish [Nonempty V] (big : 2 ≤ scale d) (diff : RootBound R d 2900)
    (cover : RootCovering P R d) (access : Access P R d) : HasTour G := by
  obtain ⟨Q,ok,roots,build⟩ := cover
  obtain ⟨D⟩ := access Q ok
  have charge := removal big diff _ roots D.A D.shores P.plus P.minus D.degrees D.variation
  obtain ⟨C⟩ := build D.used D.contains D.inside charge
  have complete : Nonempty (RootCover D.frame.K D.frame.unused D.frame.roots) := by
    rw [D.unused,D.roots]
    exact project_cover C P.proj D.allowed
  obtain ⟨paths⟩ := complete
  exact (D.frame.complete paths).hasTour

end Lovasz.Seven
end

end PartSevenFinish

/- Lovasz.SevenMain -/
section PartSevenMain

/-! # Seventh-draft preparation and the remaining hypotheses for the main theorem -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Seven

open Real Lovasz.Simplified Lovasz.Unified Lovasz.Six Lovasz.Orientation
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

open Filter

structure Prepared (G : SimpleGraph V) (Γ T : SimpleGraph W)
    (orig : Γ →g G) (U : Set V) (R : Weight W) (d k : ℕ) : Prop where
  connected : G.Connected
  transitive : VertexTransitive G
  regular : Regular G d
  least : Least G d U
  locations : Standard orig
  linked : Γ.Connected
  bipartite : Γ.IsBipartite
  symmetry : VertexTransitive Γ
  degrees : Regular Γ d
  graph : FrequentData Γ T d U.ncard k
  metric : Metric.Good Γ (d:ℝ) R
  low : Metric.Seven.Low Γ d R
  blend : ∃ P, Metric.Uniform Γ P d ∧ Metric.Blend P R d
  special : RootBound R d 2900

theorem prepare (input : Short.InputAt k) :
    ∀ᶠ d : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → VertexTransitive G → Regular G d →
    ∃ (W : Type) (_ : Fintype W) (Γ T : SimpleGraph W) (orig : Γ →g G)
      (U : Set V) (R : Weight W), Prepared G Γ T orig U R d k := by
  filter_upwards [Unified.eventually_large,metric_roots 2900] with d big metric V ft G conn vt reg
  obtain ⟨U,least⟩ := least_exists conn.nonempty reg big.1
  by_cases bip : G.IsBipartite
  · obtain ⟨T,data⟩ := frequent_graph input bip vt reg least.1 (by omega : U.ncard ≤ 2*U.ncard)
    obtain ⟨R,good,low,blend,diff⟩ := metric V G conn vt reg
    exact ⟨V,ft,G,T,Hom.id,U,R,conn,vt,reg,least,
      Or.inl ⟨bip,RelIso.refl _,fun _ => rfl⟩,conn,bip,vt,reg,data,good,low,blend,diff⟩
  · have c := Cover.connected conn bip
    have v := Cover.transitive vt
    have r := Cover.regular reg
    obtain ⟨T,data⟩ := frequent_graph input isBipartite_bipartiteDoubleCover v r
      least.1.lift (lifted_order U).le
    obtain ⟨R,good,low,blend,diff⟩ := metric _ _ c v r
    exact ⟨V ⊕ V,inferInstance,G.bipartiteDoubleCover,T,Cover.original,U,R,conn,vt,reg,least,
      Or.inr ⟨bip,RelIso.refl _,fun _ => rfl⟩,c,isBipartite_bipartiteDoubleCover,v,r,data,good,low,blend,diff⟩

/-- The open construction includes the layers and the compatible access and cover
constructions on the same selected locations. No switch lemma is assumed here. -/
def Construction : Prop :=
  ∀ k : ℕ, ∀ᶠ d : ℕ in atTop, ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (Γ T : SimpleGraph W) (orig : Γ →g G) (U : Set V) (R : Weight W),
    Prepared G Γ T orig U R d k → ∃ P : Pool orig, RootCovering P R d ∧ Access P R d

theorem main_of_construction (build : Construction) : MainStatement := by
  obtain ⟨k,_,input⟩ := Short.switchinput
  obtain ⟨d₀,h⟩ := eventually_atTop.mp
    (Unified.eventually_large.and ((prepare input).and (build k)))
  refine ⟨d₀,?_⟩
  intro V ft G d conn vt reg hd
  have : Nonempty V := conn.nonempty
  obtain ⟨big,start,finish⟩ := h d hd
  obtain ⟨W,fw,Γ,T,orig,U,R,data⟩ := start V G conn vt reg
  obtain ⟨P,cover,access⟩ := finish V W G Γ T orig U R data
  exact Seven.finish P big.1 data.special cover access


end Lovasz.Seven
end

end PartSevenMain

/- Lovasz.SixAvoid -/
section PartSixAvoid

/-! # Joint weighted exclusions, sixth draft, equations (avoid) and (lll) -/


noncomputable section
open Finset Real Lovasz.Simplified
open scoped Classical
namespace Lovasz.Selection
variable {B I : Type*} [Fintype B]


variable {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)] (p : (i : I) → Q i → ℝ)

omit [Fintype I] in
lemma penalty_bound (X : I → ℝ) (cap : ∀ i, X i ≤ 1/2) (S : Finset I) :
    exp (2 * ∑ i ∈ S, X i / 2) ≤ 2^S.card := by
  have inv := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at inv
  rw [← Real.exp_log (by norm_num : (0:ℝ)<2^S.card),Real.log_pow,Real.exp_le_exp,
    Finset.mul_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => by linarith [cap i]

theorem joint_avoid {C : Type*} [Fintype C] (hp : ∀ i, p i ∈ laws (Q i))
    (bad : B → (∀ i, Q i) → Prop) (uses : B → Finset I)
    (test : C → (∀ i, Q i) → Prop) (reads : C → Finset I)
    (dep : ∀ b, Depends (uses b) (bad b)) (td : ∀ c, Depends (reads c) (test c))
    (ne : ∀ b, (uses b).Nonempty) (tn : ∀ c, (reads c).Nonempty)
    (X : I → ℝ) (cap : ∀ i, X i ≤ 1/2)
    (avoid : ∀ i, (∑ b, if i ∈ uses b then
      (2:ℝ)^(uses b).card * prob p (bad b) else 0) ≤ X i/4)
    (other : ∀ i, (∑ c, if i ∈ reads c then
      prob p (test c) * exp (2 * ∑ j ∈ reads c, X j/2) else 0) ≤ X i/4) :
    ∃ x, 0 < joint p x ∧ (∀ b, ¬ bad b x) ∧ ∀ c, ¬ test c x := by
  have pay (i) : (∑ b, if i ∈ uses b then
      prob p (bad b) * exp (2 * ∑ j ∈ uses b, X j/2) else 0) ≤ X i/4 := by
    refine le_trans ?_ (avoid i)
    apply sum_le_sum
    intro b _
    split
    · rw [mul_comm]
      have nn : 0 ≤ prob p (bad b) := sum_nonneg fun x _ => by
        split
        · exact joint_pos p hp x
        · exact le_rfl
      exact mul_le_mul_of_nonneg_right (penalty_bound X cap _) nn
    · exact le_rfl
  have all := weighted_choices p hp (Sum.elim bad test) (Sum.elim uses reads)
    (by rintro (b|c); exact dep b; exact td c)
    (by rintro (b|c); exact ne b; exact tn c)
    (η := fun i => X i/2) (fun i => by linarith [cap i]) (by
      intro i
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr]
      exact (add_le_add (pay i) (other i)).trans (by linarith))
  obtain ⟨x,pos,ok⟩ := all
  exact ⟨x,pos,fun b => ok (.inl b),fun c => ok (.inr c)⟩

end Lovasz.Selection
end

end PartSixAvoid

/- Lovasz.NineReturns -/
section PartNineReturns

/-! # How many trials must a forbidden return use, and the remaining power of D -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine.Returns

/-- Count ordinary links along a possible return. An adjacent pair
of variable links is excluded even at the exceptional turn. -/
def ordinary (s : List Bool) := (s.filter id).length

def Spaced : List Bool → Prop
  | [] => True
  | [_] => True
  | a :: b :: s => (a = true ∨ b = true) ∧ Spaced (b :: s)

theorem links (s : List Bool) (h : Spaced s) : s.length ≤ 2 * ordinary s + 1 := by
  match s with
  | [] => simp
  | [_] => simp
  | true :: b :: s =>
    have t := links (b :: s) h.2
    rw [show ordinary (true :: b :: s) = ordinary (b :: s)+1 by simp [ordinary]]
    simp only [List.length_cons] at *
    omega
  | false :: b :: s =>
    have e : b = true := h.1.resolve_left (by decide)
    subst b
    have u : Spaced s := by
      cases s with
      | nil => trivial
      | cons i s => exact h.2.2
    have t := links s u
    simp [ordinary] at t ⊢
    omega

theorem trial_count (s : List Bool) (h : Spaced s) (nonempty : 0 < s.length)
    (single : s ≠ [false]) {f : ℕ} (two : 2 * ordinary s ≤ f) :
    2 ≤ f ∧ s.length ≤ f+1 := by
  have a := links s h
  have pos : 1 ≤ ordinary s := by
    by_contra! zero
    have len : s.length = 1 := by omega
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp len
    cases i <;> simp [ordinary] at single zero
  omega

lemma exponent (r f : ℕ) (many : r ≤ f+1) :
    2*(r:ℝ) - 32*((f:ℝ)-3) ≤ -15*((r:ℝ)+f)+113 := by
  have z : (r:ℝ) ≤ (f:ℝ)+1 := by exact_mod_cast many
  linarith

lemma polynomial (r : ℕ) : 1+(r:ℝ)^2 ≤ 4^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ,pow_succ (4:ℝ) r]
    linarith only [ih,sq_nonneg ((r:ℝ)-1),sq_nonneg (r:ℝ)]

end Lovasz.Nine.Returns
end

end PartNineReturns

/- Lovasz.NineEntries -/
section PartNineEntries

/-! # The two numerical matrix-entry estimates, lines 1536–1558 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine.Returns

variable {d D C : ℝ}

lemma absorb {n r : ℕ} (le : r ≤ n) (cn : 0 ≤ C) (big : 4*C ≤ D) :
    C^n * (1+(r:ℝ)^2) ≤ D^n := by
  have h := (polynomial r).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) le)
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg cn n)).trans ?_
  rw [mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) big _

theorem sequential (r f : ℕ) (dp : 0 < d) (big : 4 ≤ D) (a : ℝ)
    (small : (a+11)*((r:ℝ)+f)*log D ≤ (9/100)*log d) :
    d^(-49/100:ℝ)*D^(a*((r:ℝ)+f))*d^(2/5:ℝ)*(1+(r:ℝ)^2) ≤
      1/D^(10*(r+f)) := by
  have pos : 0 < D := by linarith
  have poly := (polynomial r).trans ((pow_le_pow_left₀ (by norm_num) big r).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ D) (Nat.le_add_right r f)))
  refine (mul_le_mul_of_nonneg_left poly (by positivity)).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_rpow dp,
    Real.log_rpow pos,Real.log_pow,one_div,Real.log_inv]
  push_cast
  linarith only [small]

theorem together (r f : ℕ) (many : r ≤ f+1) (dp : 0 < d) (big : 1 ≤ D)
    (cn : 0 ≤ C) (large : 4*C ≤ D) (small : 113*log D ≤ (2/25)*log d) :
    C^(r+f)*D^(2*r)*d^(2/5:ℝ)*(1+(r:ℝ)^2)*d^(-12/25:ℝ)*D^(-32*((f:ℝ)-3)) ≤
      1/D^(10*(r+f)) := by
  have pos : 0 < D := by linarith
  rw [show C^(r+f)*D^(2*r)*d^(2/5:ℝ)*(1+(r:ℝ)^2) =
      C^(r+f)*(1+(r:ℝ)^2)*(D^(2*r)*d^(2/5:ℝ)) by ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (absorb (Nat.le_add_right r f) cn large)
      (by positivity)) (by positivity)) (by positivity)).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_rpow dp,
    Real.log_rpow pos,Real.log_pow,one_div,Real.log_inv]
  push_cast
  have l := Real.log_nonneg big
  linarith only [small,mul_le_mul_of_nonneg_right (exponent r f many) l,
    mul_nonneg (show 0 ≤ (r:ℝ)+f by positivity) l]

end Lovasz.Nine.Returns
end

end PartNineEntries

/- Lovasz.TenKernel -/
section PartTenKernel

/-! # Products of nonnegative adjacency matrices for forbidden returns -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

/-- Nonnegative weighted adjacency. Fixed steps, turns and selected
trial steps need not be symmetric and may have parallel realizations. -/
structure Kernel (V : Type) where
  w : V → V → ℝ
  nn : ∀ x y, 0 ≤ w x y

variable {V : Type} [Fintype V]

namespace Kernel
variable (K : Kernel V)

def right (v : V → ℝ) (x : V) := ∑ y, K.w x y * v y

def comp (L : Kernel V) : Kernel V where
  w x y := ∑ z, K.w x z * L.w z y
  nn x y := sum_nonneg fun z _ => mul_nonneg (K.nn x z) (L.nn z y)

def identity (V : Type) : Kernel V where
  w x y := if x = y then 1 else 0
  nn x y := by split <;> simp

def chain : List (Kernel V) → Kernel V
  | [] => identity V
  | K :: l => K.comp (chain l)

def Mass (b : ℝ) := (∀ x, ∑ y, K.w x y ≤ b) ∧ (∀ y, ∑ x, K.w x y ≤ b)
def Op (b : ℝ) := ∀ f, (∑ x, (K.right f x)^2) ≤ b^2 * ∑ y, (f y)^2
def Pointwise (b : ℝ) := ∀ x y, K.w x y ≤ b

lemma comp_right (L : Kernel V) (f : V → ℝ) (x : V) :
    (K.comp L).right f x = K.right (L.right f) x := by
  simp only [right,comp,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [sum_comm]

lemma mass_one (V : Type) [Fintype V] : (identity V).Mass 1 := by
  constructor <;> intro x <;> simp [identity]

lemma op_one (V : Type) [Fintype V] : (identity V).Op 1 := by
  intro f
  simp [right,identity]

variable {K} {L : Kernel V} {a b : ℝ}

lemma Mass.comp (ka : K.Mass a) (lb : L.Mass b) (an : 0 ≤ a) (bn : 0 ≤ b) :
    (K.comp L).Mass (a*b) := by
  constructor
  · intro x
    simp only [Kernel.comp]
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ka.1 x) bn)
    rw [Finset.sum_mul]
    exact sum_le_sum fun z _ => by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (lb.1 z) (K.nn _ _)
  · intro y
    simp only [Kernel.comp]
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lb.2 y) an)
    rw [Finset.mul_sum]
    exact sum_le_sum fun z _ => by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (ka.2 z) (L.nn _ _)

lemma Op.comp (ka : K.Op a) (lb : L.Op b) : (K.comp L).Op (a*b) := by
  intro v
  simp only [comp_right]
  rw [mul_pow,mul_assoc]
  exact (ka _).trans (mul_le_mul_of_nonneg_left (lb _) (sq_nonneg _))

end Kernel

end Lovasz.Ten.Returns
end

end PartTenKernel

/- Lovasz.TenSchur -/
section PartTenSchur

/-! # The Schur bound and estimates for a row or column of a product -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {V : Type} [Fintype V]

lemma weighted (w f : V → ℝ) (nn : ∀ x, 0 ≤ w x) :
    (∑ x, w x*f x)^2 ≤ (∑ x, w x) * ∑ x, w x*(f x)^2 := by
  have le := sum_mul_sq_le_sq_mul_sq univ (fun x => √(w x)) (fun x => √(w x)*f x)
  have Eq1 (x) : √(w x)* (√(w x)*f x) = w x*f x := by
    rw [← mul_assoc,← sq,Real.sq_sqrt (nn x)]
  have e (x) : √(w x)^2 = w x := Real.sq_sqrt (nn x)
  simpa only [Eq1,mul_pow,e] using le

namespace Kernel
variable {K L : Kernel V} {a b t : ℝ}

theorem Mass.op (m : K.Mass b) (bn : 0 ≤ b) : K.Op b := by
  intro f
  have bound (x) : (K.right f x)^2 ≤ b * ∑ y, K.w x y*(f y)^2 :=
    (weighted _ _ (K.nn x)).trans (mul_le_mul_of_nonneg_right (m.1 x)
      (sum_nonneg fun y _ => mul_nonneg (K.nn x y) (sq_nonneg _)))
  refine (sum_le_sum (fun x _ => bound x)).trans ?_
  rw [← Finset.mul_sum,sum_comm,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ bn
  rw [Finset.mul_sum]
  exact sum_le_sum fun y _ => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (m.2 _) (sq_nonneg _)

lemma size (w : V → ℝ) (nn : ∀ x, 0 ≤ w x) (mass : ∑ x, w x ≤ b)
    (cap : ∀ x, w x ≤ a) (an : 0 ≤ a) : (∑ x, (w x)^2) ≤ b*a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right mass an)
  rw [Finset.sum_mul]
  exact sum_le_sum fun x _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (cap x) (nn x)

lemma mix_col (m : L.Mass b) (bn : 0 ≤ b)
    (cap : ∀ y, (∑ x, (K.w x y)^2) ≤ a^2) (y : V) :
    (∑ x, ((K.comp L).w x y)^2) ≤ (b*a)^2 := by
  have le (x) : ((K.comp L).w x y)^2 ≤ b * ∑ z, L.w z y*(K.w x z)^2 := by
    have w := weighted (fun z => L.w z y) (K.w x) (fun z => L.nn z y)
    have e : (K.comp L).w x y = ∑ z, L.w z y*K.w x z :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    exact w.trans (mul_le_mul_of_nonneg_right (m.2 y)
      (sum_nonneg fun z _ => mul_nonneg (L.nn _ _) (sq_nonneg _)))
  refine (sum_le_sum fun x _ => le x).trans ?_
  rw [← Finset.mul_sum,sum_comm,mul_pow,pow_two b,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ bn
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (m.2 y) (sq_nonneg _))
  rw [Finset.sum_mul]
  exact sum_le_sum fun z _ => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (cap z) (L.nn _ _)

end Kernel

end Lovasz.Ten.Returns
end

end PartTenSchur

/- Lovasz.TenSparse -/
section PartTenSparse

/-! # Successive low-weight deletion for small sets -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

def into (K : Kernel V) (s : Finset V) (x : V) := ∑ y ∈ s, K.w x y

lemma into_nn (K : Kernel V) (s : Finset V) (x : V) : 0 ≤ K.into s x :=
  sum_nonneg fun _ _ => K.nn _ _

def Sparse (K : Kernel V) (s : Finset V) (r : ℝ) :=
  ∀ A ⊆ s, A.Nonempty → ∃ x ∈ A, K.into A x ≤ r

lemma sparse_of_mass (hyp : ∀ A ⊆ s, ∑ x ∈ A, K.into A x ≤ r*A.card) :
    K.Sparse s r := by
  intro A h ne
  by_contra! all
  have lt := sum_lt_sum_of_nonempty ne (fun x hx => all x hx)
  rw [sum_const,nsmul_eq_mul,mul_comm] at lt
  exact (not_lt_of_ge (hyp _ h)) lt

/-- A rank order from successive low-weight deletions. Non-strict
order is useful for bounding possible diagonal contributions. -/
theorem Sparse.rank (h : K.Sparse s r) :
    ∃ q : V → ℕ, ∀ x ∈ s, K.into (s.filter fun y => q x ≤ q y) x ≤ r := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨x,hx,low⟩ := h s (Subset.rfl) ne
      have sp : K.Sparse (s.erase x) r :=
        fun A sub => h A (sub.trans (erase_subset _ _))
      obtain ⟨q,bound⟩ := ih _ (erase_ssubset hx) sp
      let p (y) := if y = x then 0 else q y + 1
      refine ⟨p,fun y hy => ?_⟩
      by_cases e : y = x
      · subst y
        simpa [p] using low
      have eq : (s.filter fun z => p y ≤ p z) =
          (s.erase x).filter fun z => q y ≤ q z := by
        ext z
        by_cases f : z = x
        · subst z; simp [p,e]
        simp [p,e,f]
      rw [eq]
      exact bound y (mem_erase.mpr ⟨e,hy⟩)
    exact ⟨fun _ => 0,fun y hy => (ne ⟨_,hy⟩).elim⟩

end Lovasz.Ten.Returns.Kernel
end

end PartTenSparse

/- Lovasz.TenOrient -/
section PartTenOrient

/-! # Separating forward and reverse contributions after deletion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

def Symmetric (K : Kernel V) := ∀ x y, K.w x y = K.w y x

def window (K : Kernel V) (s : Finset V) : Kernel V where
  w x y := if x ∈ s ∧ y ∈ s then K.w x y else 0
  nn x y := by split; exact K.nn x y; exact le_rfl

def forwardPart (K : Kernel V) (s : Finset V) (q : V → ℕ) : Kernel V where
  w x y := if x ∈ s ∧ y ∈ s ∧ q x ≤ q y then K.w x y else 0
  nn x y := by split; exact K.nn x y; exact le_rfl

def rev (K : Kernel V) : Kernel V where
  w x y := K.w y x
  nn x y := K.nn y x

omit [Fintype V] in
lemma forward_le (K : Kernel V) (s : Finset V) (q : V → ℕ) (x y : V) :
    (K.forwardPart s q).w x y ≤ K.w x y := by
  unfold forwardPart
  dsimp only
  split
  · exact le_rfl
  · exact K.nn _ _

omit [Fintype V] in
lemma split (sym : K.Symmetric) (s : Finset V) (q : V → ℕ) (x y : V) :
    (K.window s).w x y ≤ (K.forwardPart s q).w x y + (K.forwardPart s q).w y x := by
  by_cases h : x ∈ s ∧ y ∈ s
  · simp only [window,forwardPart,h.1,h.2,true_and,ite_true,← sym x y]
    rcases le_total (q x) (q y) with le|le
    · rw [ite_eq_left le]; exact le_add_of_nonneg_right (by split; exact K.nn _ _; exact le_rfl)
    · rw [ite_eq_left le]; exact le_add_of_nonneg_left (by split; exact K.nn _ _; exact le_rfl)
  rw [show (K.window s).w x y = 0 from ite_eq_right h]
  exact add_nonneg ((K.forwardPart s q).nn _ _) ((K.forwardPart s q).nn _ _)

structure Margins (K : Kernel V) (r b : ℝ) : Prop where
  row : ∀ x, ∑ y, K.w x y ≤ r
  col : ∀ y, ∑ x, K.w x y ≤ b

lemma Sparse.rows (sp : K.Sparse s r) (rn : 0 ≤ r) :
    ∃ q, ∀ x, ∑ y, (K.forwardPart s q).w x y ≤ r := by
  obtain ⟨q,le⟩ := sp.rank
  refine ⟨q,fun x => ?_⟩
  by_cases hx : x ∈ s
  · simp only [forwardPart,hx,true_and,← sum_filter]
    have eq : (univ.filter fun y => y ∈ s ∧ q x ≤ q y) = s.filter fun y => q x ≤ q y := by
      ext; simp
    rw [eq]
    exact le x hx
  simpa [forwardPart,hx] using rn

lemma Sparse.orient (sp : K.Sparse s r) (rn : 0 ≤ r) (mass : K.Mass b) :
    ∃ q, (K.forwardPart s q).Margins r b := by
  obtain ⟨q,rows⟩ := sp.rows rn
  exact ⟨q,rows,fun y => (sum_le_sum fun x _ => forward_le K s q x y).trans (mass.2 y)⟩

end Lovasz.Ten.Returns.Kernel
end

end PartTenOrient

/- Lovasz.TenForm -/
section PartTenForm

/-! # Small weighted quadratic forms on sparse supports -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

def form (K : Kernel V) (u : V → ℝ) := ∑ x, ∑ y, K.w x y * (u x * u y)

lemma form_le (K : Kernel V) (row : ∀ x, ∑ y, K.w x y ≤ r)
    {u : V → ℝ} (pos : ∀ x, 0 ≤ u x) (small : ∀ x, u x ≤ b) (bn : 0 ≤ b) :
    K.form u ≤ r*b*∑ x, u x := by
  rw [form,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc,mul_comm b]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (row x) (mul_nonneg (pos x) bn))
  rw [Finset.sum_mul]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (small y) (pos x)) (K.nn x y)

theorem Sparse.form_le (sp : K.Sparse s r) (sym : K.Symmetric)
    {u : V → ℝ} (pos : ∀ x, 0 ≤ u x) (small : ∀ x, u x ≤ b)
    (supported : ∀ x, x ∉ s → u x = 0) (rn : 0 ≤ r) (bn : 0 ≤ b) :
    K.form u ≤ 2*(r*b*∑ x, u x) := by
  obtain ⟨q,rows⟩ := sp.rows rn
  let P := K.forwardPart s q
  have row := Kernel.form_le P rows pos small bn
  have e : P.rev.form u = P.form u := by
    unfold form
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [mul_comm (u y)]; rfl
  refine le_trans (b := P.form u + P.rev.form u) ?_ (by rw [e,two_mul]; exact add_le_add row row)
  simp only [form,← Finset.sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · have le := split sym s q x y
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pos x) (pos y))
      simp only [window,hx,hy,and_self,ite_true] at le
      exact le
    · simp [supported _ hy]
  simp [supported _ hx]

end Lovasz.Ten.Returns.Kernel
end

end PartTenForm

/- Lovasz.TenThree -/
section PartTenThree

/-! # Lower and upper estimates for restricted three-step walks -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

def three (K : Kernel V) (A : Finset V) : ℝ := K.form (K.into A)

lemma three_lower (K : Kernel V) {a : ℝ} (an : 0 ≤ a)
    (low : ∀ x ∈ A, a ≤ K.into A x) : (A.card:ℝ)*a^3 ≤ K.three A := by
  let F (x y : V) := K.w x y * (K.into A x * K.into A y)
  have pos (x y : V) : 0 ≤ F x y :=
    mul_nonneg (K.nn x y) (mul_nonneg (K.into_nn _ _) (K.into_nn _ _))
  have row (x) (hx : x ∈ A) : a^3 ≤ ∑ y, F x y := by
    calc
      _ = a*(a*a) := by ring
      _ ≤ K.into A x*(a*a) := mul_le_mul_of_nonneg_right (low x hx) (by positivity)
      _ ≤ ∑ y ∈ A, F x y := by
        rw [into,Finset.sum_mul]
        exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
          (mul_le_mul (low _ hx) (low _ hy) an (K.into_nn _ _)) (K.nn _ _)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A) fun _ _ _ => pos x _
  have b := sum_le_sum row
  rw [sum_const,nsmul_eq_mul] at b
  exact b.trans (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun x _ _ => sum_nonneg fun y _ => pos x y))

lemma into_sum (stoch : ∀ y, ∑ x, W.w x y = 1) (A : Finset V) :
    ∑ x, W.into A x = (A.card:ℝ) := by
  simp only [into]
  rw [sum_comm]
  simp [stoch]

lemma three_upper (sym : W.Symmetric) (stoch : ∀ y, ∑ x, W.w x y = 1)
    (sp : W.Sparse s r) (rn : 0 ≤ r) (bn : 0 ≤ b)
    (cap : ∀ x, W.into A x ≤ b) (supp : ∀ x, x ∉ s → W.into A x = 0) :
    W.three A ≤ 2*r*b*A.card := by
  have h := sp.form_le sym (W.into_nn A) cap supp rn bn
  rw [into_sum stoch] at h
  exact h.trans_eq (by ring)

end Lovasz.Ten.Returns.Kernel
end

end PartTenThree

/- Lovasz.TenCube -/
section PartTenCube

/-! # The internal mass of an odd walk on the two shores -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

def internalMass (K : Kernel V) (A : Finset V) := ∑ x ∈ A, K.into A x

def cube (K : Kernel V) := K.comp (K.comp K)

lemma into_comp (K W : Kernel V) (A : Finset V) (x : V) :
    (K.comp W).into A x = ∑ y, K.w x y * W.into A y := by
  simp only [into,comp,Finset.mul_sum]
  rw [sum_comm]

lemma internal_cube (sym : K.Symmetric) (A : Finset V) :
    K.cube.internalMass A = K.three A := by
  simp only [cube,internalMass,into_comp,three,form]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← Finset.sum_mul]
  have eq : ∑ z ∈ A, K.w z x = K.into A x := sum_congr rfl fun z _ => sym z x
  rw [eq,Finset.mul_sum]
  exact sum_congr rfl fun y _ => by ring

def Opposite (K : Kernel V) (side : V → Bool) := ∀ x y, side x = side y → K.w x y = 0

omit [Fintype V] in
lemma Opposite.ne {side : V → Bool} (o : K.Opposite side) {x y : V} (h : K.w x y ≠ 0) :
    side x ≠ side y := fun e => h (o x y e)

lemma Opposite.cube {side : V → Bool} (o : K.Opposite side) : K.cube.Opposite side := by
  intro x y same
  unfold Kernel.cube comp
  dsimp
  refine sum_eq_zero fun u _ => ?_
  by_cases e : K.w x u = 0
  · rw [e,zero_mul]
  refine mul_eq_zero.mpr (Or.inr ?_)
  refine sum_eq_zero fun v _ => ?_
  by_cases f : K.w v y = 0
  · rw [f,mul_zero]
  have ne := o.ne e
  have ne' := o.ne f
  have eq : side u = side v := by
    cases hu : side u <;> cases hv : side v <;> cases hx : side x <;> simp_all
  rw [o _ _ eq,zero_mul]

omit [Fintype V] in
lemma internal_compare (le : ∀ x y, K.w x y ≤ b*W.w x y) (A : Finset V) :
    K.internalMass A ≤ b*W.internalMass A := by
  simp only [internalMass,into,Finset.mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => le _ _

end Lovasz.Ten.Returns.Kernel
end

end PartTenCube

/- Lovasz.TenThreeCuts -/
section PartTenThreeCuts

/-! # Recovering the weight of walks with both ends in a set from three cuts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

def bit (A : Finset V) (x : V) : ℝ := if x ∈ A then 1 else 0
def sectionOf (A : Finset V) (side : V → Bool) (b : Bool) := A.filter fun x => side x = b

def crossing (K : Kernel V) (A : Finset V) :=
  ∑ x, ∑ y, K.w x y * |bit A x - bit A y|

omit [Fintype V] in
lemma both_ends (A : Finset V) (side : V → Bool) (x y : V) (ne : side x ≠ side y) :
    |bit (sectionOf A side true) x - bit (sectionOf A side true) y| +
      |bit (sectionOf A side false) x - bit (sectionOf A side false) y| -
      |bit A x - bit A y| = 2*(bit A x*bit A y) := by
  cases hx : side x <;> cases hy : side y <;> simp [hx,hy] at ne
  all_goals by_cases u : x ∈ A <;>
    by_cases v : y ∈ A <;> norm_num [bit,sectionOf,hx,hy,u,v]

lemma internal_bits (K : Kernel V) (A : Finset V) :
    K.internalMass A = ∑ x, ∑ y, K.w x y * (bit A x * bit A y) := by
  have row (x) : ∑ y, K.w x y * (bit A x * bit A y) =
      if x ∈ A then K.into A x else 0 := by
    by_cases h : x ∈ A
    · simp [bit,h,into]
    simp [bit,h]
  simp_rw [row]
  rw [← sum_filter]
  simp [internalMass]

lemma Opposite.three_cuts {side : V → Bool} (o : K.Opposite side) (A : Finset V) :
    K.crossing (sectionOf A side true) + K.crossing (sectionOf A side false) -
      K.crossing A = 2*K.internalMass A := by
  rw [internal_bits]
  simp only [crossing,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : K.w x y = 0
  · simp [h]
  rw [← mul_add,← mul_sub,both_ends A side x y (o.ne h)]
  ring

omit [Fintype V] in
lemma section_card (A : Finset V) (side : V → Bool) :
    (sectionOf A side true).card + (sectionOf A side false).card = A.card := by
  have eq : sectionOf A side false = A.filter (fun x => ¬side x = true) := by
    ext x
    simp [sectionOf]
  rw [eq]
  exact card_filter_add_card_filter_not _

end Lovasz.Ten.Returns.Kernel
end

end PartTenThreeCuts

/- Lovasz.TenMargins -/
section PartTenMargins

/-! # A squared operator bound by two asymmetric Schur estimates -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

lemma Margins.transpose (m : K.Margins r b) : K.rev.Margins b r := ⟨m.col,m.row⟩

lemma Margins.squares (m : K.Margins r b) (rn : 0 ≤ r) (f : V → ℝ) :
    ∑ x, (K.right f x)^2 ≤ r*b*∑ y, (f y)^2 := by
  have bound (x) : (K.right f x)^2 ≤ r * ∑ y, K.w x y*(f y)^2 :=
    (weighted _ _ (K.nn x)).trans (mul_le_mul_of_nonneg_right (m.row x)
      (sum_nonneg fun y _ => mul_nonneg (K.nn x y) (sq_nonneg _)))
  refine (sum_le_sum (fun x _ => bound x)).trans ?_
  rw [← Finset.mul_sum,sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ rn
  rw [Finset.mul_sum]
  exact sum_le_sum fun y _ => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (m.col _) (sq_nonneg _)

lemma compare_squares {P : Kernel V} (le : ∀ x y, K.w x y ≤ P.w x y + P.w y x)
    (f : V → ℝ) (x : V) :
    (K.right f x)^2 ≤ 2*((P.right (fun y => |f y|) x)^2 +
      (P.rev.right (fun y => |f y|) x)^2) := by
  let g := fun y => |f y|
  have a : |K.right f x| ≤ P.right g x + P.rev.right g x := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [right,right,← Finset.sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [abs_mul,abs_of_nonneg (K.nn _ _),← add_mul]
    exact mul_le_mul_of_nonneg_right (le _ _) (abs_nonneg _)
  have h := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at h
  refine h.trans ?_
  change _ ≤ 2*((P.right g x)^2+(P.rev.right g x)^2)
  nlinarith only [sq_nonneg (P.right g x - P.rev.right g x)]

theorem Sparse.squares (sp : K.Sparse s r) (sym : K.Symmetric) (mass : K.Mass b)
    (rn : 0 ≤ r) (bn : 0 ≤ b) (f : V → ℝ) :
    ∑ x, ((K.window s).right f x)^2 ≤ 4*r*b*∑ y, (f y)^2 := by
  obtain ⟨q,m⟩ := sp.orient rn mass
  have row := m.squares rn (fun y => |f y|)
  have col := m.transpose.squares bn (fun y => |f y|)
  simp only [sq_abs] at row col
  refine (sum_le_sum fun x _ => compare_squares (split sym s q) f x).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith only [row,col]

end Lovasz.Ten.Returns.Kernel
end

end PartTenMargins

/- Lovasz.TenNormalize -/
section PartTenNormalize

/-! # The normalized small-set operator norm from weighted degeneracy -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

def scaleBy (K : Kernel V) (t : ℝ) (ht : 0 ≤ t) : Kernel V where
  w x y := K.w x y / t
  nn x y := div_nonneg (K.nn x y) ht

lemma scale_row (ht : 0 ≤ t) (K : Kernel V) (f : V → ℝ) (x : V) :
    (K.scaleBy t ht).right f x = K.right f x / t := by
  simp only [right,scaleBy,div_mul_eq_mul_div,Finset.sum_div]

lemma sparse_constant (t : ℝ) (big : 2 ≤ D) :
    4*(t*D^(-100:ℝ))*(2*t) ≤ (D^(-45:ℝ))^2*t^2 := by
  have dp : 0 < D := by linarith
  have e : (8:ℝ) ≤ D^(10:ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) big 10
    norm_num at h ⊢
    linarith
  calc
    _ = 8 * D^(-100:ℝ) * t^2 := by ring
    _ ≤ D^(10:ℝ) * D^(-100:ℝ) * t^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [← Real.rpow_add dp,sq (D^(-45:ℝ)),← Real.rpow_add dp]
      norm_num

theorem Sparse.norm (sym : K.Symmetric) (mass : K.Mass (2*t))
    (sp : K.Sparse s (t*D^(-100:ℝ))) (tp : 0 < t) (big : 2 ≤ D) :
    ((K.window s).scaleBy t tp.le).Op (D^(-45:ℝ)) := by
  have dp : 0 < D := by linarith
  intro f
  simp only [scale_row,div_pow,← Finset.sum_div]
  rw [div_le_iff₀ (by positivity : 0 < t^2),mul_right_comm]
  exact (sp.squares sym mass (by positivity) (by positivity) f).trans
    (mul_le_mul_of_nonneg_right (sparse_constant t big) (sum_nonneg fun _ _ => sq_nonneg _))

end Lovasz.Ten.Returns.Kernel
end

end PartTenNormalize

/- Lovasz.TenHalo -/
section PartTenHalo

/-! # Size of the one-step support before applying the sparse-set estimate -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

/-- The one-step preimage of A in the support of the original walk. -/
def halo (W : Kernel V) (A : Finset V) :=
  A.biUnion fun y => univ.filter fun x => W.w x y ≠ 0

lemma away (W : Kernel V) (A : Finset V) (x : V) (h : x ∉ W.halo A) :
    W.into A x = 0 := by
  refine sum_eq_zero fun y hy => ?_
  by_contra ne
  exact h (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)

def DegreeBound (W : Kernel V) (d : ℝ) :=
  ∀ y, ((univ.filter fun x => W.w x y ≠ 0).card:ℝ) ≤ d

lemma halo_size {d : ℝ} (deg : W.DegreeBound d) (A : Finset V) :
    ((W.halo A).card:ℝ) ≤ d*A.card := by
  have le : (W.halo A).card ≤ ∑ y ∈ A, (univ.filter fun x => W.w x y ≠ 0).card :=
    card_biUnion_le
  refine (Nat.cast_le.mpr le).trans ?_
  rw [Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using
    sum_le_sum (s := A) (fun y _ => deg y)

lemma halo_sparse {a d : ℝ} (large : 1 ≤ d) (deg : W.DegreeBound d)
    (thin : ∀ F : Finset V, (F.card:ℝ) < a → ∑ x ∈ F, W.into F x ≤ r*F.card)
    (small : (s.card:ℝ) < a/d^3) (sub : A ⊆ s) : W.Sparse (W.halo A) r := by
  have dp : 0 < d := by linarith
  have u := (lt_div_iff₀ (by positivity : 0 < d^3)).mp small
  have lt : ((W.halo A).card:ℝ) < a := by
    refine (halo_size deg A).trans_lt (lt_of_le_of_lt ?_ u)
    rw [mul_comm d]
    exact mul_le_mul (by exact_mod_cast card_le_card sub)
      (by simpa using pow_le_pow_right₀ large (by decide : 1 ≤ 3)) dp.le (by positivity)
  apply sparse_of_mass
  exact fun F h => thin F ((Nat.cast_le.mpr (card_le_card h)).trans_lt lt)

end Lovasz.Ten.Returns.Kernel
end

end PartTenHalo

/- Lovasz.TenSmallSets -/
section PartTenSmallSets

/-! # Packet property (d) from the degree, weighted sparsity and walk estimates -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

variable {a d c e : ℝ}

/-- Finite inputs to packet property (d). K is the restriction to
the chosen unions, before division by t. The test on three-step
walks is only needed for small endpoint sets. -/
structure Comparison (W K : Kernel V) (eligible : Finset V) (a d t r c e : ℝ) : Prop where
  sym : W.Symmetric
  stoch : ∀ y, ∑ x, W.w x y = 1
  size : 1 ≤ d
  degree : W.DegreeBound d
  thin : ∀ F : Finset V, (F.card:ℝ) < a → ∑ x ∈ F, W.into F x ≤ r*F.card
  rn : 0 ≤ r
  cn : 0 ≤ c
  restricted : K.Symmetric
  mass : K.Mass (2*t)
  outside : ∀ x, x ∉ eligible → ∀ y, K.w x y = 0
  cap : ∀ x, W.into eligible x ≤ 2*t
  test : ∀ A ⊆ eligible, (A.card:ℝ) < a/d^3 →
    K.three A ≤ c*t^2*W.three A + e*A.card

namespace Comparison
variable {P : Finset V}
variable (H : Comparison W K P a d t r c e)

include H in
theorem walks (tp : 0 < t) (sub : A ⊆ P) (small : (A.card:ℝ) < a/d^3) :
    K.three A ≤ (4*c*r*t^3+e)*A.card := by
  have sp := halo_sparse H.size H.degree H.thin small (Subset.rfl)
  have cap (x) : W.into A x ≤ 2*t :=
    (sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => W.nn x y)).trans (H.cap x)
  have z := three_upper H.sym H.stoch sp H.rn (by positivity) cap (W.away A)
  refine (H.test A sub small).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left z
    (mul_nonneg H.cn (sq_nonneg _))) le_rfl).trans_eq ?_
  ring

include H in
theorem sparse (tp : 0 < t) (big : 2 ≤ D)
    (gap : 4*c*r*t^3+e < (t*D^(-100:ℝ))^3) (small : (s.card:ℝ) < a/d^3) :
    K.Sparse s (t*D^(-100:ℝ)) := by
  have dp : 0 < D := by linarith
  intro A h ne
  by_contra! high
  have sub : A ⊆ P := by
    intro x hx
    by_contra out
    have zero : K.into A x = 0 := sum_eq_zero fun y _ => H.outside _ out _
    exact (not_lt_of_ge (show 0 ≤ t*D^(-100:ℝ) by positivity)) ((high x hx).trans_eq zero)
  have lt : (A.card:ℝ) < a/d^3 := (Nat.cast_le.mpr (card_le_card h)).trans_lt small
  have le := three_lower K (by positivity : 0 ≤ t*D^(-100:ℝ)) (fun x hx => (high x hx).le)
  have hn : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  have bound := le.trans (H.walks tp sub lt)
  rw [mul_comm (A.card:ℝ)] at bound
  exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_right gap hn)

include H in
theorem norm (tp : 0 < t) (big : 2 ≤ D)
    (gap : 4*c*r*t^3+e < (t*D^(-100:ℝ))^3) (small : (s.card:ℝ) < a/d^3) :
    ((K.window s).scaleBy t tp.le).Op (D^(-45:ℝ)) :=
  (H.sparse tp big gap small).norm H.restricted H.mass tp big

end Comparison

end Lovasz.Ten.Returns.Kernel
end

end PartTenSmallSets

/- Lovasz.TenGap -/
section PartTenGap

/-! # Constants in the small-set norm bound -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

variable {P : Finset V} {a d c e z : ℝ}

lemma gap (tp : 0 < t) (big : 2 ≤ D) (cn : 0 ≤ c)
    (thin : r ≤ z*D^(-500:ℝ)) (err : e ≤ t^3*D^(-500:ℝ))
    (room : 4*c*z+1 ≤ D) : 4*c*r*t^3+e < (t*D^(-100:ℝ))^3 := by
  have dp : 0 < D := by linarith
  calc
    _ ≤ 4*c*(z*D^(-500:ℝ))*t^3+t^3*D^(-500:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left thin (by positivity)) (by positivity)) err
    _ = t^3*((4*c*z+1)*D^(-500:ℝ)) := by ring
    _ ≤ t^3*(D*D^(-500:ℝ)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right room (by positivity)) (by positivity)
    _ = t^3*D^(-499:ℝ) := by
      rw [mul_comm D,← Real.rpow_add_one dp.ne',show (-500:ℝ)+1 = -499 by norm_num]
    _ < t^3*D^(-300:ℝ) :=
      mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num))
        (by positivity)
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast dp.le]
      norm_num

theorem Comparison.packet (H : Comparison W K P a d t r c e)
    (tp : 0 < t) (big : 2 ≤ D) (thin : r ≤ z*D^(-500:ℝ))
    (err : e ≤ t^3*D^(-500:ℝ)) (room : 4*c*z+1 ≤ D)
    (small : (s.card:ℝ) < a/d^3) :
    ((K.window s).scaleBy t tp.le).Op (D^(-45:ℝ)) :=
  H.norm tp big (gap tp big H.cn thin err room) small

end Lovasz.Ten.Returns.Kernel
end

end PartTenGap

/- Lovasz.TenWalkBound -/
section PartTenWalkBound

/-! # Comparing a restricted cube with expected middle-edge weights -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

variable {P : Finset V} {side : V → Bool} {M : Kernel V}
  {a d c e : ℝ}

/-- Transfer simultaneous binary-cut comparisons to the weight of
walks staying inside an endpoint set, without an additional constant. -/
lemma transfer (ko : K.Opposite side) (mo : M.Opposite side)
    (test : ∀ F ⊆ A, |K.crossing F - M.crossing F| ≤ e*F.card) :
    K.internalMass A ≤ M.internalMass A + e*A.card := by
  let X := sectionOf A side true
  let Y := sectionOf A side false
  have x := (abs_le.mp (test X (filter_subset _ _))).2
  have y := (abs_le.mp (test Y (filter_subset _ _))).2
  have z := (abs_le.mp (test A Subset.rfl)).1
  have hx : (X.card:ℝ)+Y.card = A.card := by exact_mod_cast section_card A side
  have he := congrArg (e * ·) hx
  change e*((X.card:ℝ)+Y.card) = e*A.card at he
  have kc : K.crossing X + K.crossing Y - K.crossing A = 2*K.internalMass A :=
    ko.three_cuts A
  have mc : M.crossing X + M.crossing Y - M.crossing A = 2*M.internalMass A :=
    mo.three_cuts A
  linarith only [x,y,z,kc,mc,he]

lemma controlled {C : ℝ}
    (le : ∀ x y, M.w x y ≤ C*W.w x y) :
    ∀ x y, (W.comp (M.comp W)).w x y ≤ C*W.cube.w x y := by
  intro x y
  simp only [cube,comp,Finset.mul_sum]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  rw [mul_left_comm C,← mul_assoc C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le u v) (W.nn v y)) (W.nn x u)

omit [Fintype V] in
lemma dominated {C : ℝ} (wo : W.Opposite side) (le : ∀ x y, M.w x y ≤ C*W.w x y) :
    M.Opposite side := by
  intro x y eq
  exact le_antisymm (by simpa only [wo x y eq,mul_zero] using le x y) (M.nn x y)

theorem three_test {C : ℝ} (ko : K.Opposite side) (wo : W.Opposite side)
    (ks : K.Symmetric) (ws : W.Symmetric)
    (le : ∀ x y, M.w x y ≤ C*W.w x y)
    (test : ∀ F ⊆ A, |K.cube.crossing F - (W.comp (M.comp W)).crossing F| ≤ e*F.card) :
    K.three A ≤ C*W.three A + e*A.card := by
  have dom := controlled le
  have mo := dominated wo.cube dom
  have h := transfer ko.cube mo test
  rw [← internal_cube ks,← internal_cube ws]
  exact h.trans (add_le_add (internal_compare dom _) le_rfl)

end Lovasz.Ten.Returns.Kernel
end

end PartTenWalkBound

/- Lovasz.TenMiddle -/
section PartTenMiddle

/-! # The walk test with both middle vertices in the chosen layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

variable {M : Kernel V} {side : V → Bool} {C e : ℝ}

lemma free_ends (le : ∀ x y, K.w x y ≤ W.w x y) (x y : V) :
    K.cube.w x y ≤ (1:ℝ)*(W.comp (K.comp W)).w x y := by
  simp only [one_mul,cube,comp]
  refine sum_le_sum fun u _ => mul_le_mul (le _ _) ?_ ((K.comp K).nn u y) (W.nn _ _)
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (le _ _) (K.nn _ _)

lemma sandwich (W K : Kernel V) (A : Finset V) :
    (W.comp (K.comp W)).crossing A =
      ∑ x, ∑ y, ∑ u, ∑ v, W.w x u * K.w u v * W.w v y * |bit A x - bit A y| := by
  simp only [crossing,comp,Finset.sum_mul,Finset.mul_sum,mul_assoc]

def residual (W K M : Kernel V) (A : Finset V) :=
  ∑ x, ∑ y, ∑ u, ∑ v,
    W.w x u * (K.w u v-M.w u v) * W.w v y * |bit A x - bit A y|

lemma residual_eq (W K M : Kernel V) (A : Finset V) :
    W.residual K M A = (W.comp (K.comp W)).crossing A -
      (W.comp (M.comp W)).crossing A := by
  rw [sandwich,sandwich]
  simp only [residual,mul_sub,sub_mul,Finset.sum_sub_distrib]

/-- Only the middle vertices are restricted when testing the walks.
The three cuts impose the endpoint restrictions afterwards. -/
theorem middle_test (wo : W.Opposite side) (ks : K.Symmetric) (ws : W.Symmetric)
    (sub : ∀ x y, K.w x y ≤ W.w x y)
    (le : ∀ x y, M.w x y ≤ C*W.w x y)
    (test : ∀ F ⊆ A, |W.residual K M F| ≤ e*F.card) :
    K.three A ≤ C*W.three A + e*A.card := by
  have dom := controlled le
  have ko := dominated wo.cube (controlled
    (show ∀ x y, K.w x y ≤ (1:ℝ)*W.w x y from fun x y => by simpa using sub x y))
  have mo := dominated wo.cube dom
  have h := transfer ko mo (A := A) (e := e)
    (fun F hf => by rw [← residual_eq]; exact test F hf)
  have w := internal_compare (free_ends sub) A
  rw [one_mul] at w
  rw [← internal_cube ks,← internal_cube ws]
  exact w.trans (h.trans (add_le_add (internal_compare dom _) le_rfl))

end Lovasz.Ten.Returns.Kernel
end

end PartTenMiddle

/- Lovasz.TenLayerTest -/
section PartTenLayerTest

/-! # A sufficient walk test for property (d) on each layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

variable {a d c e z : ℝ} {M : Kernel V} {P : Finset V} {side : V → Bool}

omit [Fintype V] in
lemma window_le (W : Kernel V) (P : Finset V) (x y : V) :
    (W.window P).w x y ≤ W.w x y := by
  simp only [window]
  split
  · exact le_rfl
  · exact W.nn _ _

omit [Fintype V] in
lemma Symmetric.window (h : W.Symmetric) (P : Finset V) : (W.window P).Symmetric := by
  intro x y
  by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp [Kernel.window,hx,hy,h x y]

lemma window_mass (sym : W.Symmetric) (bn : 0 ≤ b)
    (cap : ∀ x, W.into P x ≤ b) : (W.window P).Mass b := by
  have row (x) : ∑ y, (W.window P).w x y ≤ b := by
    by_cases h : x ∈ P
    · simpa [window,h,into] using cap x
    simpa [window,h] using bn
  refine ⟨row,fun y => ?_⟩
  exact le_trans (sum_le_sum (fun x _ => (sym.window P x y).le)) (row y)

/-- The expected middle weights need only be dominated pointwise by
a multiple of W. They need not be a fixed scalar multiple of W. -/
structure LayerTest (W : Kernel V) (P : Finset V) (a d t D : ℝ) : Prop where
  sym : W.Symmetric
  stoch : ∀ y, ∑ x, W.w x y = 1
  size : 1 ≤ d
  degree : W.DegreeBound d
  cap : ∀ x, W.into P x ≤ 2*t
  side : ∃ side : V → Bool, W.Opposite side
  inputs : ∃ (M : Kernel V) (c z e : ℝ), 0 ≤ z ∧ 0 ≤ c ∧ 4*c*z+1 ≤ D ∧
    e ≤ t^3*D^(-500:ℝ) ∧
    (∀ F : Finset V, (F.card:ℝ) < a → ∑ x ∈ F, W.into F x ≤ z*D^(-500:ℝ)*F.card) ∧
    (∀ u v, M.w u v ≤ c*t^2*W.w u v) ∧
    ∀ F ⊆ P, (F.card:ℝ) < a/d^3 → |W.residual (W.window P) M F| ≤ e*F.card

theorem LayerTest.packet (H : W.LayerTest P a d t D) (tp : 0 < t)
    (big : 2 ≤ D) (small : (s.card:ℝ) < a/d^3) :
    (((W.window P).window s).scaleBy t tp.le).Op (D^(-45:ℝ)) := by
  obtain ⟨side,wo⟩ := H.side
  obtain ⟨M,c,z,e,zn,cn,room,err,thin,le,test⟩ := H.inputs
  have dp : 0 < D := by linarith
  have h : Comparison W (W.window P) P a d t (z*D^(-500:ℝ)) c e := by
    refine ⟨H.sym,H.stoch,H.size,H.degree,thin,by positivity,cn,H.sym.window _,
      window_mass H.sym (by positivity) H.cap,?_,H.cap,?_⟩
    · intro x hx y
      simp [window,hx]
    intro A sub sm
    exact middle_test wo (H.sym.window _) H.sym (window_le W P) le
      (fun F hf => test F (hf.trans sub) ((Nat.cast_le.mpr (card_le_card hf)).trans_lt sm))
  exact h.packet tp big le_rfl err room small

end Lovasz.Ten.Returns.Kernel
end

end PartTenLayerTest

/- Lovasz.TenProjection -/
section PartTenProjection

/-! # Sparsity projects through either allowed choice of locations -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open SimpleGraph Lovasz.Six Lovasz.Seven Lovasz.Unified Lovasz.Simplified
variable {V W : Type} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {Γ T : SimpleGraph W} {orig : Γ →g G}
  {d k : ℕ} {U : Set V} {R : Weight W}

/-- An injective map preserving adjacency bounds the ordered edge
count, even if its image is not an induced subgraph. -/
lemma inject_edges (f : W → V) (inj : Function.Injective f)
    (hom : ∀ x y, Γ.Adj x y → G.Adj (f x) (f y)) :
    Γ.edgeSet.ncard ≤ G.edgeSet.ncard := by
  let A := univ.image f
  let e (x y) := if G.Adj x y then (1:ℝ) else 0
  have nn (x y) : 0 ≤ e x y := by unfold e; split <;> simp
  have le : 2*(Γ.edgeSet.ncard:ℝ) ≤ 2*(G.edgeSet.ncard:ℝ) := by
    rw [← ordered_count,← ordered_count]
    calc
      _ ≤ ∑ u ∈ A, ∑ v ∈ A, e u v := by
        unfold A
        rw [sum_image inj.injOn]
        apply sum_le_sum
        intro x _
        rw [sum_image inj.injOn]
        refine sum_le_sum fun y _ => ?_
        split
        · next h => exact le_of_eq (ite_eq_left (hom x y h)).symm
        exact nn _ _
      _ ≤ ∑ u, ∑ v, e u v := by
        refine le_trans (sum_le_sum (s := A) (fun u _ =>
          sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun v _ _ => nn u v))) ?_
        exact sum_le_sum_of_subset_of_nonneg (subset_univ A)
          (fun u _ _ => sum_nonneg fun v _ => nn u v)
  exact_mod_cast (by linarith : (Γ.edgeSet.ncard:ℝ) ≤ G.edgeSet.ncard)

lemma induced_image {H : SimpleGraph V} {S : Set W} {A : Set V}
    (e : Γ ≃g H) (inside : ∀ x ∈ S, e x ∈ A) :
    (Γ.induce S).edgeSet.ncard ≤ (H.induce A).edgeSet.ncard := by
  exact inject_edges (fun x : S => (⟨e x,inside _ x.property⟩ : A))
    (fun _ _ eq => Subtype.ext (e.injective (congrArg Subtype.val eq)))
    (fun x y h => e.map_rel_iff.mpr h)

theorem projection (h : Standard orig) (S : Set W) :
    (Γ.induce S).edgeSet.ncard ≤ 2*(G.induce (orig '' S)).edgeSet.ncard := by
  rcases h with ⟨_,e,eq⟩|⟨_,e,eq⟩
  · have sub (x) (hx : x ∈ S) : e x ∈ orig '' S := ⟨x,hx,eq x⟩
    exact (induced_image e sub).trans (by omega)
  rw [← lifted_edges]
  apply induced_image e
  intro x hx
  exact ⟨x,hx,eq x⟩

end Lovasz.Ten.Returns
end

end PartTenProjection

/- Lovasz.TenInside -/
section PartTenInside

/-! # Edge counts below the least witness and their uniform-walk mass -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open SimpleGraph Lovasz.Six Lovasz.Seven Lovasz.Unified Lovasz.Simplified
variable {V W : Type} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {Γ T : SimpleGraph W} {orig : Γ →g G}
  {d k : ℕ} {U : Set V} {R : Weight W}

def kernel (R : Weight W) : Kernel W := ⟨R.w,R.nn⟩

lemma uniform_count {P : Weight W} (un : Metric.Uniform Γ P d) (F : Finset W) :
    (d:ℝ)*(kernel P).internalMass F =
      2*((Γ.induce (F:Set W)).edgeSet.ncard:ℝ) := by
  let z (x y : W) := if Γ.Adj x y then (1:ℝ) else 0
  have ent (x y : W) : (d:ℝ)*P.w x y = z x y := by
    have dp := un.pos
    by_cases e : Γ.Adj x y
    · simp [z,e,un.edge x y e,dp.ne']
    simp [z,e,un.supp x y e]
  have eq (f : W → ℝ) : ∑ x ∈ F, f x = ∑ x : (F : Set W), f x :=
    sum_subtype F (fun x => Iff.rfl) f
  simp only [Kernel.internalMass,Kernel.into,kernel,Finset.mul_sum,ent]
  rw [eq,← ordered_count]
  exact sum_congr rfl fun x _ => eq (z x)

lemma sparse_projected (P : Seven.Prepared G Γ T orig U R d k)
    (large : 2 ≤ scale d) {F : Finset W} (small : F.card < U.ncard) :
    factor d * ((Γ.induce (F:Set W)).edgeSet.ncard:ℝ) ≤ 2*d*F.card := by
  let S : Set V := orig '' (F:Set W)
  have bound : S.ncard ≤ F.card := by
    simpa [S] using (Set.ncard_image_le (s := (F:Set W)) (f := orig))
  have lt := bound.trans_lt small
  have sc : 0 ≤ scale d := by linarith
  have fac : 0 ≤ factor d := pow_nonneg sc _
  by_cases ne : (F:Set W).Nonempty
  · have low : factor d * ((G.induce S).edgeSet.ncard:ℝ) < (d:ℝ)*S.ncard :=
      lt_of_not_ge fun high => (not_le_of_gt lt) (P.least.2 S ⟨ne.image orig,high⟩)
    have proj : ((Γ.induce (F:Set W)).edgeSet.ncard:ℝ) ≤
        2*((G.induce S).edgeSet.ncard:ℝ) := by exact_mod_cast projection P.locations (F:Set W)
    have cmp : (d:ℝ) * S.ncard ≤ (d:ℝ) * F.card :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) (by positivity)
    linarith only [low,cmp,mul_le_mul_of_nonneg_left proj fac]
  have empty : F = ∅ := not_nonempty_iff_eq_empty.mp (fun h => ne h)
  obtain ⟨Q,un,_⟩ := P.blend
  have count := uniform_count un F
  rw [empty] at count ⊢
  have zero : ((Γ.induce ((∅ : Finset W) : Set W)).edgeSet.ncard:ℝ) = 0 := by
    simp only [Kernel.internalMass,sum_empty,mul_zero] at count
    linarith
  rw [zero]
  simp

end Lovasz.Ten.Returns
end

end PartTenInside

/- Lovasz.TenSmallWeight -/
section PartTenSmallWeight

/-! # Using the stochastic mixture on all sets smaller than the least dense witness -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open SimpleGraph Lovasz.Six Lovasz.Seven Lovasz.Unified Lovasz.Simplified
variable {V W : Type} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {Γ T : SimpleGraph W} {orig : Γ →g G}
  {d k : ℕ} {U : Set V} {R : Weight W}

lemma internal_nn (R : Weight W) (F : Finset W) :
    0 ≤ (kernel R).internalMass F :=
  sum_nonneg fun x _ => (kernel R).into_nn F x

lemma internal_cap (R : Weight W) (F : Finset W) :
    (kernel R).internalMass F ≤ (F.card:ℝ) := by
  have row (x) : (kernel R).into F x ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun y _ _ => R.nn x y)).trans_eq
      (R.stochastic x)
  simpa [Kernel.internalMass] using sum_le_sum (s := F) (fun x _ => row x)

lemma internal_mix {P : Weight W} (blend : Metric.Blend P R d) (F : Finset W) :
    (kernel R).internalMass F ≤
      (kernel P).internalMass F + (d:ℝ)^(-1/2:ℝ)*F.card := by
  obtain ⟨X,cn,cs,eq⟩ := blend
  have id : (kernel R).internalMass F =
      (1-(d:ℝ)^(-1/2:ℝ))*(kernel P).internalMass F +
      (d:ℝ)^(-1/2:ℝ)*(kernel X).internalMass F := by
    rw [eq]
    simp only [Kernel.internalMass,Kernel.into,kernel,Metric.mix,
      sum_add_distrib,Finset.mul_sum]
  rw [id]
  exact add_le_add (mul_le_of_le_one_left (internal_nn P F) (by linarith))
    (mul_le_mul_of_nonneg_left (internal_cap X F) cn)

lemma scale_inv (large : 2 ≤ scale d) :
    scale d ^ (-500:ℝ) = (factor d)⁻¹ := by
  rw [Real.rpow_neg (by linarith)]
  unfold factor
  norm_num

theorem small_weight (P : Seven.Prepared G Γ T orig U R d k)
    (large : 2 ≤ scale d) (gap : (d:ℝ)^(-1/2:ℝ) ≤ scale d ^ (-500:ℝ))
    (F : Finset W) (small : F.card < U.ncard) :
    (kernel R).internalMass F ≤ 5 * scale d ^ (-500:ℝ) * F.card := by
  obtain ⟨Q,un,blend⟩ := P.blend
  have dp := un.pos
  have sp : 0 < scale d := by linarith
  have fp : 0 < factor d := pow_pos sp _
  have base : (kernel Q).internalMass F ≤ 4*scale d^(-500:ℝ)*F.card := by
    rw [scale_inv large,mul_comm 4,mul_assoc,le_inv_mul_iff₀ fp]
    apply le_of_mul_le_mul_left _ dp
    rw [mul_left_comm,uniform_count un F]
    linarith only [sparse_projected P large small]
  refine (internal_mix blend F).trans ?_
  linarith only [base,mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg (α:=ℝ) F.card)]

end Lovasz.Ten.Returns
end

end PartTenSmallWeight

/- Lovasz.TenPacketInput -/
section PartTenPacketInput

/-! # Obtaining packet inputs from the actual prepared graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open SimpleGraph Lovasz.Six Lovasz.Seven Lovasz.Unified Lovasz.Simplified
variable {V W : Type} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {Γ T : SimpleGraph W} {orig : Γ →g G}
  {d k : ℕ} {U : Set V} {R : Weight W}

omit [Fintype V] in
lemma weighted_degree (P : Seven.Prepared G Γ T orig U R d k) :
    (kernel R).DegreeBound d := by
  intro y
  have sub : (univ.filter fun x => (kernel R).w x y ≠ 0) ⊆ univ.filter (Γ.Adj y) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra bad
    exact (mem_filter.mp hx).2 (P.metric.supp x y (fun e => bad e.symm))
  exact Nat.cast_le.mpr ((card_le_card sub).trans_eq (Metric.adj_count P.degrees y))

omit [Fintype V] in
lemma weighted_shores (P : Seven.Prepared G Γ T orig U R d k) :
    ∃ side : W → Bool, (kernel R).Opposite side := by
  obtain ⟨col⟩ := P.bipartite
  refine ⟨fun v => decide (col v = 0),fun x y eq => P.metric.supp x y ?_⟩
  intro h
  apply col.valid h
  by_cases hx : col x = 0 <;> by_cases hy : col y = 0 <;> simp [hx,hy] at eq ⊢
  omega

lemma weighted_stoch (R : Weight W) (y : W) : ∑ x, (kernel R).w x y = 1 := by
  exact (sum_congr rfl fun x _ => R.symm x y).trans (R.stochastic y)

theorem packet_input (P : Seven.Prepared G Γ T orig U R d k)
    (large : 2 ≤ scale d) (gap : (d:ℝ)^(-1/2:ℝ) ≤ scale d ^ (-500:ℝ))
    (size : 1 ≤ (d:ℝ)) {t c e : ℝ} {A : Finset W} {M : Kernel W}
    (cap : ∀ x, (kernel R).into A x ≤ 2*t)
    (cn : 0 ≤ c) (room : 20*c+1 ≤ scale d)
    (err : e ≤ t^3*scale d^(-500:ℝ))
    (middle : ∀ u v, M.w u v ≤ c*t^2*R.w u v)
    (test : ∀ F ⊆ A, (F.card:ℝ) < (U.ncard:ℝ)/(d:ℝ)^3 →
      |(kernel R).residual ((kernel R).window A) M F| ≤ e*F.card) :
    (kernel R).LayerTest A U.ncard d t (scale d) := by
  exact ⟨R.symm,weighted_stoch R,size,weighted_degree P,cap,weighted_shores P,
    M,c,5,e,by norm_num,cn,by linarith,err,
    fun F small => small_weight P large gap F (Nat.cast_lt.mp small),middle,test⟩

end Lovasz.Ten.Returns
end

end PartTenPacketInput

/- Lovasz.NineColors -/
section PartNineColors

/-! # Summing the endpoint errors over ordered color pairs, lines 1867–1874 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Eight.Pattern Lovasz.Orientation
namespace Colors

abbrev Groups (m : ℕ) := Fin m × Fin m

variable {m : ℕ} {V : Type} [Fintype V] {I : Groups m → Type} [∀ k, Fintype (I k)]
  (P : (k : Groups m) → Pairs (I k) V) (W : Weight V)

def Colored (color : V → Fin m) :=
  ∀ k i, color ((P k).a i) = k.1 ∧ color ((P k).b i) = k.2

lemma incidence {color : V → Fin m} (matchEnds : Colored P color) (x : V) :
    (univ.filter fun k => x ∈ Cost.ends (P k)).card ≤ 2*m := by
  let row := univ.image fun i : Fin m => (color x,i)
  let col := univ.image fun i : Fin m => (i,color x)
  have sub : (univ.filter fun k => x ∈ Cost.ends (P k)) ⊆ row ∪ col := by
    rintro ⟨a,b⟩ h
    rcases mem_union.mp (mem_filter.mp h).2 with l | r
    · obtain ⟨i,_,rfl⟩ := mem_image.mp l
      exact mem_union_left _ (mem_image.mpr ⟨b,mem_univ _,Prod.ext (matchEnds _ i).1 rfl⟩)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp r
      exact mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,Prod.ext rfl (matchEnds _ i).2⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [two_mul]
  apply Nat.add_le_add
  · exact card_image_le.trans (by simp)
  · exact card_image_le.trans (by simp)

lemma residual_sum {color : V → Fin m} (matchEnds : Colored P color)
    (base : ∀ k, (P k).W = W) (F : V → ℝ) :
    (∑ k, Cost.residual (P k) F) ≤ 4*m*W.energy F := by
  let b (x : V) := (F x - W.avg F x)^2
  have eq (k) : Cost.residual (P k) F =
      ∑ x, if x ∈ Cost.ends (P k) then b x else 0 := by
    simp [Cost.residual,base,b]
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, (2*m:ℝ)*b x := by
      apply sum_le_sum
      intro x _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast incidence P matchEnds x)
        (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      unfold b
      linarith only [mul_le_mul_of_nonneg_left (W.avg_error_sq F) (Nat.cast_nonneg (α := ℝ) m)]

end Colors

end Lovasz.Nine
end

end PartNineColors

/- Lovasz.NineAverage -/
section PartNineAverage

/-! # The normalized allowance of all color pairs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Eight.Pattern Lovasz.Orientation
namespace Colors

variable {m : ℕ} {V : Type} [Fintype V] {I : Groups m → Type} [∀ k, Fintype (I k)]
  (P : (k : Groups m) → Pairs (I k) V) (W : Weight V)

def norm (τ : ℝ) (m : ℕ) := (m:ℝ)^2 * τ

def walkCost (ω : (k : Groups m) → I k → ℝ) (F : V → ℝ) :=
  ∑ k, ∑ i, ω k i * |(P k).grad F i|

lemma sum_mu {τ : ℝ} {ω : (k : Groups m) → I k → ℝ}
    (weights : ∀ k i, (P k).μ i = norm τ m * ω k i) {F : V → ℝ} (bin : Binary F) :
    (∑ k, (P k).weight ((P k).grad F)) = norm τ m * walkCost P ω F := by
  unfold walkCost Pairs.weight
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have gr := (Test.shape (ψ := id) (fun _ => rfl) (Test.ternary_grad (P k) bin i)).1
  rw [weights,← gr]
  simp only [id_eq,mul_assoc]

lemma total {τ L : ℝ} {ω : (k : Groups m) → I k → ℝ}
    {color : V → Fin m} (matchEnds : Colored P color)
    (base : ∀ k, (P k).W = W) (scale : ∀ k, (P k).τ = τ)
    (weights : ∀ k i, (P k).μ i = norm τ m * ω k i)
    (large : 1 ≤ τ * m) (p : 0 < norm τ m)
    {F} (bin : Binary F) (cost : walkCost P ω F ≤ L*W.energy F) :
    (∑ k, Test.allowance (P k) F) ≤ norm τ m * ((L + 160)*W.energy F) := by
  have avg : (∑ _k : Groups m, τ * W.energy F) = norm τ m * W.energy F := by
    simp [Groups,norm]
    ring
  have many : (m:ℝ) ≤ norm τ m := by
    unfold norm
    linarith only [mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (α := ℝ) m)]
  simp only [Test.allowance,base,scale,sum_add_distrib,← Finset.mul_sum]
  rw [← Finset.mul_sum] at avg
  rw [sum_mu P weights bin,avg]
  linarith only [mul_le_mul_of_nonneg_left cost p.le,residual_sum P W matchEnds base F,
    mul_le_mul_of_nonneg_right many (W.energy_nonneg F)]

end Colors

end Lovasz.Nine
end

end PartNineAverage

/- Lovasz.NineWalk -/
section PartNineWalk

/-! # Simultaneous walk tests on a grouped list of eligible tuples -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Eight.Pattern Lovasz.Orientation
namespace Colors

variable {m : ℕ} {V : Type} [Fintype V] {I : Groups m → Type} [∀ k, Fintype (I k)]
  (P : (k : Groups m) → Pairs (I k) V) (W : Weight V)

open Lovasz.Simplified Lovasz.Sample
variable {T : Type} [Fintype T] {Q : T → Type} [∀ t, Fintype (Q t)]
  (Z : (k : Groups m) → Test Q (I k)) {p : (t : T) → Q t → ℝ}
  {η : T → ℝ} {Λ e c A B : ℝ}
  {ω : (k : Groups m) → I k → ℝ}

def difference (p : (t : T) → Q t → ℝ) (ω : (k : Groups m) → I k → ℝ)
    (ψ : ℝ → ℝ) (x : ∀ t, Q t) (F : V → ℝ) :=
  ∑ k, ∑ i ∈ (Z k).sel x, ω k i * ((Z k).Z.obs i x - E p ((Z k).Z.obs i)) *
    ψ ((P k).grad F i)

def WalkTest (p : (t : T) → Q t → ℝ) (ω : (k : Groups m) → I k → ℝ)
    (ψ : ℝ → ℝ) (err : ℝ) (x : ∀ t, Q t) :=
  ∀ F, Binary F → |difference P Z p ω ψ x F| ≤ err * W.energy F

structure Data (p : (t : T) → Q t → ℝ) (η : T → ℝ)
    (ω : (k : Groups m) → I k → ℝ) (Λ e A τ L : ℝ) : Prop where
  colors : ∃ color, Colored P color
  base : ∀ k, (P k).W = W
  scale : ∀ k, (P k).τ = τ
  enough : 1 ≤ τ*m
  positive : 0 < norm τ m
  weights : ∀ k i, (P k).μ i = norm τ m * ω k i
  coeff : ∀ k i, (Z k).ell i = norm τ m * ω k i
  inputs : ∀ k, (Z k).Inputs p η (P k) Λ e
  smooth : ∀ k, Cost.Smooth (P k)
  low : ∀ k i, Λ^(-A) ≤ (P k).μ i
  walk : ∀ F, Binary F → walkCost P ω F ≤ L * W.energy F

variable {P W Z} {τ L err : ℝ}

lemma Data.merge (d : Data P W Z p η ω Λ e A τ L)
    {ψ : ℝ → ℝ} {α : ℝ} (an : 0 ≤ α) (budget : α*(L+160) ≤ err)
    (x : ∀ t, Q t) (ok : ∀ k, (Z k).Cut p (P k) ψ α x) :
    WalkTest P W Z p ω ψ err x := by
  intro F bin
  obtain ⟨color,h⟩ := d.colors
  have eq : norm τ m * difference P Z p ω ψ x F =
      ∑ k, (Z k).deviation p (P k) ψ x F := by
    simp only [difference,Test.deviation,d.coeff,Finset.mul_sum,mul_assoc]
  apply le_of_mul_le_mul_left _ d.positive
  rw [← abs_of_pos d.positive,← abs_mul,abs_of_pos d.positive,eq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => ok k F bin).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (total P W h d.base d.scale d.weights d.enough
    d.positive bin (d.walk F bin)) an).trans ?_
  linarith only [mul_le_mul_of_nonneg_right budget (mul_nonneg d.positive.le (W.energy_nonneg F))]

theorem Data.guarantee (d : Data P W Z p η ω Λ e A τ L)
    (hp : ∀ t, p t ∈ laws (Q t)) (r : Rates Λ e c A B)
    (budget : c*e*(L+160) ≤ err) :
    Guaranteed p η (fun t => ∑ k, 2 * (Z k).price Λ B t)
      (fun x => WalkTest P W Z p ω id err x ∧ WalkTest P W Z p ω abs err x) := by
  have an := mul_nonneg r.cp.le r.ep.le
  have all (k) := (d.inputs k).both hp r (d.smooth k) (d.low k)
  refine (Guaranteed.family univ _ _ all).weaken (fun t => le_rfl) ?_
  intro x ok
  exact ⟨d.merge an budget x (fun k => (ok k (mem_univ _)).1),
    d.merge an budget x (fun k => (ok k (mem_univ _)).2)⟩

end Colors

end Lovasz.Nine
end

end PartNineWalk

/- Lovasz.NineScales -/
section PartNineScales

/-! # The exact error and color scales in the ninth walk test -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Eight.Pattern Lovasz.Orientation
namespace Colors

variable {m : ℕ} {V : Type} [Fintype V] {I : Groups m → Type} [∀ k, Fintype (I k)]
  (P : (k : Groups m) → Pairs (I k) V) (W : Weight V)

lemma enough_colors {Λ : ℝ} (big : 1 ≤ Λ) (many : Λ^1500 ≤ (m:ℝ)) :
    1 ≤ 1/Λ^1000 * m ∧ 0 < norm (1/Λ^1000) m := by
  have lp : 0 < Λ := zero_lt_one.trans_le big
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) many
  constructor
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_pow_right₀ big (by decide : 1000 ≤ 1500)).trans many
  · unfold norm; positivity

lemma walk_scale {Λ c : ℝ} (big : 163 ≤ Λ) (small : c ≤ Λ) :
    c * (1/Λ^200) * (3*Λ^10+160) ≤ 1/Λ^150 := by
  have one : 1 ≤ Λ := by linarith
  have lp : 0 < Λ := by linarith
  have factor : 3*Λ^10+160 ≤ Λ^11 := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left big (pow_nonneg lp.le 10),
      one_le_pow₀ one (n := 10)]
  have prod : c*(3*Λ^10+160) ≤ Λ^50 := by
    refine (mul_le_mul small factor (by positivity) lp.le).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ one (by decide)
  calc
    _ = (c*(3*Λ^10+160))/Λ^200 := by ring
    _ ≤ Λ^50/Λ^200 := div_le_div_of_nonneg_right prod (by positivity)
    _ = _ := by rw [show Λ^200 = Λ^50 * Λ^150 from pow_add Λ 50 150]; field_simp

open Lovasz.Simplified Lovasz.Sample
variable {T : Type} [Fintype T] {Q : T → Type} [∀ t, Fintype (Q t)]
  (Z : (k : Groups m) → Test Q (I k)) {p : (t : T) → Q t → ℝ}
  {η : T → ℝ} {Λ e c A B : ℝ}
  {ω : (k : Groups m) → I k → ℝ}

theorem walktest (d : Data P W Z p η ω Λ (1/Λ^200) A (1/Λ^1000) (3*Λ^10))
    (hp : ∀ t, p t ∈ laws (Q t)) (r : Rates Λ (1/Λ^200) c A B)
    (big : 163 ≤ Λ) (small : c ≤ Λ) :
    Guaranteed p η (fun t => ∑ k, 2 * (Z k).price Λ B t)
      (fun x => WalkTest P W Z p ω id (1/Λ^150) x ∧ WalkTest P W Z p ω abs (1/Λ^150) x) :=
  d.guarantee hp r (walk_scale big small)

end Colors

end Lovasz.Nine
end

end PartNineScales

/- Lovasz.TenBinaryWalk -/
section PartTenBinaryWalk

/-! # Restricting the grouped binary walk test to the small-set norm problem -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open SimpleGraph Lovasz.Six Lovasz.Seven Lovasz.Unified Lovasz.Simplified
variable {V W : Type} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {Γ T : SimpleGraph W} {orig : Γ →g G}
  {d k : ℕ} {U : Set V} {R : Weight W}

open Kernel Lovasz.Orientation
omit [Fintype W] in
lemma bit_binary (A : Finset W) : Binary (bit A) := by
  intro x
  unfold bit
  split <;> simp

lemma bit_sum (A : Finset W) : (∑ x, bit A x) = (A.card:ℝ) := by simp [bit]

lemma bit_energy (R : Weight W) (F : Finset W) : R.energy (bit F) ≤ F.card := by
  have e (x y) : (bit F x - bit F y)^2 ≤ bit F x + bit F y := by
    by_cases hx : x ∈ F <;> by_cases hy : y ∈ F <;> norm_num [bit,hx,hy]
  have fst : (∑ x, ∑ y, R.w x y * bit F x) = (F.card:ℝ) := by
    simp only [← Finset.sum_mul,R.stochastic,one_mul,bit_sum]
  have snd : (∑ x, ∑ y, R.w x y * bit F y) = (F.card:ℝ) := by
    rw [sum_comm]
    have col (y) : ∑ x, R.w x y = 1 := weighted_stoch R y
    simp only [← Finset.sum_mul,col,one_mul,bit_sum]
  rw [Weight.energy,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine le_trans (sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => mul_le_mul_of_nonneg_left (e x y) (R.nn x y)) ?_
  simp only [mul_add,Finset.sum_add_distrib,fst,snd]
  linarith


open Kernel Lovasz.Nine Lovasz.Nine.Colors Lovasz.Eight.Pattern Lovasz.Sample
variable {m : ℕ} {I : Groups m → Type} [∀ j, Fintype (I j)]
  {B : (j : Groups m) → Pairs (I j) W} {J : Type} [Fintype J]
  {Q : J → Type} [∀ j, Fintype (Q j)] {Z : (j : Groups m) → Nine.Test Q (I j)}
  {p : (j : J) → Q j → ℝ} {ω : (j : Groups m) → I j → ℝ} {x : ∀ j, Q j}

omit [∀ j, Fintype (I j)] in
/-- The grouped absolute walk test, after identifying the sum on
the selected tuples with the middle-edge discrepancy. -/
theorem packet_of_walktest (P : Seven.Prepared G Γ T orig U R d k)
    (large : 2 ≤ scale d) (gap : (d:ℝ)^(-1/2:ℝ) ≤ scale d ^ (-500:ℝ))
    (size : 1 ≤ (d:ℝ)) {t c e : ℝ} {A s : Finset W} {M : Kernel W}
    (tp : 0 < t) (cap : ∀ y, (kernel R).into A y ≤ 2*t)
    (cn : 0 ≤ c) (room : 20*c+1 ≤ scale d)
    (en : 0 ≤ e) (err : e ≤ t^3*scale d^(-500:ℝ))
    (middle : ∀ u v, M.w u v ≤ c*t^2*R.w u v)
    (idx : ∀ F ⊆ A, (kernel R).residual ((kernel R).window A) M F =
      difference B Z p ω abs x (bit F))
    (test : WalkTest B R Z p ω abs e x)
    (small : (s.card:ℝ) < (U.ncard:ℝ)/(d:ℝ)^3) :
    ((((kernel R).window A).window s).scaleBy t tp.le).Op (scale d^(-45:ℝ)) := by
  refine (packet_input P large gap size cap cn room err middle ?_).packet tp large small
  intro F hf _
  rw [idx _ hf]
  exact (test _ (bit_binary F)).trans (mul_le_mul_of_nonneg_left (bit_energy R F) en)

end Lovasz.Ten.Returns
end

end PartTenBinaryWalk

/- Lovasz.PacketOperator -/
section PartPacketOperator

/-! # The very same unrestricted walk test gives small-set operator control -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

open Lovasz.Ten.Returns
open Lovasz.Ten.Returns.Kernel
variable {P : Means R t} {C : Type} {c : V → C}

def Means.middle (P : Means R t) : Kernel V where
  w x y := R.w x y * P.pair x y
  nn x y := mul_nonneg (R.nn x y) (P.pair_nn x y)

lemma Means.dom (P : Means R t) (x y : V) :
    P.middle.w x y ≤ 4*t^2*R.w x y := by
  change R.w x y * P.pair x y ≤ _
  rcases (R.nn x y).eq_or_lt with h|h
  · simp [← h]
  rw [mul_comm _ (R.w x y)]
  exact mul_le_mul_of_nonneg_left (P.upper x y h) h.le

lemma interchange (z : V → V → V → V → ℝ) :
    ∑ a, ∑ b, ∑ x, ∑ y, z a b x y = ∑ x, ∑ y, ∑ a, ∑ b, z a b x y := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := univ) (t := univ) (f := fun (a x : V × V) => z a.1 a.2 x.1 x.2))

lemma residual_eq_test (P : Means R t) (S F : Finset V) :
    (kernel R).residual ((kernel R).window S) P.middle F =
      toll R (fun x y => both S x y-P.pair x y) (spread (free R) (bit F)) := by
  unfold Kernel.residual toll spread
  rw [interchange]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [kernel,window,Means.middle,free,gap,R.symm a x]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [both,sel,hx,hy] <;> ring

open SimpleGraph Lovasz.Unified
variable {U : Type} [Fintype U] {G : SimpleGraph U} {Γ T : SimpleGraph V}
  {orig : Γ →g G} {D : Set U} {d k : ℕ}

/-- No second discrepancy assumption about the cube is needed. -/
theorem Tests.layerTest (L : Tests R S c t ε P) (row : Rows R S t)
    (prep : Seven.Prepared G Γ T orig D R d k)
    (big : 81 ≤ scale d) (tiny : (d:ℝ)^(-1/2:ℝ) ≤ scale d^(-500:ℝ))
    (size : 1 ≤ (d:ℝ)) (en : 0 ≤ ε) (err : ε ≤ t^3*scale d^(-500:ℝ)) :
    (kernel R).LayerTest S D.ncard d t (scale d) := by
  refine packet_input prep (by linarith) tiny size row.upper (c := 4) (by norm_num)
    (by linarith) err P.dom ?_
  intro F _ _
  rw [residual_eq_test]
  exact (L.full _ (bit_binary F)).trans (mul_le_mul_of_nonneg_left (bit_energy R F) en)

end Lovasz.Ten.Layers
end

end PartPacketOperator

/- Lovasz.PacketLayer -/
section PartPacketLayer

/-! # Deterministic conclusions of the balanced classes lemma, lines 691–715 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

open SimpleGraph Lovasz.Unified Lovasz.Ten.Returns Filter
variable {σ : V → ℝ} {z : V → V} {C : Type} {c : V → C}
  {P : Means R t} {a D d Λ : ℝ}

/-- All the deterministic conclusions for one union, along with the
intermediate operator certificate used by the return calculation. -/
structure Layer (R : Weight V) (S : Finset V) (σ : V → ℝ) (a d D Λ t : ℝ) where
  signs : Sides R σ
  width : 1/Λ ≤ t
  row : Rows R S t
  extend : Extension R S t
  variation : ∀ f, Binary f → cut R (both S) (R.avg f) ≤ 25*t^2*R.energy f
  weights : Weights R S σ t (1/Λ)
  op : (kernel R).LayerTest S a d t D

lemma row_estimates (large : 8 ≤ Λ) (width : 1/Λ ≤ t) (ts : t ≤ 1)
    (close : ∀ x, |R.mass x S-t| ≤ 1/Λ^7) : Rows R S t := by
  have lp : 0 < Λ := by linarith
  have hi : 1/Λ^7 ≤ t/2 := by
    have h : Λ^2 ≤ Λ^7 := pow_le_pow_right₀ (by linarith) (by decide)
    refine (one_div_le_one_div_of_le (by positivity) h).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ lp] at width
    linarith only [mul_le_mul_of_nonneg_right width lp.le,large]
  refine ⟨lt_of_lt_of_le (by positivity) width,ts,fun x => ?_,fun x => ?_⟩
  · linarith only [hi,(abs_le.mp (close x)).1]
  · linarith only [hi,(abs_le.mp (close x)).2,show 0 ≤ t from le_trans (by positivity) width]

variable {U : Type} [Fintype U] {G : SimpleGraph U} {Γ T : SimpleGraph V}
  {orig : Γ →g G} {B : Set U} {n k : ℕ}

/-- The same tests simultaneously supply the extension, stochastic
weights, variation and norm estimates. The degree threshold is uniform. -/
theorem layer (prep : Seven.Prepared G Γ T orig B R n k)
    (room : Room n (scale n) Λ) (eq : Λ = ambient n)
    (s : Sides R σ) (w : 1/(4*(qCount (scale n):ℝ)) ≤ t) (ts : t ≤ 1)
    (col : Colors R c t) (A : Accuracy R S t P n (1/Λ^7) σ)
    (L : Tests R S c t (1/Λ^120) P)
    (F : Fluctuations R S t P (1/Λ^7) σ z) :
    Nonempty (Layer R S σ B.ncard n (scale n) (ambient n) t) := by
  subst Λ
  have hi := room.large
  have lp : 0 < ambient n := by linarith
  have w' := room.width w
  have row := row_estimates (by linarith : 8 ≤ ambient n) w' ts A.rows
  obtain ⟨extend,corr,err,_⟩ := room.power w'
  have ext := L.extension row col (by positivity) extend
  have defic := deficit_of_tests A F s row prep.metric prep.linked prep.degrees room.cut
  have small : 1/(ambient n) < 1 := by rw [div_lt_iff₀ lp]; linarith
  obtain ⟨weights⟩ := Layers.weights s ext defic (by positivity) row.tp (by positivity) small corr
  have big := room.big
  refine ⟨s,w',row,ext,?_,weights,
    L.layerTest row prep big room.tiny room.dp (by positivity) (room.order w)⟩
  intro f hf
  exact (L.pair hf).trans (mul_le_mul_of_nonneg_right (by linarith only [err]) (R.energy_nonneg f))

theorem Layer.norm (L : Layer R S σ a d D Λ t) (room : Room d D Λ)
    (u : Finset V) (small : (u.card:ℝ) < a/d^3) :
    ((((kernel R).window S).window u).scaleBy t L.row.tp.le).Op (D^(-45:ℝ)) :=
  L.op.packet L.row.tp (by linarith [room.big]) small

end Lovasz.Ten.Layers
end

end PartPacketLayer

/- Lovasz.TenAction -/
section PartTenAction

/-! # Weighted directed steps with distinct realizations between the same vertices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {V I E : Type} [Fintype E]

/-- A code for a move from x determines its destination and whether
a trial must be paid. Unavailable codes contribute zero. -/
structure Action (V I E : Type) where
  valid : V → E → Prop
  dest : V → E → V
  trial : V → E → Option I

namespace Action
variable (p : I → ℝ) (pn : ∀ i, 0 ≤ p i)

def wt (A : Action V I E) (x : V) (e : E) : ℝ :=
  if A.valid x e then ((A.trial x e).map (fun i => 2*p i)).getD 1 else 0

omit [Fintype E] in
include pn in
lemma wt_nn (A : Action V I E) (x : V) (e : E) : 0 ≤ A.wt p x e := by
  unfold wt
  split
  · cases A.trial x e <;> simp [pn]
  · exact le_rfl

def matrix (pn : ∀ i, 0 ≤ p i) (A : Action V I E) : Kernel V where
  w x y := ∑ e, if A.dest x e = y then A.wt p x e else 0
  nn x y := sum_nonneg fun e _ => by split; exact wt_nn p pn A x e; exact le_rfl

def codes (E : Type) [Fintype E] : ℕ → Finset (List E)
  | 0 => {[]}
  | n+1 => ((univ : Finset E) ×ˢ codes E n).image (fun z => z.1 :: z.2)

@[simp] lemma mem_codes {l : List E} {n : ℕ} : l ∈ codes E n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [codes]
  | succ n ih => cases l <;> simp [codes,ih]

omit [Fintype E] in
lemma cons_inj : Function.Injective (fun z : E × List E => z.1 :: z.2) := by
  rintro ⟨a,l⟩ ⟨b,r⟩ e
  exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2

@[simp] lemma card_codes (E : Type) [Fintype E] (n : ℕ) :
    (codes E n).card = Fintype.card E ^ n := by
  induction n with
  | zero => simp [codes]
  | succ n ih =>
    rw [codes,card_image_of_injective _ cons_inj,card_product,ih,pow_succ',card_univ]

def cost : List (Action V I E) → V → V → List E → ℝ
  | [], x, y, [] => if x = y then 1 else 0
  | A::l, x, y, e::c => A.wt p x e * cost l (A.dest x e) y c
  | _, _, _, _ => 0

omit [Fintype E] in
include pn in
lemma cost_nn (l : List (Action V I E)) (x y : V) (c : List E) :
    0 ≤ cost p l x y c := by
  induction l generalizing x c with
  | nil => cases c <;> simp [cost]
           split <;> simp
  | cons A l ih =>
    cases c with
    | nil => simp [cost]
    | cons e c => exact mul_nonneg (wt_nn p pn A x e) (ih _ c)

end Action

end Lovasz.Ten.Returns
end

end PartTenAction

/- Lovasz.TenExpansion -/
section PartTenExpansion

/-! # The sum over codes is exactly a matrix product entry -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {V I E : Type} [Fintype E]

namespace Action

/-- An actual return uses no trial twice. The unrestricted sum over
all codes will not need this restriction. -/
inductive Realized : List (Action V I E) → V → V → List E → Finset I → Prop
  | nil (x : V) : Realized [] x x [] ∅
  | fixed {A : Action V I E} {l : List (Action V I E)}
      {x y : V} {e : E} {c : List E} {s : Finset I} :
      A.valid x e → A.trial x e = none → Realized l (A.dest x e) y c s →
      Realized (A::l) x y (e::c) s
  | trial {A : Action V I E} {l : List (Action V I E)}
      {x y : V} {e : E} {c : List E} {s : Finset I} {i : I} :
      A.valid x e → A.trial x e = some i → i ∉ s → Realized l (A.dest x e) y c s →
      Realized (A::l) x y (e::c) (insert i s)

variable {l : List (Action V I E)} {x y : V} {c : List E} {s : Finset I}

lemma Realized.mem (h : Realized l x y c s) : c ∈ codes E l.length := by
  rw [mem_codes]
  induction h <;> simp_all

omit [Fintype E] in
lemma Realized.pay (p : I → ℝ) (h : Realized l x y c s) :
    cost p l x y c = ∏ i ∈ s, (2*p i) := by
  induction h with
  | nil => simp [cost]
  | fixed ok wt' _ ih => simp [cost,wt,ok,wt',ih]
  | trial ok wt' fresh _ ih => simp [cost,wt,ok,wt',ih,prod_insert fresh]

theorem expansion [Fintype V] (p : I → ℝ) (pn : ∀ i, 0 ≤ p i)
    (l : List (Action V I E)) (x y : V) :
    ∑ c ∈ codes E l.length, cost p l x y c =
      (Kernel.chain (l.map (matrix p pn))).w x y := by
  induction l generalizing x with
  | nil => simp [codes,cost,Kernel.chain,Kernel.identity]
  | cons A l ih =>
    rw [List.length_cons,codes,sum_image cons_inj.injOn,sum_product]
    simp only [cost,← Finset.mul_sum,ih,List.map_cons,Kernel.chain,Kernel.comp,matrix]
    simp only [Finset.sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp

end Action

end Lovasz.Ten.Returns
end

end PartTenExpansion

/- Lovasz.TenPlan -/
section PartTenPlan

/-! # Bounding a product by a single remaining trial entry in the sequential case -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {V : Type} [Fintype V]

/-- For each remaining trial matrix, D² bounds both marginal sums,
e bounds individual entries, and ρ is an operator norm bound. -/
structure Trial (K : Kernel V) (D e ρ : ℝ) : Prop where
  mass : K.Mass (D^2)
  entry : K.Pointwise e
  op : K.Op ρ

/-- Keep track of the product b of the nontrial charges, and the
number t of remaining trials after the distinguished trial is removed. -/
inductive Plan (D e ρ : ℝ) : List (Kernel V) → ℝ → ℕ → Prop
  | nil : Plan D e ρ [] 1 0
  | fixed {K : Kernel V} {a b : ℝ} {t : ℕ} {l : List (Kernel V)} :
      K.Mass a → 0 ≤ a → Plan D e ρ l b t → Plan D e ρ (K::l) (a*b) t
  | trial {K : Kernel V} {b : ℝ} {t : ℕ} {l : List (Kernel V)} :
      Trial K D e ρ → Plan D e ρ l b t → Plan D e ρ (K::l) b (t+1)

variable {D e ρ a b t : ℝ} {K L : Kernel V}

namespace Kernel

lemma first (ka : K.Pointwise a) (lb : L.Mass b) (an : 0 ≤ a) :
    (K.comp L).Pointwise (a*b) := by
  intro x y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lb.2 y) an)
  rw [Finset.mul_sum]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ka x z) (L.nn _ _)

lemma last (ka : K.Mass a) (lb : L.Pointwise b) (bn : 0 ≤ b) :
    (K.comp L).Pointwise (a*b) := by
  intro x y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ka.1 x) bn)
  rw [Finset.sum_mul]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (lb z y) (K.nn _ _)

end Kernel

namespace Plan
open Kernel
variable {l : List (Kernel V)} {n : ℕ}

lemma nonneg (p : Plan D e ρ l b n) : 0 ≤ b := by
  induction p with
  | nil => exact zero_le_one
  | fixed _ pos _ ih => exact mul_nonneg pos ih
  | trial _ _ ih => exact ih

lemma mass (p : Plan D e ρ l b n) : (chain l).Mass (b*(D^2)^n) := by
  induction p with
  | nil => simpa [chain] using (mass_one V)
  | fixed m pos q ih =>
    rw [chain,mul_assoc]
    exact m.comp ih pos (mul_nonneg q.nonneg (by positivity))
  | trial t q ih =>
    rw [chain,pow_succ',mul_left_comm]
    exact t.mass.comp ih (sq_nonneg _) (mul_nonneg q.nonneg (by positivity))

theorem loose (p : Plan D e ρ l b n) (en : 0 ≤ e) (one : 1 ≤ n) :
    (chain l).Pointwise (e*(b*(D^2)^(n-1))) := by
  induction p with
  | nil => omega
  | fixed m an p ih =>
    rw [chain,mul_assoc _ _ ((D^2)^_),mul_left_comm]
    exact Kernel.last m (ih one) (mul_nonneg en (mul_nonneg p.nonneg (by positivity)))
  | trial t p _ =>
    rw [chain,Nat.add_sub_cancel]
    exact Kernel.first t.entry p.mass en

end Plan

end Lovasz.Ten.Returns
end

end PartTenPlan

/- Lovasz.TenRecord -/
section PartTenRecord

/-! # Accounting for turns, fixed stretches, insertion passages and the closing jump -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {V : Type} [Fintype V]

open Kernel

/-- The counters are the number of remaining trial steps, the number
of fixed or insertion steps, the number of possible insertion passages,
and the number of closing jumps. Fixed matching stretches are compressed. -/
inductive Record (D e ρ C J : ℝ) : List (Kernel V) → ℕ → ℕ → ℕ → ℕ → Prop
  | nil : Record D e ρ C J [] 0 0 0 0
  | fixed {K : Kernel V} {l : List (Kernel V)} {t u v w : ℕ} :
      K.Mass C → Record D e ρ C J l t u v w → Record D e ρ C J (K::l) t (u+1) v w
  | slot {K : Kernel V} {l : List (Kernel V)} {t u v w : ℕ} :
      K.Mass (C*D^2) → Record D e ρ C J l t u v w → Record D e ρ C J (K::l) t (u+1) (v+1) w
  | close {K : Kernel V} {l : List (Kernel V)} {t u v w : ℕ} :
      K.Mass J → Record D e ρ C J l t u v w → Record D e ρ C J (K::l) t u v (w+1)
  | trial {K : Kernel V} {l : List (Kernel V)} {t u v w : ℕ} :
      Trial K D e ρ → Record D e ρ C J l t u v w → Record D e ρ C J (K::l) (t+1) u v w

variable {D e ρ C J : ℝ} {l : List (Kernel V)} {t u v w : ℕ}

theorem Record.plan (r : Record D e ρ C J l t u v w) (cn : 0 ≤ C) (jn : 0 ≤ J) :
    Plan D e ρ l (C^u * D^(2*v) * J^w) t := by
  induction r with
  | nil => simpa using (Plan.nil (V := V) (D := D) (e := e) (ρ := ρ))
  | @fixed K l t u v w m _ ih =>
    rw [pow_succ' C u,mul_assoc _ _ (D^_),mul_assoc]
    exact Plan.fixed m cn ih
  | @slot K l t u v w m _ ih =>
    rw [show C^(u+1) * D^(2*(v+1)) * J^w = C*D^2 * (C^u * D^(2*v) * J^w) by
      rw [pow_succ C u,Nat.mul_succ,pow_add]; ring]
    exact Plan.fixed m (by positivity) ih
  | @close K l t u v w m _ ih =>
    rw [pow_succ' J w,mul_left_comm]
    exact Plan.fixed m jn ih
  | trial q _ ih => exact Plan.trial q ih

end Lovasz.Ten.Returns
end

end PartTenRecord

/- Lovasz.TenColumn -/
section PartTenColumn

/-! # The final trial column gains its Euclidean bound, all earlier trials gain the norm factor -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {V : Type} [Fintype V]
variable {D e ρ a b t : ℝ} {K L : Kernel V}

namespace Plan
open Kernel
variable {l : List (Kernel V)} {n : ℕ}


lemma col_step (op : K.Op a) (cap : ∀ y, (∑ x, (L.w x y)^2) ≤ b^2) (y : V) :
    (∑ x, ((K.comp L).w x y)^2) ≤ (a*b)^2 := by
  rw [mul_pow]
  exact (op (fun z => L.w z y)).trans (mul_le_mul_of_nonneg_left (cap y) (sq_nonneg _))

lemma col_bound (z : Trial K D e ρ) (en : 0 ≤ e) (small : D^2*e ≤ t^2) (y : V) :
    (∑ x, (K.w x y)^2) ≤ t^2 :=
  (Kernel.size _ (fun x => K.nn x y) (z.mass.2 y) (fun x => z.entry x y) en).trans small

theorem columns (p : Plan D e ρ l b n) (en : 0 ≤ e) (small : D^2*e ≤ t^2)
    (one : 1 ≤ n) (y : V) :
    (∑ x, ((chain l).w x y)^2) ≤ (b * (t*ρ^(n-1)))^2 := by
  induction p generalizing y with
  | nil => omega
  | fixed m an p ih =>
    rw [chain,mul_assoc]
    exact col_step (m.op an) (fun y => ih one y) y
  | @trial K b n l q p ih =>
    cases n with
    | zero =>
      have z : (chain l).Mass b := by simpa using p.mass
      rw [chain,Nat.add_sub_cancel,pow_zero,mul_one]
      exact mix_col z p.nonneg (col_bound q en small) y
    | succ n =>
      rw [chain,Nat.add_sub_cancel,pow_succ' ρ n,mul_left_comm t,mul_left_comm b ρ]
      exact col_step q.op (ih (by omega)) y

end Plan

end Lovasz.Ten.Returns
end

end PartTenColumn

/- Lovasz.TenEnds -/
section PartTenEnds

/-! # Combining the first and last Euclidean bounds in the simultaneous case -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {V : Type} [Fintype V]
variable {D e ρ a b t : ℝ} {K L : Kernel V}

namespace Plan
open Kernel
variable {l : List (Kernel V)} {n : ℕ}


lemma ends (a : Trial K D e ρ) (p : Plan D e ρ l b n)
    (en : 0 ≤ e) (small : D^2*e ≤ t^2) (rn : 0 ≤ ρ) (one : 1 ≤ n) :
    (K.comp (chain l)).Pointwise (b*t^2*ρ^(n-1)) := by
  intro x y
  have row := (Kernel.size _ (K.nn x) (a.mass.1 x) (a.entry x) en).trans small
  have col := p.columns en small one y
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg p.nonneg (sq_nonneg _)) (by positivity))
  have cs := sum_mul_sq_le_sq_mul_sq univ (K.w x) (fun z => (chain l).w z y)
  refine (cs.trans (mul_le_mul row col (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))).trans ?_
  exact le_of_eq (by ring)

theorem tight (p : Plan D e ρ l b n) (en : 0 ≤ e) (small : D^2*e ≤ t^2)
    (rn : 0 ≤ ρ) (many : 2 ≤ n) :
    (chain l).Pointwise (b*t^2*ρ^(n-2)) := by
  induction p with
  | nil => omega
  | fixed m an p ih =>
    rw [chain,mul_assoc _ _ (t^2),mul_assoc]
    exact Kernel.last m (ih many) (mul_nonneg (mul_nonneg p.nonneg (sq_nonneg _)) (by positivity))
  | @trial K b n l q p _ =>
    rw [chain,show n+1-2 = n-1 by omega]
    exact ends q p en small rn (by omega)

end Plan

end Lovasz.Ten.Returns
end

end PartTenEnds

/- Lovasz.TenDecay -/
section PartTenDecay

/-! # Verifying the row and column scale and the powers in both matrix regimes -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {d D : ℝ}

lemma scale2 (dp : 0 < d) :
    (d^(-6/25:ℝ))^2 = d^(-12/25:ℝ) := by
  rw [← Real.rpow_mul_natCast dp.le]
  norm_num

lemma edge_scale (dp : 0 < d) (big : 1 ≤ D)
    (small : 113*log D ≤ (2/25)*log d) :
    D^2 * d^(-49/100:ℝ) ≤ (d^(-6/25:ℝ))^2 := by
  have pos : 0 < D := by linarith
  rw [scale2 dp]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow dp,Real.log_rpow dp]
  push_cast
  linarith only [small,Real.log_nonneg big]

lemma norm_power (pos : 0 < D) {f : ℕ} (many : 3 ≤ f) :
    (D^(-32:ℝ))^(f-1-2) = D^(-32*((f:ℝ)-3)) := by
  rw [← Real.rpow_mul_natCast pos.le,Nat.sub_sub,Nat.cast_sub (by omega)]
  norm_num

lemma one_power (big : 1 ≤ D) : (1:ℝ) ≤ D^(-32*((2:ℝ)-3)) :=
  Real.one_le_rpow big (by norm_num)

end Lovasz.Ten.Returns
end

end PartTenDecay

/- Lovasz.TenProduct -/
section PartTenProduct

/-! # Actual product entries in both chain regimes, including a sole remaining trial -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {V : Type} [Fintype V]

open Kernel
variable {d D b ρ C : ℝ} {l : List (Kernel V)} {r f : ℕ}

theorem sequential (p : Plan D (d^(-49/100:ℝ)) ρ l b (f-1))
    (two : 2 ≤ f) (dp : 0 < d) (big : 4 ≤ D) (a : ℝ)
    (small : (a+11)*((r:ℝ)+f)*log D ≤ (9/100)*log d)
    (room : b*(D^2)^(f-1-1) ≤ D^(a*((r:ℝ)+f))*d^(2/5:ℝ)*(1+(r:ℝ)^2)) :
    (chain l).Pointwise (1/D^(10*(r+f))) := by
  intro x y
  refine (p.loose (by positivity) (by omega) x y).trans ?_
  refine (mul_le_mul_of_nonneg_left room (by positivity : 0 ≤ d^(-49/100:ℝ))).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact Nine.Returns.sequential r f dp big a small

theorem simultaneous (p : Plan D (d^(-49/100:ℝ)) (D^(-32:ℝ)) l b (f-1))
    (two : 2 ≤ f) (dp : 0 < d) (big : 1 ≤ D) (small : 113*log D ≤ (2/25)*log d) :
    (chain l).Pointwise (b*d^(-12/25:ℝ)*D^(-32*((f:ℝ)-3))) := by
  have pos : 0 < D := by linarith
  have cap := edge_scale dp big small
  have bn := p.nonneg
  by_cases many : 3 ≤ f
  · have le := p.tight (by positivity) cap (by positivity) (by omega)
    rw [scale2 dp,norm_power pos many] at le
    exact le
  have eq : f = 2 := by omega
  subst f
  have entry : d^(-49/100:ℝ) ≤ d^(-12/25:ℝ) := by
    rw [← scale2 dp]
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ d^(-49/100:ℝ))
      (one_le_pow₀ big (n:=2))).trans cap
  intro x y
  refine (p.loose (by positivity) (by decide) x y).trans ?_
  rw [show 2-1-1 = (0:ℕ) by decide,pow_zero,mul_one,mul_comm _ b,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left entry bn).trans
    (le_mul_of_one_le_right (by positivity) (one_power big))

theorem together (p : Plan D (d^(-49/100:ℝ)) (D^(-32:ℝ)) l b (f-1))
    (two : 2 ≤ f) (many : r ≤ f+1) (dp : 0 < d) (big : 1 ≤ D)
    (cn : 0 ≤ C) (large : 4*C ≤ D) (small : 113*log D ≤ (2/25)*log d)
    (room : b ≤ C^(r+f)*D^(2*r)*d^(2/5:ℝ)*(1+(r:ℝ)^2)) :
    (chain l).Pointwise (1/D^(10*(r+f))) := by
  have pos : 0 < D := by linarith
  intro x y
  refine (simultaneous p two dp big small x y).trans ?_
  refine le_trans ?_ (Nine.Returns.together r f many dp big cn large small)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right room (by positivity)) (by positivity)

end Lovasz.Ten.Returns
end

end PartTenProduct

/- Lovasz.TenBlocks -/
section PartTenBlocks

/-! # The norm of disjoint trial blocks is bounded without summing the number of layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {V : Type} [Fintype V]

namespace Kernel
variable {I : Type} [Fintype I] {K : Kernel V} {r b : ℝ}

/-- Each source and each target lies in one block. A dummy block with
zero entries is allowed for vertices in no layer. -/
structure Blocks (K : Kernel V) (I : Type) (r b : ℝ) where
  row : V → I
  col : V → I
  packet : I → Kernel V
  off : ∀ x y, row x ≠ col y → K.w x y = 0
  compare : ∀ x y, K.w x y ≤ r * (packet (row x)).w x y
  bound : ∀ i, (packet i).Op b

namespace Blocks
variable (P : K.Blocks I r b)

def part (f : V → ℝ) (i : I) (x : V) := if P.col x = i then |f x| else 0

omit [Fintype I] in
lemma row_bound (f : V → ℝ) (x : V) :
    |K.right f x| ≤ r * (P.packet (P.row x)).right (P.part f (P.row x)) x := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [right,Finset.mul_sum]
  apply sum_le_sum
  intro y _
  rw [abs_mul,abs_of_nonneg (K.nn _ _),part,← mul_assoc]
  split
  · exact mul_le_mul_of_nonneg_right (P.compare x y) (abs_nonneg _)
  · next h => rw [P.off _ _ (Ne.symm h),zero_mul,mul_zero]

lemma part_total (f : V → ℝ) : (∑ i, ∑ x, (P.part f i x)^2) = ∑ x, (f x)^2 := by
  rw [sum_comm]
  simp [part,ite_pow]

include P in
theorem op : K.Op (r*b) := by
  intro f
  have one (i) : (∑ x ∈ univ.filter (fun x => P.row x = i), (K.right f x)^2) ≤
      r^2 * (b^2 * ∑ y, (P.part f i y)^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.bound i (P.part f i)) (sq_nonneg _))
    rw [Finset.mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.filter (fun x => P.row x = i)))
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine sum_le_sum fun x hx => ?_
    have v := pow_le_pow_left₀ (abs_nonneg _) (P.row_bound f x) 2
    rw [sq_abs,(mem_filter.mp hx).2,mul_pow] at v
    exact v
  have e := sum_le_sum (s := univ) (fun i _ => one i)
  rw [sum_fiberwise_of_maps_to (fun x _ => mem_univ (P.row x)),
    ← Finset.mul_sum,← Finset.mul_sum,P.part_total,← mul_assoc,← mul_pow] at e
  exact e

end Blocks
end Kernel

end Lovasz.Ten.Returns
end

end PartTenBlocks

/- Lovasz.TenPacket -/
section PartTenPacket

/-! # Passing from packet property (d) to the norm required for a trial step -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {V : Type} [Fintype V]

open Kernel
variable {d D : ℝ} {K : Kernel V}

/-- The restriction in packet property (d) incurs one factor 4D even
when there are many pairwise disjoint source and target classes. -/
lemma packet_cost (big : 2 ≤ D) : (4*D) * D^(-45:ℝ) ≤ D^(-32:ℝ) := by
  have pos : 0 < D := by linarith
  have a : (4:ℝ) ≤ D^2 := by nlinarith
  calc
    _ ≤ D^2 * D * D^(-45:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a pos.le) (by positivity)
    _ = D^(-42:ℝ) := by
      have eq : D ^ (3:ℝ) = D^3 := by norm_num
      rw [← pow_succ,← eq,← Real.rpow_add pos]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

theorem trial_all {I : Type} [Fintype I] (big : 2 ≤ D)
    (mass : K.Mass (D^2)) (cap : K.Pointwise (d^(-49/100:ℝ)))
    (packet : K.Blocks I (4*D) (D^(-45:ℝ))) :
    Trial K D (d^(-49/100:ℝ)) (D^(-32:ℝ)) := by
  refine ⟨mass,cap,?_⟩
  intro f
  have dp : 0 ≤ D := by linarith
  exact (packet.op f).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (packet_cost big) 2)
      (sum_nonneg fun _ _ => sq_nonneg _))

theorem trial_one (mass : K.Mass (D^2)) (cap : K.Pointwise (d^(-49/100:ℝ))) :
    Trial K D (d^(-49/100:ℝ)) (D^2) := ⟨mass,cap,mass.op (sq_nonneg _)⟩

end Lovasz.Ten.Returns
end

end PartTenPacket

/- Lovasz.TenBounds -/
section PartTenBounds

/-! # From the number and kind of steps to a uniform entry bound -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

variable {V : Type} [Fintype V]
open Kernel
variable {d D C : ℝ} {l : List (Kernel V)} {u v r f m n : ℕ}

def jump (d : ℝ) (r : ℕ) := d^(2/5:ℝ)*(1+(r:ℝ)^2)
lemma jump_nn (dp : 0 < d) (r : ℕ) : 0 ≤ jump d r := by unfold jump; positivity

lemma allowance (big : 4 ≤ D) (cn : 1 ≤ C)
    (steps : u ≤ m*n) (slots : v ≤ r) :
    C^u * D^(2*v) ≤ (C^m)^n * D^(2*r) := by
  have d1 : 1 ≤ D := by linarith
  have c0 : 0 ≤ C := by linarith
  rw [← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ cn steps)
    (pow_le_pow_right₀ d1 (by omega)) (by positivity) (by positivity)

lemma loose_room (dp : 0 < d) (big : 4 ≤ D) (cn : 1 ≤ C) (large : 4*C^m ≤ D)
    (steps : u ≤ m*(r+f)) (slots : v ≤ r) :
    C^u * D^(2*v) * jump d r * (D^2)^(f-1-1) ≤
      D^((3:ℝ)*((r:ℝ)+f))*d^(2/5:ℝ)*(1+(r:ℝ)^2) := by
  have d1 : 1 ≤ D := by linarith
  have c0 : 0 ≤ C := by linarith
  have cm : C^m ≤ D := by linarith [show 0 ≤ C^m by positivity]
  have lc : C^u * D^(2*v) ≤ D^(r+f) * D^(2*r) :=
    (allowance big cn steps slots).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) cm _) (by positivity))
  have cv : (3:ℝ)*((r:ℝ)+f) = ((3*(r+f):ℕ):ℝ) := by push_cast; ring
  rw [cv,Real.rpow_natCast,mul_assoc (D^_),mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (jump_nn dp r)
  refine (mul_le_mul_of_nonneg_right lc (by positivity : 0 ≤ (D^2)^(f-1-1))).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ d1 (by omega)

/-- Finite constants replacing the order bounds in the two regimes. -/
inductive Certified (D : ℝ) : ℕ → List (Kernel V) → Prop
  | one {d C : ℝ} {m u v f r : ℕ} {l : List (Kernel V)} :
      0 < d → 4 ≤ D → 1 ≤ C → 4*C^m ≤ D → 2 ≤ f → u ≤ m*(r+f) → v ≤ r →
      14*((r:ℝ)+f)*log D ≤ (9/100)*log d →
      Record D (d^(-49/100:ℝ)) (D^2) C (jump d r) l (f-1) u v 1 →
      Certified D (r+f) l
  | all {d C : ℝ} {m u v f r : ℕ} {l : List (Kernel V)} :
      0 < d → 4 ≤ D → 1 ≤ C → 4*C^m ≤ D → 2 ≤ f → u ≤ m*(r+f) → v ≤ r →
      r ≤ f+1 → 113*log D ≤ (2/25)*log d →
      Record D (d^(-49/100:ℝ)) (D^(-32:ℝ)) C (jump d r) l (f-1) u v 1 →
      Certified D (r+f) l

theorem Certified.bound (h : Certified D n l) : (chain l).Pointwise (1/D^(10*n)) := by
  cases h with
  | @one d C m u v f r l dp big cn large two steps slots small recd =>
    have p := recd.plan (by linarith) (jump_nn dp r)
    rw [pow_one] at p
    exact sequential p two dp big 3 (by norm_num; exact small)
      (loose_room dp big cn large steps slots)
  | @all d C m u v f r l dp big cn large two steps slots many small recd =>
    have p := recd.plan (by linarith) (jump_nn dp r)
    rw [pow_one] at p
    refine together p two many dp (by linarith) (pow_nonneg (by linarith) _)
      large small ?_
    rw [mul_assoc (_ * D^_) (d^_)]
    exact mul_le_mul_of_nonneg_right (allowance big cn steps slots) (jump_nn dp r)

end Lovasz.Ten.Returns
end

end PartTenBounds

/- Lovasz.NineAvoid -/
section PartNineAvoid

/-! # The finite interface lemma with the draft's weighted exclusions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Selection Lovasz.Simplified Lovasz.Sample Lovasz.Eight.Pattern Lovasz.Orientation
namespace Interface

variable {I V U : Type} [Fintype I] [Fintype V] [Fintype U] {η : I → ℝ}
  {P : Pairs I V} {Λ e c A B k M : ℝ} {D : Orientation U I} {σ : U → ℝ}

lemma affordable (lp : 8 ≤ Λ) (room : A+1 ≤ B) {x : ℝ} (low : Λ^(-A) ≤ x) :
    2*Λ^(-B) ≤ x/4 := by
  have large : 1 ≤ Λ := by linarith
  have pos : 0 < Λ := by linarith
  have e : Λ * Λ^(-B) ≤ x := by
    calc
      _ = Λ^(1 + -B) := by rw [Real.rpow_add pos,Real.rpow_one]
      _ ≤ x := by
        exact (Real.rpow_le_rpow_of_exponent_le large (by linarith)).trans low
  linarith only [e,mul_le_mul_of_nonneg_right lp (show 0 ≤ Λ^(-B) by positivity)]

theorem choose {J : Type*} [Fintype J]
    (r : Rates Λ (√(log Λ/k)) c A B) (lp : 8 ≤ Λ) (room : A+1 ≤ B)
    (ext : Extends P D M) (smooth : Cost.Smooth P) (low : ∀ i, Λ^(-A) ≤ P.μ i)
    (big : 2 ≤ k) (cap : ∀ i, k*P.μ i ≤ 1) (sh : D.Shores σ)
    (one : ∀ v, D.mass P.μ v = 1) (mn : 0 ≤ M)
    (small : 4*tolerance c (√(log Λ/k)) M < 1)
    (bad : J → (I → Bool) → Prop) (uses : J → Finset I)
    (dep : ∀ j, Depends (uses j) (bad j)) (ne : ∀ j, (uses j).Nonempty)
    (avoid : ∀ i, (∑ j, if i ∈ uses j then
      (2:ℝ)^(uses j).card * prob (draw P.μ k) (bad j) else 0) ≤ P.μ i/4) :
    ∃ x, 0 < joint (draw P.μ k) x ∧ (∀ j, ¬ bad j x) ∧
      Rounded D P.μ k (tolerance c (√(log Λ/k)) M) x := by
  have kp : 0 < k := by linarith
  have valid : Draw.Valid (fun i => k*P.μ i) := fun i => ⟨mul_nonneg kp.le (P.nn i),cap i⟩
  have half (i) : P.μ i ≤ 1/2 := by
    linarith only [cap i,mul_le_mul_of_nonneg_right big (P.nn i)]
  obtain ⟨E,ft,U,F,reads,nz,pay,get⟩ := guarantee r ext smooth low big cap sh one mn small
    (η := fun i => P.μ i/2) (fun i => div_nonneg (P.nn i) (by norm_num))
    (fun i => by linarith) (trial_scale (zero_lt_one.trans_le r.big) kp)
  obtain ⟨x,pos,ok,all⟩ := joint_avoid (draw P.μ k) (Draw.law valid) bad uses F U dep reads
    ne nz P.μ half avoid (fun i => (pay i).trans (affordable lp room (low i)))
  exact ⟨x,pos,ok,get x all⟩

end Interface

end Lovasz.Nine
end

end PartNineAvoid

/- Lovasz.NineBudget -/
section PartNineBudget

/-! # Summing weighted return events and recovering the interface budget -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine.Returns

variable {D C X z : ℝ}

lemma ratio (big : 2 ≤ D) (nn : 0 ≤ C) (small : C ≤ D) :
    0 ≤ C/D^10 ∧ C/D^10 ≤ 1/2 ∧ 16*D*(C/D^10) ≤ 1 := by
  have pos : 0 < D := by linarith
  have fourth : 16 ≤ D^4 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) big 4)
  have a : 16*D*(C/D^10) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    calc
      _ ≤ D^4*D*D := mul_le_mul (mul_le_mul_of_nonneg_right fourth pos.le) small nn (by positivity)
      _ = D^6 := by ring
      _ ≤ D^10 := pow_le_pow_right₀ (by linarith) (by decide)
  have b : 0 ≤ C/D^10 := by positivity
  exact ⟨b,by linarith only [a,b,mul_le_mul_of_nonneg_right big b],a⟩

lemma geometric (nn : 0 ≤ z) (small : z ≤ 1/2) (n : ℕ) :
    (∑ j ∈ range n, z^(j+1)) ≤ 2*z - 2*z^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ z (n+1)]
    linarith only [ih,mul_le_mul_of_nonneg_left small (pow_nonneg nn (n+1))]

/-- The class indexed by j has n = r+f = j+1. The multiplicity C^n
includes possible directions and the location of the distinguished trial. -/
theorem per_trial {J : Type*} (F : Finset J) (index : J → ℕ) (cost : J → ℝ)
    (big : 2 ≤ D) (nn : 0 ≤ C) (small : C ≤ D) (xn : 0 ≤ X)
    (entry : ∀ j, (∑ b ∈ F.filter (fun b => index b = j), cost b) ≤
      2*(D*X)*C^(j+1)/D^(10*(j+1))) :
    ∑ b ∈ F, cost b ≤ X/4 := by
  let n := F.sup index + 1
  have mem (b) (h : b ∈ F) : index b ∈ range n :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := index) h))
  obtain ⟨zp,zs,zl⟩ := ratio big nn small
  have dp : 0 < D := by linarith
  rw [← sum_fiberwise_of_maps_to (g := index) (s := F) (t := range n) mem cost]
  refine le_trans (sum_le_sum (fun j _ => entry j)) ?_
  simp_rw [pow_mul D 10,mul_div_assoc,← div_pow]
  rw [← Finset.mul_sum]
  have bound := (geometric zp zs n).trans (sub_le_self _ (by positivity))
  refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 2*(D*X))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left zl xn]

end Lovasz.Nine.Returns
end

end PartNineBudget

/- Lovasz.NineClasses -/
section PartNineClasses

/-! # The conditioned choice step once weighted returns are bounded in each size class -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Selection Lovasz.Simplified Lovasz.Sample Lovasz.Eight.Pattern Lovasz.Orientation
namespace Interface

variable {I V U : Type} [Fintype I] [Fintype V] [Fintype U] {η : I → ℝ}
  {P : Pairs I V} {Λ e c A B k M : ℝ} {D : Orientation U I} {σ : U → ℝ}

/-- The supplied estimate ranges over events involving a fixed trial and
a fixed size n = j+1. The returned outcome avoids all sizes at once. -/
theorem choose_of_classes {J : Type*} [Fintype J]
    (r : Rates Λ (√(log Λ/k)) c A B) (lp : 8 ≤ Λ) (room : A+1 ≤ B)
    (ext : Extends P D M) (smooth : Cost.Smooth P) (low : ∀ i, Λ^(-A) ≤ P.μ i)
    (big : 2 ≤ k) (cap : ∀ i, k*P.μ i ≤ 1) (sh : D.Shores σ)
    (one : ∀ v, D.mass P.μ v = 1) (mn : 0 ≤ M)
    (small : 4*tolerance c (√(log Λ/k)) M < 1)
    (bad : J → (I → Bool) → Prop) (uses : J → Finset I)
    (dep : ∀ j, Depends (uses j) (bad j)) (ne : ∀ j, (uses j).Nonempty)
    (size : J → ℕ) {C : ℝ} (cn : 0 ≤ C) (cs : C ≤ k)
    (entry : ∀ i j, (∑ b ∈ (univ.filter (fun b => i ∈ uses b)).filter
      (fun b => size b = j), (2:ℝ)^(uses b).card * prob (draw P.μ k) (bad b))
      ≤ 2*(k*P.μ i)*C^(j+1)/k^(10*(j+1))) :
    ∃ x, 0 < joint (draw P.μ k) x ∧ (∀ j, ¬ bad j x) ∧
      Rounded D P.μ k (tolerance c (√(log Λ/k)) M) x := by
  refine choose r lp room ext smooth low big cap sh one mn small bad uses dep ne ?_
  intro i
  rw [← sum_filter]
  exact Returns.per_trial _ size _ big cn cs (P.nn i) (entry i)

end Interface

end Lovasz.Nine
end

end PartNineClasses

/- Lovasz.CutRatesSix -/
section PartCutRatesSix

/-! # Explicit constants for selecting cuts on ordinary links -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Six.Cuts

open Real Lovasz.Selection Lovasz.Simplified
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C] {t : ℝ} {n h : ℕ}

def rate (t : ℝ) := 1/t^2

lemma rate_valid (big : 10000 ≤ t) : 0 < rate t ∧ rate t ≤ 1/2 := by
  have tp : 0 < t := by linarith
  unfold rate
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma cost_pair (big : 10000 ≤ t) :
    t * ((rate t)^2 * exp (2*(rate t/4)*2)) ≤ rate t/8 := by
  obtain ⟨rp,small⟩ := rate_valid big
  have half := Short.height_one (le_refl (1:ℝ))
  unfold Short.height at half
  rw [mul_one] at half
  have e := (Real.exp_le_exp.mpr (by linarith : 2*(rate t/4)*2 ≤ log 2)).trans_eq
    (Real.exp_log (by norm_num))
  have tp : 0 < t := by linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (sq_nonneg _)) tp.le).trans ?_
  unfold rate
  field_simp
  linarith

lemma miss (big : 10000 ≤ t) (many : t^4 ≤ (n:ℝ)) :
    (1-rate t)^n * exp (2*(rate t/4)*n) ≤ exp (-(t^2)/2) := by
  obtain ⟨rp,small⟩ := rate_valid big
  have pos : 0 < t := by linarith
  have le : 1 - rate t ≤ exp (-rate t) := by linarith only [Real.add_one_le_exp (-rate t)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) le n) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have eq : t^4 * rate t = t^2 := by unfold rate; field_simp
  linarith only [mul_le_mul_of_nonneg_right many rp.le,eq]

lemma cost_lists (big : 10000 ≤ t) : t^12 * exp (-(t^2)/2) ≤ rate t/8 := by
  have tp : 0 < t := by linarith
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have le := Real.pow_div_factorial_le_exp (t^2/2) (by positivity) 8
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by unfold rate; positivity))
  unfold rate
  norm_num [Nat.factorial]
  field_simp
  nlinarith

def base (h : ℕ) : ℝ := 2^(h/10)

lemma cut_sizes (hh : 140 ≤ h) : 10000 ≤ base h ∧
    base h ^ 4 ≤ 2^(h/2) ∧ (2:ℝ)^(h+1) ≤ base h ^ 12 := by
  unfold base
  rw [← pow_mul,← pow_mul]
  exact ⟨le_trans (by norm_num : (10000:ℝ) ≤ 2^14) (pow_le_pow_right₀ (by norm_num) (by omega)),
    pow_le_pow_right₀ (by norm_num) (by omega),pow_le_pow_right₀ (by norm_num) (by omega)⟩

end Lovasz.Six.Cuts
end

end PartCutRatesSix

/- Lovasz.CutMark -/
section PartCutMark

/-! # Avoiding empty lists and marked conflicting pairs -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Six.Cuts

open Real Lovasz.Selection Lovasz.Simplified
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C] {t : ℝ} {n h : ℕ}

def coin (t : ℝ) (_ : I) (b : Bool) := if b then rate t else 1-rate t

omit [Fintype I] in
lemma coin_law (big : 10000 ≤ t) (i : I) : coin t i ∈ laws Bool := by
  obtain ⟨a,b⟩ := rate_valid big
  constructor
  · rintro (_|_) <;> simp only [coin,Bool.false_eq_true,ite_false,ite_true] <;> linarith
  · simp [coin]

def allSet (S : Finset I) (b : Bool) (x : I → Bool) := ∀ i ∈ S, x i = b

omit [Fintype I] in
lemma reads (S : Finset I) (b : Bool) : Depends S (allSet S b) := by
  intro x y eq
  exact ⟨fun h i hi => (eq i hi).symm.trans (h i hi),fun h i hi => (eq i hi).trans (h i hi)⟩

lemma chance (S : Finset I) (b : Bool) :
    prob (coin t) (allSet S b) = (if b then rate t else 1-rate t)^S.card := by
  let v (i : I) (a : Bool) : ℝ := if i ∈ S ∧ a ≠ b then 0 else 1
  have split (x : I → Bool) : (if allSet S b x then joint (coin t) x else 0) =
      ∏ i, coin t i (x i) * v i (x i) := by
    rw [prod_mul_distrib]
    by_cases h : allSet S b x
    · have keep (i : I) : v i (x i) = 1 := ite_eq_right (fun e => e.2 (h i e.1))
      simp [h,keep,joint]
    rw [ite_eq_right h]
    unfold allSet at h
    push Not at h
    obtain ⟨i,hi,ne⟩ := h
    rw [prod_eq_zero (f := fun j => v j (x j)) (mem_univ i)
      (by simp [v,hi,ne] : v i (x i) = 0),mul_zero]
  have each (i : I) : ∑ a, coin t i a * v i a =
      if i ∈ S then (if b then rate t else 1-rate t) else 1 := by
    by_cases h : i ∈ S <;> cases b <;> simp [v,h,coin]
  unfold prob
  simp_rw [split]
  rw [← Fintype.prod_sum (fun i b => coin t i b * v i b)]
  simp only [each]
  rw [← prod_filter]
  simp

def freq (s : B → Finset I) (i : I) := (univ.filter fun b => i ∈ s b).card

omit [Fintype I] in
lemma sum_cap (s : B → Finset I) (i : I) (w : B → ℝ) {c : ℝ} (up : ∀ b, w b ≤ c) :
    (∑ b, if i ∈ s b then w b else 0) ≤ (freq s i:ℝ) * c := by
  rw [← sum_filter,freq,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun b _ => up b

theorem mark (big : 10000 ≤ t) (s : B → Finset I) (pairs : C → Finset I)
    (large : ∀ b, t^4 ≤ ((s b).card:ℝ)) (two : ∀ c, (pairs c).card = 2)
    (bnd : ∀ i, (freq s i : ℝ) ≤ t^12) (few : ∀ i, (freq pairs i : ℝ) ≤ t) :
    ∃ M : Set I, (∀ b, ∃ i ∈ s b, i ∈ M) ∧ ∀ c, ¬(pairs c : Set I) ⊆ M := by
  have tp : 0 < t := by linarith
  have trial := coin_law (I := I) big
  let cost (S : Finset I) (b : Bool) :=
    prob (coin t) (allSet S b) * exp (2*(rate t/4)*S.card)
  have main (i : I) : (∑ b, if i ∈ s b then cost (s b) false else 0) ≤ rate t/8 := by
    have lim (b) : cost (s b) false ≤ exp (-(t^2)/2) := by
      simpa only [cost,chance,Bool.false_eq_true,ite_false] using miss big (large b)
    exact (sum_cap s i _ lim).trans
      ((mul_le_mul_of_nonneg_right (bnd i) (exp_pos _).le).trans (cost_lists big))
  have conflict (i : I) :
      (∑ c, if i ∈ pairs c then cost (pairs c) true else 0) ≤ rate t/8 := by
    have lim (c) : cost (pairs c) true ≤ rate t ^ 2 * exp (2*(rate t/4)*2) := by
      simp [cost,chance,two]
    exact (sum_cap pairs i _ lim).trans
      ((mul_le_mul_of_nonneg_right (few i) (by positivity)).trans (cost_pair big))
  have ne (b) : (s b).Nonempty := by
    have pos := lt_of_lt_of_le (by positivity : 0 < t^4) (large b)
    exact card_pos.mp (by exact_mod_cast pos)
  let bad := Sum.elim (fun b => allSet (s b) false) (fun c => allSet (pairs c) true)
  obtain ⟨x,_,ok⟩ := choices (coin t) trial bad (Sum.elim s pairs)
    (by rintro (b|c); exact reads _ _; exact reads _ _)
    (by rintro (b|c); exact ne b; exact card_pos.mp (by rw [Sum.elim_inr,two]; decide))
    (show rate t/4 ≤ 1/2 by linarith [(rate_valid big).2]) (by
      intro i
      rw [Fintype.sum_sum_type]
      exact (add_le_add (main i) (conflict i)).trans (by linarith))
  refine ⟨{i | x i = true},?_,fun c h => ok (.inr c) (fun i hi => h hi)⟩
  intro b
  have miss : ¬ ∀ i ∈ s b, x i = false := ok (.inl b)
  push Not at miss
  obtain ⟨i,hi,v⟩ := miss
  exact ⟨i,hi,by simpa using v⟩

end Lovasz.Six.Cuts
end

end PartCutMark

/- Lovasz.CutBlocks -/
section PartCutBlocks

/-! # Counting conflicts through the two candidate root blocks -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Six.Cuts

open Real Lovasz.Selection Lovasz.Simplified
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C] {t : ℝ} {n h : ℕ}

def links (block : I → Bool → ℕ) (b : ℕ) := univ.filter fun i => ∃ s, block i s = b

def conflict (block : I → Bool → ℕ) (p : I × I) :=
  p.1 ≠ p.2 ∧ ∃ b c, block p.1 b = block p.2 c

abbrev Clash (block : I → Bool → ℕ) := {p : I × I // conflict block p}

def pair (block : I → Bool → ℕ) (p : Clash block) : Finset I := {p.val.1,p.val.2}

omit [Fintype I] in
lemma pair_size (block : I → Bool → ℕ) (p : Clash block) : (pair block p).card = 2 := by
  simp [pair,p.property.1]

lemma pair_freq (block : I → Bool → ℕ) (few : ∀ b, 4*((links block b).card:ℝ) ≤ t)
    (i : I) : (freq (pair block) i:ℝ) ≤ t := by
  let A := links block (block i true)
  let D := links block (block i false)
  let U := A ∪ D
  have near (j : I) (b c : Bool) (h : block i b = block j c) : j ∈ U := by
    cases b
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,c,h.symm⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,c,h.symm⟩)
  let P := univ.filter fun p : Clash block => i ∈ pair block p
  have sub : P.image Subtype.val ⊆
      (U.image fun j => (i,j)) ∪ (U.image fun j => (j,i)) := by
    intro p hp
    obtain ⟨⟨⟨x,y⟩,ne,b,c,h⟩,hx,rfl⟩ := mem_image.mp hp
    have hi : i = x ∨ i = y := by simpa [pair] using (mem_filter.mp hx).2
    rcases hi with rfl|rfl
    · exact mem_union_left _ (mem_image.mpr ⟨y,near y b c h,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨x,near x c b h.symm,rfl⟩)
  have count := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_image_of_injective _ Subtype.val_injective] at count
  have size : P.card ≤ A.card + D.card + (A.card + D.card) :=
    count.trans (Nat.add_le_add (card_union_le A D) (card_union_le A D))
  have cast : (P.card:ℝ) ≤ (A.card:ℝ) + D.card + ((A.card:ℝ) + D.card) := by exact_mod_cast size
  change (P.card:ℝ) ≤ t
  have ha : 4*(A.card:ℝ) ≤ t := few _
  have hd : 4*(D.card:ℝ) ≤ t := few _
  linarith only [cast,ha,hd]

theorem distinct_marks (hh : 140 ≤ h) (lists : B → Finset I) (block : I → Bool → ℕ)
    (opp : ∀ i, block i false ≠ block i true)
    (long : ∀ b, 2^(h/2) ≤ (lists b).card) (times : ∀ i, freq lists i ≤ 2^(h+1))
    (few : ∀ b, 4*((links block b).card:ℝ) ≤ base h) :
    ∃ M : Set I, (∀ b, ∃ i ∈ lists b, i ∈ M) ∧
      Function.Injective (fun p : M × Bool => block p.1.val p.2) := by
  obtain ⟨big,lo,up⟩ := cut_sizes hh
  have lower (b) : (base h)^4 ≤ ((lists b).card:ℝ) := lo.trans (by exact_mod_cast long b)
  have upper (i) : (freq lists i:ℝ) ≤ (base h)^12 :=
    le_trans (by exact_mod_cast times i) up
  obtain ⟨M,hit,no⟩ := mark big lists (pair block) lower (pair_size _) upper (pair_freq block few)
  refine ⟨M,hit,?_⟩
  rintro ⟨⟨i,hi⟩,b⟩ ⟨⟨j,hj⟩,c⟩ e
  change block i b = block j c at e
  by_cases same : i = j
  · subst j
    cases b <;> cases c <;> first | rfl | exact False.elim (opp i e) | exact False.elim (opp i e.symm)
  · apply False.elim
    apply no ⟨(i,j),same,b,c,e⟩
    intro x hx
    have eq : x = i ∨ x = j := by simpa [pair] using hx
    rcases eq with rfl|rfl <;> assumption

end Lovasz.Six.Cuts
end

end PartCutBlocks

/- Lovasz.SevenFlags -/
section PartSevenFlags

/-! # Flagging links and discarding every conflict in the seventh draft -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Seven.Marks

open Real Lovasz.Selection Lovasz.Simplified Lovasz.Six.Cuts Lovasz.Sample
variable {I B C : Type} [Fintype I] [Fintype B] [Fintype C] {p η : ℝ} {H h : ℕ}

def toss (p : ℝ) (_ : I) (b : Bool) := if b then p else 1-p

omit [Fintype I] in
lemma law (pn : 0 ≤ p) (ps : p ≤ 1) (i : I) : toss p i ∈ laws Bool := by
  constructor
  · rintro (_|_) <;> simp [toss] <;> linarith
  · simp [toss]

lemma flag_prob (S : Finset I) (b : Bool) :
    prob (toss p) (allSet S b) = (if b then p else 1-p)^S.card := by
  let v (i : I) (a : Bool) : ℝ := if i ∈ S ∧ a ≠ b then 0 else 1
  have split (x : I → Bool) : (if allSet S b x then joint (toss p) x else 0) =
      ∏ i, toss p i (x i) * v i (x i) := by
    rw [prod_mul_distrib]
    by_cases h : allSet S b x
    · have keep (i : I) : v i (x i) = 1 := ite_eq_right (fun e => e.2 (h i e.1))
      simp [h,keep,joint]
    rw [ite_eq_right h]
    unfold allSet at h
    push Not at h
    obtain ⟨i,hi,ne⟩ := h
    rw [prod_eq_zero (f := fun j => v j (x j)) (mem_univ i)
      (by simp [v,hi,ne] : v i (x i) = 0),mul_zero]
  have each (i : I) : ∑ a, toss p i a * v i a =
      if i ∈ S then (if b then p else 1-p) else 1 := by
    by_cases h : i ∈ S <;> cases b <;> simp [v,h,toss]
  unfold prob
  simp_rw [split]
  rw [← Fintype.prod_sum (fun i b => toss p i b * v i b)]
  simp only [each]
  rw [← prod_filter]
  simp

variable (block : I → Bool → ℕ)

def near (i : I) := links block (block i false) ∪ links block (block i true)

lemma mem (i j : I) : j ∈ near block i ↔ ∃ b c, block i b = block j c := by
  rw [near,mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨s,e⟩ := (mem_filter.mp h).2
      exact ⟨false,s,e.symm⟩
    · obtain ⟨s,e⟩ := (mem_filter.mp h).2
      exact ⟨true,s,e.symm⟩
  · rintro ⟨(_|_),s,e⟩
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,s,e.symm⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,s,e.symm⟩)

lemma self (i : I) : i ∈ near block i := (mem block i i).mpr ⟨true,true,rfl⟩

lemma reverse {i j : I} (h : j ∈ near block i) : i ∈ near block j := by
  obtain ⟨b,c,e⟩ := (mem block i j).mp h
  exact (mem block j i).mpr ⟨c,b,e.symm⟩

def kept (i : I) (x : I → Bool) : Prop :=
  allSet {i} true x ∧ allSet ((near block i).erase i) false x

lemma depends (i : I) : Depends (near block i) (kept block i) := by
  intro x y eq
  exact and_congr (reads {i} true x y (fun j hj => eq j (by rw [mem_singleton.mp hj]; exact self block i)))
    (reads _ false x y (fun j hj => eq j (mem_of_mem_erase hj)))

lemma retention (pp : 0 < p) (ps : p ≤ 1) (i : I)
    (small : p*((near block i).card:ℝ) ≤ 1/2) :
    p/2 ≤ prob (toss p) (kept block i) := by
  have dis (x y : I → Bool) (eq : ∀ j, j ∉ ({i} : Finset I) → x j = y j) :=
    reads ((near block i).erase i) false x y
      (fun j hj => eq j (by simpa using (mem_erase.mp hj).1))
  unfold kept
  rw [factor _ (law pp.le ps) {i} _ _ (reads {i} true) dis,flag_prob,flag_prob]
  simp only [ite_true,Bool.false_eq_true,ite_false,card_singleton,pow_one]
  have e := one_add_mul_le_pow (by linarith : -2 ≤ -p) ((near block i).erase i).card
  rw [← sub_eq_add_neg] at e
  have le := (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show ((near block i).erase i).card ≤ (near block i).card from card_erase_le)) pp.le).trans small
  have half : 1/2 ≤ (1-p)^((near block i).erase i).card := by linarith
  linarith only [mul_le_mul_of_nonneg_left half pp.le]

end Lovasz.Seven.Marks
end

end PartSevenFlags

/- Lovasz.TenRestore -/
section PartTenRestore

/-! # Probability of an all-selected event for unequal trial probabilities -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Lovasz.Selection Lovasz.Simplified Lovasz.Six.Cuts Lovasz.Sample

variable {I : Type} [Fintype I] (p : I → ℝ)
lemma all_prob (S : Finset I) (b : Bool) :
    prob (Draw.coin p) (allSet S b) = ∏ i ∈ S, (if b then p i else 1-p i) := by
  let v (i : I) (a : Bool) : ℝ := if i ∈ S ∧ a ≠ b then 0 else 1
  have split (x : I → Bool) : (if allSet S b x then joint (Draw.coin p) x else 0) =
      ∏ i, Draw.coin p i (x i) * v i (x i) := by
    rw [prod_mul_distrib]
    by_cases h : allSet S b x
    · have keep (i : I) : v i (x i) = 1 := ite_eq_right (fun e => e.2 (h i e.1))
      simp [h,keep,joint]
    rw [ite_eq_right h]
    unfold allSet at h
    push Not at h
    obtain ⟨i,hi,ne⟩ := h
    rw [prod_eq_zero (f := fun j => v j (x j)) (mem_univ i)
      (by simp [v,hi,ne] : v i (x i) = 0),mul_zero]
  have each (i : I) : ∑ a, Draw.coin p i a * v i a =
      if i ∈ S then (if b then p i else 1-p i) else 1 := by
    by_cases h : i ∈ S <;> cases b <;> simp [v,h,Draw.coin]
  unfold prob
  simp_rw [split]
  rw [← Fintype.prod_sum (fun i b => Draw.coin p i b * v i b)]
  simp only [each]
  rw [← prod_filter]
  simp

theorem restore {i : I} {s : Finset I} (hi : i ∈ s) :
    (2:ℝ)^s.card * prob (Draw.coin p) (allSet s true) =
      2*p i * ∏ j ∈ s.erase i, (2*p j) := by
  rw [all_prob,mul_prod_erase s (fun j => 2*p j) hi]
  simp [prod_mul_distrib]

end Lovasz.Ten.Returns
end

end PartTenRestore

/- Lovasz.TenEncoded -/
section PartTenEncoded

/-! # Charging one order of steps to a single matrix entry -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Action
open Lovasz.Selection Lovasz.Simplified Lovasz.Six.Cuts Lovasz.Sample


variable {I : Type} [Fintype I] {J : Type*} {p : I → ℝ} {pn : ∀ i, 0 ≤ p i}
  {D : ℝ} {n : ℕ} {F : Finset J} {uses : J → Finset I} {i : I}

/-- The positions in an order may be restricted to the ball for that
order. The code specifies each concrete move, including parallel choices. -/
def Encoded (p : I → ℝ) (pn : ∀ i, 0 ≤ p i) (D : ℝ) (n : ℕ)
    (uses : J → Finset I) (i : I) (F : Finset J) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (l : List (Action V I E)) (x y : V)
    (code : J → List E), Certified D n (l.map (matrix p pn)) ∧
    Set.InjOn code F ∧ ∀ b ∈ F, Realized l x y (code b) ((uses b).erase i)

def payment (p : I → ℝ) (s : Finset I) :=
  (2:ℝ)^s.card * prob (Draw.coin p) (allSet s true)

theorem Encoded.bound (h : Encoded p pn D n uses i F)
    (present : ∀ b ∈ F, i ∈ uses b) :
    ∑ b ∈ F, payment p (uses b) ≤ 2*p i * (1/D^(10*n)) := by
  obtain ⟨V,E,v,e,l,x,y,code,cert,inj,real⟩ := h
  have sub : F.image code ⊆ codes E l.length := by
    intro c hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    exact (real b hb).mem
  calc
    _ = 2*p i * ∑ c ∈ F.image code, cost p l x y c := by
      rw [sum_image inj,Finset.mul_sum]
      refine sum_congr rfl fun b hb => ?_
      rw [payment,restore p (present b hb),(real b hb).pay]
    _ ≤ 2*p i * ∑ c ∈ codes E l.length, cost p l x y c := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (pn _))
      exact sum_le_sum_of_subset_of_nonneg sub fun c _ _ => cost_nn p pn l x y c
    _ ≤ _ := by
      rw [expansion p pn]
      exact mul_le_mul_of_nonneg_left (cert.bound x y) (mul_nonneg (by norm_num) (pn _))

end Lovasz.Ten.Returns
end

end PartTenEncoded

/- Lovasz.TenOrders -/
section PartTenOrders

/-! # Counting all orders, distinguished places and directions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Action
variable {I T : Type} [Fintype I] [Fintype T] {J : Type*}
  {p : I → ℝ} {pn : ∀ i, 0 ≤ p i} {D : ℝ} {m n : ℕ} {F : Finset J}
  {uses : J → Finset I} {i : I}

/-- A letter can record the step type, the distinguished position and
the direction. The alphabet may contain an end marker for padding. -/
def Orders (T : Type) (m : ℕ) (p : I → ℝ) (pn : ∀ i, 0 ≤ p i)
    (D : ℝ) (n : ℕ) (uses : J → Finset I) (i : I) (F : Finset J) : Prop :=
  ∃ tag : J → List T, (∀ b ∈ F, (tag b).length = m*n) ∧
    ∀ t, (F.filter fun b => tag b = t).Nonempty →
      Encoded p pn D n uses i (F.filter fun b => tag b = t)

theorem Orders.bound (h : Orders T m p pn D n uses i F)
    (present : ∀ b ∈ F, i ∈ uses b) (dp : 0 ≤ D) :
    ∑ b ∈ F, payment p (uses b) ≤ 2*p i*((Fintype.card T:ℝ)^m)^n/D^(10*n) := by
  obtain ⟨tag,len,fib⟩ := h
  have mem (b) (hb : b ∈ F) : tag b ∈ codes T (m*n) := mem_codes.mpr (len _ hb)
  rw [← sum_fiberwise_of_maps_to (g := tag) mem]
  have pi := pn i
  calc
    _ ≤ ∑ _t ∈ codes T (m*n), 2*p i * (1/D^(10*n)) := by
      refine sum_le_sum fun t _ => ?_
      by_cases ne : (F.filter fun b => tag b = t).Nonempty
      · exact (fib t ne).bound (fun b hb => present _ (mem_filter.mp hb).1)
      rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
      positivity
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_codes,Nat.cast_pow,pow_mul]
      ring

end Lovasz.Ten.Returns
end

end PartTenOrders

/- Lovasz.TenChoose -/
section PartTenChoose

/-! # Rounding at an interface while forbidding all encoded returns -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Lovasz.Selection Lovasz.Simplified Lovasz.Sample Lovasz.Eight.Pattern Lovasz.Orientation
open Lovasz.Six.Cuts Lovasz.Nine Lovasz.Nine.Interface

variable {I V U : Type} [Fintype I] [Fintype V] [Fintype U] {η : I → ℝ}
  {P : Pairs I V} {Λ e c A B k M : ℝ} {D : Orientation U I} {σ : U → ℝ}

/-- Simultaneous preservation of the rounded cut inequalities and
exclusion of all returns encoded by bounded orders of moves. -/
theorem choose {J : Type*} [Fintype J]
    (r : Nine.Rates Λ (√(log Λ/k)) c A B) (lp : 8 ≤ Λ) (room : A+1 ≤ B)
    (ext : Nine.Interface.Extends P D M) (smooth : Cost.Smooth P) (low : ∀ i, Λ^(-A) ≤ P.μ i)
    (big : 2 ≤ k) (cap : ∀ i, k*P.μ i ≤ 1) (sh : D.Shores σ)
    (one : ∀ v, D.mass P.μ v = 1) (mn : 0 ≤ M)
    (small : 4*tolerance c (√(log Λ/k)) M < 1)
    (uses : J → Finset I) (ne : ∀ j, (uses j).Nonempty) (size : J → ℕ)
    {T : Type} [Fintype T] {m : ℕ} (letters : (Fintype.card T:ℝ)^m ≤ k)
    (ord : ∀ i j, Orders T m (fun u => k*P.μ u)
      (fun u => mul_nonneg (by linarith : 0 ≤ k) (P.nn u)) k (j+1) uses i
      ((univ.filter fun b => i ∈ uses b).filter fun b => size b = j)) :
    ∃ x, 0 < joint (draw P.μ k) x ∧ (∀ j, ¬ allSet (uses j) true x) ∧
      Rounded D P.μ k (tolerance c (√(log Λ/k)) M) x := by
  refine choose_of_classes r lp room ext smooth low big cap sh one mn small
    (fun j => allSet (uses j) true) uses (fun j => reads _ _) ne size
    (by positivity) letters ?_
  exact fun i j => (ord i j).bound
    (fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2) (by linarith)

end Lovasz.Ten.Returns
end

end PartTenChoose

/- Lovasz.TenSupport -/
section PartTenSupport

/-! # The trial set is determined by the moves -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Action
variable {V I E : Type} {l : List (Action V I E)} {x y : V} {c : List E} {s : Finset I}

def support : List (Action V I E) → V → List E → Finset I
  | A::l, x, e::c =>
    let u := support l (A.dest x e) c
    match A.trial x e with
    | some i => insert i u
    | none => u
  | _, _, _ => ∅

lemma Action.Realized.support_eq (h : Realized l x y c s) : support l x c = s := by
  induction h with
  | nil => rfl
  | fixed _ eq _ ih => simp [support,eq,ih]
  | trial _ eq _ _ ih => simp [support,eq,ih]

lemma erased_eq {a b : Finset I} {i : I} (ha : i ∈ a) (hb : i ∈ b)
    (eq : a.erase i = b.erase i) : a = b := by
  calc
    _ = insert i (a.erase i) := (insert_erase ha).symm
    _ = insert i (b.erase i) := by rw [eq]
    _ = b := insert_erase hb

end Lovasz.Ten.Returns
end

end PartTenSupport

/- Lovasz.TenSchedule -/
section PartTenSchedule

/-! # One return for each distinct trial set suffices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Action
variable {I T : Type} {J : Type*}
  {p : I → ℝ} {pn : ∀ i, 0 ≤ p i} {D : ℝ} {m n : ℕ} {F : Finset J}
  {uses : J → Finset I} {i : I}

/-- One order only needs an existential realization for each trial
set. Neither uniqueness of the return nor an injective encoding of
geometric paths is required. -/
def Modeled (p : I → ℝ) (pn : ∀ i, 0 ≤ p i) (D : ℝ) (n : ℕ)
    (uses : J → Finset I) (i : I) (F : Finset J) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (l : List (Action V I E)) (x y : V),
    Certified D n (l.map (matrix p pn)) ∧
    ∀ b ∈ F, ∃ c, Realized l x y c ((uses b).erase i)

lemma Modeled.encode (h : Modeled p pn D n uses i F) (inj : Function.Injective uses)
    (present : ∀ b ∈ F, i ∈ uses b) : Encoded p pn D n uses i F := by
  obtain ⟨V,E,fv,fe,l,x,y,bound,real⟩ := h
  let code (b) := if hb : b ∈ F then Classical.choose (real b hb) else []
  have works (b) (hb : b ∈ F) : Realized l x y (code b) ((uses b).erase i) := by
    simpa only [code,dite_eq_left hb] using Classical.choose_spec (real b hb)
  refine ⟨V,E,fv,fe,l,x,y,code,bound,?_,works⟩
  intro a ha b hb eq
  apply inj
  apply erased_eq (present _ ha) (present _ hb)
  rw [← (works a ha).support_eq,← (works b hb).support_eq,eq]

def pad (n : ℕ) (l : List T) : List (Option T) :=
  l.map some ++ List.replicate (n-l.length) none

lemma unpad (n : ℕ) (l : List T) : (pad n l).filterMap id = l := by
  have empty (k : ℕ) : (List.replicate k (none : Option T)).filterMap id = [] := by simp
  have same : (l.map some).filterMap id = l := by induction l <;> simp_all
  rw [pad,List.filterMap_append,empty,same,List.append_nil]

def Schedule (T : Type) (m : ℕ) (p : I → ℝ) (pn : ∀ i, 0 ≤ p i)
    (D : ℝ) (n : ℕ) (uses : J → Finset I) (i : I) (F : Finset J) : Prop :=
  ∃ tag : J → List T, (∀ b ∈ F, (tag b).length ≤ m*n) ∧
    ∀ t, (F.filter fun b => tag b = t).Nonempty →
      Modeled p pn D n uses i (F.filter fun b => tag b = t)

theorem Schedule.orders (h : Schedule T m p pn D n uses i F) (inj : Function.Injective uses)
    (present : ∀ b ∈ F, i ∈ uses b) : Orders (Option T) m p pn D n uses i F := by
  obtain ⟨tag,len,fib⟩ := h
  refine ⟨fun b => pad (m*n) (tag b),?_,?_⟩
  · intro b hb
    simp only [pad,List.length_append,List.length_map,List.length_replicate]
    exact Nat.add_sub_of_le (len b hb)
  · intro t ne
    obtain ⟨a,ha⟩ := ne
    simp only [mem_filter] at ha
    obtain ⟨ha,eq⟩ := ha
    subst t
    have model := (fib _ ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩).encode inj
      (fun b hb => present b (mem_filter.mp hb).1)
    convert model using 1
    ext b
    simp only [mem_filter]
    refine and_congr_right fun _ => ⟨fun e => ?_,fun e => by rw [e]⟩
    rw [← unpad (m*n) (tag b),e,unpad]

end Lovasz.Ten.Returns
end

end PartTenSchedule

/- Lovasz.TenBatch -/
section PartTenBatch

/-! # One matching step for all distinct current trial sets -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Lovasz.Selection Lovasz.Simplified Lovasz.Sample Lovasz.Eight.Pattern Lovasz.Orientation
open Lovasz.Six.Cuts Lovasz.Nine Lovasz.Nine.Interface
variable {I V U : Type} [Fintype I] [Fintype V] [Fintype U]

/-- One application of the interface lemma may govern the two layers
of one chain or all chains at once. The edge set is indexed by I. -/
structure Batch (I V U : Type) [Fintype I] [Fintype V] [Fintype U] where
  P : Pairs I V
  D : Orientation U I
  Λ : ℝ
  k : ℝ
  c : ℝ
  M : ℝ
  A : ℝ
  B : ℝ
  σ : U → ℝ
  rates : Nine.Rates Λ (√(log Λ/k)) c A B
  lp : 8 ≤ Λ
  room : A+1 ≤ B
  ext : Nine.Interface.Extends P D M
  smooth : Cost.Smooth P
  low : ∀ i, Λ^(-A) ≤ P.μ i
  big : 2 ≤ k
  cap : ∀ i, k*P.μ i ≤ 1
  sh : D.Shores σ
  one : ∀ v, D.mass P.μ v = 1
  mn : 0 ≤ M
  small : 4*tolerance c (√(log Λ/k)) M < 1

namespace Batch
variable (B : Batch I V U)

def p (i : I) := B.k*B.P.μ i
lemma pn (i : I) : 0 ≤ B.p i :=
  mul_nonneg (by linarith [B.big]) (B.P.nn i)

/-- The matching may be any perfect matching of the selected graph. -/
def Good (H : I → ℝ) :=
  Binary H ∧ (∀ v, B.D.mass H v = 1) ∧
    ∃ x, 0 < joint (draw B.P.μ B.k) x ∧
      Rounded B.D B.P.μ B.k (tolerance B.c (√(log B.Λ/B.k)) B.M) x ∧
      ∀ i, Lovasz.Nine.Interface.kept x i = 0 → H i = 0

/-- R has one event per trial set even if many returns use that set. -/
def Ready (R : Finset (Finset I)) :=
  (∀ s ∈ R, s.Nonempty) ∧
    ∃ (T : Type) (_ : Fintype T) (m : ℕ) (size : (↥R) → ℕ),
      (Fintype.card (Option T):ℝ)^m ≤ B.k ∧
      ∀ i j, Schedule T m B.p B.pn B.k (j+1) Subtype.val i
        ((univ.filter fun b : ↥R => i ∈ b.val).filter fun b => size b = j)

theorem choose_matching {R : Finset (Finset I)} (r : B.Ready R) :
    ∃ H, B.Good H ∧ ∀ s ∈ R, ∃ i ∈ s, H i = 0 := by
  obtain ⟨ne,T,ft,m,size,letters,ord⟩ := r
  obtain ⟨x,pos,avoid,round⟩ := Returns.choose B.rates B.lp B.room B.ext B.smooth B.low
    B.big B.cap B.sh B.one B.mn B.small (fun b : ↥R => b.val)
    (fun b => ne _ b.property) size letters
    (fun i j => (ord i j).orders Subtype.val_injective
      (fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2))
  obtain ⟨H,bin,one,sub⟩ := round.matching
  refine ⟨H,⟨bin,one,x,pos,round,sub⟩,?_⟩
  intro s hs
  have out : ¬ ∀ i ∈ s, x i = true := avoid ⟨s,hs⟩
  push Not at out
  obtain ⟨i,hi,e⟩ := out
  exact ⟨i,hi,sub i (by simp [Lovasz.Nine.Interface.kept,Draw.pick,e])⟩

end Batch

end Lovasz.Ten.Returns
end

end PartTenBatch

/- Lovasz.PacketBatch -/
section PartPacketBatch

/-! # A matching batch with its hypotheses proved for the induced weighted layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

open SimpleGraph Lovasz.Nine Lovasz.Ten.Returns
variable {σ : V → ℝ} {a d D Λ k : ℝ} {Γ : SimpleGraph V}

namespace Layer
variable (L : Layer R S σ a d D Λ t)

lemma tau_pos (r : Room d D Λ) : 0 < 1/Λ^1000 := by
  have lp := r.lp
  positivity

lemma arc_adj (good : Lovasz.Metric.Good Γ d R) (i : ↥(arcs R S σ)) :
    Γ.Adj i.val.1 i.val.2 := by
  by_contra h
  exact (arc_pos i).ne' (good.supp _ _ h)

lemma floor (r : Room d D Λ) (good : Lovasz.Metric.Good Γ d R) (i : ↥(arcs R S σ)) :
    Λ^(-(20001:ℝ)) ≤ L.weights.X i := by
  have lo : 1/(2*d) ≤ raw R S σ i := good.lower _ _ (arc_adj good i)
  have id : 2*(1/(4*d)) = 1/(2*d) := by ring
  have le := L.weights.raw_le r.half i
  have top := mul_le_of_le_one_left (L.weights.positive i).le L.row.ts
  exact r.floor.trans (by linarith only [lo,id,le,top])

lemma cap (A : Admissible d D Λ k) (good : Lovasz.Metric.Good Γ d R)
    (i : ↥(arcs R S σ)) :
    k*L.weights.X i ≤ d^(-49/100:ℝ) := by
  have le : t * L.weights.X i ≤ 4*d^(-(1:ℝ)/2) := by
    have base : raw R S σ i ≤ 2*d^(-(1:ℝ)/2) := good.cap _ _
    linarith only [L.weights.upper i,base,(arc_pos i).le,
      mul_le_mul_of_nonneg_right A.room.half (arc_pos i).le]
  apply le_of_mul_le_mul_left _ L.row.tp
  rw [mul_left_comm t k]
  exact (mul_le_mul_of_nonneg_left le A.pos.le).trans (A.room.trial L.width A.lo A.hi)

lemma smooth (r : Room d D Λ) (good : Lovasz.Metric.Good Γ d R)
    (low : Lovasz.Metric.Seven.Low Γ d R) :
    Cost.Smooth (L.weights.pairs (tau_pos r)) := by
  intro i v
  exact (low _ _ (arc_adj good i) v).trans
    (mul_le_mul_of_nonneg_right r.smooth (R.energy_nonneg v))

/-- The concrete matching input on the simple graph. No extension,
smoothness, degree or minimum weight hypotheses remain on the batch. -/
def batch (A : Admissible d D Λ k) (good : Lovasz.Metric.Good Γ d R)
    (low : Lovasz.Metric.Seven.Low Γ d R) :
    Returns.Batch ↥(arcs R S σ) V ↥S where
  P := L.weights.pairs (tau_pos A.room)
  D := ori R S σ
  Λ := Λ
  k := k
  c := coefficient
  M := 64000
  A := 20001
  B := 20002
  σ := fun x => σ x.val
  rates := A.rates
  lp := by linarith [A.room.large]
  room := by norm_num
  ext := L.weights.extends_layer (tau_pos A.room) (A.room.power L.width).2.2.2
    A.room.half L.signs L.extend
  smooth := L.smooth A.room good low
  low := L.floor A.room good
  big := A.big
  cap i := (L.cap A good i).trans A.room.prob
  sh := arc_shores L.signs S
  one := L.weights.stochastic
  mn := by norm_num
  small := A.sufficient

theorem select {J : Type} [Fintype J] (A : Admissible d D Λ k)
    (good : Lovasz.Metric.Good Γ d R) (low : Lovasz.Metric.Seven.Low Γ d R)
    (bad : J → (↥(arcs R S σ) → Bool) → Prop) (uses : J → Finset ↥(arcs R S σ))
    (dep : ∀ j, Lovasz.Selection.Depends (uses j) (bad j)) (ne : ∀ j, (uses j).Nonempty)
    (avoid : ∀ i, (∑ j, if i ∈ uses j then
      (2:ℝ)^(uses j).card * Lovasz.Selection.prob (Interface.draw L.weights.X k) (bad j) else 0)
      ≤ L.weights.X i/4) :
    ∃ x, 0 < Lovasz.Simplified.joint (Interface.draw L.weights.X k) x ∧ (∀ j, ¬ bad j x) ∧
      Interface.Rounded (ori R S σ) L.weights.X k (error Λ k) x := by
  let M := L.batch A good low
  refine Interface.choose M.rates M.lp M.room M.ext M.smooth M.low M.big M.cap M.sh M.one
    M.mn M.small bad uses dep ne ?_
  intro i
  refine le_trans ?_ (avoid i)
  exact le_of_eq (sum_congr rfl fun j _ => by
    by_cases h : i ∈ uses j <;> simp [h,M,batch,Weights.pairs])

theorem rounded (A : Admissible d D Λ k)
    (good : Lovasz.Metric.Good Γ d R) (low : Lovasz.Metric.Seven.Low Γ d R) :
    ∃ x, Interface.Rounded (ori R S σ) L.weights.X k (error Λ k) x := by
  obtain ⟨x,_,_,out⟩ := L.select (J := Empty) A good low (fun _ _ => False)
    (fun _ => ∅) (fun j => j.elim) (fun j => j.elim)
    (fun i => by simpa using (div_nonneg (L.weights.positive i).le (by norm_num : (0:ℝ) ≤ 4)))
  exact ⟨x,out⟩

end Layer

end Lovasz.Ten.Layers
end

end PartPacketBatch

/- Lovasz.PacketBase -/
section PartPacketBase

/-! # The ambient layer requires no class tests -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

open Lovasz.Ten.Returns SimpleGraph Lovasz.Unified Filter
variable {σ : V → ℝ} {Λ : ℝ}

lemma full_rows (R : Weight V) : Rows R univ 1 := by
  refine ⟨by norm_num,le_rfl,?_,?_⟩ <;> intro x <;> norm_num [Weight.mass,R.stochastic]

lemma full_extension (R : Weight V) : Extension R univ 1 := by
  intro f bin
  refine ⟨f,bin,fun _ _ => rfl,?_⟩
  have e : penalty R univ f = 2*R.energy f := R.gap_binary bin
  rw [inside,all_gap R bin,e]
  linarith only [R.energy_nonneg f]

def fullWeights (s : Sides R σ) (lp : 0 < Λ) : Weights R univ σ 1 (1/Λ) where
  X := raw R univ σ
  stochastic x := (arc_mass s _ x).trans (R.stochastic _)
  positive := arc_pos
  lower i := mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (arc_pos i).le
  upper i := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (arc_pos i).le

variable {U : Type} [Fintype U] {G : SimpleGraph U} {Γ T : SimpleGraph V}
  {orig : Γ →g G} {B : Set U} {n b : ℕ}

omit [Fintype U] in
/-- A bipartition for either location graph produced by preparation. -/
theorem sides (prep : Seven.Prepared G Γ T orig B R n b) : ∃ σ, Sides R σ := by
  obtain ⟨c,h⟩ := weighted_shores prep
  refine ⟨fun x => if c x then 1 else -1,fun x => ?_,fun x y p => ?_⟩
  · split <;> simp
  have ne := h.ne (show (kernel R).w x y ≠ 0 from p.ne')
  cases e : c x <;> cases k : c y <;> simp [e,k] at ne ⊢

/-- Before any sampling we can already run the interface on the full
graph. Its edge weights are the actual entries of R. -/
def fullLayer (prep : Seven.Prepared G Γ T orig B R n b)
    (room : Room n (scale n) Λ) (s : Sides R σ) :
    Layer R univ σ B.ncard n (scale n) Λ 1 where
  signs := s
  width := room.half.trans (by norm_num)
  row := full_rows R
  extend := full_extension R
  variation f hf := by
    have h := R.TV_bound hf (R.avg f)
    rw [R.gap_binary hf] at h
    rw [inside]
    change R.TV (R.avg f) ≤ _
    linarith only [h,R.energy_nonneg f]
  weights := fullWeights s room.lp
  op := by
    have big := room.big
    refine packet_input prep (by linarith) room.tiny room.dp (full_rows R).upper
      (c := 1) (e := 0) (M := kernel R) (by norm_num) (by linarith) (by positivity)
      (fun x y => by simp [kernel]) ?_
    intro F _ _
    simp [Kernel.residual,Kernel.window]

end Lovasz.Ten.Layers
end

end PartPacketBase

/- Lovasz.PacketVariation -/
section PartPacketVariation

/-! # Real variation and cut extension for the rounded graph, lines 933–941 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

variable {U I : Type} [Fintype U] [Fintype I]
  {J : Orientation U I} {w h : I → ℝ} {ρ : ℝ}

omit [Fintype U] in
lemma tv_binary (J : Orientation U I) (w : I → ℝ) {f : U → ℝ} (hf : Binary f) :
    J.tv w f = J.energy w f := by
  unfold Orientation.tv Orientation.energy Orientation.grad
  exact sum_congr rfl fun e _ => by rw [binary_sq hf]; rfl

/-- Binary comparisons control total variation on arbitrary real
labels. We apply the flow criterion to a signed edge load that
attains the variation of the particular real labels being tested. -/
theorem tv_of_compare (wn : ∀ i, 0 ≤ w i) (hn : ∀ i, 0 ≤ h i)
    (rn : 0 ≤ ρ) (test : ∀ f, Binary f → J.energy h f ≤ ρ*J.energy w f)
    (q : U → ℝ) : J.tv h q ≤ ρ*J.tv w q := by
  let l := fun i => if 0 ≤ J.grad q i then h i else -h i
  have cap (i) : |l i| ≤ h i := by unfold l; split <;> simp [abs_of_nonneg (hn i)]
  have cuts (f) (bin : Binary f) : |∑ x, J.div l x*f x| ≤ ρ*J.energy w f :=
    (J.cuts_of_flow l _ cap f bin).trans (test f bin)
  have a := J.variation_of_cuts w wn rn (J.div l) cuts q
  rw [J.pair] at a
  refine le_trans ?_ a
  refine le_trans ?_ (le_abs_self _)
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold l; split
    · next p => rw [abs_of_nonneg p]
    · next p => rw [abs_of_neg (not_le.mp p),neg_mul,mul_neg])

lemma arc_tv (R : Weight V) (S : Finset V) {σ : V → ℝ} (s : Sides R σ) (f : V → ℝ) :
    2*(ori R S σ).tv (raw R S σ) (restrict S f) = cut R (both S) f := by
  rw [inside]
  exact twice_arcs s S _ (gap_swap f)

open Lovasz.Nine Lovasz.Nine.Interface
variable {σ : V → ℝ} {a d D Λ k : ℝ}

namespace Layer
variable (L : Layer R S σ a d D Λ t)

theorem smooth_variation (room : Room d D Λ) (hf : Binary f) :
    (ori R S σ).tv L.weights.X (restrict S (R.avg f)) ≤ 25*t*R.energy f := by
  apply le_of_mul_le_mul_left _ L.row.tp
  refine le_trans ?_ ((L.variation _ hf).trans_eq (by ring))
  rw [← arc_tv R S L.signs]
  unfold Orientation.tv
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  linarith only [L.weights.upper i,(arc_pos i).le,
    mul_le_mul_of_nonneg_right room.half (arc_pos i).le]

variable {x : ↥(arcs R S σ) → Bool}

theorem cuts (A : Admissible d D Λ k)
    (H : Rounded (ori R S σ) L.weights.X k (error Λ k) x)
    {u : ↥S → ℝ} (bin : Binary u) :
    k*(ori R S σ).energy L.weights.X u ≤ 2*(ori R S σ).energy (kept x) u ∧
    (ori R S σ).energy (kept x) u ≤ 2*k*(ori R S σ).energy L.weights.X u := by
  have hn : 0 ≤ (ori R S σ).energy L.weights.X u :=
    sum_nonneg fun i _ => mul_nonneg (L.weights.positive i).le (sq_nonneg _)
  have kn := mul_nonneg A.pos.le hn
  obtain ⟨l,r⟩ := abs_le.mp (H.cuts u bin)
  constructor <;> linarith only [l,r,mul_le_mul_of_nonneg_right A.small kn,kn]

theorem linkenergy (A : Admissible d D Λ k)
    (H : Rounded (ori R S σ) L.weights.X k (error Λ k) x)
    (hf : Binary f) :
    (ori R S σ).tv (kept x) (restrict S (R.avg f)) ≤ 50*k*t * R.energy f := by
  have hn (i) : 0 ≤ kept x i := by rcases is_binary x i with l|l <;> simp [l]
  have kp := A.pos
  refine (tv_of_compare (fun i => (L.weights.positive i).le) hn
    (by positivity : 0 ≤ 2*k) (fun _ b => (L.cuts A H b).2) _).trans ?_
  exact (mul_le_mul_of_nonneg_left (L.smooth_variation A.room hf) (by positivity : 0 ≤ 2*k)).trans_eq
    (by ring)

/-- Extension in the units needed to route small loads on H. -/
theorem send_extension (A : Admissible d D Λ k)
    (H : Rounded (ori R S σ) L.weights.X k (error Λ k) x)
    {u : ↥S → ℝ} (bin : Binary u) :
    ∃ F, Binary F ∧ restrict S F = u ∧
      k*(t*R.energy F+penalty R S F) ≤ 128000*(ori R S σ).energy (kept x) u := by
  obtain ⟨F,b,id,bound⟩ := L.extend.lift L.signs bin
  refine ⟨F,b,id,?_⟩
  have le := bound.trans (mul_le_mul_of_nonneg_left
    (L.weights.energy A.room.half u) (by norm_num))
  apply le_of_mul_le_mul_left _ L.row.tp
  linarith only [mul_le_mul_of_nonneg_left le A.pos.le,
    mul_le_mul_of_nonneg_left (L.cuts A H bin).1 L.row.tp.le]

end Layer

end Lovasz.Ten.Layers
end

end PartPacketVariation

/- Lovasz.PacketGraph -/
section PartPacketGraph

/-! # The sampled simple subgraph on the original location type -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

open SimpleGraph Lovasz.Nine.Interface
variable {σ : V → ℝ} {G : SimpleGraph V} {d : ℝ}
  (x : ↥(arcs R S σ) → Bool)

def oriented (u v : V) := if h : (u,v) ∈ arcs R S σ then kept x ⟨(u,v),h⟩ else 0

def entry (u v : V) := oriented x u v + oriented x v u

lemma reverse_absent (s : Sides R σ) {u v : V} (e : (u,v) ∈ arcs R S σ) :
    (v,u) ∉ arcs R S σ := by
  obtain ⟨p,h⟩ : σ u = 1 ∧ 0 < R.w u v := (mem_filter.mp e).2
  intro b
  have q : σ v = 1 := (mem_filter.mp b).2.1
  linarith only [p,s.opposite u v h,q]

lemma entry_bits (s : Sides R σ) (u v : V) :
    entry x u v = 0 ∨ entry x u v = 1 := by
  by_cases e : (u,v) ∈ arcs R S σ
  · simpa [entry,oriented,e,reverse_absent s e] using is_binary x ⟨(u,v),e⟩
  by_cases l : (v,u) ∈ arcs R S σ
  · simpa [entry,oriented,e,l] using is_binary x ⟨(v,u),l⟩
  simp [entry,oriented,e,l]

def graph (s : Sides R σ) : SimpleGraph V where
  Adj u v := entry x u v = 1
  symm := ⟨by intro u v e; unfold entry at e ⊢; rwa [add_comm]⟩
  loopless := ⟨by
    intro u
    have no : (u,u) ∉ arcs R S σ := fun h => reverse_absent s h h
    simp [entry,oriented,no]⟩

lemma graph_le (s : Sides R σ) (good : Lovasz.Metric.Good G d R) :
    graph x s ≤ G := by
  intro u v uv
  by_contra h
  have a : R.w u v = 0 := good.supp u v h
  have b : R.w v u = 0 := (R.symm v u).trans a
  change entry x u v = 1 at uv
  simp [entry,oriented,arcs,a,b] at uv

lemma oriented_sum (z : V → V → ℝ) :
    (∑ u, ∑ v, oriented x u v*z u v) =
      ∑ i : ↥(arcs R S σ), kept x i * z i.val.1 i.val.2 := by
  let a := fun p : V × V => oriented x p.1 p.2 * z p.1 p.2
  have eq : (∑ i ∈ arcs R S σ, a i) = ∑ i, a i := by
    refine sum_subset (subset_univ _) ?_
    rintro ⟨u,v⟩ _ no
    simp [a,oriented,no]
  rw [sum_subtype (arcs R S σ) (fun _ => Iff.rfl),Fintype.sum_prod_type] at eq
  refine eq.symm.trans ?_
  exact sum_congr rfl fun i _ => by simp [a,oriented,i.property]

def edgeCost (G : SimpleGraph V) (f : V → ℝ) :=
  ∑ u, ∑ v, if G.Adj u v then gap f u v else 0

lemma edgeCost_eq (s : Sides R σ) (f : V → ℝ) :
    edgeCost (graph x s) f = 2*(ori R S σ).tv (kept x) (restrict S f) := by
  have eq (u v) : (if (graph x s).Adj u v then gap f u v else 0) =
      oriented x u v*gap f u v + oriented x v u*gap f u v := by
    rw [← add_mul]
    change (if entry x u v = 1 then _ else _) = entry x u v * _
    rcases entry_bits x s u v with h|h <;> simp [h]
  unfold edgeCost
  simp only [eq,sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  have flip (u v) : oriented x u v*gap f v u = oriented x u v*gap f u v :=
    congrArg (oriented x u v * ·) (gap_swap _ _ _)
  simp only [flip,oriented_sum,two_mul]
  rfl

end Lovasz.Ten.Layers
end

end PartPacketGraph

/- Lovasz.PacketConnected -/
section PartPacketConnected

/-! # Singleton cuts give degrees and zero cuts give connectivity -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

open SimpleGraph
variable {G H : SimpleGraph V} {d k : ℝ}

omit [Fintype V] in
lemma sel_binary (S : Finset V) : Binary (sel S) := by
  intro x
  unfold sel
  split <;> simp

lemma edge_zero (G : SimpleGraph V) (x : V) :
    edgeCost G (sel (univ.filter (G.Reachable x))) = 0 := by
  unfold edgeCost
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  split
  · next h =>
    have eq : G.Reachable x u ↔ G.Reachable x v :=
      ⟨fun a => a.trans h.reachable,fun a => a.trans h.symm.reachable⟩
    simp [gap,sel,eq]
  rfl

lemma ambient_constant (good : Lovasz.Metric.Good G d R) (conn : G.Connected)
    (zero : R.energy f = 0) (x y : V) : f x = f y := by
  have eq := (good.supp.energy f).trans zero
  exact (Lovasz.Metric.arcs G).constant_of_energy_zero
    good.positive.half_pos (Lovasz.Metric.arcs_connected conn) eq x y

theorem connected_of_cuts (good : Lovasz.Metric.Good G d R) (conn : G.Connected)
    (kp : 0 < k) (lower : ∀ f, Binary f → k*R.energy f ≤ edgeCost H f) :
    H.Connected := by
  have : Nonempty V := conn.nonempty
  refine ⟨?_⟩
  intro x y
  let S := univ.filter (H.Reachable x)
  have le := lower _ (sel_binary S)
  rw [show edgeCost H (sel S) = 0 from edge_zero H x] at le
  have zero : R.energy (sel S) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right le kp) (R.energy_nonneg _)
  have e := ambient_constant good conn zero x y
  by_contra h
  simp [sel,S,h] at e

lemma point_sum (M : V → V → ℝ) (symm : ∀ u v, M u v = M v u)
    (diag : ∀ u, M u u = 0) (x : V) :
    ∑ u, ∑ v, M u v * gap (sel {x}) u v = 2 * ∑ v, M x v := by
  have e (u v) : M u v * gap (sel {x}) u v =
      (if u = x then M u v else 0) + (if v = x then M u v else 0) := by
    by_cases hu : u = x <;> by_cases hv : v = x <;> simp [sel,gap,hu,hv,diag]
  simp only [e,sum_add_distrib,two_mul]
  congr 1
  · rw [sum_comm]
    simp
  simp [symm _ x]

lemma point_energy (good : Lovasz.Metric.Good G d R) (x : V) :
    R.energy (sel {x}) = 1 := by
  have diag (u) : R.w u u = 0 := good.supp u u (G.loopless.irrefl u)
  have h := point_sum R.w R.symm diag x
  rw [R.stochastic,all_gap R (sel_binary _)] at h
  linarith

lemma point_cost (G : SimpleGraph V) (x : V) :
    edgeCost G (sel {x}) = 2*((G.neighborSet x).ncard:ℝ) := by
  let M := fun u v => if G.Adj u v then (1:ℝ) else 0
  have symm (u v) : M u v = M v u := by unfold M; rw [adj_comm]
  have diag (u) : M u u = 0 := by simp [M]
  have e : (↑(univ.filter (G.Adj x)) : Set V) = G.neighborSet x := by ext; simp
  have a := point_sum M symm diag x
  rw [← e,Set.ncard_coe_finset]
  simpa [edgeCost,M,ite_mul] using a

end Lovasz.Ten.Layers
end

end PartPacketConnected

/- Lovasz.PacketBootstrap -/
section PartPacketBootstrap

/-! # The initial sparse connected subgraph at multiplier D -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

open SimpleGraph Lovasz.Unified Lovasz.Ten.Returns Filter Lovasz.Nine
variable {Γ : SimpleGraph V} {d k : ℝ}

/-- The graph D₀ needed for the blocks. Edge cost counts the two
orientations, so immediately dividing by two recovers the usual cut. -/
structure Backbone (Γ H : SimpleGraph V) (R : Weight V) (k : ℝ) : Prop where
  sub : H ≤ Γ
  connected : H.Connected
  degrees : ∀ x, k/2 ≤ ((H.neighborSet x).ncard : ℝ) ∧ ((H.neighborSet x).ncard : ℝ) ≤ 2*k
  cuts : ∀ f, Binary f → k*R.energy f ≤ edgeCost H f ∧ edgeCost H f ≤ 4*k*R.energy f

lemma backbone_of_cuts {H : SimpleGraph V} (good : Lovasz.Metric.Good Γ d R)
    (conn : Γ.Connected) (kp : 0 < k) (sub : H ≤ Γ)
    (bounds : ∀ f, Binary f → k*R.energy f ≤ edgeCost H f ∧ edgeCost H f ≤ 4*k*R.energy f) :
    Backbone Γ H R k := by
  refine ⟨sub,connected_of_cuts good conn kp (fun f b => (bounds f b).1),?_,bounds⟩
  intro x
  have h := bounds _ (sel_binary {x})
  rw [point_cost,point_energy good] at h
  constructor <;> linarith [h.1,h.2]

variable {U : Type} [Fintype U] {G : SimpleGraph U} {T : SimpleGraph V}
  {orig : Γ →g G} {B : Set U} {n b : ℕ}

/-- No class sampling is assumed. The only graph input is supplied by
the already proved large-degree preparation. -/
theorem backbone (prep : Seven.Prepared G Γ T orig B R n b)
    (A : Admissible n (scale n) (ambient n) k) :
    ∃ H, Backbone Γ H R k := by
  obtain ⟨σ,s⟩ := sides prep
  let L := fullLayer prep A.room s
  obtain ⟨x,r⟩ := L.rounded A prep.metric prep.low
  refine ⟨graph x s,backbone_of_cuts prep.metric prep.linked A.pos (graph_le x s prep.metric) ?_⟩
  intro f hf
  have bin : Binary (restrict univ f) := fun u => hf u.val
  have raw_eq : (ori R univ σ).energy L.weights.X (restrict univ f) = R.energy f := by
    have a := arc_energy s univ hf
    rw [inside,all_gap R hf] at a
    change (ori R univ σ).energy (raw R univ σ) (restrict univ f) = R.energy f
    linarith only [a]
  obtain ⟨l,h⟩ := L.cuts A r bin
  rw [raw_eq] at l h
  rw [edgeCost_eq, tv_binary _ _ bin]
  exact ⟨l,by linarith only [h]⟩

theorem eventually_backbone :
    ∀ᶠ n : ℕ in atTop, ∀ (U V : Type) [Fintype U] [Fintype V]
      (G : SimpleGraph U) (Γ T : SimpleGraph V) (orig : Γ →g G) (B : Set U)
      (R : Weight V) (b : ℕ), Seven.Prepared G Γ T orig B R n b →
      ∃ H, Backbone Γ H R (scale n) := by
  filter_upwards [eventually_admissible,eventually_ready] with n rate room
    U V fu fv G Γ T orig B R b prep
  exact backbone prep (rate _ le_rfl (le_self_pow₀ (by linarith [room.big]) (by decide)))

end Lovasz.Ten.Layers
end

end PartPacketBootstrap

/- Lovasz.PacketTwoCost -/
section PartPacketTwoCost

/-! # Controlling variation on all two-step pairs via the degree bound -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts
variable {V : Type} {H Γ : SimpleGraph V} {S : Finset V} {x y : V}

variable [Fintype V] {D : ℝ}

def leg (H : SimpleGraph V) (f : V → ℝ) (u v a : V) :=
  if H.Adj u a ∧ H.Adj a v then gap f u a else 0

omit [Fintype V] in
lemma leg_nn (H : SimpleGraph V) (f : V → ℝ) (u v a : V) :
    0 ≤ leg H f u v a := by
  unfold leg
  split
  · exact gap_nn _ _ _
  exact le_rfl

lemma leg_sum (H : SimpleGraph V) (f : V → ℝ) (u a : V) :
    ∑ v, leg H f u v a =
      ((H.neighborSet a).ncard:ℝ) * (if H.Adj u a then gap f u a else 0) := by
  have e : (↑(univ.filter (H.Adj a)) : Set V) = H.neighborSet a := by ext; simp
  by_cases h : H.Adj u a
  · rw [← e,Set.ncard_coe_finset]
    simp [leg,h,← sum_filter]
  simp [leg,h]

lemma leg_bound (deg : ∀ u, ((H.neighborSet u).ncard:ℝ) ≤ D) (f : V → ℝ) :
    (∑ u, ∑ v, ∑ a, leg H f u v a) ≤ D * edgeCost H f := by
  rw [edgeCost,Finset.mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm,Finset.mul_sum]
  simp only [leg_sum]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (deg a) ?_
  split
  · exact gap_nn _ _ _
  exact le_rfl

lemma two_gap (H : SimpleGraph V) (f : V → ℝ) (u v : V) :
    (if two H u v then gap f u v else 0) ≤ (∑ a, leg H f u v a) + ∑ a, leg H f v u a := by
  split
  · next h =>
    obtain ⟨a,l,r⟩ := h
    have w₁ := single_le_sum (f := leg H f u v) (fun b _ => leg_nn _ _ _ _ b) (mem_univ a)
    have w₂ := single_le_sum (f := leg H f v u) (fun b _ => leg_nn _ _ _ _ b) (mem_univ a)
    simp only [leg,l,r,and_self,ite_true] at w₁
    simp only [leg,r.symm,l.symm,and_self,ite_true,gap_swap f v a] at w₂
    exact (gap_trans f u a v).trans (add_le_add w₁ w₂)
  exact add_nonneg (sum_nonneg fun a _ => leg_nn _ _ _ _ a)
    (sum_nonneg fun a _ => leg_nn _ _ _ _ a)

lemma two_fuel (deg : ∀ u, ((H.neighborSet u).ncard:ℝ) ≤ D) (S : Finset V)
    (f : V → ℝ) : fuel (two H) S f ≤ 2*D * edgeCost H f := by
  have small (u v) : 0 ≤ if two H u v then gap f u v else 0 := by
    split
    · exact gap_nn _ _ _
    exact le_rfl
  calc
    _ ≤ fuel (two H) univ f := by
      unfold fuel
      refine le_trans (sum_le_sum (s := S) (fun u _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun v _ _ => small u v))) ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ =>
        sum_nonneg fun v _ => small u v
    _ ≤ ∑ u, ∑ v, ((∑ a, leg H f u v a) + ∑ a, leg H f v u a) :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => two_gap _ _ _ _
    _ ≤ _ := by
      simp only [sum_add_distrib]
      conv_lhs => rhs; rw [sum_comm]
      linarith only [leg_bound deg f]

end Lovasz.Ten.Layers
end

end PartPacketTwoCost

/- Lovasz.PacketBlocks -/
section PartPacketBlocks

/-! # The block geometry needed for the signed tests, at the actual scales -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} [Fintype V] {H Γ : SimpleGraph V} {A : Finset V} {R : Weight V}
  {D Λ : ℝ} {d h k : ℕ} {P : Finset (Finset V)} {T : Finset V}

/-- The exact block sizes, short pairs and cut costs needed in the
signed test. It is enough to pay a factor of D² in the construction. -/
structure Blocks (Γ : SimpleGraph V) (R : Weight V) (A : Finset V) (k : ℕ)
    (Λ : ℝ) (P : Finset (Finset V)) (T : Finset V) : Prop extends Tiles Γ A k P T where
  short : (↑(24*k:ℕ) : ℝ) ≤ Λ^10
  cost : ∀ f, Binary f → ∀ z, Within P z →
    ∑ x ∈ A, gap f x (z x) ≤ Λ^10 * R.energy f

lemma shore_size (conn : Γ.Connected) (regular : Regular Γ d)
    (dp : 0 < d) (s : shore Γ A) : d ≤ A.card := by
  have out : ∃ y, y ∉ A := by
    obtain ⟨x⟩ := conn.nonempty
    by_cases hx : x ∈ A
    · have h : 0 < (Γ.neighborSet x).ncard := by rwa [regular x]
      obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
      exact ⟨y,(s _ _ hy).mp hx⟩
    exact ⟨x,hx⟩
  obtain ⟨y,hy⟩ := out
  have sub : Γ.neighborSet y ⊆ (A : Set V) := by
    intro x h
    exact (s x y (show Γ.Adj y x from h).symm).mpr hy
  simpa only [regular y,Set.ncard_coe_finset] using Set.ncard_le_ncard sub

lemma Backbone.blocks (graph : Backbone Γ H R D) (r : Room d D Λ)
    (len : Length h k Λ) (s : shore Γ A) (size : d ≤ A.card) :
    ∃ P T, Blocks Γ R A k Λ P T := by
  have lp := r.lp
  have dp : 0 < D := by linarith [r.big]
  have kp : 0 < k := by
    exact_mod_cast lt_of_lt_of_le (show 0 < Λ^8 by positivity) len.lower
  have bound : k ≤ A.card := by
    have le : (k:ℝ) ≤ d := len.upper.trans r.block_fits
    exact le_trans (by exact_mod_cast le : k ≤ d) size
  obtain ⟨x,hx⟩ := card_pos.mp (kp.trans_le bound)
  have sh : shore H A := fun u v e => s u v (graph.sub e)
  obtain ⟨y,L,w,p,_,nd,eq,control⟩ := ordering (two_symm H)
    (shore_linked graph.connected sh) hx
  have ls : k ≤ L.length := by rwa [← List.toFinset_card_of_nodup nd,eq]
  obtain ⟨P,T,t,c⟩ := p.divide graph.sub nd kp ls
  rw [eq] at t c
  obtain ⟨short,budget⟩ := r.budget len.upper
  refine ⟨P,T,t,by exact_mod_cast short,fun f bin z hz => ?_⟩
  have h₀ := (le_add_of_nonneg_right (gap_nn f y x)).trans (control f)
  have h₁ := two_fuel (fun u => (graph.degrees u).2) A f
  have h₂ := (graph.cuts f bin).2
  calc
    _ ≤ 4*(k:ℝ)*w f := c f z hz
    _ ≤ 4*(k:ℝ) * (2*(2*D) * (4*D*R.energy f)) :=
      mul_le_mul_of_nonneg_left
        ((h₀.trans h₁).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) (by positivity)
    _ = 64*(k:ℝ)*D^2 * R.energy f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right budget (R.energy_nonneg f)

theorem eventually_blocks :
    ∀ᶠ n : ℕ in atTop, ∀ (U V : Type) [Fintype U] [Fintype V]
      (G : SimpleGraph U) (Γ J : SimpleGraph V) (orig : Γ →g G) (B : Set U)
      (R : Weight V) (b : ℕ), Seven.Prepared G Γ J orig B R n b →
      ∀ A, shore Γ A → ∀ h, 0 < h → h ≤ 2*qCount (scale n) →
      ∃ P T, Blocks Γ R A (blockSize h (ambient n)) (ambient n) P T := by
  filter_upwards [eventually_backbone,eventually_ready] with n base r U V fu fv
    G Γ J orig B R b prep A s h hp cap
  obtain ⟨H,graph⟩ := base _ _ _ _ _ _ _ _ _ prep
  have dp : 0 < n := by exact_mod_cast r.dp'
  exact graph.blocks r (r.block hp cap) s (shore_size prep.linked prep.degrees dp s)

end Lovasz.Ten.Layers
end

end PartPacketBlocks

/- Lovasz.PacketTotal -/
section PartPacketTotal

/-! # All local quotas sum to the required global quotas -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts
variable {V : Type} {H Γ : SimpleGraph V} {S : Finset V} {x y : V}
variable {P : Finset (Finset V)} {T A B C : Finset V} {k : ℕ}

variable {M : Type} [AddCommMonoid M]

lemma Tiles.sum (p : Tiles Γ A k P T) (g : V → M) :
    ∑ x ∈ A, g x = ∑ B ∈ P, ∑ x ∈ B, g x := by
  have eq : A = P.biUnion id := by
    ext x
    simp [p.cover]
  rw [eq]
  apply sum_biUnion
  intro B b C c ne
  exact disjoint_left.mpr fun x h l => ne (p.unique B b C c x h l)

lemma Tiles.total (p : Tiles Γ A k P T) :
    ∑ B ∈ P, B.card = A.card := by
  simpa using (p.sum (fun _ => (1:ℕ))).symm

lemma Tiles.remainder (p : Tiles Γ A k P T) {d : ℕ} (dv : d ∣ k) :
    A.card % d = T.card % d := by
  rw [← p.total,← add_sum_erase _ _ p.last]

  have dv' : d ∣ ∑ B ∈ P.erase T, B.card := by
    exact dvd_sum fun B h => by rw [p.full _ (mem_of_mem_erase h) (ne_of_mem_erase h)]; exact dv
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv',Nat.add_zero,Nat.mod_mod]

lemma Tiles.division (p : Tiles Γ A k P T) {d : ℕ} (dp : 0 < d) (dv : d ∣ k) :
    ∑ B ∈ P, B.card / d = A.card / d := by
  have eq : ∑ B ∈ P, B.card % d = T.card % d := by
    refine sum_eq_single_of_mem T p.last ?_
    intro B b ne
    rw [p.full _ b ne,Nat.mod_eq_zero_of_dvd dv]
  apply Nat.eq_of_mul_eq_mul_left dp
  have a : d * (∑ B ∈ P, B.card/d) + T.card%d = A.card := by
    rw [← eq,mul_sum,← sum_add_distrib]
    simp only [Nat.div_add_mod,p.total]
  have e := Nat.div_add_mod A.card d
  rw [p.remainder dv] at e
  exact Nat.add_right_cancel (a.trans e.symm)

open Roles
variable {b q : ℕ}

lemma Tiles.counts (p : Tiles Γ A k P T) (dp : 0 < b*q) (dv : b*q ∣ k)
    (j i : Fin q) :
    ∑ B ∈ P, count b j B.card i = count b j A.card i := by
  simp only [count,sum_add_distrib,p.division dp dv,p.remainder dv]
  congr 1
  refine sum_eq_single_of_mem T p.last ?_
  intro B h ne
  simp [p.full _ h ne,Nat.mod_eq_zero_of_dvd dv]

lemma Tiles.missed (p : Tiles Γ A k P T) (dv : b*q ∣ k) :
    ∑ B ∈ P, Roles.missed b q B.card = A.card % b := by
  rw [← missing b q A.card]
  unfold Roles.missed
  rw [p.remainder dv]
  refine sum_eq_single_of_mem T p.last ?_
  intro B h ne
  simp [p.full _ h ne,Nat.mod_eq_zero_of_dvd dv]

lemma Tiles.seats (p : Tiles Γ A k P T) (dp : 0 < b*q) (dv : b*q ∣ k)
    (j : Fin q) (I : Finset (Fin q)) :
    ∑ B ∈ P, Roles.seats b j B.card I = Roles.seats b j A.card I := by
  unfold Roles.seats
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => p.counts dp dv _ _

end Lovasz.Ten.Layers
end

end PartPacketTotal

/- Lovasz.PacketCell -/
section PartPacketCell

/-! # Naming the block of a location and selecting a common anchor -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts
variable {V : Type} {H Γ : SimpleGraph V} {S : Finset V} {x y : V}
variable {P : Finset (Finset V)} {T A B C : Finset V} {k : ℕ}

namespace Tiles
variable (p : Tiles Γ A k P T)

lemma locate (p : Tiles Γ A k P T) (x : V) : ∃ B ∈ P, x ∈ A → x ∈ B := by
  by_cases h : x ∈ A
  · obtain ⟨B,b,m⟩ := (p.cover _).mp h
    exact ⟨B,b,fun _ => m⟩
  exact ⟨T,p.last,fun a => (h a).elim⟩

def cell (p : Tiles Γ A k P T) (x : V) : Finset V := (p.locate x).choose

lemma member (x : V) : p.cell x ∈ P := (p.locate x).choose_spec.1

lemma belongs (hx : x ∈ A) : x ∈ p.cell x := (p.locate x).choose_spec.2 hx

lemma cell_eq (b : B ∈ P) (h : x ∈ B) : p.cell x = B :=
  p.unique _ (p.member x) B b x (p.belongs (p.sub b h)) h

lemma fiber (b : B ∈ P) : A.filter (fun x => p.cell x = B) = B := by
  ext x
  rw [mem_filter]
  exact ⟨fun ⟨a,e⟩ => e ▸ p.belongs a,fun h => ⟨p.sub b h,p.cell_eq b h⟩⟩

lemma nonempty (kp : 0 < k) (x : V) : (p.cell x).Nonempty :=
  card_pos.mp (kp.trans_le (p.size _ (p.member x)).1)

def anchor (p : Tiles Γ A k P T) (kp : 0 < k) (x : V) :=
  (p.nonempty kp x).choose

lemma anchor_mem (kp : 0 < k) (x : V) : p.anchor kp x ∈ p.cell x :=
  (p.nonempty kp x).choose_spec

lemma anchors (kp : 0 < k) : Within P (p.anchor kp) := by
  intro B b x h
  rw [← p.cell_eq b h]
  exact p.anchor_mem kp x

lemma constant (kp : 0 < k) (b : B ∈ P) (a : x ∈ B) (c : y ∈ B) :
    p.anchor kp x = p.anchor kp y := by
  have eq := (p.cell_eq b a).trans (p.cell_eq b c).symm
  unfold anchor
  exact congrArg (fun s : {u : Finset V // u.Nonempty} => s.property.choose)
    (Subtype.ext eq : (⟨p.cell x,p.nonempty kp x⟩ : {u : Finset V // u.Nonempty}) =
      ⟨p.cell y,p.nonempty kp y⟩)

lemma anchor_fiber (kp : 0 < k) (ha : x ∈ A) :
    A.filter (fun y => p.anchor kp y = p.anchor kp x) = p.cell x := by
  ext y
  rw [mem_filter]
  constructor
  · rintro ⟨a,e⟩
    have u := p.anchor_mem kp y
    rw [e] at u
    rw [← p.unique _ (p.member y) _ (p.member x) _ u (p.anchor_mem kp x)]
    exact p.belongs a
  exact fun hy => ⟨p.sub (p.member x) hy,p.constant kp (p.member x) hy (p.belongs ha)⟩

end Tiles

end Lovasz.Ten.Layers
end

end PartPacketCell

/- Lovasz.PacketBalance -/
section PartPacketBalance

/-! # Total absolute error per shore and the mean of each union -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts
variable {V : Type} {H Γ : SimpleGraph V} {S : Finset V} {x y : V}
variable {P : Finset (Finset V)} {T A B C : Finset V} {k : ℕ}

open Roles
variable {b q : ℕ} {j : Fin q} {I : Finset (Fin q)}

namespace Tiles
variable (p : Tiles Γ A k P T)

def prob (p : Tiles Γ A k P T) (b : ℕ) (j : Fin q) (I : Finset (Fin q)) (x : V) :=
  rate b j I (p.cell x).card

lemma prob_sum (kp : 0 < k) (d : B ∈ P) :
    ∑ x ∈ B, p.prob b j I x = (Roles.seats b j B.card I:ℝ) := by
  have pos : (0:ℝ) < B.card := by exact_mod_cast kp.trans_le (p.size _ d).1
  calc
    _ = ∑ _ ∈ B, rate b j I B.card := sum_congr rfl fun x h => by
      rw [prob,p.cell_eq d h]
    _ = _ := by rw [sum_const,nsmul_eq_mul,rate,mul_div_cancel₀ _ pos.ne']

lemma mean (kp : 0 < k) (dp : 0 < b*q) (dv : b*q ∣ k) :
    ∑ x ∈ A, p.prob b j I x = (Roles.seats b j A.card I:ℝ) := by
  rw [p.sum,← p.seats dp dv j I,Nat.cast_sum]
  exact sum_congr rfl fun _ d => p.prob_sum kp d

lemma cell_error (kp : 0 < k) (d : B ∈ P) :
    ∑ x ∈ B, |p.prob b j I x - ideal b I| =
      |(Roles.seats b j B.card I:ℝ) - ideal b I * B.card| := by
  have pos : (0:ℝ) < B.card := by exact_mod_cast kp.trans_le (p.size _ d).1
  calc
    _ = ∑ _ ∈ B, |rate b j I B.card - ideal b I| := sum_congr rfl fun x h => by
      rw [prob,p.cell_eq d h]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm,← abs_of_pos pos,← abs_mul,sub_mul,
        rate,div_mul_cancel₀ _ pos.ne',abs_of_pos pos]

lemma deviation (kp : 0 < k) (dp : 0 < b*q) (dv : b*q ∣ k) :
    ∑ x ∈ A, |p.prob b j I x - ideal b I| ≤ ↑(b*q) := by
  rw [p.sum,sum_eq_single_of_mem T p.last,p.cell_error kp p.last]
  · exact rounding dp j I T.card
  intro B d ne
  rw [p.cell_error kp d,p.full _ d ne,uniform dp dv,sub_self,abs_zero]

lemma total_error (kp : 0 < k) (dp : 0 < b*q) (dv : b*q ∣ k) :
    ∑ x ∈ A, |p.prob b j I x - rate b j I A.card| ≤ 2 * ↑(b*q) := by
  have pos : 0 < A.card := kp.trans_le ((p.size _ p.last).1.trans (card_le_card (p.sub p.last)))
  calc
    _ ≤ ∑ x ∈ A, (|p.prob b j I x - ideal b I| + |ideal b I - rate b j I A.card|) :=
      sum_le_sum fun _ _ => abs_sub_le _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,abs_sub_comm (ideal b I),mul_comm,
        two_mul]
      exact add_le_add (p.deviation kp dp dv) (rate_error dp j I pos)

end Tiles

end Lovasz.Ten.Layers
end

end PartPacketBalance

/- Lovasz.PacketSlack -/
section PartPacketSlack

/-! # Absorbing all marginal and without-replacement errors at the required exponent -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter
variable {d D Λ t : ℝ} {h k n : ℕ}

namespace Length
variable (len : Length h k Λ)
include len

lemma role_le : 16*(h:ℝ) ≤ Λ := by
  have a : 1 ≤ (h:ℝ) := by exact_mod_cast len.roles
  linarith only [le_self_pow₀ a (by decide : (3:ℕ) ≠ 0),len.narrow]

lemma lp : 0 < Λ := by
  have a : 0 < (h:ℝ) := by exact_mod_cast len.roles
  linarith only [a,len.role_le]

lemma kp : 0 < k := by
  have lp := len.lp
  exact_mod_cast lt_of_lt_of_le (show 0 < Λ^8 by positivity) len.lower

lemma slack (kn : k ≤ n) :
    (h:ℝ) ≤ (1/Λ^7 / 16) * n := by
  have np : (k:ℝ) ≤ n := by exact_mod_cast kn
  have lp := len.lp
  rw [div_mul_eq_mul_div,one_div,inv_mul_eq_div,le_div_iff₀ (by norm_num),
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ Λ * Λ^7 := mul_le_mul_of_nonneg_right (by linarith only [len.role_le]) (by positivity)
    _ = Λ^8 := (pow_succ' _ 7).symm
    _ ≤ _ := len.lower.trans np

lemma diagonal (kn : k ≤ n) : 1/(n:ℝ) ≤ 1/Λ^7 / 16 := by
  have np : (0:ℝ) < n := by exact_mod_cast len.kp.trans_le kn
  rw [div_le_iff₀ np]
  exact le_trans (by exact_mod_cast len.roles : 1 ≤ (h:ℝ)) (len.slack kn)

lemma total (r : Room d D Λ) : 4*(h:ℝ) ≤ 1/Λ^7*d^(1/5:ℝ) := by
  have lp := len.lp
  have dp := r.dp'
  have eq : Λ ≤ 1/Λ^7*d^(1/5:ℝ) := by
    apply (Real.log_le_log_iff lp (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),one_div,log_inv,Real.log_pow,
      Real.log_rpow r.dp']
    push_cast
    linarith only [r.ratio,r.lg]
  linarith only [eq,lp,len.role_le]

end Length

lemma Room.accuracy (r : Room d D Λ) (w : 1/Λ ≤ t) :
    1/Λ^7 ≤ t ∧ 1/Λ^7 ≤ t^2/2 := by
  have lp := r.lp
  have up := pow_le_pow_right₀ r.one (by decide : 3 ≤ 7)
  have u : 2*Λ^2 ≤ Λ^7 := by
    refine le_trans ?_ up
    rw [pow_succ' Λ 2]
    exact mul_le_mul_of_nonneg_right (by linarith [r.large]) (by positivity)
  constructor
  · exact (one_div_le_one_div_of_le lp (le_self_pow₀ r.one (by decide))).trans w
  have z : 1 / Λ^2 ≤ t^2 := by
    simpa only [div_pow,one_pow] using pow_le_pow_left₀ (by positivity) w 2
  refine (one_div_le_one_div_of_le (by positivity) u).trans ?_
  rw [mul_comm,← div_div]
  exact div_le_div_of_nonneg_right z (by norm_num)

end Lovasz.Ten.Layers
end

end PartPacketSlack

/- Lovasz.PacketPrecision -/
section PartPacketPrecision

/-! # One common error and a lower bound on the density of nonempty unions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter
variable {d D Λ t : ℝ} {h k n : ℕ}

open Roles
variable {q b m : ℕ} {j : Fin q} {L : Finset (Fin q)}

lemma local_rate (len : Length (b*q) k Λ) (kn : k ≤ n) :
    |rate b j L n - ideal b L| ≤ 1/Λ^7 / 16 := by
  have pos : (0:ℝ) < n := by exact_mod_cast len.kp.trans_le kn
  exact le_of_mul_le_mul_right
    ((rate_error len.roles j L (len.kp.trans_le kn)).trans (len.slack kn)) pos

lemma close_rates (len : Length (b*q) k Λ) (kn : k ≤ n) (km : k ≤ m) :
    |rate b j L n - rate b j L m| ≤ 1/Λ^7 / 8 := by
  refine (abs_sub_le _ (ideal b L) _).trans ?_
  rw [abs_sub_comm (ideal b L)]
  linarith only [local_rate (j := j) (L := L) len kn,local_rate (j := j) (L := L) len km]

lemma rate_width (r : Room d D Λ) (len : Length (b*q) k Λ) (kn : k ≤ n)
    (cap : b*q ≤ 2*q) (ne : L.Nonempty) :
    1/(4*(q:ℝ)) ≤ rate b j L n := by
  have hp := len.roles
  have pos : 0 < (↑(b*q):ℝ) := by exact_mod_cast hp
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have first : 1 / (2*(q:ℝ)) ≤ ideal b L := by
    refine le_trans (one_div_le_one_div_of_le pos (by exact_mod_cast cap :
      (↑(b*q):ℝ) ≤ 2*(q:ℝ))) ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_pos.mpr ne) pos.le
  have ql : q ≤ b*q := Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hp)
  have l : 4*(q:ℝ) ≤ Λ := by
    linarith only [len.role_le,show (q:ℝ) ≤ ↑(b*q) by exact_mod_cast ql,qp]
  have small := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 4*q)
    (l.trans (le_self_pow₀ r.one (by decide : (7:ℕ) ≠ 0)))
  have e : 1 / (2*(q:ℝ)) = 2*(1/(4*(q:ℝ))) := by field_simp; ring
  linarith only [first,small,e,(abs_le.mp (local_rate (j := j) (L := L) len kn)).1,
    show (0:ℝ) ≤ 1/(4*(q:ℝ)) by positivity]

lemma joint_close {x y p ε : ℝ}
    (hx : |x-t| ≤ ε / 8) (hy : |y-t| ≤ ε / 8)
    (xunit : 0 ≤ x ∧ x ≤ 1) (tu : 0 ≤ t ∧ t ≤ 1) (hp : |p - x*y| ≤ ε / 16) :
    |p - t^2| ≤ ε := by
  have x' := mul_le_of_le_one_left (abs_nonneg (y-t)) xunit.2
  have y' := mul_le_of_le_one_left (abs_nonneg (x-t)) tu.2
  have c : |x*y-t^2| ≤ x*|y-t| + t*|x-t| := by
    rw [show x*y-t^2 = x*(y-t)+t*(x-t) by ring]
    simpa only [abs_mul,abs_of_nonneg xunit.1,abs_of_nonneg tu.1] using
      abs_add_le (x*(y-t)) (t*(x-t))
  linarith only [abs_sub_le p (x*y) (t^2),c,hp,hx,hy,x',y',abs_nonneg (x-t)]

end Lovasz.Ten.Layers
end

end PartPacketPrecision

/- Lovasz.PacketView -/
section PartPacketView

/-! # A permutation viewed on a shore, with its local counts and means -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}

/-- Each block on a shore is a copy of a single permutation space.
Different shores may see the same space, with different tags. -/
structure View (Γ : SimpleGraph V) (R : Weight V) (A : Finset V) (k : ℕ)
    (Λ : ℝ) (p : Address V X b) where
  parts : Finset (Finset V)
  last : Finset V
  blocks : Blocks Γ R A k Λ parts last
  copy : ∀ B ∈ parts, ∃ (i : I) (a : Fin b) (e : ↥B ≃ X i),
    ∀ x : ↥B, p.slot x = ⟨i,e x⟩ ∧ p.tag x = a

namespace View
variable (v : View Γ R A k Λ p)
include v

omit [∀ i, Fintype (X i)] in
lemma size : k ≤ A.card := by
  exact (v.blocks.size _ v.blocks.last).1.trans (card_le_card (v.blocks.sub v.blocks.last))

lemma block_card (b : B ∈ v.parts) (m : x ∈ B) :
    Fintype.card (X (p.slot x).1) = B.card := by
  obtain ⟨i,_,e,h⟩ := v.copy B b
  rw [(h ⟨x,m⟩).1]
  exact (Fintype.card_congr e).symm.trans (Fintype.card_coe B)

lemma length (m : x ∈ A) : k ≤ Fintype.card (X (p.slot x).1) := by
  obtain ⟨B,h,l⟩ := (v.blocks.cover x).mp m
  rw [v.block_card h l]
  exact (v.blocks.size B h).1

lemma block_sum (j : Fin q) (eq : ∀ x ∈ A, J x = L) (h : B ∈ v.parts)
    (s : Draw X) : ∑ x ∈ B, p.mark j J x s = (seats b j B.card L:ℝ) := by
  obtain ⟨i,a,e,r⟩ := v.copy B h
  let U := eligible j a L (X i)
  rw [sum_subtype B (fun _ => Iff.rfl)]
  calc
    _ = ∑ x : ↥B, sel U ((e.trans (s i)) x) := by
      refine sum_congr rfl fun x _ => ?_
      unfold Address.mark
      rw [eq x (v.blocks.sub h x.property),(r x).1,(r x).2]
      rfl
    _ = (U.card:ℝ) := by
      rw [Equiv.sum_comp]
      simpa using sum_sel U (fun _ => 1)
    _ = _ := by
      have c := (Fintype.card_congr e).symm.trans (Fintype.card_coe B)
      unfold U
      rw [eligible_card,c]

lemma exact_count (len : Length (b*q) k Λ) (j : Fin q) (eq : ∀ x ∈ A, J x = L)
    (s : Draw X) : ∑ x ∈ A, sel (p.pick j J s) x = (seats b j A.card L:ℝ) := by
  simp only [Address.label]
  rw [v.blocks.sum,← v.blocks.seats len.roles len.divides j L,Nat.cast_sum]
  exact sum_congr rfl fun _ h => v.block_sum j eq h s

variable [Fintype I]

lemma expect (eq : ∀ x ∈ A, J x = L) (j : Fin q) (hx : x ∈ A) :
    avg (p.mark j J x) = v.blocks.toTiles.prob b j L x := by
  rw [Address.mean,eq x hx,v.block_card (v.blocks.member x) (v.blocks.belongs hx)]
  rfl

lemma block_mean (len : Length (b*q) k Λ) (j : Fin q) (eq : ∀ x ∈ A, J x = L)
    (h : B ∈ v.parts) : ∑ x ∈ B, avg (p.mark j J x) = (seats b j B.card L:ℝ) := by
  exact (sum_congr rfl (fun _ l => v.expect eq j (v.blocks.sub h l))).trans
    (v.blocks.prob_sum len.kp h)

lemma total_error (len : Length (b*q) k Λ) (j : Fin q) (eq : ∀ x ∈ A, J x = L) :
    ∑ x ∈ A, |avg (p.mark j J x)-rate b j L A.card| ≤ 2 * ↑(b*q) := by
  refine le_trans ?_ (v.blocks.total_error (j := j) (I := L) len.kp len.roles len.divides)
  exact sum_le_sum fun _ h => by rw [v.expect eq j h]

end View

end Lovasz.Ten.Layers
end

end PartPacketView

/- Lovasz.PacketCenter -/
section PartPacketCenter

/-! # Exact cancellation on anchor fibers and zero total bias on each shore -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}

namespace View
variable (v : View Γ R A k Λ p)

def root (v : View Γ R A k Λ p) (kp : 0 < k) := v.blocks.toTiles.anchor kp

include v

lemma centered (len : Length (b*q) k Λ) (j : Fin q) (eq : ∀ x ∈ A, J x = L)
    (s : Draw X) {z : V → V} (hz : ∀ x ∈ A, z x = v.root len.kp x)
    (y : V) :
    ∑ x ∈ A, (if z x = y then p.mark j J x s - avg (p.mark j J x) else 0) = 0 := by
  rw [v.blocks.sum]
  refine sum_eq_zero fun B d => ?_
  obtain ⟨x,hx⟩ := card_pos.mp (len.kp.trans_le (v.blocks.size _ d).1)
  have same (u) (m : u ∈ B) : z u = z x :=
    (hz u (v.blocks.sub d m)).trans ((v.blocks.constant len.kp d m hx).trans
      (hz x (v.blocks.sub d hx)).symm)
  by_cases e : z x = y
  · calc
      _ = ∑ u ∈ B, (p.mark j J u s - avg (p.mark j J u)) :=
        sum_congr rfl fun u m => by simp [same u m,e]
      _ = 0 := by rw [sum_sub_distrib,v.block_sum j eq d s,v.block_mean len j eq d,sub_self]
  exact sum_eq_zero fun u m => by simp [same u m,e]

lemma unbiased (len : Length (b*q) k Λ) (j : Fin q) (eq : ∀ x ∈ A, J x = L) :
    ∑ x ∈ A, (avg (p.mark j J x) - rate b j L A.card) = 0 := by
  have pos : (0:ℝ) < A.card := by exact_mod_cast len.kp.trans_le v.size
  have m : ∑ x ∈ A, avg (p.mark j J x) = (seats b j A.card L:ℝ) := by
    rw [v.blocks.sum,← v.blocks.seats len.roles len.divides j L,Nat.cast_sum]
    exact sum_congr rfl fun _ d => v.block_mean len j eq d
  rw [sum_sub_distrib,m,sum_const,nsmul_eq_mul,rate,mul_div_cancel₀ _ pos.ne',sub_self]
end View

end Lovasz.Ten.Layers
end

end PartPacketCenter

/- Lovasz.PacketTable -/
section PartPacketTable

/-! # Two shores with distinct or shared blocks, and original identities -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] 
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}

/-- The shores use independent permutation spaces in the bipartite
case and share them in the double cover. -/
structure Table (R : Weight V) (orig : Γ →g G) (A : Finset V)
    (k : ℕ) (Λ : ℝ) (p : Address V X b) where
  left : View Γ R A k Λ p
  right : View Γ R Aᶜ k Λ p
  side : shore Γ A
  equal : A.card = Aᶜ.card
  same : ∀ x y, p.slot x = p.slot y ↔ orig x = orig y
  apart : ∀ x y, Γ.Adj x y → (p.slot x).1 = (p.slot y).1 → p.tag x ≠ p.tag y
  inject : ∀ x y, p.slot x = p.slot y → p.tag x = p.tag y → x = y

def signs (A : Finset V) (x : V) : ℝ := if x ∈ A then 1 else -1

def lists (A : Finset V) (L M : Finset (Fin q)) (x : V) :=
  if x ∈ A then L else M

omit [Fintype V] in
lemma positive_list (A : Finset V) (L M : Finset (Fin q)) :
    ∀ x ∈ A, lists A L M x = L := by
  intro x h
  simp [lists,h]

lemma negative_list (A : Finset V) (L M : Finset (Fin q)) :
    ∀ x ∈ Aᶜ, lists A L M x = M := by
  intro x h
  simp [lists,mem_compl.mp h]

namespace Table
variable (z : Table R orig A k Λ p)

def anchor (z : Table R orig A k Λ p) (kp : 0 < k) (x : V) :=
  if x ∈ A then z.left.root kp x else z.right.root kp x

include z

lemma known (h : Γ.Adj x y) : p.slot x ≠ p.slot y :=
  fun e => (orig.map_rel h).ne ((z.same _ _).mp e)

lemma sides (w : Lovasz.Metric.OnGraph Γ R) : Sides R (signs A) := by
  refine ⟨fun x => ?_,fun x y h => ?_⟩
  · unfold signs
    split <;> simp
  have adj : Γ.Adj x y := Classical.byContradiction fun no => h.ne' (w x y no)
  simp only [signs,z.side _ _ adj]
  by_cases a : y ∈ A <;> simp [a]

variable [∀ i, Fintype (X i)]

lemma length (x : V) : k ≤ Fintype.card (X (p.slot x).1) := by
  by_cases h : x ∈ A
  · exact z.left.length h
  exact z.right.length (mem_compl.mpr h)

end Table

end Lovasz.Ten.Layers
end

end PartPacketTable

/- Lovasz.PacketBias -/
section PartPacketBias

/-! # Exact signed balance and small errors, including edges in shared blocks -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}

namespace Table

variable (z : Table R orig A k Λ p) (len : Length (b*q) k Λ)
  (lm : rate b j L A.card = t) (rm : rate b j M Aᶜ.card = t)

include z len lm rm

lemma bias (x : V) :
    |avg (p.mark j (lists A L M) x)-t| ≤ 1/Λ^7 / 8 := by
  rw [Address.mean]
  by_cases h : x ∈ A
  · rw [positive_list A L M x h,← lm]
    exact close_rates len (z.length x) z.left.size
  rw [negative_list A L M x (mem_compl.mpr h),← rm]
  exact close_rates len (z.length x) z.right.size

lemma error :
    ∑ x, |avg (p.mark j (lists A L M) x)-t| ≤ 4 * ↑(b*q) := by
  rw [← sum_add_sum_compl A]
  have l := z.left.total_error len j (positive_list A L M)
  have r := z.right.total_error len j (negative_list A L M)
  rw [lm] at l
  rw [rm] at r
  exact (add_le_add l r).trans (by linarith)

lemma balanced :
    ∑ x, signs A x * (avg (p.mark j (lists A L M) x)-t) = 0 := by
  have l := z.left.unbiased len j (positive_list A L M)
  have r := z.right.unbiased len j (negative_list A L M)
  rw [lm] at l
  rw [rm] at r
  rw [← sum_add_sum_compl A]
  convert congrArg₂ (·+·) l (congrArg Neg.neg r) using 1
  · rw [← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun x h => by simp [signs,h]
    exact sum_congr rfl fun x h => by simp [signs,mem_compl.mp h]
  simp

lemma edge_bias (w : Lovasz.Metric.OnGraph Γ R) (h : 0 < R.w x y) :
    |avg (fun s => p.mark j (lists A L M) x s * p.mark j (lists A L M) y s) - t^2| ≤
      1/Λ^7 := by
  have e : Γ.Adj x y := Classical.byContradiction fun no => h.ne' (w x y no)
  have bp : 0 < b := Nat.pos_of_mul_pos_right len.roles
  refine joint_close (z.bias len lm rm x) (z.bias len lm rm y) ?_ ?_ ?_
  · rw [Address.mean]
    exact rate_unit bp j _ _
  · rw [← lm]
    exact rate_unit bp j _ _
  exact (signal_pair (z.known e) (z.apart x y e)).trans (len.diagonal (z.length x))

end Table

end Lovasz.Ten.Layers
end

end PartPacketBias

/- Lovasz.PacketAnchor -/
section PartPacketAnchor

/-! # The centering identity on the two shores for every outcome -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}

namespace Table
variable (z : Table R orig A k Λ p)

lemma signed_split (A : Finset V) (f : V → ℝ) :
    ∑ x, signs A x * f x = (∑ x ∈ A, f x) - ∑ x ∈ Aᶜ, f x := by
  rw [← sum_add_sum_compl A,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun x h => by simp [signs,h]
  exact sum_congr rfl fun x h => by simp [signs,mem_compl.mp h]

include z

lemma center (len : Length (b*q) k Λ) (j : Fin q) (L M : Finset (Fin q))
    (s : Draw X) (y : V) :
    ∑ x ∈ univ.filter (fun x => z.anchor len.kp x = y),
      signs A x * (sel (p.pick j (lists A L M) s) x - avg (p.mark j (lists A L M) x)) = 0 := by
  have l := z.left.centered len j (positive_list A L M) s (z := z.anchor len.kp)
    (fun x h => by simp [anchor,h]) y
  have r := z.right.centered len j (negative_list A L M) s (z := z.anchor len.kp)
    (fun x h => by simp [anchor,mem_compl.mp h]) y
  simp only [Address.label,sum_filter]
  have eq' (a b : ℝ) (p : Prop) [Decidable p] :
      (if p then a*b else 0) = a*(if p then b else 0) := by split <;> simp
  simp_rw [eq']
  rw [signed_split,l,r,sub_zero]

end Table

end Lovasz.Ten.Layers
end

end PartPacketAnchor

/- Lovasz.PacketExpected -/
section PartPacketExpected

/-! # The actual product expectations supply the layer inputs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}

namespace Table
variable (z : Table R orig A k Λ p) (len : Length (b*q) k Λ)
  (lm : rate b j L A.card = t) (rm : rate b j M Aᶜ.card = t)
  (room : Room d D Λ) (w : Lovasz.Metric.OnGraph Γ R) (width : 1/Λ ≤ t)

include z len lm rm room w width in
lemma estimates :
    (∀ x, avg (p.mark j (lists A L M) x) ≤ 2*t) ∧
    ∀ x y, 0 < R.w x y →
      let a := avg (fun s => p.mark j (lists A L M) x s * p.mark j (lists A L M) y s)
      t^2/4 ≤ a ∧ a ≤ 4*t^2 := by
  obtain ⟨a,b⟩ := room.accuracy width
  have lp := room.lp
  constructor
  · intro x
    linarith only [a,(abs_le.mp (z.bias len lm rm x)).2,show 0 ≤ 1/Λ^7 by positivity]
  intro x y h
  have e := abs_le.mp (z.edge_bias len lm rm w h)
  constructor <;> linarith only [e.1,e.2,b,sq_nonneg t]

def means (z : Table R orig A k Λ p) (len : Length (b*q) k Λ)
    (lm : rate b j L A.card = t) (rm : rate b j M Aᶜ.card = t)
    (room : Room d D Λ) (w : Lovasz.Metric.OnGraph Γ R) (width : 1/Λ ≤ t) :
    Means R t where
  one x := avg (p.mark j (lists A L M) x)
  pair x y := avg (fun s => p.mark j (lists A L M) x s * p.mark j (lists A L M) y s)
  one_nn _ := Lovasz.Sample.E_nn (valid X) (fun _ => sel_nn _ _)
  one_le := (z.estimates len lm rm room w width).1
  pair_nn _ _ := Lovasz.Sample.E_nn (valid X)
    (fun _ => mul_nonneg (sel_nn _ _) (sel_nn _ _))
  lower x y h := ((z.estimates len lm rm room w width).2 x y h).1
  upper x y h := ((z.estimates len lm rm room w width).2 x y h).2

include z len lm rm room w width in
theorem accuracy (s : Draw X)
    (rows : ∀ x, |R.mass x (p.pick j (lists A L M) s) - t| ≤ 1/Λ^7) :
    Accuracy R (p.pick j (lists A L M) s) t (z.means len lm rm room w width)
      d (1/Λ^7) (signs A) := by
  have lp := room.lp
  refine ⟨by positivity,rows,fun x => ?_,(z.error len lm rm).trans (len.total room),
    fun _ _ h => z.edge_bias len lm rm w h,z.balanced len lm rm⟩
  exact (z.bias len lm rm x).trans (by linarith only [show 0 ≤ 1/Λ^7 by positivity])

end Table

end Lovasz.Ten.Layers
end

end PartPacketExpected

/- Lovasz.PacketRealized -/
section PartPacketRealized

/-! # Reducing the entire balanced-layer conclusion to tests on concrete permutations -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}

namespace Address

def first (p : Address V X b) (j : Fin q) (J : V → Finset (Fin q)) (x : V) :=
  avg (p.mark j J x)

def second (p : Address V X b) (j : Fin q) (J : V → Finset (Fin q)) (x y : V) :=
  avg (fun s => p.mark j J x s * p.mark j J y s)

end Address

/-- What remains to impose on a single draw. No expectation, size,
normalization or centering hypotheses occur here. -/
structure Checks (R : Weight V) (A : Finset V) (p : Address V X b)
    (j : Fin q) (J : V → Finset (Fin q)) (s : Draw X) (z : V → V)
    {C : Type} (c : V → C) (t Λ : ℝ) : Prop where
  color : Colors R c t
  rows : ∀ x, |R.mass x (p.pick j J s) - t| ≤ 1/Λ^7
  full : Controlled R (both (p.pick j J s)) (p.second j J) (free R) (1/Λ^120)
  joint : Controlled R (both (p.pick j J s)) (p.second j J)
    (thin R (p.pick j J s) c) (1/Λ^120)
  single : Controlled R (fun x _ => sel (p.pick j J s) x) (fun x _ => p.first j J x)
    (thin R (p.pick j J s) c) (1/Λ^120)
  vertices : ∀ f, Binary f →
    |∑ x, signs A x * (sel (p.pick j J s) x-p.first j J x) *
      (R.avg f x-R.avg f (z x))| ≤ 1/Λ^7 * R.energy f
  edges : ∀ f, Binary f →
    |toll R (fun x y => both (p.pick j J s) x y - p.second j J x y)
      (gradient (signs A) (R.avg f))| ≤ 1/Λ^7 * R.energy f

variable [Fintype U] {T : SimpleGraph V} {Z : Set U} {n : ℕ} {C : Type} {c : V → C}

theorem Table.realized (prep : Seven.Prepared G Γ T orig Z R d n)
    (z : Table R orig A k (ambient d) p) (r : Room d (scale d) (ambient d))
    (len : Length (b*q) k (ambient d)) (cap : b*q ≤ 2*q)
    (num : q = qCount (scale d)) (ne : L.Nonempty)
    (lm : rate b j L A.card = t) (rm : rate b j M Aᶜ.card = t)
    (s : Draw X)
    (test : Checks R A p j (lists A L M) s (z.anchor len.kp) c t (ambient d)) :
    Nonempty (Layer R (p.pick j (lists A L M) s) (signs A)
      Z.ncard d (scale d) (ambient d) t) := by
  have w := rate_width (j := j) r len z.left.size cap ne
  rw [lm] at w
  have width : 1/(4*(qCount (scale d):ℝ)) ≤ t := by rwa [← num]
  have ts := (rate_unit (Nat.pos_of_mul_pos_right len.roles) j L A.card).2
  rw [lm] at ts
  have a := z.accuracy len lm rm r prep.metric.supp (r.width width) s test.rows
  exact layer prep r rfl (z.sides prep.metric.supp) width ts test.color a
    ⟨test.full,test.joint,test.single⟩
    (z := z.anchor len.kp) ⟨z.center len j L M s,test.vertices,test.edges⟩

end Lovasz.Ten.Layers
end

end PartPacketRealized

/- Lovasz.PacketFrequent -/
section PartPacketFrequent

/-! # The simple walk and frequent-edge walk meet the same entry bound -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V]  
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
open Lovasz.Metric
variable {T : SimpleGraph V} {n m : ℕ} {Z : Set U}

lemma Room.large_degree (r : Room d (scale d) Λ) (lower : (d:ℝ) ≤ Six.factor d * m) :
    Λ^5000 ≤ (m:ℝ) := by
  have fp := Six.factor_pos d
  have dp := r.dp'
  have lp := r.lp
  have h : Six.factor d * Λ^5000 ≤ (d:ℝ) := by
    apply (Real.log_le_log_iff (by positivity) dp).mp
    rw [Real.log_mul fp.ne' (by positivity),Six.factor,Real.log_pow,Real.log_pow]
    push_cast
    linarith only [r.lg,r.wide,r.ratio]
  exact le_of_mul_le_mul_left (h.trans lower) fp

lemma uniform_entry (u : Uniform T W m) (big : Λ^5000 ≤ (m:ℝ)) (lp : 0 < Λ) :
    ∀ x y, W.w x y ≤ maxEntry Λ := by
  intro x y
  by_cases e : T.Adj x y
  · rw [u.edge _ _ e]
    exact one_div_le_one_div_of_le (by positivity) big
  rw [u.supp _ _ e]
  unfold maxEntry
  positivity

/-- The factor d/D^500 of the frequent-edge lemma is sufficient, even
if the frequent graph is disconnected. -/
theorem walks (prep : Seven.Prepared G Γ T orig Z R d n) (r : Room d (scale d) Λ) :
    ∃ (P F : Weight V) (m : ℕ), Uniform Γ P d ∧ Blend P R d ∧ Regular T m ∧
      Uniform T F m ∧ OnGraph Γ F ∧ (∀ x y, P.w x y ≤ maxEntry Λ) ∧
      (∀ x y, F.w x y ≤ maxEntry Λ) := by
  obtain ⟨P,u,blend⟩ := prep.blend
  obtain ⟨m,reg,lower⟩ := prep.graph.degree
  have lp := r.lp
  have large := r.large_degree lower
  have pos : 0 < m := by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < Λ^5000) large
  obtain ⟨F,a⟩ := uniform_exists reg pos
  have full : (d:ℝ) ≤ Six.factor d * d := by
    have h : 1 ≤ Six.factor d := one_le_pow₀ (by linarith [r.big])
    exact le_mul_of_one_le_left (by positivity) h
  exact ⟨P,F,m,u,blend,reg,a,fun x y no => a.supp x y fun e => no (prep.graph.sub e),
    uniform_entry u (r.large_degree full) lp,uniform_entry a large lp⟩

end Lovasz.Ten.Layers
end

end PartPacketFrequent

/- Lovasz.PacketAffected -/
section PartPacketAffected

/-! # A single permutation affects fewer than four block lengths of locations -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}

def Address.key (p : Address V X b) (x : V) := (p.slot x).1

lemma View.ceiling (v : View Γ R A k Λ p) (h : x ∈ A) :
    Fintype.card (X (p.key x)) < 2*k := by
  obtain ⟨B,d,m⟩ := (v.blocks.cover x).mp h
  unfold Address.key
  rw [v.block_card d m]
  exact (v.blocks.size _ d).2

theorem Table.affected (z : Table R orig A k Λ p) (cap : b ≤ 2) (i : I) :
    (fiber p.key i).card ≤ 4*k := by
  by_cases live : (fiber p.key i).Nonempty
  · obtain ⟨x,h⟩ := live
    have c : p.key x = i := (mem_filter.mp h).2
    have top : Fintype.card (X i) < 2*k := by
      rw [← c]
      by_cases a : x ∈ A
      · exact z.left.ceiling a
      exact z.right.ceiling (mem_compl.mpr a)
    let f := fun x => (p.tag x,p.slot x)
    have inj : Function.Injective f := by
      intro x y e
      exact z.inject x y (congrArg Prod.snd e) (congrArg Prod.fst e)
    let U := univ.image (fun a : X i => (⟨i,a⟩ : Sigma X))
    have sub : (fiber p.key i).image f ⊆ (univ : Finset (Fin b)) ×ˢ U := by
      intro w hw
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      refine mem_product.mpr ⟨mem_univ _,?_⟩
      have e : (p.slot y).1 = i := (mem_filter.mp hy).2
      change p.slot y ∈ U
      clear c
      subst i
      exact mem_image.mpr ⟨(p.slot y).2,mem_univ _,rfl⟩
    have a := card_le_card sub
    rw [card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin] at a
    have size : U.card ≤ Fintype.card (X i) := card_image_le.trans_eq card_univ
    exact a.trans ((Nat.mul_le_mul cap (size.trans top.le)).trans (by omega))
  rw [not_nonempty_iff_eq_empty.mp live,card_empty]
  exact Nat.zero_le _

end Lovasz.Ten.Layers
end

end PartPacketAffected

/- Lovasz.PacketRowBias -/
section PartPacketRowBias

/-! # The ideal row mass and the error contributed by the last blocks -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}

namespace Table
variable (z : Table R orig A k Λ p)
include z

lemma ideal_error (len : Length (b*q) k Λ) (j : Fin q) (L : Finset (Fin q)) :
    ∑ x, |avg (p.mark j (fun _ => L) x)-ideal b L| ≤ 2 * ↑(b*q) := by
  rw [← sum_add_sum_compl A,two_mul]
  apply add_le_add
  · refine le_trans ?_ (z.left.blocks.deviation (j := j) (I := L) len.kp len.roles len.divides)
    exact sum_le_sum fun x h => by
      rw [z.left.expect (J := fun _ => L) (L := L) (by simp) j h]
  refine le_trans ?_ (z.right.blocks.deviation (j := j) (I := L) len.kp len.roles len.divides)
  exact sum_le_sum fun x h => by
    rw [z.right.expect (J := fun _ => L) (L := L) (by simp) j h]

lemma weighted_error (len : Length (b*q) k Λ) (j : Fin q) (L : Finset (Fin q))
    {a : ℝ} (an : 0 ≤ a) (W : Weight V) (cap : ∀ x y, W.w x y ≤ a) (x : V) :
    |(∑ y, W.w x y * avg (p.mark j (fun _ => L) y)) - ideal b L| ≤ a * (2 * ↑(b*q)) := by
  have eq : (∑ y, W.w x y * ideal b L) = ideal b L := by
    rw [← Finset.sum_mul,W.stochastic,one_mul]
  conv_lhs => arg 1; rhs; rw [← eq]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (z.ideal_error len j L) an)
  rw [Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (W.nn x y)]
  exact mul_le_mul_of_nonneg_right (cap x y) (abs_nonneg _)
end Table

lemma mass_as_sum (R : Weight V) (x : V) (A : Finset V) :
    R.mass x A = ∑ y, R.w x y * sel A y := by
  simpa [Weight.mass,mul_comm] using (sum_sel A (R.w x)).symm

namespace Address

def observation (p : Address V X b) (j i : Fin q) :
    Lovasz.Sample.Tests (fun a => Equiv.Perm (X a)) V where
  use x := {(p.slot x).1}
  obs x := p.mark j (fun _ => {i}) x
  binary x s := by
    change sel _ _ = 0 ∨ sel _ _ = 1
    unfold sel
    split <;> simp
  reads x s t h := by
    unfold mark signal
    rw [h _ (mem_singleton_self _)]

omit [Fintype I] in
lemma total (p : Address V X b) (j i : Fin q)
    (W : Weight V) (x : V) (s : Draw X) :
    (p.observation j i).total (W.w x) s = W.mass x (p.pick j (fun _ => {i}) s) := by
  rw [mass_as_sum]
  exact sum_congr rfl fun y _ => by rw [label]; rfl

end Address

end Lovasz.Ten.Layers
end

end PartPacketRowBias

/- Lovasz.PacketRowSelection -/
section PartPacketRowSelection

/-! # Simultaneous class-row tests with a quarter of the local-lemma budget -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}

def RowClose (W : Weight V) (p : Address V X b) (j : Fin q) (Λ : ℝ) (s : Draw X) :=
  ∀ i x, |W.mass x (p.pick j (fun _ => {i}) s) - 1 / ↑(b*q)| ≤ 2*tolerance Λ

lemma mean_fee (r : Room d D Λ) (len : Length (b*q) k Λ) :
    maxEntry Λ * (2 * (↑(b*q):ℝ)) ≤ tolerance Λ := by
  unfold maxEntry tolerance
  have lp := r.lp
  rw [one_div,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ Λ * Λ^1600 := mul_le_mul_of_nonneg_right
      (by linarith only [len.role_le,lp]) (by positivity)
    _ = Λ^1601 := (pow_succ' Λ 1600).symm
    _ ≤ _ := pow_le_pow_right₀ r.one (by decide)

theorem Table.row_test (z : Table R orig A k Λ p) (len : Length (b*q) k Λ)
    (cap : b ≤ 2) (r : Reserve d D Λ c) (reg : Regular Γ d)
    (w : Lovasz.Metric.OnGraph Γ W) (small : ∀ x y, W.w x y ≤ maxEntry Λ) (j : Fin q) :
    Ensures (law X) (gauge Λ c) (fun _ => gauge Λ c/4) (RowClose W p j Λ) := by
  have lp := r.lp
  have cm : (Fintype.card (Fin q):ℝ) ≤ Λ^2000 := by
    rw [Fintype.card_fin]
    have sub : (q:ℝ) ≤ ↑(b*q) := by
      exact_mod_cast Nat.le_mul_of_pos_left q (Nat.pos_of_mul_pos_right len.roles)
    exact le_trans (by linarith only [len.role_le,sub,lp] : (q:ℝ) ≤ Λ)
      (le_self_pow₀ r.one (by decide))
  have ok := local_family (r.toRoom.tol r.high) (valid X) reg w (z.affected cap)
    (p.observation j) (fun _ _ => rfl) (by unfold maxEntry; positivity) small (r.price len.upper)
  refine ok.weaken (fun _ => r.bill len.upper cm) ?_
  intro s good i x
  have h := good i x
  rw [Lovasz.Sample.Tests.err,Address.total,Lovasz.Sample.Tests.total_E] at h
  have a := (z.weighted_error len j {i} (by unfold maxEntry; positivity)
    W small x).trans (mean_fee r.toRoom len)
  rw [ideal,card_singleton,Nat.cast_one] at a
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h.le a)

end Lovasz.Ten.Layers
end

end PartPacketRowSelection

/- Lovasz.PacketThree -/
section PartPacketThree

/-! # Joint exclusions for W and both simple walks -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}

open Lovasz.Metric

def NeighborTests (R P F : Weight V) (p : Address V X b) (j : Fin q) (Λ : ℝ)
    (s : Draw X) :=
  RowClose R p j Λ s ∧ RowClose P p j Λ s ∧ RowClose F p j Λ s

structure Walks (Γ T : SimpleGraph V) (R P F : Weight V) (d : ℕ) : Prop where
  ordinary : Uniform Γ P d
  blend : Blend P R d
  frequent : ∃ m : ℕ, Regular T m ∧ Uniform T F m

variable {T : SimpleGraph V} {n : ℕ} {Z : Set U}

theorem Table.neighbors (prep : Seven.Prepared G Γ T orig Z R d n)
    (z : Table R orig A k Λ p) (len : Length (b*q) k Λ)
    (cap : b ≤ 2) (r : Reserve d (scale d) Λ c) (j : Fin q) :
    ∃ P F, Walks Γ T R P F d ∧
      Ensures (law X) (gauge Λ c) (fun _ => 3*(gauge Λ c/4)) (NeighborTests R P F p j Λ) := by
  obtain ⟨P,F,m,u,blend,reg,a,w,small,tiny⟩ := walks prep r.toRoom
  have g := z.row_test len cap r prep.degrees prep.metric.supp
    (fun x y => (prep.metric.cap x y).trans r.small_entry) j
  have h := z.row_test len cap r prep.degrees u.supp small j
  have l := z.row_test len cap r prep.degrees w tiny j
  exact ⟨P,F,⟨u,blend,m,reg,a⟩,(g.combine (h.combine l)).weaken
    (fun _ => by linarith) fun _ ok => ok⟩

omit [Fintype I] in
lemma NeighborTests.accurate {s : Draw X} {P F : Weight V}
    (r : Room d D Λ) (h : NeighborTests R P F p j Λ s) (i : Fin q) (x : V) :
    ∀ W ∈ ({R,P,F} : Finset (Weight V)),
      |W.mass x (p.pick j (fun _ => {i}) s) - 1 / ↑(b*q)| ≤ 1/Λ^1000 := by
  intro W a
  simp only [mem_insert,mem_singleton] at a
  rcases a with rfl|rfl|rfl
  · exact (h.1 i x).trans r.tol_small
  · exact (h.2.1 i x).trans r.tol_small
  exact (h.2.2 i x).trans r.tol_small

end Lovasz.Ten.Layers
end

end PartPacketThree

/- Lovasz.PacketColors -/
section PartPacketColors

/-! # An independent color on each actual block, shared by both lifts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} [Fintype C]

abbrev Paint (I : Type) (C : Type) := Draw (fun _ : I => C)

def dye (key : V → I) (base : C) (s : Paint I C) (x : V) := s (key x) base

def tint (key : V → I) (base a : C) :
    Lovasz.Sample.Tests (fun _ : I => Equiv.Perm (C)) V where
  use x := {key x}
  obs x s := sel {a} (dye key base s x)
  binary x s := sel_binary {a} _
  reads x s t h := by
    simp only [dye,h _ (mem_singleton_self _)]

def Coloring (R : Weight V) (key : V → I) (g : I → C) :=
  ∀ x a, (∑ y, if g (key y) = a then R.w x y else 0) ≤ 2/(Fintype.card C:ℝ)

lemma tint_mean (R : Weight V) (key : V → I) (base a : C) (x : V) :
    E (law (fun _ : I => C)) ((tint key base a).total (R.w x)) = 1/Fintype.card C := by
  rw [Lovasz.Sample.Tests.total_E]
  have eq (y : V) :
      E (law (fun _ : I => C)) ((tint key base a).obs y) = 1/Fintype.card C := by
    have h := marginal (X := fun _ : I => C) (i := key y) base {a}
    rw [fraction,card_singleton,Nat.cast_one] at h
    exact h
  simp only [eq,← Finset.sum_mul,R.stochastic,one_mul]

theorem Table.color (z : Table R orig A k Λ p) {h : ℕ} (len : Length h k Λ)
    (cap : b ≤ 2) (r : Reserve d D Λ c) (reg : Regular Γ d)
    (good : Lovasz.Metric.Good Γ d R) (base : C) (cc : Fintype.card C = hues Λ) :
    ∃ g : I → C, Coloring R p.key g := by
  obtain ⟨pos,up,many,_⟩ := r.palette
  rw [← cc] at pos up many
  have lp := r.lp
  have small (x y) := (good.cap x y).trans r.small_entry
  have all := local_family (r.toRoom.tol r.high) (valid (fun _ : I => C))
    reg good.supp (z.affected cap) (tint p.key base) (fun _ _ => rfl)
    (by unfold maxEntry; positivity) small (r.price len.upper)
  have fee := r.bill len.upper (show (Fintype.card (C):ℝ) ≤ Λ^2000 by
    exact many)
  obtain ⟨s,_,ok⟩ := all.realize (valid _) r.small (fun _ => fee.trans
    (by linarith only [show 0 ≤ gauge Λ c by unfold gauge; positivity]))
  refine ⟨fun i => s i base,fun x a => ?_⟩
  have test := ok a x
  rw [Lovasz.Sample.Tests.err,tint_mean] at test
  have eq : (tint p.key base a).total (R.w x) s =
      ∑ y, if s (p.key y) base = a then R.w x y else 0 := by
    simp [Lovasz.Sample.Tests.total,tint,sel,dye,mul_ite]
  rw [eq] at test
  have u : tolerance Λ ≤ 1 / Fintype.card C :=
    one_div_le_one_div_of_le (by exact_mod_cast pos) up
  have up' := sub_le_iff_le_add.mp ((abs_lt.mp test).2.le.trans u)
  rw [← add_div,one_add_one_eq_two] at up'
  exact up'

end Lovasz.Ten.Layers
end

end PartPacketColors

/- Lovasz.PacketChosen -/
section PartPacketChosen

/-! # No two selected locations belong to the same original -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}

namespace Address
variable (p : Address V X b) (j : Fin q) (s : Draw X)

def assigned (x : V) : Option (Fin b × Fin q) :=
  role b j (s (p.slot x).1 (p.slot x).2)

def chosen := p.pick j (fun _ => univ) s

def cls (A : Finset V) (i : Fin q) :=
  A.filter fun x => p.assigned j s x = some (p.tag x,i)

lemma chosen_iff : x ∈ p.chosen j s ↔ ∃ i, p.assigned j s x = some (p.tag x,i) := by
  simp [chosen,pick,onSlot,accepts,assigned]

omit [Fintype V] in
lemma cls_iff (i : Fin q) : x ∈ p.cls j s A i ↔ x ∈ A ∧ p.assigned j s x = some (p.tag x,i) :=
  mem_filter

lemma pick_iff : x ∈ p.pick j J s ↔ ∃ i ∈ J x, p.assigned j s x = some (p.tag x,i) := by
  rw [pick,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_univ _,h⟩⟩

lemma union_iff : x ∈ p.pick j (lists A L M) s ↔
    (∃ i ∈ L, x ∈ p.cls j s A i) ∨ (∃ i ∈ M, x ∈ p.cls j s Aᶜ i) := by
  by_cases h : x ∈ A <;> simp [pick_iff,cls_iff,lists,h]

omit [Fintype V] in
lemma class_unique {i u : Fin q} (h : x ∈ p.cls j s A i) (g : x ∈ p.cls j s B u) :
    i = u := by
  have eq := ((mem_filter.mp h).2).symm.trans (mem_filter.mp g).2
  exact congrArg Prod.snd (Option.some.inj eq)

end Address

lemma Table.injective (z : Table R orig A k Λ p) (j : Fin q) (s : Draw X) :
    Set.InjOn orig (↑(p.chosen j s) : Set V) := by
  intro x a y h eq
  have same := (z.same x y).mpr eq
  obtain ⟨i,mi⟩ := (p.chosen_iff j s).mp a
  obtain ⟨u,mu⟩ := (p.chosen_iff j s).mp h
  have e : p.assigned j s x = p.assigned j s y := by
    exact congrArg (fun a : Sigma X => role b j (s a.1 a.2)) same
  exact z.inject x y same (congrArg Prod.fst (Option.some.inj (mi.symm.trans (e.trans mu))))

omit [Fintype V] in
lemma sel_count (A B : Finset V) : ∑ x ∈ A, sel B x = ((A ∩ B).card:ℝ) := by
  simp [sel]

namespace View

lemma seats_chosen (v : View Γ R A k Λ p) (len : Length (b*q) k Λ)
    (j : Fin q) (s : Draw X) :
    (A ∩ p.chosen j s).card = A.card / b := by
  have a := v.exact_count len j (J := fun _ => univ) (L := univ) (by simp) s
  rw [sel_count,Roles.seats,class_total (Nat.pos_of_mul_pos_right len.roles)] at a
  exact_mod_cast a

lemma class_size (v : View Γ R A k Λ p) (len : Length (b*q) k Λ)
    (j i : Fin q) (s : Draw X) : (p.cls j s A i).card = Roles.count b j A.card i := by
  have a := v.exact_count len j (J := fun _ => {i}) (L := {i}) (by simp) s
  have e : A ∩ p.pick j (fun _ => {i}) s = p.cls j s A i := by
    ext x
    simp [Address.pick_iff,Address.cls_iff]
  rw [sel_count,e,Roles.seats,sum_singleton] at a
  exact_mod_cast a

end View

end Lovasz.Ten.Layers
end

end PartPacketChosen

/- Lovasz.PacketUnions -/
section PartPacketUnions

/-! # Passing from the individual class rows to any equal-density pair of unions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}

lemma Address.unions (p : Address V X b) (j : Fin q)
    (J : V → Finset (Fin q)) (s : Draw X) (x : V) :
    sel (p.pick j J s) x = ∑ i ∈ J x, sel (p.pick j (fun _ => {i}) s) x := by
  by_cases h : x ∈ p.pick j J s
  · obtain ⟨i,m,e⟩ := (p.pick_iff j s).mp h
    have pos : sel (p.pick j J s) x = 1 := by simp [sel,h]
    rw [pos,sum_eq_single_of_mem i m]
    · have a : x ∈ p.pick j (fun _ => {i}) s :=
        (p.pick_iff j s).mpr ⟨i,mem_singleton_self _,e⟩
      simp [sel,a]
    intro u _ ne
    have no : x ∉ p.pick j (fun _ => {u}) s := by
      intro a
      obtain ⟨v,mv,eq⟩ := (p.pick_iff j s).mp a
      have vu : v = u := mem_singleton.mp mv
      exact ne (vu.symm.trans (congrArg Prod.snd (Option.some.inj (eq.symm.trans e))))
    simp [sel,no]
  rw [sum_eq_zero]
  · simp [sel,h]
  intro i a
  have no : x ∉ p.pick j (fun _ => {i}) s := by
    intro m
    obtain ⟨v,mv,eq⟩ := (p.pick_iff j s).mp m
    have vi : v = i := mem_singleton.mp mv
    exact h ((p.pick_iff j s).mpr ⟨v,vi.symm ▸ a,eq⟩)
  simp [sel,no]

lemma mass_unions (w : Lovasz.Metric.OnGraph Γ W) (p : Address V X b)
    (j : Fin q) (s : Draw X) (x : V) (common : ∀ y, Γ.Adj x y → J y = L) :
    W.mass x (p.pick j J s) =
      ∑ i ∈ L, W.mass x (p.pick j (fun _ => {i}) s) := by
  simp only [mass_as_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  by_cases a : Γ.Adj x y
  · rw [p.unions j J s y,common y a]
  simp [w x y a]

lemma RowClose.union_bound {s : Draw X} (close : RowClose W p j Λ s)
    (w : Lovasz.Metric.OnGraph Γ W) (r : Room d D Λ) (x : V)
    (common : ∀ y, Γ.Adj x y → J y = L) :
    |W.mass x (p.pick j J s) - ideal b L| ≤ (q:ℝ) * (1/Λ^1000) := by
  have h : ideal b L = ∑ _i ∈ L, 1/(↑(b*q):ℝ) := by
    rw [sum_const,nsmul_eq_mul,ideal,mul_one_div]
  rw [mass_unions w p j s x common,h,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ L, 1/Λ^1000 := sum_le_sum fun i _ => (close i x).trans r.tol_small
    _ ≤ _ := by
      have lp := r.lp
      rw [sum_const,nsmul_eq_mul]
      have le : L.card ≤ q := by simpa using L.card_le_univ
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)

lemma union_numeric (r : Room d D Λ) (len : Length (b*q) k Λ) :
    (q:ℝ)*(1/Λ^1000) + 1/Λ^7 / 16 ≤ 1/Λ^7 := by
  have lp := r.lp
  have sub : (q:ℝ) ≤ (↑(b*q):ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left q (Nat.pos_of_mul_pos_right len.roles)
  have eq : (q:ℝ) * (1/Λ^1000) ≤ 1/Λ^7/2 := by
    rw [mul_one_div,show 1/Λ^7/2 = 1/(Λ^7*2) by field_simp,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have small : 2*(q:ℝ) ≤ Λ := by linarith only [sub,len.role_le,lp]
    calc
      _ = 2*(q:ℝ)*Λ^7 := by ring
      _ ≤ Λ * Λ^7 := mul_le_mul_of_nonneg_right small (by positivity)
      _ = Λ^8 := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ r.one (by decide)
  linarith only [eq,show 0 ≤ 1/Λ^7 by positivity]

theorem Table.union_rows {s : Draw X} (z : Table R orig A k Λ p)
    (len : Length (b*q) k Λ) (r : Room d D Λ)
    (w : Lovasz.Metric.OnGraph Γ W) (close : RowClose W p j Λ s)
    (lm : rate b j L A.card = t) (rm : rate b j M Aᶜ.card = t) (x : V) :
    |W.mass x (p.pick j (lists A L M) s) - t| ≤ 1/Λ^7 := by
  have aux (N : Finset (Fin q)) (n : ℕ) (h : k ≤ n) (eq : rate b j N n = t)
      (common : ∀ y, Γ.Adj x y → lists A L M y = N) :
      |W.mass x (p.pick j (lists A L M) s) - t| ≤ 1/Λ^7 := by
    refine (abs_sub_le _ (ideal b N) _).trans ((add_le_add
      (close.union_bound w r x common) ?_).trans (union_numeric r len))
    rw [abs_sub_comm,← eq]
    exact local_rate len h
  by_cases a : x ∈ A
  · exact aux M _ z.right.size rm fun y e =>
      negative_list _ _ _ _ (mem_compl.mpr ((z.side _ _ e).mp a))
  exact aux L _ z.left.size lm fun y e => positive_list _ _ _ _ ((z.side _ _ e.symm).mpr a)

end Lovasz.Ten.Layers
end

end PartPacketUnions

/- Lovasz.PacketDraw -/
section PartPacketDraw

/-! # Joint draws of classes with additional exclusions and preliminary block colors -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}

variable {T : SimpleGraph V} {n : ℕ} {Z : Set U}

theorem Table.joint_draw (prep : Seven.Prepared G Γ T orig Z R d n)
    (z : Table R orig A k Λ p) (len : Length (b*q) k Λ)
    (cap : b ≤ 2) (r : Reserve d (scale d) Λ c) (j : Fin q) {E : Draw X → Prop}
    (extra : Ensures (law X) (gauge Λ c) (fun _ => gauge Λ c/4) E) :
    ∃ P F s, Walks Γ T R P F d ∧ NeighborTests R P F p j Λ s ∧ E s := by
  obtain ⟨P,F,w,l⟩ := z.neighbors prep len cap r j
  obtain ⟨s,_,ok⟩ := (l.combine extra).realize (valid X) r.small (fun _ => by linarith)
  exact ⟨P,F,s,w,ok⟩

theorem Table.first_draw (prep : Seven.Prepared G Γ T orig Z R d n)
    (z : Table R orig A k Λ p) (len : Length (b*q) k Λ)
    (cap : b ≤ 2) (r : Reserve d (scale d) Λ c) (j : Fin q) :
    ∃ P F s, Walks Γ T R P F d ∧ NeighborTests R P F p j Λ s := by
  obtain ⟨P,F,w,l⟩ := z.neighbors prep len cap r j
  have lp := r.lp
  obtain ⟨s,_,ok⟩ := l.realize (valid X) r.small
    (fun _ => by linarith only [show 0 ≤ gauge Λ c by unfold gauge; positivity])
  exact ⟨P,F,s,w,ok⟩

omit [Fintype I] in
lemma Coloring.good {C : Type} [Fintype C] {g : I → C} {key : V → I}
    (col : Coloring R key g) (sz : Fintype.card C = hues Λ) (r : Room d D Λ)
    (width : 1/Λ ≤ t) : Colors R (fun x => g (key x)) t := by
  intro x a
  have h := col x a
  rw [sz] at h
  exact h.trans (r.palette.2.2.2.trans (div_le_div_of_nonneg_right width (by norm_num)))

theorem Table.painted (prep : Seven.Prepared G Γ T orig Z R d n)
    (z : Table R orig A k Λ p) (len : Length (b*q) k Λ)
    (cap : b ≤ 2) (r : Reserve d (scale d) Λ c) :
    ∃ g : I → Fin (hues Λ), Coloring R p.key g :=
  z.color len cap r prep.degrees prep.metric ⟨0,r.palette.1⟩ (Fintype.card_fin _)

end Lovasz.Ten.Layers
end

end PartPacketDraw

/- Lovasz.PacketCoordinate -/
section PartPacketCoordinate

/-! # Coordinates in the disjoint union of the blocks -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C T : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}

abbrev Positions (P : Finset (Finset V)) (i : ↥P) := ↥i.val

def coord (b : B ∈ P) (h : x ∈ B) : Sigma (Positions P) := ⟨⟨B,b⟩,⟨x,h⟩⟩

def read (u : Sigma (Positions P)) : V := u.2.val

lemma coord_eq {c : C ∈ P} {h : x ∈ B} {a : y ∈ C} {b : B ∈ P}
    (d : B = C) (e : x = y) : coord b h = coord c a := by
  subst C
  subst y
  rfl

namespace Tiles

def index (p : Tiles Γ A k P T) (sub : P ⊆ Q) (a : x ∈ A) : Sigma (Positions Q) :=
  coord (sub (p.member x)) (p.belongs a)

lemma index_eq (p : Tiles Γ A k P T) (sub : P ⊆ Q) (b : B ∈ P) (h : x ∈ B)
    (a : x ∈ A) : p.index sub a = coord (sub b) h :=
  coord_eq (p.cell_eq b h) rfl

end Tiles

lemma other_shore (h : shore Γ A) [Fintype V] : shore Γ Aᶜ := by
  intro x y e
  simp only [mem_compl,not_not]
  exact (h y x e.symm).symm

lemma two_sides (h : Γ.IsBipartite) [Fintype V] : ∃ A, shore Γ A := by
  obtain ⟨c⟩ := h
  refine ⟨univ.filter (fun x => c x = 0),?_⟩
  intro x y e
  have a := c.valid e
  simp only [mem_filter,mem_univ,true_and]
  omega

lemma equal_shores [Fintype V] {R : Weight V} (h : shore Γ A)
    (supp : Lovasz.Metric.OnGraph Γ R) : A.card = Aᶜ.card := by
  let σ := fun x => if x ∈ A then (1:ℝ) else -1
  have s : Sides R σ := by
    refine ⟨fun x => ?_,fun x y p => ?_⟩
    · unfold σ
      split <;> simp
    have e : Γ.Adj x y := Classical.byContradiction fun no => p.ne' (supp x y no)
    by_cases a : y ∈ A <;> simp [σ,h x y e,a]
  have sum := s.zero
  have l : (∑ x ∈ A, σ x) = A.card := by
    calc
      _ = ∑ _x ∈ A, (1:ℝ) := sum_congr rfl fun x a => by simp [σ,a]
      _ = _ := by simp
  have r : (∑ x ∈ Aᶜ, σ x) = -(Aᶜ.card:ℝ) := by
    calc
      _ = ∑ _x ∈ Aᶜ, (-1:ℝ) := sum_congr rfl fun x a => by simp [σ,mem_compl.mp a]
      _ = _ := by simp
  rw [← sum_add_sum_compl A,l,r] at sum
  exact_mod_cast eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using sum :
    (A.card:ℝ) - Aᶜ.card = 0)

end Lovasz.Ten.Layers
end

end PartPacketCoordinate

/- Lovasz.PacketReflection -/
section PartPacketReflection

/-! # Pulling the change of sheet back along the given location isomorphism -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C T : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}

/-- A change of sheet that preserves originals and makes the original map
injective on the positive shore. -/
structure Reflection (orig : Γ →g G) (A : Finset V) (e : Γ ≃g Γ) : Prop where
  shore : Layers.shore Γ A
  flips : ∀ x, e x ∈ A ↔ x ∉ A
  keeps : ∀ x, orig (e x) = orig x
  unique : ∀ x ∈ A, ∀ y ∈ A, orig x = orig y → x = y

theorem cover_reflection [Fintype V] (c : Γ ≃g G.bipartiteDoubleCover)
    (h : ∀ x, orig x = Cover.original (G := G) (c x)) :
    ∃ A e, Reflection orig A e := by
  let e := (c.trans Cover.reflect).trans c.symm
  let pos : U ⊕ U → Prop := Sum.elim (fun _ => True) (fun _ => False)
  let A := univ.filter fun x => pos (c x)
  have mem (x) : x ∈ A ↔ pos (c x) := by simp [A]
  have ce (x) : c (e x) = Cover.reflect (G := G) (c x) :=
    c.apply_symm_apply _
  refine ⟨A,e,?_,?_,?_,?_⟩
  · intro x y a
    have cross : ∀ u v, G.bipartiteDoubleCover.Adj u v → (pos u ↔ ¬pos v) := by
      rintro (u|u) (v|v) a
      · exact False.elim a
      · simp [pos]
      · simp [pos]
      exact False.elim a
    simp only [mem]
    exact cross _ _ (c.map_rel_iff.mpr a)
  · intro x
    simp only [mem,ce]
    have flip : ∀ u, pos (Cover.reflect (G := G) u) ↔ ¬pos u := by
      rintro (u|u)
      · change False ↔ ¬True
        simp
      change True ↔ ¬False
      simp
    exact flip _
  · intro x
    rw [h,h,ce]
    cases c x <;> rfl
  intro x a y b same
  rw [mem] at a b
  rw [h,h] at same
  apply c.injective
  have inj : ∀ u v, pos u → pos v →
      Cover.original (G := G) u = Cover.original (G := G) v → u = v := by
    rintro (u|u) (v|v) p r s
    · exact congrArg Sum.inl (show u = v from s)
    · exact False.elim r
    · exact False.elim p
    exact False.elim p
  exact inj _ _ a b same

namespace Reflection
variable {e : Γ ≃g Γ} (m : Reflection orig A e)

include m in
lemma backwards (x : V) : e.symm x ∈ A ↔ x ∉ A := by
  have h := m.flips (e.symm x)
  rw [e.apply_symm_apply] at h
  simpa using (not_congr h).symm

def focus (A : Finset V) (e : Γ ≃g Γ) (x : V) : V := if x ∈ A then x else e.symm x

include m

lemma member (x : V) : focus A e x ∈ A := by
  unfold focus
  split
  · assumption
  exact (m.backwards x).mpr (by assumption)

lemma original (x : V) : orig (focus A e x) = orig x := by
  unfold focus
  split
  · rfl
  simpa using (m.keeps (e.symm x)).symm

lemma identical (x y : V) : focus A e x = focus A e y ↔ orig x = orig y := by
  rw [← m.original x,← m.original y]
  exact ⟨congrArg orig,m.unique _ (m.member x) _ (m.member y)⟩

end Reflection

end Lovasz.Ten.Layers
end

end PartPacketReflection

/- Lovasz.PacketCarry -/
section PartPacketCarry

/-! # Moving an entire block partition by a graph automorphism -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C T : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}

variable (e : Γ ≃g Γ)

def carry (e : Γ ≃g Γ) (B : Finset V) := B.image e

lemma in_carry : x ∈ carry e B ↔ e.symm x ∈ B := by
  constructor
  · intro h
    obtain ⟨u,m,rfl⟩ := mem_image.mp h
    simpa using m
  intro h
  exact mem_image.mpr ⟨e.symm x,h,by simp⟩

lemma carried : e x ∈ carry e B ↔ x ∈ B := by simp [in_carry]

lemma carry_size (B : Finset V) : (carry e B).card = B.card :=
  card_image_of_injective _ e.injective

def back (e : Γ ≃g Γ) (B : Finset V) : ↥(carry e B) ≃ ↥B where
  toFun x := ⟨e.symm x,(in_carry e).mp x.property⟩
  invFun y := ⟨e y,(carried e).mpr y.property⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp

lemma preserve_close (h : Close Γ x y k) : Close Γ (e x) (e y) k := by
  obtain ⟨w,l⟩ := h
  exact ⟨w.map e.toHom,by simpa using l⟩

lemma Tiles.moved (p : Tiles Γ A k P T) :
    Tiles Γ (carry e A) k (P.image (carry e)) (carry e T) := by
  refine ⟨mem_image_of_mem _ p.last,?_,?_,?_,?_,?_⟩
  · intro x
    rw [in_carry,p.cover]
    constructor
    · rintro ⟨B,b,m⟩
      exact ⟨carry e B,mem_image_of_mem _ b,(in_carry e).mpr m⟩
    rintro ⟨D,d,m⟩
    obtain ⟨B,b,rfl⟩ := mem_image.mp d
    exact ⟨B,b,(in_carry e).mp m⟩
  · intro L l M m x xl xm
    obtain ⟨B,b,rfl⟩ := mem_image.mp l
    obtain ⟨C,c,rfl⟩ := mem_image.mp m
    exact congrArg _ (p.unique _ b _ c (e.symm x) ((in_carry e).mp xl) ((in_carry e).mp xm))
  · intro L l
    obtain ⟨B,b,rfl⟩ := mem_image.mp l
    rw [carry_size]
    exact p.size _ b
  · intro L l ne
    obtain ⟨B,b,rfl⟩ := mem_image.mp l
    rw [carry_size]
    exact p.full B b (fun h => ne (congrArg _ h))
  intro L l x y ha hb
  obtain ⟨B,b,rfl⟩ := mem_image.mp l
  obtain ⟨u,a,rfl⟩ := mem_image.mp ha
  obtain ⟨v,c,rfl⟩ := mem_image.mp hb
  exact preserve_close e (p.near _ b u v a c)

end Lovasz.Ten.Layers
end

end PartPacketCarry

/- Lovasz.PacketMoved -/
section PartPacketMoved

/-! # Invariance transfers both the distance and the full cut budget -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C T : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}

variable [Fintype V] {R : Weight V} {Λ : ℝ} (e : Γ ≃g Γ)

lemma carry_energy (inv : Lovasz.Metric.Invariant Γ R) {f : V → ℝ}
    (bin : Binary f) : R.energy (fun x => f (e x)) = R.energy f := by
  have a : Binary (fun x => f (e x)) := fun x => bin (e x)
  have eq (x y) : R.w x y * gap (fun x => f (e x)) x y =
      R.w (e x) (e y) * gap f (e x) (e y) := by rw [inv e]; rfl
  have t := all_gap R a
  simp only [eq] at t
  have v (x : V) :
      ∑ y, R.w (e x) (e y) * gap f (e x) (e y) =
        ∑ y, R.w (e x) y * gap f (e x) y :=
    Equiv.sum_comp e.toEquiv (fun y => R.w (e x) y * gap f (e x) y)
  simp only [v] at t
  have c := Equiv.sum_comp e.toEquiv (fun x => ∑ y, R.w x y * gap f x y)
  change (∑ x, ∑ y, R.w (e x) y * gap f (e x) y) = _ at c
  rw [c,all_gap R bin] at t
  linarith only [t]

lemma Blocks.moved (inv : Lovasz.Metric.Invariant Γ R) (d : Blocks Γ R A k Λ P T) :
    Blocks Γ R (carry e A) k Λ (P.image (carry e)) (carry e T) := by
  refine ⟨d.toTiles.moved e,d.short,fun f bin z h => ?_⟩
  let g := fun x => e.symm (z (e x))
  have internal : Within P g := by
    intro B b x hx
    exact (in_carry e).mp (h _ (mem_image_of_mem _ b) (e x) ((carried e).mpr hx))
  have c := d.cost (fun x => f (e x)) (fun x => bin (e x)) g internal
  rw [carry_energy e inv bin] at c
  rw [carry,sum_image e.injective.injOn]
  simpa [g,gap] using c

end Lovasz.Ten.Layers
end

end PartPacketMoved

/- Lovasz.PacketPlain -/
section PartPacketPlain

/-! # Distinct permutation blocks for the two shores of a bipartite graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C T : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}

variable (l : Tiles Γ A k P T) (r : Tiles Γ Aᶜ k Q C)

def plain (l : Tiles Γ A k P T) (r : Tiles Γ Aᶜ k Q C) :
    Address V (Positions (P ∪ Q)) 1 where
  slot x := if h : x ∈ A then l.index subset_union_left h
    else r.index subset_union_right (mem_compl.mpr h)
  tag _ := 0

lemma plain_read (x : V) : read ((plain l r).slot x) = x := by
  by_cases a : x ∈ A
  · simp only [plain,dite_eq_left a]
    rfl
  simp only [plain,dite_eq_right a]
  rfl

lemma plain_index (s : shore Γ A) (e : Γ.Adj x y) :
    ((plain l r).slot x).1 ≠ ((plain l r).slot y).1 := by
  intro same
  have d := congrArg Subtype.val same
  by_cases a : x ∈ A
  · have n := (s _ _ e).mp a
    simp only [plain,dite_eq_left a,dite_eq_right n,Tiles.index,coord] at d
    have hy := r.belongs (mem_compl.mpr n)
    rw [← d] at hy
    exact n (l.sub (l.member x) hy)
  have b := (s _ _ e.symm).mpr a
  simp only [plain,dite_eq_right a,dite_eq_left b,Tiles.index,coord] at d
  have hx := r.belongs (mem_compl.mpr a)
  rw [d] at hx
  exact a (l.sub (l.member y) hx)

theorem plain_table (s : shore Γ A) (supp : Lovasz.Metric.OnGraph Γ R)
    (inj : Function.Injective orig) (l : Blocks Γ R A k Λ P T)
    (r : Blocks Γ R Aᶜ k Λ Q C) :
    Nonempty (Table R orig A k Λ (plain l.toTiles r.toTiles)) := by
  have mono : Function.Injective (plain l.toTiles r.toTiles).slot :=
    Function.LeftInverse.injective (g := read) (plain_read l.toTiles r.toTiles)
  refine ⟨⟨⟨P,T,l,?_⟩,⟨Q,C,r,?_⟩,s,equal_shores s supp,
    fun x y => mono.eq_iff.trans inj.eq_iff.symm,fun _ _ e h => (plain_index
      l.toTiles r.toTiles s e h).elim,fun _ _ h _ => mono h⟩⟩
  · intro B b
    refine ⟨⟨B,mem_union_left _ b⟩,0,Equiv.refl _,fun x => ⟨?_,rfl⟩⟩
    have a := l.sub b x.property
    simp only [plain,dite_eq_left a]
    exact l.index_eq subset_union_left b x.property a
  intro B b
  refine ⟨⟨B,mem_union_right _ b⟩,0,Equiv.refl _,fun x => ⟨?_,rfl⟩⟩
  have a := r.sub b x.property
  simp only [plain,dite_eq_right (mem_compl.mp a)]
  exact r.index_eq subset_union_right b x.property a

end Lovasz.Ten.Layers
end

end PartPacketPlain

/- Lovasz.PacketShared -/
section PartPacketShared

/-! # Shared block permutations on both lifts of the double cover -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C T : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}

namespace Reflection

variable {e : Γ ≃g Γ}

def shared (m : Reflection orig A e) (l : Tiles Γ A k P T) : Address V (Positions P) 2 where
  slot x := l.index (Subset.refl _) (m.member x)
  tag x := if x ∈ A then 0 else 1

lemma keys (m : Reflection orig A e) (l : Tiles Γ A k P T) (x y : V) :
    (m.shared l).slot x = (m.shared l).slot y ↔ orig x = orig y := by
  rw [← m.identical x y]
  constructor
  · exact fun h => congrArg read h
  intro h
  exact coord_eq (congrArg l.cell h) h

lemma separate (m : Reflection orig A e) (l : Tiles Γ A k P T) (adj : Γ.Adj x y) :
    (m.shared l).tag x ≠ (m.shared l).tag y := by
  by_cases hy : y ∈ A <;> simp [shared,m.shore _ _ adj,hy]

lemma distinct (m : Reflection orig A e) (l : Tiles Γ A k P T) (x y : V)
    (s : (m.shared l).slot x = (m.shared l).slot y)
    (t : (m.shared l).tag x = (m.shared l).tag y) : x = y := by
  have eq : focus A e x = focus A e y := congrArg read s
  by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> simp [shared,focus,a,b] at t eq
  · exact eq
  exact eq

theorem table [Fintype V] {R : Weight V} (m : Reflection orig A e) (supp : Lovasz.Metric.OnGraph Γ R)
    (inv : Lovasz.Metric.Invariant Γ R) (l : Blocks Γ R A k Λ P T) :
    Nonempty (Table R orig A k Λ (m.shared l.toTiles)) := by
  have eq : carry e A = Aᶜ := by
    ext x
    rw [in_carry,m.backwards,mem_compl]
  have rr := l.moved e inv
  rw [eq] at rr
  refine ⟨⟨⟨P,T,l,?_⟩,⟨_,_,rr,?_⟩,m.shore,equal_shores m.shore supp,
    m.keys _,fun _ _ adj _ => m.separate _ adj,m.distinct _⟩⟩
  · intro B b
    refine ⟨⟨B,b⟩,0,Equiv.refl _,fun x => ?_⟩
    have a := l.sub b x.property
    have h : focus A e x = x := by simp [focus,a]
    refine ⟨?_,by simp [shared,a]⟩
    exact coord_eq ((congrArg l.toTiles.cell h).trans (l.cell_eq b x.property)) h
  intro D d
  obtain ⟨B,b,rfl⟩ := mem_image.mp d
  refine ⟨⟨B,b⟩,1,back e B,fun x => ?_⟩
  have hx := (in_carry e).mp x.property
  have a := (m.backwards x).mp (l.sub b hx)
  have h : focus A e x = e.symm x := by simp [focus,a]
  refine ⟨?_,by simp [shared,a]⟩
  exact coord_eq ((congrArg l.toTiles.cell h).trans (l.cell_eq b hx)) h

end Reflection

end Lovasz.Ten.Layers
end

end PartPacketShared

/- Lovasz.PacketPlan -/
section PartPacketPlan

/-! # The concrete scheme at both role counts for every prepared graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C T : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}

/-- The ambient scheme has a bounded number of active choices per block.
The integer b is 1 or 2 according to how originals lift. -/
structure Plan [Fintype U] (R : Weight V) (orig : Γ →g G) (q : ℕ) (Λ : ℝ) where
  b : ℕ
  bp : 0 < b
  cap : b ≤ 2
  A : Finset V
  half : A.card / b = Fintype.card U / 2
  parts : Finset (Finset V)
  addr : Address V (Positions parts) b
  table : Table R orig A (blockSize (b*q) Λ) Λ addr

variable [Fintype U] {d n : ℕ} {J : SimpleGraph V} {Z : Set U}

theorem eventually_plan :
    ∀ᶠ d : ℕ in atTop, ∀ (U V : Type) [Fintype U] [Fintype V]
      (G : SimpleGraph U) (Γ J : SimpleGraph V) (orig : Γ →g G) (Z : Set U)
      (R : Weight V) (n : ℕ), Seven.Prepared G Γ J orig Z R d n →
      Nonempty (Plan R orig (qCount (scale d)) (ambient d)) := by
  filter_upwards [eventually_blocks,eventually_ready] with d divide r U V fu fv G Γ J
    orig Z R n prep
  have get := divide U V G Γ J orig Z R n prep
  let q := qCount (scale d)
  have qp : 0 < q := r.counts.1
  have cards (A : Finset V) (s : shore Γ A) : A.card + A.card = Fintype.card V := by
    have a := card_add_card_compl A
    rwa [← equal_shores s prep.metric.supp] at a
  rcases prep.locations with ⟨_,c,h⟩|⟨_,c,h⟩
  · obtain ⟨A,s⟩ := two_sides prep.bipartite
    obtain ⟨P,T,l⟩ := get A s (1*q) (by omega) (by omega)
    obtain ⟨Q,C,r⟩ := get Aᶜ (other_shore s) (1*q) (by omega) (by omega)
    have mono : Function.Injective orig := by
      intro x y eq
      apply c.injective
      rwa [← h,← h]
    obtain ⟨z⟩ := plain_table s prep.metric.supp mono l r
    refine ⟨⟨1,by decide,by decide,A,?_,_,_,z⟩⟩
    have eq := Fintype.card_congr c.toEquiv
    have a := cards A s
    omega
  obtain ⟨A,e,m⟩ := cover_reflection c h
  obtain ⟨P,T,l⟩ := get A m.shore (2*q) (by omega) le_rfl
  obtain ⟨z⟩ := m.table prep.metric.supp prep.metric.inv l
  refine ⟨⟨2,by decide,by decide,A,?_,_,_,z⟩⟩
  have eq := Fintype.card_congr c.toEquiv
  rw [Fintype.card_sum] at eq
  have a := cards A m.shore
  omega

end Lovasz.Ten.Layers
end

end PartPacketPlan

/- Lovasz.PacketCoverage -/
section PartPacketCoverage

/-! # Exact class sizes, no duplicate representatives and parity of omissions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B C T : Finset V}
  {P Q : Finset (Finset V)} {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Shuffle Roles
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}

namespace Plan
variable (p : Plan R orig q Λ)

lemma scale_ok (p : Plan R orig q Λ) {D : ℝ} (room : Room d D Λ) (num : q = qCount D) :
    Length (p.b*q) (blockSize (p.b*q) Λ) Λ := by
  have qp : 0 < q := num.symm ▸ room.counts.1
  exact room.block (Nat.mul_pos p.bp qp) (by rw [← num]; exact Nat.mul_le_mul_right q p.cap)

variable (len : Length (p.b*q) (blockSize (p.b*q) Λ) Λ)
  (j : Fin q) (s : Draw (Positions p.parts))
include len

lemma size :
    (p.addr.chosen j s).card = 2*(Fintype.card U/2) := by
  have l := p.table.left.seats_chosen len j s
  have r := p.table.right.seats_chosen len j s
  rw [← p.table.equal,p.half] at r
  rw [p.half] at l
  have eq := sum_add_sum_compl p.A (sel (p.addr.chosen j s))
  rw [sel_count,sel_count,sel_count,univ_inter,l,r] at eq
  exact_mod_cast (by linarith only [eq] : ((p.addr.chosen j s).card:ℝ) =
    2 * (↑(Fintype.card U/2):ℝ))

/-- The image contains every original except a single one in odd order. -/
theorem coverage :
    ((p.addr.chosen j s).image orig)ᶜ.card = Fintype.card U % 2 := by
  rw [card_compl,card_image_of_injOn (p.table.injective j s),p.size len j s]
  omega

theorem sizes (i : Fin q) :
    (p.addr.cls j s p.A i).card = Roles.count p.b j p.A.card i ∧
    (p.addr.cls j s p.Aᶜ i).card = Roles.count p.b j p.A.card i := by
  refine ⟨p.table.left.class_size len j i s,?_⟩
  exact (p.table.right.class_size len j i s).trans (by rw [p.table.equal])

theorem ordinary (i : Fin q) (h : i ≠ j) :
    (p.addr.cls j s p.A i).card = p.A.card/(p.b*q) ∧
    (p.addr.cls j s p.Aᶜ i).card = p.A.card/(p.b*q) := by
  simpa [Roles.count,h] using p.sizes len j s i

end Plan

end Lovasz.Ten.Layers
end

end PartPacketCoverage

/- Lovasz.PacketOpposite -/
section PartPacketOpposite

/-! # The union of the two classes counts exactly the neighbors on the opposite shore -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}

def other (A : Finset V) (x : V) := if x ∈ A then Aᶜ else A

lemma Table.opposite (z : Table R orig A k Λ p) (w : Lovasz.Metric.OnGraph Γ W)
    (j i : Fin q) (s : Draw X) (x : V) :
    W.mass x (p.cls j s (other A x) i) =
      W.mass x (p.pick j (fun _ => {i}) s) := by
  rw [mass_as_sum,mass_as_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases e : Γ.Adj x y
  · have a : y ∈ other A x := by
      unfold other
      split
      · next h => exact mem_compl.mpr ((z.side _ _ e).mp h)
      exact (z.side _ _ e.symm).mpr (by assumption)
    have eq : y ∈ p.cls j s (other A x) i ↔ y ∈ p.pick j (fun _ => {i}) s := by
      simp [Address.cls_iff,Address.pick_iff,a]
    exact congrArg (W.w x y * ·) (if_congr eq rfl rfl)
  simp [w x y e]

lemma Address.all_classes (p : Address V X b) (j : Fin q) (s : Draw X)
    (A : Finset V) :
    p.chosen j s = (univ.biUnion fun i => p.cls j s A i) ∪
      (univ.biUnion fun i => p.cls j s Aᶜ i) := by
  ext x
  by_cases h : x ∈ A <;> simp [Address.chosen_iff,Address.cls_iff,h]

omit [Fintype V] in
lemma Address.disjoint (p : Address V X b) (j : Fin q) (s : Draw X)
    {i u : Fin q} (ne : i ≠ u) (A B : Finset V) :
    Disjoint (p.cls j s A i) (p.cls j s B u) :=
  disjoint_left.mpr fun _ h m => ne (p.class_unique j s h m)

end Lovasz.Ten.Layers
end

end PartPacketOpposite

/- Lovasz.PacketAssignment -/
section PartPacketAssignment

/-! # Part (a) of the balanced classes lemma with common block colors -/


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
open Shuffle Roles
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}

/-- The exact combinatorial content of class selection and all three
neighbor estimates. The hypotheses do not require any walk tests. -/
structure Assigned (T : SimpleGraph V) (d : ℕ) (p : Plan R orig q Λ)
    (j : Fin q) (s : Draw (Positions p.parts)) (W F : Weight V) : Prop where
  walks : Walks Γ T R W F d
  different : Set.InjOn orig (↑(p.addr.chosen j s) : Set V)
  missed : ((p.addr.chosen j s).image orig)ᶜ.card = Fintype.card U % 2
  sizes : ∀ i, (p.addr.cls j s p.A i).card = Roles.count p.b j p.A.card i ∧
    (p.addr.cls j s p.Aᶜ i).card = Roles.count p.b j p.A.card i
  cover : p.addr.chosen j s = (univ.biUnion fun i => p.addr.cls j s p.A i) ∪
    (univ.biUnion fun i => p.addr.cls j s p.Aᶜ i)
  rows : ∀ i x, ∀ H ∈ ({R,W,F} : Finset (Weight V)),
    |H.mass x (p.addr.cls j s (other p.A x) i) - 1/↑(p.b*q)| ≤ 1/Λ^1000

namespace Plan
variable (p : Plan R orig q Λ) {W F : Weight V}

theorem assigned (prep : Seven.Prepared G Γ J orig Z R d n)
    (r : Room d (scale d) Λ) (num : q = qCount (scale d))
    (j : Fin q) (s : Draw (Positions p.parts)) (w : Walks Γ J R W F d)
    (ok : NeighborTests R W F p.addr j Λ s) : Assigned J d p j s W F := by
  have len := p.scale_ok r num
  refine ⟨w,p.table.injective j s,p.coverage len j s,p.sizes len j s,
    p.addr.all_classes j s _,fun i x H h => ?_⟩
  have sup : Lovasz.Metric.OnGraph Γ H := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with a|a|a
    · rw [a]; exact prep.metric.supp
    · rw [a]; exact w.ordinary.supp
    rw [a]
    obtain ⟨_,_,u⟩ := w.frequent
    exact fun x y no => u.supp x y fun e => no (prep.graph.sub e)
  rw [p.table.opposite sup j i s x]
  exact ok.accurate r i x H h

end Plan

theorem eventually_assigned :
    ∀ᶠ d : ℕ in atTop, ∀ (U V : Type) [Fintype U] [Fintype V]
      (G : SimpleGraph U) (Γ J : SimpleGraph V) (orig : Γ →g G) (Z : Set U)
      (R : Weight V) (n : ℕ), Seven.Prepared G Γ J orig Z R d n →
      ∃ p : Plan R orig (qCount (scale d)) (ambient d),
        ∃ g : ↥p.parts → Fin (hues (ambient d)), Coloring R p.addr.key g ∧
          ∃ j s W F, Assigned J d p j s W F := by
  filter_upwards [eventually_plan,eventually_reserve 20001 le_rfl] with d plan r
    U V fu fv G Γ J orig Z R n prep
  obtain ⟨p⟩ := plan U V G Γ J orig Z R n prep
  have len := p.scale_ok r.toRoom rfl
  let j : Fin (qCount (scale d)) := ⟨qCount (scale d) - 1, Nat.sub_lt r.counts.1 (by decide)⟩
  obtain ⟨g,col⟩ := p.table.painted prep len p.cap r
  obtain ⟨W,F,s,w,ok⟩ := p.table.first_draw prep len p.cap r j
  exact ⟨p,g,col,j,s,W,F,p.assigned prep r.toRoom rfl j s w ok⟩

end Lovasz.Ten.Layers
end

end PartPacketAssignment

/- Lovasz.PacketRatio -/
section PartPacketRatio

/-! # Identifying the role count and expressing the row error as a relative error -/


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
open Shuffle Roles
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}

namespace Plan
variable (p : Plan R orig q Λ)

lemma lifts (prep : Seven.Prepared G Γ J orig Z R d n) (dp : 0 < d) :
    p.b = if G.IsBipartite then 1 else 2 := by
  have eq := card_add_card_compl p.A
  rw [← p.table.equal] at eq
  have sz := shore_size prep.linked prep.degrees dp p.table.side
  have half := p.half
  have cases : p.b = 1 ∨ p.b = 2 := by have := p.bp; have := p.cap; omega
  rcases prep.locations with ⟨bip,e,_⟩|⟨bip,e,_⟩
  · rw [ite_eq_left bip]
    have count := Fintype.card_congr e.toEquiv
    rcases cases with h|h
    · exact h
    rw [h] at half
    omega
  rw [ite_eq_right bip]
  have count := Fintype.card_congr e.toEquiv
  rw [Fintype.card_sum] at count
  rcases cases with h|h
  · rw [h] at half
    omega
  exact h

lemma class_error (j : Fin q) (i : Fin q) :
    |(Roles.count p.b j p.A.card i:ℝ) - (1/↑(p.b*q))*p.A.card| ≤ 2*(q:ℝ) := by
  have a := rounding (Nat.mul_pos p.bp (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)) j {i} p.A.card
  have h : (↑(p.b*q:ℕ):ℝ) ≤ 2*q := by exact_mod_cast Nat.mul_le_mul_right q p.cap
  simpa only [ideal,card_singleton,Nat.cast_one,seats,sum_singleton] using a.trans h

end Plan

variable {p : Plan R orig q Λ} {j : Fin q} {s : Draw (Positions p.parts)} {W F : Weight V}

lemma Assigned.relative (a : Assigned J d p j s W F)
    (len : Length (p.b*q) (blockSize (p.b*q) Λ) Λ) (lp : 0 < Λ)
    (i : Fin q) (x : V) (H : Weight V) (h : H ∈ ({R,W,F} : Finset (Weight V))) :
    |H.mass x (p.addr.cls j s (other p.A x) i) - 1/↑(p.b*q)| ≤
      1/Λ^999 * (1/↑(p.b*q)) := by
  have pos : (0:ℝ) < ↑(p.b*q:ℕ) := by exact_mod_cast len.roles
  refine (a.rows i x H h).trans ?_
  rw [one_div_mul_one_div,pow_succ Λ 999]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith only [len.role_le,pos]) (by positivity))

end Lovasz.Ten.Layers
end

end PartPacketRatio

/- Lovasz.PacketCardinals -/
section PartPacketCardinals

/-! # Unions of actual classes and their two shore sizes -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}

namespace Address
variable (p : Address V X b) (j : Fin q) (s : Draw X)

def bundle (A : Finset V) (L : Finset (Fin q)) := L.biUnion (p.cls j s A)

omit [Fintype V] in
lemma bundle_iff : x ∈ p.bundle j s A L ↔ ∃ i ∈ L, x ∈ p.cls j s A i :=
  mem_biUnion

omit [Fintype V] in
lemma contained : p.bundle j s A L ⊆ A := by
  intro x h
  obtain ⟨i,_,hi⟩ := (p.bundle_iff j s).mp h
  exact ((p.cls_iff j s i).mp hi).1

lemma both_unions :
    p.pick j (lists A L M) s = p.bundle j s A L ∪ p.bundle j s Aᶜ M := by
  ext x
  rw [mem_union,bundle_iff,bundle_iff,union_iff]

lemma union_size (A : Finset V) (L : Finset (Fin q))
    (v : View Γ R A k Λ p) (len : Length (b*q) k Λ) :
    (p.bundle j s A L).card = seats b j A.card L := by
  have a := v.exact_count len j (J := fun _ => L) (L := L) (by simp) s
  have e : A ∩ p.pick j (fun _ => L) s = p.bundle j s A L := by
    ext x
    by_cases a : x ∈ A <;> simp [a,pick_iff,bundle_iff,cls_iff]
  rw [sel_count,e] at a
  exact_mod_cast a

omit [Fintype V] in
lemma nonempty (ne : (p.bundle j s A L).Nonempty) : L.Nonempty := by
  obtain ⟨_,h⟩ := ne
  obtain ⟨i,a,_⟩ := (p.bundle_iff j s).mp h
  exact ⟨i,a⟩

end Address

end Lovasz.Ten.Layers
end

end PartPacketCardinals

/- Lovasz.PacketBilinear -/
section PartPacketBilinear

/-! # Bilinear recombination of walk tests over the two pairs of positions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V J K : Type} [Fintype V] [Fintype J] [Fintype K] {R : Weight V}
  {x y : V} {f : V → ℝ} {Λ : ℝ}

lemma move_inner (w : V → V → J → ℝ) :
    (∑ x, ∑ y, ∑ i, w x y i) = ∑ i, ∑ x, ∑ y, w x y i := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma expand_prod (a : J → ℝ) (b : K → ℝ) :
    (∑ i, a i) * (∑ j, b j) = ∑ t : J × K, a t.1 * b t.2 := by
  rw [Fintype.sum_prod_type,sum_mul]
  simp only [Finset.mul_sum]

def across (a b : V → V → V → ℝ) (f : V → ℝ) (x y : V) :=
  ∑ u, ∑ v, a x y u * b y x v * gap f u v

lemma spread_sum {A : V → V → V → ℝ} {a : J → V → V → V → ℝ}
    (eq : ∀ x y u, A x y u = ∑ i, a i x y u) (f : V → ℝ) (x y : V) :
    spread A f x y = ∑ t : J × J, across (a t.1) (a t.2) f x y := by
  unfold spread across
  simp only [eq,expand_prod]
  simp only [sum_mul]
  exact move_inner (fun u v (t : J × J) => a t.1 x y u * a t.2 y x v * gap f u v)

lemma toll_sum (R : Weight V) {h g : V → V → ℝ}
    {a : J → V → V → ℝ} {b : K → V → V → ℝ}
    (l : ∀ x y, h x y = ∑ i, a i x y) (r : ∀ x y, g x y = ∑ i, b i x y) :
    toll R h g = ∑ i, ∑ j, toll R (a i) (b j) := by
  unfold toll
  have e (x y) : R.w x y * h x y * g x y =
      ∑ t : J × K, R.w x y * a t.1 x y * b t.2 x y := by
    rw [l,r,mul_assoc,expand_prod,Finset.mul_sum]
    simp only [mul_assoc]
  simp only [e]
  rw [move_inner (fun x y (t : J × K) => R.w x y * a t.1 x y * b t.2 x y),
    Fintype.sum_prod_type]

lemma toll_sum_left (R : Weight V) {h : V → V → ℝ} (g : V → V → ℝ)
    {a : J → V → V → ℝ} (l : ∀ x y, h x y = ∑ i, a i x y) :
    toll R h g = ∑ i, toll R (a i) g := by
  unfold toll
  simp only [l,Finset.mul_sum,sum_mul]
  exact move_inner (fun x y i => R.w x y * a i x y * g x y)

end Lovasz.Ten.Layers
end

end PartPacketBilinear

/- Lovasz.PacketFlags -/
section PartPacketFlags

/-! # The four shore choices at each class index -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}

/-- A class can be included on the positive shore, the negative shore,
both, or neither. There are just four flags at each class index. -/
abbrev Flag (q : ℕ) := Fin q × (Bool → Bool)

def flag (L M : Finset (Fin q)) (i : Fin q) : Flag q :=
  (i,fun b => if b then decide (i ∈ L) else decide (i ∈ M))

def enabled (A : Finset V) (a : Flag q) (x : V) := a.2 (decide (x ∈ A)) = true

omit [Fintype V] in
lemma flag_eq (A : Finset V) (L M : Finset (Fin q)) (i : Fin q) (x : V) :
    enabled A (flag L M i) x ↔ i ∈ lists A L M x := by
  by_cases h : x ∈ A <;> simp [enabled,flag,lists,h]

namespace Address

variable (p : Address V X b) (j : Fin q) (A : Finset V) (L M : Finset (Fin q))

def bit (a : Flag q) (x : V) (s : Draw X) :=
  if enabled A a x then p.mark j (fun _ => {a.1}) x s else 0

def pairBit (a b' : Flag q) (x y : V) (s : Draw X) :=
  p.bit j A a x s * p.bit j A b' y s

omit [Fintype I] in
lemma bit_sum (x : V) (s : Draw X) :
    p.mark j (lists A L M) x s = ∑ i, p.bit j A (flag L M i) x s := by
  rw [← p.label,p.unions]
  have e : (univ.filter (fun i => enabled A (flag L M i) x)) = lists A L M x := by
    ext i
    simp [flag_eq]
  unfold bit
  rw [← sum_filter,e]
  exact sum_congr rfl fun i _ => p.label j (fun _ => {i}) s x

omit [Fintype I] in
lemma pair_sum (x y : V) (s : Draw X) :
    p.mark j (lists A L M) x s * p.mark j (lists A L M) y s =
      ∑ u : Fin q × Fin q, p.pairBit j A (flag L M u.1) (flag L M u.2) x y s := by
  rw [p.bit_sum,p.bit_sum,expand_prod]
  rfl
end Address

end Lovasz.Ten.Layers
end

end PartPacketFlags

/- Lovasz.PacketDecompose -/
section PartPacketDecompose

/-! # Centering commutes with expansion into individual class indicators -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}

namespace Address

variable (p : Address V X b) (j : Fin q) (A : Finset V)
  (L M : Finset (Fin q)) (s : Draw X)

def centerBit (a : Flag q) (s : Draw X) (x : V) :=
  p.bit j A a x s - avg (p.bit j A a x)

def centerPair (a : Flag q × Flag q) (s : Draw X) (x y : V) :=
  p.pairBit j A a.1 a.2 x y s - avg (p.pairBit j A a.1 a.2 x y)

def unionBit (x : V) :=
  sel (p.pick j (lists A L M) s) x - p.first j (lists A L M) x

def unionPair (x y : V) :=
  both (p.pick j (lists A L M) s) x y - p.second j (lists A L M) x y

lemma center_sum (x : V) :
    p.unionBit j A L M s x = ∑ i, p.centerBit j A (flag L M i) s x := by
  have e : p.first j (lists A L M) x =
      ∑ i, avg (p.bit j A (flag L M i) x) := by
    refine Eq.trans ?_ (Shuffle.sum univ (fun t i => p.bit j A (flag L M i) x t))
    exact congrArg avg (funext (p.bit_sum j A L M x))
  simp only [unionBit,label,e,p.bit_sum,centerBit,sum_sub_distrib]

lemma centered_pair_sum (x y : V) :
    p.unionPair j A L M s x y =
      ∑ u : Fin q × Fin q, p.centerPair j A (flag L M u.1,flag L M u.2) s x y := by
  have e : p.second j (lists A L M) x y =
      ∑ u : Fin q × Fin q, avg (p.pairBit j A (flag L M u.1) (flag L M u.2) x y) := by
    refine Eq.trans ?_ (Shuffle.sum univ
      (fun t (u : Fin q × Fin q) => p.pairBit j A (flag L M u.1) (flag L M u.2) x y t))
    exact congrArg avg (funext (p.pair_sum j A L M x y))
  simp only [unionPair,both,label,e,p.pair_sum,centerPair,sum_sub_distrib]

end Address

end Lovasz.Ten.Layers
end

end PartPacketDecompose

/- Lovasz.PacketEnds -/
section PartPacketEnds

/-! # Separating the two filtered endpoints by class index -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}

namespace Address

variable (p : Address V X b) (j : Fin q) (A : Finset V)
  (L M : Finset (Fin q)) (s : Draw X) (R : Weight V) (color : V → C)

def endBit (a : Flag q) (x y u : V) :=
  if color u ≠ color x ∧ color u ≠ color y then
    R.w x u * p.bit j A a u s else 0

omit [Fintype I] in
lemma end_sum (x y u : V) :
    thin R (p.pick j (lists A L M) s) color x y u =
      ∑ i, p.endBit j A s R color (flag L M i) x y u := by
  unfold endBit
  by_cases e : color u ≠ color x ∧ color u ≠ color y
  · simp only [ite_eq_left e,← Finset.mul_sum,← bit_sum,← label]
    by_cases h : u ∈ p.pick j (lists A L M) s <;> simp [thin,sel,h,e]
  simp [thin,e]

def ends (a : Flag q × Flag q) (f : V → ℝ) :=
  across (p.endBit j A s R color a.1) (p.endBit j A s R color a.2) f

omit [Fintype I] in
lemma ends_sum (f : V → ℝ) (x y : V) :
    spread (thin R (p.pick j (lists A L M) s) color) f x y =
      ∑ u : Fin q × Fin q, p.ends j A s R color (flag L M u.1,flag L M u.2) f x y :=
  spread_sum (a := fun i => p.endBit j A s R color (flag L M i))
    (p.end_sum j A L M s R color) f x y

end Address

end Lovasz.Ten.Layers
end

end PartPacketEnds

/- Lovasz.PacketBundle -/
section PartPacketBundle

/-! # Absorbing up to four class indices in each error -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V J K : Type} [Fintype V] [Fintype J] [Fintype K] {R : Weight V}
  {x y : V} {f : V → ℝ} {Λ : ℝ}

def Arity (J : Type) [Fintype J] (Λ : ℝ) := (Fintype.card J:ℝ) ≤ Λ^2

lemma short_fin {q : ℕ} (one : 1 ≤ Λ) (small : (q:ℝ) ≤ Λ) : Arity (Fin q) Λ := by
  rw [Arity,Fintype.card_fin]
  exact small.trans (le_self_pow₀ one (by decide))

lemma short_pairs {q : ℕ} (small : (q:ℝ) ≤ Λ) : Arity (Fin q × Fin q) Λ := by
  rw [Arity,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (by positivity) small 2

lemma group_error (one : 1 ≤ Λ) (cost : ℝ) (nn : 0 ≤ cost)
    (a : J → ℝ) (size : (Fintype.card J:ℝ) ≤ Λ^4)
    (test : ∀ i, |a i| ≤ 1/Λ^150 * cost) :
    |∑ i, a i| ≤ 1/Λ^120 * cost := by
  have lp : 0 < Λ := by linarith
  have fee : (Fintype.card J:ℝ) * (1/Λ^150) ≤ 1/Λ^120 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ Λ^4*Λ^120 := mul_le_mul_of_nonneg_right size (by positivity)
      _ = Λ^124 := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ one (by decide)
  calc
    _ ≤ ∑ i, |a i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : J, 1/Λ^150 * cost := sum_le_sum fun i _ => test i
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right fee nn

lemma group_one (one : 1 ≤ Λ) (cost : ℝ) (nn : 0 ≤ cost)
    (a : J → ℝ) (size : Arity J Λ)
    (test : ∀ i, |a i| ≤ 1/Λ^150 * cost) :
    |∑ i, a i| ≤ 1/Λ^120 * cost :=
  group_error one cost nn a ((show (Fintype.card J:ℝ) ≤ Λ^2 from size).trans
    (pow_le_pow_right₀ one (by decide))) test

lemma group_two (one : 1 ≤ Λ) (cost : ℝ) (nn : 0 ≤ cost)
    (a : J → K → ℝ) (size : Arity J Λ) (size' : Arity K Λ)
    (test : ∀ i j, |a i j| ≤ 1/Λ^150 * cost) :
    |∑ i, ∑ j, a i j| ≤ 1/Λ^120 * cost := by
  have h : (Fintype.card (J × K):ℝ) ≤ Λ^4 := by
    rw [Fintype.card_prod,Nat.cast_mul,show Λ^4 = Λ^2*Λ^2 by ring]
    exact mul_le_mul size size' (by positivity) (by positivity)
  simpa only [Fintype.sum_prod_type] using
    group_error one cost nn (fun t : J × K => a t.1 t.2) h (fun t => test _ _)

lemma relaxed (one : 1 ≤ Λ) {a cost : ℝ} (nn : 0 ≤ cost)
    (bound : |a| ≤ 1/Λ^120 * cost) :
    |a| ≤ 1/Λ^7 * cost := by
  have lp : 0 < Λ := by linarith
  exact bound.trans (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one (by decide))) nn)

end Lovasz.Ten.Layers
end

end PartPacketBundle

/- Lovasz.PacketProbes -/
section PartPacketProbes

/-! # A polynomial list of class tests, sufficient for all unions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}

/-- The list of walk tests requested before forming unions. A flag
is a class index and two bits. None of these tests indexes a subset
of classes. The binary label remains universally quantified. -/
structure Probes (R : Weight V) (A : Finset V) (p : Address V X b) (j : Fin q)
    (s : Draw X) (z : V → V) {C : Type} (color : V → C) (Λ : ℝ) : Prop where
  full : ∀ a, ∀ f, Binary f →
    |toll R (p.centerPair j A a s) (spread (free R) f)| ≤ 1/Λ^150 * R.energy f
  joint : ∀ a h, ∀ f, Binary f →
    |toll R (p.centerPair j A a s) (p.ends j A s R color h f)| ≤ 1/Λ^150 * R.energy f
  single : ∀ a h, ∀ f, Binary f →
    |toll R (fun x _ => p.centerBit j A a s x) (p.ends j A s R color h f)| ≤
      1/Λ^150 * R.energy f
  edges : ∀ a, ∀ f, Binary f →
    |toll R (p.centerPair j A a s) (gradient (signs A) (R.avg f))| ≤
      1/Λ^150 * R.energy f
  vertices : ∀ a, ∀ f, Binary f →
    |∑ x, signs A x * p.centerBit j A a s x * (R.avg f x - R.avg f (z x))| ≤
      1/Λ^150 * R.energy f

def twoFlags (L M : Finset (Fin q)) (u : Fin q × Fin q) :=
  (flag L M u.1, flag L M u.2)

lemma code_count (q : ℕ) : Fintype.card (Flag q) = q*4 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
  norm_num

end Lovasz.Ten.Layers
end

end PartPacketProbes

/- Lovasz.PacketExpand -/
section PartPacketExpand

/-! # The five test families control every union of classes on the two shores -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}

namespace Probes
variable (h : Probes R A p j s z color Λ)
  (one : 1 ≤ Λ) (small : (q:ℝ) ≤ Λ)
include h one small

lemma all_pairs (L M : Finset (Fin q)) (bin : Binary f) :
    |toll R (p.unionPair j A L M s) (spread (free R) f)| ≤ 1/Λ^120 * R.energy f := by
  rw [toll_sum_left R _ (a := fun u => p.centerPair j A (twoFlags L M u) s)
    (p.centered_pair_sum j A L M s)]
  exact group_one one _ (R.energy_nonneg _) _ (short_pairs small)
    (fun u => h.full (twoFlags L M u) f bin)

lemma all_edges (L M : Finset (Fin q)) (bin : Binary f) :
    |toll R (p.unionPair j A L M s) (gradient (signs A) (R.avg f))| ≤
      1/Λ^7 * R.energy f := by
  rw [toll_sum_left R _ (a := fun u => p.centerPair j A (twoFlags L M u) s)
    (p.centered_pair_sum j A L M s)]
  exact relaxed one (R.energy_nonneg _) (group_one one _ (R.energy_nonneg _) _
    (short_pairs small) (fun u => h.edges (twoFlags L M u) f bin))

lemma all_vertices (L M : Finset (Fin q)) (bin : Binary f) :
    |∑ x, signs A x * p.unionBit j A L M s x * (R.avg f x - R.avg f (z x))| ≤
      1/Λ^7 * R.energy f := by
  simp only [p.center_sum,Finset.mul_sum,sum_mul]
  rw [sum_comm]
  exact relaxed one (R.energy_nonneg _) (group_one one _ (R.energy_nonneg _) _
    (short_fin one small) (fun u => h.vertices (flag L M u) f bin))

lemma selected_pairs (L M : Finset (Fin q)) (bin : Binary f) :
    |toll R (p.unionPair j A L M s)
      (spread (thin R (p.pick j (lists A L M) s) color) f)| ≤
        1/Λ^120 * R.energy f := by
  rw [toll_sum R (a := fun u => p.centerPair j A (twoFlags L M u) s)
    (b := fun v => p.ends j A s R color (twoFlags L M v) f)
    (p.centered_pair_sum j A L M s) (p.ends_sum j A L M s R color f)]
  exact group_two one _ (R.energy_nonneg _) _ (short_pairs small) (short_pairs small)
    (fun u v => h.joint (twoFlags L M u) (twoFlags L M v) f bin)

lemma selected_single (L M : Finset (Fin q)) (bin : Binary f) :
    |toll R (fun x _ => p.unionBit j A L M s x)
      (spread (thin R (p.pick j (lists A L M) s) color) f)| ≤
        1/Λ^120 * R.energy f := by
  rw [toll_sum R (a := fun i x _ => p.centerBit j A (flag L M i) s x)
    (b := fun v => p.ends j A s R color (twoFlags L M v) f)
    (fun x _ => p.center_sum j A L M s x) (p.ends_sum j A L M s R color f)]
  exact group_two one _ (R.energy_nonneg _) _ (short_fin one small) (short_pairs small)
    (fun u v => h.single (flag L M u) (twoFlags L M v) f bin)

theorem checks (L M : Finset (Fin q)) (col : Colors R color t)
    (rows : ∀ x, |R.mass x (p.pick j (lists A L M) s) - t| ≤ 1/Λ^7) :
    Checks R A p j (lists A L M) s z color t Λ :=
  ⟨col,rows,fun _ => h.all_pairs one small L M,
    fun _ => h.selected_pairs one small L M,fun _ => h.selected_single one small L M,
    fun _ => h.all_vertices one small L M,fun _ => h.all_edges one small L M⟩

end Probes

end Lovasz.Ten.Layers
end

end PartPacketExpand

/- Lovasz.PacketAllLayers -/
section PartPacketAllLayers

/-! # One outcome works on every pair of unions of equal density -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}

variable {T : SimpleGraph V} {n : ℕ} {Z : Set U}

def AllLayers (R : Weight V) (A : Finset V) (p : Address V X b) (j : Fin q)
    (s : Draw X) (a d : ℕ) :=
  ∀ L M : Finset (Fin q), L.Nonempty →
    rate b j L A.card = rate b j M Aᶜ.card →
    Nonempty (Layer R (p.pick j (lists A L M) s) (signs A)
      a d (scale d) (ambient d) (rate b j L A.card))

variable [Fintype U]

theorem Table.all_layers (prep : Seven.Prepared G Γ T orig Z R d n)
    (v : Table R orig A k (ambient d) p) (r : Room d (scale d) (ambient d))
    (len : Length (b*q) k (ambient d)) (cap : b ≤ 2) (num : q = qCount (scale d))
    {g : I → Fin (hues (ambient d))} (col : Coloring R p.key g)
    (rows : RowClose R p j (ambient d) s)
    (tests : Probes R A p j s (v.anchor len.kp) (fun x => g (p.key x)) (ambient d)) :
    AllLayers R A p j s Z.ncard d := by
  intro L M ne eq
  have bd := Nat.mul_le_mul_right q cap
  have w := rate_width (j := j) r len v.left.size bd ne
  have wide := r.width (t := rate b j L A.card) (by rwa [← num])
  have qp : (q:ℝ) ≤ ambient d := by
    have sub : (q:ℝ) ≤ ↑(b*q) := by
      exact_mod_cast Nat.le_mul_of_pos_left q (Nat.pos_of_mul_pos_right len.roles)
    linarith only [sub,len.role_le,r.lp]
  have a := col.good (Fintype.card_fin _) r wide
  have h := v.union_rows len r prep.metric.supp rows (L := L) rfl eq.symm
  exact v.realized prep r len bd num ne rfl eq.symm s (tests.checks r.one qp L M a h)

/-- Only the listed walk tests still need an exclusion budget. The
local row families are already included and share this same draw. -/
theorem Table.select (prep : Seven.Prepared G Γ T orig Z R d n)
    (v : Table R orig A k (ambient d) p) (r : Reserve d (scale d) (ambient d) c)
    (len : Length (b*q) k (ambient d)) (cap : b ≤ 2) (num : q = qCount (scale d))
    {g : I → Fin (hues (ambient d))} (col : Coloring R p.key g)
    (extra : Ensures (law X) (gauge (ambient d) c) (fun _ => gauge (ambient d) c / 4)
      (fun s => Probes R A p j s (v.anchor len.kp) (fun x => g (p.key x)) (ambient d))) :
    ∃ P F s, Walks Γ T R P F d ∧ NeighborTests R P F p j (ambient d) s ∧
      AllLayers R A p j s Z.ncard d := by
  obtain ⟨P,F,s,w,h,test⟩ := v.joint_draw prep len cap r j extra
  exact ⟨P,F,s,w,h,v.all_layers prep r.toRoom len cap num col h.1 test⟩

end Lovasz.Ten.Layers
end

end PartPacketAllLayers

/- Lovasz.PacketActual -/
section PartPacketActual

/-! # The layer statements with density defined by cardinality -/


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
open Shuffle Roles
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {L M : Finset (Fin q)} {a : ℕ}

namespace Plan
variable (p : Plan R orig q (ambient d)) (j : Fin q) (s : Draw (Positions p.parts))

def pos (L : Finset (Fin q)) := p.addr.bundle j s p.A L

def neg (M : Finset (Fin q)) := p.addr.bundle j s p.Aᶜ M

lemma apart (L M : Finset (Fin q)) : Disjoint (p.pos j s L) (p.neg j s M) :=
  disjoint_left.mpr fun _ l r => (mem_compl.mp (p.addr.contained j s r)) (p.addr.contained j s l)

lemma layer_of_sizes (all : AllLayers R p.A p.addr j s a d)
    (len : Length (p.b*q) (blockSize (p.b*q) (ambient d)) (ambient d))
    (ne : (p.pos j s L).Nonempty) (eq : (p.pos j s L).card = (p.neg j s M).card) :
    Nonempty (Layer R (p.pos j s L ∪ p.neg j s M) (signs p.A)
      a d (scale d) (ambient d) ((p.pos j s L).card / (p.A.card:ℝ))) := by
  have l := p.addr.union_size j s p.A L p.table.left len
  have h := p.addr.union_size j s p.Aᶜ M p.table.right len
  have r : rate p.b j L p.A.card = rate p.b j M p.Aᶜ.card := by
    unfold rate
    rw [← l,← h,p.table.equal]
    exact congrArg (fun m : ℕ => (m:ℝ) / (p.Aᶜ.card:ℝ)) eq
  have got := all L M (p.addr.nonempty j s ne) r
  unfold pos neg
  rw [← Address.both_unions,l]
  exact got

end Plan

end Lovasz.Ten.Layers
end

end PartPacketActual

/- Lovasz.PacketSend -/
section PartPacketSend

/-! # Sending signed loads to the selected graph along contacts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

open Lovasz.Nine Lovasz.Nine.Interface
variable {σ : V → ℝ} {a d D Λ k α : ℝ} {x : ↥(arcs R S σ) → Bool}

/-- Apply the binary criterion on the receiving graph. Testing
constant functions also gives balance, even if the layer is empty. -/
theorem Layer.route (L : Layer R S σ a d D Λ t) (A : Admissible d D Λ k)
    (H : Rounded (ori R S σ) L.weights.X k (error Λ k) x)
    (h : ↥S → ℝ) (an : 0 ≤ α) (cap : ∀ i, |h i| ≤ α)
    (charge : ∀ f, Binary f → |∑ i, h i * R.avg f i.val| ≤ α*t*R.energy f) :
    ∃ l, (ori R S σ).div l = h ∧ ∀ i, |l i| ≤ 128000*α/k * kept x i := by
  have kn := A.pos
  have nn (i) : 0 ≤ kept x i := by rcases is_binary x i with e|e <;> simp [e]
  apply ((ori R S σ).cut_criterion h (kept x) (128000*α/k) nn (by positivity)).mpr
  intro u bin
  obtain ⟨F,hf,eq,ext⟩ := L.send_extension A H bin
  have z := charge F hf
  have bound : |(∑ i, h i*u i) - ∑ i, h i * R.avg F i.val| ≤ α * penalty R S F := by
    rw [← eq,← sum_sub_distrib,penalty,sum_subtype S (fun _ => Iff.rfl),Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_right (cap i) (abs_nonneg _)
  have endpt : |∑ i, h i*u i| ≤ α*(t*R.energy F+penalty R S F) := by
    rw [abs_le] at z bound ⊢
    constructor <;> linarith only [z.1,z.2,bound.1,bound.2]
  refine endpt.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ kn]
  linarith only [mul_le_mul_of_nonneg_left ext an]

variable {U : Type} [Fintype U]

/-- The contacts of each sender define a probability measure on the
receiving layer. We keep the per-vertex load separate from the cost on
smoothed binary tests. -/
structure Contacts (R : Weight V) (S : Finset V) (src : U → V) (t α : ℝ) where
  μ : U → ↥S → ℝ
  nn : ∀ i j, 0 ≤ μ i j
  one : ∀ i, ∑ j, μ i j = 1
  light : ∀ j, ∑ i, μ i j ≤ α
  variation : ∀ f, Binary f →
    ∑ i, ∑ j, μ i j * |R.avg f (src i)-R.avg f j.val| ≤ α*t*R.energy f

namespace Contacts
variable {src : U → V} (C : Contacts R S src t α) {h : U → ℝ}

def send (C : Contacts R S src t α) (h : U → ℝ) (j : ↥S) := ∑ i, h i*C.μ i j

lemma bound (cap : ∀ i, |h i| ≤ 1) (j : ↥S) : |C.send h j| ≤ α := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans (C.light j))
  rw [abs_mul,abs_of_nonneg (C.nn i j)]
  exact mul_le_of_le_one_left (C.nn i j) (cap i)

lemma moved (cap : ∀ i, |h i| ≤ 1) (hf : Binary f) :
    |(∑ i, h i * R.avg f (src i)) - ∑ j, C.send h j * R.avg f j.val| ≤ α*t*R.energy f := by
  have eq (i) : h i * R.avg f (src i) = ∑ j, h i * C.μ i j * R.avg f (src i) := by
    rw [← sum_mul,← Finset.mul_sum,C.one,mul_one]
  unfold send
  simp only [sum_mul]
  conv_lhs => arg 1; rhs; rw [sum_comm]
  simp_rw [eq]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (C.variation f hf))
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,abs_mul,abs_mul,abs_of_nonneg (C.nn i j)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (C.nn i j) (cap i)) (abs_nonneg _)

/-- Signed transport, manuscript lines 958–980. -/
theorem transport (L : Layer R S σ a d D Λ t) (A : Admissible d D Λ k)
    (H : Rounded (ori R S σ) L.weights.X k (error Λ k) x)
    (an : 0 ≤ α) (cap : ∀ i, |h i| ≤ 1)
    (charge : ∀ f, Binary f → |∑ i, h i * R.avg f (src i)| ≤ α*t*R.energy f) :
    ∃ l, (ori R S σ).div l = C.send h ∧ ∀ i, |l i| ≤ 256000*α/k * kept x i := by
  rw [show 256000*α = 128000*(2*α) by ring]
  refine L.route A H _ (by positivity) (fun j => (C.bound cap j).trans (by linarith)) ?_
  intro f hf
  have z := C.moved cap hf
  have e := charge f hf
  rw [abs_le] at z e ⊢
  constructor <;> linarith only [z.1,z.2,e.1,e.2]

end Contacts

/-- Normalize an incidence matrix by its row sums. For binary entries
this is exactly uniform sampling from the contact set. -/
def normalize {src : U → V} (M : U → ↥S → ℝ) (kn : 0 < k)
    (nn : ∀ i j, 0 ≤ M i j) (lower : ∀ i, k/2 ≤ ∑ j, M i j)
    (upper : ∀ j, ∑ i, M i j ≤ α*k/2)
    (cost : ∀ f, Binary f →
      ∑ i, ∑ j, M i j * |R.avg f (src i)-R.avg f j.val| ≤ α*k*t/2*R.energy f) :
    Contacts R S src t α where
  μ i j := M i j / ∑ j, M i j
  nn i j := div_nonneg (nn i j) (sum_nonneg (fun j _ => nn i j))
  one i := by
    rw [← Finset.sum_div,div_self (ne_of_gt (lt_of_lt_of_le (by positivity) (lower i)))]
  light j := by
    have h := sum_le_sum (s := univ) fun i _ =>
      div_le_div_of_nonneg_left (nn i j) (by positivity : 0 < k/2) (lower i)
    rw [← Finset.sum_div] at h
    exact h.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [upper j]))
  variation f hf := by
    have h (i : U) (j : ↥S) :
        M i j / (∑ a, M i a) * |R.avg f (src i)-R.avg f j.val| ≤
        M i j * |R.avg f (src i)-R.avg f j.val| / (k/2) := by
      rw [← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (nn i j) (by positivity) (lower i)) (abs_nonneg _)
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans ?_
    simp only [← Finset.sum_div]
    rw [div_le_iff₀ (by positivity)]
    linarith only [cost f hf]

end Lovasz.Ten.Layers
end

end PartPacketSend

/- Lovasz.PacketConclusion -/
section PartPacketConclusion

/-! # Using concrete class unions for matching trials -/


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

/-- The unions are quantified after the assignment. The last index and
the number of possible lifts are identified explicitly. -/
def Packets (J : SimpleGraph V) (d a : ℕ) (p : Plan R orig q (ambient d)) (j : Fin q)
    (s : Draw (Positions p.parts)) (W F : Weight V) : Prop :=
  p.b = (if G.IsBipartite then 1 else 2) ∧ j.val = q - 1 ∧ Assigned J d p j s W F ∧
  Room d (scale d) (ambient d) ∧
  (∀ k : ℝ, scale d ≤ k → k ≤ scale d ^ 1080 → Admissible d (scale d) (ambient d) k) ∧
  ∀ L M : Finset (Fin q), (p.pos j s L).Nonempty →
    (p.pos j s L).card = (p.neg j s M).card →
    Nonempty (Layer R (p.pos j s L ∪ p.neg j s M) (signs p.A)
      a d (scale d) (ambient d) ((p.pos j s L).card / (p.A.card:ℝ)))

namespace Packets
variable (w : Packets J d a p j s W F)
  (ne : (p.pos j s L).Nonempty) (eq : (p.pos j s L).card = (p.neg j s M).card)

def layer (w : Packets J d a p j s W F)
    (ne : (p.pos j s L).Nonempty) (eq : (p.pos j s L).card = (p.neg j s M).card) :=
  Classical.choice (w.2.2.2.2.2 L M ne eq)

def batch (w : Packets J d a p j s W F) (prep : Seven.Prepared G Γ J orig Z R d n)
    (ne : (p.pos j s L).Nonempty) (eq : (p.pos j s L).card = (p.neg j s M).card)
    {k : ℝ} (lo : scale d ≤ k) (hi : k ≤ scale d ^ 1080) :
    Returns.Batch ↥(arcs R (p.pos j s L ∪ p.neg j s M) (signs p.A))
      V ↥(p.pos j s L ∪ p.neg j s M) :=
  (w.layer ne eq).batch (w.2.2.2.2.1 k lo hi) prep.metric prep.low

theorem restricted (S : Finset V) (small : (S.card:ℝ) < a/(d:ℝ)^3) :
    ((((kernel R).window (p.pos j s L ∪ p.neg j s M)).window S).scaleBy
      ((p.pos j s L).card / (p.A.card:ℝ))
      (w.layer ne eq).row.tp.le).Op (scale d ^ (-45:ℝ)) :=
  (w.layer ne eq).norm w.2.2.2.1 S small

end Packets

end Lovasz.Ten.Layers
end

end PartPacketConclusion

/- Lovasz.EightNeighbor -/
section PartEightNeighbor

/-! # A weighted average finds a paired neighbor with small combined error -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

variable {V : Type} [Fintype V]

namespace Pairs
variable (P : Pairs I V)

def incident (x : V) := univ.filter fun i => P.a i = x ∨ P.b i = x

def other (x : V) (j : I) := if P.a j = x then P.b j else P.a j

/-- Scale τ is Λ^(-1000). The pointwise estimate is needed only between
neighbors of the two ends of a listed pair. -/
structure Geometry : Prop where
  degree : ∀ x, (P.incident x).Nonempty → 1 ≤ ∑ j ∈ P.incident x, P.μ j
  thin : ∀ x y, 2 * (∑ j ∈ (P.incident x).filter (fun j => P.other x j = y), P.μ j) ≤ P.τ
  residual : ∀ v, size (v - P.W.avg v) ≤ 2 * P.W.energy v
  smooth : ∀ i, ∀ j ∈ P.incident (P.a i), ∀ k ∈ P.incident (P.b i), ∀ v,
    (P.W.avg v (P.other (P.a i) j) - P.W.avg v (P.other (P.b i) k))^2 ≤ P.τ * P.W.energy v

lemma other_grad (v) (x : V) {j} (h : j ∈ P.incident x) :
    (v x - v (P.other x j))^2 = P.grad v j ^ 2 := by
  unfold other grad
  split
  · rename_i e; rw [e]
  · rename_i e
    rw [(mem_filter.mp h).2.resolve_left e,sub_sq_comm]

lemma weighted_avg (g : P.Geometry) (v : V → ℝ) (x : V) :
    ∑ j ∈ P.incident x, P.μ j * (v (P.other x j) - P.W.avg v (P.other x j))^2 ≤
      P.τ * P.W.energy v := by
  let t (y) := (v y - P.W.avg v y)^2
  have bound : (∑ j ∈ P.incident x, P.μ j * t (P.other x j)) ≤
      (P.τ / 2) * size (v-P.W.avg v) := by
    rw [← sum_fiberwise_of_maps_to (g := P.other x) (s := P.incident x) (t := univ)
        (fun _ _ => mem_univ _) (fun j => P.μ j * t (P.other x j)),size,mul_sum]
    refine sum_le_sum fun y _ => ?_
    let S := (P.incident x).filter (fun j => P.other x j = y)
    have cap : (∑ j ∈ S, P.μ j) ≤ P.τ/2 := by
      unfold S
      linarith only [g.thin x y]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cap (sq_nonneg _))
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [(mem_filter.mp hj).2]
    exact le_rfl
  refine bound.trans ?_
  have h := mul_le_mul_of_nonneg_left (g.residual v) P.pos.le
  linarith only [h]

lemma raw_energy (u v) : P.τ * P.W.energy v ≤ P.raw u v := by
  unfold raw
  linarith only [P.weight_nn u,size_nn (u - P.grad v)]

lemma other_cost (g : P.Geometry) (u v) (x : V) :
    ∑ j ∈ P.incident x, P.μ j * ((v x - v (P.other x j))^2 +
      (v (P.other x j) - P.W.avg v (P.other x j))^2) ≤ 3 * P.raw u v := by
  simp_rw [mul_add,sum_add_distrib]
  have left : (∑ j ∈ P.incident x, P.μ j * (v x - v (P.other x j))^2) ≤
      P.weight (P.grad v) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (P.incident x))
      (f := fun j => P.μ j * (P.grad v j)^2) (fun j _ _ => mul_nonneg (P.nn j) (sq_nonneg _)))
    exact le_of_eq (sum_congr rfl fun j hj => by rw [P.other_grad _ _ hj])
  linarith only [left,P.weighted_avg g v x,P.grad_bound u v,P.raw_energy u v]

end Pairs

end Lovasz.Eight.Pattern
end

end PartEightNeighbor

/- Lovasz.EightLower -/
section PartEightLower

/-! # An explicit constant for the coordinate bound in the eighth draft, lines 1727–1751 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

variable {V : Type} [Fintype V]

namespace Pairs
variable (P : Pairs I V)

lemma close_neighbor (g : P.Geometry) (u v) (x : V) (ne : (P.incident x).Nonempty) :
    ∃ j ∈ P.incident x, (v x - v (P.other x j))^2 +
      (v (P.other x j) - P.W.avg v (P.other x j))^2 ≤ 3*P.raw u v := by
  let c (j : I) := (v x - v (P.other x j))^2 +
      (v (P.other x j) - P.W.avg v (P.other x j))^2
  obtain ⟨j,hj,m⟩ := (P.incident x).exists_min_image c ne
  refine ⟨j,hj,?_⟩
  have h : 0 ≤ c j := add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    c j ≤ (∑ k ∈ P.incident x, P.μ k) * c j := le_mul_of_one_le_left h (g.degree x ne)
    _ = ∑ k ∈ P.incident x, P.μ k * c j := sum_mul _ _ _
    _ ≤ ∑ k ∈ P.incident x, P.μ k * c k :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (m k hk) (P.nn k)
    _ ≤ _ := P.other_cost g u v x

lemma six_sq (u a b c d e f : ℝ) (h : u = a + b + c + d + e + f) :
    u^2 ≤ 6*(a^2 + b^2 + c^2 + d^2 + e^2 + f^2) := by
  linarith only [congrArg (fun t => u*t) h, sq_nonneg (6*a-u),sq_nonneg (6*b-u),
    sq_nonneg (6*c-u),sq_nonneg (6*d-u),sq_nonneg (6*e-u),sq_nonneg (6*f-u)]

lemma coordinate (g : P.Geometry) (u v) (i : I) : (u i)^2 ≤ 48 * P.raw u v := by
  obtain ⟨j,hj,l⟩ := P.close_neighbor g u v (P.a i) ⟨i,by simp [incident]⟩
  obtain ⟨k,hk,r⟩ := P.close_neighbor g u v (P.b i) ⟨i,by simp [incident]⟩
  let x := P.other (P.a i) j
  let y := P.other (P.b i) k
  have mid := (g.smooth i j hj k hk v).trans (P.raw_energy u v)
  have diff : (u i - P.grad v i)^2 ≤ P.raw u v := by
    refine (size_ge (u - P.grad v) i).trans ?_
    unfold raw
    linarith only [P.weight_nn u,mul_nonneg P.pos.le (P.W.energy_nonneg v)]
  have main := six_sq (u i) (u i - P.grad v i) (v (P.a i) - v x)
    (v x - P.W.avg v x) (P.W.avg v x - P.W.avg v y)
    (-(v y - P.W.avg v y)) (-(v (P.b i) - v y)) (by unfold grad; ring)
  rw [neg_sq,neg_sq] at main
  unfold x y at main
  linarith only [main,mid,diff,l,r]

lemma raw_lower (g : P.Geometry) (u v) (i : I) :
    2*u i^2 + P.weight u ≤ 100 * P.raw u v := by
  have w : P.weight u ≤ P.raw u v :=
    le_add_of_nonneg_right (add_nonneg (mul_nonneg P.pos.le (P.W.energy_nonneg v)) (size_nn _))
  linarith only [P.coordinate g u v i,w,P.raw_nn u v]

end Pairs

end Lovasz.Eight.Pattern
end

end PartEightLower

/- Lovasz.EightModel -/
section PartEightModel

/-! # Construction of a counting model for the actual paired graph and the specified coordinate -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

variable {V : Type} [Fintype V]

namespace Pairs
variable (P : Pairs I V)

/-- No lower bound on the label energy away from constants is used. -/
theorem make_model (g : P.Geometry) (i : I) {δ K : ℝ}
    (dp : 0 < δ) (low : ∀ j, δ ≤ P.μ j) (two : 2 ≤ K) :
    ∃ D : Model I, D.root = i ∧ D.δ = δ ∧ D.K = K ∧ D.C = 200 ∧ P.Represents D.Q ∧
      ∀ u j, 2 * u j ^ 2 + P.weight u ≤ D.Q u := by
  obtain ⟨Q,form⟩ := P.exists_form
  have strong (u) (j) : 2*u j^2 + P.weight u ≤ Q u := by
    obtain ⟨v,hv⟩ := form.attained u
    exact (P.raw_lower g u v j).trans_eq hv.symm
  have top (u) : Q u ≤ 200 * size u := by
    linarith only [form.compare u 0,P.raw_zero u]
  have bot (u) : δ * size u ≤ Q u := by
    linarith only [P.weight_lower low u,strong u i,sq_nonneg (u i)]
  have coord (u j) : 2*u j^2 ≤ Q u := by
    linarith only [strong u j,P.weight_nn u]
  exact ⟨⟨Q,i,200,δ,K,by norm_num,dp,(low i).trans (P.small i),two,coord,bot,top⟩,
    rfl,rfl,rfl,rfl,form,strong⟩

theorem counting (g : P.Geometry) (i : I) {Λ A K : ℝ} (lp : 0 < Λ) (large : 1 ≤ log Λ)
    (low : ∀ j, Λ^(-A) ≤ P.μ j) (two : 2 ≤ K) :
    ∃ D : Model I, D.root = i ∧ D.K = K ∧ P.Represents D.Q ∧
      (∀ u j, 2*u j^2 + P.weight u ≤ D.Q u) ∧
      (∀ u, D.Q u ≤ 200 * size u) ∧
      ∀ F : Finset (I → ℝ), (∀ u ∈ F, D.Accepted u) →
        (F.card:ℝ) ≤ Λ^(Model.exponent 200 A * K) := by
  obtain ⟨D,root,delta,energy,constant,form,strong⟩ :=
    P.make_model g i (by positivity) low two
  refine ⟨D,root,energy,form,strong,fun u => ?_,?_⟩
  · rw [← constant]
    exact D.top u
  intro F good
  rw [← constant,← energy]
  exact D.polynomial F good lp large delta.ge

end Pairs

end Lovasz.Eight.Pattern
end

end PartEightModel

/- Lovasz.EightDistances -/
section PartEightDistances

/-! # Recovering the paired-neighbor comparison from the metric lemma and short paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

variable {V : Type} [Fintype V]

namespace Pairs
variable (P : Pairs I V)

open SimpleGraph
variable {G : SimpleGraph V}

omit [Fintype V] in
lemma walk_bound (f : V → ℝ) {r : ℝ} (step : ∀ x y, G.Adj x y → |f x - f y| ≤ r)
    {x y : V} (w : G.Walk x y) : |f x - f y| ≤ (w.length:ℝ)*r := by
  induction w with
  | nil => simp
  | @cons x y z a p ih =>
    rw [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (abs_sub_le _ (f y) _).trans (add_le_add (step x y a) ih)

omit [Fintype I] in
lemma avg_walk {d m : ℝ} (low : Lovasz.Metric.Seven.Low G d P.W) (dp : 0 < d)
    (small : 9*m^2*(4*d^(-(1:ℝ)/2)) ≤ P.τ) (v : V → ℝ) {x y : V}
    (w : G.Walk x y) (short : (w.length:ℝ) ≤ m) :
    9 * (P.W.avg v x - P.W.avg v y)^2 ≤ P.τ * P.W.energy v := by
  let t := 4*d^(-(1:ℝ)/2)*P.W.energy v
  have en := P.W.energy_nonneg v
  have tn : 0 ≤ t := by unfold t; positivity
  have step (a b) (e : G.Adj a b) : |P.W.avg v a - P.W.avg v b| ≤ √t := by
    rw [Real.le_sqrt (abs_nonneg _) tn,sq_abs]
    exact low a b e v
  have l := (walk_bound (P.W.avg v) step w).trans
    (mul_le_mul_of_nonneg_right short (Real.sqrt_nonneg _))
  have l2 := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs,mul_pow,Real.sq_sqrt tn] at l2
  unfold t at l2
  linarith only [l2,mul_le_mul_of_nonneg_right small en]

lemma geometry {d m : ℝ} (low : Lovasz.Metric.Seven.Low G d P.W) (dp : 0 < d)
    (short : ∀ i, ∃ w : G.Walk (P.a i) (P.b i), (w.length:ℝ) ≤ m)
    (small : 9*m^2*(4*d^(-(1:ℝ)/2)) ≤ P.τ)
    (degree : ∀ x, (P.incident x).Nonempty → 1 ≤ ∑ j ∈ P.incident x, P.μ j)
    (thin : ∀ x y, 2 * (∑ j ∈ (P.incident x).filter (fun j => P.other x j = y), P.μ j) ≤ P.τ) :
    P.Geometry := by
  refine ⟨degree,thin,P.W.avg_error_sq,?_⟩
  intro i j hj k hk v
  let f := P.W.avg v
  have base (e) : 9*(P.grad f e)^2 ≤ P.τ * P.W.energy v := by
    obtain ⟨w,le⟩ := short e
    exact P.avg_walk low dp small v w le
  have left := base j
  have right := base k
  rw [← P.other_grad f _ hj] at left
  rw [← P.other_grad f _ hk] at right
  have mid := base i
  unfold grad at mid
  let a := f (P.a i)
  let b := f (P.b i)
  let x := f (P.other (P.a i) j)
  let y := f (P.other (P.b i) k)
  change (x-y)^2 ≤ _
  have chain : (x-y)^2 ≤ 3*((a-x)^2 + (a-b)^2 + (b-y)^2) := by
    linarith only [sq_nonneg ((x-a)-(a-b)),sq_nonneg ((x-a)-(b-y)),sq_nonneg ((a-b)-(b-y))]
  unfold a b x y at chain
  unfold x y
  linarith only [chain,left,mid,right]

end Pairs

end Lovasz.Eight.Pattern
end

end PartEightDistances

/- Lovasz.NineMetric -/
section PartNineMetric

/-! # The metric bound now only needs walks between the two listed endpoints -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Eight.Pattern Lovasz.Eight.Pattern.Pairs
variable {I V : Type} [Fintype I] [Fintype V]

namespace Cost
variable (P : Pairs I V)

open SimpleGraph

omit [Fintype I] in
lemma smooth_of_metric {G : SimpleGraph V} {d m : ℝ}
    (low : Lovasz.Metric.Seven.Low G d P.W) (dp : 0 < d)
    (short : ∀ i, ∃ w : G.Walk (P.a i) (P.b i), (w.length:ℝ) ≤ m)
    (small : m^2*(4*d^(-(1:ℝ)/2)) ≤ P.τ) : Smooth P := by
  intro i v
  obtain ⟨w,le⟩ := short i
  let t := 4*d^(-(1:ℝ)/2)*P.W.energy v
  have en := P.W.energy_nonneg v
  have tn : 0 ≤ t := by unfold t; positivity
  have step (a b) (e : G.Adj a b) : |P.W.avg v a - P.W.avg v b| ≤ √t := by
    rw [Real.le_sqrt (abs_nonneg _) tn,sq_abs]
    exact low a b e v
  have h := (walk_bound (P.W.avg v) step w).trans
    (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))
  have l := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt tn] at l
  unfold t at l
  linarith only [l,mul_le_mul_of_nonneg_right small en]

end Cost

end Lovasz.Nine
end

end PartNineMetric

/- Lovasz.PacketFrame -/
section PartPacketFrame

/-! # Color groups with a deterministic eligibility filter and random sublists -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation Lovasz.Sample Lovasz.Nine
open Lovasz.Eight.Pattern SimpleGraph Lovasz.Ten.Shortcuts
variable {V I : Type} [Fintype V] {X : I → Type} 
  {m : ℕ} {Λ : ℝ} {R : Weight V} {Γ : SimpleGraph V} {d : ℕ}

/-- The central step of a tuple. We allow loops because their signed
difference vanishes after averaging the two endpoints. -/
structure Middle (Γ : SimpleGraph V) (R : Weight V) (d : ℕ) (Λ : ℝ) where
  H : V → V → ℝ
  nn : ∀ x y, 0 ≤ H x y
  floor : ∀ x y, 0 < H x y → 1/(2*(d:ℝ)) ≤ H x y
  near : ∀ x y, 0 < H x y → ∃ w : Γ.Walk x y, (w.length:ℝ) ≤ Λ^10
  row : ∀ x, ∑ y, H x y ≤ Λ^10
  col : ∀ y, ∑ x, H x y ≤ Λ^10
  cost : ∀ f, Binary f → ∑ x, ∑ y, H x y * gap f x y ≤ Λ^10 * R.energy f

/-- An indicator uses the two middle blocks. In a filtered test the
random sublist can also read the two endpoint blocks. -/
structure Scene (X : I → Type) (m : ℕ) (Γ : SimpleGraph V) (R : Weight V)
    (d : ℕ) (Λ : ℝ) extends Middle Γ R d Λ where
  key : V → I
  size : ∀ i, ((fiber key i).card:ℝ) ≤ Λ^10
  color : I → Fin m
  colors : Coloring R key color
  positive : 0 < m
  filter : Bool
  obs : V → V → Shuffle.Draw X → ℝ
  bit : ∀ x y s, obs x y s = 0 ∨ obs x y s = 1
  local_obs : ∀ x y, Reads {key x,key y} (obs x y)
  take : V → V → Shuffle.Draw X → Prop
  local_take : ∀ a b, Lovasz.Selection.Depends
    (if filter then {key a,key b} else ∅) (take a b)

namespace Scene
abbrev Quad (V : Type) := (V × V) × V × V
variable (S : Scene X m Γ R d Λ)

def hue (x : V) := S.color (S.key x)
def weight (a : Quad V) := S.H a.1.1 a.1.2 * (R.w a.1.1 a.2.1 * R.w a.1.2 a.2.2)
def pair (a : Quad V) := (S.hue a.2.1,S.hue a.2.2)
def clean (a : Quad V) := S.filter = true →
  (S.hue a.2.1 ≠ S.hue a.1.1 ∧ S.hue a.2.1 ≠ S.hue a.1.2) ∧
  (S.hue a.2.2 ≠ S.hue a.1.1 ∧ S.hue a.2.2 ≠ S.hue a.1.2)
def group (g : Nine.Colors.Groups m) :=
  univ.filter fun a => S.pair a = g ∧ 0 < S.weight a ∧ S.clean a
abbrev Index (g : Nine.Colors.Groups m) := ↥(S.group g)
def wt (g : Nine.Colors.Groups m) (a : S.Index g) := S.weight a.val
def μ (g : Nine.Colors.Groups m) (a : S.Index g) :=
  Nine.Colors.norm (1/Λ^1000) m * S.wt g a

variable {S} {g : Nine.Colors.Groups m}
lemma info (a : S.Index g) : S.pair a.val = g ∧ 0 < S.weight a.val ∧ S.clean a.val :=
  (mem_filter.mp a.property).2

lemma weight_nn (S : Scene X m Γ R d Λ) (a : Quad V) : 0 ≤ S.weight a :=
  mul_nonneg (S.nn _ _) (mul_nonneg (R.nn _ _) (R.nn _ _))

lemma separate (a b : S.Index g) :
    Disjoint ({S.key a.val.1.1,S.key a.val.1.2} : Finset I)
      (if S.filter then {S.key b.val.2.1,S.key b.val.2.2} else ∅) := by
  split
  · next h =>
    obtain ⟨⟨l,r⟩,u,v⟩ := (info a).2.2 h
    have eq := (info a).1.trans (info b).1.symm
    have l' := congrArg Prod.fst eq
    have r' := congrArg Prod.snd eq
    unfold pair at l' r'
    dsimp only at l' r'
    rw [l'] at l r
    rw [r'] at u v
    refine disjoint_left.mpr fun i hi hj => ?_
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with e|e <;> rcases hj with f|f
    · exact l (congrArg S.color (f.symm.trans e))
    · exact u (congrArg S.color (f.symm.trans e))
    · exact r (congrArg S.color (f.symm.trans e))
    exact v (congrArg S.color (f.symm.trans e))
  exact disjoint_empty_right _

end Scene

end Lovasz.Ten.Layers
end

end PartPacketFrame

/- Lovasz.PacketSensor -/
section PartPacketSensor

/-! # Local indicators and endpoint filters on a single table -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}
variable {T : SimpleGraph V} {n : ℕ} {Z : Set U} {m : ℕ}
  {g : I → Fin m}

structure Sensor (p : Address V X b) where
  obs : V → V → Draw X → ℝ
  bit : ∀ x y s, obs x y s = 0 ∨ obs x y s = 1
  reads : ∀ x y, Reads {p.key x,p.key y} (obs x y)

structure Screen (p : Address V X b) where
  filter : Bool
  take : V → V → Draw X → Prop
  reads : ∀ x y, Lovasz.Selection.Depends (if filter then {p.key x,p.key y} else ∅) (take x y)

namespace Address
variable (p : Address V X b) (j : Fin q) (A : Finset V)

omit [Fintype I] [Fintype V] in
lemma binary_bit (a : Flag q) (x : V) (s : Draw X) :
    p.bit j A a x s = 0 ∨ p.bit j A a x s = 1 := by
  unfold bit mark
  rw [signal_eq]
  split_ifs <;> simp

omit [Fintype I] [Fintype V] in
lemma known_bit (a : Flag q) (x : V) (s t : Draw X) (h : s (p.key x) = t (p.key x)) :
    p.bit j A a x s = p.bit j A a x t := by
  unfold bit mark signal
  unfold key at h
  rw [h]

def vertex (a : Flag q) : Sensor p where
  obs x _ := p.bit j A a x
  bit x _ s := p.binary_bit j A a x s
  reads x y s t h := p.known_bit j A a x s t (h _ (by simp))

def edge (a : Flag q × Flag q) : Sensor p where
  obs := p.pairBit j A a.1 a.2
  bit x y s := by
    unfold pairBit
    rcases p.binary_bit j A a.1 x s with l|l <;>
      rcases p.binary_bit j A a.2 y s with r|r <;> simp [l,r]
  reads x y s t h := congrArg₂ (· * ·) (p.known_bit j A a.1 x s t (h _ (by simp)))
    (p.known_bit j A a.2 y s t (h _ (by simp)))

def bare : Screen p where
  filter := false
  take _ _ _ := True
  reads _ _ _ _ _ := Iff.rfl

def trim (a : Flag q × Flag q) : Screen p where
  filter := true
  take x y s := p.bit j A a.1 x s = 1 ∧ p.bit j A a.2 y s = 1
  reads x y s t h := by
    dsimp only
    rw [p.known_bit j A a.1 x s t (h _ (by simp)),p.known_bit j A a.2 y s t (h _ (by simp))]

end Address

end Lovasz.Ten.Layers
end

end PartPacketSensor

/- Lovasz.PacketRegroup -/
section PartPacketRegroup

/-! # Summing by endpoint colors and bounding one rectangle -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation Lovasz.Sample Lovasz.Nine
open Lovasz.Eight.Pattern SimpleGraph Lovasz.Ten.Shortcuts
variable {V I : Type} [Fintype V] {X : I → Type} 
  {m : ℕ} {Λ : ℝ} {R : Weight V} {Γ : SimpleGraph V} {d : ℕ}

namespace Scene
variable (S : Scene X m Γ R d Λ)

lemma regroup (f : Quad V → ℝ) :
    (∑ g, ∑ a : S.Index g, S.wt g a * f a.val) =
    ∑ a, if S.clean a then S.weight a * f a else 0 := by
  have eq (g) : (∑ a : S.Index g, S.wt g a * f a.val) =
      ∑ a ∈ univ.filter (fun a => S.pair a = g),
        if S.clean a then S.weight a * f a else 0 := by
    let h := fun a => if S.clean a then S.weight a * f a else 0
    calc
      _ = ∑ a : S.Index g, h a.val := sum_congr rfl fun a _ => by
        simp only [h,(info a).2.2,ite_true,wt]
      _ = ∑ a ∈ S.group g, h a := (sum_subtype _ (fun _ => Iff.rfl) h).symm
      _ = _ := by
        refine sum_subset (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩) ?_
        intro a ha no
        by_cases b : S.clean a
        · have zero : S.weight a = 0 := le_antisymm (le_of_not_gt
            fun pos => no (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2,pos,b⟩))
            (S.weight_nn a)
          simp [h,zero]
        simp [h,b]
  simp_rw [eq]
  exact sum_fiberwise_of_maps_to (g := S.pair) (s := univ) (t := univ)
    (fun _ _ => mem_univ _) _

lemma rectangle (g : Nine.Colors.Groups m) (x y : V) :
    (∑ a, ∑ b, if (S.hue a,S.hue b) = g then R.w x a * R.w y b else 0)
      ≤ (2/(m:ℝ))^2 := by
  have up (v : V) (i : Fin m) : (∑ a, if S.hue a = i then R.w v a else 0) ≤ 2/(m:ℝ) := by
    have h := S.colors v i
    rw [Fintype.card_fin] at h
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun a _ => ?_
    by_cases he : S.color (S.key a) = i <;> simp [hue,he]
  rw [sq]
  refine le_trans ?_ (mul_le_mul (up x g.1) (up y g.2)
    (sum_nonneg fun b _ => by split; exact R.nn _ _; exact le_rfl) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  cases g
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

end Scene

end Lovasz.Ten.Layers
end

end PartPacketRegroup

/- Lovasz.PacketExpansion -/
section PartPacketExpansion

/-! # Stochastic averaging and the total cut cost of expanded tuples -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation Lovasz.Sample Lovasz.Nine
open Lovasz.Eight.Pattern SimpleGraph Lovasz.Ten.Shortcuts
variable {V I : Type} [Fintype V] {X : I → Type} 
  {m : ℕ} {Λ : ℝ} {R : Weight V} {Γ : SimpleGraph V} {d : ℕ}

namespace Scene
variable (S : Scene X m Γ R d Λ)

def charge (u : V → ℝ) := ∑ x, ∑ y, S.H x y * (u x + u y)

lemma charge_le (u : V → ℝ) (un : ∀ x, 0 ≤ u x) :
    S.charge u ≤ 2 * Λ^10 * ∑ x, u x := by
  have l : (∑ x, ∑ y, S.H x y*u x) ≤ Λ^10 * ∑ x, u x := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun x _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (S.row x) (un x)
  have r : (∑ x, ∑ y, S.H x y*u y) ≤ Λ^10 * ∑ x, u x := by
    rw [sum_comm,Finset.mul_sum]
    exact sum_le_sum fun y _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (S.col y) (un y)
  simp only [charge,mul_add,sum_add_distrib]
  linarith only [l,r]

lemma expectation (R : Weight V) (u v : V → ℝ) (x y : V) :
    (∑ a, ∑ b, R.w x a * R.w y b * (u a + v b)) = R.avg u x + R.avg v y := by
  have eq (a b) : R.w x a * R.w y b * (u a + v b) =
      R.w x a*u a*R.w y b + R.w x a*(R.w y b*v b) := by ring
  simp only [eq,sum_add_distrib,← Finset.mul_sum,R.stochastic,mul_one]
  rw [← sum_mul,R.stochastic,one_mul]
  rfl

lemma expanded_cost {f : V → ℝ} (bin : Binary f) :
    (∑ a : Quad V, S.weight a * gap f a.2.1 a.2.2) ≤ 5*Λ^10 * R.energy f := by
  let u := fun x => |f x-R.avg f x|
  have le (x y : V) :
      (∑ a, ∑ b, R.w x a * R.w y b * gap f a b) ≤ gap f x y + (u x+u y) := by
    have k := spread_bound R univ f x y
    rw [spread_slice,Weight.mass,Weight.mass,R.stochastic,R.stochastic,
      localGap,localGap,local_gap R bin,local_gap R bin] at k
    unfold u
    linarith only [k]
  have h := S.charge_le u (fun _ => abs_nonneg _)
  rw [show ∑ x, u x = 2*R.energy f from R.gap_binary bin] at h
  simp only [Fintype.sum_prod_type,weight,mul_assoc,← Finset.mul_sum]
  calc
    _ ≤ ∑ x, ∑ y, S.H x y*(gap f x y + (u x+u y)) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (by simpa only [mul_assoc,← Finset.mul_sum] using le x y) (S.nn x y)
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib]
      simp only [charge,mul_add,sum_add_distrib] at h
      linarith only [h,S.cost f bin]

end Scene

end Lovasz.Ten.Layers
end

end PartPacketExpansion

/- Lovasz.PacketWindows -/
section PartPacketWindows

/-! # Parameters for weighted grouped walk tests with an explicit remaining allowance -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Eight.Pattern.Model
variable {d : ℕ} {Λ : ℝ} {m : ℕ}

def slope : ℝ := 100 + |64*(exponent 33 65000 + 150000 + 2)|

structure Window (d : ℕ) (Λ : ℝ) : Prop extends Reserve d (scale d) Λ 70000 where
  enough : slope ≤ Λ

theorem eventually_window :
    ∀ᶠ d : ℕ in atTop, Window d (ambient d) := by
  have grows : Tendsto (fun d : ℕ => ambient d) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/20000 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_reserve 70000 (by decide),grows.eventually
    (eventually_ge_atTop slope)] with d h b
  exact ⟨h,b⟩

namespace Window
variable (r : Window d Λ)
include r

lemma rates : Nine.Rates Λ (1/Λ^200) slope 65000 150000 := by
  have a : 100 ≤ slope := le_add_of_nonneg_right (abs_nonneg _)
  have b : |64*(exponent 33 65000 + 150000 + 2)| ≤ slope := by unfold slope; linarith
  have sq : slope ≤ slope^2 := le_self_pow₀ (by linarith) (by decide)
  have lp := r.lp
  refine ⟨lp,r.lg,by positivity,by linarith,?_,by norm_num,
    by linarith only [a,sq],by linarith only [(le_abs_self _).trans b,sq]⟩
  rw [mul_one_div,div_le_iff₀ (by positivity),one_mul]
  exact r.enough.trans (le_self_pow₀ r.one (by decide))

lemma incidence : 8 * gauge Λ 70000 ≤ Λ^(-(65000:ℝ)) := by
  have lp := r.lp
  unfold gauge
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),one_div,log_inv,Real.log_pow,Real.log_rpow lp]
  push_cast
  linarith only [r.lg,Real.log_le_log (by norm_num : (0:ℝ) < 8) (by linarith [r.large] : 8 ≤ Λ)]

lemma entry (me : Λ^1500 ≤ (m:ℝ)) :
    Λ^(-(65000:ℝ)) ≤ Nine.Colors.norm (1/Λ^1000) m *
      (1/(2*(d:ℝ)) * (1/(2*d) * (1/(2*d)))) := by
  have lp := r.lp
  have dp := r.dp'
  have mp := lt_of_lt_of_le (by positivity : 0 < Λ^1500) me
  have a := Real.log_le_log (by positivity) me
  rw [Real.log_pow] at a
  unfold Nine.Colors.norm
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow lp,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [one_div,log_inv,Real.log_pow,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) dp.ne']
  push_cast at a ⊢
  linarith only [a,r.ratio,r.lg,Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (by linarith [r.large] : 2 ≤ Λ)]

lemma load : 8*(1/Λ^1000)*(Λ^10*Λ^10) ≤ (1/Λ^200)^2/log Λ := by
  have lp := r.lp
  have lg := r.lg
  have logp : 0 < log Λ := by linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div (by positivity) logp.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  simp only [one_div,log_inv,Real.log_pow]
  push_cast
  linarith only [r.lg,Real.log_le_sub_one_of_pos logp,Real.log_le_log
    (by norm_num : (0:ℝ) < 8) (by linarith [r.large] : 8 ≤ Λ)]

lemma light : (1/Λ^200)^2/log Λ ≤ 1 := by
  have lp := r.lp
  exact div_le_one_of_le₀ (le_trans (pow_le_one₀ (by positivity)
    (div_le_one_of_le₀ (one_le_pow₀ r.one) (by positivity))) r.lg) (by linarith [r.lg])

end Window

end Lovasz.Ten.Layers
end

end PartPacketWindows

/- Lovasz.PacketObservations -/
section PartPacketObservations

/-! # The actual middle indicators and endpoint decisions as a grouped test -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation Lovasz.Sample Lovasz.Nine
open Lovasz.Eight.Pattern SimpleGraph Lovasz.Ten.Shortcuts
variable {V I : Type} [Fintype V] {X : I → Type} 
  {m : ℕ} {Λ : ℝ} {R : Weight V} {Γ : SimpleGraph V} {d : ℕ}

namespace Scene
variable (S : Scene X m Γ R d Λ) (g : Nine.Colors.Groups m)

def test : Nine.Test (fun i => Equiv.Perm (X i)) (S.Index g) where
  Z := {
    use := fun a => {S.key a.val.1.1,S.key a.val.1.2}
    obs := fun a => S.obs a.val.1.1 a.val.1.2
    binary := fun _ => S.bit _ _
    reads := fun _ => S.local_obs _ _ }
  ell := S.μ g
  nn a := by
    have lp := (info a).2.1
    unfold μ wt Nine.Colors.norm
    exact mul_nonneg (by positivity) lp.le
  sel s := univ.filter fun a => S.take a.val.2.1 a.val.2.2 s
  check a := if S.filter then {S.key a.val.2.1,S.key a.val.2.2} else ∅
  knows a s t eq := by
    simp only [mem_filter,mem_univ,true_and]
    exact S.local_take _ _ s t eq
  separate := separate

lemma trial_card (a : S.Index g) : ((S.test g).trials a).card ≤ 4 := by
  rw [Nine.Test.trials]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_ : _ ≤ 2 + 2)
  · exact (card_insert_le _ _).trans (by simp)
  unfold test
  dsimp only
  split
  · exact (card_insert_le _ _).trans (by simp)
  simp

end Scene

end Lovasz.Ten.Layers
end

end PartPacketObservations

/- Lovasz.PacketSceneLoad -/
section PartPacketSceneLoad

/-! # Weight of every middle-block incidence in one color pair -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation Lovasz.Sample Lovasz.Nine
open Lovasz.Eight.Pattern SimpleGraph Lovasz.Ten.Shortcuts
variable {V I : Type} [Fintype V] {X : I → Type} 
  {m : ℕ} {Λ : ℝ} {R : Weight V} {Γ : SimpleGraph V} {d : ℕ}
namespace Scene
variable (S : Scene X m Γ R d Λ) (g : Nine.Colors.Groups m)

def hit (i : I) := sel (fiber S.key i)
def uses (i : I) (a : Quad V) := S.hit i a.1.1 + S.hit i a.1.2

lemma hit_sum (i : I) : ∑ x, S.hit i x ≤ Λ^10 := by
  have a := sum_sel (fiber S.key i) (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at a
  exact a.trans_le (S.size i)

lemma uses_nn (i : I) (a : Quad V) : 0 ≤ S.uses i a :=
  add_nonneg (sel_nn _ _) (sel_nn _ _)

lemma use_one (i : I) (a : S.Index g) (h : i ∈ (S.test g).Z.use a) :
    1 ≤ S.uses i a.val := by
  change i ∈ ({S.key a.val.1.1,S.key a.val.1.2} : Finset I) at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact (show 1 ≤ S.hit (S.key a.val.1.1) a.val.1.1 by simp [hit,sel,fiber]).trans
      (le_add_of_nonneg_right (sel_nn _ _))
  exact (show 1 ≤ S.hit (S.key a.val.1.2) a.val.1.2 by simp [hit,sel,fiber]).trans
    (le_add_of_nonneg_left (sel_nn _ _))

lemma middle_mass (i : I) :
    (∑ a : S.Index g, S.wt g a * S.uses i a.val) ≤
      (2 * Λ^10 * Λ^10) * (2/(m:ℝ))^2 := by
  let v := fun a => S.weight a * S.uses i a
  have sub : S.group g ⊆ univ.filter (fun a => S.pair a = g) :=
    fun a h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  refine (sum_subtype (S.group g) (fun _ => Iff.rfl) v).symm.trans_le ?_
  refine (sum_le_sum_of_subset_of_nonneg sub (f := v)
    (fun a _ _ => mul_nonneg (S.weight_nn a) (S.uses_nn i a))).trans ?_
  rw [sum_filter]
  simp only [Fintype.sum_prod_type]
  have h := (S.charge_le (S.hit i) (fun _ => sel_nn _ _)).trans
    (mul_le_mul_of_nonneg_left (S.hit_sum i) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [charge,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  have a := mul_le_mul_of_nonneg_left (S.rectangle g x y)
    (mul_nonneg (S.nn x y) (add_nonneg (show 0 ≤ S.hit i x from sel_nn _ _)
      (show 0 ≤ S.hit i y from sel_nn _ _)))
  refine le_trans (le_of_eq ?_) a
  rw [Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [v,weight,pair,uses]
  by_cases e : (S.hue u,S.hue w) = g
  · simp [e]; ring
  simp [e]

lemma load (r : Window d Λ) (i : I) :
    (S.test g).Z.load (S.test g).ell i ≤ (1/Λ^200)^2/log Λ := by
  have lp := r.lp
  have mp : (0:ℝ) < m := by exact_mod_cast S.positive
  rw [Lovasz.Sample.Tests.load,sum_filter]
  refine le_trans ?_ r.load
  calc
    _ ≤ ∑ a : S.Index g, Nine.Colors.norm (1/Λ^1000) m * (S.wt g a * S.uses i a.val) := by
      refine sum_le_sum fun a _ => ?_
      rw [← mul_assoc]
      change _ ≤ (S.test g).ell a * S.uses i a.val
      split
      · next h =>
        rw [abs_of_nonneg ((S.test g).nn a)]
        exact le_mul_of_one_le_right ((S.test g).nn a) (S.use_one g i a h)
      exact mul_nonneg ((S.test g).nn _) (S.uses_nn _ _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (S.middle_mass g i)
        (by unfold Nine.Colors.norm; positivity)).trans_eq ?_
      unfold Nine.Colors.norm
      field_simp
      ring

end Scene

end Lovasz.Ten.Layers
end

end PartPacketSceneLoad

/- Lovasz.PacketTouches -/
section PartPacketTouches

/-! # A uniform count of weighted uses at any of the four positions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation Lovasz.Sample Lovasz.Nine
open Lovasz.Eight.Pattern SimpleGraph Lovasz.Ten.Shortcuts
variable {V I : Type} [Fintype V] {X : I → Type} 
  {m : ℕ} {Λ : ℝ} {R : Weight V} {Γ : SimpleGraph V} {d : ℕ}
namespace Scene
variable (S : Scene X m Γ R d Λ) (g : Nine.Colors.Groups m)

def allUses (i : I) (a : Quad V) :=
  S.uses i a + (S.hit i a.2.1 + S.hit i a.2.2)

lemma all_nn (i : I) (a : Quad V) : 0 ≤ S.allUses i a :=
  add_nonneg (S.uses_nn _ _) (add_nonneg (sel_nn _ _) (sel_nn _ _))

lemma touched (i : I) (a : S.Index g) (h : i ∈ (S.test g).trials a) :
    1 ≤ S.allUses i a.val := by
  rcases mem_union.mp h with l|r
  · exact (S.use_one g i a l).trans (le_add_of_nonneg_right
      (add_nonneg (sel_nn _ _) (sel_nn _ _)))
  refine le_trans ?_ (le_add_of_nonneg_left (S.uses_nn i a.val))
  change i ∈ (if S.filter then {S.key a.val.2.1,S.key a.val.2.2} else (∅ : Finset I)) at r
  split at r
  · simp only [mem_insert,mem_singleton] at r
    rcases r with rfl|rfl
    · exact (show 1 ≤ S.hit (S.key a.val.2.1) a.val.2.1 by simp [hit,sel,fiber]).trans
        (le_add_of_nonneg_right (sel_nn _ _))
    exact (show 1 ≤ S.hit (S.key a.val.2.2) a.val.2.2 by simp [hit,sel,fiber]).trans
      (le_add_of_nonneg_left (sel_nn _ _))
  exact False.elim (notMem_empty _ r)

lemma hit_avg (i : I) : ∑ x, R.avg (S.hit i) x ≤ Λ^10 := by
  unfold Weight.avg
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) (S.hit_sum i)
  intro y _
  rw [← sum_mul]
  have e : ∑ x, R.w x y = 1 := (sum_congr rfl fun x _ => R.symm x y).trans (R.stochastic y)
  rw [e,one_mul]

lemma all_mass (i : I) : (∑ a, S.weight a * S.allUses i a) ≤ 4*(Λ^10*Λ^10) := by
  let u := S.hit i
  let v := fun x => u x + R.avg u x
  have un (x) : 0 ≤ u x := sel_nn _ _
  have vn (x) : 0 ≤ v x := add_nonneg (un x)
    (sum_nonneg fun y _ => mul_nonneg (R.nn _ _) (un y))
  have eq (x y) :
      (∑ a, ∑ b, R.w x a * R.w y b * (u x+u y+(u a+u b))) = v x + v y := by
    have e (a b) : u x+u y+(u a+u b) = (u x+u a)+(u y+u b) := by ring
    simp only [e]
    rw [expectation R (fun a => u x + u a) (fun b => u y + u b)]
    simp only [Weight.avg,v,mul_add,sum_add_distrib,← sum_mul,R.stochastic,one_mul]
  have sum : ∑ x, v x ≤ Λ^10 + Λ^10 := by
    rw [show (∑ x, v x) = ∑ x, (u x + R.avg u x) from rfl,sum_add_distrib]
    exact add_le_add (S.hit_sum i) (S.hit_avg i)
  have up := (S.charge_le v vn).trans (mul_le_mul_of_nonneg_left sum (by positivity))
  refine le_trans ?_ (up.trans_eq (by ring))
  simp only [Fintype.sum_prod_type,charge]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← eq,Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun b _ => by simp only [weight,allUses,uses,u,mul_assoc]; exact le_rfl

end Scene

end Lovasz.Ten.Layers
end

end PartPacketTouches

/- Lovasz.PacketInputs -/
section PartPacketInputs

/-! # All four quantitative hypotheses for a group of walk observations -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation Lovasz.Sample Lovasz.Nine
open Lovasz.Eight.Pattern SimpleGraph Lovasz.Ten.Shortcuts
variable {V I : Type} [Fintype V] {X : I → Type} 
  {m : ℕ} {Λ : ℝ} {R : Weight V} {Γ : SimpleGraph V} {d : ℕ}
namespace Scene
variable (S : Scene X m Γ R d Λ) (g : Nine.Colors.Groups m)

variable (r : Window d Λ)

lemma edges (good : Lovasz.Metric.Good Γ d R) (a : S.Index g) :
    0 < S.H a.val.1.1 a.val.1.2 ∧
    Γ.Adj a.val.1.1 a.val.2.1 ∧ Γ.Adj a.val.1.2 a.val.2.2 := by
  have pos := (info a).2.1
  refine ⟨?_,?_,?_⟩
  · by_contra! no
    have e := le_antisymm no (S.nn _ _)
    simp [weight,e] at pos
  · by_contra no
    simp [weight,good.supp _ _ no] at pos
  by_contra no
  simp [weight,good.supp _ _ no] at pos

include r in
lemma μ_lower (good : Lovasz.Metric.Good Γ d R) (many : Λ^1500 ≤ (m:ℝ))
    (a : S.Index g) : Λ^(-(65000:ℝ)) ≤ S.μ g a := by
  obtain ⟨l,u,v⟩ := S.edges g good a
  have dp := r.dp'
  have lp := r.lp
  refine (r.entry many).trans (mul_le_mul_of_nonneg_left ?_ (by unfold Nine.Colors.norm; positivity))
  exact mul_le_mul (S.floor _ _ l)
    (mul_le_mul (good.lower _ _ u) (good.lower _ _ v) (by positivity) (R.nn _ _))
    (by positivity) (S.nn _ _)

include r in
lemma μ_small (a : S.Index g) : S.μ g a ≤ 1 := by
  let i := S.key a.val.1.1
  have h : a ∈ univ.filter (fun a => i ∈ (S.test g).Z.use a) :=
    mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _⟩
  change (S.test g).ell a ≤ _
  refine (le_abs_self _).trans (le_trans ?_ ((S.load g r i).trans r.light))
  exact single_le_sum (f := fun b => |(S.test g).ell b|) (fun _ _ => abs_nonneg _) h

def pairs (r : Window d Λ) : Pairs (S.Index g) V where
  W := R
  a u := u.val.2.1
  b u := u.val.2.2
  μ := S.μ g
  τ := 1/Λ^1000
  pos := by have := r.lp; positivity
  nn := (S.test g).nn
  small := S.μ_small g r

variable [Fintype I] [∀ i, Fintype (X i)]

lemma inputs (good : Lovasz.Metric.Good Γ d R) (many : Λ^1500 ≤ (m:ℝ)) :
    (S.test g).Inputs (Shuffle.law X) (fun _ => gauge Λ 70000) (S.pairs g r) Λ (1/Λ^200) := by
  have lp := r.lp
  have nn : 0 ≤ gauge Λ 70000 := by unfold gauge; positivity
  refine ⟨fun _ => nn,S.load g r,fun a => ?_,fun a => ?_⟩
  · exact mul_le_of_le_one_right ((S.test g).nn a) (((S.test g).Z.prob_le (Shuffle.valid X)) a).2
  rw [sum_const,nsmul_eq_mul]
  have h : (((S.test g).trials a).card:ℝ) ≤ 4 := by exact_mod_cast S.trial_card g a
  refine le_trans ?_ (r.incidence.trans (S.μ_lower g r good many a))
  linarith only [mul_le_mul_of_nonneg_right h nn]

end Scene

end Lovasz.Ten.Layers
end

end PartPacketInputs

/- Lovasz.PacketWalkFees -/
section PartPacketWalkFees

/-! # Paying for grouped tests including checks of the two endpoints -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Eight.Pattern.Model
variable {d : ℕ} {Λ : ℝ} {m : ℕ}

open Lovasz.Nine
namespace Window
variable (r : Window d Λ)
include r

lemma bill_walk (mp : 0 < m) (ub : (m:ℝ) ≤ Λ^1600) :
    (m:ℝ)^2 * (2 * (Nine.Colors.norm (1/Λ^1000) m * (4*(Λ^10*Λ^10)) *
      Λ^(-(150000:ℝ)))) ≤ (gauge Λ 70000 / Λ^10) * Λ^(-(65000:ℝ)) := by
  have lp := r.lp
  have pos : (0:ℝ) < m := by exact_mod_cast mp
  have a := Real.log_le_log pos ub
  rw [Real.log_pow] at a
  unfold Nine.Colors.norm gauge
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  repeat rw [Real.log_div (by positivity) (by positivity)]
  simp only [log_one,Real.log_pow,Real.log_rpow lp]
  push_cast at a ⊢
  linarith only [a,r.lg,Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [r.large] : 2 ≤ Λ),
    Real.log_le_log (by norm_num : (0:ℝ) < 4) (by linarith [r.large] : 4 ≤ Λ)]

lemma distance : (3*Λ^10)^2 * (4*(d:ℝ)^(-(1:ℝ)/2)) ≤ 1/Λ^1000 := by
  have lp := r.lp
  have dp := r.dp'
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) (by positivity),Real.log_rpow dp,
    one_div,log_inv,Real.log_pow]
  push_cast
  linarith only [r.lg,r.ratio,Real.log_le_log
    (by norm_num : (0:ℝ) < 3) (by linarith [r.large] : 3 ≤ Λ),Real.log_le_log
    (by norm_num : (0:ℝ) < 4) (by linarith [r.large] : 4 ≤ Λ)]

lemma walk_error :
    slope * (1/Λ^200) * (5*Λ^10+160) ≤ 1/Λ^151 := by
  have lp := r.lp
  have factor : 5*Λ^10+160 ≤ Λ^11 := by
    rw [show Λ^11 = Λ*Λ^10 from pow_succ' Λ 10]
    linarith only [mul_le_mul_of_nonneg_right r.large (pow_nonneg lp.le 10),
      one_le_pow₀ r.one (n := 10)]
  rw [mul_right_comm,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ Λ*Λ^11*Λ^151 := mul_le_mul_of_nonneg_right
      (mul_le_mul r.enough factor (by positivity) lp.le) (by positivity)
    _ = Λ^163 := by ring
    _ ≤ _ := pow_le_pow_right₀ r.one (by decide)

end Window

end Lovasz.Ten.Layers
end

end PartPacketWalkFees

/- Lovasz.PacketSceneData -/
section PartPacketSceneData

/-! # Verifying the grouped walk theorem's metric and cost hypotheses -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation Lovasz.Sample Lovasz.Nine
open Lovasz.Eight.Pattern SimpleGraph Lovasz.Ten.Shortcuts
variable {V I : Type} [Fintype V] {X : I → Type} 
  {m : ℕ} {Λ : ℝ} {R : Weight V} {Γ : SimpleGraph V} {d : ℕ}
namespace Scene
variable (S : Scene X m Γ R d Λ) (g : Nine.Colors.Groups m)

variable (r : Window d Λ)

lemma short (good : Lovasz.Metric.Good Γ d R) (a : S.Index g) (one : 1 ≤ Λ) :
    ∃ w : Γ.Walk a.val.2.1 a.val.2.2, (w.length:ℝ) ≤ 3 * Λ^10 := by
  obtain ⟨l,u,v⟩ := S.edges g good a
  obtain ⟨w,h⟩ := S.near _ _ l
  refine ⟨.cons u.symm (w.append (.cons v .nil)),?_⟩
  simp only [Walk.length_cons,Walk.length_append,Walk.length_nil,Nat.cast_add,Nat.cast_zero,
    Nat.cast_one]
  linarith only [h,one_le_pow₀ one (n := 10)]

lemma walk_cost {f : V → ℝ} (bin : Binary f) :
    Nine.Colors.walkCost (fun g => S.pairs g r) S.wt f ≤ 5 * Λ^10 * R.energy f := by
  change (∑ g, ∑ a : S.Index g, S.wt g a * gap f a.val.2.1 a.val.2.2) ≤ _
  rw [S.regroup (fun a => gap f a.2.1 a.2.2)]
  refine le_trans (sum_le_sum fun a _ => ?_) (S.expanded_cost bin)
  split
  · exact le_rfl
  exact mul_nonneg (S.weight_nn _) (gap_nn _ _ _)

variable [Fintype I] [∀ i, Fintype (X i)]

theorem data (good : Lovasz.Metric.Good Γ d R) (low : Lovasz.Metric.Seven.Low Γ d R)
    (many : Λ^1500 ≤ (m:ℝ)) :
    Nine.Colors.Data (fun g => S.pairs g r) R S.test (Shuffle.law X)
      (fun _ => gauge Λ 70000) S.wt Λ (1/Λ^200) 65000 (1/Λ^1000) (5*Λ^10) := by
  obtain ⟨a,b⟩ := Nine.Colors.enough_colors r.one many
  refine ⟨⟨S.hue,?_⟩,fun _ => rfl,fun _ => rfl,a,b,fun _ _ => rfl,
    fun _ _ => rfl,fun g => S.inputs g r good many,?_,fun g => S.μ_lower g r good many,
    fun _ => S.walk_cost r⟩
  · intro k x
    exact ⟨congrArg Prod.fst (info x).1,congrArg Prod.snd (info x).1⟩
  intro k
  exact Nine.Cost.smooth_of_metric (S.pairs k r) low r.dp'
    (fun a => S.short k good a r.one) r.distance

end Scene

end Lovasz.Ten.Layers
end

end PartPacketSceneData

/- Lovasz.PacketPrices -/
section PartPacketPrices

/-! # Cardinality bounds converted to an event budget for each block -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation Lovasz.Sample Lovasz.Nine
open Lovasz.Eight.Pattern SimpleGraph Lovasz.Ten.Shortcuts
variable {V I : Type} [Fintype V] {X : I → Type} 
  {m : ℕ} {Λ : ℝ} {R : Weight V} {Γ : SimpleGraph V} {d : ℕ}
namespace Scene
variable (S : Scene X m Γ R d Λ) (g : Nine.Colors.Groups m)

variable (r : Window d Λ)
include r

lemma count_bound (good : Lovasz.Metric.Good Γ d R) (many : Λ^1500 ≤ (m:ℝ)) (i : I) :
    (((S.test g).positions i).card:ℝ) * Λ^(-(65000:ℝ)) ≤
      Nine.Colors.norm (1/Λ^1000) m * (4*(Λ^10*Λ^10)) := by
  have lp := r.lp
  let U := (S.test g).positions i
  let f := fun a : Quad V => S.weight a * S.allUses i a
  have nn (a : Quad V) : 0 ≤ f a := mul_nonneg (S.weight_nn _) (S.all_nn _ _)
  have le : (∑ a ∈ U, f a.val) ≤ 4*(Λ^10*Λ^10) := by
    calc
      _ ≤ ∑ a : S.Index g, f a.val := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => nn _
      _ = ∑ a ∈ S.group g, f a := (sum_subtype _ (fun _ => Iff.rfl) f).symm
      _ ≤ ∑ a, f a := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => nn _)
      _ ≤ _ := S.all_mass i
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by unfold Nine.Colors.norm; positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun a h => (S.μ_lower g r good many a).trans ?_
  unfold f
  rw [← mul_assoc]
  exact le_mul_of_one_le_right ((S.test g).nn a) (S.touched g i a (mem_filter.mp h).2)

lemma charge_price (good : Lovasz.Metric.Good Γ d R) (many : Λ^1500 ≤ (m:ℝ))
    (up : (m:ℝ) ≤ Λ^1600) (i : I) :
    (∑ g, 2 * (S.test g).price Λ 150000 i) ≤ gauge Λ 70000 / Λ^10 := by
  have lp := r.lp
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Λ^(-(65000:ℝ)))
  rw [Finset.sum_mul]
  refine le_trans ?_ (r.bill_walk S.positive up)
  let u := Nine.Colors.norm (1/Λ^1000) m * (4*(Λ^10*Λ^10))
  calc
    _ ≤ ∑ _g : Nine.Colors.Groups m, 2 * (u*Λ^(-(150000:ℝ))) := by
      refine sum_le_sum fun k _ => ?_
      rw [Nine.Test.price,mul_assoc,mul_right_comm _ (Λ^(-(150000:ℝ)))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (S.count_bound k r good many i) (by positivity)) (by norm_num)
    _ = _ := by simp [Nine.Colors.Groups,u,pow_two]

end Scene

end Lovasz.Ten.Layers
end

end PartPacketPrices

/- Lovasz.PacketSmooth -/
section PartPacketSmooth

/-! # Simultaneous signed and absolute tests for all walks in one specification -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation Lovasz.Sample Lovasz.Nine
open Lovasz.Eight.Pattern SimpleGraph Lovasz.Ten.Shortcuts
variable {V I : Type} [Fintype V] {X : I → Type} 
  {m : ℕ} {Λ : ℝ} {R : Weight V} {Γ : SimpleGraph V} {d : ℕ}
namespace Scene
variable (S : Scene X m Γ R d Λ) (g : Nine.Colors.Groups m)

variable [Fintype I] [∀ i, Fintype (X i)]

def value (ψ : ℝ → ℝ) (s : Shuffle.Draw X) (f : V → ℝ) :=
  ∑ a : Quad V, if S.clean a ∧ S.take a.2.1 a.2.2 s then
    S.weight a * (S.obs a.1.1 a.1.2 s - Shuffle.avg (S.obs a.1.1 a.1.2)) *
      ψ (f a.2.1 - f a.2.2) else 0

def Pass (s : Shuffle.Draw X) :=
  ∀ ψ : ℝ → ℝ, ψ = id ∨ ψ = abs → ∀ f, Binary f →
    |S.value ψ s f| ≤ 1/Λ^151 * R.energy f

lemma evaluate (r : Window d Λ) (ψ : ℝ → ℝ) (s : Shuffle.Draw X) (f : V → ℝ) :
    Nine.Colors.difference (fun g => S.pairs g r) S.test (Shuffle.law X) S.wt ψ s f =
      S.value ψ s f := by
  let v := fun a : Quad V => if S.take a.2.1 a.2.2 s then
    (S.obs a.1.1 a.1.2 s - Shuffle.avg (S.obs a.1.1 a.1.2)) * ψ (f a.2.1 - f a.2.2) else 0
  refine Eq.trans ?_ ((S.regroup v).trans ?_)
  · unfold Nine.Colors.difference
    refine sum_congr rfl fun k _ => ?_
    change (∑ a ∈ univ.filter (fun a : S.Index k => S.take a.val.2.1 a.val.2.2 s), _) = _
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : S.take a.val.2.1 a.val.2.2 s
    · simp only [h,ite_true,v,mul_assoc]
      rfl
    simp [v,h]
  exact sum_congr rfl fun a _ => by
    by_cases l : S.clean a <;> by_cases h : S.take a.2.1 a.2.2 s <;>
      simp [v,l,h,mul_assoc]

theorem guarantee (r : Window d Λ) (good : Lovasz.Metric.Good Γ d R)
    (low : Lovasz.Metric.Seven.Low Γ d R) (many : Λ^1500 ≤ (m:ℝ)) (up : (m:ℝ) ≤ Λ^1600) :
    Ensures (Shuffle.law X) (gauge Λ 70000) (fun _ => gauge Λ 70000 / Λ^10) S.Pass := by
  have h := (S.data r good low many).guarantee (Shuffle.valid X) r.rates r.walk_error
  obtain ⟨B,ft,U,F,dep,ne,fee,all⟩ := h
  refine ⟨B,ft,U,F,dep,ne,fun i => le_trans ?_ (S.charge_price r good many up i),?_⟩
  · simpa only [bill,Sample.fee,sum_const,nsmul_eq_mul,show ∀ n : ℕ, 2*((n:ℝ)*gauge Λ 70000) = 2*gauge Λ 70000*n by intro n; ring] using fee i
  intro s ok ψ choice f bin
  rw [← S.evaluate r]
  rcases choice with rfl|rfl
  · exact (all s ok).1 f bin
  exact (all s ok).2 f bin

end Scene

end Lovasz.Ten.Layers
end

end PartPacketSmooth

/- Lovasz.PacketSteps -/
section PartPacketSteps

/-! # The walk and the unit anchor maps satisfy the middle-step hypotheses -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}
variable {T : SimpleGraph V} {n : ℕ} {Z : Set U} {m : ℕ}
  {g : I → Fin m}

def along (R : Weight V) (S : Finset V) (x y : V) :=
  if x ∈ S then R.w x y else 0

lemma along_le (R : Weight V) (S : Finset V) (x y : V) :
    0 ≤ along R S x y ∧ along R S x y ≤ R.w x y := by
  unfold along
  split <;> simp [R.nn]

lemma along_edge (good : Lovasz.Metric.Good Γ d R) {S : Finset V}
    (h : 0 < along R S x y) : Γ.Adj x y := by
  by_contra n
  linarith only [h,(along_le R S x y).2,good.supp x y n]

def forward (good : Lovasz.Metric.Good Γ d R) (r : Window d Λ)
    (S : Finset V) : Middle Γ R d Λ where
  H := along R S
  nn x y := (along_le _ _ x y).1
  floor x y h := by
    have t := good.lower x y (along_edge good h)
    by_cases a : x ∈ S
    · simpa only [along,ite_eq_left a] using t
    simp [along,a] at h
  near x y h := ⟨.cons (along_edge good h) .nil,by simpa using (one_le_pow₀ r.one (n := 10))⟩
  row x := (sum_le_sum (fun y _ => (along_le R S x y).2)).trans
    ((R.stochastic x).trans_le (one_le_pow₀ r.one))
  col y := (sum_le_sum (fun x _ => ((along_le R S x y).2).trans_eq (R.symm x y))).trans
    ((R.stochastic y).trans_le (one_le_pow₀ r.one))
  cost f bin := by
    have a : 2 ≤ Λ^10 := le_trans (by linarith [r.large] : 2 ≤ Λ)
      (le_self_pow₀ r.one (by decide))
    exact (sum_le_sum (fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (along_le R S x y).2 (gap_nn _ _ _))).trans
      ((all_gap R bin).trans_le (mul_le_mul_of_nonneg_right a (R.energy_nonneg f)))

def pivot (A : Finset V) (z : V → V) (x y : V) :=
  if x ∈ A ∧ z x = y then (1:ℝ) else 0

lemma pivot_sum (A : Finset V) (z : V → V) (g : V → V → ℝ) :
    ∑ x, ∑ y, pivot A z x y*g x y = ∑ x ∈ A, g x (z x) := by
  rw [← show univ.filter (fun x => x ∈ A) = A by ext; simp, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ A <;> simp [pivot,h,ite_mul]

def anchored (r : Window d Λ) {P : Finset (Finset V)} {T : Finset V}
    (l : Blocks Γ R A k Λ P T) (kp : 0 < k) (z : V → V)
    (eq : ∀ x ∈ A, z x = l.anchor kp x) : Middle Γ R d Λ where
  H := pivot A z
  nn x y := by unfold pivot; split <;> simp
  floor x y h := by
    unfold pivot at h ⊢
    split
    · exact div_le_one_of_le₀ (by linarith [r.dp]) (by positivity)
    · next he => simp [he] at h
  near x y h := by
    obtain ⟨a,e⟩ : x ∈ A ∧ z x = y := by by_contra no; simp [pivot,no] at h
    have yb : y ∈ l.cell x := by rw [← e,eq x a]; exact l.anchor_mem kp x
    obtain ⟨w,h⟩ := l.near _ (l.member x) x y (l.belongs a) yb
    exact ⟨w,le_trans (by exact_mod_cast h : (w.length:ℝ) ≤ ↑(24*k:ℕ)) l.short⟩
  row x := by
    by_cases h : x ∈ A
    · simpa [pivot,h] using one_le_pow₀ r.one (n := 10)
    simp [pivot,h,show 0 ≤ Λ^10 from pow_nonneg r.lp.le _]
  col y := by
    let S := A.filter fun x => z x = y
    have h : S.card ≤ 2*k := by
      by_cases live : S.Nonempty
      · obtain ⟨x,a⟩ := live
        obtain ⟨ax,ex⟩ := mem_filter.mp a
        have s : S ⊆ l.cell x := by
          rw [← l.anchor_fiber kp ax]
          intro u b
          obtain ⟨au,eu⟩ := mem_filter.mp b
          exact mem_filter.mpr ⟨au,by rw [← eq _ au,← eq _ ax,eu,ex]⟩
        exact (card_le_card s).trans (l.size _ (l.member x)).2.le
      simp [not_nonempty_iff_eq_empty.mp live]
    have e : (∑ x, pivot A z x y) = S.card := by
      rw [show S = univ.filter (fun x => x ∈ A ∧ z x = y) by ext; simp [S]]
      simp [pivot]
    rw [e]
    exact le_trans (by exact_mod_cast (show S.card ≤ 24*k by omega) :
      (S.card:ℝ) ≤ ↑(24*k:ℕ)) l.short
  cost f bin := by
    rw [pivot_sum]
    apply l.cost f bin
    intro B b x hx
    rw [eq _ (l.sub b hx)]
    exact l.anchors kp B b x hx

end Lovasz.Ten.Layers
end

end PartPacketSteps

/- Lovasz.PacketSurvey -/
section PartPacketSurvey

/-! # One set of constants for all the tests on the table -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}
variable {T : SimpleGraph V} {n : ℕ} {Z : Set U} {m : ℕ}
  {g : I → Fin m}
variable {paint : I → Fin (hues Λ)}

structure Survey (Γ : SimpleGraph V) (R : Weight V) (d : ℕ) (Λ : ℝ)
    (p : Address V X b) (paint : I → Fin (hues Λ)) : Prop where
  r : Window d Λ
  good : Lovasz.Metric.Good Γ d R
  low : Lovasz.Metric.Seven.Low Γ d R
  size : ∀ i, ((fiber p.key i).card:ℝ) ≤ Λ^10
  colors : Coloring R p.key paint

omit [Fintype I] in
lemma Table.survey (v : Table R orig A k Λ p) (cap : b ≤ 2)
    (r : Window d Λ) (good : Lovasz.Metric.Good Γ d R)
    (low : Lovasz.Metric.Seven.Low Γ d R) (col : Coloring R p.key paint) :
    Survey Γ R d Λ p paint := by
  refine ⟨r,good,low,fun i => ?_,col⟩
  have bd := v.affected cap i
  exact le_trans (by exact_mod_cast (show (fiber p.key i).card ≤ 24*k by omega) :
    ((fiber p.key i).card:ℝ) ≤ ↑(24*k:ℕ)) v.left.blocks.short

namespace Survey
variable (u : Survey Γ R d Λ p paint)

def inspect (H : Middle Γ R d Λ) (O : Sensor p) (E : Screen p) :
    Scene X (hues Λ) Γ R d Λ where
  toMiddle := H
  key := p.key
  size := u.size
  color := paint
  colors := u.colors
  positive := u.r.palette.1
  filter := E.filter
  obs := O.obs
  bit := O.bit
  local_obs := O.reads
  take := E.take
  local_take := E.reads

theorem test (H : Middle Γ R d Λ) (O : Sensor p) (E : Screen p) :
    Ensures (law X) (gauge Λ 70000) (fun _ => gauge Λ 70000 / Λ^10)
      (u.inspect H O E).Pass :=
  (u.inspect H O E).guarantee u.r u.good u.low (Nat.le_ceil _) u.r.palette.2.1

def walk (S : Finset V) := forward u.good u.r S

end Survey

end Lovasz.Ten.Layers
end

end PartPacketSurvey

/- Lovasz.PacketUnscreen -/
section PartPacketUnscreen

/-! # Evaluating an unrestricted walk on both endpoints -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}
variable {T : SimpleGraph V} {n : ℕ} {Z : Set U} {m : ℕ}
  {g : I → Fin m}
variable {paint : I → Fin (hues Λ)}
namespace Survey
variable (u : Survey Γ R d Λ p paint)

def offset (O : Sensor p) (s : Draw X) (x y : V) :=
  O.obs x y s - avg (O.obs x y)

lemma unrestricted (H : Middle Γ R d Λ) (O : Sensor p) (ψ : ℝ → ℝ) (s : Draw X) (f : V → ℝ) :
    (u.inspect H O p.bare).value ψ s f =
      ∑ x, ∑ y, H.H x y * offset O s x y *
        ∑ i, ∑ w, R.w x i * R.w y w * ψ (f i - f w) := by
  simp only [Scene.value,Fintype.sum_prod_type,Scene.clean,Scene.weight,inspect,
    Address.bare,Bool.false_eq_true,false_implies,true_and,ite_true,offset,Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

lemma smoothDiff (R : Weight V) (f : V → ℝ) (x y : V) :
    (∑ a, ∑ b, R.w x a * R.w y b * (f a - f b)) = R.avg f x - R.avg f y := by
  have eq (a b) : R.w x a * R.w y b * (f a - f b) =
      R.w x a*f a*R.w y b - R.w x a*(R.w y b*f b) := by ring
  simp only [eq,sum_sub_distrib,← Finset.mul_sum,R.stochastic,mul_one]
  rw [← sum_mul,R.stochastic,one_mul]
  rfl

lemma signed (H : Middle Γ R d Λ) (O : Sensor p) (s : Draw X) (f : V → ℝ) :
    (u.inspect H O p.bare).value id s f =
      ∑ x, ∑ y, H.H x y * offset O s x y * (R.avg f x - R.avg f y) := by
  simp only [u.unrestricted,id_eq,smoothDiff]

lemma absolute (O : Sensor p) (s : Draw X) (f : V → ℝ) :
    (u.inspect (u.walk univ) O p.bare).value abs s f =
      toll R (offset O s) (spread (free R) f) := by
  rw [u.unrestricted]
  simp only [walk,forward,along,mem_univ,ite_true]
  rfl
end Survey

end Lovasz.Ten.Layers
end

end PartPacketUnscreen

/- Lovasz.PacketShoreTest -/
section PartPacketShoreTest

/-! # Recovering the signed edge and anchor statistics by subtraction -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}
variable {T : SimpleGraph V} {n : ℕ} {Z : Set U} {m : ℕ}
  {g : I → Fin m}
variable {paint : I → Fin (hues Λ)}
namespace Survey
variable (u : Survey Γ R d Λ p paint)

lemma along_sum (R : Weight V) (S : Finset V) (a : V → V → ℝ) :
    ∑ x, ∑ y, along R S x y * a x y = ∑ x ∈ S, ∑ y, R.w x y * a x y := by
  rw [← show univ.filter (fun x => x ∈ S) = S by ext; simp,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ S <;> simp [along,h]

lemma edge_score (A : Finset V) (O : Sensor p) (s : Draw X) (f : V → ℝ) :
    toll R (offset O s) (gradient (signs A) (R.avg f)) =
      (u.inspect (u.walk A) O p.bare).value id s f -
        (u.inspect (u.walk Aᶜ) O p.bare).value id s f := by
  simp only [u.signed,walk,forward,mul_assoc,along_sum]
  rw [← Table.signed_split]
  unfold toll gradient
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun y _ => by ring

lemma anchor_score {P : Finset (Finset V)} {B : Finset V}
    (l : Blocks Γ R B k Λ P A) (kp : 0 < k) (z : V → V)
    (hz : ∀ x ∈ B, z x = l.anchor kp x) (O : Sensor p) (s : Draw X) (f : V → ℝ) :
    (u.inspect (anchored u.r l kp z hz) O p.bare).value id s f =
      ∑ x ∈ B, offset O s x (z x) * (R.avg f x - R.avg f (z x)) := by
  rw [u.signed]
  simp only [anchored,mul_assoc]
  exact pivot_sum _ _ (fun x y => offset O s x y * (R.avg f x - R.avg f y))

end Survey

end Lovasz.Ten.Layers
end

end PartPacketShoreTest

/- Lovasz.PacketPivotScore -/
section PartPacketPivotScore

/-! # Anchors on opposite shores use the same pivot map -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}
variable {T : SimpleGraph V} {n : ℕ} {Z : Set U} {m : ℕ}
  {g : I → Fin m}
variable {paint : I → Fin (hues Λ)}
namespace Survey
variable (u : Survey Γ R d Λ p paint)

variable (v : Table R orig A k Λ p) (kp : 0 < k)

def positivePivot :=
  anchored u.r v.left.blocks kp (v.anchor kp) (fun x h => by simp [Table.anchor,View.root,h])

def negativePivot :=
  anchored u.r v.right.blocks kp (v.anchor kp)
    (fun x h => by simp [Table.anchor,View.root,mem_compl.mp h])

lemma vertex_score (j : Fin q) (a : Flag q) (s : Draw X) (f : V → ℝ) :
    ∑ x, signs A x * p.centerBit j A a s x * (R.avg f x - R.avg f (v.anchor kp x)) =
      (u.inspect (u.positivePivot v kp) (p.vertex j A a) p.bare).value id s f -
      (u.inspect (u.negativePivot v kp) (p.vertex j A a) p.bare).value id s f := by
  simp only [positivePivot,negativePivot,u.anchor_score,mul_assoc]
  rw [Table.signed_split]
  rfl

end Survey

end Lovasz.Ten.Layers
end

end PartPacketPivotScore

/- Lovasz.PacketScreened -/
section PartPacketScreened

/-! # Evaluating the filtered sum, including a repeated endpoint or color -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}
variable {T : SimpleGraph V} {n : ℕ} {Z : Set U} {m : ℕ}
  {g : I → Fin m}
variable {paint : I → Fin (hues Λ)}
namespace Survey
variable (u : Survey Γ R d Λ p paint)

lemma screened (O : Sensor p) (j : Fin q) (A : Finset V) (h : Flag q × Flag q)
    (s : Draw X) (f : V → ℝ) :
    (u.inspect (u.walk univ) O (p.trim j A h)).value abs s f =
      toll R (offset O s) (p.ends j A s R (fun x => paint (p.key x)) h f) := by
  simp only [Scene.value,Fintype.sum_prod_type,toll,Address.ends,across,Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  let c := fun x => paint (p.key x)
  have ca : (u.inspect (u.walk univ) O (p.trim j A h)).clean ((x,y),a,b) ↔
      (c a ≠ c x ∧ c a ≠ c y) ∧ (c b ≠ c y ∧ c b ≠ c x) := by
    simp only [Scene.clean,inspect,Address.trim,Scene.hue,c,true_implies]
    exact and_congr Iff.rfl and_comm
  rw [if_congr (and_congr ca Iff.rfl) rfl rfl]
  simp only [Scene.weight,inspect,walk,forward,along,mem_univ,ite_true,Address.trim,
    Address.endBit,offset,gap]
  dsimp only [c]
  by_cases l : paint (p.key a) ≠ paint (p.key x) ∧ paint (p.key a) ≠ paint (p.key y)
  · by_cases r : paint (p.key b) ≠ paint (p.key y) ∧ paint (p.key b) ≠ paint (p.key x)
    · rcases p.binary_bit j A h.1 a s with e|e <;>
        rcases p.binary_bit j A h.2 b s with e'|e' <;>
        simp [l,r,e,e']
      ring
    simp [r]
  simp [l]
end Survey

end Lovasz.Ten.Layers
end

end PartPacketScreened

/- Lovasz.PacketFlagCost -/
section PartPacketFlagCost

/-! # Paying for seven experiments for each quadruple of flags -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}
variable {T : SimpleGraph V} {n : ℕ} {Z : Set U} {m : ℕ}
  {g : I → Fin m}

abbrev Index4 (q : ℕ) := (Flag q × Flag q) × Flag q × Flag q

lemma Length.four (len : Length (b*q) k Λ) :
    (Fintype.card (Index4 q):ℝ) ≤ Λ^4 := by
  have sub : (q:ℝ) ≤ ↑(b*q) := by
    exact_mod_cast Nat.le_mul_of_pos_left q (Nat.pos_of_mul_pos_right len.roles)
  have lo : 1 ≤ ↑(b*q:ℕ) := Nat.one_le_of_lt len.roles
  have a : (q:ℝ)*4 ≤ Λ := by
    have hi : (1:ℝ) ≤ ↑(b*q:ℕ) := by exact_mod_cast lo
    linarith only [sub,len.narrow,le_self_pow₀ hi (by decide : (3:ℕ) ≠ 0),hi]
  unfold Index4
  rw [Fintype.card_prod,Fintype.card_prod,code_count]
  push_cast
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) a 4)
  exact le_of_eq (by ring)

namespace Window
variable (r : Window d Λ)
include r

lemma pair_budget {x y E : ℝ} (nn : 0 ≤ E) (l : |x| ≤ 1/Λ^151 * E)
    (h : |y| ≤ 1/Λ^151 * E) : |x-y| ≤ 1/Λ^150 * E := by
  have lp := r.lp
  have a : 1/Λ^151 + 1/Λ^151 ≤ 1/Λ^150 := by
    rw [← add_div,pow_succ Λ 150,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show 2 ≤ Λ by linarith [r.large])
      (pow_nonneg lp.le 150)]
  exact (abs_sub _ _).trans ((add_le_add l h).trans (by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right a nn))

lemma charge_four (len : Length (b*q) k Λ) :
    (Fintype.card (Index4 q):ℝ) * (7*(gauge Λ 70000/Λ^10)) ≤ gauge Λ 70000/4 := by
  have lp := r.lp
  have gp : 0 < gauge Λ 70000 := by unfold gauge; positivity
  have h : 28 * Λ^4 ≤ Λ^10 := by
    calc
      _ ≤ Λ^6 * Λ^4 := mul_le_mul_of_nonneg_right
        (le_trans (by linarith [r.large] : 28 ≤ Λ) (le_self_pow₀ r.one (by decide))) (by positivity)
      _ = _ := (pow_add _ _ _).symm
  refine le_trans (mul_le_mul_of_nonneg_right len.four (by positivity)) ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left h gp.le]

end Window

end Lovasz.Ten.Layers
end

end PartPacketFlagCost

/- Lovasz.PacketSuite -/
section PartPacketSuite

/-! # A common family of seven tests per quadruple -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}
variable {T : SimpleGraph V} {n : ℕ} {Z : Set U} {m : ℕ}
  {g : I → Fin m}
variable {paint : I → Fin (hues Λ)}
namespace Survey
variable (u : Survey Γ R d Λ p paint)
variable (v : Table R orig A k Λ p) (kp : 0 < k) (j : Fin q)

def suite (t : Index4 q) (s : Draw X) :=
  (u.inspect (u.walk univ) (p.edge j A t.1) p.bare).Pass s ∧
  (u.inspect (u.walk univ) (p.edge j A t.1) (p.trim j A t.2)).Pass s ∧
  (u.inspect (u.walk univ) (p.vertex j A t.1.1) (p.trim j A t.2)).Pass s ∧
  (u.inspect (u.walk A) (p.edge j A t.1) p.bare).Pass s ∧
  (u.inspect (u.walk Aᶜ) (p.edge j A t.1) p.bare).Pass s ∧
  (u.inspect (u.positivePivot v kp) (p.vertex j A t.1.1) p.bare).Pass s ∧
  (u.inspect (u.negativePivot v kp) (p.vertex j A t.1.1) p.bare).Pass s

theorem seven (t : Index4 q) :
    Ensures (law X) (gauge Λ 70000) (fun _ => 7*(gauge Λ 70000/Λ^10))
      (u.suite v kp j t) := by
  have e := u.test (u.walk univ) (p.edge j A t.1) p.bare
  have a := u.test (u.walk univ) (p.edge j A t.1) (p.trim j A t.2)
  have b := u.test (u.walk univ) (p.vertex j A t.1.1) (p.trim j A t.2)
  have c := u.test (u.walk A) (p.edge j A t.1) p.bare
  have d := u.test (u.walk Aᶜ) (p.edge j A t.1) p.bare
  have l := u.test (u.positivePivot v kp) (p.vertex j A t.1.1) p.bare
  have r := u.test (u.negativePivot v kp) (p.vertex j A t.1.1) p.bare
  exact (e.combine (a.combine (b.combine (c.combine (d.combine (l.combine r)))))).weaken
    (fun i => by exact le_of_eq (by ring)) (fun _ ok => ok)

end Survey

end Lovasz.Ten.Layers
end

end PartPacketSuite

/- Lovasz.PacketTested -/
section PartPacketTested

/-! # All the polynomial tests hold on one choice of permutations -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Orientation Shuffle Roles
variable {I V : Type} {X : I → Type} [Fintype V] [Fintype I] [∀ i, Fintype (X i)]
  {Γ : SimpleGraph V} {R : Weight V} {D Λ t : ℝ} {d k q b : ℕ} {p : Address V X b}
  {A B : Finset V} {j : Fin q} {L M : Finset (Fin q)} {J : V → Finset (Fin q)}
  {x y : V}
variable {U : Type} {G : SimpleGraph U} {orig : Γ →g G}
open Lovasz.Sample
variable {c : ℕ} {W : Weight V}
variable {C : Type} {color : V → C} {z : V → V} {s : Draw X} {f : V → ℝ}
variable {T : SimpleGraph V} {n : ℕ} {Z : Set U} {m : ℕ}
  {g : I → Fin m}
variable {paint : I → Fin (hues Λ)}
namespace Survey
variable (u : Survey Γ R d Λ p paint)
variable (v : Table R orig A k Λ p) (kp : 0 < k) (j : Fin q)

theorem probes (s : Draw X) (ok : ∀ t, u.suite v kp j t s) :
    Probes R A p j s (v.anchor kp) (fun x => paint (p.key x)) Λ := by
  have relax {e c : ℝ} (nn : 0 ≤ c) (h : |e| ≤ 1/Λ^151*c) : |e| ≤ 1/Λ^150*c := by
    have lp := u.r.lp
    exact h.trans (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ u.r.one (by decide))) nn)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a f bin
    have h := (ok (a,a)).1 abs (.inr rfl) f bin
    rw [u.absolute] at h
    exact relax (R.energy_nonneg _) h
  · intro a h f bin
    have w := (ok (a,h)).2.1 abs (.inr rfl) f bin
    rw [u.screened] at w
    exact relax (R.energy_nonneg _) w
  · intro a h f bin
    have w := (ok ((a,a),h)).2.2.1 abs (.inr rfl) f bin
    rw [u.screened] at w
    exact relax (R.energy_nonneg _) w
  · intro a f bin
    obtain ⟨_,_,_,l,r,_,_⟩ := ok (a,a)
    change |toll R (offset (p.edge j A a) s) _| ≤ _
    rw [u.edge_score]
    exact u.r.pair_budget (R.energy_nonneg _) (l id (.inl rfl) f bin) (r id (.inl rfl) f bin)
  intro a f bin
  obtain ⟨_,_,_,_,_,l,r⟩ := ok ((a,a),a,a)
  rw [u.vertex_score v kp]
  exact u.r.pair_budget (R.energy_nonneg _) (l id (.inl rfl) f bin) (r id (.inl rfl) f bin)

include u in
theorem budget (len : Length (b*q) k Λ) :
    Ensures (law X) (gauge Λ 70000) (fun _ => gauge Λ 70000 / 4)
      (fun s => Probes R A p j s (v.anchor len.kp) (fun x => paint (p.key x)) Λ) := by
  have h := Ensures.all univ _ _ (u.seven v len.kp j)
  exact h.weaken (fun _ => by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact u.r.charge_four len) (fun s ok => u.probes v len.kp j s fun t => ok t (mem_univ t))

end Survey

end Lovasz.Ten.Layers
end

end PartPacketTested

/- Lovasz.PacketBalanced -/
section PartPacketBalanced

/-! # Balanced classes and every corresponding layer on the same draw -/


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
open Shuffle Roles
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}

/-- The location assignment is common to every pair of nonempty class
unions with equal density. The degree threshold is uniform in all graph
and preparation data. -/
theorem eventually_balanced :
    ∀ᶠ d : ℕ in atTop, ∀ (U V : Type) [Fintype U] [Fintype V]
      (G : SimpleGraph U) (Γ J : SimpleGraph V) (orig : Γ →g G) (Z : Set U)
      (R : Weight V) (n : ℕ), Seven.Prepared G Γ J orig Z R d n →
      ∃ p : Plan R orig (qCount (scale d)) (ambient d),
        ∃ g : ↥p.parts → Fin (hues (ambient d)), Coloring R p.addr.key g ∧
          ∃ j : Fin (qCount (scale d)), j.val = qCount (scale d) - 1 ∧
          ∃ s W F, Assigned J d p j s W F ∧
            AllLayers R p.A p.addr j s Z.ncard d := by
  filter_upwards [eventually_plan,eventually_window] with d plan r
    U V fu fv G Γ J orig Z R n prep
  obtain ⟨p⟩ := plan U V G Γ J orig Z R n prep
  have len := p.scale_ok r.toRoom rfl
  let j : Fin (qCount (scale d)) := ⟨qCount (scale d) - 1, Nat.sub_lt r.counts.1 (by decide)⟩
  obtain ⟨g,col⟩ := p.table.painted prep len p.cap r.toReserve
  have u := p.table.survey p.cap r prep.metric prep.low col
  obtain ⟨W,F,s,w,ok,all⟩ := p.table.select prep r.toReserve len p.cap rfl col
    (u.budget p.table j len)
  exact ⟨p,g,col,j,rfl,s,W,F,p.assigned prep r.toRoom rfl j s w ok,all⟩

end Lovasz.Ten.Layers
end

end PartPacketBalanced

/- Lovasz.PacketMain -/
section PartPacketMain

/-! # The balanced classes theorem for every sufficiently large prepared graph -/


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
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}

/-- Lines 691–715. The same concrete choices work for all pairs of
equal size. Neither the walk tests nor the existence of an assignment
are hypotheses. -/
theorem eventually_packets :
    ∀ᶠ d : ℕ in atTop, ∀ (U V : Type) [Fintype U] [Fintype V]
      (G : SimpleGraph U) (Γ J : SimpleGraph V) (orig : Γ →g G) (Z : Set U)
      (R : Weight V) (n : ℕ), Seven.Prepared G Γ J orig Z R d n →
      ∃ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
        (s : Shuffle.Draw (Positions p.parts)) (W F : Weight V),
        Packets J d Z.ncard p j s W F := by
  filter_upwards [eventually_balanced,eventually_ready,eventually_admissible]
    with d choose r good U V fu fv G Γ J orig Z R n prep
  obtain ⟨p,_,_,j,last,s,W,F,a,all⟩ := choose U V G Γ J orig Z R n prep
  have len := p.scale_ok r rfl
  have dp : 0 < d := by exact_mod_cast r.dp'
  exact ⟨p,j,s,W,F,p.lifts prep dp,last,a,r,good,fun _ _ ne eq =>
    p.layer_of_sizes j s all len ne eq⟩

end Lovasz.Ten.Layers
end

end PartPacketMain

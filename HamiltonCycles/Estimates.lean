module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Hall
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

/-! # Scale choices, energy and probabilistic selection -/

@[expose] public section

/- Lovasz.UniformScale -/
section PartUniformScale

/-! # The subpolynomial parameter of the fourth draft -/


noncomputable section
open Filter Real
namespace Lovasz.Unified

def sizeD (d : ℕ) : ℕ := ⌈exp ((log (d : ℝ)) ^ ((1:ℝ) / 10))⌉₊
def scale (d : ℕ) : ℝ := sizeD d
def density (d : ℕ) : ℝ := (d:ℝ) / (scale d)^1000
def sizeS (d a : ℕ) : ℕ := ⌈(scale d * log (8*(a:ℝ)))^(10000000:ℕ)⌉₊

def switchBound (n : ℕ) : ℝ :=
  let w := log (8 * (n : ℝ))
  10000 * w ^ 2 * log (2*w)

def switchLimit (a : ℕ) : ℕ := ⌈switchBound (2*a)⌉₊

theorem scale_lower (d : ℕ) :
    exp ((log (d : ℝ)) ^ ((1:ℝ) / 10)) ≤ scale d := Nat.le_ceil _

lemma scale_pos (d : ℕ) : 0 < scale d := (exp_pos _).trans_le (scale_lower d)

theorem scale_grows : Tendsto scale atTop atTop := by
  have inner : Tendsto (fun d : ℕ => log (d : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := tendsto_exp_atTop.comp ((tendsto_rpow_atTop
    (show (0:ℝ) < 1/10 by norm_num)).comp inner)
  exact tendsto_atTop_mono scale_lower h

theorem log_degree {d : ℕ} (hd : 1 ≤ d) : log (d:ℝ) ≤ (log (scale d))^10 := by
  have hn : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast hd)
  have h := Real.log_le_log (exp_pos _) (scale_lower d)
  rw [log_exp] at h
  have power := pow_le_pow_left₀ (Real.rpow_nonneg hn _) h 10
  rw [← Real.rpow_mul_natCast hn] at power
  norm_num at power
  exact power

lemma eventually_large :
    ∀ᶠ d : ℕ in atTop, 2 ≤ scale d ∧ 2 * density d ≤ d ∧ 1 < d := by
  filter_upwards [scale_grows.eventually (eventually_ge_atTop 2),eventually_gt_atTop 1]
    with d big pos
  refine ⟨big,?_,pos⟩
  have sp := scale_pos d
  have le : 2 ≤ (scale d)^1000 := big.trans (le_self_pow₀ (by linarith) (by norm_num))
  unfold density
  rw [← mul_div_assoc,div_le_iff₀ (pow_pos sp _),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)

lemma log_size {n : ℕ} (hn : 0 < n) : 1 ≤ 2 * log (8 * (n : ℝ)) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have z := Real.log_le_sub_one_of_pos (show (0:ℝ) < 8⁻¹ by norm_num)
  rw [Real.log_inv] at z
  have le := Real.log_le_log (show (0:ℝ) < 8 by norm_num)
    (show (8:ℝ) ≤ 8 * n by linarith)
  linarith

lemma switchBound_nn {n : ℕ} (hn : 0 < n) : 0 ≤ switchBound n :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.log_nonneg (log_size hn))

theorem switchBound_le_limit {n a : ℕ} (hn : 0 < n) (le : n ≤ 2*a) :
    switchBound n ≤ (switchLimit a : ℝ) := by
  refine le_trans ?_ (Nat.le_ceil (switchBound (2*a)))
  have z : 0 < log (8*(n:ℝ)) := by linarith [log_size hn]
  have w : log (8*(n:ℝ)) ≤ log (8*((2*a:ℕ):ℝ)) :=
    Real.log_le_log (by positivity) (by gcongr)
  unfold switchBound
  dsimp only
  exact mul_le_mul (by gcongr) (Real.log_le_log (by positivity) (by gcongr))
    (Real.log_nonneg (log_size hn)) (by positivity)


end Lovasz.Unified
end

end PartUniformScale

/- Lovasz.TenScale -/
section PartTenScale

/-! # The actual manuscript scale has enough logarithmic room -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Lovasz.Unified Filter

/-- For D = ceil(exp((log d)^(1/10))) even a fixed multiple of
(log D)^2 fits below log d. The bound includes rounding to an integer. -/
theorem scale_room (C : ℝ) (cn : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, C * (log (scale d))^2 ≤ log d := by
  let x (d : ℕ) := (log (d:ℝ)) ^ ((1:ℝ)/10)
  have grow : Tendsto x atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [grow.eventually (eventually_ge_atTop (4*C+1)),
    Lovasz.Unified.eventually_large] with d high big
  have one : 1 ≤ x d := by linarith
  have pos : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast big.2.2.le)
  have logD : log (scale d) ≤ 2*x d := by
    have b : scale d < exp (x d) + 1 :=
      Nat.ceil_lt_add_one (exp_pos _).le
    have lt : exp (x d) + 1 ≤ exp (2*x d) := by
      rw [two_mul,Real.exp_add]
      have m : 2 ≤ exp (x d) := by linarith [Real.add_one_le_exp (x d)]
      nlinarith
    have e := Real.log_le_log (scale_pos d) (b.le.trans lt)
    rwa [Real.log_exp] at e
  have id : x d ^ 10 = log (d:ℝ) := by
    unfold x
    rw [← Real.rpow_mul_natCast pos]
    norm_num
  have ln : 0 ≤ log (scale d) := log_nonneg (by linarith [big.1])
  calc
    _ ≤ C*(2*x d)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ln logD 2) cn
    _ = 4*C*(x d)^2 := by ring
    _ ≤ x d * (x d)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = x d ^ 3 := by ring
    _ ≤ x d ^ 10 := pow_le_pow_right₀ one (by decide)
    _ = _ := id

end Lovasz.Ten.Returns
end

end PartTenScale

/- Lovasz.TenEventually -/
section PartTenEventually

/-! # Discharging the product and packet scale inequalities for sufficiently large degree -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Lovasz.Unified Filter

/-- The two product regimes, the packet sparsity gap and any fixed
alphabet and per-step constants all fit at the same threshold. -/
theorem eventually_room (A Z : ℝ) (an : 0 ≤ A) :
    ∀ᶠ d : ℕ in atTop, 1 ≤ (d:ℝ) ∧ 4 ≤ scale d ∧ Z ≤ scale d ∧
      (d:ℝ)^(-1/2:ℝ) ≤ scale d^(-500:ℝ) ∧
      113*log (scale d) ≤ (2/25)*log (d:ℝ) ∧
      ∀ n : ℝ, n ≤ A*log (scale d) →
        14*n*log (scale d) ≤ (9/100)*log (d:ℝ) := by
  filter_upwards [scale_room (2000+200*A) (by positivity),
    scale_grows.eventually (eventually_ge_atTop Z),
    scale_grows.eventually (eventually_ge_atTop 4),
    scale_grows.eventually (eventually_ge_atTop (exp 1)),
    eventually_ge_atTop (1:ℕ)] with d high large four huge pos
  have one : 1 ≤ (d:ℝ) := by exact_mod_cast pos
  have dp : 0 < (d:ℝ) := by linarith
  have sp := scale_pos d
  have l : 1 ≤ log (scale d) := by
    simpa using Real.log_le_log (exp_pos 1) huge
  have room : 2000*log (scale d) ≤ log (d:ℝ) := by
    nlinarith only [high,mul_nonneg an (sq_nonneg (log (scale d))),
      mul_le_mul_of_nonneg_left l (by linarith : 0 ≤ log (scale d))]
  refine ⟨one,four,large,?_,by linarith,?_⟩
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow dp,Real.log_rpow sp]
    linarith
  · intro n hn
    linarith only [high,sq_nonneg (log (scale d)),mul_nonneg an (sq_nonneg (log (scale d))),
      mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ log (scale d))]

end Lovasz.Ten.Returns
end

end PartTenEventually

/- Lovasz.TenClassScale -/
section PartTenClassScale

/-! # Class count, width and union bounds at the actual values of D and Lambda -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Lovasz.Unified Filter
variable {D d t : ℝ}

def qCount (D : ℝ) : ℕ := ⌈D^(12000:ℕ)⌉₊
def ambient (d : ℝ) := d^(1/20000:ℝ)

lemma log_ambient (dp : 0 < d) : log (ambient d) = (1/20000:ℝ)*log d :=
  Real.log_rpow dp _

lemma class_log (big : 8 ≤ D) (width : 1/(4*(qCount D:ℝ)) ≤ t) :
    0 < (qCount D:ℝ) ∧ 0 < t ∧ log (qCount D:ℝ) ≤ 12001*log D ∧
      -(12002:ℝ)*log D ≤ log t := by
  have dp : 0 < D := by linarith
  have lo : 1 ≤ D^(12000:ℕ) := one_le_pow₀ (by linarith)
  have qp : 0 < (qCount D:ℝ) :=
    lt_of_lt_of_le (by linarith : 0 < D^(12000:ℕ)) (Nat.le_ceil _)
  have up : (qCount D:ℝ) ≤ D*D^(12000:ℕ) := by
    have h : (qCount D:ℝ) < D^(12000:ℕ)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,lo,mul_le_mul_of_nonneg_right big (pow_nonneg dp.le 12000)]
  have b := Real.log_le_log qp up
  rw [Real.log_mul dp.ne' (by positivity),Real.log_pow] at b
  push_cast at b
  have small : log (qCount D:ℝ) ≤ 12001*log D := by linarith
  have tp : 0 < t := lt_of_lt_of_le (by positivity) width
  have w := Real.log_le_log (by positivity) width
  rw [one_div,Real.log_inv,Real.log_mul (by norm_num) qp.ne'] at w
  have e : log 4 ≤ log D := Real.log_le_log (by norm_num) (by linarith)
  exact ⟨qp,tp,small,by linarith⟩

theorem packet_room (big : 8 ≤ D) (width : 1/(4*(qCount D:ℝ)) ≤ t)
    (dp : 0 < d) (low : 100000000*log D ≤ log d) :
    8*D/t ≤ d^(1/100:ℝ) ∧
    2*(qCount D:ℝ)^4 * (1/(ambient d)^150) ≤ 1/(ambient d)^120 ∧
    1/(ambient d)^120 ≤ t^3*D^(-500:ℝ) := by
  obtain ⟨qp,tp,q,w⟩ := class_log big width
  have lp : 0 < ambient d := by unfold ambient; positivity
  have pos : 0 < D := by linarith
  have lg : 0 ≤ log D := log_nonneg (by linarith)
  have e : log 8 ≤ log D := Real.log_le_log (by norm_num) big
  have u : log 2 ≤ log D := Real.log_le_log (by norm_num) (by linarith)
  refine ⟨?_,?_,?_⟩
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_div (by positivity) tp.ne',Real.log_mul (by norm_num) pos.ne',Real.log_rpow dp]
    linarith
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    simp only [one_div,Real.log_inv,Real.log_pow,log_ambient dp]
    push_cast
    linarith
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow pos]
    simp only [one_div,Real.log_inv,Real.log_pow,log_ambient dp]
    push_cast
    linarith

end Lovasz.Ten.Returns
end

end PartTenClassScale

/- Lovasz.TenUnionError -/
section PartTenUnionError

/-! # Combining all class tests at the packet scale -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns

open Lovasz.Unified Filter
variable {D d t : ℝ}

theorem eventually_packet (Z : ℝ) :
    ∀ᶠ d : ℕ in atTop, 8 ≤ scale d ∧ Z ≤ scale d ∧ 1 ≤ (d:ℝ) ∧
      (d:ℝ)^(-1/2:ℝ) ≤ scale d^(-500:ℝ) ∧
      100000000*log (scale d) ≤ log (d:ℝ) := by
  filter_upwards [eventually_room 0 Z le_rfl,
    scale_grows.eventually (eventually_ge_atTop 8),
    scale_grows.eventually (eventually_ge_atTop (exp 1)),
    scale_room 100000000 (by norm_num)] with d base big e h
  have l : 1 ≤ log (scale d) := by simpa using Real.log_le_log (exp_pos 1) e
  exact ⟨big,base.2.2.1,base.1,base.2.2.2.1,by nlinarith only [h,l]⟩

/-- An oriented walk can be counted in both directions, and the
constituent classes can be summed over all four tuple positions. -/
lemma union_error {J : Type} [Fintype J] (big : 8 ≤ D)
    (width : 1/(4*(qCount D:ℝ)) ≤ t) (dp : 0 < d) (low : 100000000*log D ≤ log d)
    (few : Fintype.card J ≤ (qCount D)^4)
    (g : J → ℝ) {w : ℝ} (wn : 0 ≤ w) (bound : ∀ j, |g j| ≤ 1/(ambient d)^150*w) :
    |2*∑ j, g j| ≤ 1/(ambient d)^120*w := by
  have cost := (packet_room big width dp low).2.1
  have nn : 0 < ambient d := by unfold ambient; positivity
  have le : (Fintype.card J:ℝ) ≤ (qCount D:ℝ)^4 := by exact_mod_cast few
  have s := (abs_sum_le_sum_abs g univ).trans (sum_le_sum fun j _ => bound j)
  rw [sum_const,card_univ,nsmul_eq_mul] at s
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cost wn)
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (s.trans (mul_le_mul_of_nonneg_right le (by positivity))) (by norm_num)

end Lovasz.Ten.Returns
end

end PartTenUnionError

/- Lovasz.Flow -/
section PartFlow

/-!
# The binary cut criterion (Section 2)

Edges have arbitrary orientations and may be parallel. Each appears exactly
once in the energy. The converse uses a least-squares minimizer in a compact
box, so disconnected graphs and zero capacities are included.
-/


noncomputable section
open scoped Classical
namespace Lovasz

structure Orientation (V E : Type*) where
  tail : E → V
  head : E → V

namespace Orientation
variable {V E : Type*} (A : Orientation V E)

def inc (e : E) (x : V) : ℝ :=
  (if A.tail e = x then 1 else 0) - (if A.head e = x then 1 else 0)

def grad (f : V → ℝ) (e : E) := f (A.tail e) - f (A.head e)

def Binary (f : V → ℝ) : Prop := ∀ x, f x = 0 ∨ f x = 1

variable [Fintype E]

def div (l : E → ℝ) (x : V) := ∑ e, l e * A.inc e x

def energy (J : E → ℝ) (f : V → ℝ) := ∑ e, J e * (A.grad f e) ^ 2

lemma div_add (l m : E → ℝ) : A.div (l + m) = A.div l + A.div m := by
  ext x
  simp [div, add_mul, Finset.sum_add_distrib]

lemma div_smul (c : ℝ) (l : E → ℝ) : A.div (c • l) = c • A.div l := by
  ext x
  simp [div, Finset.mul_sum, mul_assoc]

variable [Fintype V]

/-- Discrete integration by parts, with the tail positive. -/
theorem pair (l : E → ℝ) (f : V → ℝ) :
    ∑ x, A.div l x * f x = ∑ e, l e * A.grad f e := by
  simp only [div, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [inc, grad, mul_sub, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite]

theorem sum_div (l : E → ℝ) : ∑ x, A.div l x = 0 := by
  simpa [grad] using A.pair l (fun _ => 1)

def Cuts (h : V → ℝ) (c : E → ℝ) : Prop :=
  ∀ f : V → ℝ, Binary f → |∑ x, h x * f x| ≤ A.energy c f

theorem cuts_of_flow (l c : E → ℝ) (feasible : ∀ e, |l e| ≤ c e) :
    A.Cuts (A.div l) c := by
  intro f hf
  rw [A.pair]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro e _
  have he := feasible e
  unfold grad
  rcases hf (A.tail e) with ht | ht <;> rcases hf (A.head e) with hh | hh <;>
    simp [ht, hh, he]

private def loss (h : V → ℝ) (l : E → ℝ) : ℝ := ∑ x, (h x - A.div l x) ^ 2

private theorem minimizer (h : V → ℝ) {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) :
    ∃ l : E → ℝ, (∀ e, |l e| ≤ c e) ∧
      ∀ m : E → ℝ, (∀ e, |m e| ≤ c e) → A.loss h l ≤ A.loss h m := by
  have cont : Continuous (A.loss h) := by
    unfold loss div
    fun_prop
  have ne : (Set.Icc (-c) c).Nonempty :=
    ⟨0, fun e => neg_nonpos.mpr (hc e), hc⟩
  obtain ⟨l, hl, best⟩ := isCompact_Icc.exists_isMinOn ne cont.continuousOn
  refine ⟨l, fun e => abs_le.mpr ⟨hl.1 e, hl.2 e⟩, fun m hm => ?_⟩
  exact best ⟨fun e => (abs_le.mp (hm e)).1, fun e => (abs_le.mp (hm e)).2⟩

private def shift (l : E → ℝ) (e : E) (t : ℝ) (j : E) :=
  l j + if e = j then t else 0

omit [Fintype V] in
private theorem shifted_div (l : E → ℝ) (e : E) (t : ℝ) (x : V) :
    A.div (shift l e t) x = A.div l x + t * A.inc e x := by
  simp [div, shift, add_mul, Finset.sum_add_distrib, ite_mul]

/-- Changing one flow coordinate changes exactly two squared errors. -/
private theorem change_loss (h : V → ℝ) (l : E → ℝ) (e : E) (t : ℝ)
    (ne : A.tail e ≠ A.head e) :
    A.loss h (shift l e t) =
      A.loss h l + 2 * t * (t - A.grad (h - A.div l) e) := by
  let r := h - A.div l
  have eq (x : V) : (h x - A.div (shift l e t) x) ^ 2 =
      (h x - A.div l x) ^ 2 +
      (if A.tail e = x then t ^ 2 - 2 * r x * t else 0) +
      (if A.head e = x then t ^ 2 + 2 * r x * t else 0) := by
    rw [A.shifted_div]
    simp only [inc, r, Pi.sub_apply]
    split_ifs with hx hy hy
    · exact False.elim (ne (hx.trans hy.symm))
    all_goals ring
  unfold loss
  simp only [eq, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    grad, r, Pi.sub_apply]
  ring

/-- At the minimum, a residual drop forces saturation in its direction. -/
private theorem saturation {h : V → ℝ} {c l : E → ℝ}
    (feasible : ∀ e, |l e| ≤ c e)
    (best : ∀ m : E → ℝ, (∀ e, |m e| ≤ c e) → A.loss h l ≤ A.loss h m)
    (e : E) :
    (0 < A.grad (h - A.div l) e → l e = c e) ∧
    (A.grad (h - A.div l) e < 0 → l e = -c e) := by
  let z := A.grad (h - A.div l) e
  have opt (t : ℝ) (ht : |l e + t| ≤ c e) : 0 ≤ 2 * t * (t - z) := by
    by_cases ne : A.tail e = A.head e
    · have hz : z = 0 := by simp [z, grad, ne]
      rw [hz]
      nlinarith [sq_nonneg t]
    have ok : ∀ j, |shift l e t j| ≤ c j := by
      intro j
      by_cases hej : e = j
      · subst j
        simpa [shift] using ht
      · simpa [shift, hej] using feasible j
    have key := best _ ok
    rw [A.change_loss h l e t ne] at key
    unfold z
    linarith only [key]
  obtain ⟨lo, hi⟩ := abs_le.mp (feasible e)
  constructor
  · intro hz
    change 0 < z at hz
    by_contra hne
    let t := min (c e - l e) (z / 2)
    have tp : 0 < t := lt_min (by linarith [lt_of_le_of_ne hi hne]) (by linarith)
    have lt : t < z := (min_le_right _ _).trans_lt (by linarith)
    have ok : |l e + t| ≤ c e := abs_le.mpr ⟨by linarith,
      by linarith [show t ≤ c e - l e from min_le_left _ _]⟩
    exact (opt t ok).not_gt
      (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr lt))
  · intro hz
    change z < 0 at hz
    by_contra hne
    let t := max (-c e - l e) (z / 2)
    have tn : t < 0 := max_lt (by linarith [lt_of_le_of_ne lo (Ne.symm hne)]) (by linarith)
    have lt : z < t := lt_of_lt_of_le (by linarith : z < z / 2) (le_max_right _ _)
    have ok : |l e + t| ≤ c e := abs_le.mpr
      ⟨by linarith [show -c e - l e ≤ t from le_max_left _ _], by linarith⟩
    exact (opt t ok).not_gt
      (mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr lt))

theorem flow_of_cuts {h : V → ℝ} {c : E → ℝ}
    (hc : ∀ e, 0 ≤ c e) (cuts : A.Cuts h c) :
    ∃ l, A.div l = h ∧ ∀ e, |l e| ≤ c e := by
  obtain ⟨l, hl, best⟩ := A.minimizer h hc
  let r := h - A.div l
  let f : V → ℝ := fun x => if 0 < r x then 1 else 0
  have binary : Binary f := by
    intro x
    unfold f
    split <;> simp
  have tight : ∑ x, A.div l x * f x = A.energy c f := by
    rw [A.pair]
    apply Finset.sum_congr rfl
    intro e _
    have sat := A.saturation hl best e
    change (0 < r (A.tail e) - r (A.head e) → _) ∧
      (r (A.tail e) - r (A.head e) < 0 → _) at sat
    by_cases ht : 0 < r (A.tail e) <;> by_cases hh : 0 < r (A.head e)
    · simp [grad, f, ht, hh]
    · simp [grad, f, ht, hh, sat.1 (by linarith)]
    · simp [grad, f, ht, hh, sat.2 (by linarith)]
    · simp [grad, f, ht, hh]
  have ub : ∑ x, r x * f x ≤ 0 := by
    simp only [r, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, tight]
    exact sub_nonpos.mpr ((le_abs_self _).trans (cuts f binary))
  have nn (x : V) (_ : x ∈ Finset.univ) : 0 ≤ r x * f x := by
    by_cases hx : 0 < r x
    · simpa [f, hx] using hx.le
    · simp [f, hx]
  have noPos (x : V) (_ : x ∈ Finset.univ) : r x ≤ 0 := by
    by_contra! hx
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg nn).mp
      (le_antisymm ub (Finset.sum_nonneg nn)) x (Finset.mem_univ _)
    exact hx.ne' (by simpa [f, hx] using hzero)
  have balance : ∑ x, h x = 0 := by
    have one := cuts (fun _ => 1) (fun _ => Or.inr rfl)
    simpa [energy, grad] using one
  have total : ∑ x, r x = 0 := by
    simp [r, Finset.sum_sub_distrib, balance, A.sum_div]
  refine ⟨l, ?_, hl⟩
  ext x
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos noPos).mp total x
    (Finset.mem_univ _))).symm

/-- The equivalence in the first part of the lemma labelled flow. It does
not require a separate balance assumption because the all-ones test gives it. -/
theorem cut_criterion (h : V → ℝ) (J : E → ℝ) (δ : ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hδ : 0 ≤ δ) :
    (∃ l, A.div l = h ∧ ∀ e, |l e| ≤ δ * J e) ↔
    ∀ f : V → ℝ, Binary f → |∑ x, h x * f x| ≤ δ * A.energy J f := by
  have eq (f : V → ℝ) : δ * A.energy J f = A.energy (fun e => δ * J e) f := by
    simp [energy, Finset.mul_sum, mul_assoc]
  simp_rw [eq]
  constructor
  · rintro ⟨l, rfl, hl⟩
    exact A.cuts_of_flow l _ hl
  · exact A.flow_of_cuts (c := fun e => δ * J e) (fun e => mul_nonneg hδ (hJ e))

end Orientation
end Lovasz
end

end PartFlow

/- Lovasz.Potential -/
section PartPotential

/-!
# A linear choice of potentials

The kernel argument gives solvability on every zero-sum demand. Splitting
the Laplacian onto its range then makes a simultaneous linear choice.
-/


noncomputable section
open scoped Classical
namespace Lovasz.Orientation
variable {V E : Type*} (A : Orientation V E)

/-- Connectivity of the underlying undirected incidence graph. -/
def Connected : Prop :=
  ∀ u v, Relation.ReflTransGen (fun x y =>
    ∃ e, (A.tail e = x ∧ A.head e = y) ∨ (A.head e = x ∧ A.tail e = y)) u v

def current (J : E → ℝ) : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun f e := J e * A.grad f e
  map_add' f g := by ext e; simp [grad]; ring
  map_smul' c f := by ext e; simp [grad]; ring

@[simp] theorem current_apply (J : E → ℝ) (p : V → ℝ) (e : E) :
    A.current J p e = J e * A.grad p e := rfl

variable [Fintype E]

def lap (J : E → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun p := A.div (A.current J p)
  map_add' f g := by rw [map_add, A.div_add]
  map_smul' c f := by rw [map_smul, A.div_smul]; rfl

lemma energy_nonneg {J : E → ℝ} (pos : ∀ e, 0 < J e) (f : V → ℝ) :
    0 ≤ A.energy J f :=
  Finset.sum_nonneg fun e _ => mul_nonneg (pos e).le (sq_nonneg _)

lemma constant_of_energy_zero {J : E → ℝ} (pos : ∀ e, 0 < J e)
    (conn : A.Connected) {f : V → ℝ} (zero : A.energy J f = 0) (x y : V) : f x = f y := by
  have eq (e : E) : f (A.tail e) = f (A.head e) := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (pos i).le (sq_nonneg (A.grad f i)))).mp zero e (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (pos e).ne'))
  have h := conn x y
  induction h with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := edge
    · exact ih.trans (eq e)
    · exact ih.trans (eq e).symm

variable [Fintype V]

theorem lap_energy (J : E → ℝ) (p : V → ℝ) :
    ∑ x, A.lap J p x * p x = A.energy J p := by
  change ∑ x, A.div (A.current J p) x * p x = _
  rw [A.pair]
  simp [energy, sq, mul_assoc]

private lemma coordinates (L : (V → ℝ) →ₗ[ℝ] ℝ) :
    ∃ f : V → ℝ, ∀ g, L g = ∑ x, g x * f x := by
  let b : V → V → ℝ := fun x y => if x = y then 1 else 0
  refine ⟨fun x => L (b x), fun g => ?_⟩
  have hg : ∑ x, g x • b x = g := by
    ext y
    simp [Finset.sum_apply, b, mul_ite]
  calc
    L g = L (∑ x, g x • b x) := congrArg L hg.symm
    _ = _ := by simp

theorem in_range {J : E → ℝ} (pos : ∀ e, 0 < J e)
    (conn : A.Connected) {h : V → ℝ} (bal : ∑ x, h x = 0) :
    h ∈ LinearMap.range (A.lap J) := by
  by_contra outside
  obtain ⟨L, hn, kills⟩ := Submodule.exists_le_ker_of_notMem outside
  obtain ⟨p, rep⟩ := coordinates L
  have eq : L (A.lap J p) = 0 := kills (LinearMap.mem_range_self _ p)
  rw [rep, A.lap_energy] at eq
  apply hn
  rw [rep]
  cases isEmpty_or_nonempty V with
  | inl _ => simp
  | inr hv =>
    obtain ⟨v⟩ := hv
    calc
      _ = ∑ x, h x * p v := Finset.sum_congr rfl fun x _ =>
        congrArg (h x * ·) (A.constant_of_energy_zero pos conn eq x v)
      _ = 0 := by rw [← Finset.sum_mul, bal, zero_mul]

/-- The potential is defined on the whole vector space. Its Laplacian is
the supplied demand whenever that demand sums to zero. -/
theorem linear_potential {J : E → ℝ} (pos : ∀ e, 0 < J e) (conn : A.Connected) :
    ∃ P : (V → ℝ) →ₗ[ℝ] (V → ℝ), ∀ h, ∑ x, h x = 0 → A.lap J (P h) = h := by
  let L := A.lap J
  obtain ⟨B, hb⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨P, hp⟩ := B.exists_extend
  refine ⟨P, fun h bal => ?_⟩
  let y : LinearMap.range L := ⟨h, A.in_range pos conn bal⟩
  have ey : P h = B y := LinearMap.congr_fun hp y
  rw [ey]
  exact congrArg Subtype.val (LinearMap.congr_fun hb y)

end Lovasz.Orientation
end

end PartPotential

/- Lovasz.Energy -/
section PartEnergy

/-!
# Energy of a symmetric stochastic weighting

Both orientations occur in a double sum, so the quadratic energy has
a factor 1/2. The cost of edges across two disjoint sets counts each once.
-/


noncomputable section
open Finset

namespace Lovasz

structure Weight (V : Type*) [Fintype V] where
  w : V → V → ℝ
  nn : ∀ x y, 0 ≤ w x y
  symm : ∀ x y, w x y = w y x
  stochastic : ∀ x, ∑ y, w x y = 1

namespace Weight
variable {V : Type*} [Fintype V] (J : Weight V)

def mass (x : V) (S : Finset V) := ∑ y ∈ S, J.w x y

def localCost (x : V) (S : Finset V) (f : V → ℝ) (a : ℝ) :=
  ∑ y ∈ S, J.w x y * (a - f y) ^ 2

def cross (S T : Finset V) (f : V → ℝ) := ∑ x ∈ S, J.localCost x T f (f x)

def energy (f : V → ℝ) := J.cross univ univ f / 2

def restricted (S : Finset V) (f : V → ℝ) := J.cross S S f / 2

def mean (x : V) (S : Finset V) (f : V → ℝ) :=
  (∑ y ∈ S, J.w x y * f y) / J.mass x S

def variance (x : V) (f : V → ℝ) := J.localCost x univ f (J.mean x univ f)

def star (x : V) (f : V → ℝ) := J.localCost x univ f (f x)

lemma local_nonneg (x : V) (S : Finset V) (f : V → ℝ) (a : ℝ) :
    0 ≤ J.localCost x S f a :=
  sum_nonneg fun y _ => mul_nonneg (J.nn x y) (sq_nonneg _)

lemma energy_nonneg (f : V → ℝ) : 0 ≤ J.energy f :=
  div_nonneg (sum_nonneg fun _ _ => J.local_nonneg ..) (by norm_num)

lemma local_le (x : V) (S : Finset V) (f : V → ℝ) (a : ℝ) :
    J.localCost x S f a ≤ J.localCost x univ f a :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => mul_nonneg (J.nn x y) (sq_nonneg _))

lemma cross_le_stars (S T : Finset V) (g : V → ℝ) :
    J.cross S T g ≤ ∑ x ∈ S, J.star x g :=
  sum_le_sum fun x _ => J.local_le x T g (g x)

lemma cross_symm (S T : Finset V) (f : V → ℝ) :
    J.cross S T f = J.cross T S f := by
  unfold cross localCost
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [J.symm, sub_sq_comm]

lemma local_congr (x : V) (S : Finset V) {f g : V → ℝ} (eq : ∀ y ∈ S, f y = g y) (a : ℝ) :
    J.localCost x S f a = J.localCost x S g a := by
  apply sum_congr rfl
  intro y hy
  rw [eq y hy]

lemma restricted_congr (S : Finset V) {f g : V → ℝ} (eq : ∀ y ∈ S, f y = g y) :
    J.restricted S f = J.restricted S g := by
  unfold restricted cross
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [J.local_congr x S eq, eq x hx]

/-- A weighted mean minimizes the local quadratic cost. -/
lemma mean_min (x : V) (S : Finset V) (f : V → ℝ) (a : ℝ) (pos : 0 < J.mass x S) :
    J.localCost x S f (J.mean x S f) ≤ J.localCost x S f a := by
  let m := J.mean x S f
  have avg : m * J.mass x S = ∑ y ∈ S, J.w x y * f y := div_mul_cancel₀ _ pos.ne'
  have eq : J.localCost x S f a = J.localCost x S f m +
      (a - m) ^ 2 * J.mass x S + 2 * (a - m) * (m * J.mass x S - ∑ y ∈ S, J.w x y * f y) := by
    unfold localCost mass
    simp only [Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    ring
  rw [eq, avg, sub_self, mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) pos.le)

theorem variance_min (x : V) (f : V → ℝ) (a : ℝ) :
    J.variance x f ≤ J.localCost x univ f a :=
  J.mean_min x univ f a (by simp [mass, J.stochastic])

/-- An incoming error term on a small set is small after summation. -/
lemma incoming (S Z : Finset V) {δ : ℝ} (small : ∀ x, J.mass x Z ≤ δ) (h : V → ℝ) :
    (∑ x ∈ Z, ∑ y ∈ S, J.w x y * h y ^ 2) ≤ δ * ∑ y, h y ^ 2 := by
  rw [sum_comm, Finset.mul_sum]
  have hd (y : V) : 0 ≤ δ :=
    (sum_nonneg (fun x _ => J.nn y x) : 0 ≤ J.mass y Z).trans (small y)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun y _ _ => mul_nonneg (hd y) (sq_nonneg (h y))))
  apply sum_le_sum
  intro y _
  rw [← Finset.sum_mul]
  have eq : ∑ x ∈ Z, J.w x y = J.mass y Z := sum_congr rfl fun x _ => J.symm x y
  rw [eq]
  exact mul_le_mul_of_nonneg_right (small y) (sq_nonneg _)

variable [DecidableEq V]

lemma complement_mass (x : V) (Z : Finset V) :
    J.mass x Z + J.mass x Zᶜ = 1 :=
  (sum_add_sum_compl Z (J.w x)).trans (J.stochastic x)

lemma energy_split (Z : Finset V) (f : V → ℝ) :
    J.energy f = J.restricted Zᶜ f + J.cross Z Zᶜ f + J.cross Z Z f / 2 := by
  have outer : J.cross Z univ f + J.cross Zᶜ univ f = J.cross univ univ f :=
    sum_add_sum_compl Z (fun x => J.localCost x univ f (f x))
  have inner (S : Finset V) : J.cross S Z f + J.cross S Zᶜ f = J.cross S univ f := by
    unfold cross localCost
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => sum_add_sum_compl Z (fun y => J.w x y * (f x - f y) ^ 2))
  unfold energy restricted
  rw [← outer, ← inner Z, ← inner Zᶜ, J.cross_symm Zᶜ Z]
  ring

end Weight
end Lovasz
end

end PartEnergy

/- Lovasz.Margins -/
section PartMargins

/-!
# Exact degrees by signed corrections

This is the deterministic last step of Section 12 and the vacancy identity
in Section 16. The map from slots to locations need not be injective.
-/


noncomputable section
open scoped Classical
namespace Lovasz.Orientation
variable {V E W : Type*} (A : Orientation V E)

/-- All edges are oriented from the positive shore to the negative shore. -/
structure Shores (σ : V → ℝ) : Prop where
  sign : ∀ x, σ x = 1 ∨ σ x = -1
  plus : ∀ e, σ (A.tail e) = 1
  minus : ∀ e, σ (A.head e) = -1

def project (u : V → W) : Orientation W E := ⟨u ∘ A.tail, u ∘ A.head⟩

variable [Fintype E]

def mass (J : E → ℝ) (x : V) : ℝ :=
  ∑ e, J e * ((if A.tail e = x then 1 else 0) + (if A.head e = x then 1 else 0))

lemma mass_add (J l : E → ℝ) (x : V) :
    A.mass (J + l) x = A.mass J x + A.mass l x := by
  simp [mass, add_mul, Finset.sum_add_distrib]

lemma div_mass {σ : V → ℝ} (sh : A.Shores σ) (l : E → ℝ) (x : V) :
    A.div l x = σ x * A.mass l x := by
  unfold div inc mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have ne : A.tail e ≠ A.head e := by
    intro h
    have bad := sh.plus e
    rw [h, sh.minus] at bad
    norm_num at bad
  by_cases ht : A.tail e = x
  · subst x
    simp [sh.plus, ne.symm]
  by_cases hh : A.head e = x
  · subst x
    simp [sh.minus, ne]
  simp [ht, hh]

variable [Fintype V]

/-- All target margins can be met simultaneously. The two-sided bound
is relative even at very small weights, and the support is unchanged. -/
theorem correct_degrees {σ : V → ℝ} (sh : A.Shores σ)
    (J : E → ℝ) (target : V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {δ : ℝ} (lo : 0 ≤ δ) (hi : δ < 1)
    (test : ∀ f : V → ℝ, Binary f →
      |∑ x, σ x * (target x - A.mass J x) * f x| ≤ δ * A.energy J f) :
    ∃ H : E → ℝ, A.mass H = target ∧
      (∀ e, (1 - δ) * J e ≤ H e ∧ H e ≤ (1 + δ) * J e) ∧
      (∀ e, 0 ≤ H e) ∧ (∀ e, 0 < H e ↔ 0 < J e) := by
  obtain ⟨l, divEq, cap⟩ := (A.cut_criterion
    (fun x => σ x * (target x - A.mass J x)) J δ hJ lo).mpr test
  have bounds (e : E) : (1 - δ) * J e ≤ (J + l) e ∧ (J + l) e ≤ (1 + δ) * J e := by
    obtain ⟨a, b⟩ := abs_le.mp (cap e)
    rw [Pi.add_apply]
    constructor <;> linarith
  refine ⟨J + l, ?_, bounds, fun e =>
    (mul_nonneg (sub_nonneg.mpr hi.le) (hJ e)).trans (bounds e).1, ?_⟩
  · ext x
    have eq : A.div l x = σ x * (target x - A.mass J x) := congrFun divEq x
    rw [A.div_mass sh] at eq
    rw [A.mass_add]
    rcases sh.sign x with h | h <;> rw [h] at eq <;> linarith
  · intro e
    constructor
    · intro he
      by_contra! h
      have z := le_antisymm h (hJ e)
      have ht := (bounds e).2
      rw [z, mul_zero] at ht
      exact he.not_ge ht
    · exact fun he => (mul_pos (sub_pos.mpr hi) he).trans_le (bounds e).1

/-- Test the signed vacancy vector against an arbitrary function of locations.
Taking point indicators gives the vector identity in the paper. -/
theorem vacancy_test {σ : V → ℝ} (sh : A.Shores σ)
    {H : E → ℝ} (stochastic : ∀ i, A.mass H i = 1)
    (I : E → ℝ) (u : V → W) (f : W → ℝ) :
    ∑ i, σ i * (1 - A.mass I i) * f (u i) =
      ∑ e, (H e - I e) * (f (u (A.tail e)) - f (u (A.head e))) := by
  have eq (i : V) : σ i * (1 - A.mass I i) = A.div (H - I) i := by
    rw [A.div_mass sh]
    have sub : A.mass (H - I) i = A.mass H i - A.mass I i := by
      simp [mass, sub_mul, Finset.sum_sub_distrib]
    rw [sub, stochastic]
  simp_rw [eq]
  exact A.pair (H - I) (f ∘ u)

theorem vacancy_identity {σ : V → ℝ} (sh : A.Shores σ)
    {H : E → ℝ} (stochastic : ∀ i, A.mass H i = 1)
    (I : E → ℝ) (u : V → W) (x : W) :
    (∑ i, if u i = x then σ i * (1 - A.mass I i) else 0) =
      (A.project u).div (H - I) x := by
  simpa [div, inc, project, mul_ite] using!
    A.vacancy_test sh stochastic I u (fun y => if y = x then 1 else 0)

theorem vacancy_balance {σ : V → ℝ} (sh : A.Shores σ)
    {H : E → ℝ} (stochastic : ∀ i, A.mass H i = 1) (I : E → ℝ) :
    ∑ i, σ i * (1 - A.mass I i) = 0 := by
  simpa using A.vacancy_test sh stochastic I id (fun _ => 1)

end Lovasz.Orientation
end

end PartMargins

/- Lovasz.Averaging -/
section PartAveraging

/-! # One-step stochastic averaging of a cut -/


noncomputable section
open Finset
namespace Lovasz.Weight
variable {V : Type*} [Fintype V] (R : Weight V)

def avg (f : V → ℝ) (x : V) := ∑ y, R.w x y * f y
def gap (f g : V → ℝ) := ∑ x, |f x - g x|
def UnitRange (f : V → ℝ) := ∀ x, 0 ≤ f x ∧ f x ≤ 1

lemma gap_tri (f g h : V → ℝ) : gap f h ≤ gap f g + gap g h := by
  simp only [gap,← sum_add_distrib]
  exact sum_le_sum fun x _ => abs_sub_le _ _ _

omit [Fintype V] in
lemma unit_of_binary {f : V → ℝ} (hf : Orientation.Binary f) : UnitRange f := by
  intro x
  rcases hf x with h|h <;> simp [h]

lemma avg_nonneg {f : V → ℝ} (nn : ∀ y, 0 ≤ f y) (x : V) : 0 ≤ R.avg f x :=
  sum_nonneg fun y _ => mul_nonneg (R.nn x y) (nn y)

lemma avg_unit {f : V → ℝ} (hf : UnitRange f) : UnitRange (R.avg f) := by
  intro x
  refine ⟨R.avg_nonneg (fun i => (hf i).1) x,?_⟩
  exact le_trans (sum_le_sum (fun y _ => mul_le_of_le_one_right (R.nn x y) (hf y).2))
    (R.stochastic x).le

lemma avg_total (f : V → ℝ) : ∑ x, R.avg f x = ∑ x, f x := by
  unfold avg
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [R.symm _ y]
  rw [← sum_mul,R.stochastic,one_mul]

theorem contract (f g : V → ℝ) : gap (R.avg f) (R.avg g) ≤ gap f g := by
  refine le_trans ?_ (R.avg_total (fun x => |f x - g x|)).le
  refine sum_le_sum fun x _ => ?_
  simp only [avg,← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul,abs_of_nonneg (R.nn x y)]

lemma gap_twice (f : V → ℝ) :
    gap f (R.avg (R.avg f)) ≤ 2*gap f (R.avg f) := by
  rw [two_mul]
  exact (gap_tri _ (R.avg f) _).trans (add_le_add le_rfl (R.contract f (R.avg f)))

/-- Binary cuts turn the absolute error into the exact energy. -/
theorem gap_binary {f : V → ℝ} (hf : Orientation.Binary f) :
    gap f (R.avg f) = 2 * R.energy f := by
  have unit := R.avg_unit (unit_of_binary hf)
  unfold energy
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply sum_congr rfl
  intro x _
  unfold localCost
  rcases hf x with h|h
  · rw [h,zero_sub,abs_neg,abs_of_nonneg (unit _).1]
    refine sum_congr rfl fun y _ => ?_
    rcases hf y with hy|hy <;> norm_num [hy]
  · rw [h,abs_of_nonneg (sub_nonneg.mpr (unit x).2)]
    rw [← R.stochastic x,avg,← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases hf y with hy|hy <;> simp [hy,R.stochastic]

/-- Jensen gives the high-part estimate of the new metric lemma. -/
theorem avg_error_sq (f : V → ℝ) :
    ∑ x, (f x - R.avg f x)^2 ≤ 2*R.energy f := by
  unfold energy
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine sum_le_sum fun x _ => ?_
  have nn := R.local_nonneg x univ f (R.avg f x)
  have eq : R.localCost x univ f (f x) = R.localCost x univ f (R.avg f x) +
      (∑ y, R.w x y) * ((f x)^2 - (R.avg f x)^2) -
      2 * (f x - R.avg f x) * (∑ y, R.w x y * f y) := by
    unfold localCost
    rw [sum_mul,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [R.stochastic,← show R.avg f x = ∑ y, R.w x y * f y from rfl] at eq
  linarith only [eq,nn]

end Lovasz.Weight
end

end PartAveraging

/- Lovasz.Reconstruction -/
section PartReconstruction

/-! # Reconstruction from mean-zero edge potentials -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Orientation
variable {V E : Type*} [Fintype V] [Fintype E] (A : Orientation V E)

def center (f : V → ℝ) (x : V) := f x - (∑ y, f y) / (Fintype.card V:ℝ)

lemma center_zero [Nonempty V] (f : V → ℝ) : ∑ x, center f x = 0 := by
  have pos : 0 < (Fintype.card V:ℝ) := by positivity
  simp [center,sum_sub_distrib,nsmul_eq_mul,mul_div_cancel₀ _ pos.ne']

lemma lap_center (J : E → ℝ) (f : V → ℝ) : A.lap J (center f) = A.lap J f := by
  have eq : A.current J (center f) = A.current J f := by
    ext e
    simp [grad,center]
  exact congrArg (A.div) eq

omit [Fintype E] in
lemma incidence_zero (e : E) : ∑ x, A.inc e x = 0 := by
  simp [inc,sum_sub_distrib]

omit [Fintype E] in
lemma inc_test (f : V → ℝ) (e : E) : ∑ x, A.inc e x * f x = A.grad f e := by
  simp [inc,grad,sub_mul,sum_sub_distrib,ite_mul]

omit [Fintype V] in
lemma lap_expand (J : E → ℝ) (f : V → ℝ) :
    A.lap J f = ∑ e, (J e * A.grad f e) • A.inc e := by
  ext x
  simp [lap,div,Finset.sum_apply]

lemma lap_unique [Nonempty V] {J : E → ℝ} (pos : ∀ e, 0 < J e) (conn : A.Connected)
    {f g : V → ℝ} (same : A.lap J f = A.lap J g)
    (zf : ∑ x, f x = 0) (zg : ∑ x, g x = 0) : f = g := by
  have zero : A.energy J (f-g) = 0 := by
    rw [← A.lap_energy,map_sub,same,sub_self]
    simp
  ext x
  have c := A.constant_of_energy_zero pos conn zero
  have eq : (Fintype.card V : ℝ) * (f-g) x = 0 := by
    calc
      _ = ∑ _y : V, (f-g) x := by simp [mul_sub]
      _ = ∑ y, (f-g) y := sum_congr rfl fun y _ => c x y
      _ = 0 := by simp [sum_sub_distrib,zf,zg]
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by positivity))

structure Potentials (J : E → ℝ) (u : E → V → ℝ) : Prop where
  solve : ∀ e, A.lap J (u e) = A.inc e
  zero : ∀ e, ∑ x, u e x = 0

theorem unique_potentials [Nonempty V] {J : E → ℝ} (pos : ∀ e, 0 < J e)
    (conn : A.Connected) : ∃! u, A.Potentials J u := by
  obtain ⟨P,solve⟩ := A.linear_potential pos conn
  let u := fun e => center (P (A.inc e))
  have ok : A.Potentials J u :=
    ⟨fun e => (A.lap_center _ _).trans (solve _ (A.incidence_zero e)),fun e => center_zero _⟩
  exact ⟨u,ok,fun v hv => funext fun e => A.lap_unique pos conn
    ((hv.solve e).trans (ok.solve e).symm) (hv.zero e) (ok.zero e)⟩

theorem reconstruct [Nonempty V] {J : E → ℝ} (pos : ∀ e, 0 < J e)
    (conn : A.Connected) {u : E → V → ℝ} (data : A.Potentials J u) (f : V → ℝ) :
    center f = ∑ e, (J e * A.grad f e) • u e := by
  refine A.lap_unique pos conn ?_ (center_zero f) ?_
  · rw [A.lap_center,map_sum]
    simp only [map_smul,data.solve]
    exact A.lap_expand J f
  · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_comm]
    simp only [← Finset.mul_sum,data.zero,mul_zero,sum_const_zero]

lemma reciprocity (J : E → ℝ) (f g : V → ℝ) :
    ∑ x, A.lap J f x * g x = ∑ x, A.lap J g x * f x := by
  change (∑ x, A.div (A.current J f) x * g x) = ∑ x, A.div (A.current J g) x * f x
  rw [A.pair,A.pair]
  exact sum_congr rfl fun e _ => by simp only [current_apply];ring

/-- The row variance bound for the appendix, before applying concentration. -/
theorem coordinate_budget {J : E → ℝ} (pos : ∀ e, 0 < J e) (conn : A.Connected)
    {u : E → V → ℝ} (data : A.Potentials J u) (a : V → ℝ) (bal : ∑ x, a x = 0)
    (β : ℝ) (test : ∀ v, (∑ x, a x * v x)^2 ≤ β^2 * A.energy J v) :
    ∑ e, J e * (∑ x, a x * u e x)^2 ≤ β^2 := by
  obtain ⟨v,solve⟩ := A.in_range pos conn bal
  have grad (e : E) : ∑ x, a x * u e x = A.grad v e := by
    rw [← solve,A.reciprocity,data.solve,A.inc_test]
  simp_rw [grad]
  change A.energy J v ≤ β^2
  have h := test v
  rw [← solve,A.lap_energy,sq] at h
  rcases (A.energy_nonneg pos v).eq_or_lt with z|z
  · rw [← z]
    exact sq_nonneg _
  exact le_of_mul_le_mul_right h z

end Lovasz.Orientation
end

end PartReconstruction

/- Lovasz.WalkTrace -/
section PartWalkTrace

/-! # The walk trace and the edge Cauchy–Schwarz estimate -/


noncomputable section
open Finset
namespace Lovasz.Orientation
variable {V E : Type*} [Fintype V] [Fintype E] (A : Orientation V E) (Q : Weight V)

def CommutesWith (J : E → ℝ) : Prop :=
  ∀ f, A.lap J (Q.avg f) = Q.avg (A.lap J f)

omit [Fintype E] in
lemma avg_inc (x : V) (e : E) : Q.avg (A.inc e) x = A.grad (Q.w x) e := by
  rw [← A.inc_test]
  exact sum_congr rfl fun y _ => mul_comm _ _

lemma potential_test {J : E → ℝ} (comm : A.CommutesWith Q J)
    {u : E → V → ℝ} (data : A.Potentials J u) (e : E) (f : V → ℝ) :
    A.grad (Q.avg f) e = ∑ x, A.lap J (Q.avg (u e)) x * f x := by
  rw [comm,data.solve,← A.inc_test]
  simp only [Weight.avg,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [Q.symm y x]; ring

theorem smoothed_edge {J : E → ℝ} (nn : ∀ e, 0 ≤ J e) (comm : A.CommutesWith Q J)
    {u : E → V → ℝ} (data : A.Potentials J u) (e : E) (f : V → ℝ) :
    (A.grad (Q.avg f) e)^2 ≤ A.energy J (Q.avg (u e)) * A.energy J f := by
  rw [A.potential_test Q comm data]
  change (∑ x, A.div (A.current J (Q.avg (u e))) x * f x)^2 ≤ _
  rw [A.pair]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (nn i) (sq_nonneg _))
    (fun i _ => mul_nonneg (nn i) (sq_nonneg _)) ?_
  intro i _
  rw [A.current_apply]
  exact le_of_eq (by ring)

theorem walk_trace [Nonempty V] {J : E → ℝ} (pos : ∀ e, 0 < J e) (conn : A.Connected)
    (comm : A.CommutesWith Q J) {u : E → V → ℝ} (data : A.Potentials J u) :
    ∑ e, J e * A.energy J (Q.avg (u e)) =
      ∑ x, ∑ y, (Q.w x y - 1/(Fintype.card V:ℝ))^2 := by
  have each (e : E) : J e * A.energy J (Q.avg (u e)) =
      ∑ x, J e * Q.avg (A.inc e) x * Q.avg (u e) x := by
    rw [← A.lap_energy,comm,data.solve,Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [each]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have recov (y : V) : ∑ e, (J e * Q.avg (A.inc e) x) * u e y = center (Q.w x) y := by
    rw [A.reconstruct pos conn data]
    simp only [A.avg_inc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _ = ∑ y, Q.w x y * center (Q.w x) y := by
      simp only [← recov,Weight.avg,Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun e _ => by ring
    _ = ∑ y, (center (Q.w x) y)^2 := by
      have z : (1/(Fintype.card V:ℝ)) * ∑ y, center (Q.w x) y = 0 := by
        rw [center_zero,mul_zero]
      rw [← sub_zero (∑ y, Q.w x y * center (Q.w x) y),← z,Finset.mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      unfold center
      rw [Q.stochastic]
      ring
    _ = _ := by simp only [center,Q.stochastic]

end Lovasz.Orientation
end

end PartWalkTrace

/- Lovasz.Basic -/
section PartBasic

/-!
# The target and the final step for a connected 2-factor

Use a cycle witness even on small types. This avoids the singleton convention
in the graph-level predicate SimpleGraph.IsHamiltonian.
-/


open SimpleGraph

namespace Lovasz

variable {V : Type*} {G H : SimpleGraph V}

def VertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

def Regular (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, (G.neighborSet v).ncard = d

def HasTour (G : SimpleGraph V) [Fintype V] : Prop :=
  ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = Fintype.card V

/-- The statement labelled main in the draft. This is a proposition to prove. -/
def MainStatement : Prop :=
  ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
    G.Connected → VertexTransitive G → Regular G d → d₀ ≤ d → HasTour G

theorem regular_iff [G.LocallyFinite] {d : ℕ} :
    Regular G d ↔ G.IsRegularOfDegree d := by
  simp [Regular, IsRegularOfDegree, ncard_neighborSet]

theorem VertexTransitive.regular [Fintype V] (ht : VertexTransitive G) (u : V) :
    Regular G (G.neighborSet u).ncard := by
  classical
  intro v
  obtain ⟨φ, rfl⟩ := ht u v
  rw [ncard_neighborSet, ncard_neighborSet, φ.degree_eq]

theorem hasTour_iff [Fintype V] [DecidableEq V] :
    HasTour G ↔ ∃ v, ∃ c : G.Walk v v, c.IsHamiltonianCycle := by
  simp only [HasTour, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]

theorem HasTour.mono [Fintype V] (h : HasTour H) (le : H ≤ G) : HasTour G := by
  classical
  obtain ⟨v, c, hc⟩ := hasTour_iff.mp h
  exact hasTour_iff.mpr ⟨v, c.map (.ofLE le), hc.map Function.bijective_id⟩

theorem Regular.cycles (h : Regular H 2) : H.IsCycles := fun v _ => h v

/-- The cycle through a vertex of a connected spanning 2-factor visits all vertices. -/
theorem tour_of_connected_two_factor [Fintype V] (le : H ≤ G)
    (reg : Regular H 2) (conn : H.Connected) : HasTour G := by
  classical
  obtain ⟨v⟩ := conn.nonempty
  have hn : (H.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [reg v]; decide)
  obtain ⟨p, hp, hs⟩ :=
    reg.cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := H.connectedComponentMk v) (v := v) rfl hn
  apply HasTour.mono _ le
  refine hasTour_iff.mpr ⟨v, p, hp, hp.isPath_tail.isHamiltonian_of_mem ?_⟩
  intro w
  have hw : w ∈ p.support := by
    rw [← p.mem_verts_toSubgraph, hs]
    exact ConnectedComponent.sound (conn.preconnected w v)
  rw [← p.cons_support_tail hp.not_nil] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact p.tail.end_mem_support
  · exact hw

/-- To transfer reachability from x, it suffices to replace edges in its component. -/
theorem lift_reachable {x y : V} (h : G.Reachable x y)
    (step : ∀ ⦃u v : V⦄, G.Reachable x u → G.Adj u v → H.Reachable u v) :
    H.Reachable x y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .rfl
  | tail h e ih => exact ih.trans (step ((reachable_iff_reflTransGen ..).mpr h) e)

end Lovasz

end PartBasic

/- Lovasz.GraphArcs -/
section PartGraphArcs

/-! # Symmetric graph weights as two half-weighted orientations per edge -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R Q : Weight V}

abbrev Arc (G : SimpleGraph V) := {p : V × V // G.Adj p.1 p.2}
def arcs (G : SimpleGraph V) : Orientation V (Arc G) := ⟨fun e => e.1.1, fun e => e.1.2⟩
def half (G : SimpleGraph V) (R : Weight V) (e : Arc G) := R.w e.1.1 e.1.2 / 2

def OnGraph (G : SimpleGraph V) (R : Weight V) := ∀ x y, ¬G.Adj x y → R.w x y = 0
def Positive (G : SimpleGraph V) (R : Weight V) := ∀ x y, G.Adj x y → 0 < R.w x y
def Invariant (G : SimpleGraph V) (R : Weight V) :=
  ∀ (a : G ≃g G) x y, R.w (a x) (a y) = R.w x y

omit [Fintype V] in
lemma arcs_connected (h : G.Connected) : (arcs G).Connected := by
  intro x y
  have p := (reachable_iff_reflTransGen ..).mp (h.preconnected x y)
  induction p with
  | refl => exact .refl
  | @tail u v _ e ih => exact ih.tail ⟨⟨(u,v),e⟩,.inl ⟨rfl,rfl⟩⟩

lemma Positive.half_pos (p : Positive G R) (e : Arc G) : 0 < half G R e :=
  _root_.half_pos (p _ _ e.property)

lemma OnGraph.sum_half (s : OnGraph G R) (f : V → V → ℝ) :
    (∑ e : Arc G, half G R e * f e.1.1 e.1.2) =
      ∑ x, ∑ y, R.w x y / 2 * f x y := by
  let t : V × V → Prop := fun p => G.Adj p.1 p.2
  let F : V × V → ℝ := fun p => R.w p.1 p.2 / 2 * f p.1 p.2
  have z : ∑ e : {p // ¬t p}, F e.1 = 0 :=
    sum_eq_zero fun e _ => by simp [F,s _ _ e.property]
  have eq := Fintype.sum_subtype_add_sum_subtype t F
  rw [z,add_zero,Fintype.sum_prod_type] at eq
  exact eq

lemma OnGraph.energy (s : OnGraph G R) (f : V → ℝ) :
    (arcs G).energy (half G R) f = R.energy f := by
  rw [show (arcs G).energy (half G R) f = _ from s.sum_half (fun x y => (f x-f y)^2)]
  simp only [Weight.energy,cross,localCost,div_eq_mul_inv,Finset.sum_mul]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma OnGraph.lap (s : OnGraph G R) (f : V → ℝ) (v : V) :
    (arcs G).lap (half G R) f v = f v - R.avg f v := by
  let E (x y : V) := R.w x y / 2 * (f x-f y)
  change (∑ e : Arc G, half G R e * (f e.1.1-f e.1.2) *
    ((if e.1.1 = v then 1 else 0) - (if e.1.2 = v then 1 else 0))) = _
  simp only [mul_assoc]
  rw [s.sum_half (fun x y => (f x-f y)*((if x=v then 1 else 0)-(if y=v then 1 else 0)))]
  have a : (∑ x, ∑ y, E x y * (if x=v then 1 else 0)) = ∑ y, E v y := by
    rw [sum_comm]
    simp
  have b : (∑ x, ∑ y, E x y * (if y=v then 1 else 0)) = ∑ x, E x v := by simp
  simp only [← mul_assoc,mul_sub (R.w _ _ / 2 * _),sum_sub_distrib]
  rw [a,b,← sum_sub_distrib]
  have one : (∑ y, R.w v y * f v) = f v := by rw [← sum_mul,R.stochastic,one_mul]
  refine Eq.trans ?_ (congrArg (fun z => z-R.avg f v) one)
  rw [avg,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by unfold E; rw [R.symm x v]; ring

lemma OnGraph.comm (s : OnGraph G R) : (arcs G).CommutesWith R (half G R) := by
  intro f
  ext v
  rw [s.lap]
  simp only [s.lap,mul_sub,sum_sub_distrib,avg]

end Lovasz.Metric
end

end PartGraphArcs

/- Lovasz.SharpEdge -/
section PartSharpEdge

/-! # Optimal smoothed edge constants and their behavior under graph symmetries -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R Q : Weight V}

def Controls (R Q : Weight V) (x y : V) (a : ℝ) :=
  ∀ f, (Q.avg f x-Q.avg f y)^2 ≤ a*R.energy f

structure Sharp (R Q : Weight V) (x y : V) (a : ℝ) : Prop where
  nn : 0 ≤ a
  bound : Controls R Q x y a
  min : ∀ b, 0 ≤ b → Controls R Q x y b → a ≤ b

lemma optimal {u : Arc G → V → ℝ} (s : OnGraph G R) (p : Positive G R)
    (comm : (arcs G).CommutesWith Q (half G R)) (pot : (arcs G).Potentials (half G R) u)
    (e : Arc G) : Sharp R Q e.1.1 e.1.2 (R.energy (Q.avg (u e))) := by
  refine ⟨R.energy_nonneg _,?_,?_⟩
  · intro f
    rw [← s.energy,← s.energy]
    exact (arcs G).smoothed_edge Q (fun j => (p.half_pos j).le) comm pot e f
  · intro b bn h
    let g := Q.avg (u e)
    have eq : Q.avg g e.1.1 - Q.avg g e.1.2 = R.energy g :=
      ((arcs G).potential_test Q comm pot e g).trans
        (((arcs G).lap_energy (half G R) g).trans (s.energy g))
    have z := h g
    rw [eq,pow_two] at z
    rcases (R.energy_nonneg g).eq_or_lt with a|a
    · exact a.ge.trans bn
    · exact le_of_mul_le_mul_right z a

lemma Invariant.avg (inv : Invariant G Q) (a : G ≃g G) (f : V → ℝ) (x : V) :
    Q.avg (fun y => f (a y)) x = Q.avg f (a x) := by
  unfold Weight.avg
  exact Fintype.sum_equiv a.toEquiv _ _ fun y => by change _ = Q.w (a x) (a y)*f (a y); rw [inv]

lemma Invariant.energy (inv : Invariant G R) (a : G ≃g G) (f : V → ℝ) :
    R.energy (fun y => f (a y)) = R.energy f := by
  unfold Weight.energy cross localCost
  congr 1
  exact Fintype.sum_equiv a.toEquiv _ _ fun x =>
    Fintype.sum_equiv a.toEquiv _ _ fun y => by
      change _ = R.w (a x) (a y)*(f (a x)-f (a y))^2
      rw [inv]

variable {a b : ℝ} {x y : V}
lemma Controls.map (h : Controls R Q x y a) (p : Invariant G R) (q : Invariant G Q)
    (σ : G ≃g G) : Controls R Q (σ x) (σ y) a := by
  intro f
  simpa only [p.energy σ,q.avg σ] using h (fun y => f (σ y))

lemma Controls.flip (h : Controls R Q x y a) : Controls R Q y x a := by
  intro f
  rw [sub_sq_comm]
  exact h f

lemma Sharp.symmetry (h : Sharp R Q x y a) (k : Sharp R Q y x b) : a = b :=
  le_antisymm (h.min _ k.nn k.bound.flip) (k.min _ h.nn h.bound.flip)

lemma Sharp.transport (h : Sharp R Q x y a) (p : Invariant G R) (q : Invariant G Q)
    (σ : G ≃g G) (k : Sharp R Q (σ x) (σ y) b) : b = a := by
  refine le_antisymm (k.min _ h.nn (h.bound.map p q σ)) (h.min _ k.nn ?_)
  simpa using k.bound.map p q σ.symm

end Lovasz.Metric
end

end PartSharpEdge

/- Lovasz.SharpTrace -/
section PartSharpTrace

/-! # Invariance and trace of the optimal smoothed edge constants -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R Q : Weight V}

def rowSq (Q : Weight V) (x : V) := ∑ y, (Q.w x y)^2

structure Certificate (G : SimpleGraph V) (R Q : Weight V) where
  a : V → V → ℝ
  optimal : ∀ x y, G.Adj x y → Sharp R Q x y (a x y)
  zero : ∀ x y, ¬G.Adj x y → a x y = 0
  trace : (∑ x, ∑ y, R.w x y/2 * a x y) =
    ∑ x, ∑ y, (Q.w x y - 1/(Fintype.card V:ℝ))^2

def certificate (conn : G.Connected) (s : OnGraph G R) (p : Positive G R)
    (comm : (arcs G).CommutesWith Q (half G R)) : Certificate G R Q := by
  letI : Nonempty V := conn.nonempty
  have c := arcs_connected conn
  have ex := ((arcs G).unique_potentials p.half_pos c).exists
  let u := Classical.choose ex
  have pot : (arcs G).Potentials (half G R) u := Classical.choose_spec ex
  let a := fun x y => if h : G.Adj x y then R.energy (Q.avg (u ⟨(x,y),h⟩)) else 0
  refine ⟨a,?_,?_,?_⟩
  · intro x y h
    simp only [a,dite_eq_left h]
    exact optimal s p comm pot ⟨(x,y),h⟩
  · intro x y h
    simp [a,h]
  · rw [← s.sum_half,← (arcs G).walk_trace Q p.half_pos c comm pot]
    refine sum_congr rfl fun e _ => ?_
    simp only [a,dite_eq_left e.property,s.energy]

namespace Certificate
variable (T : Certificate G R Q)

lemma nn (x y : V) : 0 ≤ T.a x y := by
  by_cases h : G.Adj x y
  · exact (T.optimal x y h).nn
  · exact (T.zero x y h).ge

lemma symm (x y : V) : T.a x y = T.a y x := by
  by_cases h : G.Adj x y
  · exact (T.optimal x y h).symmetry (T.optimal y x h.symm)
  · rw [T.zero x y h,T.zero y x (mt Adj.symm h)]

lemma inv (p : Invariant G R) (q : Invariant G Q) (σ : G ≃g G) (x y : V) :
    T.a (σ x) (σ y) = T.a x y := by
  by_cases h : G.Adj x y
  · exact (T.optimal x y h).transport p q σ (T.optimal _ _ (σ.map_adj_iff.mpr h))
  · rw [T.zero x y h,T.zero _ _ (mt σ.map_adj_iff.mp h)]

lemma row_eq (ht : VertexTransitive G) (p : Invariant G R) (q : Invariant G Q) (x z : V) :
    ∑ y, R.w x y/2*T.a x y = ∑ y, R.w z y/2*T.a z y := by
  obtain ⟨σ,rfl⟩ := ht x z
  exact Fintype.sum_equiv σ.toEquiv _ _ fun y => by
    change _ = R.w (σ x) (σ y)/2*T.a (σ x) (σ y)
    rw [p,T.inv p q]

end Certificate

lemma centered_sq [Nonempty V] (Q : Weight V) (x : V) :
    ∑ y, (Q.w x y - 1/(Fintype.card V:ℝ))^2 ≤ rowSq Q x := by
  have pos : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← Finset.mul_sum,
    Q.stochastic, sum_const,card_univ,nsmul_eq_mul,rowSq]
  field_simp
  linarith


namespace Certificate
variable (T : Certificate G R Q)

theorem row_bound (ht : VertexTransitive G) (p : Invariant G R) (q : Invariant G Q)
    {K : ℝ} (sz : ∀ x, rowSq Q x ≤ K) (v : V) :
    ∑ y, R.w v y/2*T.a v y ≤ K := by
  let inst : Nonempty V := ⟨v⟩
  have pos : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = ∑ _ : V, ∑ y, R.w v y/2*T.a v y := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ = ∑ x, ∑ y, R.w x y/2*T.a x y := sum_congr rfl fun x _ => T.row_eq ht p q v x
    _ ≤ ∑ _ : V, K := by
      rw [T.trace]
      exact sum_le_sum fun x _ => (centered_sq Q x).trans (sz x)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem edge_bound (ht : VertexTransitive G) (p : Invariant G R) (q : Invariant G Q)
    {K : ℝ} (sz : ∀ x, rowSq Q x ≤ K) (v y : V) :
    R.w v y*T.a v y ≤ 2*K := by
  have z := (single_le_sum (f := fun z => R.w v z/2*T.a v z)
    (fun z _ => mul_nonneg (div_nonneg (R.nn v z) (by norm_num)) (T.nn v z)) (mem_univ y)).trans
    (T.row_bound ht p q sz v)
  linarith only [z]

end Certificate

end Lovasz.Metric
end

end PartSharpTrace

/- Lovasz.UniformWalk -/
section PartUniformWalk

/-! # The uniform walk and its trace estimates -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R Q : Weight V}

variable {P : Weight V} {d : ℝ}

structure Uniform (G : SimpleGraph V) (P : Weight V) (d : ℝ) : Prop where
  pos : 0 < d
  edge : ∀ x y, G.Adj x y → P.w x y = 1/d
  supp : OnGraph G P

lemma adj_count {k : ℕ} (reg : Regular G k) (x : V) :
    (univ.filter (G.Adj x)).card = k := by
  have eq : (↑(univ.filter (G.Adj x)) : Set V) = G.neighborSet x := by
    ext y
    simp
  simpa only [Set.ncard_coe_finset] using (congrArg Set.ncard eq).trans (reg x)

theorem uniform_exists {k : ℕ} (reg : Regular G k) (kp : 0 < k) :
    ∃ P, Uniform G P (k:ℝ) := by
  have dp : 0 < (k:ℝ) := by exact_mod_cast kp
  let p := fun x y => if G.Adj x y then 1/(k:ℝ) else 0
  have pn (x y : V) : 0 ≤ p x y := by unfold p; split <;> positivity
  have ps (x y : V) : p x y = p y x := by simp only [p,G.adj_comm x y]
  have st (x : V) : ∑ y, p x y = 1 := by
    unfold p
    rw [← sum_filter,sum_const,nsmul_eq_mul,adj_count reg]
    field_simp
  exact ⟨⟨p,pn,ps,st⟩,dp,fun x y h => by change p x y = _; simp [p,h],
    fun x y h => by change p x y = _; simp [p,h]⟩

namespace Uniform
variable (u : Uniform G P d)
include u

lemma positive : Positive G P := by
  intro x y h
  rw [u.edge x y h]
  exact one_div_pos.mpr u.pos

lemma inv : Invariant G P := by
  intro a x y
  by_cases h : G.Adj x y
  · rw [u.edge _ _ (a.map_adj_iff.mpr h),u.edge x y h]
  · rw [u.supp _ _ (mt a.map_adj_iff.mp h),u.supp x y h]

lemma cap (x y : V) : P.w x y ≤ 1/d := by
  by_cases h : G.Adj x y
  · exact (u.edge x y h).le
  · rw [u.supp x y h]
    exact (one_div_pos.mpr u.pos).le

lemma square (x : V) : rowSq P x ≤ 1/d := by
  calc
    _ ≤ ∑ y, P.w x y*(1/d) := sum_le_sum fun y _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (u.cap x y) (P.nn x y)
    _ = _ := by rw [← sum_mul,P.stochastic,one_mul]

variable (T : Certificate G P P) (ht : VertexTransitive G)
include ht

lemma local_sum (x : V) : ∑ y, T.a x y / 2 ≤ 1 := by
  apply le_of_mul_le_mul_left _ (one_div_pos.mpr u.pos)
  rw [mul_one,Finset.mul_sum]
  refine le_trans ?_ (T.row_bound ht u.inv u.inv u.square x)
  refine sum_le_sum fun y _ => ?_
  by_cases h : G.Adj x y
  · rw [u.edge x y h]; exact le_of_eq (by ring)
  · simp [T.zero x y h]

lemma edge_le (x y : V) : T.a x y ≤ 2 := by
  have h := (single_le_sum (f := fun z => T.a x z /2)
    (fun z _ => div_nonneg (T.nn _ _) (by norm_num)) (mem_univ y)).trans (u.local_sum T ht x)
  linarith only [h]

end Uniform

end Lovasz.Metric
end

end PartUniformWalk

/- Lovasz.FillWeight -/
section PartFillWeight

/-! # Completing the half trace weights to a stochastic matrix -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R Q : Weight V}

variable {P : Weight V} {d : ℝ}

theorem fill_weight (u : Uniform G P d) (T : Certificate G P P) (ht : VertexTransitive G) :
    ∃ X : Weight V, OnGraph G X ∧ Invariant G X ∧ ∀ x y, T.a x y/2 ≤ X.w x y := by
  let r (x : V) := 1 - ∑ y, T.a x y/2
  have nr (x : V) : 0 ≤ r x := sub_nonneg.mpr (u.local_sum T ht x)
  have common (x y : V) : r x = r y := by
    obtain ⟨σ,rfl⟩ := ht x y
    unfold r
    congr 1
    exact Fintype.sum_equiv σ.toEquiv _ _ fun z => by
      change _ = T.a (σ x) (σ z)/2
      rw [T.inv u.inv u.inv]
  let b (x y : V) := T.a x y/2 + r x * P.w x y
  have low (x y : V) : T.a x y/2 ≤ b x y :=
    le_add_of_nonneg_right (mul_nonneg (nr x) (P.nn x y))
  have nn (x y : V) : 0 ≤ b x y := le_trans (div_nonneg (T.nn x y) (by norm_num)) (low x y)
  have symm (x y : V) : b x y = b y x := by
    unfold b
    rw [T.symm x y,common x y,P.symm x y]
  have total (x : V) : ∑ y, b x y = 1 := by
    unfold b
    rw [sum_add_distrib,← Finset.mul_sum,P.stochastic,mul_one]
    unfold r
    ring
  refine ⟨⟨b,nn,symm,total⟩,?_,?_,low⟩
  · intro x y h
    change b x y = 0
    simp [b,T.zero x y h,u.supp x y h]
  · intro σ x y
    change b (σ x) (σ y) = b x y
    unfold b
    rw [T.inv u.inv u.inv,common (σ x) x,u.inv]

lemma entry_one (X : Weight V) (x y : V) : X.w x y ≤ 1 :=
  (single_le_sum (f := X.w x) (fun z _ => X.nn x z) (mem_univ y)).trans_eq (X.stochastic x)

lemma square_one (X : Weight V) (x : V) : rowSq X x ≤ 1 := by
  refine le_trans ?_ (X.stochastic x).le
  unfold rowSq
  refine sum_le_sum fun y _ => ?_
  rw [pow_two]
  exact mul_le_of_le_one_right (X.nn x y) (entry_one X x y)

def mix (P X : Weight V) {c : ℝ} (cn : 0 ≤ c) (small : c ≤ 1/2) : Weight V where
  w x y := (1-c)*P.w x y + c*X.w x y
  nn x y := add_nonneg (mul_nonneg (by linarith) (P.nn _ _)) (mul_nonneg cn (X.nn _ _))
  symm x y := by rw [P.symm x y,X.symm x y]
  stochastic x := by
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,P.stochastic,X.stochastic]
    ring

end Lovasz.Metric
end

end PartFillWeight

/- Lovasz.WalkError -/
section PartWalkError

/-! # Iterating a symmetric stochastic averaging operator in squared norm -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Geometry

open Lovasz.Weight
variable {V : Type} [Fintype V] (R : Weight V)

def walk : ℕ → (V → ℝ) → V → ℝ
  | 0, f => f
  | t+1, f => R.avg (walk t f)

lemma avg_square (f : V → ℝ) (x : V) : (R.avg f x)^2 ≤ R.avg (fun y => (f y)^2) x := by
  have h := sum_nonneg (s := univ) fun y _ =>
    mul_nonneg (R.nn x y) (sq_nonneg (f y - R.avg f x))
  have eq (y : V) : R.w x y * (f y - R.avg f x)^2 =
      R.w x y * (f y)^2 - 2*R.avg f x*(R.w x y*f y) + (R.avg f x)^2 * R.w x y := by ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,R.stochastic,mul_one] at h
  unfold avg at *
  linarith only [h]

lemma contract_sq (f g : V → ℝ) :
    ∑ x, (R.avg f x-R.avg g x)^2 ≤ ∑ x, (f x-g x)^2 := by
  refine le_trans ?_ (R.avg_total (fun x => (f x-g x)^2)).le
  refine sum_le_sum fun x _ => ?_
  simpa only [avg,Pi.sub_apply,mul_sub,sum_sub_distrib] using avg_square R (f-g) x

lemma step_sq (a b : V → ℝ) {r D : ℝ} (rp : 0 < r)
    (ha : ∑ x, (a x)^2 ≤ D) (hb : ∑ x, (b x)^2 ≤ r^2*D) :
    ∑ x, (a x+b x)^2 ≤ (r+1)^2*D := by
  apply le_of_mul_le_mul_left _ rp
  calc
    _ ≤ ∑ x, ((r+1)*r*(a x)^2+(r+1)*(b x)^2) := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun x _ => by linarith only [sq_nonneg (r*a x-b x)]
    _ ≤ (r+1)*r*D+(r+1)*(r^2*D) := by
      rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
        (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by ring

theorem walk_error (t : ℕ) (f : V → ℝ) :
    ∑ x, (f x-walk R t f x)^2 ≤ 2*(t:ℝ)^2*R.energy f := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    by_cases e : t = 0
    · simpa [e,walk] using R.avg_error_sq f
    have b : ∑ x, (R.avg f x - R.avg (walk R t f) x)^2 ≤ (t:ℝ)^2*(2*R.energy f) :=
      (contract_sq R f (walk R t f)).trans (ih.trans_eq (by ring))
    have h := step_sq (fun x => f x-R.avg f x)
      (fun x => R.avg f x-R.avg (walk R t f) x) (by positivity) (R.avg_error_sq f) b
    simp only [sub_add_sub_cancel] at h
    rw [walk,Nat.cast_succ]
    exact h.trans_eq (by ring)

end Lovasz.Geometry
end

end PartWalkError

/- Lovasz.MixWalk -/
section PartMixWalk

/-! # Entry, energy and squared row bounds for mixtures -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R Q : Weight V}

variable {P : Weight V} {d : ℝ}

variable {X : Weight V} {c : ℝ} (cn : 0 ≤ c) (cs : c ≤ 1/2)

lemma mix_supp (p : OnGraph G P) (q : OnGraph G X) : OnGraph G (mix P X cn cs) := by
  intro x y h
  simp only [mix,p x y h,q x y h,mul_zero,add_zero]

lemma mix_inv (p : Invariant G P) (q : Invariant G X) : Invariant G (mix P X cn cs) := by
  intro a x y
  simp only [mix,p a,q a]

lemma mix_ge (P X : Weight V) (x y : V) : P.w x y /2 ≤ (mix P X cn cs).w x y := by
  simp only [mix]
  have h := mul_nonneg (show 0 ≤ 1/2-c by linarith) (P.nn x y)
  linarith only [h,mul_nonneg cn (X.nn x y)]

lemma mix_pos (X : Weight V) (p : Positive G P) : Positive G (mix P X cn cs) :=
  fun x y e => lt_of_lt_of_le (_root_.half_pos (p x y e)) (mix_ge cn cs P X x y)

lemma mix_lower (P X : Weight V) (x y : V) : c*X.w x y ≤ (mix P X cn cs).w x y :=
  le_add_of_nonneg_left (mul_nonneg (by linarith) (P.nn _ _))

lemma mix_cap (u : Uniform G P d) (h : 1/d = c^2) (X : Weight V) (x y : V) :
    (mix P X cn cs).w x y ≤ 2*c := by
  have e := (u.cap x y).trans_eq h
  have z := mul_le_of_le_one_right cn (entry_one X x y)
  simp only [mix]
  nlinarith only [mul_nonneg cn (P.nn x y), e,z,cn,mul_nonneg cn (sub_nonneg.mpr cs)]

lemma mix_sq (P X : Weight V) (x : V) :
    rowSq (mix P X cn cs) x ≤ 2*rowSq P x + (2*c^2)*rowSq X x := by
  unfold rowSq
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have h : ((1-c)*P.w x y)^2 ≤ (P.w x y)^2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (P.nn _ _))
      (mul_le_of_le_one_left (P.nn ..) (by linarith)) 2
  simp only [mix]
  linarith only [h,sq_nonneg ((1-c)*P.w x y - c*X.w x y)]

lemma mix_row (u : Uniform G P d) (h : 1/d = c^2) (X : Weight V) (x : V) :
    rowSq (mix P X cn cs) x ≤ 4*c^2 := by
  refine (mix_sq cn cs P X x).trans ?_
  linarith only [(u.square x).trans_eq h,mul_le_of_le_one_right (sq_nonneg c) (square_one X x)]

lemma mix_avg (P X : Weight V) (f : V → ℝ) (x : V) :
    (mix P X cn cs).avg f x = (1-c)*P.avg f x+c*X.avg f x := by
  simp only [Weight.avg,mix,add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum]

lemma mix_energy (P X : Weight V) (f : V → ℝ) :
    P.energy f ≤ 2*(mix P X cn cs).energy f := by
  simp only [Weight.energy,cross,localCost]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [mix_ge cn cs P X x y]) (sq_nonneg _)

end Lovasz.Metric
end

end PartMixWalk

/- Lovasz.Gradient -/
section PartGradient

/-! # Splitting an edge difference into an average and an error -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Geometry

open Lovasz.Orientation Lovasz.Weight Real
variable {V J B : Type} [Fintype V] [Fintype J] [Fintype B] (A : Orientation V J)

lemma sq_bridge {a b c K : ℝ} (p : (a-c)^2 ≤ K) (q : (b-c)^2 ≤ K) :
    (a-b)^2 ≤ 4*K := by
  linarith only [p,q,sq_nonneg (a+b-2*c)]

lemma sq_split (a b c : ℝ) :
    (a-c)^2 ≤ 2*(a-b)^2 + 2*(b-c)^2 := by
  linarith only [sq_nonneg (a+c-2*b)]

variable {A} {R : Weight V} {ρ : ℝ}

omit [Fintype J] in
lemma raw_grad (f g : V → ℝ) (j : J) (h : (A.grad g j)^2 ≤ ρ*R.energy f)
    {s : ℝ} (dev : ∑ x, (f x-g x)^2 ≤ s*R.energy f) :
    (A.grad f j)^2 ≤ (8*s+2*ρ)*R.energy f := by
  have b (x : V) : (f x-g x)^2 ≤ s*R.energy f :=
    (single_le_sum (f := fun x => (f x-g x)^2) (fun _ _ => sq_nonneg _) (mem_univ x)).trans dev
  have d := sq_bridge (c := 0) (a := f (A.tail j)-g (A.tail j)) (b := f (A.head j)-g (A.head j))
    (by rw [sub_zero]; exact b _) (K := s*R.energy f) (by rw [sub_zero]; exact b _)
  have e := sq_split (A.grad f j) (A.grad g j) 0
  unfold grad at *
  linarith only [d,e,h]


end Lovasz.Geometry
end

end PartGradient

/- Lovasz.EdgeRemainder -/
section PartEdgeRemainder

/-! # The uniform walk controls all its edges before mixing -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R Q : Weight V}

variable {P : Weight V} {d : ℝ}

variable {X : Weight V} {c : ℝ} (cn : 0 ≤ c) (cs : c ≤ 1/2)

open Geometry
variable (u : Uniform G P d) (T : Certificate G P P) (ht : VertexTransitive G)

include u ht T in
lemma uniform_raw {x y : V} (e : G.Adj x y) (f : V → ℝ) :
    (f x-f y)^2 ≤ 20*P.energy f := by
  have h : (P.avg f x-P.avg f y)^2 ≤ 2*P.energy f :=
    ((T.optimal x y e).bound f).trans
      (mul_le_mul_of_nonneg_right (u.edge_le T ht x y) (P.energy_nonneg f))
  have z := raw_grad (A := arcs G) (R := P) (ρ := 2) f (P.avg f) ⟨(x,y),e⟩ h (P.avg_error_sq f)
  norm_num at z
  exact z

include u ht T in
theorem local_avg (s : OnGraph G X) (f : V → ℝ) (x : V) :
    (X.avg f x-f x)^2 ≤ 20*P.energy f := by
  have h := avg_square X (fun y => f y-f x) x
  have eq : X.avg (fun y => f y-f x) x = X.avg f x - f x := by
    simp only [Weight.avg,mul_sub,sum_sub_distrib,← sum_mul,X.stochastic,one_mul]
  rw [eq] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ y, X.w x y*(20*P.energy f) := by
      refine sum_le_sum fun y _ => ?_
      by_cases h : G.Adj x y
      · exact mul_le_mul_of_nonneg_left (uniform_raw u T ht h.symm f) (X.nn x y)
      · simp [s x y h]
    _ = _ := by rw [← sum_mul,X.stochastic,one_mul]

include u ht T in
lemma replacement (s : OnGraph G X) (f : V → ℝ) (x : V) :
    ((mix P X cn cs).avg f x-P.avg f x)^2 ≤ 80*c^2*P.energy f := by
  have a := sq_bridge (local_avg u T ht s f x) (local_avg u T ht u.supp f x)
  rw [mix_avg]
  rw [show (1-c)*P.avg f x+c*X.avg f x-P.avg f x = c*(X.avg f x-P.avg f x) by ring,mul_pow]
  exact (mul_le_mul_of_nonneg_left a (sq_nonneg c)).trans_eq (by ring)

include u ht T in
lemma light_edge (s : OnGraph G X) {x y : V} (e : G.Adj x y) (f : V → ℝ) :
    ((mix P X cn cs).avg f x-(mix P X cn cs).avg f y)^2 ≤
      (2*T.a x y+640*c^2)*P.energy f := by
  let g := (mix P X cn cs).avg f
  let p := P.avg f
  have h (v : V) : ((g v-p v)-0)^2 ≤ 80*c^2*P.energy f := by
    rw [sub_zero]
    exact replacement cn cs u T ht s f v
  have z : (p x-p y)^2 ≤ T.a x y*P.energy f := (T.optimal x y e).bound f
  change (g x-g y)^2 ≤ _
  linarith only [z,sq_bridge (h x) (h y),sq_split (g x-g y) (p x-p y) 0]

end Lovasz.Metric
end

end PartEdgeRemainder

/- Lovasz.LowEdges -/
section PartLowEdges

/-! # The heavy and light edge cases in the invariant metric lemma -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R Q : Weight V}

variable {P : Weight V} {d : ℝ}

variable {X : Weight V} {c : ℝ} (cn : 0 ≤ c) (cs : c ≤ 1/2)

variable {a : ℝ} (ap : 0 < a) (eq : c = a^2)

include cs eq ap in
lemma low_factor {z : ℝ} (h : z ≤ a) :
    2*z + 640*c^2 ≤ 642*a := by
  have h1 : a ≤ 1 := by nlinarith only [cs,eq]
  have h2 : c ≤ a := by rw [eq,pow_two]; exact mul_le_of_le_one_right ap.le h1
  have h3 : c^2 ≤ c := by
    rw [pow_two]
    exact mul_le_of_le_one_right (by rw [eq]; positivity) (by linarith only [cs])
  linarith only [h,h2,h3]

include ap eq in
lemma heavy_factor {w z : ℝ} (nn : 0 ≤ z) (low : c*(a/2) ≤ w) (high : w*z ≤ 2*(4*c^2)) :
    z ≤ 16*a := by
  have cp : 0 < c := eq.symm ▸ pow_pos ap 2
  apply le_of_mul_le_mul_left _ (show 0 < c*(a/2) by positivity)
  exact (mul_le_mul_of_nonneg_right low nn).trans (high.trans_eq (by rw [eq]; ring))

variable (u : Uniform G P d) (T : Certificate G P P) (ht : VertexTransitive G)
  (conn : G.Connected) (s : OnGraph G X) (inv : Invariant G X)
  (floor : ∀ x y, T.a x y/2 ≤ X.w x y) (degree : 1/d = c^2)
include u ht T conn s inv floor degree eq ap

theorem low {x y : V} (e : G.Adj x y) (f : V → ℝ) :
    ((mix P X cn cs).avg f x-(mix P X cn cs).avg f y)^2 ≤
      1284*a*(mix P X cn cs).energy f := by
  let W := mix P X cn cs
  have wn := W.energy_nonneg f
  rcases le_total (T.a x y) a with h|h
  · refine (light_edge cn cs u T ht s e f).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_right (low_factor cs ap eq h) (P.energy_nonneg f)) ?_
    exact (mul_le_mul_of_nonneg_left (mix_energy cn cs P X f)
      (by positivity : 0 ≤ 642*a)).trans_eq (by ring)
  · have iw : Invariant G W := mix_inv cn cs u.inv inv
    have sw : OnGraph G W := mix_supp cn cs u.supp s
    have pw : Positive G W := mix_pos cn cs X u.positive
    let B := certificate conn sw pw sw.comm
    have upper := B.edge_bound ht iw iw (mix_row cn cs u degree X) x y
    have lower : c*(a/2) ≤ W.w x y := le_trans (mul_le_mul_of_nonneg_left
      (le_trans (div_le_div_of_nonneg_right h (by norm_num)) (floor x y)) cn) (mix_lower cn cs P X x y)
    have z := heavy_factor ap eq (B.nn x y) lower upper
    exact ((B.optimal x y e).bound f).trans
      (mul_le_mul_of_nonneg_right (by linarith only [z,ap] : B.a x y ≤ 1284*a) wn)

end Lovasz.Metric
end

end PartLowEdges

/- Lovasz.Cubic -/
section PartCubic

/-! # The clipped cubic used to smooth binary cuts in Section 12 -/


noncomputable section
namespace Lovasz

def clip (x : ℝ) := min 1 (max 0 x)
def cubic (x : ℝ) := 3 * x ^ 2 - 2 * x ^ 3
def smooth (x : ℝ) := cubic (clip x)

lemma clip_range (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma clip_lip (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  have ub : x - y ≤ |x - y| := le_abs_self _
  have lb : -(x - y) ≤ |x - y| := neg_le_abs _
  have nn := abs_nonneg (x - y)
  unfold clip
  rw [abs_le]
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

lemma clip_distance {b : ℝ} (hb : b = 0 ∨ b = 1) (x : ℝ) : |b - clip x| ≤ |b - x| := by
  have he : clip b = b := by rcases hb with rfl | rfl <;> norm_num [clip]
  simpa only [he] using clip_lip b x

lemma cubic_complement (x : ℝ) : cubic (1 - x) = 1 - cubic x := by unfold cubic; ring

private lemma cubic_zero_bound {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |cubic a| ≤ 3 * a ^ 2 := by
  have h : 0 ≤ a ^ 2 := sq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left ha' h
  have h₂ := mul_nonneg h ha
  unfold cubic
  rw [abs_le]
  constructor <;> nlinarith

theorem smooth_close {b : ℝ} (hb : b = 0 ∨ b = 1) (x : ℝ) :
    |b - smooth x| ≤ 3 * (b - x) ^ 2 := by
  obtain ⟨lo, hi⟩ := clip_range x
  have h : (b - clip x) ^ 2 ≤ (b - x) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (clip_distance hb x) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3))
  rcases hb with rfl | rfl
  · simpa [smooth] using cubic_zero_bound lo hi
  · rw [smooth, ← cubic_complement]
    exact cubic_zero_bound (by linarith) (by linarith)

private lemma cubic_gap_zero {a c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    |cubic a - cubic c| ≤ |a - c| * (3 * (a + c)) := by
  have fac : cubic a - cubic c = (a - c) * (3 * (a + c) - 2 * (a ^ 2 + a*c + c ^ 2)) := by
    unfold cubic
    ring
  rw [fac, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg ha hc, mul_nonneg ha (sub_nonneg.mpr ha'),
    mul_nonneg hc (sub_nonneg.mpr hc'), mul_nonneg ha (sub_nonneg.mpr hc'),
    mul_nonneg hc (sub_nonneg.mpr ha')]

private lemma cubic_gap {b a c : ℝ} (hb : b = 0 ∨ b = 1) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    |cubic a - cubic c| ≤ |a - c| * (3 * (|b - a| + |b - c|)) := by
  rcases hb with rfl | rfl
  · simpa [abs_of_nonneg ha, abs_of_nonneg hc] using cubic_gap_zero ha ha' hc hc'
  · have h := cubic_gap_zero (a := 1 - a) (c := 1 - c)
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [cubic_complement, cubic_complement, sub_sub_sub_cancel_left, sub_sub_sub_cancel_left,
      abs_sub_comm (cubic c), abs_sub_comm c] at h
    rw [abs_of_nonneg (sub_nonneg.mpr ha'), abs_of_nonneg (sub_nonneg.mpr hc')]
    exact h

theorem smooth_gap {b : ℝ} (hb : b = 0 ∨ b = 1) (x y : ℝ) :
    |smooth x - smooth y| ≤ 6 * |x - y| * (|b - x| + |x - y|) := by
  have h := cubic_gap hb (clip_range x).1 (clip_range x).2 (clip_range y).1 (clip_range y).2
  have hy : |b - clip y| ≤ |b - x| + |x - y| :=
    (clip_distance hb y).trans (abs_sub_le b x y)
  have hs : 3 * (|b - clip x| + |b - clip y|) ≤ 6 * (|b - x| + |x - y|) := by
    linarith [clip_distance hb x, abs_nonneg (x - y)]
  refine h.trans ?_
  rw [mul_comm (6 : ℝ) |x - y|, mul_assoc]
  exact mul_le_mul (clip_lip x y) hs
    (mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (abs_nonneg _))) (abs_nonneg _)

end Lovasz
end

end PartCubic

/- Lovasz.Threshold -/
section PartThreshold

/-! # Scalar estimates for the two cut maps in the observation labelled clip -/


noncomputable section
namespace Lovasz

def mid (x : ℝ) : Prop := 1/4 ≤ x ∧ x ≤ 3/4
def threshold (x : ℝ) : ℝ := if 1/2 ≤ x then 1 else 0
def ramp (x : ℝ) : ℝ := clip (2*x - 1/2)

lemma threshold_binary (x : ℝ) : threshold x = 0 ∨ threshold x = 1 := by
  unfold threshold
  split <;> simp

lemma ramp_lip (x y : ℝ) : |ramp x - ramp y| ≤ 2 * |x-y| := by
  apply (clip_lip _ _).trans_eq
  rw [show 2*x - 1/2 - (2*y - 1/2) = 2*(x-y) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma ramp_close {b : ℝ} (hb : b = 0 ∨ b = 1) (x : ℝ) :
    |b - ramp x| ≤ 16 * (b - x)^2 := by
  have ⟨lo,hi⟩ := clip_range (2*x - 1/2)
  unfold ramp
  rcases hb with rfl | rfl
  · by_cases h : x ≤ 1/4
    · rw [clip, max_eq_left (by linarith : 2*x - 1/2 ≤ 0), min_eq_right zero_le_one]
      simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (sq_nonneg (0-x))
    · rw [abs_le]
      constructor <;> nlinarith
  · by_cases h : 3/4 ≤ x
    · rw [clip, max_eq_right (by linarith : 0 ≤ 2*x - 1/2),
        min_eq_left (by linarith : 1 ≤ 2*x - 1/2)]
      simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (sq_nonneg (1-x))
    · rw [abs_le]
      constructor <;> nlinarith

lemma outside_middle {x y : ℝ} (hx : ¬mid x) (hy : ¬mid y) (h : |x-y| < 1/2) :
    threshold x = threshold y ∧ ramp x = ramp y := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  have left (u : ℝ) (hu : u < 1/4) : threshold u = 0 ∧ ramp u = 0 := by
    rw [threshold, ite_eq_right (by linarith : ¬ (1:ℝ)/2 ≤ u), ramp, clip,
      max_eq_left (by linarith : 2*u - 1/2 ≤ 0), min_eq_right zero_le_one]
    exact ⟨rfl,rfl⟩
  have right (u : ℝ) (hu : 3/4 < u) : threshold u = 1 ∧ ramp u = 1 := by
    rw [threshold, ite_eq_left (by linarith : (1:ℝ)/2 ≤ u), ramp, clip,
      max_eq_right (by linarith : 0 ≤ 2*u - 1/2),
      min_eq_left (by linarith : 1 ≤ 2*u - 1/2)]
    exact ⟨rfl,rfl⟩
  unfold mid at hx hy
  by_cases l : x < 1/4
  · have m : y < 1/4 := by
      by_contra! hn
      exact hy ⟨hn, by linarith⟩
    rw [(left x l).1,(left y m).1,(left x l).2,(left y m).2]
    exact ⟨rfl,rfl⟩
  · have r : 3/4 < x := lt_of_not_ge fun h' => hx ⟨le_of_not_gt l,h'⟩
    have m : 3/4 < y := lt_of_not_ge fun h' => hy ⟨by linarith,h'⟩
    rw [(right x r).1,(right y m).1,(right x r).2,(right y m).2]
    exact ⟨rfl,rfl⟩

lemma binary_mid {u b : ℝ} (h : mid u) (hb : b = 0 ∨ b = 1) : 1 ≤ 16 * (u-b)^2 := by
  obtain ⟨a,c⟩ := h
  rcases hb with rfl | rfl <;> nlinarith

end Lovasz
end

end PartThreshold

/- Lovasz.SmallCuts -/
section PartSmallCuts

/-! # Small cuts and balanced demands, simplified.tex lines 474–491 -/


noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace Lovasz

private lemma nearby {b x : ℝ} (hb : b = 0 ∨ b = 1) (h : |b - x| ≤ 1/4) :
    threshold x = b := by
  obtain ⟨l,r⟩ := abs_le.mp h
  rcases hb with rfl | rfl
  · exact ite_eq_right (by linarith : ¬ (1:ℝ)/2 ≤ x)
  · exact ite_eq_left (by linarith : (1:ℝ)/2 ≤ x)

private lemma propagate {V : Type*} {G : SimpleGraph V} (p : V → ℝ)
    (same : ∀ x y, G.Adj x y → p x = p y) {x y : V} (r : G.Reachable x y) : p x = p y := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => rfl
  | cons e _ ih => exact (same _ _ e).trans ih

variable {V : Type*} [Fintype V]

/-- V is the induced graph on A. The projection g has already been
restricted to A. The budget E may be the energy of any ambient extension. -/
theorem smallcuts {G : SimpleGraph V} (conn : G.Connected) (f g : V → ℝ)
    (bin : ∀ z, f z = 0 ∨ f z = 1) {E : ℝ}
    (high : ∑ z, (f z - g z)^2 ≤ 4 * E)
    (deg : ∀ x, 256 * E < (G.neighborSet x).ncard)
    (edge : ∀ x y, G.Adj x y → |g x - g y| ≤ 1/8) :
    ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
      ((univ.filter fun z => f z ≠ b).card : ℝ) ≤ 256 * E := by
  let bad := univ.filter fun z => 1/8 ≤ |f z - g z|
  have size : (bad.card : ℝ) ≤ 256 * E := by
    calc
      _ = ∑ _z ∈ bad, (1:ℝ) := by simp
      _ ≤ ∑ z ∈ bad, 64 * (f z - g z)^2 := by
        apply sum_le_sum
        intro z hz
        have h : 1/8 ≤ |f z - g z| := (mem_filter.mp hz).2
        nlinarith [sq_abs (f z - g z)]
      _ ≤ ∑ z, 64 * (f z - g z)^2 := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun _ _ _ => mul_nonneg (by norm_num) (sq_nonneg _))
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith
  have near (x : V) : |threshold (g x) - g x| ≤ 1/4 := by
    obtain ⟨y, hy, good⟩ : ∃ y, G.Adj x y ∧ y ∉ bad := by
      by_contra! all
      have sub : G.neighborSet x ⊆ (bad : Set V) := fun y h => all y h
      have count : (G.neighborSet x).ncard ≤ bad.card := by
        simpa using Set.ncard_le_ncard sub
      exact (deg x).not_ge ((Nat.cast_le.mpr count).trans size)
    have fine : |f y - g y| < 1/8 := lt_of_not_ge fun h => good (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h : |f y - g x| ≤ 1/4 := by
      have tri := abs_sub_le (f y) (g y) (g x)
      rw [abs_sub_comm (g y)] at tri
      linarith [edge x y hy]
    rwa [nearby (bin y) h]
  have same (x y : V) (adj : G.Adj x y) : threshold (g x) = threshold (g y) := by
    obtain ⟨a,b⟩ := abs_le.mp (near x)
    obtain ⟨c,d⟩ := abs_le.mp (near y)
    obtain ⟨p,q⟩ := abs_le.mp (edge x y adj)
    rcases threshold_binary (g x) with hx | hx <;>
      rcases threshold_binary (g y) with hy | hy <;> linarith
  obtain ⟨x⟩ := conn.nonempty
  refine ⟨threshold (g x), threshold_binary _, le_trans ?_ size⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _, le_of_not_gt fun fine => (mem_filter.mp hz).2 ?_⟩
  have eq := propagate (fun t => threshold (g t)) same (conn z x)
  exact (nearby (bin z) (by linarith : |f z - g z| ≤ 1/4)).symm.trans eq

/-- Both sides of the energy split in (tiny), with T = d^(1/5). -/
theorem tiny (f h : V → ℝ) (bin : ∀ x, f x = 0 ∨ f x = 1)
    (bal : ∑ x, h x = 0) {M T E : ℝ} (cap : ∀ x, |h x| ≤ M)
    (nn : 0 ≤ M) (pos : 0 < T)
    (small : E ≤ T → ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
      ((univ.filter fun z => f z ≠ b).card : ℝ) ≤ 256 * E) :
    |∑ x, h x * f x| ≤ (256 * M + (∑ x, |h x|) / T) * E := by
  have hn : 0 ≤ ∑ x, |h x| := sum_nonneg fun _ _ => abs_nonneg _
  rw [add_mul]
  rcases le_or_gt E T with le | gt
  · obtain ⟨b,bb,size⟩ := small le
    have en : 0 ≤ E := by
      linarith [Nat.cast_nonneg (α := ℝ) (univ.filter fun z => f z ≠ b).card]
    have sub : ∑ x, h x * f x = ∑ x, h x * (f x - b) := by
      simp [mul_sub,sum_sub_distrib,← Finset.sum_mul,bal]
    rw [sub]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (div_nonneg hn pos.le) en)
    calc
      _ ≤ ∑ x, |h x * (f x - b)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, if f x ≠ b then M else 0 := by
        apply sum_le_sum
        intro x _
        by_cases he : f x = b
        · simp [he]
        · rw [ite_eq_left he,abs_mul]
          have bd : |f x - b| ≤ 1 := by
            rcases bin x with t | t <;> rcases bb with s | s <;> norm_num [t,s]
          exact (mul_le_of_le_one_right (abs_nonneg _) bd).trans (cap x)
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right size nn]
  · apply le_add_of_nonneg_of_le (by have := pos.trans gt; positivity)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (show ∑ x, |h x| ≤ (∑ x, |h x|) / T * E by
      simpa only [div_mul_cancel₀ _ pos.ne'] using
        mul_le_mul_of_nonneg_left gt.le (div_nonneg hn pos.le))
    refine sum_le_sum fun x _ => ?_
    rcases bin x with e | e <;> simp [e]

end Lovasz
end

end PartSmallCuts

/- Lovasz.InvariantMetric -/
section PartInvariantMetric

/-! # The invariant metric lemma for connected vertex-transitive graphs of degree at least four -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R Q : Weight V}

variable {P : Weight V} {d : ℝ}

structure Good (G : SimpleGraph V) (d : ℝ) (W : Weight V) : Prop where
  supp : OnGraph G W
  positive : Positive G W
  inv : Invariant G W
  lower : ∀ x y, G.Adj x y → 1/(2*d) ≤ W.w x y
  cap : ∀ x y, W.w x y ≤ 2*d^(-(1:ℝ)/2)
  remainder : ∀ f, (∑ x, (f x-W.avg f x)^2) ≤ 2*W.energy f
  low : ∀ x y, G.Adj x y → ∀ f,
    (W.avg f x-W.avg f y)^2 ≤ 1284*d^(-(1:ℝ)/4)*W.energy f
  raw : ∀ x y, G.Adj x y → ∀ f, (f x-f y)^2 ≤ 40*W.energy f

def Blend (P W : Weight V) (d : ℝ) : Prop :=
  ∃ X : Weight V, ∃ cn : 0 ≤ d^(-(1:ℝ)/2), ∃ cs : d^(-(1:ℝ)/2) ≤ 1/2,
    W = mix P X cn cs

theorem mixed_metric (conn : G.Connected) (ht : VertexTransitive G)
    (u : Uniform G P d) (large : 4 ≤ d) :
    ∃ W : Weight V, Good G d W ∧ Blend P W d := by
  let T := certificate conn u.supp u.positive u.supp.comm
  obtain ⟨X,s,inv,floor⟩ := fill_weight u T ht
  have dp := u.pos
  let a := d^(-(1:ℝ)/4)
  let c := d^(-(1:ℝ)/2)
  have ap : 0 < a := by unfold a; positivity
  have cn : 0 ≤ c := by unfold c; positivity
  have eq : c = a^2 := by
    unfold a c
    rw [pow_two,← Real.rpow_add dp]
    norm_num
  have degree : 1/d = c^2 := by
    unfold c
    rw [pow_two,← Real.rpow_add dp,show -(1:ℝ)/2 + -1/2 = -1 by norm_num,
      Real.rpow_neg_one,one_div]
  have cs : c ≤ 1/2 := by
    have h : 1/d ≤ 1/4 := by rw [div_le_iff₀ dp]; linarith
    nlinarith only [h,degree]
  let W := mix P X cn cs
  refine ⟨W,⟨mix_supp cn cs u.supp s,mix_pos cn cs X u.positive,mix_inv cn cs u.inv inv,
    ?_,mix_cap cn cs u degree X,W.avg_error_sq,?_,?_⟩,⟨X,cn,cs,rfl⟩⟩
  · intro x y h
    have z := mix_ge cn cs P X x y
    rw [u.edge _ _ h] at z
    exact le_trans (le_of_eq (by ring)) z
  · intro x y h f
    exact low cn cs ap eq u T ht conn s inv floor degree h f
  · intro x y h f
    have z := uniform_raw u T ht h f
    have g : P.energy f ≤ 2*W.energy f := mix_energy cn cs P X f
    linarith only [z,g]

theorem build_metric (conn : G.Connected) (ht : VertexTransitive G)
    (u : Uniform G P d) (large : 4 ≤ d) :
    ∃ W : Weight V, Good G d W ∧ ∀ x y, P.w x y/2 ≤ W.w x y := by
  obtain ⟨W,w,X,cn,cs,rfl⟩ := mixed_metric conn ht u large
  exact ⟨_,w,mix_ge cn cs P X⟩

/-- Lemma metric of the fourth manuscript, with explicit constants. -/
theorem metric {k : ℕ} (conn : G.Connected) (ht : VertexTransitive G)
    (reg : Regular G k) (large : 4 ≤ k) :
    ∃ W : Weight V, Good G (k:ℝ) W := by
  obtain ⟨_,u⟩ := uniform_exists reg (by omega)
  obtain ⟨W,h,_⟩ := build_metric conn ht u (by exact_mod_cast large)
  exact ⟨W,h⟩

end Lovasz.Metric
end

end PartInvariantMetric

/- Lovasz.TinyGraph -/
section PartTinyGraph

/-! # The small-cut and balanced-demand estimates for the constructed weighting -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {R Q : Weight V}

variable {P : Weight V} {d : ℝ}

open Filter

def Large (d : ℝ) := 0 < d ∧ 256*d^((1:ℝ)/5) < d ∧
  1284*d^(-(1:ℝ)/4)*d^((1:ℝ)/5) ≤ ((1:ℝ)/8)^2

theorem eventually_large : ∀ᶠ d : ℝ in atTop, Large d := by
  have high := tendsto_rpow_atTop (show (0:ℝ) < 1/20 by norm_num)
  filter_upwards [high.eventually (eventually_ge_atTop 82176),eventually_gt_atTop 1]
    with d big h
  have dp : 0 < d := by linarith
  unfold Large
  refine ⟨dp,?_,?_⟩
  · have m := Real.rpow_le_rpow_of_exponent_le h.le (show (1:ℝ)/20 ≤ 4/5 by norm_num)
    have eq : d^((4:ℝ)/5)*d^((1:ℝ)/5) = d := by
      rw [← Real.rpow_add dp,show (4:ℝ)/5 + 1/5 = 1 by norm_num,Real.rpow_one]
    exact (mul_lt_mul_of_pos_right (by linarith : 256 < d^((4:ℝ)/5)) (by positivity)).trans_eq eq
  · have eq : d^(-(1:ℝ)/4)*d^((1:ℝ)/5)*d^((1:ℝ)/20) = 1 := by
      rw [← Real.rpow_add dp,← Real.rpow_add dp,show -(1:ℝ)/4+1/5+1/20 = 0 by norm_num,
        Real.rpow_zero]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < d^((1:ℝ)/20))
    linarith only [eq,big]

variable {W : Weight V} {k : ℕ}

theorem Good.small (w : Good G (k:ℝ) W) (conn : G.Connected) (reg : Regular G k)
    (size : Large (k:ℝ)) {F : V → ℝ} (bin : Binary F)
    (low : W.energy F ≤ (k:ℝ)^((1:ℝ)/5)) :
    ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
      ((univ.filter fun z => F z ≠ b).card:ℝ) ≤ 256*W.energy F := by
  obtain ⟨dp,h,q⟩ := size
  apply smallcuts conn F (W.avg F) bin
  · linarith only [w.remainder F,W.energy_nonneg F]
  · intro x
    rw [reg x]
    linarith only [h,low]
  · intro x y e
    have bound := (w.low x y e F).trans ((mul_le_mul_of_nonneg_left low (by positivity)).trans q)
    nlinarith only [sq_abs (W.avg F x-W.avg F y),bound]

theorem Good.tiny (w : Good G (k:ℝ) W) (conn : G.Connected) (reg : Regular G k)
    (size : Large (k:ℝ)) {F : V → ℝ} (bin : Binary F) (h : V → ℝ)
    (bal : ∑ x, h x = 0) {M : ℝ} (nn : 0 ≤ M) (cap : ∀ x, |h x| ≤ M) :
    |∑ x, h x*F x| ≤ (256*M+(∑ x, |h x|)/(k:ℝ)^((1:ℝ)/5))*W.energy F :=
  Lovasz.tiny F h bin bal cap nn (Real.rpow_pos_of_pos size.1 _) (w.small conn reg size bin)

/-- The degree threshold is independent of the number of vertices. -/
theorem metric_tiny : ∀ᶠ k : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → VertexTransitive G → Regular G k →
    ∃ W : Weight V, Good G (k:ℝ) W ∧
      ∀ F : V → ℝ, Binary F → ∀ h : V → ℝ, (∑ x, h x = 0) →
      ∀ M : ℝ, 0 ≤ M → (∀ x, |h x| ≤ M) →
      |∑ x, h x*F x| ≤ (256*M+(∑ x, |h x|)/(k:ℝ)^((1:ℝ)/5))*W.energy F := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_large,
    eventually_ge_atTop 4] with k size big V _ G conn ht reg
  obtain ⟨W,w⟩ := metric conn ht reg big
  exact ⟨W,w,fun _ bin h bal _ nn cap => w.tiny conn reg size bin h bal nn cap⟩

end Lovasz.Metric
end

end PartTinyGraph

/- Lovasz.PacketScale -/
section PartPacketScale

/-! # Numerical inequalities for all eligible unions at a common degree threshold -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers



open Lovasz.Ten.Returns Lovasz.Unified Filter
variable {d D Λ t : ℝ}

/-- Numerical room independent of the size of the graph. -/
structure Room (d D Λ : ℝ) : Prop where
  dp : 1 ≤ d
  big : 81 ≤ D
  large : 100000000 ≤ Λ
  lg : 1 ≤ log Λ
  ratio : log d = 20000 * log Λ
  wide : 50000 * log D ≤ log Λ
  tiny : d^(-1/2:ℝ) ≤ D^(-500:ℝ)
  cut : Lovasz.Metric.Large d

theorem eventually_ready :
    ∀ᶠ d : ℕ in atTop, Room d (scale d) (ambient d) := by
  have grows : Tendsto (fun d : ℕ => ambient d) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/20000 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_packet 81,scale_room 1000000000 (by norm_num),
    scale_grows.eventually (eventually_ge_atTop (exp 1)),
    grows.eventually (eventually_ge_atTop 100000000),
    grows.eventually (eventually_ge_atTop (exp 1)),
    tendsto_natCast_atTop_atTop.eventually Lovasz.Metric.eventually_large]
    with d base high sp large e cut
  obtain ⟨_,big,size,tiny,_⟩ := base
  have dp : 0 < (d:ℝ) := by linarith
  have sd : 1 ≤ log (scale d) := by simpa using Real.log_le_log (exp_pos 1) sp
  have lg : 1 ≤ log (ambient d) := by simpa using Real.log_le_log (exp_pos 1) e
  have eq := log_ambient dp
  refine ⟨size,big,large,lg,by linarith only [eq],?_,tiny,cut⟩
  nlinarith only [sd,high,eq]

namespace Room
variable (r : Room d D Λ)
include r

lemma width (w : 1/(4*(qCount D:ℝ)) ≤ t) : 1/Λ ≤ t := by
  have lg := log_nonneg (show 1 ≤ D by linarith [r.big])
  obtain ⟨_,tp,_,l⟩ := class_log (by linarith [r.big]) w
  have lp : 0 < Λ := by linarith [r.large]
  apply (Real.log_le_log_iff (by positivity) tp).mp
  rw [one_div,log_inv]
  linarith only [l,r.wide,lg]

lemma order (w : 1/(4*(qCount D:ℝ)) ≤ t) :
    1/Λ^120 ≤ t^3*D^(-500:ℝ) := by
  have lp : 0 < Λ := by linarith [r.large]
  have dp : 0 < D := by linarith [r.big]
  have tp : 0 < t := lt_of_lt_of_le (by positivity) (r.width w)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow dp,
    one_div,Real.log_inv,Real.log_pow]
  have tw := Real.log_le_log (by positivity) (r.width w)
  rw [one_div,Real.log_inv] at tw
  push_cast
  linarith only [tw,r.wide,r.lg]

lemma power (w : 1/Λ ≤ t) : 1408*(1/Λ^120) ≤ t^4 ∧
    32000*(266*(1/Λ^7)) ≤ (1/Λ)*t^2 ∧ 1/Λ^120 ≤ t^2 ∧ 1/Λ^1000 ≤ t := by
  have big := r.large
  have lp : 0 < Λ := by linarith
  have a : 1 ≤ Λ := by linarith
  have pay (n m : ℕ) (lt : m+1 ≤ n) {c : ℝ} (le : c ≤ Λ) :
      c*(1/Λ^n) ≤ (1/Λ)^m := by
    rw [one_div,← div_eq_mul_inv,one_div,inv_pow,div_le_iff₀ (by positivity)]
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    calc
      _ ≤ Λ*Λ^m := mul_le_mul_of_nonneg_right le (by positivity)
      _ = Λ^(m+1) := (pow_succ' _ _).symm
      _ ≤ Λ^n := pow_le_pow_right₀ a lt
  refine ⟨(pay 120 4 (by decide) (by linarith)).trans (pow_le_pow_left₀ (by positivity) w 4),
    ?_,?_,?_⟩
  · rw [← mul_assoc]
    refine (pay 7 3 (by decide) (by linarith)).trans ?_
    rw [show (1/Λ)^3 = (1/Λ)*(1/Λ)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w 2) (by positivity)
  · simpa using (pay 120 2 (by decide) a).trans (pow_le_pow_left₀ (by positivity) w 2)
  · simpa using (pay 1000 1 (by decide) a).trans (by simpa using w : (1/Λ)^1 ≤ t)

end Room

end Lovasz.Ten.Layers
end

end PartPacketScale

/- Lovasz.PacketNumbers -/
section PartPacketNumbers

/-! # All edge weights fit the metric and trial scales, up to D to the power 1080 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers



open Lovasz.Ten.Returns Lovasz.Unified Filter
variable {d D Λ t k : ℝ}

namespace Room
variable (r : Room d D Λ)
include r

lemma dp' : 0 < d := by linarith [r.dp]
lemma lp : 0 < Λ := by linarith [r.large]
lemma one : 1 ≤ Λ := by linarith [r.large]
lemma ld : 0 ≤ log D := log_nonneg (by linarith [r.big])

lemma smooth : 4*d^(-(1:ℝ)/2) ≤ 1/Λ^1000 := by
  have dp := r.dp'
  have lp := r.lp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow dp,one_div,log_inv,Real.log_pow]
  push_cast
  have v : log 4 ≤ log Λ := Real.log_le_log (by norm_num) (by linarith [r.large])
  linarith only [r.ratio,r.lg,v]

lemma floor : Λ^(-(20001:ℝ)) ≤ 1/(4*d) := by
  have dp := r.dp'
  have lp := r.lp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow lp,one_div,log_inv,Real.log_mul (by norm_num) dp.ne']
  have v : log 4 ≤ log Λ := Real.log_le_log (by norm_num) (by linarith [r.large])
  linarith only [r.ratio,v]

lemma trial (w : 1/Λ ≤ t) (lo : D ≤ k) (hi : k ≤ D^1080) :
    k*(4*d^(-(1:ℝ)/2)) ≤ t*d^(-49/100:ℝ) := by
  have dp := r.dp'
  have lp := r.lp
  have tp := (show 0 < 1/Λ by positivity).trans_le w
  have Dp : 0 < D := by linarith [r.big]
  have kp := Dp.trans_le lo
  have kx := Real.log_le_log kp hi
  rw [Real.log_pow] at kx
  have v : log 4 ≤ log Λ := Real.log_le_log (by norm_num) (by linarith [r.large])
  have z := Real.log_le_log (by positivity) w
  rw [one_div,log_inv] at z
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul kp.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_mul tp.ne' (by positivity),Real.log_rpow dp,Real.log_rpow dp]
  push_cast at kx
  linarith only [r.ratio,r.wide,r.lg,v,z,kx]

lemma half : 1/Λ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith [r.large])

lemma prob : d^(-49/100:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos r.dp (by norm_num)

end Room

/-- A fixed multiple of log Λ is eventually below D, uniformly for all k ≥ D. -/
theorem cost_room (C : ℝ) (cn : 0 ≤ C) :
    ∀ᶠ d : ℕ in atTop, C*log (ambient d) ≤ scale d := by
  filter_upwards [eventually_ready, eventually_ge_atTop (1:ℕ),
    (tendsto_log_atTop.comp scale_grows).eventually
      (eventually_ge_atTop (C*(Nat.factorial 11:ℝ)))]
    with d room one bound
  have hn := room.ld
  have f : 0 < (Nat.factorial 11:ℝ) := by exact_mod_cast Nat.factorial_pos 11
  have e := Real.pow_div_factorial_le_exp (log (scale d)) hn 11
  rw [Real.exp_log (scale_pos d),div_le_iff₀ f] at e
  have below : log (ambient d) ≤ (log (scale d))^10 := by
    linarith only [room.ratio,room.lg,log_degree one]
  refine (mul_le_mul_of_nonneg_left below cn).trans ?_
  apply le_of_mul_le_mul_right _ f
  change C*(Nat.factorial 11:ℝ) ≤ log (scale d) at bound
  have h := mul_le_mul_of_nonneg_right bound (pow_nonneg hn 10)
  rw [pow_succ' _ 10] at e
  linarith only [h,e]

end Lovasz.Ten.Layers
end

end PartPacketNumbers

/- Lovasz.EightForm -/
section PartEightForm

/-! # Quadratic costs for the ternary decision tree, eighth draft, lines 1714–1773 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

def size (x : I → ℝ) := ∑ i, x i ^ 2

lemma size_nn (x : I → ℝ) : 0 ≤ size x := sum_nonneg fun _ _ => sq_nonneg _

lemma size_ge (x : I → ℝ) (i : I) : x i ^ 2 ≤ size x :=
  single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

structure Model (I : Type) [Fintype I] where
  Q : QuadraticForm ℝ (I → ℝ)
  root : I
  C : ℝ
  δ : ℝ
  K : ℝ
  big : 1 ≤ C
  pos : 0 < δ
  small : δ ≤ 1
  two : 2 ≤ K
  low : ∀ x i, 2 * x i ^ 2 ≤ Q x
  bot : ∀ x, δ * size x ≤ Q x
  top : ∀ x, Q x ≤ C * size x

namespace Model
variable (D : Model I)

def cost (a : ℕ) (x : I → ℝ) : ℝ := D.Q x + a * size x

lemma cp : 0 < D.C := lt_of_lt_of_le zero_lt_one D.big
lemma kp : 0 < D.K := by linarith [D.two]

lemma nn (x : I → ℝ) : 0 ≤ D.Q x :=
  (mul_nonneg D.pos.le (size_nn x)).trans (D.bot x)

lemma zero (a : ℕ) : D.cost a 0 = 0 := by simp [cost,size]

lemma control (a : ℕ) (x : I → ℝ) (i : I) :
    (1 + (a:ℝ)) * x i ^ 2 ≤ D.cost a x := by
  unfold cost
  linarith only [D.low x i,sq_nonneg (x i),
    mul_le_mul_of_nonneg_left (size_ge x i) (Nat.cast_nonneg (α := ℝ) a)]

lemma line (a : ℕ) (x y : I → ℝ) (t : ℝ) :
    D.cost a (x+t • y) = D.cost a x +
    t * (D.cost a (x+y) - D.cost a x - D.cost a y) + t^2 * D.cost a y := by
  have q := D.Q.polar_smul_right t x y
  simp only [QuadraticMap.polar,QuadraticMap.map_smul,smul_eq_mul] at q
  have l : size (x+t • y) = size x + t*(size (x+y)-size x-size y) + t^2*size y := by
    unfold size
    rw [← sum_sub_distrib,← sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold cost
  linarith only [q,congrArg (fun z => (a:ℝ)*z) l]

lemma quadratic (x y : I → ℝ) (t : ℝ) :
    D.Q (x+t • y) = D.Q x + t*(D.Q (x+y)-D.Q x-D.Q y) + t^2*D.Q y := by
  simpa [cost] using D.line 0 x y t

end Model

end Lovasz.Eight.Pattern
end

end PartEightForm

/- Lovasz.EightEliminate -/
section PartEightEliminate

/-! # Minimizing a nonnegative quadratic form over labels by linear elimination -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

section Eliminate
variable {X : Type} [AddCommGroup X] [Module ℝ X]

lemma line_formula (Q : QuadraticForm ℝ X) (x d : X) (t : ℝ) :
    Q (x + t • d) = Q x + t*Q.polarBilin x d + t^2*Q d := by
  have q := Q.polar_smul_right t x d
  simp only [QuadraticMap.polar,QuadraticMap.map_smul,smul_eq_mul] at q
  rw [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar]
  linarith only [q]

lemma eliminate_one (Q : QuadraticForm ℝ X) (nn : ∀ x, 0 ≤ Q x) (d : X) :
    ∃ P : X →ₗ[ℝ] X, (∀ x, ∃ t : ℝ, P x = x + t • d) ∧
      ∀ x (t : ℝ), Q (P x) ≤ Q (x + t • d) := by
  by_cases zero : Q d = 0
  · refine ⟨LinearMap.id,fun x => ⟨0,by simp⟩,?_⟩
    intro x t
    have vanish : Q.polarBilin x d = 0 := by
      by_contra h
      have z := nn (x + ((-Q x-1)/Q.polarBilin x d) • d)
      rw [line_formula,div_mul_cancel₀ _ h,zero,mul_zero] at z
      linarith only [z]
    simp [line_formula,vanish,zero]
  have pos := lt_of_le_of_ne (nn d) (Ne.symm zero)
  let f : X →ₗ[ℝ] ℝ := (-1/(2*Q d)) • Q.polarBilin.flip d
  let P : X →ₗ[ℝ] X := LinearMap.id + f.smulRight d
  have eq (x) : P x = x + f x • d := rfl
  refine ⟨P,fun x => ⟨f x,eq x⟩,?_⟩
  intro x t
  have h : 2*Q d*f x = -Q.polarBilin x d := by
    change 2*Q d*(-1/(2*Q d)*Q.polarBilin x d) = _
    field_simp
  rw [eq,line_formula,line_formula]
  linarith only [mul_nonneg (sq_nonneg (t-f x)) pos.le,congrArg (fun z => (t-f x)*z) h]

omit [Fintype I] in
theorem eliminate_set (L : (I → ℝ) →ₗ[ℝ] X) (S : Finset I)
    (Q : QuadraticForm ℝ X) (nn : ∀ x, 0 ≤ Q x) :
    ∃ P : X →ₗ[ℝ] X, (∀ x, ∃ v, P x = x + L v) ∧
      ∀ x v, (∀ i, i ∉ S → v i = 0) → Q (P x) ≤ Q (x + L v) := by
  induction S using Finset.induction_on generalizing Q with
  | empty =>
    refine ⟨LinearMap.id,fun x => ⟨0,by simp⟩,?_⟩
    intro x v h
    have z : v = 0 := funext fun i => h i (notMem_empty _)
    simp [z]
  | @insert i S _ ih =>
    let e : I → ℝ := Pi.single i 1
    obtain ⟨R,offset,best⟩ := eliminate_one Q nn (L e)
    obtain ⟨P,move,least⟩ := ih (Q.comp R) (fun x => nn (R x))
    refine ⟨R.comp P,?_,?_⟩
    · intro x
      obtain ⟨v,hv⟩ := move x
      obtain ⟨t,ht⟩ := offset (P x)
      exact ⟨v+t • e,by rw [LinearMap.comp_apply,ht,hv,map_add,map_smul,add_assoc]⟩
    intro x v hv
    let u := v - v i • e
    have valid (j) (hj : j ∉ S) : u j = 0 := by
      by_cases eq : j = i
      · simp [u,e,eq]
      · simp [u,e,eq,hv j (by simp [eq,hj])]
    have last : x + L u + v i • L e = x + L v := by
      unfold u
      rw [map_sub,map_smul,add_assoc,sub_add_cancel]
    exact (least x u valid).trans ((best (x+L u) (v i)).trans_eq (congrArg Q last))

end Eliminate

end Lovasz.Eight.Pattern
end

end PartEightEliminate

/- Lovasz.EightJoint -/
section PartEightJoint

/-! # The joint cost of a pattern and its vertex labels in the eighth draft, lines 1714–1725 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

variable {V : Type} [Fintype V]

structure Pairs (I V : Type) [Fintype V] where
  W : Weight V
  a : I → V
  b : I → V
  μ : I → ℝ
  τ : ℝ
  pos : 0 < τ
  nn : ∀ i, 0 ≤ μ i
  small : ∀ i, μ i ≤ 1

namespace Pairs
variable (P : Pairs I V)

def grad (v : V → ℝ) (i : I) := v (P.a i) - v (P.b i)

def weight (u : I → ℝ) := ∑ i, P.μ i * u i ^ 2

def raw (u : I → ℝ) (v : V → ℝ) :=
  P.weight u + (P.τ * P.W.energy v + size (u - P.grad v))

lemma weight_nn (u) : 0 ≤ P.weight u :=
  sum_nonneg fun i _ => mul_nonneg (P.nn i) (sq_nonneg _)

lemma raw_nn (u v) : 0 ≤ P.raw u v :=
  add_nonneg (P.weight_nn _) (add_nonneg (mul_nonneg P.pos.le (P.W.energy_nonneg _)) (size_nn _))

abbrev Input (I V : Type) := (I → ℝ) × (V → ℝ)

def word (i : I) : Input I V →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (LinearMap.fst ℝ _ _)

def label (x : V) : Input I V →ₗ[ℝ] ℝ :=
  (LinearMap.proj x).comp (LinearMap.snd ℝ _ _)

def squared {X : Type} [AddCommGroup X] [Module ℝ X] (f : X →ₗ[ℝ] ℝ) :=
  QuadraticMap.linMulLin f f

def joint : QuadraticForm ℝ (Input I V) :=
  (∑ i, P.μ i • squared (word i)) +
  ((P.τ/2) • (∑ x, ∑ y, P.W.w x y • squared (label x - label y)) +
   ∑ i, squared (word i - (label (P.a i) - label (P.b i))))

lemma joint_eval (z : Input I V) : P.joint z = P.raw z.1 z.2 := by
  simp [joint,squared,word,label,raw,weight,size,Weight.energy,Weight.cross,
    Weight.localCost,grad,pow_two]
  ring

end Pairs

end Lovasz.Eight.Pattern
end

end PartEightJoint

/- Lovasz.EightQuadratic -/
section PartEightQuadratic

/-! # The minimum in the manuscript is attained and defines a quadratic form -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

variable {V : Type} [Fintype V]

namespace Pairs
variable (P : Pairs I V)

/-- The absolute multiplier in the paper can be fixed at 100 under the bounds below. -/
structure Represents (Q : QuadraticForm ℝ (I → ℝ)) : Prop where
  attained : ∀ u, ∃ v, Q u = 100 * P.raw u v
  compare : ∀ u v, Q u ≤ 100 * P.raw u v

theorem exists_form : ∃ Q, P.Represents Q := by
  let L : (V → ℝ) →ₗ[ℝ] Input I V := LinearMap.inr ℝ _ _
  let U : (I → ℝ) →ₗ[ℝ] Input I V := LinearMap.inl ℝ _ _
  have put (u v) : U u + L v = (u,v) := by simp [U,L]
  obtain ⟨R,shift,best⟩ := eliminate_set L univ P.joint fun z =>
    (P.raw_nn z.1 z.2).trans_eq (P.joint_eval z).symm
  refine ⟨(100:ℝ) • P.joint.comp (R.comp U),?_,?_⟩
  · intro u
    obtain ⟨v,hv⟩ := shift (U u)
    refine ⟨v,?_⟩
    change 100*P.joint (R (U u)) = _
    rw [hv,put,P.joint_eval]
  · intro u v
    change 100*P.joint (R (U u)) ≤ _
    have h := best (U u) v (fun i hi => False.elim (hi (mem_univ i)))
    rw [put,P.joint_eval (u,v)] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)

lemma weight_le (u) : P.weight u ≤ size u := by
  exact sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (P.small i)

lemma raw_zero (u) : P.raw u 0 ≤ 2 * size u := by
  have gr : P.grad 0 = 0 := by funext i; simp [grad]
  have e : P.W.energy 0 = 0 := by simp [Weight.energy,Weight.cross,Weight.localCost]
  rw [raw,gr,e,mul_zero,zero_add,sub_zero]
  linarith only [P.weight_le u]

lemma weight_lower {δ : ℝ} (low : ∀ i, δ ≤ P.μ i) (u) : δ * size u ≤ P.weight u := by
  unfold size weight
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (low i) (sq_nonneg _)

lemma grad_bound (u v) : P.weight (P.grad v) ≤ 2*P.raw u v := by
  have h : P.weight (P.grad v) ≤ 2*P.weight u + 2*size (u-P.grad v) := by
    unfold weight size
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply]
    linarith only [mul_nonneg (P.nn i) (sq_nonneg (2*u i-P.grad v i)),
      mul_le_of_le_one_left (sq_nonneg (u i-P.grad v i)) (P.small i)]
  unfold raw
  linarith only [h,mul_nonneg P.pos.le (P.W.energy_nonneg v)]

end Pairs

end Lovasz.Eight.Pattern
end

end PartEightQuadratic

/- Lovasz.NineCost -/
section PartNineCost

/-! # The endpoint error and the quadratic minimum, ninth draft, lines 1729–1742 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Eight.Pattern Lovasz.Eight.Pattern.Pairs
variable {I V : Type} [Fintype I] [Fintype V]

namespace Cost
variable (P : Pairs I V)

def ends := (univ.image P.a) ∪ (univ.image P.b)

def residual (v : V → ℝ) := ∑ x ∈ ends P, (v x - P.W.avg v x)^2

def bracket (u : I → ℝ) (v : V → ℝ) :=
  P.τ * P.W.energy v + residual P v + size (u - P.grad v)

def cost (u : I → ℝ) (v : V → ℝ) := P.weight u + 32 * bracket P u v

lemma residual_nn (v) : 0 ≤ residual P v := sum_nonneg fun _ _ => sq_nonneg _

lemma bracket_nn (u v) : 0 ≤ bracket P u v :=
  add_nonneg (add_nonneg (mul_nonneg P.pos.le (P.W.energy_nonneg v))
    (residual_nn P v)) (size_nn _)

lemma cost_nn (u v) : 0 ≤ cost P u v :=
  add_nonneg (P.weight_nn _) (mul_nonneg (by norm_num) (bracket_nn P _ _))

def errorLabel (x : V) : Input I V →ₗ[ℝ] ℝ :=
  label x - ∑ y, P.W.w x y • label y

def paired : QuadraticForm ℝ (Input I V) :=
  (∑ i, P.μ i • squared (word i)) + (32:ℝ) •
    ((P.τ/2) • (∑ x, ∑ y, P.W.w x y • squared (label x - label y)) +
      (∑ x ∈ ends P, squared (errorLabel P x)) +
      (∑ i, squared (word i - (label (P.a i) - label (P.b i)))))

lemma paired_eval (z : Input I V) : paired P z = cost P z.1 z.2 := by
  simp [paired,squared,word,label,errorLabel,cost,bracket,residual,weight,size,
    Weight.energy,Weight.cross,Weight.localCost,Weight.avg,grad,pow_two,
    LinearMap.sum_apply]
  ring

structure Represents (Q : QuadraticForm ℝ (I → ℝ)) : Prop where
  attained : ∀ u, ∃ v, Q u = cost P u v
  compare : ∀ u v, Q u ≤ cost P u v

theorem minimum : ∃ Q, Represents P Q := by
  let L : (V → ℝ) →ₗ[ℝ] Input I V := LinearMap.inr ℝ _ _
  let U : (I → ℝ) →ₗ[ℝ] Input I V := LinearMap.inl ℝ _ _
  have put (u v) : U u + L v = (u,v) := by simp [U,L]
  obtain ⟨R,shift,best⟩ := eliminate_set L univ (paired P) fun z =>
    (cost_nn P z.1 z.2).trans_eq (paired_eval P z).symm
  refine ⟨(paired P).comp (R.comp U),?_,?_⟩
  · intro u
    obtain ⟨v,hv⟩ := shift (U u)
    exact ⟨v,by rw [QuadraticMap.comp_apply,LinearMap.comp_apply,hv,put,paired_eval]⟩
  · intro u v
    have h := best (U u) v (fun i hi => False.elim (hi (mem_univ i)))
    rw [put,paired_eval P (u,v)] at h
    exact h

end Cost

end Lovasz.Nine
end

end PartNineCost

/- Lovasz.NineBounds -/
section PartNineBounds

/-! # Coordinate bounds for the ninth draft without incidence assumptions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Eight.Pattern Lovasz.Eight.Pattern.Pairs
variable {I V : Type} [Fintype I] [Fintype V]

namespace Cost
variable (P : Pairs I V)

def Smooth := ∀ i, ∀ v, (P.W.avg v (P.a i) - P.W.avg v (P.b i))^2 ≤
  P.τ * P.W.energy v

lemma four (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (b-c),
    sq_nonneg (b-d),sq_nonneg (c-d)]

lemma both (v : V → ℝ) (i) (h : P.a i ≠ P.b i) :
    (v (P.a i)-P.W.avg v (P.a i))^2+(v (P.b i)-P.W.avg v (P.b i))^2 ≤ residual P v := by
  have sub : {P.a i,P.b i} ⊆ ends P := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,(mem_singleton.mp h).symm⟩)
  have z := sum_le_sum_of_subset_of_nonneg
    (f := fun x => (v x-P.W.avg v x)^2) sub (fun _ _ _ => sq_nonneg _)
  simpa [h,residual] using z

/-- The four squared errors occur in disjoint terms of the bracket.
In particular 8 would suffice as the multiplier before the minimum. -/
lemma coordinate (g : Smooth P) (u v) (i : I) :
    u i ^ 2 ≤ 4 * bracket P u v := by
  have le : (u i - P.grad v i)^2 ≤ size (u - P.grad v) := size_ge (u-P.grad v) i
  unfold bracket
  by_cases h : P.a i = P.b i
  · simp [grad,h] at le
    linarith only [le,sq_nonneg (u i),residual_nn P v,
      mul_nonneg P.pos.le (P.W.energy_nonneg v)]
  have eq : u i - P.grad v i + (v (P.a i) - P.W.avg v (P.a i)) +
      (P.W.avg v (P.a i) - P.W.avg v (P.b i)) + -(v (P.b i) - P.W.avg v (P.b i)) =
      u i := by unfold grad; ring
  have z := four (u i - P.grad v i) (v (P.a i) - P.W.avg v (P.a i))
    (P.W.avg v (P.a i) - P.W.avg v (P.b i)) (-(v (P.b i) - P.W.avg v (P.b i)))
  rw [eq,neg_sq] at z
  linarith only [z,le,g i v,both P v i h]

lemma bounds {Q : QuadraticForm ℝ (I → ℝ)} (rep : Represents P Q) (g : Smooth P)
    (u) (i : I) : 2*u i^2 + P.weight u ≤ Q u ∧ Q u ≤ 33 * size u := by
  constructor
  · obtain ⟨v,hv⟩ := rep.attained u
    rw [hv,cost]
    linarith only [coordinate P g u v i,bracket_nn P u v]
  · have gr : P.grad 0 = 0 := by funext j; simp [grad]
    have e : P.W.energy 0 = 0 := by simp [Weight.energy,Weight.cross,Weight.localCost]
    have r : residual P 0 = 0 := by simp [residual,Weight.avg]
    have h := rep.compare u 0
    rw [cost,bracket,e,r,gr,sub_zero] at h
    linarith only [h,P.weight_le u]

end Cost

end Lovasz.Nine
end

end PartNineBounds

/- Lovasz.EightMinimum -/
section PartEightMinimum

/-! # Existence of a minimizing completion for every prescribed partial word -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable (D : Model I)

lemma cost_cont (a : ℕ) : Continuous (D.cost a) := by
  let e (i : I) : I → ℝ := Pi.single i 1
  have expand (x : I → ℝ) : ∑ i, x i • e i = x := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  let B := D.Q.polarBilin
  have rep (x : I → ℝ) : D.Q x = (∑ i, x i * ∑ j, x j * B (e j) (e i)) / 2 := by
    have eq : B (∑ i, x i • e i) (∑ i, x i • e i) = 2 * D.Q x := by
      rw [expand]
      exact (D.Q.polar_self x).trans (two_smul ℕ _ |>.trans (two_mul _).symm)
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at eq
    linarith only [eq]
  unfold cost size
  simp_rw [rep]
  fun_prop

def fits (S : Finset I) (u x : I → ℝ) := ∀ i ∈ S, x i = u i

theorem exists_min (a : ℕ) (S : Finset I) (u : I → ℝ) :
    ∃ x, fits S u x ∧ ∀ y, fits S u y → D.cost a x ≤ D.cost a y := by
  let b : I → ℝ := fun _ => D.cost a u + 1
  have boxes (x) (h : D.cost a x ≤ D.cost a u) : x ∈ Set.Icc (-b) b := by
    have aux (i) : x i ^ 2 ≤ D.cost a u := by
      linarith only [D.control a x i,h,mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sq_nonneg (x i))]
    constructor
    · intro i
      change -(D.cost a u + 1) ≤ x i
      nlinarith only [aux i,sq_nonneg (x i + 1/2)]
    · intro i
      change x i ≤ D.cost a u + 1
      nlinarith only [aux i,sq_nonneg (x i - 1/2)]
  let F := Set.Icc (-b) b ∩ {x | fits S u x}
  have closed : IsClosed {x | fits S u x} := by
    simp only [fits,Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    exact isClosed_eq (by fun_prop) continuous_const
  have comp : IsCompact F := isCompact_Icc.inter_right closed
  have hu : u ∈ F := ⟨boxes u le_rfl,fun _ _ => rfl⟩
  obtain ⟨x,hx,best⟩ := comp.exists_isMinOn ⟨u,hu⟩ (D.cost_cont a).continuousOn
  refine ⟨x,hx.2,fun y hy => ?_⟩
  rcases le_total (D.cost a y) (D.cost a u) with l|l
  · exact best ⟨boxes _ l,hy⟩
  · exact (best hu).trans l

def fit (a : ℕ) (S : Finset I) (u : I → ℝ) : I → ℝ :=
  Classical.choose (D.exists_min a S u)

lemma fixed (a : ℕ) (S : Finset I) (u : I → ℝ) : fits S u (D.fit a S u) :=
  (Classical.choose_spec (D.exists_min a S u)).1

lemma best (a : ℕ) (S : Finset I) (u y : I → ℝ) (h : fits S u y) :
    D.cost a (D.fit a S u) ≤ D.cost a y := (Classical.choose_spec (D.exists_min a S u)).2 y h

end Model

end Lovasz.Eight.Pattern
end

end PartEightMinimum

/- Lovasz.EightRise -/
section PartEightRise

/-! # Exact increase of a quadratic minimum when more entries are prescribed -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable (D : Model I)

def value (a : ℕ) (S : Finset I) (u : I → ℝ) := D.cost a (D.fit a S u)

lemma cost_nn (a : ℕ) (x : I → ℝ) : 0 ≤ D.cost a x :=
  add_nonneg (D.nn x) (mul_nonneg (Nat.cast_nonneg _) (size_nn x))

lemma rise (a : ℕ) (S : Finset I) (u y : I → ℝ) (h : fits S u y) :
    D.cost a (y-D.fit a S u) = D.cost a y - D.value a S u := by
  let x := D.fit a S u
  let d := y - x
  let b := D.cost a (x+d) - D.cost a x - D.cost a d
  let t := -b/(D.cost a d+1)
  have pos : 0 < D.cost a d+1 := by linarith only [D.cost_nn a d]
  have eq : t*(D.cost a d+1) = -b := div_mul_cancel₀ _ pos.ne'
  have valid : fits S u (x+t • d) := by
    intro i hi
    simp [d,x,h i hi,D.fixed a S u i hi]
  have le : D.cost a x ≤ D.cost a (x+t • d) := D.best a S u _ valid
  rw [D.line] at le
  change D.cost a x ≤ D.cost a x + t*b + t^2*D.cost a d at le
  have z : t = 0 := by
    apply sq_eq_zero_iff.mp
    linarith only [sq_nonneg t,le,congrArg (fun r => t*r) eq]
  have zero : D.cost a (x+d) - D.cost a x - D.cost a d = 0 := by
    change b = 0
    linarith only [eq,z,congrArg (fun r => r*D.cost a d) z]
  rw [show x+d=y by unfold d; rw [add_comm,sub_add_cancel]] at zero
  exact (sub_eq_zero.mp zero).symm

lemma drop (a : ℕ) {S T : Finset I} (sub : S ⊆ T) (u : I → ℝ) :
    D.cost a (D.fit a T u - D.fit a S u) = D.value a T u - D.value a S u :=
  D.rise _ _ _ _ fun i hi => D.fixed a T u i (sub hi)

lemma same (a : ℕ) {S : Finset I} {u v : I → ℝ} (eq : fits S u v) :
    D.fit a S u = D.fit a S v := by
  have hu : fits S u (D.fit a S v) :=
    fun i hi => (D.fixed a S v i hi).trans (eq i hi)
  have le : D.value a S v ≤ D.value a S u := D.best _ _ _ _ fun i hi =>
    (D.fixed a S u i hi).trans (eq i hi).symm
  funext i
  have b := D.control a (D.fit a S v-D.fit a S u) i
  rw [D.rise a S u _ hu,Pi.sub_apply] at b
  apply Eq.symm
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  change _ ≤ D.value a S v - D.value a S u at b
  exact le_antisymm (nonpos_of_mul_nonpos_right (b.trans (sub_nonpos.mpr le)) (by positivity))
    (sq_nonneg _)

lemma start (a : ℕ) (u : I → ℝ) : D.fit a ∅ u = 0 := by
  have z := D.best a ∅ u 0 (by simp [fits])
  rw [D.zero] at z
  funext i
  apply sq_eq_zero_iff.mp
  exact le_antisymm (nonpos_of_mul_nonpos_right ((D.control _ _ i).trans z) (by positivity))
    (sq_nonneg _)

lemma finish (a : ℕ) (u : I → ℝ) : D.fit a univ u = u :=
  funext fun i => D.fixed a univ u i (mem_univ i)

end Model

end Lovasz.Eight.Pattern
end

end PartEightRise

/- Lovasz.EightScores -/
section PartEightScores

/-! # Scores and deterministic choices of the next coordinate and sign -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable (D : Model I)

def levels := range (⌈2*D.C*D.K⌉₊+1)

lemma level_zero : 0 ∈ D.levels := by simp [levels]

def score (S : Finset I) (u : I → ℝ) (i : I) :=
  D.levels.sup' ⟨0,D.level_zero⟩ (fun a => |D.fit a S u i| / (1+(a:ℝ)))

lemma dominates (S : Finset I) (u : I → ℝ) (i : I) {a : ℕ} (ha : a ∈ D.levels) :
    |D.fit a S u i| ≤ (1+(a:ℝ))*D.score S u i := by
  rw [mul_comm,← div_le_iff₀ (by positivity : 0 < 1+(a:ℝ))]
  exact le_sup' (f := fun b : ℕ => |D.fit b S u i|/(1+(b:ℝ))) ha

lemma score_nn (S : Finset I) (u : I → ℝ) (i : I) : 0 ≤ D.score S u i := by
  have e := D.dominates S u i D.level_zero
  simpa using (abs_nonneg _).trans e

lemma realizes (S : Finset I) (u : I → ℝ) (i : I) :
    ∃ a ∈ D.levels, D.score S u i = |D.fit a S u i| / (1+(a:ℝ)) :=
  exists_mem_eq_sup' ⟨0,D.level_zero⟩ (fun a => |D.fit a S u i| / (1+(a:ℝ)))

def pick (S : Finset I) (s : I → ℝ) : I :=
  if S = ∅ then D.root else
    if h : Sᶜ.Nonempty then Classical.choose (Sᶜ.exists_max_image s h) else D.root

def ask (S : Finset I) (u : I → ℝ) := D.pick S (D.score S u)

lemma fresh {S : Finset I} (h : S ≠ univ) (u : I → ℝ) : D.ask S u ∉ S := by
  have ht : Sᶜ.Nonempty := by simpa [Finset.nonempty_iff_ne_empty] using h
  by_cases e : S = ∅
  · simp [e]
  unfold ask pick
  rw [ite_eq_right e,dite_eq_left ht]
  exact mem_compl.mp (Classical.choose_spec (Sᶜ.exists_max_image (D.score S u) ht)).1

lemma largest (S : Finset I) (u : I → ℝ) (i : I) (hi : i ∉ S) :
    D.score S u i ≤ D.score S u (D.ask S u) := by
  by_cases e : S = ∅
  · subst S
    obtain ⟨a,_,eq⟩ := D.realizes ∅ u i
    rw [eq,D.start]
    simpa using D.score_nn ∅ u (D.ask ∅ u)
  have ht : Sᶜ.Nonempty := ⟨i,mem_compl.mpr hi⟩
  unfold ask pick
  rw [ite_eq_right e,dite_eq_left ht]
  exact (Classical.choose_spec (Sᶜ.exists_max_image (D.score S u) ht)).2 i (mem_compl.mpr hi)

lemma agree {S : Finset I} {u v : I → ℝ} (eq : fits S u v) :
    D.score S u = D.score S v ∧ D.ask S u = D.ask S v := by
  have e : D.score S u = D.score S v := by
    funext i
    unfold score
    simp_rw [fun a => D.same a eq]
  exact ⟨e,congrArg (D.pick S) e⟩

end Model

def ternary (x : ℝ) := x = -1 ∨ x = 0 ∨ x = 1

def guess (x : ℝ) : ℝ := if x < -(1/2) then -1 else if x ≤ 1/2 then 0 else 1

lemma guess_near (x : ℝ) (h : |x| < 1/2) : guess x = 0 := by
  rw [abs_lt] at h
  rw [guess,ite_eq_right (not_lt.mpr h.1.le),ite_eq_left h.2.le]

lemma guess_far {x y : ℝ} (hy : ternary y) (miss : y ≠ guess x) :
    1/4 ≤ (y-x)^2 := by
  have e : (y-x ≤ -(1/2) ∨ 1/2 ≤ y-x) := by
    unfold guess at miss
    rcases hy with rfl|rfl|rfl <;> split_ifs at miss <;> first | contradiction | left; linarith | right; linarith
  rcases e with h|h <;> nlinarith

end Lovasz.Eight.Pattern
end

end PartEightScores

/- Lovasz.EightRun -/
section PartEightRun

/-! # Recording the choices of a ternary decision tree -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

structure Step (D : Model I) (u s : I → ℝ) (M S : Finset I) (i : I) : Prop where
  fresh : i ∉ S
  asked : i = D.ask S u
  scored : s i = D.score S u i
  error : i ∈ M ↔ i ≠ D.root ∧ u i ≠ guess (D.fit 0 S u i)

inductive Run (D : Model I) (u s : I → ℝ) (M : Finset I) :
    Finset I → Finset I → Prop where
  | nil (S : Finset I) : Run D u s M S S
  | cons {S T : Finset I} {i : I} : Step D u s M S i → Run D u s M (insert i S) T → Run D u s M S T

lemma Run.sub (w : Run D u s M S T) : S ⊆ T := by
  induction w with
  | nil => exact Subset.rfl
  | cons h _ ih => exact (subset_insert ..).trans ih

lemma Run.change {v : I → ℝ} {L : Finset I} (w : Run D u s M S T)
    (agree : ∀ i ∉ S, v i = s i ∧ (i ∈ L ↔ i ∈ M)) : Run D u v L S T := by
  induction w with
  | nil => exact .nil _
  | @cons S T i h tail ih =>
    obtain ⟨e,m⟩ := agree _ h.fresh
    exact .cons ⟨h.fresh,h.asked,e.trans h.scored,m.trans h.error⟩
      (ih fun j hj => agree j fun hj' => hj (mem_insert_of_mem hj'))

theorem recorded (D : Model I) (u : I → ℝ) (S : Finset I) :
    ∃ (s : I → ℝ) (M : Finset I), Run D u s M S univ := by
  by_cases e : S = univ
  · subst S
    exact ⟨0,∅,.nil _⟩
  let i := D.ask S u
  have hi : i ∉ S := D.fresh e u
  obtain ⟨s,M,tail⟩ := recorded D u (insert i S)
  let v := Function.update s i (D.score S u i)
  let L := if i ≠ D.root ∧ u i ≠ guess (D.fit 0 S u i) then insert i M else M.erase i
  refine ⟨v,L,.cons (i := i) ⟨hi,rfl,by simp [v],?_⟩ (tail.change ?_)⟩
  · unfold L
    split <;> rename_i h <;> simp [h]
  · intro j hj
    have ne : j ≠ i := fun e => hj (mem_insert.mpr (Or.inl e))
    unfold L
    split <;> simp [v,ne]
termination_by Sᶜ.card
decreasing_by
  rw [compl_insert,card_erase_of_mem (mem_compl.mpr hi)]
  exact Nat.sub_lt (card_pos.mpr ⟨i,mem_compl.mpr hi⟩) (by decide)

lemma Run.front (w : Run D u s M S T) (ne : S ≠ T) :
    Step D u s M S (D.ask S u) ∧ Run D u s M (insert (D.ask S u) S) T := by
  cases w with
  | nil => contradiction
  | cons h tail => rw [← h.asked]; exact ⟨h,tail⟩

lemma Run.telescope (w : Run D u s M S T) (f : I → ℝ) (g : Finset I → ℝ)
    (step : ∀ S i, Step D u s M S i → f i ≤ g (insert i S) - g S) :
    ∑ i ∈ T \ S, f i ≤ g T - g S := by
  induction w with
  | nil => simp
  | @cons S T i h tail ih =>
    have hi : i ∈ T := tail.sub (mem_insert_self ..)
    have eq : T \ S = insert i (T \ insert i S) := by
      ext j
      by_cases e : j = i <;> simp [e,hi,h.fresh]
    rw [eq,sum_insert (by simp)]
    linarith only [ih,step _ _ h]

lemma Run.total (w : Run D u s M ∅ univ) (f : I → ℝ) (g : Finset I → ℝ)
    (step : ∀ S i, Step D u s M S i → f i ≤ g (insert i S) - g S) :
    ∑ i, f i ≤ g univ - g ∅ := by simpa using w.telescope f g step

end Model

end Lovasz.Eight.Pattern
end

end PartEightRun

/- Lovasz.EightErrors -/
section PartEightErrors

/-! # Mistake count and the per-step increase of each penalized minimum -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

lemma Step.increment (_t : Step D u s M S i) (a : ℕ) :
    (1+(a:ℝ))*(u i-D.fit a S u i)^2 ≤
      D.value a (insert i S) u - D.value a S u := by
  rw [← D.drop a (subset_insert i S)]
  have h := D.control a (D.fit a (insert i S) u - D.fit a S u) i
  rw [Pi.sub_apply,D.fixed a (insert i S) u i (mem_insert_self ..)] at h
  exact h

lemma Step.wrong (t : Step D u s M S i) (tri : ternary (u i)) (m : i ∈ M) :
    1/2 ≤ D.value 0 (insert i S) u - D.value 0 S u := by
  have h := D.low (D.fit 0 (insert i S) u-D.fit 0 S u) i
  rw [Pi.sub_apply,D.fixed 0 (insert i S) u i (mem_insert_self ..)] at h
  rw [← D.drop 0 (subset_insert i S)]
  simp only [cost,Nat.cast_zero,zero_mul,add_zero]
  linarith only [h,guess_far tri (t.error.mp m).2]

lemma Run.mistakes (w : Run D u s M ∅ univ) (tri : ∀ i, ternary (u i)) (low : D.Q u ≤ D.K) :
    (M.card:ℝ) ≤ 2*D.K := by
  have h := w.total (fun i => if i ∈ M then (1/2:ℝ) else 0) (fun S => D.value 0 S u) (by
    intro S i t
    split
    · next e => exact t.wrong (tri _) e
    · rw [← D.drop 0 (subset_insert i S)]
      exact D.cost_nn ..)
  simp [value,D.finish,D.start,cost,size] at h
  linarith

lemma Step.close (t : Step D u s M S i) (m : i ∈ M) (b : s i < 1/2) : u i ≠ 0 := by
  have h := D.dominates S u i D.level_zero
  rw [← t.scored] at h
  simp only [Nat.cast_zero,add_zero,one_mul] at h
  exact (guess_near _ (h.trans_lt b)) ▸ (t.error.mp m).2

lemma Step.bounds (t : Step D u s M S i) (a : ℕ) (ha : a ∈ D.levels)
    (j : I) (hj : j ∉ S) : |D.fit a S u j| ≤ (1+(a:ℝ))*s i := by
  rw [t.scored]
  refine (D.dominates S u j ha).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [t.asked]
  exact D.largest S u j hj

lemma Run.nonneg (w : Run D u s M S T) (hi : i ∈ T) (hj : i ∉ S) : 0 ≤ s i := by
  induction w with
  | nil => exact False.elim (hj hi)
  | @cons S T j t _ ih =>
    by_cases e : i = j
    · rw [e,t.scored]
      exact D.score_nn .. 
    · exact ih hi (by simp [e,hj])

end Model

end Lovasz.Eight.Pattern
end

end PartEightErrors

/- Lovasz.EightPieces -/
section PartEightPieces

/-! # Disjoint restrictions, unsplittability and the first selected mistake -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

def part (u : I → ℝ) (S : Finset I) (i : I) := if i ∈ S then u i else 0

lemma sum_part (u : I → ℝ) (S : Finset I) : size (part u S) = ∑ i ∈ S, (u i)^2 := by
  simp [size,part,ite_pow]

lemma size_diff (u : I → ℝ) (sub : S ⊆ T) :
    size (part u (T \ S)) = size (part u T) - size (part u S) := by
  simp only [sum_part]
  exact eq_sub_of_add_eq (sum_sdiff sub)

def live (u : I → ℝ) (S : Finset I) := ∃ i ∈ S, u i ≠ 0

/-- A grouping into r+1 nonempty restrictions of total quadratic cost q.
Coordinates on which u vanishes can be included in any group. -/
inductive Pieces (D : Model I) (u : I → ℝ) : Finset I → ℕ → ℝ → Prop where
  | one {S : Finset I} : live u S → Pieces D u S 0 (D.Q (part u S))
  | join {S T : Finset I} {n m : ℕ} {x y : ℝ} : Disjoint S T →
      Pieces D u S n x → Pieces D u T m y → Pieces D u (S ∪ T) (n+m+1) (x+y)

def Hard (D : Model I) (u : I → ℝ) :=
  ∀ (r : ℕ) (q : ℝ), Pieces D u univ r q → (r:ℝ) ≤ q - D.Q u

/-- Use the first question in the indicated set of mistakes as the next break. -/
lemma Run.seek (w : Run D u s M S T) {B : Finset I} (ne : B.Nonempty) (sub : B ⊆ T \ S) :
    ∃ U j, Run D u s M S U ∧ j ∈ B ∧ Step D u s M U j ∧
      Run D u s M (insert j U) T ∧ Disjoint B U := by
  induction w with
  | nil =>
    obtain ⟨i,h⟩ := ne
    exact False.elim ((mem_sdiff.mp (sub h)).2 (mem_sdiff.mp (sub h)).1)
  | @cons S T i t rest ih =>
    by_cases e : i ∈ B
    · exact ⟨S,i,.nil _,e,t,rest,disjoint_left.mpr fun _ h => (mem_sdiff.mp (sub h)).2⟩
    · have sub' : B ⊆ T \ insert i S := by
        intro j hj
        have k := mem_sdiff.mp (sub hj)
        exact mem_sdiff.mpr ⟨k.1,fun h => (mem_insert.mp h).elim
          (fun eq => e (eq ▸ hj)) k.2⟩
      obtain ⟨U,j,w,h⟩ := ih sub'
      exact ⟨U,j,.cons t w,h⟩

lemma partition_step {r : ℕ} {q : ℝ} (st : S ⊆ U) (ut : U ⊆ T)
    (h : live u (U \ S)) (parts : Pieces D u (T \ U) r q) :
    Pieces D u (T \ S) (r+1) (D.Q (part u (U \ S)) + q) := by
  have eq : T \ S = (U \ S) ∪ (T \ U) := by
    ext i
    simp only [mem_union,mem_sdiff]
    by_cases hi : i ∈ U
    · simp [hi,ut hi]
    · simp [hi,mt (@st i) hi]
  rw [eq]
  simpa using Pieces.join (disjoint_left.mpr
    (fun _ l r => (mem_sdiff.mp r).2 (mem_sdiff.mp l).1) :
      Disjoint (U \ S) (T \ U)) (.one h) parts

end Model

end Lovasz.Eight.Pattern
end

end PartEightPieces

/- Lovasz.EightCompare -/
section PartEightCompare

/-! # Bounding the cost of a piece by the change in a penalized minimum -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

lemma compare_piece (D : Model I) (a : ℝ) (c : 0 ≤ a) (w d : I → ℝ) :
    a*D.Q w ≤ (a+D.C)*(D.Q d + a*size (w-d)) := by
  have cp := D.cp
  have h := D.nn (d + (-(a/D.C)) • (w-d))
  rw [D.quadratic,show d + (w-d) = w by rw [add_comm,sub_add_cancel]] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ cp
  linarith only [h,mul_le_mul_of_nonneg_left (D.top (w-d))
    (show 0 ≤ a*(a+D.C) by positivity)]

def account (D : Model I) (u : I → ℝ) (a : ℕ) (p : ℝ) (S : Finset I) :=
  (a+D.C) * (D.value a S u + (2*a*(1+a)*p-a)*size (part u S))

def bounded (D : Model I) (u : I → ℝ) (a : ℕ) (p : ℝ) (S : Finset I) :=
  ∀ i ∉ S, |D.fit a S u i| ≤ (1+(a:ℝ))*p

lemma piece_sq (tri : ∀ i, ternary (u i)) {a : ℕ} {p : ℝ} (cap : D.bounded u a p S)
    (T : Finset I) :
    size (part u (T \ S) - (D.fit a T u - D.fit a S u)) ≤
      size (D.fit a T u - D.fit a S u) + (2*(1+(a:ℝ))*p-1)*size (part u (T \ S)) := by
  unfold size
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.sub_apply,part]
  by_cases hi : i ∈ T \ S
  · rw [ite_eq_left hi,D.fixed a T u i (mem_sdiff.mp hi).1]
    obtain ⟨l,r⟩ := abs_le.mp (cap i (mem_sdiff.mp hi).2)
    rcases tri i with h|h|h <;> rw [h] <;> linarith only [l,r]
  · rw [ite_eq_right hi]
    ring_nf
    exact le_rfl

lemma piece_bound (tri : ∀ i, ternary (u i)) {a : ℕ} {p : ℝ} (cap : D.bounded u a p S)
    (sub : S ⊆ T) :
    (a:ℝ)*D.Q (part u (T \ S)) ≤ D.account u a p T - D.account u a p S := by
  let d := D.fit a T u - D.fit a S u
  have e : D.Q d + a*size d = D.value a T u - D.value a S u := D.drop a sub u
  have h := piece_sq tri cap T
  refine (compare_piece D a (Nat.cast_nonneg _) _ d).trans ?_
  unfold account
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (Nat.cast_nonneg _) D.cp.le)
  rw [add_sub_add_comm,← mul_sub,← size_diff _ sub,← e]
  change size (part u (T \ S) - d) ≤ size d + _ at h
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) a)]

end Model

end Lovasz.Eight.Pattern
end

end PartEightCompare

/- Lovasz.Variation -/
section PartVariation

/-! # The spatial Cauchy-Schwarz estimate for the smoothed test -/


noncomputable section
open Finset

namespace Lovasz
variable {V : Type*} [Fintype V]

/-- The two sums on the right can be estimated separately for exceptional
edges and ordinary edges. Symmetry and stochasticity are not required here. -/
theorem weighted_variation (w : V → V → ℝ) (nn : ∀ x y, 0 ≤ w x y)
    (f g v : V → ℝ) (binary : ∀ x, f x = 0 ∨ f x = 1) :
    (∑ x, ∑ y, w x y * |v x| * |smooth (g x) - smooth (g y)|) ^ 2 ≤
    (∑ x, v x ^ 2 * ∑ y, w x y * (g x - g y) ^ 2) *
      (72 * ∑ x, ∑ y, w x y * ((f x - g x) ^ 2 + (g x - g y) ^ 2)) := by
  rw [Finset.mul_sum]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun y _ =>
      mul_nonneg (nn x y) (sq_nonneg _))
  · exact fun x _ => mul_nonneg (by norm_num) (sum_nonneg fun y _ =>
      mul_nonneg (nn x y) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  intro x _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun y _ => mul_nonneg (sq_nonneg _) (mul_nonneg (nn x y) (sq_nonneg _))
  · exact fun y _ => mul_nonneg (by norm_num)
      (mul_nonneg (nn x y) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  intro y _
  let u := f x - g x
  let d := g x - g y
  have gap : |smooth (g x) - smooth (g y)| ^ 2 ≤ (6 * |d| * (|u| + |d|)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (smooth_gap (binary x) _ _) 2
  have quad : (|u| + |d|) ^ 2 ≤ 2 * (u ^ 2 + d ^ 2) := by
    nlinarith [sq_abs u, sq_abs d, sq_nonneg (|u| - |d|)]
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left gap (sq_nonneg _)) ?_
  rw [mul_pow (6 * |d|)]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left quad (sq_nonneg _))
    (sq_nonneg _)) ?_
  simp only [mul_pow, sq_abs, u, d]
  exact le_of_eq (by ring)

namespace Weight
variable (J : Weight V)

/-- Exactly the two input inequalities stated immediately before (SC7). -/
structure CutData (f g : V → ℝ) : Prop where
  binary : ∀ x, f x = 0 ∨ f x = 1
  high : ∑ x, (f x - g x) ^ 2 ≤ 2 * J.energy f
  low : J.energy g ≤ J.energy f

def variation (g v : V → ℝ) :=
  ∑ x, ∑ y, J.w x y * |v x| * |smooth (g x) - smooth (g y)|

def testCost (g v : V → ℝ) := ∑ x, v x ^ 2 * J.star x g

lemma test_nonneg (g v : V → ℝ) : 0 ≤ J.testCost g v :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (J.local_nonneg ..)

lemma star_sum (g : V → ℝ) : ∑ x, J.star x g = 2 * J.energy g := by
  unfold star energy cross
  ring

lemma variation_sq {f g : V → ℝ} (data : J.CutData f g) (v : V → ℝ) :
    J.variation g v ^ 2 ≤ 288 * J.energy f * J.testCost g v := by
  have row (x : V) : (∑ y, J.w x y * ((f x - g x) ^ 2 + (g x - g y) ^ 2)) =
      (f x - g x) ^ 2 + J.star x g := by
    simp only [mul_add, sum_add_distrib, ← Finset.sum_mul, J.stochastic, one_mul]
    rfl
  have h := weighted_variation J.w J.nn f g v data.binary
  simp_rw [row] at h
  rw [sum_add_distrib, J.star_sum] at h
  refine h.trans ?_
  rw [mul_comm (288 * J.energy f)]
  exact mul_le_mul_of_nonneg_left (by linarith only [data.low, data.high]) (J.test_nonneg g v)

theorem total_variation {f g : V → ℝ} (data : J.CutData f g) :
    (∑ x, ∑ y, J.w x y * |smooth (g x) - smooth (g y)|) ≤ 24 * J.energy f := by
  have h := J.variation_sq data (fun _ => 1)
  simp only [variation, abs_one, mul_one, testCost, one_pow, one_mul, J.star_sum] at h
  have lower := J.energy_nonneg f
  have b := mul_le_mul_of_nonneg_left data.low lower
  nlinarith only [h, lower, b, sq_nonneg (J.energy f)]

/-- Replacing the binary cut by its smoothed low part costs O(ε) times
the energy when the actual defect is small in maximum norm. -/
theorem replace_test {f g : V → ℝ} (data : J.CutData f g)
    {ε : ℝ} (he : 0 ≤ ε) {h : V → ℝ} (small : ∀ x, |h x| ≤ ε) :
    |(∑ x, h x * f x) - ∑ x, h x * smooth (g x)| ≤ 6 * ε * J.energy f := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, ε * (3 * (f x - g x) ^ 2) := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (small x) (smooth_close (data.binary x) _) (abs_nonneg _) he
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left data.high he]

end Weight
end Lovasz
end

end PartVariation

/- Lovasz.Smoothing -/
section PartSmoothing

/-!
# Smoothing without a factor depending on walk length

The squared star test (SC3) and a flow for the last iterate control the
pairing with the smoothed cut. No bound on t in terms of d is used.
-/


noncomputable section
open Finset
namespace Lovasz

/-- A finite telescoping majorant for the inverse-square series. -/
lemma inverse_sq_sum (t : ℕ) : ∑ j ∈ range t, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  suffices h : ∑ j ∈ range t, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((t : ℝ) + 1) by
    exact h.trans (sub_le_self _ (by positivity))
  induction t with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- A weighted Cauchy-Schwarz estimate in the time variable. -/
theorem sum_steps (a b : ℕ → ℝ) (t : ℕ) {E ε : ℝ} (hE : 0 ≤ E) (he : 0 ≤ ε)
    (nn : ∀ j, 0 ≤ b j) (step : ∀ j, (a j - a (j+1)) ^ 2 ≤ 288 * E * b j)
    (budget : ∑ j ∈ range t, ((j : ℝ) + 1) ^ 2 * b j ≤ ε ^ 2 * E) :
    |a 0 - a t| ≤ 24 * ε * E := by
  let u := fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2
  let v := fun j : ℕ => 288 * E * (((j : ℝ) + 1) ^ 2 * b j)
  have vn (j : ℕ) : 0 ≤ v j := by
    have := nn j
    unfold v
    positivity
  have calcSq : (∑ j ∈ range t, (a (j+1) - a j)) ^ 2 ≤
      (∑ j ∈ range t, u j) * (∑ j ∈ range t, v j) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => by unfold u; positivity) (fun i _ => vn i)
    intro j _
    rw [sub_sq_comm]
    refine (step j).trans_eq ?_
    unfold u v
    field_simp
  rw [sum_range_sub] at calcSq
  have vs : ∑ j ∈ range t, v j ≤ 288 * E * (ε ^ 2 * E) := by
    unfold v
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left budget (by positivity)
  have bound : (a t - a 0) ^ 2 ≤ 2 * (288 * E * (ε ^ 2 * E)) :=
    calcSq.trans (mul_le_mul (inverse_sq_sum t) vs (sum_nonneg fun i _ => vn i) (by norm_num))
  rw [abs_le]
  constructor <;> nlinarith only [bound, show 0 ≤ 24 * ε * E by positivity]

namespace Weight
variable {V : Type*} [Fintype V] (J : Weight V)

def step (v : V → ℝ) (x : V) := ∑ y, J.w x y * v y

def walk (h : V → ℝ) : ℕ → V → ℝ
  | 0 => h
  | t+1 => J.step (walk h t)

def pairing (v q : V → ℝ) : ℝ := ∑ x, v x * q x

theorem step_pairing (v q : V → ℝ) :
    pairing v q - pairing (J.step v) q = ∑ x, ∑ y, J.w x y * v x * (q x - q y) := by
  have flip : pairing (J.step v) q = ∑ x, ∑ y, J.w x y * v x * q y := by
    unfold pairing step
    simp only [Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [J.symm y x]
  rw [flip]
  unfold pairing
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, J.stochastic, one_mul]

theorem step_sq {f g : V → ℝ} (data : J.CutData f g) (v : V → ℝ) :
    (pairing v (smooth ∘ g) - pairing (J.step v) (smooth ∘ g)) ^ 2 ≤
      288 * J.energy f * J.testCost g v := by
  rw [J.step_pairing, ← sq_abs]
  refine le_trans ?_ (J.variation_sq data v)
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  simp only [abs_mul, abs_of_nonneg (J.nn x y), Function.comp_apply, le_refl]

def timeCost (h g : V → ℝ) (t : ℕ) :=
  ∑ j ∈ range t, ((j : ℝ) + 1) ^ 2 * J.testCost g (J.walk h j)

/-- The part of the smoothing error accumulated in transit. -/
theorem walk_error {f g : V → ℝ} (data : J.CutData f g) (h : V → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (t : ℕ) (budget : J.timeCost h g t ≤ ε ^ 2 * J.energy f) :
    |pairing h (smooth ∘ g) - pairing (J.walk h t) (smooth ∘ g)| ≤ 24 * ε * J.energy f :=
  sum_steps (fun j => pairing (J.walk h j) (smooth ∘ g))
    (fun j => J.testCost g (J.walk h j)) t (J.energy_nonneg f) he
    (fun _ => J.test_nonneg _ _) (fun j => J.step_sq data (J.walk h j)) budget

/-- An oriented flow written as an array on ordered pairs. One may put
zero in the direction opposite the chosen orientation of each edge. -/
def Routed (h : V → ℝ) (ε : ℝ) : Prop :=
  ∃ l : V → V → ℝ, (∀ x y, |l x y| ≤ ε * J.w x y) ∧
    ∀ x, h x = ∑ y, (l x y - l y x)

theorem routed_bound {f g : V → ℝ} (data : J.CutData f g) {h : V → ℝ}
    {ε : ℝ} (he : 0 ≤ ε) (routed : J.Routed h ε) :
    |pairing h (smooth ∘ g)| ≤ 24 * ε * J.energy f := by
  obtain ⟨l, cap, dh⟩ := routed
  have byParts : pairing h (smooth ∘ g) =
      ∑ x, ∑ y, l x y * (smooth (g x) - smooth (g y)) := by
    unfold pairing
    simp only [dh, Function.comp_apply, Finset.sum_mul, mul_sub, sub_mul, sum_sub_distrib]
    congr 1
    rw [sum_comm]
  rw [byParts]
  calc
    _ ≤ ε * (∑ x, ∑ y, J.w x y * |smooth (g x) - smooth (g y)|) := by
      simp only [Finset.mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (cap x y) (abs_nonneg _)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (J.total_variation data) he]

/-- Uniform-in-t conclusion of the two walk tests (items 1 and 2). -/
theorem smoothing {f g : V → ℝ} (data : J.CutData f g) (h : V → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (t : ℕ) (budget : J.timeCost h g t ≤ ε ^ 2 * J.energy f)
    (routed : J.Routed (J.walk h t) ε) :
    |pairing h (smooth ∘ g)| ≤ 48 * ε * J.energy f := by
  have a := abs_le.mp (J.walk_error data h he t budget)
  have b := abs_le.mp (J.routed_bound data he routed)
  rw [abs_le]
  constructor <;> linarith only [a.1, a.2, b.1, b.2]

end Weight
end Lovasz
end

end PartSmoothing

/- Lovasz.EightBudget -/
section PartEightBudget

/-! # Total score budget along one branch, eighth draft, lines 1785–1794 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

lemma Step.payment (t : Step D u s M S i) :
    s i ^ 2 - 2*u i^2 ≤
      (∑ a ∈ D.levels, 2*D.value a (insert i S) u/(1+(a:ℝ))^3) -
      ∑ a ∈ D.levels, 2*D.value a S u/(1+(a:ℝ))^3 := by
  obtain ⟨a,ha,e⟩ := D.realizes S u i
  rw [← sum_sub_distrib]
  have nn (b : ℕ) (_ : b ∈ D.levels) :
      0 ≤ 2*D.value b (insert i S) u/(1+(b:ℝ))^3 - 2*D.value b S u/(1+(b:ℝ))^3 := by
    rw [← sub_div,← mul_sub,← D.drop b (subset_insert i S)]
    exact div_nonneg (mul_nonneg (by norm_num) (D.cost_nn ..)) (by positivity)
  refine le_trans ?_ (single_le_sum nn ha)
  rw [t.scored,e,div_pow,sq_abs,← sub_div,← mul_sub]
  let v := D.fit a S u i
  have base : v^2 ≤ 2*(u i-v)^2 + 2*u i^2 := by nlinarith [sq_nonneg (2*u i-v)]
  have unit : 1 ≤ (1+(a:ℝ))^2 := one_le_pow₀ (by simp)
  have b : v^2/(1+(a:ℝ))^2 - 2*u i^2 ≤ 2*(u i-v)^2/(1+(a:ℝ))^2 := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith only [base,mul_le_mul_of_nonneg_left unit (sq_nonneg (u i))]
  refine b.trans ?_
  field_simp
  unfold v
  linarith only [t.increment a]

lemma size_le (lo : D.Q u ≤ D.K) : size u ≤ D.K/D.δ := by
  rw [le_div_iff₀ D.pos,mul_comm]
  exact (D.bot u).trans lo

lemma Run.scores (w : Run D u s M ∅ univ) (lo : D.Q u ≤ D.K) :
    D.δ * size s ≤ 6 * D.K := by
  have up : D.K ≤ D.K/D.δ := by
    rw [le_div_iff₀ D.pos]
    exact mul_le_of_le_one_right D.kp.le D.small
  have total := w.total (fun i => s i ^ 2 - 2*u i^2)
    (fun S => ∑ a ∈ D.levels, 2*D.value a S u/(1+(a:ℝ))^3)
    (fun _ _ step => step.payment)
  simp only [sum_sub_distrib,← Finset.mul_sum,value,D.start,D.finish,D.zero,mul_zero,
    zero_div,sum_const_zero,sub_zero] at total
  have bound : (∑ a ∈ D.levels, 2*D.cost a u/(1+(a:ℝ))^3) ≤
      (2*(D.K/D.δ)) * ∑ a ∈ D.levels, 1/((a:ℝ)+1)^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a _
    have e : D.cost a u ≤ (1+(a:ℝ))*(D.K/D.δ) := by
      unfold cost
      linarith only [lo,up,mul_le_mul_of_nonneg_left (size_le lo) (Nat.cast_nonneg (α := ℝ) a)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq ?_
    rw [add_comm (a:ℝ) 1]
    field_simp
  have cap := bound.trans (mul_le_mul_of_nonneg_left (Lovasz.inverse_sq_sum _) (by
    have := D.kp; have := D.pos; positivity))
  have pre : size s ≤ 6*(D.K/D.δ) := by
    change size s - 2 * size u ≤ _ at total
    linarith only [total,cap,size_le lo]
  rw [mul_comm,← le_div_iff₀ D.pos,mul_div_assoc]
  exact pre

end Model

end Lovasz.Eight.Pattern
end

end PartEightBudget

/- Lovasz.EightGroups -/
section PartEightGroups

/-! # Break a path at every chosen mistake and telescope the charges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

lemma group_path {S : Finset I} {i : I} (tri : ∀ i, ternary (u i)) {a : ℕ} {p : ℝ}
    (ha : a ∈ D.levels) (small : p < 1/2)
    (step : Step D u s M S i) (tail : Run D u s M (insert i S) T)
    (nz : u i ≠ 0) (cap : D.bounded u a p S)
    (B : Finset I) (sub : B ⊆ T \ insert i S) (mist : B ⊆ M) (low : ∀ j ∈ B, s j ≤ p) :
    ∃ q, Pieces D u (T \ S) B.card q ∧
      (a:ℝ)*q ≤ D.account u a p T - D.account u a p S := by
  rcases B.eq_empty_or_nonempty with e|ne
  · subst B
    have live' : live u (T \ S) :=
      ⟨i,mem_sdiff.mpr ⟨tail.sub (mem_insert_self ..),step.fresh⟩,nz⟩
    exact ⟨_,.one live',piece_bound tri cap ((subset_insert ..).trans tail.sub)⟩
  obtain ⟨U,j,left,hj,t,right,dis⟩ := tail.seek ne sub
  have first := (subset_insert i S).trans left.sub
  have second := (subset_insert j U).trans right.sub
  have live' : live u (U \ S) :=
    ⟨i,mem_sdiff.mpr ⟨left.sub (mem_insert_self ..),step.fresh⟩,nz⟩
  have now : D.bounded u a p U := fun k hk =>
    (t.bounds a ha k hk).trans (mul_le_mul_of_nonneg_left (low j hj) (by positivity))
  have sub' : B.erase j ⊆ T \ insert j U := by
    intro k hk
    obtain ⟨diff,hk'⟩ := mem_erase.mp hk
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (sub hk')).1,fun h =>
      (mem_insert.mp h).elim diff (disjoint_left.mp dis hk')⟩
  obtain ⟨q,parts,bound⟩ := group_path tri ha small t right
    (t.close (mist hj) ((low j hj).trans_lt small)) now (B.erase j) sub'
    ((erase_subset ..).trans mist) (fun k hk => low k (mem_of_mem_erase hk))
  have piece := partition_step first second live' parts
  rw [card_erase_add_one hj] at piece
  exact ⟨_,piece,by linarith only [piece_bound tri cap first,bound]⟩
termination_by B.card
decreasing_by exact card_erase_lt_of_mem hj

lemma Run.pieces (w : Run D u s M ∅ univ) (tri : ∀ i, ternary (u i))
    (root : u D.root ≠ 0) {a : ℕ} {p : ℝ} (ha : a ∈ D.levels)
    (pn : 0 ≤ p) (small : p < 1/2) {B : Finset I} (mist : B ⊆ M) (low : ∀ j ∈ B, s j ≤ p) :
    ∃ q, Pieces D u univ B.card q ∧
      (a:ℝ)*q ≤ (a+D.C)*(D.Q u + 2*a*(1+a)*p*size u) := by
  have : Nonempty I := ⟨D.root⟩
  obtain ⟨t,tail⟩ := w.front (Ne.symm (Finset.univ_nonempty.ne_empty))
  have e : D.ask ∅ u = D.root := by simp [ask,pick]
  rw [e] at t tail
  have sub : B ⊆ univ \ insert D.root ∅ := by
    have out : D.root ∉ M := fun h => (t.error.mp h).1 rfl
    intro j hj
    have ne : j ≠ D.root := fun eq => out (eq ▸ mist hj)
    simp [ne]
  have cap : D.bounded u a p ∅ := by
    intro i _
    rw [D.start,Pi.zero_apply,abs_zero]
    positivity
  obtain ⟨q,parts,h⟩ := group_path tri ha small t tail root cap B sub mist low
  rw [sdiff_empty] at parts
  refine ⟨q,parts,h.trans_eq ?_⟩
  simp only [account,value,D.start,D.finish,D.zero,sum_part,sum_empty]
  unfold cost size
  ring

end Model

end Lovasz.Eight.Pattern
end

end PartEightGroups

/- Lovasz.EightRank -/
section PartEightRank

/-! # An explicit cubic lower bound for a mistake score -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable (D : Model I)

def γ := D.δ / (256*D.C^2)

lemma gamma_pos : 0 < D.γ := by
  have := D.cp
  have := D.pos
  unfold γ
  positivity

lemma gamma_le : D.γ ≤ 1/256 := by
  have cp := D.cp
  unfold γ
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [D.small,one_le_pow₀ D.big (n := 2)]

lemma scale_choice {r : ℕ} (pos : 0 < r) (le : (r:ℝ) ≤ 2*D.K) :
    ∃ a ∈ D.levels, D.C ≤ (a:ℝ) ∧ 2*D.C*D.K ≤ (a:ℝ)*r ∧
        (a:ℝ)*r ≤ 4*D.C*D.K := by
  have k := D.kp
  have c := D.cp
  have r1 : 1 ≤ (r:ℝ) := by exact_mod_cast pos
  have rp : 0 < (r:ℝ) := by positivity
  let t := 2*D.C*D.K/r
  let a := ⌈t⌉₊
  have ct : D.C ≤ t := by
    unfold t
    rw [le_div_iff₀ rp]
    linarith only [mul_le_mul_of_nonneg_left le c.le]
  have lt : t ≤ 2*D.C*D.K := div_le_self (by positivity) r1
  have upper : (a:ℝ) ≤ 2*t := by
    linarith only [Nat.ceil_lt_add_one (by linarith : 0 ≤ t),ct,D.big]
  refine ⟨a,mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_mono lt)),ct.trans (Nat.le_ceil t),
    (div_le_iff₀ rp).mp (Nat.le_ceil t),?_⟩
  have e : t*r = 2*D.C*D.K := div_mul_cancel₀ _ rp.ne'
  linarith only [mul_le_mul_of_nonneg_right upper rp.le,e]

lemma cubic {r a p q cost mass : ℝ}
    (rp : 0 < r) (ca : D.C ≤ a) (low : 2*D.C*D.K ≤ a*r) (up : a*r ≤ 4*D.C*D.K)
    (pn : 0 ≤ p) (le : cost ≤ D.K) (sz : D.δ * mass ≤ D.K)
    (hard : r ≤ q-cost)
    (budget : a*q ≤ (a+D.C)*(cost+2*a*(1+a)*p*mass)) :
    D.γ * (r/D.K)^3 ≤ p := by
  have cp := D.cp
  have dp := D.pos
  have kp := D.kp
  have ap := cp.trans_le ca
  have one := D.big.trans ca
  have main : r/2 ≤ 2*(a+D.C)*(1+a)*p*mass := by
    apply le_of_mul_le_mul_left _ ap
    linarith only [low,mul_le_mul_of_nonneg_left le cp.le,
      mul_le_mul_of_nonneg_left hard ap.le,budget]
  have factor : 2*(a+D.C)*(1+a) ≤ 8*a^2 := by
    nlinarith only [mul_le_mul (show a+D.C ≤ 2*a by linarith)
      (show 1+a ≤ 2*a by linarith) (by positivity) (by positivity)]
  have step : r*D.δ ≤ 16*a^2*p*D.K := by
    linarith only [mul_le_mul_of_nonneg_right main dp.le,
      mul_le_mul_of_nonneg_left sz (show 0 ≤ 2*(a+D.C)*(1+a)*p by positivity),
      mul_le_mul_of_nonneg_right factor (show 0 ≤ p*D.K by positivity)]
  have diam := pow_le_pow_left₀ (mul_nonneg ap.le rp.le) up 2
  unfold γ
  field_simp
  linarith only [mul_le_mul_of_nonneg_right step (sq_nonneg r),
    mul_le_mul_of_nonneg_right diam (show 0 ≤ p*D.K by positivity)]

end Model

end Lovasz.Eight.Pattern
end

end PartEightRank

/- Lovasz.EightProduct -/
section PartEightProduct

/-! # Bounding the product of all mistake scores without sorting the entries -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

structure Accepted (D : Model I) (u : I → ℝ) : Prop where
  tri : ∀ i, ternary (u i)
  root : u D.root ≠ 0
  energy : D.Q u ≤ D.K
  hard : D.Hard u

theorem Run.cubic (w : Run D u s M ∅ univ) (good : D.Accepted u)
    {B : Finset I} (mist : B ⊆ M) (ne : B.Nonempty) {p : ℝ} (le : ∀ i ∈ B, s i ≤ p) :
    D.γ * ((B.card:ℝ)/D.K)^3 ≤ p := by
  obtain ⟨i,hi⟩ := ne
  have pn := (w.nonneg (mem_univ _) (notMem_empty i)).trans (le i hi)
  have count := (Nat.cast_le.mpr (card_le_card mist)).trans (w.mistakes good.tri good.energy)
  have rp : 0 < B.card := card_pos.mpr ⟨_,hi⟩
  by_cases small : p < 1/2
  · obtain ⟨a,ha,ca,low,up⟩ := D.scale_choice rp count
    obtain ⟨q,parts,budget⟩ := w.pieces good.tri good.root ha pn small mist le
    exact D.cubic (by exact_mod_cast rp) ca low up pn good.energy
      ((D.bot _).trans good.energy) (good.hard _ _ parts) budget
  · have r : (B.card:ℝ)/D.K ≤ 2 := (div_le_iff₀ D.kp).mpr count
    have k := D.kp
    have h := mul_le_mul D.gamma_le (pow_le_pow_left₀ (by positivity) r 3)
      (by positivity) (by norm_num)
    linarith only [h,not_lt.mp small]

theorem Run.product (w : Run D u s M ∅ univ) (good : D.Accepted u)
    (B : Finset I) (mist : B ⊆ M) :
    D.γ ^ B.card * ((B.card.factorial:ℝ)/D.K^B.card)^3 ≤ ∏ i ∈ B, s i := by
  rcases B.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨i,hi,le⟩ := B.exists_max_image s ne
  have bound := w.cubic good mist ne le
  have prev := Run.product w good (B.erase i) ((erase_subset ..).trans mist)
  have cp := D.gamma_pos
  have kp := D.kp
  rw [← mul_prod_erase B s hi]
  refine le_trans (le_of_eq ?_) (mul_le_mul bound prev (by positivity)
    (w.nonneg (mem_univ _) (notMem_empty _)))
  rw [← card_erase_add_one hi,Nat.factorial_succ,Nat.cast_mul,pow_succ D.γ,pow_succ D.K]
  ring
termination_by B.card
decreasing_by exact card_erase_lt_of_mem hi

end Model

end Lovasz.Eight.Pattern
end

end PartEightProduct

/- Lovasz.EightMass -/
section PartEightMass

/-! # How mass is divided among the three possible answers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

def alphabet : Finset ℝ := {-1,0,1}

lemma guess_in (v : ℝ) : guess v ∈ alphabet := by
  unfold guess
  split_ifs <;> simp [alphabet]

omit [Fintype I] in
lemma answers (h : ternary (u i)) : u i ∈ alphabet := by simpa [alphabet,ternary] using h

def fee (D : Model I) (s : I → ℝ) (M : Finset I) (i : I) : ℝ :=
  (if i = D.root then 1/2 else 1) *
  (if i ∈ M then D.δ * s i ^ 2 else 1) / (1+2*D.δ*s i^2)

def share (D : Model I) (i : I) (b g v : ℝ) : ℝ :=
  if i = D.root then (if v = 0 then 0 else 1/2)
  else (if v = guess g then 1 else D.δ*b^2)/(1+2*D.δ*b^2)

lemma fee_nn (D : Model I) (s : I → ℝ) (M : Finset I) (i : I) : 0 ≤ D.fee s M i := by
  have := D.pos
  unfold fee
  split_ifs <;> positivity

lemma share_nn (D : Model I) (i : I) (b g v : ℝ) : 0 ≤ D.share i b g v := by
  have := D.pos
  unfold share
  split_ifs <;> positivity

lemma share_sum (D : Model I) (i : I) (b g : ℝ) :
    ∑ v ∈ alphabet, D.share i b g v = 1 := by
  by_cases hi : i = D.root
  · norm_num [share,hi,alphabet]
  have h := D.pos
  have den : 0 < 1+2*D.δ*b^2 := by positivity
  have calcnum : (∑ v ∈ alphabet, if v = guess g then 1 else D.δ*b^2) =
      1+2*D.δ*b^2 := by
    have mem := guess_in g
    rw [← add_sum_erase _ _ mem]
    have eq (v) (hv : v ∈ alphabet.erase (guess g)) :
        (if v = guess g then (1:ℝ) else D.δ*b^2) = D.δ*b^2 :=
      ite_eq_right (mem_erase.mp hv).1
    rw [sum_congr rfl eq,sum_const,card_erase_of_mem mem]
    norm_num [alphabet]
    ring
  simp only [share,ite_eq_right hi,div_eq_mul_inv,← sum_mul,calcnum,mul_inv_cancel₀ den.ne']

lemma Step.fee_le (t : Step D u s M S i) (root : u D.root ≠ 0) :
    D.fee s M i ≤ D.share i (D.score S u i) (D.fit 0 S u i) (u i) := by
  have dp := D.pos
  unfold fee share
  rw [t.scored]
  by_cases e : i = D.root
  · have out : i ∉ M := fun hi => (t.error.mp hi).1 e
    rw [ite_eq_left e,ite_eq_left e,ite_eq_right out,ite_eq_right (by rwa [e]),mul_one]
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg dp.le (sq_nonneg (D.score S u i))]
  · by_cases h : u i = guess (D.fit 0 S u i) <;> simp [t.error,e,h]

end Model

end Lovasz.Eight.Pattern
end

end PartEightMass

/- Lovasz.EightTree -/
section PartEightTree

/-! # The total mass of a family of distinct accepted leaves is at most one -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

theorem tree_sum (D : Model I) (scores : (I → ℝ) → I → ℝ)
    (miss : (I → ℝ) → Finset I) (S : Finset I) (F : Finset (I → ℝ))
    (good : ∀ u ∈ F, D.Accepted u) (paths : ∀ u ∈ F, D.Run u (scores u) (miss u) S univ)
    (agree : ∀ u ∈ F, ∀ v ∈ F, fits S u v) :
    (∑ u ∈ F, ∏ j ∈ Sᶜ, D.fee (scores u) (miss u) j) ≤ 1 := by
  rcases F.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  obtain ⟨v,hv⟩ := ne
  by_cases done : S = univ
  · have eq : F = {v} := by
      ext u
      rw [mem_singleton]
      constructor
      · intro hu
        exact funext (fun j => agree v hv u hu j (by rw [done]; exact mem_univ _))
      · rintro rfl
        exact hv
    simp [eq,done]
  let i := D.ask S v
  have fresh : i ∉ S := D.fresh done _
  have step (u) (hu : u ∈ F) :
      D.Step u (scores u) (miss u) S i ∧ D.Run u (scores u) (miss u) (insert i S) univ := by
    unfold i
    rw [(D.agree (agree v hv u hu)).2]
    exact (paths u hu).front done
  let share := D.share i (D.score S v i) (D.fit 0 S v i)
  have pay (u) (hu : u ∈ F) : D.fee (scores u) (miss u) i ≤ share (u i) := by
    unfold share
    rw [(D.agree (agree v hv u hu)).1,D.same 0 (agree v hv u hu)]
    exact (step u hu).1.fee_le (good u hu).root
  have sub (u) (hu : u ∈ F) : u i ∈ alphabet := answers ((good u hu).tri i)
  rw [← sum_fiberwise_of_maps_to (g := fun u => u i) (s := F) (t := alphabet)
    (fun _ h => sub _ h) (fun u => ∏ j ∈ Sᶜ, D.fee (scores u) (miss u) j)]
  refine le_trans ?_ (D.share_sum i (D.score S v i) (D.fit 0 S v i)).le
  apply sum_le_sum
  intro b _
  let L := F.filter fun u => u i = b
  have parent {u} (hu : u ∈ L) : u ∈ F := (mem_filter.mp hu).1
  have child {u} (hu : u ∈ L) : u i = b := (mem_filter.mp hu).2
  have common : ∀ u ∈ L, ∀ w ∈ L, fits (insert i S) u w := by
    intro u hu w hw j hj
    rcases mem_insert.mp hj with e|h
    · subst j
      exact (child hw).trans (child hu).symm
    · exact agree u (parent hu) w (parent hw) j h
  have recurse := tree_sum D scores miss (insert i S) L (fun u hu => good u (parent hu))
    (fun u hu => (step u (parent hu)).2) common
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left recurse
    (D.share_nn i (D.score S v i) (D.fit 0 S v i) b)).trans_eq (mul_one _))
  rw [Finset.mul_sum,compl_insert]
  apply sum_le_sum
  intro u hu
  rw [← mul_prod_erase Sᶜ _ (mem_compl.mpr fresh)]
  exact mul_le_mul_of_nonneg_right ((pay u (parent hu)).trans_eq
    (congrArg share (child hu))) (prod_nonneg fun _ _ => D.fee_nn ..)
termination_by Sᶜ.card
decreasing_by
  rw [compl_insert,card_erase_of_mem (mem_compl.mpr fresh)]
  exact Nat.sub_lt (card_pos.mpr ⟨_,mem_compl.mpr fresh⟩) (by decide)

end Model

end Lovasz.Eight.Pattern
end

end PartEightTree

/- Lovasz.EightLeaf -/
section PartEightLeaf

/-! # Product of the denominators and numerator of the mass along a branch -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

def base (D : Model I) := D.δ * D.γ^2

lemma base_pos (D : Model I) : 0 < D.base :=
  mul_pos D.pos (sq_pos_of_pos D.gamma_pos)

lemma base_le (D : Model I) : D.base ≤ 1 := by
  have le : D.γ ≤ 1 := by linarith only [D.gamma_le]
  exact (mul_le_of_le_one_left (sq_nonneg _) D.small).trans (pow_le_one₀ D.gamma_pos.le le)

lemma branch_mass (D : Model I) (s : I → ℝ) (M : Finset I) :
    (∏ i, D.fee s M i) = (1/2 * (D.δ ^ M.card * (∏ i ∈ M, s i)^2)) /
      ∏ i, (1+2*D.δ*s i^2) := by
  unfold fee
  rw [prod_div_distrib,prod_mul_distrib]
  have root : (∏ i, if i = D.root then (1/2:ℝ) else 1) = 1/2 := by simp
  have num : (∏ i, if i ∈ M then D.δ*s i^2 else 1) = D.δ ^ M.card * (∏ i ∈ M, s i)^2 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_mul_distrib,prod_const,Finset.prod_pow]
  rw [root,num]

lemma Run.denominator (w : D.Run u s M ∅ univ) (lo : D.Q u ≤ D.K) :
    (∏ i, (1+2*D.δ*s i^2)) ≤ exp (12*D.K) := by
  have dp := D.pos
  calc
    _ ≤ ∏ i, exp (2*D.δ*s i^2) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_sum,← Finset.mul_sum,Real.exp_le_exp]
      have e := w.scores lo
      unfold size at e
      linarith only [e]

lemma factorial_bound {K : ℝ} (kp : 0 < K) (n : ℕ) :
    exp (-K) ≤ (n.factorial:ℝ)/K^n := by
  have fn : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul,mul_comm]
  exact (div_le_iff₀ fn).mp (Real.pow_div_factorial_le_exp K kp.le n)

lemma Run.numerator (w : D.Run u s M ∅ univ) (good : D.Accepted u) :
    exp ((2*D.K)*log D.base) * exp (-6*D.K) ≤ D.δ ^ M.card * (∏ i ∈ M, s i)^2 := by
  have dp := D.pos
  have gp := D.gamma_pos
  have kp := D.kp
  have h : exp ((2*D.K)*log D.base) ≤ D.base ^ M.card := by
    have le := mul_le_mul_of_nonpos_right (w.mistakes good.tri good.energy)
      (Real.log_nonpos D.base_pos.le D.base_le)
    simpa only [Real.exp_nat_mul,Real.exp_log D.base_pos] using Real.exp_le_exp.mpr le
  have pos : 0 ≤ D.γ ^ M.card * exp (-D.K)^3 := by positivity
  have b := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le
    (factorial_bound D.kp M.card) 3) (pow_nonneg gp.le M.card)).trans
    (w.product good M Subset.rfl)
  have eq : exp (-6*D.K) = (exp (-D.K)^3)^2 := by
    rw [← pow_mul,← Real.exp_nat_mul]
    norm_num
  rw [eq]
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos b 2)
    (pow_nonneg dp.le M.card))
  rw [base,mul_pow,← pow_mul,show 2*M.card=M.card*2 from Nat.mul_comm ..,pow_mul]
  ring

end Model

end Lovasz.Eight.Pattern
end

end PartEightLeaf

/- Lovasz.EightCount -/
section PartEightCount

/-! # Dimension-free count of unsplittable ternary patterns -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

def rate (D : Model I) := 18 - 2*log D.base

theorem Run.leaf (w : D.Run u s M ∅ univ) (good : D.Accepted u) :
    1 / (2*exp (D.rate*D.K)) ≤ ∏ i, D.fee s M i := by
  rw [branch_mass]
  have dp := D.pos
  have den : 0 < ∏ i, (1+2*D.δ*s i^2) := by
    exact prod_pos fun i _ => by positivity
  have lower := w.numerator good
  calc
    _ = (1/2 * (exp ((2*D.K)*log D.base) * exp (-6*D.K))) / exp (12*D.K) := by
      rw [← Real.exp_add, mul_div_assoc,← Real.exp_sub, ← div_div,div_eq_mul_inv (1/2:ℝ),
        ← Real.exp_neg]
      unfold rate
      ring_nf
    _ ≤ _ := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left lower (by norm_num : (0:ℝ) ≤ 1/2)) (exp_pos _).le).trans
      (div_le_div_of_nonneg_left (by positivity) den (w.denominator good.energy))

theorem count (D : Model I) (F : Finset (I → ℝ)) (good : ∀ u ∈ F, D.Accepted u) :
    (F.card:ℝ) ≤ 2*exp (D.rate*D.K) := by
  choose scores miss walk using fun u => D.recorded u ∅
  have upper := D.tree_sum scores miss ∅ F good (fun u _ => walk u)
    (fun _ _ _ _ i hi => False.elim (notMem_empty i hi))
  simp only [compl_empty] at upper
  have avg : (∑ _u ∈ F, 1 / (2*exp (D.rate*D.K))) ≤ 1 :=
    (sum_le_sum (s := F) (fun u hu => (walk u).leaf (good u hu))).trans upper
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_one_div,div_le_iff₀ (by positivity),one_mul] at avg
  exact avg

end Model

end Lovasz.Eight.Pattern
end

end PartEightCount

/- Lovasz.EightPower -/
section PartEightPower

/-! # The polynomial counting theorem from lines 1754–1827 with explicit constants -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable (D : Model I)

lemma rate_formula : D.rate = 18+4*log 256+8*log D.C-6*log D.δ := by
  have dp := D.pos
  have cp := D.cp
  have gp := D.gamma_pos
  unfold rate base
  rw [Real.log_mul dp.ne' (by positivity),Real.log_pow,γ,
    Real.log_div dp.ne' (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  norm_num
  ring

def exponent (C A : ℝ) := 19+4*log 256+8*log C+6*A

theorem polynomial (F : Finset (I → ℝ)) (good : ∀ u ∈ F, D.Accepted u)
    {Λ A : ℝ} (pos : 0 < Λ) (large : 1 ≤ log Λ) (floor : Λ^(-A) ≤ D.δ) :
    (F.card:ℝ) ≤ Λ^(exponent D.C A * D.K) := by
  refine (D.count F good).trans ?_
  have low := Real.log_le_log (by positivity) floor
  rw [Real.log_rpow pos] at low
  have logC := Real.log_nonneg D.big
  have log256 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 256)
  have log2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have coef : D.rate+1 ≤ log Λ*exponent D.C A := by
    rw [rate_formula]
    unfold exponent
    linarith only [low,mul_le_mul_of_nonneg_right large
      (show 0 ≤ 19+4*log 256+8*log D.C by positivity)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (exp_pos _).ne',Real.log_exp,Real.log_rpow pos]
  linarith only [D.two,log2,mul_le_mul_of_nonneg_right coef D.kp.le]

end Model

end Lovasz.Eight.Pattern
end

end PartEightPower

/- Lovasz.EightSplit -/
section PartEightSplit

/-! # Testing unsplittable patterns suffices for arbitrary ternary input, lines 1831–1840 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

def support (u : I → ℝ) := univ.filter fun i => u i ≠ 0

variable {m n : ℕ} {q r : ℝ}

lemma Pieces.nonzero (p : D.Pieces u S n q) : live u S := by
  induction p with
  | one h => exact h
  | join _ _ _ ih _ =>
    obtain ⟨i,hi,nz⟩ := ih
    exact ⟨i,mem_union_left _ hi,nz⟩

lemma smaller (dis : Disjoint S T) (nz : live u T) : (support (part u S)).card < (support u).card := by
  obtain ⟨j,hj,jne⟩ := nz
  apply card_lt_card
  constructor
  · intro i hi
    by_cases e : u i = 0
    · simp [support,part,e] at hi
    · simp [support,e]
  · intro sub
    have bad := sub (show j ∈ support u by simp [support,jne])
    have no : j ∉ S := fun h => disjoint_left.mp dis h hj
    simp [support,part,no] at bad

def tested (f : I → ℝ → ℝ) (u : I → ℝ) := |∑ i, f i (u i)|

lemma subadd (f : I → ℝ → ℝ) (zero : ∀ i, f i 0 = 0) (u : I → ℝ)
    (h : Disjoint S T) :
    tested f (part u (S ∪ T)) ≤ tested f (part u S) + tested f (part u T) := by
  have add (i) : f i (part u (S ∪ T) i) = f i (part u S i) + f i (part u T i) := by
    by_cases e : i ∈ S
    · simp [part,e,disjoint_left.mp h e,zero]
    · simp [part,e,zero]
  unfold tested
  simp_rw [add]
  rw [sum_add_distrib]
  exact abs_add_le .. 

lemma Pieces.charge (f : I → ℝ → ℝ) (zero : ∀ i, f i 0 = 0) (A : ℝ)
    (p : D.Pieces u S n q)
    (each : ∀ T ⊆ S, live u T → tested f (part u T) ≤ A*(D.Q (part u T)-1)) :
    tested f (part u S) ≤ A*(q-((n:ℝ)+1)) := by
  induction p with
  | one h => simpa using each _ Subset.rfl h
  | @join S T m n x y dis left right a b =>
    have l := a fun U sub => each U (sub.trans subset_union_left)
    have r := b fun U sub => each U (sub.trans subset_union_right)
    push_cast
    exact (subadd f zero u dis).trans ((add_le_add l r).trans_eq (by ring))

lemma Pieces.break_cost (f : I → ℝ → ℝ) (zero : ∀ i, f i 0 = 0) (A : ℝ)
    (p : D.Pieces u S n q) (cheap : q - D.Q (part u S) < n)
    (step : ∀ U, (support (part u U)).card < (support u).card → live u U →
      tested f (part u U) ≤ A*(D.Q (part u U)-1)) :
    tested f (part u S) ≤ A*(q-((n:ℝ)+1)) := by
  cases p with
  | one h => simp at cheap
  | @join S T m n x y dis left right =>
    have l := left.charge f zero A (fun U sub => step U
      (smaller (dis.mono_left sub) right.nonzero))
    have r := right.charge f zero A (fun U sub => step U
      (smaller (dis.symm.mono_left sub) left.nonzero))
    push_cast
    exact (subadd f zero u dis).trans ((add_le_add l r).trans_eq (by ring))

lemma part_all (u : I → ℝ) : part u univ = u := by funext i; simp [part]

theorem split_test (D : Model I) (f : I → ℝ → ℝ) (zero : ∀ i, f i 0 = 0)
    (A : ℝ) (nn : 0 ≤ A)
    (test : ∀ u, (∀ i, ternary (u i)) → u ≠ 0 → D.Hard u → tested f u ≤ A*(D.Q u-1))
    (u : I → ℝ) (tri : ∀ i, ternary (u i)) (nz : u ≠ 0) :
    tested f u ≤ A*(D.Q u-1) := by
  by_cases h : D.Hard u
  · exact test u tri nz h
  unfold Hard at h
  push Not at h
  obtain ⟨n,q,p,cheap⟩ := h
  have all := p.break_cost f zero A (by rw [part_all]; exact cheap) (by
    intro S small live
    have ter (i) : ternary (part u S i) := by
      by_cases e : i ∈ S
      · simpa [part,e] using tri i
      · simp [part,e,ternary]
    have ne : part u S ≠ 0 := by
      obtain ⟨i,hi,hne⟩ := live
      intro eq
      exact hne (by simpa [part,hi] using congrFun eq i)
    exact split_test D f zero A nn test (part u S) ter ne)
  rw [part_all] at all
  exact all.trans (mul_le_mul_of_nonneg_left (by linarith) nn)
termination_by (support u).card

end Model

end Lovasz.Eight.Pattern
end

end PartEightSplit

/- Lovasz.NineModel -/
section PartNineModel

/-! # Counting for the new exact graph cost with no lower bound on endpoint degree -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Eight.Pattern Lovasz.Eight.Pattern.Pairs
variable {I V : Type} [Fintype I] [Fintype V]

namespace Cost
variable (P : Pairs I V)

def Control (D : Model I) := Represents P D.Q ∧
  (∀ u i, 2 * u i^2 + P.weight u ≤ D.Q u) ∧ D.C = 33

theorem make_model (g : Smooth P) (i : I) {δ K : ℝ} (dp : 0 < δ)
    (low : ∀ j, δ ≤ P.μ j) (two : 2 ≤ K) :
    ∃ D : Model I, D.root = i ∧ D.δ = δ ∧ D.K = K ∧ Control P D := by
  obtain ⟨Q,form⟩ := minimum P
  have strong (u j) := (bounds P form g u j).1
  have top (u) := (bounds P form g u i).2
  have bot (u) : δ * size u ≤ Q u := by
    linarith only [P.weight_lower low u,strong u i,sq_nonneg (u i)]
  have coord (u j) : 2*u j^2 ≤ Q u := by
    linarith only [strong u j,P.weight_nn u]
  exact ⟨⟨Q,i,33,δ,K,by norm_num,dp,(low i).trans (P.small i),two,coord,bot,top⟩,
    rfl,rfl,rfl,form,strong,rfl⟩

theorem counting (g : Smooth P) (i : I) {Λ A K : ℝ} (lp : 0 < Λ) (large : 1 ≤ log Λ)
    (low : ∀ j, Λ^(-A) ≤ P.μ j) (two : 2 ≤ K) :
    ∃ D : Model I, D.root = i ∧ D.K = K ∧ Control P D ∧
      ∀ F : Finset (I → ℝ), (∀ u ∈ F, D.Accepted u) →
        (F.card:ℝ) ≤ Λ^(Model.exponent 33 A * K) := by
  obtain ⟨D,root,delta,energy,control⟩ := make_model P g i (by positivity) low two
  refine ⟨D,root,energy,control,?_⟩
  intro F good
  rw [← control.2.2,← energy]
  exact D.polynomial F good lp large delta.ge

lemma gradient {D : Model I} (ctrl : Control P D) (F : V → ℝ) :
    D.Q (P.grad F) ≤ P.weight (P.grad F) + 32*(P.τ * P.W.energy F + residual P F) := by
  simpa [cost,bracket,size] using ctrl.1.compare (P.grad F) F

end Cost

end Lovasz.Nine
end

end PartNineModel

/- Lovasz.Middle -/
section PartMiddle

/-! # The minimum-norm distribution in the short-switch proof

The rows v i are the incidence vectors of feasible path middles.
The argument works for any finite family of nonnegative vectors.
-/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Simplified

variable {I V : Type*} [Fintype I] [Fintype V]

def laws (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private lemma compact_laws (I : Type*) [Fintype I] : IsCompact (laws I) := by
  have eq : laws I = Set.Icc 0 1 ∩ {p : I → ℝ | ∑ i, p i = 1} := by
    ext p
    exact ⟨fun h => ⟨⟨h.1,fun i =>
      (single_le_sum (s := univ) (f := p) (fun j _ => h.1 j) (mem_univ i)).trans_eq h.2⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

private lemma point_law (i : I) : (fun j => if i = j then (1:ℝ) else 0) ∈ laws I := by
  refine ⟨fun j => ?_,by simp⟩
  by_cases eq : i = j <;> simp [eq]

def mixture (v : I → V → ℝ) (p : I → ℝ) (x : V) := ∑ i, p i * v i x

private lemma tangent {D a b : ℝ} (dn : 0 ≤ D)
    (opt : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ 2*t*(b-a) + t^2*D) : a ≤ b := by
  by_contra! gt
  have pos : 0 < D+1 := by linarith
  let t := min 1 ((a-b)/(D+1))
  have tp : 0 < t := lt_min zero_lt_one (div_pos (sub_pos.mpr gt) pos)
  have le : t*(D+1) ≤ a-b := (le_div_iff₀ pos).mp (min_le_right _ _)
  have neg : 2*(b-a) + t*D < 0 := by linarith
  have bad := mul_neg_of_pos_of_neg tp neg
  linarith only [bad,opt t tp.le (min_le_left _ _)]

/-- First variation obtained by moving mass to a single option. -/
theorem best_mixture [Nonempty I] (v : I → V → ℝ) :
    ∃ p ∈ laws I, ∀ i, ∑ x, mixture v p x ^ 2 ≤ ∑ x, mixture v p x * v i x := by
  let cost := fun p => ∑ x, mixture v p x ^ 2
  have cont : Continuous cost := by
    unfold cost mixture
    fun_prop
  have ne : (laws I).Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨_,point_law i⟩
  obtain ⟨p,hp,best⟩ := (compact_laws I).exists_isMinOn ne cont.continuousOn
  refine ⟨p,hp,fun i => ?_⟩
  let u := mixture v p
  let D := ∑ x, (v i x - u x)^2
  apply tangent (D := D) (sum_nonneg fun _ _ => sq_nonneg _)
  intro t tn le
  let q := fun j => if i = j then (1:ℝ) else 0
  have hq : q ∈ laws I := point_law i
  let z := (1-t) • p + t • q
  have hz : z ∈ laws I := by
    constructor
    · exact fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr le) (hp.1 j)) (mul_nonneg tn (hq.1 j))
    · simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← Finset.mul_sum,
        hp.2,hq.2]
      ring
  have mix (x : V) : mixture v z x = (1-t) * u x + t * v i x := by
    change ∑ j, z j * v j x = _
    simp [z,q,add_mul,sum_add_distrib,mul_assoc,mul_ite,ite_mul,← Finset.mul_sum,u,mixture]
  have eq : cost z = cost p + 2*t*((∑ x, u x * v i x) - ∑ x, u x ^ 2) + t^2*D := by
    unfold cost D
    simp only [mix,← sum_sub_distrib,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold u
    ring
  have opt : cost p ≤ cost z := best hz
  rw [eq] at opt
  change 0 ≤ 2*t*((∑ x, u x * v i x) - ∑ x, u x ^ 2) + t^2*D
  linarith only [opt]

/-- The hypothesis is the inexpensive-middle claim at lines 583–606.
The conclusion is the distribution used at lines 608–611. -/
theorem middle_distribution [Nonempty I] (v : I → V → ℝ)
    (vn : ∀ i x, 0 ≤ v i x) {B : ℝ} (bn : 0 ≤ B)
    (cheap : ∀ w : V → ℝ, (∀ x, 0 ≤ w x) → (∑ x, w x ^ 2) = 1 →
      ∃ i, ∑ x, w x * v i x ≤ B) :
    ∃ p ∈ laws I, ∑ x, mixture v p x ^ 2 ≤ B ^ 2 := by
  obtain ⟨p,hp,best⟩ := best_mixture v
  let u := mixture v p
  let a := ∑ x, u x ^ 2
  have an : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨p,hp,?_⟩
  change a ≤ B^2
  rcases eq_or_lt_of_le an with z|pos
  · exact z.symm.trans_le (sq_nonneg _)
  let r := Real.sqrt a
  have rp : 0 < r := Real.sqrt_pos.mpr pos
  have sq : r^2 = a := Real.sq_sqrt an
  have un (x : V) : 0 ≤ u x := sum_nonneg fun i _ => mul_nonneg (hp.1 i) (vn i x)
  have norm : ∑ x, (u x / r)^2 = 1 := by
    simp only [div_pow,sq]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ pos.ne'
  obtain ⟨i,hi⟩ := cheap (fun x => u x / r) (fun x => div_nonneg (un x) rp.le) norm
  simp only [div_mul_eq_mul_div] at hi
  simp only [div_eq_mul_inv,← Finset.sum_mul] at hi
  rw [← div_eq_mul_inv] at hi
  have le : a ≤ B * r := (best i).trans ((div_le_iff₀ rp).mp hi)
  have rb : r ≤ B := (mul_le_mul_iff_left₀ rp).mp (by rw [← pow_two,sq]; exact le)
  nlinarith only [sq,rb,bn,rp]

end Lovasz.Simplified
end

end PartMiddle

/- Lovasz.Independent -/
section PartIndependent

/-! # Selecting disjoint options from an independent finite product law -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Simplified

variable {I V : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]

def joint (p : (i : I) → Q i → ℝ) (y : (i : I) → Q i) := ∏ i, p i (y i)

lemma joint_total (p : (i : I) → Q i → ℝ) (hp : ∀ i, p i ∈ laws (Q i)) :
    ∑ y, joint p y = 1 := by
  unfold joint
  rw [← Fintype.prod_sum]
  simp [fun i => (hp i).2]

lemma independent_two (p v : (i : I) → Q i → ℝ) (hp : ∀ i, p i ∈ laws (Q i))
    (i j : I) (ne : i ≠ j) :
    ∑ y, joint p y * (v i (y i) * v j (y j)) =
      (∑ a, p i a * v i a) * (∑ b, p j b * v j b) := by
  let q := fun (k : I) (b : Q k) =>
    p k b * ((if k = i then v k b else 1) * (if k = j then v k b else 1))
  have eval (y : ∀ i, Q i) : joint p y * (v i (y i) * v j (y j)) = ∏ k, q k (y k) := by
    simp only [joint,q,prod_mul_distrib]
    simp
  have rows (k : I) : ∑ b, q k b =
      (if k = i then ∑ b, p k b * v k b else 1) *
      (if k = j then ∑ b, p k b * v k b else 1) := by
    by_cases hi : k = i
    · subst k
      simp [q,ne]
    by_cases hj : k = j
    · subst k
      simp [q,ne.symm]
    simp [q,hi,hj,(hp k).2]
  simp_rw [eval]
  rw [← Fintype.prod_sum]
  simp_rw [rows]
  rw [prod_mul_distrib]
  simp

variable [Fintype V]

def hit (s : Set V) (x : V) : ℝ := if x ∈ s then 1 else 0

omit [Fintype V] in
lemma hit_nn (s : Set V) (x : V) : 0 ≤ hit s x := by unfold hit; split <;> simp

def marginal (p : (i : I) → Q i → ℝ) (s : (i : I) → Q i → Set V) (i : I) (x : V) :=
  ∑ b, p i b * hit (s i b) x

/-- An ordered-pair first moment suffices. Different indices may have
different option sets and different distributions. -/
theorem disjoint_of_means (p : (i : I) → Q i → ℝ) (hp : ∀ i, p i ∈ laws (Q i))
    (s : (i : I) → Q i → Set V) {B : ℝ} (bn : 0 ≤ B)
    (pair : ∀ i j, i ≠ j → ∑ x, marginal p s i x * marginal p s j x ≤ B)
    (few : (Fintype.card I : ℝ)^2 * B < 1) :
    ∃ y : (i : I) → Q i, ∀ i j, i ≠ j → Disjoint (s i (y i)) (s j (y j)) := by
  let cost (i j : I) (y : ∀ i, Q i) := if i = j then 0 else
    ∑ x, hit (s i (y i)) x * hit (s j (y j)) x
  have nonneg (i j : I) (y : ∀ i, Q i) : 0 ≤ cost i j y := by
    unfold cost
    split
    · exact le_rfl
    · exact sum_nonneg fun _ _ => mul_nonneg (hit_nn _ _) (hit_nn _ _)
  have mean (i j : I) : ∑ y, joint p y * cost i j y ≤ B := by
    by_cases eq : i = j
    · simpa [cost,eq] using bn
    simp only [cost,ite_eq_right eq,Finset.mul_sum]
    rw [sum_comm]
    refine le_trans ?_ (pair i j eq)
    exact sum_le_sum fun x _ => (independent_two p (fun k b => hit (s k b) x) hp i j eq).le
  by_contra! none
  have bad (y : ∀ i, Q i) : 1 ≤ ∑ i, ∑ j, cost i j y := by
    obtain ⟨i,j,ne,inter⟩ := none y
    obtain ⟨x,hx,hy⟩ := Set.not_disjoint_iff.mp inter
    refine le_trans ?_ (single_le_sum
      (f := fun a => ∑ b, cost a b y)
      (fun a _ => sum_nonneg fun b _ => nonneg a b y) (mem_univ i))
    refine le_trans ?_ (single_le_sum (f := fun b => cost i b y)
      (fun b _ => nonneg i b y) (mem_univ j))
    simp only [cost,ite_eq_right ne]
    have le := single_le_sum (f := fun z => hit (s i (y i)) z * hit (s j (y j)) z)
      (fun _ _ => mul_nonneg (hit_nn _ _) (hit_nn _ _)) (mem_univ x)
    exact (show (1:ℝ) = hit (s i (y i)) x * hit (s j (y j)) x by simp [hit,hx,hy]).trans_le le
  apply few.not_ge
  calc
    (1:ℝ) = ∑ y, joint p y := (joint_total p hp).symm
    _ ≤ ∑ y, joint p y * ∑ i, ∑ j, cost i j y :=
      sum_le_sum fun y _ => le_mul_of_one_le_right
        (prod_nonneg fun k _ => (hp k).1 (y k)) (bad y)
    _ = ∑ i, ∑ j, ∑ y, joint p y * cost i j y := by
      simp only [Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _i : I, ∑ _j : I, B := sum_le_sum fun i _ => sum_le_sum fun j _ => mean i j
    _ = _ := by simp; ring

end Lovasz.Simplified
end

end PartIndependent

/- Lovasz.LocalLemma -/
section PartLocalLemma

/-! # A finite local lemma in the exponential form of the appendix

P S is the probability of avoiding all members of S. No conditional
probabilities are divided by until positivity has been established.
-/


open Finset Real
open scoped Classical
namespace Lovasz.Selection
variable {B : Type*}

lemma exp_charge {x : ℝ} (xn : 0 ≤ x) (xs : x ≤ 1/2) :
    1 ≤ exp (2*x) * (1-x) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x))
    (show 0 ≤ 1-x by linarith)
  nlinarith only [h,mul_nonneg xn (sub_nonneg.mpr xs)]

/-- Put back the conditions involving the event, one at a time. -/
lemma restore (P : Finset B → ℝ) (q : B → ℝ) (T U : Finset B)
    (sep : Disjoint T U)
    (step : ∀ S : Finset B, S.card < (T ∪ U).card → ∀ b ∉ S,
      P S ≤ exp (2*q b) * P (insert b S)) :
    P T ≤ exp (2 * ∑ b ∈ U, q b) * P (T ∪ U) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert b U notin ih =>
    have bt : b ∉ T := fun h => disjoint_left.mp sep h (mem_insert_self b _)
    have bu : b ∉ T ∪ U := by simp [bt,notin]
    have eq : T ∪ insert b U = insert b (T ∪ U) := by ext; simp
    rw [eq,card_insert_of_notMem bu] at step
    have prev := ih (sep.mono_right (subset_insert _ _))
      (fun S h => step S (Nat.lt_succ_of_lt h))
    have last := step _ (Nat.lt_succ_self _) b bu
    refine prev.trans ((mul_le_mul_of_nonneg_left last (exp_pos _).le).trans_eq ?_)
    rw [eq,sum_insert notin,mul_add,Real.exp_add]
    ring

/-- The shadow inequality bounds the cost of imposing b after discarding
conditions involving any choice used by b. -/
theorem local_lemma (P : Finset B → ℝ) (p q : B → ℝ) (near : B → B → Prop)
    (P0 : P ∅ = 1) (nn : ∀ S, 0 ≤ P S) (pn : ∀ b, 0 ≤ p b)
    (bound : ∀ b, 0 ≤ q b ∧ q b ≤ 1/2)
    (shadow : ∀ b S, b ∉ S → P S - P (insert b S) ≤
      p b * P (S.filter fun c => ¬ near b c))
    (charge : ∀ b (S : Finset B), b ∉ S →
      p b * exp (2 * ∑ c ∈ S.filter (near b), q c) ≤ q b) :
    ∀ S : Finset B, 0 < P S := by
  have step (n : ℕ) : ∀ S : Finset B, S.card = n → ∀ b ∉ S,
      P S ≤ exp (2*q b) * P (insert b S) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S card b out
      let T := S.filter fun c => ¬ near b c
      let U := S.filter (near b)
      have sep : Disjoint T U := disjoint_left.mpr fun _ hx hy =>
        (mem_filter.mp hx).2 (mem_filter.mp hy).2
      have allS : T ∪ U = S := by ext; simp [T,U]; tauto
      have pay := restore P q T U sep (fun W h => ih W.card
        (by rw [allS,card] at h; exact h) W rfl)
      rw [allS] at pay
      have loss : P S - P (insert b S) ≤ q b * P S := by
        refine (shadow b S out).trans ((mul_le_mul_of_nonneg_left pay (pn b)).trans ?_)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (charge b S out) (nn S)
      have e := exp_charge (bound b).1 (bound b).2
      exact (show P S ≤ exp (2*q b)*(1-q b)*P S by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right e (nn S)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith only [loss]) (exp_pos _).le)
  intro S
  induction S using Finset.induction_on with
  | empty => rw [P0]; exact zero_lt_one
  | @insert b S out ih =>
    exact pos_of_mul_pos_right (ih.trans_le (step _ S rfl b out)) (exp_pos _).le

end Lovasz.Selection

end PartLocalLemma

/- Lovasz.Avoidance -/
section PartAvoidance

/-! # Independence and avoidance for finite choices with different option sets -/


noncomputable section
open Finset Lovasz.Simplified
open scoped Classical
namespace Lovasz.Selection

variable {I B : Type*} {Q : I → Type*}

def Depends (S : Finset I) (A : (∀ i, Q i) → Prop) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → (A x ↔ A y)

def mix (S : Finset I) (x y : ∀ i, Q i) : ∀ i, Q i :=
  fun i => if i ∈ S then x i else y i

def exchange (S : Finset I) : Equiv.Perm ((∀ i, Q i) × (∀ i, Q i)) where
  toFun z := (mix S z.1 z.2, mix S z.2 z.1)
  invFun z := (mix S z.1 z.2, mix S z.2 z.1)
  left_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [mix,h]
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [mix,h]

variable [Fintype I] [∀ i, Fintype (Q i)] (p : (i : I) → Q i → ℝ)

def prob (A : (∀ i, Q i) → Prop) := ∑ x, if A x then joint p x else 0

lemma joint_pos (hp : ∀ i, p i ∈ laws (Q i)) (x : ∀ i, Q i) : 0 ≤ joint p x :=
  prod_nonneg fun i _ => (hp i).1 _

omit [∀ i, Fintype (Q i)] in
lemma mix_weight (S : Finset I) (x y : ∀ i, Q i) :
    joint p (mix S x y) * joint p (mix S y x) = joint p x * joint p y := by
  unfold joint
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [mix,h,mul_comm]

lemma factor (hp : ∀ i, p i ∈ laws (Q i)) (S : Finset I)
    (A D : (∀ i, Q i) → Prop) (a : Depends S A)
    (d : ∀ x y, (∀ i, i ∉ S → x i = y i) → (D x ↔ D y)) :
    prob p (fun x => A x ∧ D x) = prob p A * prob p D := by
  let f := fun z : (∀ i, Q i) × (∀ i, Q i) =>
    (if A z.1 ∧ D z.1 then joint p z.1 else 0) * joint p z.2
  have eq (x y : ∀ i, Q i) : f (exchange S (x,y)) =
      (if A x then joint p x else 0) * (if D y then joint p y else 0) := by
    have ax := a (mix S x y) x fun i hi => by simp [mix,hi]
    have dy := d (mix S x y) y fun i hi => by simp [mix,hi]
    by_cases hx : A x <;> by_cases hy : D y <;>
      simp [f,exchange,ax,dy,hx,hy,mix_weight]
  have base : ∑ z, f z = prob p (fun x => A x ∧ D x) := by
    simp only [Fintype.sum_prod_type,f,← Finset.mul_sum,joint_total p hp,mul_one,prob]
    apply sum_congr rfl
    intro x _
    by_cases hx : A x <;> by_cases hd : D x <;> simp [hx,hd]
  rw [← base,← Equiv.sum_comp (exchange S) f,Fintype.sum_prod_type]
  simp only [eq,prob,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]

def clear (bad : B → (∀ i, Q i) → Prop) (S : Finset B) (x : ∀ i, Q i) : Prop :=
  ∀ b ∈ S, ¬ bad b x

lemma avoids_nn (hp : ∀ i, p i ∈ laws (Q i)) (bad : B → (∀ i, Q i) → Prop)
    (S : Finset B) : 0 ≤ prob p (clear bad S) := by
  apply sum_nonneg
  intro x _
  split
  · exact joint_pos p hp x
  · exact le_rfl

lemma shadow (hp : ∀ i, p i ∈ laws (Q i)) (bad : B → (∀ i, Q i) → Prop)
    (uses : B → Finset I) (dep : ∀ b, Depends (uses b) (bad b))
    (b : B) (S : Finset B) :
    prob p (clear bad S) - prob p (clear bad (insert b S)) ≤
      prob p (bad b) * prob p (clear bad (S.filter fun c => ¬ ¬ Disjoint (uses b) (uses c))) := by
  let T := S.filter fun c => ¬ ¬ Disjoint (uses b) (uses c)
  have dis (x y : ∀ i, Q i) (eq : ∀ i, i ∉ uses b → x i = y i) :
      clear bad T x ↔ clear bad T y := by
    unfold clear
    refine forall_congr' fun c => forall_congr' fun hc => not_congr ?_
    have sep := not_not.mp (mem_filter.mp hc).2
    exact dep c x y fun i hi => eq i (fun h => disjoint_left.mp sep h hi)
  change _ ≤ prob p (bad b) * prob p (clear bad T)
  rw [← factor p hp _ _ _ (dep b) dis]
  unfold prob
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  have sub : clear bad S x → clear bad T x :=
    fun h c hc => h c (mem_filter.mp hc).1
  have ins : clear bad (insert b S) x ↔ ¬bad b x ∧ clear bad S x := by simp [clear]
  have nn := joint_pos p hp x
  by_cases s : clear bad S x
  · have t := sub s
    by_cases v : bad b x <;> simp [ins,s,t,v]
  · by_cases v : bad b x <;> by_cases t : clear bad T x <;>
      simp [ins,s,v,t,nn]

end Lovasz.Selection
end

end PartAvoidance

/- Lovasz.Choices -/
section PartChoices

/-! # Excluding forbidden events by a budget at each independent choice -/


noncomputable section
open Finset Real Lovasz.Simplified
open scoped Classical
namespace Lovasz.Selection
variable {B I : Type*} [Fintype B]

lemma incident_sum (q : B → ℝ) (nn : ∀ b, 0 ≤ q b) (uses : B → Finset I)
    {η : ℝ} (budget : ∀ i, (∑ c : B, if i ∈ uses c then q c else 0) ≤ η)
    (b : B) (S : Finset B) :
    (∑ c ∈ S.filter (fun c => ¬ Disjoint (uses b) (uses c)), q c) ≤ η * (uses b).card := by
  let T := S.filter fun c => ¬ Disjoint (uses b) (uses c)
  let w := fun (i : I) c => if i ∈ uses c then q c else 0
  have wn (i c) : 0 ≤ w i c := by unfold w; split <;> simp [nn]
  calc
    _ ≤ ∑ c ∈ T, ∑ i ∈ uses b, w i c := by
      apply sum_le_sum
      intro c hc
      obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hc).2
      exact (show q c = w i c by simp [w,hj]).trans_le (single_le_sum (fun j _ => wn j c) hi)
    _ ≤ ∑ i ∈ uses b, η := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => (sum_le_sum_of_subset_of_nonneg (subset_univ T)
        (fun c _ _ => wn i c)).trans (budget i)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

variable {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)] (p : (i : I) → Q i → ℝ)

/-- A choice of positive product mass avoiding all the events. Event
probabilities are computed from the original product distribution. -/
theorem choices (hp : ∀ i, p i ∈ laws (Q i))
    (bad : B → (∀ i, Q i) → Prop) (uses : B → Finset I)
    (dep : ∀ b, Depends (uses b) (bad b)) (nonempty : ∀ b, (uses b).Nonempty)
    {η : ℝ} (small : η ≤ 1/2)
    (budget : ∀ i, (∑ b : B, if i ∈ uses b then
      prob p (bad b) * exp (2*η*(uses b).card) else 0) ≤ η) :
    ∃ x, 0 < joint p x ∧ ∀ b, ¬ bad b x := by
  let q := fun b => prob p (bad b) * exp (2*η*(uses b).card)
  have pn (b : B) : 0 ≤ prob p (bad b) := by
    apply sum_nonneg
    intro x _
    split
    · exact joint_pos p hp x
    · exact le_rfl
  have qn (b : B) : 0 ≤ q b := mul_nonneg (pn b) (exp_pos _).le
  have qs (b : B) : 0 ≤ q b ∧ q b ≤ 1/2 := by
    obtain ⟨i,hi⟩ := nonempty b
    refine ⟨qn b,le_trans ?_ ((budget i).trans small)⟩
    have h := single_le_sum (s := univ) (f := fun c => if i ∈ uses c then q c else 0)
      (fun c _ => by split <;> simp [qn]) (mem_univ b)
    simp only [ite_eq_left hi] at h
    exact h
  have z : prob p (clear bad ∅) = 1 := by simp [prob,clear,joint_total p hp]
  have pay (b : B) (S : Finset B) (_ : b ∉ S) :
      prob p (bad b) * exp (2 * ∑ c ∈ S.filter (fun c => ¬ Disjoint (uses b) (uses c)), q c)
        ≤ q b := by
    apply mul_le_mul_of_nonneg_left _ (pn b)
    rw [Real.exp_le_exp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (incident_sum q qn uses budget b S) (by norm_num)
  have avoid := local_lemma (fun S => prob p (clear bad S)) (fun b => prob p (bad b)) q
    (fun b c => ¬ Disjoint (uses b) (uses c)) z (avoids_nn p hp bad) pn qs
    (fun b S _ => by simpa using! shadow p hp bad uses dep b S) (fun b S out => by
      refine le_trans (le_of_eq ?_) (pay b S out)
      congr 4
      ext
      simp) univ
  by_contra no
  apply (not_le.mpr avoid)
  apply sum_nonpos
  intro x _
  split
  · next h =>
      exact le_of_not_gt fun hx => no ⟨x,hx,fun b => h b (mem_univ _)⟩
  · exact le_rfl

end Lovasz.Selection
end

end PartChoices

/- Lovasz.Expectation -/
section PartExpectation

/-! # Expectation and resampling on the product of independent choices -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Sample

open Real Lovasz.Simplified Lovasz.Selection
variable {I B : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

def E (p : (i : I) → Q i → ℝ) (f : (∀ i, Q i) → ℝ) := ∑ x, joint p x * f x

variable {f g : (∀ i, Q i) → ℝ}

lemma E_congr (p : (i : I) → Q i → ℝ) (h : ∀ x, f x = g x) : E p f = E p g := by
  rw [funext h]

lemma E_le (hp : ∀ i, p i ∈ laws (Q i)) (h : ∀ x, f x ≤ g x) : E p f ≤ E p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (joint_pos p hp x)

lemma E_nn (hp : ∀ i, p i ∈ laws (Q i)) (h : ∀ x, 0 ≤ f x) : 0 ≤ E p f :=
  sum_nonneg fun x _ => mul_nonneg (joint_pos p hp x) (h x)

lemma E_positive (hp : ∀ i, p i ∈ laws (Q i)) (h : ∀ x, 0 < f x) : 0 < E p f := by
  have pos : 0 < ∑ x, joint p x := (joint_total p hp).symm ▸ zero_lt_one
  have ex : ∃ x, 0 < joint p x := by
    by_contra! no
    exact pos.not_ge (sum_nonpos fun x _ => no x)
  obtain ⟨x,hit⟩ := ex
  exact sum_pos' (fun y _ => mul_nonneg (joint_pos p hp y) (h y).le)
    ⟨x,mem_univ _,mul_pos hit (h x)⟩

lemma E_const (hp : ∀ i, p i ∈ laws (Q i)) (a : ℝ) : E p (fun _ => a) = a := by
  rw [E,← Finset.sum_mul,joint_total p hp,one_mul]

variable (p) (f g) in
lemma E_add : E p (fun x => f x + g x) = E p f + E p g := by
  simp only [E,mul_add,sum_add_distrib]

variable (p) (f g) in
lemma E_sub : E p (fun x => f x - g x) = E p f - E p g := by
  simp only [E,mul_sub,sum_sub_distrib]

variable (p) in
lemma E_mul (c : ℝ) (f : (∀ i, Q i) → ℝ) : E p (fun x => c*f x) = c*E p f := by
  unfold E
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable (p) in
lemma E_sum (S : Finset B) (v : (∀ i, Q i) → B → ℝ) :
    E p (fun x => ∑ b ∈ S, v x b) = ∑ b ∈ S, E p (fun x => v x b) := by
  simp only [E,Finset.mul_sum]
  rw [sum_comm]

def Reads (S : Finset I) (f : (∀ i, Q i) → ℝ) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

def redraw (p : (i : I) → Q i → ℝ) (S : Finset I) (f : (∀ i, Q i) → ℝ)
    (x : ∀ i, Q i) := E p fun y => f (mix S y x)

theorem redraw_E (hp : ∀ i, p i ∈ laws (Q i)) (S : Finset I) (f : (∀ i, Q i) → ℝ) :
    E p (redraw p S f) = E p f := by
  let w := fun z : (∀ i, Q i) × (∀ i, Q i) => joint p z.1 * (joint p z.2 * f z.2)
  have eq (x y : ∀ i, Q i) :
      w (exchange S (x,y)) = joint p x * (joint p y * f (mix S y x)) := by
    change joint p (mix S x y) * (joint p (mix S y x) * f (mix S y x)) = _
    rw [← mul_assoc,mix_weight, mul_assoc]
  have base : ∑ z, w z = E p f := by
    simp only [w,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,joint_total p hp,one_mul,E]
  rw [← base, ← Equiv.sum_comp (exchange S) w,Fintype.sum_prod_type]
  simp only [eq,E,redraw,Finset.mul_sum]

variable (p) in
lemma redraw_reads {S : Finset I} {f : (∀ i, Q i) → ℝ} (h : Reads S f) (k : I) :
    Reads (S.erase k) (redraw p {k} f) := by
  intro x y agree
  refine E_congr _ fun z => h _ _ ?_
  intro i hi
  by_cases ik : i = k
  · subst i; simp [mix]
  · simpa [mix,ik] using agree i (mem_erase.mpr ⟨ik,hi⟩)

end Lovasz.Sample
end

end PartExpectation

/- Lovasz.WeightedExp -/
section PartWeightedExp

/-! # An exponential product estimate for a single choice -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Sample

open Real Lovasz.Simplified Lovasz.Selection
variable {I B : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

section
variable {J : Type*}

lemma exp_line (a z : ℝ) : exp z * (1+a-z) ≤ exp a := by
  have t := mul_le_mul_of_nonneg_left (add_one_le_exp (a-z)) (exp_pos z).le
  rw [← Real.exp_add,show z+(a-z) = a by ring] at t
  linarith only [t]

theorem weighted_exp (S : Finset J) (c y : J → ℝ)
    (nn : ∀ j, 0 ≤ c j) (cap : ∑ j ∈ S, c j ≤ 1) :
    exp (∑ j ∈ S, c j*y j) ≤ 1 + ∑ j ∈ S, c j*(exp (y j)-1) := by
  let z := ∑ j ∈ S, c j * y j
  have each (j : J) : c j * (exp z * (1-z)) + exp z * (c j*y j) ≤ c j * exp (y j) := by
    linarith only [mul_le_mul_of_nonneg_left (exp_line (y j) z) (nn j)]
  have a := sum_le_sum (s := S) fun j _ => each j
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at a
  have b := mul_le_mul_of_nonneg_left (exp_line 0 z) (sub_nonneg.mpr cap)
  rw [exp_zero] at b
  simp only [mul_sub,mul_one,sum_sub_distrib]
  change exp z ≤ _
  change _ + exp z * z ≤ _ at a
  linarith only [a,b]
end

def logMean (p : (i : I) → Q i → ℝ) (f : (∀ i, Q i) → ℝ) :=
  log (E p (fun x => exp (f x)))

lemma logMean_exp (hp : ∀ i, p i ∈ laws (Q i)) (f : (∀ i, Q i) → ℝ) :
    exp (logMean p f) = E p (fun x => exp (f x)) :=
  Real.exp_log (E_positive hp fun _ => exp_pos _)

lemma normalize (hp : ∀ i, p i ∈ laws (Q i)) (f : (∀ i, Q i) → ℝ) :
    E p (fun x => exp (f x - logMean p f)) = 1 := by
  have eq (x) : exp (f x - logMean p f) = (exp (logMean p f))⁻¹ * exp (f x) := by
    rw [exp_sub,div_eq_inv_mul]
  simp only [eq,E_mul,logMean_exp hp]
  exact inv_mul_cancel₀ (E_positive hp (fun x => exp_pos (f x))).ne'

variable [Fintype B]

theorem local_exp (hp : ∀ i, p i ∈ laws (Q i)) (S : Finset B)
    (c : B → ℝ) (f : B → (∀ i, Q i) → ℝ)
    (nn : ∀ b, 0 ≤ c b) (cap : ∑ b ∈ S, c b ≤ 1)
    (off : ∀ b ∉ S, ∀ x, f b x = logMean p (f b)) :
    E p (fun x => exp (∑ b, c b * f b x)) ≤
      exp (∑ b, c b * logMean p (f b)) := by
  let g (x : ∀ i, Q i) b := f b x - logMean p (f b)
  have eq (x) : (∑ b ∈ S, c b*g x b) =
      (∑ b, c b*f b x) - ∑ b, c b*logMean p (f b) := by
    rw [← sum_sub_distrib]
    simp only [g,mul_sub]
    exact sum_subset (subset_univ S) fun b _ no => by rw [off b no x,sub_self]
  have est := E_le hp (fun x => weighted_exp S c (g x) nn cap)
  have top : E p (fun x => 1 + ∑ b ∈ S, c b*(exp (g x b)-1)) = 1 := by
    simp only [E_add,E_sum,E_mul,E_sub,E_const hp,g,normalize hp,sub_self,mul_zero,
      sum_const_zero,add_zero]
  rw [top] at est
  let z := ∑ b, c b*logMean p (f b)
  have factor (x) : exp (∑ b, c b*f b x) = exp z * exp (∑ b ∈ S, c b*g x b) := by
    rw [← exp_add,eq]
    unfold z
    congr 1
    ring
  simp_rw [factor]
  rw [E_mul]
  exact mul_le_of_le_one_right (exp_pos _).le est

end Lovasz.Sample
end

end PartWeightedExp

/- Lovasz.Fractional -/
section PartFractional

/-! # Fractional product inequality for overlapping sets of inputs -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Sample

open Real Lovasz.Simplified Lovasz.Selection
variable {I B : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

def reduce (p : (i : I) → Q i → ℝ) (k : I) (f : (∀ i, Q i) → ℝ) (x : ∀ i, Q i) :=
  logMean p fun y => f (mix {k} y x)

lemma reduce_reads {f : (∀ i, Q i) → ℝ} {S : Finset I} (h : Reads S f) (k : I) :
    Reads (S.erase k) (reduce p k f) := by
  have r := redraw_reads p (f := fun x => exp (f x))
    (S := S) (fun x y e => congrArg exp (h x y e)) k
  exact fun _ _ e => congrArg Real.log (r _ _ e)

lemma reduce_log (hp : ∀ i, p i ∈ laws (Q i)) (k : I) (f : (∀ i, Q i) → ℝ) :
    logMean p (reduce p k f) = logMean p f := by
  have fact (x) : exp (reduce p k f x) = redraw p {k} (fun y => exp (f y)) x :=
    logMean_exp hp _
  simp only [logMean,fact,redraw_E hp]

variable [Fintype B]

theorem eliminate (hp : ∀ i, p i ∈ laws (Q i)) (k : I) (uses : B → Finset I)
    (c : B → ℝ) (f : B → (∀ i, Q i) → ℝ) (dep : ∀ b, Reads (uses b) (f b))
    (nn : ∀ b, 0 ≤ c b) (cap : ∑ b ∈ univ.filter (fun b => k ∈ uses b), c b ≤ 1) :
    E p (fun x => exp (∑ b, c b * f b x)) ≤
      E p (fun x => exp (∑ b, c b * reduce p k (f b) x)) := by
  rw [← redraw_E hp {k} (fun x => exp (∑ b, c b * f b x))]
  refine E_le hp fun x => local_exp hp _ c (fun b y => f b (mix {k} y x)) nn cap ?_
  intro b h y
  have nk : k ∉ uses b := fun a => h (mem_filter.mpr ⟨mem_univ _,a⟩)
  have const (z : ∀ i, Q i) : f b (mix {k} z x) = f b x := by
    apply dep
    intro i hi
    have ik : i ≠ k := fun e => nk (e ▸ hi)
    simp [mix,ik]
  simp only [const,logMean,E_const hp,Real.log_exp]

theorem fractional (hp : ∀ i, p i ∈ laws (Q i)) (uses : B → Finset I)
    (c : B → ℝ) (f : B → (∀ i, Q i) → ℝ) (dep : ∀ b, Reads (uses b) (f b))
    (nn : ∀ b, 0 ≤ c b)
    (cap : ∀ k, ∑ b ∈ univ.filter (fun b => k ∈ uses b), c b ≤ 1) :
    E p (fun x => exp (∑ b, c b * f b x)) ≤ exp (∑ b, c b * logMean p (f b)) := by
  have go (S : Finset I) (sub : ∀ b, uses b ⊆ S) :
      E p (fun x => exp (∑ b, c b * f b x)) ≤ exp (∑ b, c b * logMean p (f b)) := by
    induction S using Finset.induction_on generalizing uses f with
    | empty =>
      have eq (x : ∀ i, Q i) (b : B) : f b x = logMean p (f b) := by
        have const : f b = fun _ => f b x := funext fun y =>
          dep b y x fun i h => ((notMem_empty i) (sub b h)).elim
        apply Real.exp_injective
        rw [logMean_exp hp]
        conv_rhs => rw [const]
        rw [E_const hp]
      have lin (x) : (∑ b, c b*f b x) = ∑ b, c b*logMean p (f b) :=
        sum_congr rfl fun b _ => congrArg (fun z => c b*z) (eq x b)
      simp only [lin,E_const hp,le_refl]
    | @insert k S out ih =>
      let u (b : B) := (uses b).erase k
      have sc (b : B) : u b ⊆ S := by
        intro i hi
        obtain ⟨ne,h⟩ := mem_erase.mp hi
        exact (mem_insert.mp (sub b h)).resolve_left ne
      have cap' (i : I) : ∑ b ∈ univ.filter (fun b => i ∈ u b), c b ≤ 1 := by
        refine (sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => nn b)).trans (cap i)
        exact fun b hb => mem_filter.mpr ⟨mem_univ _,mem_of_mem_erase (mem_filter.mp hb).2⟩
      have smaller := ih u (fun b => reduce p k (f b)) (fun b => reduce_reads (dep b) k) cap' sc
      simp only [reduce_log hp] at smaller
      exact (eliminate hp k uses c f dep nn (cap k)).trans smaller
  exact go univ (fun _ => subset_univ _)

end Lovasz.Sample
end

end PartFractional

/- Lovasz.TestMoment -/
section PartTestMoment

/-! # Exponential moments for weighted binary observations -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Sample

open Real Lovasz.Simplified Lovasz.Selection
variable {I B : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

lemma exp_quad {x : ℝ} (small : |x| ≤ 1) : exp x ≤ 1 + x + x^2 := by
  linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le small)).2]

structure Tests (Q : I → Type*) (B : Type*) where
  use : B → Finset I
  obs : B → (∀ i, Q i) → ℝ
  binary : ∀ b x, obs b x = 0 ∨ obs b x = 1
  reads : ∀ b, Reads (use b) (obs b)

namespace Tests
variable (D : Tests Q B) [Fintype B]

def total (a : B → ℝ) (x : ∀ i, Q i) := ∑ b, a b * D.obs b x
def mass (p : (i : I) → Q i → ℝ) (a : B → ℝ) := ∑ b, |a b| * E p (D.obs b)
def load (a : B → ℝ) (i : I) := ∑ b ∈ univ.filter (fun b => i ∈ D.use b), |a b|
def err (p : (i : I) → Q i → ℝ) (a : B → ℝ) (x : ∀ i, Q i) := D.total a x - E p (D.total a)

omit [Fintype I] [Fintype B] [∀ i, Fintype (Q i)] in
lemma nonnegative (b : B) (x : ∀ i, Q i) : 0 ≤ D.obs b x := by
  rcases D.binary b x with h|h <;> simp [h]

omit [Fintype B] in
lemma prob_le (hp : ∀ i, p i ∈ laws (Q i)) (b : B) :
    0 ≤ E p (D.obs b) ∧ E p (D.obs b) ≤ 1 := by
  refine ⟨E_nn hp (D.nonnegative b),le_trans (E_le hp (g := fun _ => 1) ?_) (E_const hp 1).le⟩
  intro x
  rcases D.binary b x with h|h <;> simp [h]

lemma mass_nn (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) : 0 ≤ D.mass p a :=
  sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (D.prob_le hp b).1

lemma total_E (p : (i : I) → Q i → ℝ) (a : B → ℝ) :
    E p (D.total a) = ∑ b, a b * E p (D.obs b) := by
  unfold total
  simp only [E_sum,E_mul]

lemma err_eq (p : (i : I) → Q i → ℝ) (a : B → ℝ) (x : ∀ i, Q i) :
    D.err p a x = ∑ b, a b * (D.obs b x - E p (D.obs b)) := by
  rw [err,D.total_E,total,← sum_sub_distrib]
  simp only [mul_sub]

omit [Fintype B] in
lemma obs_log (hp : ∀ i, p i ∈ laws (Q i)) (b : B) {v : ℝ} (small : |v| ≤ 1) :
    logMean p (fun x => v * D.obs b x) ≤ (v+v^2) * E p (D.obs b) := by
  have each (x) : exp (v*D.obs b x) ≤ 1 + (v+v^2)*D.obs b x := by
    rcases D.binary b x with h|h
    · simp [h]
    · rw [h,mul_one,mul_one]
      linarith only [exp_quad small]
  rw [← Real.exp_le_exp,logMean_exp hp]
  refine (E_le hp each).trans ?_
  rw [E_add,E_const hp,E_mul,add_comm]
  exact add_one_le_exp _

theorem moment (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) {H t : ℝ}
    (pos : 0 < H) (cap : ∀ i, D.load a i ≤ H) (small : |t| ≤ 1/H) :
    E p (fun x => exp (t * D.err p a x)) ≤ exp (t^2 * H * D.mass p a) := by
  let c := fun b => |a b| / H
  let v := fun b => if a b < 0 then -(t*H) else t*H
  have vn (b) : |v b| ≤ 1 := by
    have z : |t| * H ≤ 1 := (le_div_iff₀ pos).mp small
    unfold v
    split <;> simp only [abs_neg,abs_mul,abs_of_pos pos] <;> exact z
  have cn (b) : 0 ≤ c b := by unfold c; positivity
  have cv (b) : c b * v b = t * a b := by
    dsimp only [c,v]
    split
    next h => rw [abs_of_neg h]; field_simp
    next h => rw [abs_of_nonneg (le_of_not_gt h)]; field_simp
  have sq (b) : c b * (v b)^2 = t^2 * H * |a b| := by
    dsimp only [c,v]
    split <;> field_simp
  have budget (i) : ∑ b ∈ univ.filter (fun b => i ∈ D.use b), c b ≤ 1 := by
    unfold c
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    rw [div_le_iff₀ pos,one_mul]
    exact cap i
  let f := fun b x => v b * D.obs b x
  have dep (b) : Reads (D.use b) (f b) := fun x y e => congrArg (v b * ·) (D.reads b x y e)
  have eq (x) : ∑ b, c b * f b x = t * D.total a x := by
    simp only [total,Finset.mul_sum,f,← mul_assoc,cv]
  have est := fractional hp D.use c f dep cn budget
  simp_rw [eq] at est
  have cost : ∑ b, c b * logMean p (f b) ≤ t * E p (D.total a) + t^2 * H * D.mass p a := by
    rw [D.total_E,mass,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun b _ => (mul_le_mul_of_nonneg_left (D.obs_log hp b (vn b)) (cn b)).trans_eq ?_
    rw [← mul_assoc,mul_add,cv,sq]
    ring
  have factor (x) : exp (t * D.err p a x) =
      exp (-(t * E p (D.total a))) * exp (t * D.total a x) := by
    rw [← Real.exp_add,err,mul_sub,sub_eq_neg_add]
  simp_rw [factor]
  rw [E_mul]
  refine (mul_le_mul_of_nonneg_left est (exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [cost]

end Tests

end Lovasz.Sample
end

end PartTestMoment

/- Lovasz.Concentration -/
section PartConcentration

/-! # Two-sided concentration and the threshold-event estimate -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Sample

open Real Lovasz.Simplified Lovasz.Selection
variable {I B : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

lemma exp_markov (hp : ∀ i, p i ∈ laws (Q i)) (f : (∀ i, Q i) → ℝ)
    {t u : ℝ} (tn : 0 ≤ t) :
    prob p (fun x => u ≤ |f x|) * exp (t*u) ≤
      E p (fun x => exp (t*f x)) + E p (fun x => exp (-t*f x)) := by
  unfold prob E
  rw [Finset.sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have w := joint_pos p hp x
  rw [← mul_add]
  split
  next big =>
    dsimp only at big ⊢
    apply mul_le_mul_of_nonneg_left _ w
    rcases le_total 0 (f x) with a|a
    · rw [abs_of_nonneg a] at big
      exact ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left big tn))).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    · rw [abs_of_nonpos a] at big
      rw [neg_mul,← mul_neg]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left big tn)).trans
        (le_add_of_nonneg_left (exp_pos _).le)
  next =>
    rw [zero_mul]
    positivity

namespace Tests
variable (D : Tests Q B) [Fintype B]

theorem chernoff (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) {H t : ℝ}
    (pos : 0 < H) (cap : ∀ i, D.load a i ≤ H) (tn : 0 ≤ t) (small : t ≤ 1/H)
    (u : ℝ) :
    prob p (fun x => u ≤ |D.err p a x|) ≤ 2 * exp (t^2 * H * D.mass p a - t*u) := by
  have posSide := D.moment hp a pos cap (t := t) (by rwa [abs_of_nonneg tn])
  have negSide := D.moment hp a pos cap (t := -t) (by rwa [abs_neg,abs_of_nonneg tn])
  rw [neg_sq] at negSide
  have a' := (exp_markov hp (D.err p a) (u := u) tn).trans (add_le_add posSide negSide)
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _),two_mul]
  exact a'

theorem concentration (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) {H u : ℝ}
    (pos : 0 < H) (cap : ∀ i, D.load a i ≤ H) (up : 0 < u) :
    prob p (fun x => u ≤ |D.err p a x|) ≤ 2 * exp (-u^2 / (4*H*(D.mass p a + u))) := by
  let M := D.mass p a
  have mn : 0 ≤ M := D.mass_nn hp _
  let t := u / (2*H*(M+u))
  have tp : 0 < t := by unfold t; positivity
  have ts : t ≤ 1/H := by
    unfold t
    rw [div_le_div_iff₀ (by positivity) pos]
    nlinarith only [mul_nonneg pos.le mn,mul_pos pos up]
  refine (D.chernoff hp a pos cap tp.le ts u).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  change t^2 * H * M - t*u ≤ -u^2 / (4*H*(M+u))
  have g : 0 < M + u := by positivity
  unfold t
  field_simp
  nlinarith only [sq_nonneg u,pow_pos up 3]

theorem threshold_tail (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ)
    {r ε μ C : ℝ} (rp : 0 < r) (ep : 0 < ε) (es : ε ≤ 1)
    (cap : ∀ i, D.load a i ≤ ε^2/r) (mass : D.mass p a ≤ μ) :
    prob p (fun x => 3*ε*(μ+C) ≤ |D.err p a x|) ≤ 2 * exp (-(2*μ+3*C)*r) := by
  have small : r/ε ≤ 1/(ε^2/r) := by
    field_simp
    exact es
  refine (D.chernoff hp a (by positivity) cap (by positivity) small _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  have aa : (r/ε)^2 * (ε^2/r) = r := by field_simp
  have bb : r/ε * (3*ε*(μ+C)) = 3*r*(μ+C) := by field_simp
  rw [aa,bb]
  linarith only [mul_le_mul_of_nonneg_left mass rp.le]

end Tests

end Lovasz.Sample
end

end PartConcentration

/- Lovasz.SevenMoment -/
section PartSevenMoment

/-! # Exponential moments for both signs without a small-parameter restriction -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Sample

open Real Lovasz.Simplified Lovasz.Selection
variable {I B : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

lemma exp_shift (v : ℝ) : exp v ≤ 1 + v + |v| * (exp |v| - 1) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) (exp_pos v).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  rcases le_total 0 v with vn|vn
  · rw [abs_of_nonneg vn]
    linarith
  · rw [abs_of_nonpos vn]
    have lo : 0 ≤ exp v + exp (-v) - 2 := by
      linarith only [Real.add_one_le_exp v,Real.add_one_le_exp (-v)]
    linarith only [h,mul_nonneg (neg_nonneg.mpr vn) lo]

namespace Tests
variable (D : Tests Q B) [Fintype B]

omit [Fintype B] in
lemma obs_log_all (hp : ∀ i, p i ∈ laws (Q i)) (b : B) (v : ℝ) :
    logMean p (fun x => v * D.obs b x) ≤ (v+|v| * (exp |v|-1)) * E p (D.obs b) := by
  have each (x) : exp (v*D.obs b x) ≤ 1 + (v+|v| * (exp |v|-1))*D.obs b x := by
    rcases D.binary b x with h|h
    · simp [h]
    · rw [h,mul_one,mul_one]
      linarith only [exp_shift v]
  rw [← Real.exp_le_exp,logMean_exp hp]
  refine (E_le hp each).trans ?_
  rw [E_add,E_const hp,E_mul,add_comm]
  exact add_one_le_exp _

theorem moment_all (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) {H t : ℝ}
    (pos : 0 < H) (cap : ∀ i, D.load a i ≤ H) :
    E p (fun x => exp (t * D.err p a x)) ≤ exp (|t| * (exp (|t| * H)-1) * D.mass p a) := by
  let c := fun b => |a b| / H
  let v := fun b => if a b < 0 then -(t*H) else t*H
  have cn (b) : 0 ≤ c b := by unfold c; positivity
  have cv (b) : c b * v b = t * a b := by
    dsimp only [c,v]
    split
    next h => rw [abs_of_neg h]; field_simp
    next h => rw [abs_of_nonneg (le_of_not_gt h)]; field_simp
  have sq (b) : c b * (|v b| * (exp |v b|-1)) = |t| * (exp (|t| * H)-1) * |a b| := by
    have eq : |v b| = |t| * H := by
      unfold v
      split <;> simp only [abs_neg,abs_mul,abs_of_pos pos]
    rw [eq]
    unfold c
    field_simp
  have budget (i) : ∑ b ∈ univ.filter (fun b => i ∈ D.use b), c b ≤ 1 := by
    unfold c
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    rw [div_le_iff₀ pos,one_mul]
    exact cap i
  let f := fun b x => v b * D.obs b x
  have dep (b) : Reads (D.use b) (f b) := fun x y e => congrArg (v b * ·) (D.reads b x y e)
  have eq (x) : ∑ b, c b * f b x = t * D.total a x := by
    simp only [total,Finset.mul_sum,f,← mul_assoc,cv]
  have est := fractional hp D.use c f dep cn budget
  simp_rw [eq] at est
  have cost : ∑ b, c b * logMean p (f b) ≤ t * E p (D.total a) + |t| * (exp (|t| * H)-1) * D.mass p a := by
    rw [D.total_E,mass,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun b _ => (mul_le_mul_of_nonneg_left (D.obs_log_all hp b (v b)) (cn b)).trans_eq ?_
    rw [← mul_assoc,mul_add,cv,sq]
    ring
  have factor (x) : exp (t * D.err p a x) =
      exp (-(t * E p (D.total a))) * exp (t * D.total a x) := by
    rw [← Real.exp_add,err,mul_sub,sub_eq_neg_add]
  simp_rw [factor]
  rw [E_mul]
  refine (mul_le_mul_of_nonneg_left est (exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [cost]

end Tests

end Lovasz.Sample
end

end PartSevenMoment

/- Lovasz.SevenTail -/
section PartSevenTail

/-! # Logarithmic concentration for weighted indicators, seventh draft, lines 341–366 -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Sample

open Real Lovasz.Simplified Lovasz.Selection
variable {I B : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

lemma log_slope {M u : ℝ} (mp : 0 < M) (up : 0 < u) :
    u/(M+u) ≤ log (1+u/M) := by
  refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1+u/M))
  field_simp
  ring

lemma moment_slope {M u H : ℝ} (mp : 0 < M) (up : 0 < u) (hp : 0 < H) :
    let t := log (1+u/M) / (2*H)
    t*(exp (t*H)-1)*M - t*u ≤ -(u/(4*H))*log (1+u/M) := by
  intro t
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by
    exact le_add_of_nonneg_right (by positivity))) (by positivity)
  have e : exp (t*H)^2 = 1 + u/M := by
    rw [sq,← Real.exp_add,show t*H + t*H = log (1+u/M) by unfold t; field_simp; ring,
      Real.exp_log (by positivity)]
  have le : 2*(exp (t*H)-1)*M ≤ u :=
    (le_div_iff₀ mp).mp (by linarith only [e,sq_nonneg (exp (t*H)-1)])
  have eq : -(u/(4*H))*log (1+u/M) = -t*u/2 := by unfold t; ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left le ht]

namespace Tests
variable (D : Tests Q B) [Fintype B]

theorem logarithmic (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) {H u : ℝ}
    (pos : 0 < H) (cap : ∀ i, D.load a i ≤ H) (up : 0 < u)
    (mp : 0 < D.mass p a) :
    prob p (fun x => u ≤ |D.err p a x|) ≤
      2 * exp (-(u/(4*H))*log (1+u/D.mass p a)) := by
  let M := D.mass p a
  let t := log (1+u/M) / (2*H)
  have tn : 0 ≤ t := div_nonneg (Real.log_nonneg
    (le_add_of_nonneg_right (div_nonneg up.le mp.le))) (by positivity)
  have a1 := D.moment_all hp a pos cap (t := t)
  have a2 := D.moment_all hp a pos cap (t := -t)
  rw [abs_neg,abs_of_nonneg tn] at a2
  rw [abs_of_nonneg tn] at a1
  have le := (exp_markov hp (D.err p a) (u := u) tn).trans (add_le_add a1 a2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (moment_slope mp up pos)) (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  rw [← two_mul] at le
  exact le

lemma log_to_quadratic {H M u : ℝ} (pos : 0 < H) (mp : 0 < M) (up : 0 < u) :
    2 * exp (-(u/(4*H))*log (1+u/M)) ≤ 2 * exp (-u^2/(4*H*(M+u))) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  refine (mul_le_mul_of_nonpos_left (log_slope mp up) (by
    exact neg_nonpos.mpr (by positivity : 0 ≤ u/(4*H)))).trans_eq ?_
  field_simp

end Tests
end Lovasz.Sample
end

end PartSevenTail

/- Lovasz.SevenSlope -/
section PartSevenSlope

/-! # The logarithm at the larger local-lemma scale Λ / π -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Sample

open Real Lovasz.Simplified Lovasz.Selection
variable {I B : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

lemma log_fraction {x e : ℝ} (xn : 0 ≤ x) (ep : 0 ≤ e) (es : e ≤ 1) :
    e*log (1+x) ≤ log (1+e*x) := by
  have xp : 0 < 1+x := by positivity
  have yp : 0 < 1+e*x := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos xp yp)
  have h2 := Real.log_le_sub_one_of_pos (div_pos one_pos yp)
  rw [Real.log_div xp.ne' yp.ne'] at h1
  rw [Real.log_div one_ne_zero yp.ne',Real.log_one] at h2
  have eq : e*((1+x)/(1+e*x)-1) + (1-e)*(1/(1+e*x)-1) = 0 := by field_simp; ring
  linarith only [eq,mul_le_mul_of_nonneg_left h1 ep,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr es)]

lemma log_scale_factor {s r : ℝ} (sp : 0 < s) (large : 3 ≤ log s)
    (pp : 0 < r) (ps : r ≤ 1) :
    (log (s/r))/2 ≤ log s * log (1+1/r) := by
  have one : 1 ≤ 1/r := (le_div_iff₀ pp).mpr (by linarith)
  have lo : 2/3 ≤ log (1+1/r) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 1+1) (add_le_add le_rfl one))
    convert Real.le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) using 1
    norm_num
  have hi : log (1/r) ≤ log (1+1/r) := Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_div sp.ne' pp.ne']
  rw [Real.log_div one_ne_zero pp.ne',Real.log_one] at hi
  linarith only [hi,lo,mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ log s - 1/2),large]

lemma pattern_slope {s r e K C : ℝ} (sp : 0 < s) (large : 3 ≤ log s)
    (pp : 0 < r) (ps : r ≤ 1) (ep : 0 < e) (es : e ≤ 1)
    (kp : 2 ≤ K) (cp : 2 ≤ C) :
    (C*K/16)*log (s/r) ≤
      (C*e*(K-1)/(4*(e^2/log s))) * log (1+C*e*(K-1)/(r*K)) := by
  have lp : 0 < log s := by linarith
  have k : 0 < K := by linarith
  have c : 0 < C := by linarith
  have le : K ≤ C*(K-1) := by nlinarith
  have val : e*(1/r) ≤ C*e*(K-1)/(r*K) := by
    field_simp
    linarith
  have logle := (log_fraction (by positivity : 0 ≤ 1/r) ep.le es).trans
    (Real.log_le_log (by positivity) (add_le_add le_rfl val))
  have ratio : C*K*log s/(8*e) ≤ C*e*(K-1)/(4*(e^2/log s)) := by
    field_simp
    linarith
  calc
    _ ≤ (C*K/8)*(log s*log (1+1/r)) := by
      linarith only [mul_le_mul_of_nonneg_left (log_scale_factor sp large pp ps)
        (show 0 ≤ C*K/8 by positivity)]
    _ = C*K*log s/(8*e) * (e*log (1+1/r)) := by field_simp
    _ ≤ _ := mul_le_mul ratio logle
      (mul_nonneg ep.le (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
      (by
        have km : 0 < K-1 := by linarith
        positivity)

end Lovasz.Sample
end

end PartSevenSlope

/- Lovasz.SevenPattern -/
section PartSevenPattern

/-! # The probability estimate for a fixed pattern at scale Λ / π -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Sample

open Real Lovasz.Simplified Lovasz.Selection
variable {I B : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

namespace Tests
variable (D : Tests Q B) [Fintype B]

/-- A positive upper bound for the absolute mean is enough, even if the
actual mean is zero for a particular conditioned sublist. -/
theorem log_with_cap (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ) {H M u : ℝ}
    (pos : 0 < H) (cap : ∀ i, D.load a i ≤ H) (up : 0 < u)
    (mp : 0 < M) (mass : D.mass p a ≤ M) :
    prob p (fun x => u ≤ |D.err p a x|) ≤
      2 * exp (-(u/(4*H))*log (1+u/M)) := by
  let t := log (1+u/M) / (2*H)
  have tn : 0 ≤ t := div_nonneg (Real.log_nonneg
    (le_add_of_nonneg_right (div_nonneg up.le mp.le))) (by positivity)
  have a1 := D.moment_all hp a pos cap (t := t)
  have a2 := D.moment_all hp a pos cap (t := -t)
  rw [abs_neg,abs_of_nonneg tn] at a2
  rw [abs_of_nonneg tn] at a1
  have le := (exp_markov hp (D.err p a) (u := u) tn).trans (add_le_add a1 a2)
  have en : 0 ≤ exp (t*H)-1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (moment_slope mp up pos)) (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  rw [← two_mul] at le
  exact le.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left mass (mul_nonneg tn en))) (by norm_num))

theorem pattern_tail (hp : ∀ i, p i ∈ laws (Q i)) (a : B → ℝ)
    {s r e K C : ℝ} (sp : 0 < s) (large : 3 ≤ log s)
    (pp : 0 < r) (ps : r ≤ 1) (ep : 0 < e) (es : e ≤ 1)
    (kp : 2 ≤ K) (cp : 2 ≤ C)
    (cap : ∀ i, D.load a i ≤ e^2/log s) (mass : D.mass p a ≤ r*K) :
    prob p (fun x => C*e*(K-1) ≤ |D.err p a x|) ≤
      2 * (s/r)^(-(C*K/16)) := by
  have lp : 0 < log s := by linarith
  have k : 0 < K := by linarith
  have km : 0 < K-1 := by linarith
  have c : 0 < C := by linarith
  refine (D.log_with_cap hp a (by positivity) cap (by positivity)
    (by positivity) mass).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.rpow_def_of_pos (by positivity),Real.exp_le_exp]
  linarith only [pattern_slope sp large pp ps ep es kp cp]

end Tests
end Lovasz.Sample
end

end PartSevenPattern

/- Lovasz.SevenSublist -/
section PartSevenSublist

/-! # Conditioning on a separately chosen sublist without a loss in the probability bound -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Sample

open Real Lovasz.Simplified Lovasz.Selection
variable {I B : Type*} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

variable {A : Type*} [Fintype A]

lemma conditional (hp : ∀ i, p i ∈ laws (Q i)) (S : Finset I) (J : (∀ i, Q i) → A)
    (sel : ∀ x y, (∀ i ∈ S, x i = y i) → J x = J y)
    (bad : A → (∀ i, Q i) → Prop)
    (indep : ∀ a x y, (∀ i, i ∉ S → x i = y i) → (bad a x ↔ bad a y))
    {K : ℝ} (tail : ∀ a, prob p (bad a) ≤ K) :
    prob p (fun x => bad (J x) x) ≤ K := by
  have parts : prob p (fun x => bad (J x) x) =
      ∑ a, prob p (fun x => J x = a ∧ bad a x) := by
    unfold prob
    rw [sum_comm (s := (univ : Finset A))]
    apply sum_congr rfl
    intro x _
    rw [sum_eq_single (J x)]
    · simp
    · intro b _ hb
      exact (ite_eq_right (fun h => hb h.1.symm))
    · intro h
      exact False.elim (h (mem_univ _))
  have full : ∑ a, prob p (fun x => J x = a) = 1 := by
    unfold prob
    rw [sum_comm]
    simpa using joint_total p hp
  rw [parts]
  calc
    _ ≤ ∑ a, prob p (fun x => J x = a) * K := by
      apply sum_le_sum
      intro a _
      have dep : Depends S (fun x => J x = a) := by
        intro x y eq
        exact iff_of_eq (congrArg (· = a) (sel x y eq))
      rw [factor p hp S _ _ dep (indep a)]
      refine mul_le_mul_of_nonneg_left (tail a) (sum_nonneg fun x _ => ?_)
      split
      · exact joint_pos _ hp _
      · exact le_rfl
    _ = K := by rw [← sum_mul,full,one_mul]

namespace Tests
variable (D : Tests Q B) [Fintype B]

/-- J may select any coefficient array in a finite family. Its decisions
are disjoint from all the trials used by the eligible indicators. -/
theorem sublist_tail (hp : ∀ i, p i ∈ laws (Q i)) (S : Finset I)
    (J : (∀ i, Q i) → A) (a : A → B → ℝ)
    (sel : ∀ x y, (∀ i ∈ S, x i = y i) → J x = J y)
    (sep : ∀ b i, i ∈ D.use b → i ∉ S)
    {s r e K C : ℝ} (sp : 0 < s) (large : 3 ≤ log s)
    (pp : 0 < r) (ps : r ≤ 1) (ep : 0 < e) (es : e ≤ 1)
    (kp : 2 ≤ K) (cp : 2 ≤ C)
    (cap : ∀ j i, D.load (a j) i ≤ e^2/log s) (mass : ∀ j, D.mass p (a j) ≤ r*K) :
    prob p (fun x => C*e*(K-1) ≤ |D.err p (a (J x)) x|) ≤
      2 * (s/r)^(-(C*K/16)) := by
  refine conditional hp S J sel (fun j x => C*e*(K-1) ≤ |D.err p (a j) x|) ?_
    (fun j => D.pattern_tail hp (a j) sp large pp ps ep es kp cp (cap j) (mass j))
  intro j x y same
  have eq : D.total (a j) x = D.total (a j) y :=
    sum_congr rfl fun b _ => congrArg (a j b * ·) (D.reads b x y fun i hi => same i (sep b i hi))
  simp only [err,eq]

end Tests
end Lovasz.Sample
end

end PartSevenSublist

/- Lovasz.NineTail -/
section PartNineTail

/-! # Quadratic concentration for a pattern and its independent sublist, lines 1843–1852 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Sample Lovasz.Selection Lovasz.Simplified

lemma quadratic_exponent {e c K H : ℝ} (ep : 0 < e) (cp : 0 < c)
    (hp : 0 < H) (small : c*e ≤ 1) (two : 2 ≤ K) :
    let u := c*e*(K-1);
    -(u^2)/(4*H*(K+u)) ≤ -(c^2*e^2*K)/(32*H) := by
  intro u
  have kp : 0 < K := by linarith
  have up : 0 < u := mul_pos (by positivity) (by linarith)
  have ku : u ≤ K := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_right small (show 0 ≤ K-1 by linarith)]
  have half : c*e*K/2 ≤ u := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left two (show 0 ≤ c*e by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) half 2) hp.le,
    mul_le_mul_of_nonneg_left ku (show 0 ≤ H*c^2*e^2*K by positivity)]

variable {T I J : Type*} [Fintype T] [Fintype I] [Fintype J] {Q : T → Type*}
  [∀ i, Fintype (Q i)] {p : (i : T) → Q i → ℝ}

theorem one_pattern (Z : Tests Q I) (hp : ∀ i, p i ∈ laws (Q i)) (a : I → ℝ)
    {Λ e c K : ℝ} (lp : 0 < Λ) (large : 0 < log Λ) (ep : 0 < e) (cp : 0 < c)
    (small : c*e ≤ 1) (two : 2 ≤ K)
    (cap : ∀ t, Z.load a t ≤ e^2/log Λ) (mass : Z.mass p a ≤ K) :
    prob p (fun x => c*e*(K-1) ≤ |Z.err p a x|) ≤ 2*Λ^(-(c^2*K/32)) := by
  let u := c*e*(K-1)
  have up : 0 < u := mul_pos (by positivity) (by linarith)
  have kp : 0 < K := by linarith
  have h : 0 < e^2/log Λ := by positivity
  refine ((Z.log_with_cap hp a h cap up kp mass).trans
    (Tests.log_to_quadratic h kp up)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.rpow_def_of_pos lp,Real.exp_le_exp]
  refine (quadratic_exponent ep cp h small two).trans_eq ?_
  field_simp

theorem sublist (Z : Tests Q I) (hp : ∀ i, p i ∈ laws (Q i)) (S : Finset T)
    (Jx : (∀ i, Q i) → J) (a : J → I → ℝ)
    (sel : ∀ x y, (∀ i ∈ S, x i = y i) → Jx x = Jx y)
    (sep : ∀ b i, i ∈ Z.use b → i ∉ S)
    {Λ e c K : ℝ} (lp : 0 < Λ) (large : 0 < log Λ) (ep : 0 < e) (cp : 0 < c)
    (small : c*e ≤ 1) (two : 2 ≤ K)
    (cap : ∀ j t, Z.load (a j) t ≤ e^2/log Λ) (mass : ∀ j, Z.mass p (a j) ≤ K) :
    prob p (fun x => c*e*(K-1) ≤ |Z.err p (a (Jx x)) x|) ≤ 2*Λ^(-(c^2*K/32)) := by
  refine conditional hp S Jx sel (fun j x => c*e*(K-1) ≤ |Z.err p (a j) x|) ?_
    (fun j => one_pattern Z hp (a j) lp large ep cp small two (cap j) (mass j))
  intro j x y same
  have eq : Z.total (a j) x = Z.total (a j) y :=
    sum_congr rfl fun b _ => congrArg (a j b * ·) (Z.reads b x y fun i hi => same i (sep b i hi))
  simp only [Tests.err,eq]

end Lovasz.Nine
end

end PartNineTail

/- Lovasz.EightLevel -/
section PartEightLevel

/-! # Multiplying the pattern count by the penalized failure bound at one energy level -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

lemma Pieces.transfer {E : Model I} (same : E.Q = D.Q) {n : ℕ} {q : ℝ}
    (p : Pieces D u S n q) : Pieces E u S n q := by
  induction p with
  | one h => rw [← same]; exact .one h
  | join d _ _ l r => exact .join d l r

structure Rooted (D : Model I) (u : I → ℝ) : Prop where
  tri : ∀ i, ternary (u i)
  root : u D.root ≠ 0
  hard : D.Hard u

lemma Rooted.two (g : D.Rooted u) : 2 ≤ D.Q u := by
  have neq := g.root
  have e := D.low u D.root
  rcases g.tri D.root with a | b | c
  · simpa [a] using e
  · contradiction
  · simpa [c] using e

lemma Rooted.accept {K : ℝ} (g : D.Rooted u) (k : 2 ≤ K) (le : D.Q u ≤ K) :
    Accepted {D with K := K, two := k} u :=
  ⟨g.tri,g.root,le,fun n q p => g.hard n q (p.transfer (D := {D with K := K, two := k}) (E := D) rfl)⟩

variable {L A B c K x : ℝ}

lemma one_weight (lp : 0 < L) (large : 1 ≤ log L) (cp : 0 ≤ c) (k : 2 ≤ K)
    (half : K ≤ 2*x) (up : x ≤ K) :
    2 * L^(-(c*x/16)) * exp x ≤ L^((2-c/32)*K) := by
  have l : 0 ≤ log L := by linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (exp_pos _).ne',Real.log_mul (by norm_num) (by positivity),
    Real.log_exp,Real.log_rpow lp,Real.log_rpow lp]
  linarith only [k,up,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_right large (show 0 ≤ K by linarith),
    mul_le_mul_of_nonneg_left half (mul_nonneg l cp)]

theorem level_sum (D : Model I) (F : Finset (I → ℝ)) (w : (I → ℝ) → ℝ)
    (lp : 0 < L) (large : 1 ≤ log L) (floor : L^(-A) ≤ D.δ)
    (cp : 0 ≤ c) (budget : 32*(exponent D.C A + B + 2) ≤ c) (k : 2 ≤ K)
    (good : ∀ u ∈ F, D.Rooted u)
    (level : ∀ u ∈ F, K ≤ 2 * D.Q u ∧ D.Q u ≤ K)
    (tail : ∀ u ∈ F, w u ≤ 2 * L^(-(c*D.Q u/16)) * exp (D.Q u)) :
    ∑ u ∈ F, w u ≤ L^(-B*K) := by
  have num : (F.card:ℝ) ≤ L^(exponent D.C A * K) :=
    polynomial {D with K := K, two := k} F
      (fun u hu => (good u hu).accept k (level u hu).2) lp large floor
  calc
    _ ≤ ∑ _u ∈ F, L^((2-c/32)*K) := sum_le_sum fun u hu =>
      (tail u hu).trans (one_weight lp large cp k (level u hu).1 (level u hu).2)
    _ = (F.card:ℝ) * L^((2-c/32)*K) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ L^(exponent D.C A * K) * L^((2-c/32)*K) :=
      mul_le_mul_of_nonneg_right num (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add lp]
      have big : 1 ≤ L := (Real.one_le_exp (by linarith : 0 ≤ log L)).trans_eq (Real.exp_log lp)
      refine Real.rpow_le_rpow_of_exponent_le big ?_
      linarith only [mul_le_mul_of_nonneg_right budget (show 0 ≤ K by linarith)]

end Model

end Lovasz.Eight.Pattern
end

end PartEightLevel

/- Lovasz.EightSum -/
section PartEightSum

/-! # Summing all energy levels at a prescribed coordinate, eighth draft, lines 1858–1862 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable {D : Model I} {u s : I → ℝ} {M S T U : Finset I} {i : I}

variable {L A B c : ℝ}

lemma series (lp : 0 < L) (large : 1 ≤ log L) (b : 1 ≤ B) (N : ℕ) :
    ∑ j ∈ range N, L^(-B*((j:ℝ)+2)) ≤ L^(-B) - L^(-B*((N:ℝ)+1)) := by
  have small : L^(-B) ≤ (1:ℝ)/2 := by
    rw [Real.rpow_def_of_pos lp, mul_neg, Real.exp_neg,inv_eq_one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h : 1 ≤ log L*B := one_le_mul_of_one_le_of_one_le large b
    linarith only [Real.add_one_le_exp (log L*B),h]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have eq : -B*((n:ℝ)+2) = -B*((n:ℝ)+1) + -B := by ring
    have step : L^(-B*((n:ℝ)+2)) ≤ L^(-B*((n:ℝ)+1)) * (1/2) := by
      rw [eq,Real.rpow_add lp]
      exact mul_le_mul_of_nonneg_left small (by positivity)
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    linarith only [step,ih]

def index (D : Model I) (u : I → ℝ) := ⌈D.Q u⌉₊ - 2

lemma Rooted.index_bounds (g : D.Rooted u) :
    (D.index u:ℝ) + 2 ≤ 2 * D.Q u ∧ D.Q u ≤ (D.index u:ℝ) + 2 := by
  have le : 2 ≤ ⌈D.Q u⌉₊ := by exact_mod_cast g.two.trans (Nat.le_ceil (D.Q u))
  have eq : (D.index u:ℝ)+2 = ⌈D.Q u⌉₊ := by
    unfold index
    rw [Nat.cast_sub le]
    push_cast
    ring
  rw [eq]
  exact ⟨by linarith only [g.two,Nat.ceil_lt_add_one (D.nn u)],Nat.le_ceil _⟩

/-- The sum is over all energies, with no dependence on the dimension or on D.K. -/
theorem total (D : Model I) (F : Finset (I → ℝ)) (w : (I → ℝ) → ℝ)
    (lp : 0 < L) (large : 1 ≤ log L) (floor : L^(-A) ≤ D.δ)
    (b : 1 ≤ B) (cp : 0 ≤ c) (budget : 32*(exponent D.C A + B + 2) ≤ c)
    (good : ∀ u ∈ F, D.Rooted u)
    (tail : ∀ u ∈ F, w u ≤ 2 * L^(-(c*D.Q u/16)) * exp (D.Q u)) :
    ∑ u ∈ F, w u ≤ L^(-B) := by
  let N := F.sup D.index + 1
  have mem (u) (hu : u ∈ F) : D.index u ∈ range N :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := D.index) hu))
  rw [← sum_fiberwise_of_maps_to (g := D.index) (s := F) (t := range N) mem w]
  refine le_trans ?_ ((series lp large b N).trans (sub_le_self _ (by positivity)))
  refine sum_le_sum fun j _ => D.level_sum _ w lp large floor cp budget
    (by simp) (fun u h => good u (mem_filter.mp h).1) ?_
    (fun u h => tail u (mem_filter.mp h).1)
  intro u hu
  obtain ⟨inF,eq⟩ := mem_filter.mp hu
  rw [← eq]
  exact (good u inF).index_bounds

end Model

end Lovasz.Eight.Pattern
end

end PartEightSum

/- Lovasz.EightIncident -/
section PartEightIncident

/-! # Charging each pattern to a nonzero coordinate read by a given trial -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable (D : Model I)

def patterns : Finset (I → ℝ) :=
  (Fintype.piFinset (fun _ : I => alphabet)).filter (fun u => u ≠ 0 ∧ D.Hard u)

lemma member (u) : u ∈ D.patterns ↔ (∀ i, ternary (u i)) ∧ u ≠ 0 ∧ D.Hard u := by
  simp [patterns,Fintype.mem_piFinset,alphabet,ternary]

lemma change_root (u) (h : u ∈ D.patterns) (i : I) (hi : u i ≠ 0) :
    Rooted {D with root := i} u := by
  obtain ⟨tri,_,hard⟩ := (D.member u).mp h
  exact ⟨tri,hi,fun n q p => hard n q (p.transfer (D := {D with root := i}) (E := D) rfl)⟩

variable {L A B c : ℝ}

/-- The cost at a trial is bounded by the number of positions of this test
depending on it times L^(-B), even if the pattern uses several such positions. -/
theorem incident_total (S : Finset I) (w : (I → ℝ) → ℝ)
    (lp : 0 < L) (large : 1 ≤ log L) (floor : L^(-A) ≤ D.δ)
    (b : 1 ≤ B) (cp : 0 ≤ c) (budget : 32*(exponent D.C A + B + 2) ≤ c)
    (nn : ∀ u ∈ D.patterns, 0 ≤ w u)
    (paid : ∀ u ∈ D.patterns, 0 < w u → ∃ i ∈ S, u i ≠ 0)
    (tail : ∀ u ∈ D.patterns, w u ≤ 2 * L^(-(c*D.Q u/16)) * exp (D.Q u)) :
    ∑ u ∈ D.patterns, w u ≤ S.card * L^(-B) := by
  let v (u : I → ℝ) (i : I) := if u i ≠ 0 then w u else 0
  have cover (u) (hu : u ∈ D.patterns) : w u ≤ ∑ i ∈ S, v u i := by
    have pos (i) (_ : i ∈ S) : 0 ≤ v u i := by unfold v; split; exact nn u hu; exact le_rfl
    by_cases h : 0 < w u
    · obtain ⟨i,hi,ne⟩ := paid u hu h
      exact (show w u = v u i by simp [v,ne]).trans_le (single_le_sum pos hi)
    · exact (not_lt.mp h).trans (sum_nonneg pos)
  have bound (i) : (∑ u ∈ D.patterns, v u i) ≤ L^(-B) := by
    unfold v
    rw [← sum_filter]
    exact total {D with root := i} _ w lp large floor b cp budget
      (fun u hu => D.change_root u (mem_filter.mp hu).1 i (mem_filter.mp hu).2)
      (fun u hu => tail u (mem_filter.mp hu).1)
  refine (sum_le_sum cover).trans ?_
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => bound i

end Model

end Lovasz.Eight.Pattern
end

end PartEightIncident

/- Lovasz.RareEvents -/
section PartRareEvents

/-! # The choices lemma with an explicit finite threshold -/


noncomputable section
open Finset Real Lovasz.Simplified
open scoped Classical
namespace Lovasz.Selection
variable {B I : Type*} {Q : I → Type*} [Fintype B] [Fintype I] [∀ i, Fintype (Q i)]
variable (p : (i : I) → Q i → ℝ)

/-- A polynomial arity bound M needs only a reciprocal bound on the
unweighted probability sum at each choice. -/
theorem rare_events (hp : ∀ i, p i ∈ laws (Q i))
    (bad : B → (∀ i, Q i) → Prop) (uses : B → Finset I)
    (dep : ∀ b, Depends (uses b) (bad b)) (nonempty : ∀ b, (uses b).Nonempty)
    {M : ℝ} (one : 1 ≤ M) (size : ∀ b, ((uses b).card:ℝ) ≤ M)
    (sparse : ∀ i, (∑ b : B, if i ∈ uses b then prob p (bad b) else 0) ≤
      1 / (2 * M * exp 1)) :
    ∃ x, 0 < joint p x ∧ ∀ b, ¬ bad b x := by
  have mp : 0 < M := by linarith
  have small : 1/(2*M) ≤ (1:ℝ)/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  apply choices p hp bad uses dep nonempty small
  intro i
  calc
    _ ≤ (∑ b : B, if i ∈ uses b then prob p (bad b) else 0) * exp 1 := by
      rw [Finset.sum_mul]
      refine sum_le_sum fun b _ => ?_
      by_cases h : i ∈ uses b
      · simp only [ite_eq_left h]
        have nn : 0 ≤ prob p (bad b) := by
          apply sum_nonneg
          intro x _
          split
          · exact joint_pos p hp x
          · exact le_rfl
        apply mul_le_mul_of_nonneg_left _ nn
        rw [Real.exp_le_exp]
        calc
          _ ≤ 2*(1/(2*M))*M := mul_le_mul_of_nonneg_left (size b) (by positivity)
          _ = 1 := by field_simp
      · simp [h]
    _ ≤ (1 / (2*M*exp 1)) * exp 1 := mul_le_mul_of_nonneg_right (sparse i) (exp_pos _).le
    _ = _ := by field_simp

end Lovasz.Selection
end

end PartRareEvents

/- Lovasz.SixChoices -/
section PartSixChoices

/-! # Variable local-lemma budgets, sixth draft, lines 1668–1689 -/


noncomputable section
open Finset Real Lovasz.Simplified
open scoped Classical
namespace Lovasz.Selection
variable {B I : Type*} [Fintype B]

lemma incident_weighted (q : B → ℝ) (nn : ∀ b, 0 ≤ q b) (uses : B → Finset I)
    {η : I → ℝ} (budget : ∀ i, (∑ c : B, if i ∈ uses c then q c else 0) ≤ η i)
    (b : B) (S : Finset B) :
    (∑ c ∈ S.filter (fun c => ¬ Disjoint (uses b) (uses c)), q c) ≤ ∑ i ∈ uses b, η i := by
  let T := S.filter fun c => ¬ Disjoint (uses b) (uses c)
  let w := fun (i : I) c => if i ∈ uses c then q c else 0
  have wn (i c) : 0 ≤ w i c := by unfold w; split <;> simp [nn]
  calc
    _ ≤ ∑ c ∈ T, ∑ i ∈ uses b, w i c := by
      apply sum_le_sum
      intro c hc
      obtain ⟨i,hi,hj⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hc).2
      exact (show q c = w i c by simp [w,hj]).trans_le (single_le_sum (fun j _ => wn j c) hi)
    _ ≤ ∑ i ∈ uses b, η i := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => (sum_le_sum_of_subset_of_nonneg (subset_univ T)
        (fun c _ _ => wn i c)).trans (budget i)

variable {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)] (p : (i : I) → Q i → ℝ)

/-- A choice of positive product mass avoiding all the events. Event
probabilities are computed from the original product distribution. -/
theorem weighted_choices (hp : ∀ i, p i ∈ laws (Q i))
    (bad : B → (∀ i, Q i) → Prop) (uses : B → Finset I)
    (dep : ∀ b, Depends (uses b) (bad b)) (nonempty : ∀ b, (uses b).Nonempty)
    {η : I → ℝ} (small : ∀ i, η i ≤ 1/2)
    (budget : ∀ i, (∑ b : B, if i ∈ uses b then
      prob p (bad b) * exp (2 * ∑ i ∈ uses b, η i) else 0) ≤ η i) :
    ∃ x, 0 < joint p x ∧ ∀ b, ¬ bad b x := by
  let q := fun b => prob p (bad b) * exp (2 * ∑ i ∈ uses b, η i)
  have pn (b : B) : 0 ≤ prob p (bad b) := by
    apply sum_nonneg
    intro x _
    split
    · exact joint_pos p hp x
    · exact le_rfl
  have qn (b : B) : 0 ≤ q b := mul_nonneg (pn b) (exp_pos _).le
  have qs (b : B) : 0 ≤ q b ∧ q b ≤ 1/2 := by
    obtain ⟨i,hi⟩ := nonempty b
    refine ⟨qn b,le_trans ?_ ((budget i).trans (small i))⟩
    have h := single_le_sum (s := univ) (f := fun c => if i ∈ uses c then q c else 0)
      (fun c _ => by split <;> simp [qn]) (mem_univ b)
    simp only [ite_eq_left hi] at h
    exact h
  have z : prob p (clear bad ∅) = 1 := by simp [prob,clear,joint_total p hp]
  have pay (b : B) (S : Finset B) (_ : b ∉ S) :
      prob p (bad b) * exp (2 * ∑ c ∈ S.filter (fun c => ¬ Disjoint (uses b) (uses c)), q c)
        ≤ q b := by
    apply mul_le_mul_of_nonneg_left _ (pn b)
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (incident_weighted q qn uses budget b S) (by norm_num)
  have avoid := local_lemma (fun S => prob p (clear bad S)) (fun b => prob p (bad b)) q
    (fun b c => ¬ Disjoint (uses b) (uses c)) z (avoids_nn p hp bad) pn qs
    (fun b S _ => by simpa using! shadow p hp bad uses dep b S) (fun b S out => by
      refine le_trans (le_of_eq ?_) (pay b S out)
      congr 4
      ext
      simp) univ
  by_contra no
  apply (not_le.mpr avoid)
  apply sum_nonpos
  intro x _
  split
  · next h =>
      exact le_of_not_gt fun hx => no ⟨x,hx,fun b => h b (mem_univ _)⟩
  · exact le_rfl

/-- With L = Λ^C the hypothesis of 'choices' in the manuscript is stronger
than this finite inequality. There is no bound on the arity of an event. -/
theorem exponential_choices (hp : ∀ i, p i ∈ laws (Q i))
    (bad : B → (∀ i, Q i) → Prop) (uses : B → Finset I)
    (dep : ∀ b, Depends (uses b) (bad b)) (nonempty : ∀ b, (uses b).Nonempty)
    {L : ℝ} (large : 1 ≤ L)
    (budget : ∀ i, (∑ b : B, if i ∈ uses b then
      prob p (bad b) * exp ((uses b).card / L) else 0) ≤ 1/(2*L)) :
    ∃ x, 0 < joint p x ∧ ∀ b, ¬ bad b x := by
  have pos : 0 < L := by linarith
  have small : 1/(2*L) ≤ (1:ℝ)/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  apply choices p hp bad uses dep nonempty small
  have eq (n : ℕ) : 2 * (1/(2*L)) * n = (n:ℝ)/L := by field_simp
  simpa only [eq] using budget

end Lovasz.Selection
end

end PartSixChoices

/- Lovasz.EightCharge -/
section PartEightCharge

/-! # The weighted local-lemma cost of a family of pattern events at a single trial -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable (D : Model I)

open Lovasz.Selection Lovasz.Simplified
variable {T : Type*} [Fintype T] {Q : T → Type*} [∀ t, Fintype (Q t)]
  {p : (t : T) → Q t → ℝ} {L A B c : ℝ}

theorem trial_sum (hp : ∀ t, p t ∈ laws (Q t)) (η : T → ℝ)
    (bad : (I → ℝ) → (∀ t, Q t) → Prop) (uses : (I → ℝ) → Finset T)
    (lp : 0 < L) (large : 1 ≤ log L) (floor : L^(-A) ≤ D.δ)
    (b : 1 ≤ B) (cp : 0 ≤ c) (budget : 32*(exponent D.C A + B + 2) ≤ c)
    (penalty : ∀ u ∈ D.patterns, 2 * (∑ t ∈ uses u, η t) ≤ D.Q u)
    (tail : ∀ u ∈ D.patterns, prob p (bad u) ≤ 2 * L^(-(c*D.Q u/16)))
    (t : T) (S : Finset I)
    (touch : ∀ u ∈ D.patterns, t ∈ uses u → ∃ i ∈ S, u i ≠ 0) :
    (∑ u : D.patterns, if t ∈ uses u then
      prob p (bad u) * exp (2 * ∑ j ∈ uses u, η j) else 0) ≤ S.card * L^(-B) := by
  let w (u : I → ℝ) := if t ∈ uses u then
      prob p (bad u) * exp (2 * ∑ j ∈ uses u, η j) else 0
  have pn (u) : 0 ≤ prob p (bad u) := by
    refine sum_nonneg fun x _ => ?_
    split
    · exact joint_pos p hp x
    · exact le_rfl
  suffices ∑ u ∈ D.patterns, w u ≤ S.card * L^(-B) by
    exact (Finset.sum_subtype D.patterns (fun _ => Iff.rfl) w).symm.trans_le this
  apply D.incident_total S w lp large floor b cp budget
  · intro u _
    unfold w
    split
    · exact mul_nonneg (pn u) (exp_pos _).le
    · exact le_rfl
  · intro u hu h
    by_cases e : t ∈ uses u
    · exact touch u hu e
    · simp [w,e] at h
  · intro u hu
    unfold w
    split
    · exact mul_le_mul (tail u hu) (Real.exp_le_exp.mpr (penalty u hu))
        (exp_pos _).le (by positivity)
    · positivity

end Model

end Lovasz.Eight.Pattern
end

end PartEightCharge

/- Lovasz.EightSelect -/
section PartEightSelect

/-! # Simultaneous sign and absolute-value tests in the presence of other exclusions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Eight.Pattern

variable {I : Type} [Fintype I]

namespace Model
variable (D : Model I)

open Lovasz.Selection Lovasz.Simplified
variable {T : Type*} [Fintype T] {Q : T → Type*} [∀ t, Fintype (Q t)]
  {p : (t : T) → Q t → ℝ} {L A B c : ℝ}
variable {R E : Type*} [Fintype R] [Fintype E]

def failure (f : (∀ t, Q t) → I → ℝ → ℝ) (α : ℝ)
    (u : I → ℝ) (x : ∀ t, Q t) := α * (D.Q u - 1) ≤ tested (f x) u

/-- All tests on one family of pairs may be imposed simultaneously.
The other forbidden events can use any of the same trials. -/
theorem simultaneous (hp : ∀ t, p t ∈ laws (Q t)) (η : T → ℝ) (small : ∀ t, η t ≤ 1/2)
    (other : E → (∀ t, Q t) → Prop) (used : E → Finset T)
    (dep : ∀ j, Depends (used j) (other j)) (ne : ∀ j, (used j).Nonempty)
    (f : R → (∀ t, Q t) → I → ℝ → ℝ) (zero : ∀ k x i, f k x i 0 = 0)
    (α : ℝ) (an : 0 ≤ α) (uses : R → (I → ℝ) → Finset T) (pos : R → T → Finset I)
    (reads : ∀ k, ∀ u ∈ D.patterns, Depends (uses k u) (D.failure (f k) α u))
    (nonempty : ∀ k, ∀ u ∈ D.patterns, (uses k u).Nonempty)
    (touch : ∀ k, ∀ u ∈ D.patterns, ∀ t ∈ uses k u, ∃ i ∈ pos k t, u i ≠ 0)
    (lp : 0 < L) (large : 1 ≤ log L) (floor : L^(-A) ≤ D.δ)
    (b : 1 ≤ B) (cp : 0 ≤ c) (budget : 32*(exponent D.C A + B + 2) ≤ c)
    (penalty : ∀ k, ∀ u ∈ D.patterns, 2 * (∑ t ∈ uses k u, η t) ≤ D.Q u)
    (tail : ∀ k, ∀ u ∈ D.patterns, prob p (D.failure (f k) α u) ≤ 2 * L^(-(c*D.Q u/16)))
    (room : ∀ t, (∑ j, if t ∈ used j then
        prob p (other j) * exp (2 * ∑ i ∈ used j, η i) else 0) +
      (∑ k, ((pos k t).card:ℝ) * L^(-B)) ≤ η t) :
    ∃ x, 0 < joint p x ∧ (∀ j, ¬ other j x) ∧ ∀ k u, (∀ i, ternary (u i)) →
      u ≠ 0 → tested (f k x) u ≤ α*(D.Q u-1) := by
  let events (v : R × D.patterns) := D.failure (f v.1) α v.2.val
  let trials (v : R × D.patterns) := uses v.1 v.2.val
  have all := weighted_choices p hp (Sum.elim other events) (Sum.elim used trials)
    (by rintro (j|⟨k,u⟩); exact dep j; exact reads k _ u.property)
    (by rintro (j|⟨k,u⟩); exact ne j; exact nonempty k _ u.property)
    small (by
      intro t
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      refine le_trans (add_le_add le_rfl ?_) (room t)
      exact sum_le_sum fun k _ => D.trial_sum hp η _ (uses k) lp large floor b cp budget
        (penalty k) (tail k) t (pos k t) (fun u hu => touch k u hu t))
  obtain ⟨x,hx,ok⟩ := all
  refine ⟨x,hx,fun j => ok (.inl j),?_⟩
  intro k
  apply D.split_test _ (zero k x) α an
  intro u tri nz hard
  have member := (D.member u).mpr ⟨tri,nz,hard⟩
  exact (lt_of_not_ge (ok (.inr (k,⟨u,member⟩)))).le

end Model

end Lovasz.Eight.Pattern
end

end PartEightSelect

/- Lovasz.NineTest -/
section PartNineTest

/-! # The observations and membership decisions for a single group of endpoint pairs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
open Lovasz.Eight.Pattern Lovasz.Eight.Pattern.Model
variable {I V T : Type} [Fintype I] [Fintype V] [Fintype T]
  {Q : T → Type} [∀ t, Fintype (Q t)] {p : (t : T) → Q t → ℝ}
  {η : T → ℝ} {P : Pairs I V} {Λ e c A B : ℝ}

structure Test (Q : T → Type) (I : Type) where
  Z : Tests Q I
  ell : I → ℝ
  nn : ∀ i, 0 ≤ ell i
  sel : (∀ t, Q t) → Finset I
  check : I → Finset T
  knows : ∀ i, Depends (check i) (fun x => i ∈ sel x)
  separate : ∀ i j, Disjoint (Z.use i) (check j)

namespace Test
variable (Z : Test Q I)

def trials (i : I) := Z.Z.use i ∪ Z.check i

def used (u : I → ℝ) := (support u).biUnion Z.trials

def positions (t : T) := univ.filter fun i => t ∈ Z.trials i

def piece (p : (t : T) → Q t → ℝ) (ψ : ℝ → ℝ) (x : ∀ t, Q t) (i : I) (a : ℝ) :=
  if i ∈ Z.sel x then Z.ell i * ψ a * (Z.Z.obs i x - E p (Z.Z.obs i)) else 0

def coeff (ψ : ℝ → ℝ) (u : I → ℝ) (J : Finset I) (i : I) :=
  if i ∈ J then Z.ell i * ψ (u i) else 0

lemma err (p : (t : T) → Q t → ℝ) (ψ : ℝ → ℝ) (u : I → ℝ) (x : ∀ t, Q t) :
    Z.Z.err p (Z.coeff ψ u (Z.sel x)) x = ∑ i, Z.piece p ψ x i (u i) := by
  rw [Tests.err_eq]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ Z.sel x <;> simp [piece,coeff,h]

omit [Fintype T] [∀ t, Fintype (Q t)] in
lemma touch {u : I → ℝ} {t} (h : t ∈ Z.used u) :
    ∃ i ∈ Z.positions t, u i ≠ 0 := by
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp h
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,ht⟩,(mem_filter.mp hi).2⟩

lemma reads (p : (t : T) → Q t → ℝ) {ψ : ℝ → ℝ} (zero : ψ 0 = 0)
    (D : Model I) (α : ℝ) (u) : Depends (Z.used u) (D.failure (Z.piece p ψ) α u) := by
  intro x y same
  have eq (i) : Z.piece p ψ x i (u i) = Z.piece p ψ y i (u i) := by
    by_cases h : u i = 0
    · simp [piece,h,zero]
    have sub : Z.trials i ⊆ Z.used u := fun _ b =>
      mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,b⟩
    have s : i ∈ Z.sel x ↔ i ∈ Z.sel y := Z.knows i x y
      fun t ht => same t (sub (mem_union_right _ ht))
    have z := Z.Z.reads i x y fun t ht => same t (sub (mem_union_left _ ht))
    simp only [piece,s,z]
  simp only [Model.failure,tested,eq]

end Test

end Lovasz.Nine
end

end PartNineTest

/- Lovasz.NineLoad -/
section PartNineLoad

/-! # From the indicator and membership assumptions to the concentration and local-lemma inputs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
open Lovasz.Eight.Pattern Lovasz.Eight.Pattern.Model
variable {I V T : Type} [Fintype I] [Fintype V] [Fintype T]
  {Q : T → Type} [∀ t, Fintype (Q t)] {p : (t : T) → Q t → ℝ}
  {η : T → ℝ} {P : Pairs I V} {Λ e c A B : ℝ}

namespace Test
variable (Z : Test Q I)

structure Inputs (p : (t : T) → Q t → ℝ) (η : T → ℝ) (P : Pairs I V) (Λ e : ℝ) : Prop where
  pos : ∀ t, 0 ≤ η t
  load : ∀ t, Z.Z.load Z.ell t ≤ e^2/log Λ
  mean : ∀ i, Z.ell i * E p (Z.Z.obs i) ≤ P.μ i
  incidence : ∀ i, 2 * (∑ t ∈ Z.trials i, η t) ≤ P.μ i

variable {Z : Test Q I} {ψ : ℝ → ℝ} {u : I → ℝ} {D : Model I}

lemma shape (form : ∀ x, |ψ x| = |x|) {x} (tri : ternary x) :
    |ψ x| = x^2 ∧ |ψ x| ≤ 1 := by
  rw [form]
  rcases tri with rfl|rfl|rfl <;> norm_num

lemma Inputs.load_bound (h : Z.Inputs p η P Λ e)
    (form : ∀ x, |ψ x| = |x|) (tri : ∀ i, ternary (u i)) (J : Finset I) (t) :
    Z.Z.load (Z.coeff ψ u J) t ≤ e^2/log Λ := by
  refine le_trans (sum_le_sum fun i _ => ?_) (h.load t)
  by_cases hi : i ∈ J
  · rw [coeff,ite_eq_left hi,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (shape form (tri i)).2
  · simp [coeff,hi]

lemma Inputs.mass_bound (h : Z.Inputs p η P Λ e)
    (form : ∀ x, |ψ x| = |x|) (tri : ∀ i, ternary (u i)) (J : Finset I) :
    Z.Z.mass p (Z.coeff ψ u J) ≤ P.weight u := by
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ J
  · rw [coeff,ite_eq_left hi,abs_mul,abs_of_nonneg (Z.nn i),(shape form (tri i)).1,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h.mean i) (sq_nonneg _)
  · rw [coeff,ite_eq_right hi,abs_zero,zero_mul]
    exact mul_nonneg (P.nn i) (sq_nonneg _)

lemma Inputs.penalty (h : Z.Inputs p η P Λ e) (tri : ∀ i, ternary (u i)) :
    2 * (∑ t ∈ Z.used u, η t) ≤ P.weight u := by
  let a (i : I) (t : T) := if t ∈ Z.trials i then η t else 0
  have cover (t) (ht : t ∈ Z.used u) : η t ≤ ∑ i ∈ support u, a i t := by
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ht
    have nn (k) (_ : k ∈ support u) : 0 ≤ a k t := by
      unfold a; split; exact h.pos t; exact le_rfl
    exact (show η t = a i t by simp [a,hit]).trans_le (single_le_sum nn hi)
  have upper (i) (hi : i ∈ support u) :
      2 * (∑ t ∈ Z.used u, a i t) ≤ P.μ i * u i^2 := by
    have eq : u i^2 = 1 := by
      have nz : u i ≠ 0 := (mem_filter.mp hi).2
      rcases tri i with l|l|l
      · norm_num [l]
      · contradiction
      · norm_num [l]
    rw [eq,mul_one]
    refine le_trans ?_ (h.incidence i)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold a
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ m => (mem_filter.mp m).2) (fun t _ _ => h.pos t)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum cover) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [sum_comm,mul_sum]
  exact (sum_le_sum upper).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => mul_nonneg (P.nn i) (sq_nonneg _)))

end Test

end Lovasz.Nine
end

end PartNineLoad

/- Lovasz.NineGuarantee -/
section PartNineGuarantee

/-! # Choosing one outcome for tests on different coordinate sets with a common trial law -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Simplified Lovasz.Selection
variable {T : Type} [Fintype T] {Q : T → Type} [∀ i, Fintype (Q i)]

def Guaranteed (p : (i : T) → Q i → ℝ) (η : T → ℝ) (cost : T → ℝ)
    (good : (∀ i, Q i) → Prop) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (U : B → Finset T) (F : B → (∀ i, Q i) → Prop),
    (∀ b, Depends (U b) (F b)) ∧ (∀ b, (U b).Nonempty) ∧
    (∀ t, (∑ b, if t ∈ U b then prob p (F b) * exp (2 * ∑ j ∈ U b, η j) else 0)
      ≤ cost t) ∧ ∀ x, (∀ b, ¬ F b x) → good x

namespace Guaranteed
variable {p : (i : T) → Q i → ℝ} {η c d : T → ℝ} {P R : (∀ i, Q i) → Prop}

theorem realize (h : Guaranteed p η c P) (hp : ∀ i, p i ∈ laws (Q i))
    (small : ∀ i, η i ≤ 1/2) (cap : ∀ i, c i ≤ η i) :
    ∃ x, 0 < joint p x ∧ P x := by
  obtain ⟨J,ft,U,F,dep,ne,pay,get⟩ := h
  obtain ⟨x,pos,ok⟩ := weighted_choices p hp F U dep ne small (fun i => (pay i).trans (cap i))
  exact ⟨x,pos,get x ok⟩

lemma weaken (h : Guaranteed p η c P) (pay : ∀ i, c i ≤ d i) (imp : ∀ x, P x → R x) :
    Guaranteed p η d R := by
  obtain ⟨J,ft,U,F,dep,ne,v,get⟩ := h
  exact ⟨J,ft,U,F,dep,ne,fun i => (v i).trans (pay i),fun x o => imp x (get x o)⟩

theorem combine (h : Guaranteed p η c P) (g : Guaranteed p η d R) :
    Guaranteed p η (fun i => c i + d i) (fun x => P x ∧ R x) := by
  obtain ⟨J,fj,U,F,u,m,a,s⟩ := h
  obtain ⟨K,fk,V,G,v,n,b,t⟩ := g
  refine ⟨J ⊕ K,inferInstance,Sum.elim U V,Sum.elim F G,?_,?_,?_,?_⟩
  · rintro (j|k)
    · exact u j
    · exact v k
  · rintro (j|k)
    · exact m j
    · exact n k
  · intro i
    rw [Fintype.sum_sum_type]
    exact add_le_add (a i) (b i)
  · intro x ok
    exact ⟨s x fun j => ok (.inl j),t x fun k => ok (.inr k)⟩

theorem family {K : Type*} (S : Finset K) (pay : K → T → ℝ) (good : K → (∀ i, Q i) → Prop)
    (h : ∀ j, Guaranteed p η (pay j) (good j)) :
    Guaranteed p η (fun i => ∑ j ∈ S, pay j i) (fun x => ∀ j ∈ S, good j x) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Empty,inferInstance,fun _ => ∅,fun _ _ => False,by simp,by simp,by simp,by simp⟩
  | @insert j S out ih =>
    exact ((h j).combine ih).weaken (fun i => by rw [sum_insert out])
      fun x ok k hk => by
        rcases mem_insert.mp hk with rfl|mem
        · exact ok.1
        · exact ok.2 _ mem

end Guaranteed

end Lovasz.Nine
end

end PartNineGuarantee

/- Lovasz.NineEmpty -/
section PartNineEmpty

/-! # Discarding failure events that read no trial -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Simplified Lovasz.Selection
variable {T B : Type} [Fintype T] [Fintype B] {Q : T → Type} [∀ i, Fintype (Q i)]
  {p : (i : T) → Q i → ℝ}

theorem Guaranteed.allow_empty (hp : ∀ t, p t ∈ laws (Q t)) (η c : T → ℝ)
    (U : B → Finset T) (F : B → (∀ i, Q i) → Prop)
    (dep : ∀ b, Depends (U b) (F b))
    (rare : ∀ b, prob p (F b) < 1)
    (pay : ∀ t, (∑ b, if t ∈ U b then prob p (F b) * exp (2 * ∑ j ∈ U b, η j) else 0)
      ≤ c t) : Guaranteed p η c (fun x => ∀ b, ¬ F b x) := by
  let S := univ.filter fun b => (U b).Nonempty
  refine ⟨S,inferInstance,fun b => U b.val,fun b => F b.val,
    fun b => dep _,fun b => (mem_filter.mp b.property).2,?_,?_⟩
  · intro t
    let w (b : B) := if t ∈ U b then prob p (F b) * exp (2 * ∑ j ∈ U b, η j) else 0
    refine (sum_subtype S (fun _ => Iff.rfl) w).symm.trans_le ?_
    refine le_trans (le_of_eq (sum_subset (subset_univ S) ?_)) (pay t)
    intro b _ out
    have h : t ∉ U b := fun ht => out (mem_filter.mpr ⟨mem_univ _,⟨t,ht⟩⟩)
    simp [w,h]
  intro x ok b bad
  by_cases h : (U b).Nonempty
  · exact ok ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩⟩ bad
  have all (y) : F b y := (dep b x y fun t ht => False.elim (h ⟨t,ht⟩)).mp bad
  have one : prob p (F b) = 1 := by simp [prob,all,joint_total p hp]
  exact (rare b).ne one

end Lovasz.Nine
end

end PartNineEmpty

/- Lovasz.NineFailure -/
section PartNineFailure

/-! # The probability of a failed hard pattern test, including a random sublist -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
open Lovasz.Eight.Pattern Lovasz.Eight.Pattern.Model
variable {I V T : Type} [Fintype I] [Fintype V] [Fintype T]
  {Q : T → Type} [∀ t, Fintype (Q t)] {p : (t : T) → Q t → ℝ}
  {η : T → ℝ} {P : Pairs I V} {Λ e c A B : ℝ}

structure Rates (Λ e c A B : ℝ) : Prop where
  lp : 0 < Λ
  big : 1 ≤ log Λ
  ep : 0 < e
  cp : 0 < c
  small : c*e ≤ 1
  b : 1 ≤ B
  large : 32 ≤ c^2
  budget : 32*(exponent 33 A + B + 2) ≤ c^2/2

lemma Rates.rare (r : Rates Λ e c A B) {K : ℝ} (two : 2 ≤ K) :
    2*Λ^(-(c^2*K/32)) < 1 := by
  have lp := r.lp
  have k : 2 ≤ c^2*K/32 := by
    linarith only [mul_le_mul_of_nonneg_right r.large (show 0 ≤ K by linarith),two]
  rw [Real.rpow_def_of_pos lp,mul_neg,Real.exp_neg,← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _),one_mul]
  linarith only [Real.add_one_le_exp (log Λ * (c^2*K/32)), k,
    mul_le_mul_of_nonneg_right r.big (show 0 ≤ c^2*K/32 by linarith)]

lemma hard_two {D : Model I} {u : I → ℝ} (h : u ∈ D.patterns) : 2 ≤ D.Q u := by
  have ne := ((D.member u).mp h).2.1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact (D.change_root u h i hi).two

namespace Test

variable {Z : Test Q I} {ψ : ℝ → ℝ} {D : Model I}

theorem Inputs.failure_bound (h : Z.Inputs p η P Λ e)
    (hp : ∀ t, p t ∈ laws (Q t)) (r : Rates Λ e c A B) (ctrl : Cost.Control P D)
    (form : ∀ x, |ψ x| = |x|) (u) (hu : u ∈ D.patterns) :
    prob p (D.failure (Z.piece p ψ) (c*e) u) ≤ 2 * Λ^(-(c^2*D.Q u/32)) := by
  let S := univ.biUnion Z.check
  have sel (x y) (same : ∀ t ∈ S, x t = y t) : Z.sel x = Z.sel y := by
    ext i
    exact Z.knows i x y fun t ht => same t (mem_biUnion.mpr ⟨i,mem_univ _,ht⟩)
  have sep (i t) (ht : t ∈ Z.Z.use i) : t ∉ S := by
    intro m
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp m
    exact disjoint_left.mp (Z.separate i j) ht hj
  have tri := ((D.member u).mp hu).1
  have mass : P.weight u ≤ D.Q u := by
    linarith only [ctrl.2.1 u D.root,sq_nonneg (u D.root)]
  have res := sublist Z.Z hp S Z.sel (Z.coeff ψ u) sel sep r.lp
    (zero_lt_one.trans_le r.big) r.ep r.cp r.small (hard_two hu)
    (h.load_bound form tri) (fun j => (h.mass_bound form tri j).trans mass)
  change prob p (fun x => c*e*(D.Q u-1) ≤ |∑ i, Z.piece p ψ x i (u i)|) ≤ _
  simpa only [err] using res

end Test

end Lovasz.Nine
end

end PartNineFailure

/- Lovasz.NinePattern -/
section PartNinePattern

/-! # Simultaneous pattern tests from the actual indicators and their membership rules -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
open Lovasz.Eight.Pattern Lovasz.Eight.Pattern.Model
variable {I V T : Type} [Fintype I] [Fintype V] [Fintype T]
  {Q : T → Type} [∀ t, Fintype (Q t)] {p : (t : T) → Q t → ℝ}
  {η : T → ℝ} {P : Pairs I V} {Λ e c A B : ℝ}

namespace Test
variable (Z : Test Q I)

def price (Λ B : ℝ) (t : T) := ((Z.positions t).card:ℝ) * Λ^(-B)

variable {Z : Test Q I} {ψ : ℝ → ℝ} {D : Model I}

theorem Inputs.patterns (h : Z.Inputs p η P Λ e)
    (hp : ∀ t, p t ∈ laws (Q t)) (r : Rates Λ e c A B) (ctrl : Cost.Control P D)
    (floor : Λ^(-A) ≤ D.δ) (form : ∀ x, |ψ x| = |x|) :
    Guaranteed p η (Z.price Λ B)
      (fun x => ∀ u, (∀ i, ternary (u i)) → tested (Z.piece p ψ x) u ≤ c*e*D.Q u) := by
  have zero : ψ 0 = 0 := abs_eq_zero.mp ((form 0).trans abs_zero)
  let fail := D.failure (Z.piece p ψ) (c*e)
  have tail (u) (hu : u ∈ D.patterns) := h.failure_bound hp r ctrl form u hu
  have pay (t : T) :
      (∑ u : D.patterns, if t ∈ Z.used u then prob p (fail u) *
        exp (2 * ∑ j ∈ Z.used u, η j) else 0) ≤ Z.price Λ B t := by
    have budget : 32*(exponent D.C A + B + 2) ≤ c^2/2 := by
      rw [ctrl.2.2]; exact r.budget
    refine D.trial_sum hp η fail Z.used r.lp r.big floor r.b
      (by positivity) budget ?_ ?_ t (Z.positions t) (fun _ _ hit => Z.touch hit)
    · intro u hu
      refine (h.penalty ((D.member u).mp hu).1).trans ?_
      linarith only [ctrl.2.1 u D.root,sq_nonneg (u D.root)]
    · intro u hu
      rw [show c^2/2*D.Q u/16 = c^2*D.Q u/32 by ring]
      exact tail u hu
  have G := Guaranteed.allow_empty hp η (Z.price Λ B)
    (fun u : D.patterns => Z.used u) (fun u => fail u)
    (fun u => Z.reads p zero D _ _) (fun u => (tail _ u.property).trans_lt
      (r.rare (hard_two u.property))) pay
  refine G.weaken (fun _ => le_rfl) ?_
  intro x ok u tri
  have z (i) : Z.piece p ψ x i 0 = 0 := by simp [piece,zero]
  by_cases nz : u = 0
  · subst u
    simp [tested,z]
  have pos := mul_nonneg r.cp.le r.ep.le
  refine (D.split_test _ z _ pos ?_ u tri nz).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ zero_le_one) pos)
  intro v tern ne hard
  have mem := (D.member v).mpr ⟨tern,ne,hard⟩
  exact (lt_of_not_ge (ok ⟨v,mem⟩)).le

end Test

end Lovasz.Nine
end

end PartNinePattern

/- Lovasz.NineCuts -/
section PartNineCuts

/-! # Returning from arbitrary ternary patterns to binary cuts for one group of pairs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
open Lovasz.Eight.Pattern Lovasz.Eight.Pattern.Model
variable {I V T : Type} [Fintype I] [Fintype V] [Fintype T]
  {Q : T → Type} [∀ t, Fintype (Q t)] {p : (t : T) → Q t → ℝ}
  {η : T → ℝ} {P : Pairs I V} {Λ e c A B : ℝ}

namespace Test
variable (Z : Test Q I)

open Lovasz.Orientation

def deviation (p : (t : T) → Q t → ℝ) (P : Pairs I V)
    (ψ : ℝ → ℝ) (x : ∀ t, Q t) (F : V → ℝ) :=
  ∑ i ∈ Z.sel x, Z.ell i * (Z.Z.obs i x - E p (Z.Z.obs i)) * ψ (P.grad F i)

def allowance (P : Pairs I V) (F : V → ℝ) :=
  P.weight (P.grad F) + 32*(P.τ * P.W.energy F + Cost.residual P F)

def Cut (p : (t : T) → Q t → ℝ) (P : Pairs I V)
    (ψ : ℝ → ℝ) (α : ℝ) (x : ∀ t, Q t) :=
  ∀ F, Binary F → |Z.deviation p P ψ x F| ≤ α * allowance P F

lemma deviation_eq (p : (t : T) → Q t → ℝ) (P : Pairs I V) (ψ : ℝ → ℝ)
    (x : ∀ t, Q t) (F : V → ℝ) :
    |Z.deviation p P ψ x F| = tested (Z.piece p ψ x) (P.grad F) := by
  unfold deviation tested piece
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype I] in
lemma ternary_grad (P : Pairs I V) {F} (b : Binary F) (i : I) : ternary (P.grad F i) := by
  rcases b (P.a i) with h|h <;> rcases b (P.b i) with k|k <;>
    norm_num [Pairs.grad,h,k,ternary]

variable {Z : Test Q I}

theorem Inputs.cuts (h : Z.Inputs p η P Λ e) (hp : ∀ t, p t ∈ laws (Q t))
    (r : Rates Λ e c A B) (g : Cost.Smooth P) (low : ∀ i, Λ^(-A) ≤ P.μ i)
    {ψ : ℝ → ℝ} (form : ∀ x, |ψ x| = |x|) :
    Guaranteed p η (Z.price Λ B) (Z.Cut p P ψ (c*e)) := by
  have pos := mul_nonneg r.cp.le r.ep.le
  have lp := r.lp
  cases isEmpty_or_nonempty I with
  | inl empty =>
    refine ⟨Empty,inferInstance,fun _ => ∅,fun _ _ => False,by simp,by simp,?_,?_⟩
    · intro t
      simp only [sum_empty,Finset.univ_eq_empty]
      unfold price
      positivity
    · intro x _ F _
      have w := P.weight_nn (P.grad F)
      have b := Cost.residual_nn P F
      have e := mul_nonneg P.pos.le (P.W.energy_nonneg F)
      rw [deviation_eq]
      simp only [tested,Finset.univ_eq_empty,sum_empty,abs_zero]
      exact mul_nonneg pos (add_nonneg w (mul_nonneg (by norm_num) (add_nonneg e b)))
  | inr ne =>
    obtain ⟨i⟩ := ne
    obtain ⟨D,_,delta,_,ctrl⟩ := Cost.make_model P g i (by positivity) low (le_refl 2)
    refine (h.patterns hp r ctrl delta.ge form).weaken (fun t => le_rfl) ?_
    intro x all F bin
    rw [deviation_eq]
    exact (all _ (ternary_grad P bin)).trans
      (mul_le_mul_of_nonneg_left (Cost.gradient P ctrl F) pos)

theorem Inputs.both (h : Z.Inputs p η P Λ e) (hp : ∀ t, p t ∈ laws (Q t))
    (r : Rates Λ e c A B) (g : Cost.Smooth P) (low : ∀ i, Λ^(-A) ≤ P.μ i) :
    Guaranteed p η (fun t => 2 * Z.price Λ B t)
      (fun x => Z.Cut p P id (c*e) x ∧ Z.Cut p P abs (c*e) x) := by
  exact ((h.cuts hp r g low (ψ := id) (fun _ => rfl)).combine
    (h.cuts hp r g low (ψ := abs) abs_abs)).weaken
    (fun t => (two_mul _).symm.le) (fun _ ok => ok)

end Test

end Lovasz.Nine
end

end PartNineCuts

/- Lovasz.Coins -/
section PartCoins

/-! # Selecting columns by independent, possibly deterministic, Bernoulli choices -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Sample

open Real Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {X B : Type} [Fintype X] [Fintype B] {p : X → ℝ}

namespace Draw

def Valid (p : X → ℝ) := ∀ x, 0 ≤ p x ∧ p x ≤ 1
def coin (p : X → ℝ) (j : X) (b : Bool) := if b then p j else 1-p j
def selected (x : X → Bool) := univ.filter fun j => x j = true
def pick (b : Bool) : ℝ := if b then 1 else 0

omit [Fintype X] in
lemma law (hp : Valid p) (j : X) : coin p j ∈ laws Bool := by
  constructor
  · rintro (_|_)
    · exact sub_nonneg.mpr (hp j).2
    · exact (hp j).1
  · simp [coin]

lemma product_E (p : X → ℝ) (v : X → Bool → ℝ) :
    E (coin p) (fun x => ∏ j, v j (x j)) =
      ∏ j, (p j*v j true + (1-p j)*v j false) := by
  unfold E joint
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b => coin p j b * v j b)]
  simp [coin]

lemma pick_E (p : X → ℝ) (j : X) :
    E (coin p) (fun x => pick (x j)) = p j := by
  let v := fun k (b : Bool) => if k = j then pick b else 1
  have eq (x : X → Bool) : (∏ k, v k (x k)) = pick (x j) := by simp [v]
  have factor (k : X) : p k*v k true + (1-p k)*v k false = if k = j then p k else 1 := by
    by_cases h : k = j <;> simp [v,h,pick]
  have w := product_E p v
  simp only [eq,factor] at w
  simpa using w

lemma card_E (p : X → ℝ) :
    E (coin p) (fun x => ((selected x).card:ℝ)) = ∑ j, p j := by
  have eq (x : X → Bool) : ((selected x).card:ℝ) = ∑ j, pick (x j) := by simp [selected,pick]
  simp only [eq,E_sum,pick_E p]

def mean (p v : X → ℝ) := ∑ j, p j * v j
def noise (p v : X → ℝ) (x : X → Bool) := ∑ j, v j * (pick (x j) - p j)
def variance (p v : X → ℝ) := ∑ j, p j * (1-p j) * (v j)^2

lemma variance_nn (hp : Valid p) (v : X → ℝ) : 0 ≤ variance p v :=
  sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp j).1 (sub_nonneg.mpr (hp j).2)) (sq_nonneg _)

lemma noise_eq (p v : X → ℝ) (x : X → Bool) :
    noise p v x = (∑ j ∈ selected x, v j) - mean p v := by
  have eq (j : X) : v j * (pick (x j) - p j) =
      (if x j then v j else 0) - p j*v j := by
    cases x j <;> simp [pick] <;> ring
  simp only [noise,eq,sum_sub_distrib,selected,sum_filter,mean]

lemma total_variance (hp : Valid p) (v : B → X → ℝ) {Q : ℝ}
    (col : ∀ j, ∑ b, (v b j)^2 ≤ Q^2) :
    ∑ b, variance p (v b) ≤ Q^2 * ∑ j, p j := by
  unfold variance
  rw [sum_comm,mul_comm,Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul (mul_le_of_le_one_right (hp j).1 (sub_le_self _ (hp j).1))
    (col j) (sum_nonneg fun _ _ => sq_nonneg _) (hp j).1

end Draw

end Lovasz.Sample
end

end PartCoins

/- Lovasz.Minimum -/
section PartMinimum

/-! # Minimum weighted Euclidean flow and its dual formula (Section 2) -/


noncomputable section
namespace Lovasz.Orientation
variable {V E : Type*} [Fintype E] (A : Orientation V E)

def cost (J l : E → ℝ) := ∑ e, (l e) ^ 2 / J e

def flowNorm (J l : E → ℝ) := Real.sqrt (cost J l)

lemma cost_nonneg {J : E → ℝ} (pos : ∀ e, 0 < J e) (l : E → ℝ) :
    0 ≤ cost J l := Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (pos e).le

lemma cost_current {J : E → ℝ} (pos : ∀ e, 0 < J e) (p : V → ℝ) :
    cost J (A.current J p) = A.energy J p := by
  apply Finset.sum_congr rfl
  intro e _
  rw [current_apply]
  have he := (pos e).ne'
  field_simp

lemma cost_zero_iff {J : E → ℝ} (pos : ∀ e, 0 < J e) (l : E → ℝ) :
    cost J l = 0 ↔ l = 0 := by
  constructor
  · intro hz
    ext e
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      div_nonneg (sq_nonneg (l i)) (pos i).le)).mp hz e (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h).resolve_right (pos e).ne')
  · rintro rfl
    simp [cost]

variable [Fintype V]

/-- Orthogonality to all divergence-free perturbations, in squared norms. -/
theorem pythagoras {J : E → ℝ} (pos : ∀ e, 0 < J e)
    {l : E → ℝ} {p : V → ℝ} (same : A.div l = A.lap J p) :
    cost J (l - A.current J p) + cost J (A.current J p) = cost J l := by
  have eq : ∑ e, l e * A.grad p e = A.energy J p := by
    rw [← A.pair, same, A.lap_energy]
  have sqcost : cost J (l - A.current J p) =
      cost J l - 2 * (∑ e, l e * A.grad p e) + A.energy J p := by
    unfold cost energy
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [Pi.sub_apply, current_apply]
    have he := (pos e).ne'
    field_simp
    ring
  rw [sqcost, eq, A.cost_current pos]
  ring

/-- The minimum is strict for every other flow with the same divergence. -/
theorem strict_min {J : E → ℝ} (pos : ∀ e, 0 < J e)
    {l : E → ℝ} {p : V → ℝ} (same : A.div l = A.lap J p) (ne : l ≠ A.current J p) :
    flowNorm J (A.current J p) < flowNorm J l := by
  have hp : 0 < cost J (l - A.current J p) :=
    lt_of_le_of_ne (cost_nonneg pos _) (Ne.symm (mt (cost_zero_iff pos _).mp (sub_ne_zero.mpr ne)))
  apply Real.sqrt_lt_sqrt (cost_nonneg pos _)
  linarith only [A.pythagoras pos same, hp]

def tests (J : E → ℝ) (h : V → ℝ) : Set ℝ :=
  {y | ∃ f : V → ℝ, 0 < A.energy J f ∧
    |∑ x, h x * f x| / Real.sqrt (A.energy J f) = y}

/-- Cauchy-Schwarz in weighted coordinates. -/
theorem test_le {J : E → ℝ} (pos : ∀ e, 0 < J e) (l : E → ℝ) :
    ∀ y ∈ A.tests J (A.div l), y ≤ flowNorm J l := by
  rintro y ⟨f, hf, rfl⟩
  rw [A.pair, div_le_iff₀ (Real.sqrt_pos.mpr hf), flowNorm, ← Real.sqrt_mul (cost_nonneg pos _),
    ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun e _ => div_nonneg (sq_nonneg (l e)) (pos e).le)
    (fun e _ => mul_nonneg (pos e).le (sq_nonneg (A.grad f e))) ?_
  intro e _
  have he := (pos e).ne'
  apply le_of_eq
  field_simp

/-- Equality is attained by the potential for a nonzero flow. In the
zero case all tests vanish, including the empty-family convention in ℝ. -/
theorem dual_norm {J : E → ℝ} (pos : ∀ e, 0 < J e) (p : V → ℝ) :
    flowNorm J (A.current J p) = sSup (A.tests J (A.lap J p)) := by
  have ub : ∀ y ∈ A.tests J (A.lap J p), y ≤ flowNorm J (A.current J p) :=
    A.test_le pos (A.current J p)
  rw [flowNorm, A.cost_current pos] at ub ⊢
  rcases (A.energy_nonneg pos p).eq_or_lt with zero | positive
  · rw [← zero, Real.sqrt_zero] at ub ⊢
    rcases (A.tests J (A.lap J p)).eq_empty_or_nonempty with empty | ne
    · rw [empty, Real.sSup_empty]
    obtain ⟨y, hy⟩ := ne
    have nn : 0 ≤ y := by
      obtain ⟨f, _, rfl⟩ := hy
      exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    exact le_antisymm (nn.trans (le_csSup ⟨0, ub⟩ hy)) (csSup_le ⟨y, hy⟩ ub)
  · have attains : Real.sqrt (A.energy J p) ∈ A.tests J (A.lap J p) := by
      refine ⟨p, positive, ?_⟩
      rw [A.lap_energy, abs_of_pos positive, Real.div_sqrt]
    exact le_antisymm (le_csSup ⟨_, ub⟩ attains) (csSup_le ⟨_, attains⟩ ub)

/-- Second part of the lemma labelled flow. A single linear map supplies
the unique minimum-norm solution for every balanced demand. -/
theorem minimum_flow {J : E → ℝ} (pos : ∀ e, 0 < J e) (conn : A.Connected) :
    ∃ R : (V → ℝ) →ₗ[ℝ] (E → ℝ), ∀ h : V → ℝ, ∑ x, h x = 0 →
      A.div (R h) = h ∧
      (∀ l, A.div l = h → l ≠ R h → flowNorm J (R h) < flowNorm J l) ∧
      flowNorm J (R h) = sSup (A.tests J h) := by
  obtain ⟨P, solve⟩ := A.linear_potential pos conn
  refine ⟨(A.current J).comp P, fun h bal => ⟨solve h bal, ?_, ?_⟩⟩
  · intro l hl ne
    exact A.strict_min pos (hl.trans (solve h bal).symm) ne
  · have eq := A.dual_norm pos (P h)
    rw [solve h bal] at eq
    exact eq

end Lovasz.Orientation
end

end PartMinimum

/- Lovasz.CutBalance -/
section PartCutBalance

/-! # Linear vector tests for cut balance

Given the unweighted comparison graph H₀, one linear map works for all
demands and all rounds. The construction of H₀ by simultaneous rounding
remains separate. The parameters a and b are the two comparison factors.
-/


noncomputable section
open Finset
namespace Lovasz.Orientation
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] (A : Orientation V E)

/-- The binary inequality implies the corresponding variation inequality
for all real tests, by applying the binary criterion once. -/
theorem variation_of_cuts (J : E → ℝ) (jn : ∀ e, 0 ≤ J e)
    {ρ : ℝ} (rn : 0 ≤ ρ) (h : V → ℝ)
    (cut : ∀ f, Binary f → |∑ x, h x * f x| ≤ ρ * A.energy J f) (q : V → ℝ) :
    |∑ x, h x * q x| ≤ ρ * ∑ e, J e * |A.grad q e| := by
  obtain ⟨l,dl,c⟩ := (A.cut_criterion h J ρ jn rn).mpr cut
  rw [← dl,A.pair,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (c e) (abs_nonneg _)

/-- Squared Euclidean norm ≤ η²/a for every balanced demand of dual
norm ≤ η. A coordinate bound τ after rounding costs at most bτ on cuts. -/
theorem cut_representation (J : E → ℝ) (B : Orientation V F) (conn : B.Connected)
    {a b : ℝ} (ap : 0 < a)
    (lower : ∀ f, a * A.energy J f ≤ B.energy (fun _ => 1) f)
    (upper : ∀ f, B.energy (fun _ => 1) f ≤ b * A.energy J f) :
    ∃ M : (V → ℝ) →ₗ[ℝ] (F → ℝ), ∀ h : V → ℝ, ∑ x, h x = 0 →
      B.div (M h) = h ∧
      (∀ η : ℝ, (∀ f, (∑ x, h x * f x)^2 ≤ η^2 * A.energy J f) →
        (∑ e, (M h e)^2) ≤ η^2 / a) ∧
      (∀ τ : ℝ, 0 ≤ τ → (∀ e, |M h e| ≤ τ) → ∀ f, Binary f →
        |∑ x, h x * f x| ≤ τ*b*A.energy J f) := by
  let one : F → ℝ := fun _ => 1
  have pos : ∀ e, 0 < one e := fun _ => zero_lt_one
  obtain ⟨P,solve⟩ := B.linear_potential pos conn
  let M := (B.current one).comp P
  refine ⟨M,fun h bal => ?_⟩
  have dv : B.div (M h) = h := solve h bal
  refine ⟨dv,?_,?_⟩
  · intro η test
    have eq : ∑ e, (M h e)^2 = B.energy one (P h) := by
      simp [M,energy,one]
    have inner : ∑ x, h x * P h x = B.energy one (P h) := by
      simpa only [solve h bal] using B.lap_energy one (P h)
    have htest := test (P h)
    rw [inner] at htest
    rw [eq,le_div_iff₀ ap]
    obtain hz|hp := (B.energy_nonneg pos (P h)).eq_or_lt
    · rw [← hz,zero_mul]
      exact sq_nonneg _
    apply le_of_mul_le_mul_right _ hp
    have lo := mul_le_mul_of_nonneg_left (lower (P h)) (sq_nonneg η)
    have t := mul_le_mul_of_nonneg_right htest ap.le
    change η^2 * (a * A.energy J (P h)) ≤ η^2 * B.energy one (P h) at lo
    linarith only [t,lo]
  · intro τ tn cap f bin
    have cut := (B.cut_criterion h one τ (fun _ => zero_le_one) tn).mp
      ⟨M h,dv,fun e => by simpa [one] using cap e⟩ f bin
    rw [mul_assoc]
    exact cut.trans (mul_le_mul_of_nonneg_left (upper f) tn)

end Lovasz.Orientation
end

end PartCutBalance

/- Lovasz.ThinDegrees -/
section PartThinDegrees

/-! # Degree correction after selecting a thin graph -/


noncomputable section
open Finset
namespace Lovasz.Orientation
variable {V E : Type*} [Fintype V] [Fintype E] (A : Orientation V E)

/-- H is the selected binary weighting. It need not be connected.
A comparison factor K/2 and cut error r yield a relative correction 2r/K.
Selection of H with these tests remains an input. -/
theorem thin_degrees {σ : V → ℝ} (sh : A.Shores σ) (J H : E → ℝ)
    (bin : Binary H) {K r : ℝ} (kp : 0 < K) (rn : 0 ≤ r) (small : 2*r < K)
    (lower : ∀ f, Binary f → K/2 * A.energy J f ≤ A.energy H f)
    (cuts : ∀ f, Binary f →
      |∑ x, A.div (H - K • J) x * f x| ≤ r * A.energy J f) :
    ∃ W : E → ℝ, A.mass W = A.mass J ∧ (∀ e, 0 ≤ W e) ∧
      (∀ e, 0 < W e ↔ H e = 1) ∧
      (∀ e, (1-2*r/K)*H e/K ≤ W e ∧ W e ≤ (1+2*r/K)*H e/K) := by
  have nn (e : E) : 0 ≤ H e := by rcases bin e with h|h <;> simp [h]
  have dn : 0 ≤ 2*r/K := by positivity
  have ds : 2*r/K < 1 := (div_lt_one kp).mpr small
  let target := fun x => K * A.mass J x
  have test (f : V → ℝ) (hf : Binary f) :
      |∑ x, σ x * (target x - A.mass H x) * f x| ≤ 2*r/K * A.energy H f := by
    have eq (x : V) : σ x * (target x - A.mass H x) = -A.div (H - K • J) x := by
      rw [A.div_mass sh]
      have sub : A.mass (H - K • J) x = A.mass H x - K * A.mass J x := by
        simp [mass,sub_mul,sum_sub_distrib,Finset.mul_sum,mul_assoc]
      rw [sub]
      unfold target
      ring
    simp_rw [eq,neg_mul,sum_neg_distrib,abs_neg]
    refine (cuts f hf).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (lower f hf) dn))
    exact le_of_eq (by field_simp)
  obtain ⟨W,m,b,wn,supp⟩ := A.correct_degrees sh H target nn dn ds test
  refine ⟨fun e => W e / K,?_,fun e => div_nonneg (wn e) kp.le,?_,?_⟩
  · ext x
    have eq : A.mass (fun e => W e / K) x = A.mass W x / K := by
      simp only [mass,div_eq_mul_inv,Finset.sum_mul]
      exact sum_congr rfl (fun e _ => by ring)
    rw [eq,m]
    exact mul_div_cancel_left₀ _ kp.ne'
  · intro e
    rw [div_pos_iff_of_pos_right kp,supp]
    rcases bin e with h|h <;> norm_num [h]
  · exact fun e => ⟨div_le_div_of_nonneg_right (b e).1 kp.le,
      div_le_div_of_nonneg_right (b e).2 kp.le⟩

end Lovasz.Orientation
end

end PartThinDegrees

/- Lovasz.DirectedCut -/
section PartDirectedCut

/-! # Recovering both errors from directed cuts

Only the forward crossing error is assumed. The second estimate comes
from testing the same selection against the complementary cut.
-/


noncomputable section
open Finset
namespace Lovasz.Orientation
variable {V E : Type*} (A : Orientation V E) [Fintype E]

def forward (l : E → ℝ) (f : V → ℝ) :=
  ∑ e, if f (A.head e) < f (A.tail e) then l e else 0

def opposite (f : V → ℝ) (x : V) := 1-f x

lemma complement_binary {f : V → ℝ} (bin : Binary f) : Binary (opposite f) := by
  intro x
  rcases bin x with h|h <;> simp [opposite,h]

lemma cross_add (l : E → ℝ) {f : V → ℝ} (bin : Binary f) :
    A.forward l f + A.forward l (opposite f) = A.energy l f := by
  unfold forward energy
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases bin (A.tail e) with ht|ht <;> rcases bin (A.head e) with hh|hh <;>
    norm_num [opposite,grad,ht,hh]

lemma cross_sub [Fintype V] (l : E → ℝ) {f : V → ℝ} (bin : Binary f) :
    A.forward l f - A.forward l (opposite f) = ∑ x, A.div l x * f x := by
  rw [A.pair]
  unfold forward
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases bin (A.tail e) with ht|ht <;> rcases bin (A.head e) with hh|hh <;>
    norm_num [opposite,grad,ht,hh]

variable [Fintype V]

theorem directed_errors (X H : E → ℝ) {k r : ℝ}
    (test : ∀ f, Binary f → |A.forward (H-k • X) f| ≤ r * A.energy X f)
    (f : V → ℝ) (bin : Binary f) :
    |A.energy H f - k * A.energy X f| ≤ 2*r*A.energy X f ∧
    |∑ x, A.div (H-k • X) x * f x| ≤ 2*r*A.energy X f := by
  have rev := test _ (complement_binary bin)
  have c : A.energy X (opposite f) = A.energy X f := by
    apply sum_congr rfl
    intro e _
    unfold grad opposite
    ring
  rw [c] at rev
  have dif : A.energy H f - k * A.energy X f = A.energy (H-k • X) f := by
    simp [energy,sub_mul,sum_sub_distrib,mul_assoc,Finset.mul_sum]
  rw [dif,← A.cross_add _ bin,← A.cross_sub _ bin,two_mul,add_mul]
  exact ⟨(abs_add_le _ _).trans (add_le_add (test _ bin) rev),
    (abs_sub _ _).trans (add_le_add (test _ bin) rev)⟩

/-- A one-sided directed test of tolerance r on each orientation gives
relative correction at most 4r/k on the retained edges. -/
theorem stochastic_of_directed {σ : V → ℝ} (sh : A.Shores σ)
    (X H : E → ℝ) (xn : ∀ e, 0 ≤ X e) (one : ∀ x, A.mass X x = 1) (hit : Binary H)
    {k r : ℝ} (kp : 0 < k) (rn : 0 ≤ r) (small : 4*r < k)
    (test : ∀ f, Binary f → |A.forward (H-k • X) f| ≤ r * A.energy X f) :
    ∃ W : E → ℝ, (∀ x, A.mass W x = 1) ∧ (∀ e, 0 ≤ W e) ∧
      (∀ e, 0 < W e ↔ H e = 1) ∧
      ∀ e, (1-4*r/k)*H e/k ≤ W e ∧ W e ≤ (1+4*r/k)*H e/k := by
  have low (f : V → ℝ) (bin : Binary f) : k/2 * A.energy X f ≤ A.energy H f := by
    have bd := (abs_le.mp (A.directed_errors X H test f bin).1).1
    have en : 0 ≤ A.energy X f := sum_nonneg fun e _ => mul_nonneg (xn e) (sq_nonneg _)
    linarith only [bd,mul_le_mul_of_nonneg_right small.le en]
  obtain ⟨W,m,nn,eq,b⟩ := A.thin_degrees sh X H hit kp
    (by linarith : 0 ≤ 2*r) (by linarith) low
    (fun f bin => (A.directed_errors X H test f bin).2)
  rw [show 2*(2*r) = 4*r by ring] at b
  exact ⟨W,fun x => by rw [m,one],nn,eq,b⟩

end Lovasz.Orientation
end

end PartDirectedCut

/- Lovasz.NineTrial -/
section PartNineTrial

/-! # Independent edge trials for the ninth interface lemma -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Selection Lovasz.Simplified Lovasz.Sample Lovasz.Eight.Pattern Lovasz.Orientation
namespace Interface

variable {I V U : Type} [Fintype I] [Fintype V] [Fintype U] {η : I → ℝ}
  {P : Pairs I V} {Λ e c A B k M : ℝ} {D : Orientation U I} {σ : U → ℝ}

def draw (w : I → ℝ) (k : ℝ) := Draw.coin (fun i => k*w i)

def kept (x : I → Bool) (i : I) := Draw.pick (x i)

omit [Fintype I] in
lemma is_binary (x : I → Bool) : Binary (kept x) := by
  intro i
  unfold kept Draw.pick
  split <;> simp

def experiment (I : Type) [Fintype I] (k : ℝ) (kp : 0 < k) :
    Test (fun _ : I => Bool) I where
  Z := ⟨fun i => {i},fun i x => Draw.pick (x i),
    fun i x => is_binary x i,fun i _ _ eq => congrArg Draw.pick (eq i (mem_singleton_self _))⟩
  ell := fun _ => 1/k
  nn := fun _ => by positivity
  sel := fun _ => univ
  check := fun _ => ∅
  knows := by intros; exact fun _ _ _ => Iff.rfl
  separate := by simp

lemma observation (kp : 0 < k) (w : I → ℝ) (i : I) :
    E (draw w k) ((experiment I k kp).Z.obs i) = k*w i :=
  Draw.pick_E (fun j => k*w j) i

lemma trial_price (kp : 0 < k) (Λ B : ℝ) (i : I) :
    (experiment I k kp).price Λ B i = Λ^(-B) := by
  have eq : (experiment I k kp).positions i = {i} := by
    ext j
    simp [Test.positions,Test.trials,experiment,eq_comm]
  simp [Test.price,eq]

lemma trial_inputs (P : Pairs I V) (kp : 0 < k) (en : ∀ i, 0 ≤ η i)
    (light : ∀ i, 2*η i ≤ P.μ i) (scale : 1/k ≤ e^2/log Λ) :
    (experiment I k kp).Inputs (draw P.μ k) η P Λ e := by
  refine ⟨en,?_,?_,?_⟩
  · intro i
    have eq : univ.filter (fun j => i ∈ (experiment I k kp).Z.use j) = {i} := by
      ext j; simp [experiment,eq_comm]
    rw [Tests.load,eq,sum_singleton]
    change |1/k| ≤ _
    rwa [abs_of_pos (by positivity)]
  · intro i
    rw [observation]
    change 1/k*(k*P.μ i) ≤ _
    rw [← mul_assoc,one_div,inv_mul_cancel₀ kp.ne',one_mul]
  · intro i
    simpa [Test.trials,experiment] using light i

lemma trial_scale (lp : 0 < log Λ) (kp : 0 < k) :
    1/k ≤ (√(log Λ/k))^2/log Λ := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  exact le_rfl

end Interface

end Lovasz.Nine
end

end PartNineTrial

/- Lovasz.Quotas -/
section PartQuotas

/-! # Integral assignment with prescribed column sizes

Replace each column by as many copies as its integer demand. The fractional
row sums certify Hall's inequalities, including columns of demand zero.
-/


open Finset
open scoped Classical
namespace Lovasz

theorem round_rows {I V : Type*} [Fintype I] [Fintype V]
    (p : I → V → ℝ) (k : V → ℕ) (nn : ∀ i v, 0 ≤ p i v)
    (row : ∀ i, ∑ v, p i v = 1) (col : ∀ v, ∑ i, p i v = (k v : ℝ)) :
    ∃ f : I → V, (∀ i, p i (f i) ≠ 0) ∧
      ∀ v, (∑ i, if f i = v then (1:ℝ) else 0) = (k v : ℝ) := by
  let Slot := Σ v, Fin (k v)
  let r : I → Slot → Prop := fun i s => p i s.1 ≠ 0
  have total : (Fintype.card I : ℝ) = Fintype.card Slot := by
    calc
      _ = ∑ i, ∑ v, p i v := by simp [row]
      _ = ∑ v, ∑ i, p i v := sum_comm
      _ = _ := by simp [col,Slot,Fintype.card_sigma]
  have hall (B : Finset I) :
      B.card ≤ (univ.filter fun s : Slot => ∃ i ∈ B, r i s).card := by
    let U := fun v => ∃ i ∈ B, p i v ≠ 0
    have bound (v : V) : (∑ i ∈ B, p i v) ≤ if U v then (k v : ℝ) else 0 := by
      split
      · rw [← col]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i v)
      next no =>
        exact le_of_eq (sum_eq_zero fun i hi =>
          Classical.byContradiction fun h => no ⟨i,hi,h⟩)
    apply Nat.cast_le (α := ℝ) |>.mp
    calc
      _ = ∑ i ∈ B, ∑ v, p i v := by simp [row]
      _ = ∑ v, ∑ i ∈ B, p i v := sum_comm
      _ ≤ ∑ v, if U v then (k v : ℝ) else 0 := sum_le_sum fun v _ => bound v
      _ = ∑ s : Slot, if U s.1 then (1:ℝ) else 0 := by
        rw [Fintype.sum_sigma]
        apply sum_congr rfl
        intro v _
        by_cases h : U v <;> simp [h]
      _ = _ := by rw [← sum_filter]; simp [U,r]
  obtain ⟨f,inj,ok⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by exact_mod_cast total⟩
  let e := Equiv.ofBijective f bij
  refine ⟨fun i => (e i).1, ok, fun v => ?_⟩
  rw [e.sum_comp (fun s : Slot => if s.1 = v then (1:ℝ) else 0), Fintype.sum_sigma]
  rw [sum_eq_single v]
  · simp
  · intro x _ h
    simp [h]
  · simp

end Lovasz

end PartQuotas

/- Lovasz.Integral -/
section PartIntegral

/-! # Unit-capacity bipartite rounding, simplified.tex lines 253–257 and 2338–2340

An edge chooses its tail with probability J and its head with probability 1-J.
Its choice counts towards the demand at the positive endpoint or towards
the number of unused edges at the negative endpoint.
-/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Orientation
variable {V E : Type*} (A : Orientation V E)

def splitEdge (J : E → ℝ) (e : E) (x : V) : ℝ :=
  (if A.tail e = x then J e else 0) + (if A.head e = x then 1 - J e else 0)

variable [Fintype E]

def heads (x : V) : ℕ := ∑ e, if A.head e = x then 1 else 0

lemma split_column (J : E → ℝ) (x : V) :
    ∑ e, A.splitEdge J e x = A.div J x + (A.heads x : ℝ) := by
  simp only [splitEdge,div,inc,heads,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem integral_margins [Fintype V] {σ : V → ℝ} (sh : A.Shores σ)
    (J : E → ℝ) (r : V → ℕ) (bound : ∀ e, 0 ≤ J e ∧ J e ≤ 1)
    (margins : ∀ x, A.mass J x = r x) :
    ∃ K : E → ℝ, Binary K ∧ (∀ x, A.mass K x = r x) ∧
      (∀ e, J e = 0 → K e = 0) ∧ (∀ e, J e = 1 → K e = 1) := by
  have ne (e : E) : A.tail e ≠ A.head e := by
    intro h
    have bad := sh.plus e
    rw [h, sh.minus] at bad
    norm_num at bad
  have nn (e : E) (x : V) : 0 ≤ A.splitEdge J e x := by
    obtain ⟨l,u⟩ := bound e
    unfold splitEdge
    split_ifs <;> linarith
  have rows (e : E) : ∑ x, A.splitEdge J e x = 1 := by
    simp [splitEdge, sum_add_distrib]
  have cols (x : V) : ∃ n : ℕ, ∑ e, A.splitEdge J e x = n := by
    have pos : 0 ≤ ∑ e, A.splitEdge J e x := sum_nonneg fun e _ => nn e x
    rw [A.split_column,A.div_mass sh,margins] at pos ⊢
    rcases sh.sign x with hx | hx
    · exact ⟨r x + A.heads x, by simp [hx]⟩
    · rw [hx] at pos ⊢
      have h : r x ≤ A.heads x := Nat.cast_le (α := ℝ) |>.mp (by linarith)
      exact ⟨A.heads x - r x, by rw [Nat.cast_sub h]; ring⟩
  choose k hk using cols
  obtain ⟨f,ok,count⟩ := round_rows (A.splitEdge J) k nn rows hk
  let K := fun e => if A.tail e = f e then (1:ℝ) else 0
  have head (e : E) (h : A.tail e ≠ f e) : A.head e = f e := by
    by_contra h'
    exact ok e (by simp [splitEdge,h,h'])
  have choice (e : E) (x : V) :
      A.splitEdge K e x = if f e = x then 1 else 0 := by
    by_cases h : A.tail e = f e
    · simp [splitEdge,K,h]
    · simp [splitEdge,K,h,head e h]
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro e
    unfold K
    split <;> simp
  · intro x
    have eq : ∑ e, A.splitEdge K e x = ∑ e, A.splitEdge J e x := by
      simp only [choice,count,hk]
    rw [A.split_column,A.split_column,A.div_mass sh,A.div_mass sh,margins] at eq
    rcases sh.sign x with hx | hx <;> rw [hx] at eq <;> linarith
  · intro e h
    by_cases ht : A.tail e = f e
    · exact False.elim (ok e (by rw [← ht]; simp [splitEdge,h,(ne e).symm]))
    · exact ite_eq_right ht
  · intro e h
    by_cases ht : A.tail e = f e
    · exact ite_eq_left ht
    · exact False.elim (ok e (by simp [splitEdge,h,ht]))

end Lovasz.Orientation
end

end PartIntegral

/- Lovasz.OneSided -/
section PartOneSided

/-! # The one-sided cut criterion

A new vertex absorbs surplus. On the new edges we center each permitted
interval at its midpoint, so the symmetric criterion applies verbatim.
-/


noncomputable section
open Finset Sum
open scoped Classical
namespace Lovasz.Orientation
variable {V E : Type*} (A : Orientation V E) [Fintype E] [Fintype V]

def slackGraph : Orientation (V ⊕ Unit) (E ⊕ V) where
  tail := Sum.elim (inl ∘ A.tail) inl
  head := Sum.elim (inl ∘ A.head) (fun _ => inr ())

def balanced (d : V → ℝ) : V ⊕ Unit → ℝ := Sum.elim d (fun _ => -∑ x, d x)

lemma slack_div (l : E ⊕ V → ℝ) (x : V) :
    A.slackGraph.div l (inl x) = A.div (l ∘ inl) x + l (inr x) := by
  simp [slackGraph,div,inc,Fintype.sum_sum_type,mul_ite]

lemma slack_cut (d q : V → ℝ) (c : E → ℝ) (F : V ⊕ Unit → ℝ)
    (off : F (inr ()) = 0) (bin : Binary F) :
    (∑ x, balanced d x * F x) = (∑ x, d x * F (inl x)) ∧
    A.slackGraph.energy (Sum.elim c q) F =
      A.energy c (F ∘ inl) + ∑ x, q x * F (inl x) := by
  constructor
  · simp [balanced,Fintype.sum_sum_type,off]
  · have sq (x : V) : F (inl x) ^ 2 = F (inl x) := by
      rcases bin (inl x) with h|h <;> simp [h]
    simp [slackGraph,energy,grad,Fintype.sum_sum_type,off,sq]

lemma flip_cut {W L : Type*} [Fintype W] [Fintype L] (B : Orientation W L)
    {d : W → ℝ} (zero : ∑ x, d x = 0) (c : L → ℝ) (F : W → ℝ)
    (flip : |∑ x, d x * (1 - F x)| ≤ B.energy c (fun x => 1 - F x)) :
    |∑ x, d x * F x| ≤ B.energy c F := by
  have eq (e : L) : (B.grad (fun x => 1 - F x) e)^2 = (B.grad F e)^2 := by
    unfold grad
    ring
  simpa only [mul_sub,mul_one,sum_sub_distrib,zero,zero_sub,abs_neg,energy,eq] using flip

theorem flow_of_upper {h : V → ℝ} {c : E → ℝ} (cn : ∀ e, 0 ≤ c e)
    (test : ∀ f : V → ℝ, Binary f → ∑ x, h x * f x ≤ A.energy c f) :
    ∃ l : E → ℝ, (∀ e, |l e| ≤ c e) ∧
      ∀ x, h x ≤ A.div l x ∧ A.div l x ≤ max (h x) 0 := by
  let q := fun x => (max (h x) 0 - h x)/2
  let d := fun x => h x + q x
  let C : E ⊕ V → ℝ := Sum.elim c q
  have nn (e : E ⊕ V) : 0 ≤ C e := by
    rcases e with e|x
    · exact cn e
    · exact div_nonneg (sub_nonneg.mpr (le_max_left _ _)) (by norm_num)
  have pos (x : V) : 0 ≤ d x + q x := by
    unfold d q
    linarith only [le_max_right (h x) 0]
  have zero : ∑ x, balanced d x = 0 := by simp [balanced,Fintype.sum_sum_type]
  have cut (F : V ⊕ Unit → ℝ) (bin : Binary F) (off : F (inr ()) = 0) :
      |∑ x, balanced d x * F x| ≤ A.slackGraph.energy C F := by
    obtain ⟨a,b⟩ := A.slack_cut d q c F off bin
    unfold C
    rw [a,b,abs_le]
    have bf : Binary (F ∘ inl) := fun x => bin (inl x)
    have en : 0 ≤ A.energy c (F ∘ inl) :=
      sum_nonneg fun e _ => mul_nonneg (cn e) (sq_nonneg _)
    have lo : 0 ≤ ∑ x, (d x + q x)*F (inl x) := by
      apply sum_nonneg
      intro x _
      exact mul_nonneg (pos x) (by rcases bin (inl x) with hx|hx <;> simp [hx])
    simp only [add_mul,sum_add_distrib] at lo
    constructor
    · linarith only [lo,en]
    · simp only [d,add_mul,sum_add_distrib]
      exact add_le_add (test _ bf) le_rfl
  have cuts : A.slackGraph.Cuts (balanced d) C := by
    intro F bin
    rcases bin (inr ()) with hz|ho
    · exact cut F bin hz
    apply flip_cut _ zero
    exact cut (fun x => 1-F x) (fun x => by rcases bin x with hx|hx <;> simp [hx]) (by simp [ho])
  obtain ⟨l,eq,cap⟩ := A.slackGraph.flow_of_cuts nn cuts
  refine ⟨l ∘ inl,fun e => cap (inl e),fun x => ?_⟩
  have rel := congrFun eq (inl x)
  rw [A.slack_div] at rel
  change A.div (l ∘ inl) x + l (inr x) = h x + q x at rel
  have box : -q x ≤ l (inr x) ∧ l (inr x) ≤ q x := abs_le.mp (cap (inr x))
  unfold q at box rel
  constructor <;> linarith only [box,rel]

theorem one_sided (h : V → ℝ) (J : E → ℝ) (δ : ℝ)
    (nn : ∀ e, 0 ≤ J e) (dn : 0 ≤ δ) :
    (∃ l, (∀ e, |l e| ≤ δ * J e) ∧ ∀ x, h x ≤ A.div l x ∧ A.div l x ≤ max (h x) 0) ↔
    ∀ f : V → ℝ, Binary f → ∑ x, h x * f x ≤ δ * A.energy J f := by
  have eq (f : V → ℝ) : δ * A.energy J f = A.energy (fun e => δ * J e) f := by
    simp [energy,Finset.mul_sum,mul_assoc]
  simp_rw [eq]
  constructor
  · rintro ⟨l,cap,hb⟩ f bin
    refine le_trans ?_ ((le_abs_self _).trans (A.cuts_of_flow l _ cap f bin))
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hb x).1
      (by rcases bin x with h|h <;> simp [h])
  · exact A.flow_of_upper fun e => mul_nonneg dn (nn e)

theorem balanced_div {h : V → ℝ} {l : E → ℝ}
    (bal : ∑ x, h x = 0) (lo : ∀ x, h x ≤ A.div l x) : A.div l = h := by
  have nn : ∀ x ∈ univ, 0 ≤ A.div l x - h x := fun x _ => sub_nonneg.mpr (lo x)
  have eq : ∑ x, (A.div l x - h x) = 0 := by rw [sum_sub_distrib,bal,A.sum_div,sub_zero]
  exact funext fun x => sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nn).mp eq x (mem_univ _))

end Lovasz.Orientation
end

end PartOneSided

/- Lovasz.FourthDegree -/
section PartFourthDegree

/-! # Keeping a fixed cubic graph while filling the fourth degree

The vertex type includes the deleted vertices. Their target degree is
zero. The links have load four on the other exterior vertices and the
interior load is corrected before integral rounding.
-/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Orientation
variable {V E : Type*} [Fintype V] [Fintype E] (A : Orientation V E) {σ : V → ℝ}

theorem regular_part (sh : A.Shores σ) (T : E → ℝ) (S : Set V) (r : ℕ)
    (nn : ∀ e, 0 ≤ T e) (degree : ∀ v, A.mass T v = if v ∈ S then 1 else 0)
    (cap : ∀ e, r * T e ≤ 1) :
    ∃ H : E → ℝ, Binary H ∧ (∀ v, A.mass H v = if v ∈ S then (r:ℝ) else 0) ∧
      (∀ e, T e = 0 → H e = 0) := by
  let W := fun e => (r:ℝ) * T e
  let n := fun v => if v ∈ S then r else 0
  have margins (v : V) : A.mass W v = n v := by
    have eq : A.mass W v = r * A.mass T v := by simp only [mass,W,mul_assoc,Finset.mul_sum]
    by_cases h : v ∈ S <;> simp [eq,n,degree,h]
  obtain ⟨H,bin,m,z,_⟩ := A.integral_margins sh W n
    (fun e => ⟨mul_nonneg (Nat.cast_nonneg r) (nn e),cap e⟩) margins
  exact ⟨H,bin,fun v => by simpa [n] using m v,fun e h => z e (by simp [W,h])⟩

def innerLoad (I : Set V) (L : E → ℝ) (v : V) := if v ∈ I then A.mass L v else 0

theorem insert_four (sh : A.Shores σ) (I U : Set V) (sub : I ⊆ U)
    (H T L : E → ℝ) (hb : Binary H) (tn : ∀ e, 0 ≤ T e) (ln : ∀ e, 0 ≤ L e)
    (cubic : ∀ v, A.mass H v = if v ∈ I then 3 else 0)
    (stoch : ∀ v, A.mass T v = if v ∈ I then 1 else 0)
    (links : ∀ v, v ∉ I → A.mass L v = if v ∈ U then 4 else 0)
    (touch : ∀ e, H e + T e + L e ≠ 0 → A.tail e ∈ I ∨ A.head e ∈ I)
    {δ : ℝ} (dn : 0 ≤ δ) (ds : δ < 1)
    (capacity : ∀ e, H e + (1+δ)*T e + L e ≤ 1)
    (cut : ∀ f, Binary f → |∑ v, σ v * A.innerLoad I L v * f v| ≤ δ*A.energy T f) :
    ∃ K : E → ℝ, Binary K ∧ (∀ v, A.mass K v = if v ∈ U then 4 else 0) ∧
      (∀ e, H e = 1 → K e = 1) ∧
      (∀ e, K e = 1 → H e + T e + L e ≠ 0 ∧ (A.tail e ∈ I ∨ A.head e ∈ I)) := by
  let target := fun v => A.mass T v - A.innerLoad I L v
  have test (f : V → ℝ) (bin : Binary f) :
      |∑ v, σ v * (target v - A.mass T v) * f v| ≤ δ * A.energy T f := by
    simpa [target,mul_neg,neg_mul,sum_neg_distrib] using
      (show |-(∑ v, σ v * A.innerLoad I L v * f v)| ≤ δ * A.energy T f by
        rw [abs_neg]; exact cut f bin)
  obtain ⟨J,m,b,jn,_⟩ := A.correct_degrees sh T target tn dn ds test
  let n := fun v => if v ∈ U then (4:ℕ) else 0
  let W := H + J + L
  have margins (v : V) : A.mass W v = n v := by
    unfold W
    rw [A.mass_add,A.mass_add,cubic,m]
    unfold target
    rw [stoch]
    by_cases hi : v ∈ I
    · norm_num [innerLoad,hi,sub hi,n]
      ring
    · rw [links v hi]
      by_cases hu : v ∈ U <;> norm_num [innerLoad,hi,hu,n]
  have hn (e : E) : 0 ≤ H e := by rcases hb e with h|h <;> simp [h]
  have bounds (e : E) : 0 ≤ W e ∧ W e ≤ 1 := by
    change 0 ≤ H e + J e + L e ∧ H e + J e + L e ≤ 1
    exact ⟨add_nonneg (add_nonneg (hn _) (jn _)) (ln _),
      le_trans (add_le_add (add_le_add le_rfl (b e).2) le_rfl) (capacity e)⟩
  obtain ⟨K,bin,deg,z,o⟩ := A.integral_margins sh W n bounds margins
  have supp (e : E) (sel : K e = 1) : H e + T e + L e ≠ 0 := by
    intro zero
    have t0 : T e = 0 := by linarith only [zero,hn e,tn e,ln e]
    have u := (b e).2
    rw [t0,mul_zero] at u
    have no := z e (by
      change H e + J e + L e = 0
      linarith only [zero,t0,u,jn e])
    linarith only [sel,no]
  refine ⟨K,bin,fun v => by simpa [n] using deg v,?_,
    fun e he => ⟨supp e he,touch e (supp e he)⟩⟩
  intro e he
  apply o e
  refine le_antisymm (bounds e).2 ?_
  change 1 ≤ H e + J e + L e
  linarith only [he,jn e,ln e]

end Lovasz.Orientation
end

end PartFourthDegree

/- Lovasz.NineRound -/
section PartNineRound

/-! # Correcting the edge weights and extracting a perfect matching -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Selection Lovasz.Simplified Lovasz.Sample Lovasz.Eight.Pattern Lovasz.Orientation
namespace Interface

variable {I V U : Type} [Fintype I] [Fintype V] [Fintype U] {η : I → ℝ}
  {P : Pairs I V} {Λ e c A B k M : ℝ} {D : Orientation U I} {σ : U → ℝ}

def Directed (D : Orientation U I) (w : I → ℝ) (k δ : ℝ) (x : I → Bool) :=
  ∀ f, Binary f → |D.forward (kept x - k • w) f| ≤ δ*k*D.energy w f

structure Rounded (D : Orientation U I) (w : I → ℝ) (k δ : ℝ) (x : I → Bool) : Prop where
  cuts : ∀ f, Binary f → |D.energy (kept x) f-k*D.energy w f| ≤ 2*(δ*k)*D.energy w f
  weights : ∃ W : I → ℝ, (∀ v, D.mass W v = 1) ∧ (∀ i, 0 ≤ W i) ∧
    (∀ i, 0 < W i ↔ kept x i = 1) ∧
    ∀ i, (1-4*δ)*kept x i/k ≤ W i ∧ W i ≤ (1+4*δ)*kept x i/k
  matching : ∃ H : I → ℝ, Binary H ∧ (∀ v, D.mass H v = 1) ∧
    (∀ i, kept x i = 0 → H i = 0)

theorem round {x : I → Bool} {w : I → ℝ} {δ : ℝ}
    (sh : D.Shores σ) (wn : ∀ i, 0 ≤ w i) (one : ∀ v, D.mass w v = 1)
    (big : 2 ≤ k) (dn : 0 ≤ δ) (small : 4*δ < 1)
    (test : Directed D w k δ x) : Rounded D w k δ x := by
  have kp : 0 < k := by linarith
  have cap : 4*(δ*k) < k := by linarith only [mul_lt_mul_of_pos_right small kp]
  obtain ⟨W,deg,nn,supp,bounds⟩ := D.stochastic_of_directed sh w (kept x) wn one
    (is_binary x) kp (mul_nonneg dn kp.le) cap test
  have eq : 4*(δ*k)/k = 4*δ := by field_simp
  simp only [eq] at bounds
  refine ⟨fun f b => (D.directed_errors w (kept x) test f b).1,⟨W,deg,nn,supp,bounds⟩,?_⟩
  have le (i) : (1:ℕ)*W i ≤ (1:ℝ) := by
    simp only [Nat.cast_one,one_mul]
    have bit : kept x i ≤ 1 := by rcases is_binary x i with h|h <;> simp [h]
    refine (bounds i).2.trans ((div_le_iff₀ kp).mpr ?_)
    linarith only [mul_le_of_le_one_right (by linarith : 0 ≤ 1+4*δ) bit,small,big]
  obtain ⟨H,hb,hm,hz⟩ := D.regular_part sh W Set.univ 1 nn (by simp [deg]) le
  exact ⟨H,hb,by simpa using hm,fun i no => hz i
    (le_antisymm ((bounds i).2.trans (by simp [no])) (nn i))⟩

end Interface

end Lovasz.Nine
end

end PartNineRound

/- Lovasz.NineExtension -/
section PartNineExtension

/-! # Transferring the endpoint penalty to the extended binary cut, lines 657–663 and 1878–1882 -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Selection Lovasz.Simplified Lovasz.Sample Lovasz.Eight.Pattern Lovasz.Orientation
namespace Interface

variable {I V U : Type} [Fintype I] [Fintype V] [Fintype U] {η : I → ℝ}
  {P : Pairs I V} {Λ e c A B k M : ℝ} {D : Orientation U I} {σ : U → ℝ}

/-- We only use equality of the gradients on the listed edges. -/
def Extends (P : Pairs I V) (D : Orientation U I) (M : ℝ) :=
  ∀ f, Binary f → ∃ F : V → ℝ, Binary F ∧ P.grad F = D.grad f ∧
    P.τ * P.W.energy F + (∑ x ∈ Cost.ends P, |F x - P.W.avg F x|) ≤ M * D.energy P.μ f

omit [Fintype U] in
lemma Extends.transfer (ext : Extends P D M) (f) (bin : Binary f) :
    ∃ F, Binary F ∧ P.grad F = D.grad f ∧
      Test.allowance P F ≤ (1+32*M)*D.energy P.μ f := by
  obtain ⟨F,b,eq,le⟩ := ext f bin
  have small : Cost.residual P F ≤ ∑ x ∈ Cost.ends P, |F x - P.W.avg F x| := by
    refine sum_le_sum fun x _ => ?_
    obtain ⟨l,h⟩ := Weight.unit_of_binary b x
    obtain ⟨a,d⟩ := P.W.avg_unit (Weight.unit_of_binary b) x
    have abs1 : |F x-P.W.avg F x| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (sq_abs _).symm.trans_le (by rw [sq]; exact mul_le_of_le_one_right (abs_nonneg _) abs1)
  have wt : P.weight (P.grad F) = D.energy P.μ f := by rw [eq]; rfl
  refine ⟨F,b,eq,?_⟩
  unfold Test.allowance
  linarith only [le,small,wt]

omit [Fintype U] in
lemma forward_eq (P : Pairs I V) (D : Orientation U I)
    (kp : 0 < k) (x : I → Bool) (F : V → ℝ) (f : U → ℝ) (bin : Binary f)
    (eq : P.grad F = D.grad f) :
    2 * D.forward (kept x - k • P.μ) f =
      k * ((experiment I k kp).deviation (draw P.μ k) P id x F +
        (experiment I k kp).deviation (draw P.μ k) P abs x F) := by
  unfold forward Test.deviation
  rw [← sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [observation,eq,id_eq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  let w := kept x i - k * P.μ i
  let z := D.grad f i
  change 2 * (if f (D.head i) < f (D.tail i) then w else 0) =
    k * (1/k*w*z + 1/k*w*|z|)
  by_cases h : f (D.head i) < f (D.tail i)
  · rw [ite_eq_left h,abs_of_pos (show 0 < z from sub_pos.mpr h)]
    have one : z = 1 := by
      unfold z grad
      rcases bin (D.head i) with a|a <;> rcases bin (D.tail i) with b|b <;>
        norm_num [a,b] at h
      norm_num [*]
    rw [one]
    field_simp
    ring
  · rw [ite_eq_right h,abs_of_nonpos (show z ≤ 0 from sub_nonpos.mpr (not_lt.mp h))]
    ring

end Interface

end Lovasz.Nine
end

end PartNineExtension

/- Lovasz.NineInterface -/
section PartNineInterface

/-! # The ninth interface guarantee from the new binary extension assumption -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Nine

open Lovasz.Selection Lovasz.Simplified Lovasz.Sample Lovasz.Eight.Pattern Lovasz.Orientation
namespace Interface

variable {I V U : Type} [Fintype I] [Fintype V] [Fintype U] {η : I → ℝ}
  {P : Pairs I V} {Λ e c A B k M : ℝ} {D : Orientation U I} {σ : U → ℝ}

def tolerance (c e M : ℝ) := c*e*(1+32*M)

omit [Fintype U] in
theorem directed (kp : 0 < k) (ext : Extends P D M)
    (pos : 0 ≤ c*e) {x : I → Bool}
    (sg : (experiment I k kp).Cut (draw P.μ k) P id (c*e) x)
    (ab : (experiment I k kp).Cut (draw P.μ k) P abs (c*e) x) :
    Directed D P.μ k (tolerance c e M) x := by
  intro f bin
  obtain ⟨F,b,eq,cap⟩ := ext.transfer f bin
  have bd := congrArg abs (forward_eq P D kp x F f bin eq)
  simp only [abs_mul,abs_of_pos kp,abs_of_pos (by norm_num : (0:ℝ)<2)] at bd
  have h := (abs_add_le _ _).trans (add_le_add (sg F b) (ab F b))
  have z := h.trans (add_le_add (mul_le_mul_of_nonneg_left cap pos) (mul_le_mul_of_nonneg_left cap pos))
  unfold tolerance
  linarith only [bd,mul_le_mul_of_nonneg_left z kp.le]

theorem guarantee (r : Rates Λ e c A B) (ext : Extends P D M)
    (smooth : Cost.Smooth P) (low : ∀ i, Λ^(-A) ≤ P.μ i) (big : 2 ≤ k)
    (cap : ∀ i, k*P.μ i ≤ 1) (sh : D.Shores σ) (one : ∀ v, D.mass P.μ v = 1)
    (mn : 0 ≤ M) (small : 4*tolerance c e M < 1)
    (en : ∀ i, 0 ≤ η i) (light : ∀ i, 2*η i ≤ P.μ i) (scale : 1/k ≤ e^2/log Λ) :
    Guaranteed (draw P.μ k) η (fun _ => 2*Λ^(-B))
      (Rounded D P.μ k (tolerance c e M)) := by
  have kp : 0 < k := by linarith
  have valid : Draw.Valid (fun i => k*P.μ i) := fun i => ⟨mul_nonneg kp.le (P.nn i),cap i⟩
  have pos := mul_nonneg r.cp.le r.ep.le
  have dn : 0 ≤ tolerance c e M := mul_nonneg pos (by positivity)
  refine ((trial_inputs P kp en light scale).both (Draw.law valid) r smooth low).weaken ?_ ?_
  · intro t
    rw [trial_price]
  · intro x ok
    exact round sh P.nn one big dn small (directed kp ext pos ok.1 ok.2)

end Interface

end Lovasz.Nine
end

end PartNineInterface

/- Lovasz.PacketRates -/
section PartPacketRates

/-! # Uniform accuracy up to the largest multiplier in the draft -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers



open Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Nine Lovasz.Nine.Interface Lovasz.Eight.Pattern.Model
variable {d D Λ k η : ℝ}

/-- A single absolute coefficient covers the entire range of multipliers. -/
def coefficient : ℝ := 100 + |64*(exponent 33 20001 + 20002 + 2)|

lemma coefficient_big : 100 ≤ coefficient := le_add_of_nonneg_right (abs_nonneg _)
lemma coefficient_pos : 0 < coefficient := by linarith [coefficient_big]

def error (Λ k : ℝ) := tolerance coefficient (√(log Λ/k)) 64000

structure Admissible (d D Λ k : ℝ) : Prop where
  room : Room d D Λ
  lo : D ≤ k
  hi : k ≤ D^1080
  small : error Λ k ≤ 1/8

namespace Admissible
variable (A : Admissible d D Λ k)
include A

lemma big : 2 ≤ k := by linarith [A.room.big,A.lo]
lemma pos : 0 < k := by linarith [A.big]
omit A in
lemma err_nn : 0 ≤ error Λ k := by
  have c := coefficient_pos
  unfold error tolerance
  positivity

lemma rates : Nine.Rates Λ (√(log Λ/k)) coefficient 20001 20002 := by
  have cp := coefficient_pos
  have lg : 0 < log Λ := by linarith [A.room.lg]
  have kp := A.pos
  have claim := A.small
  unfold error tolerance at claim
  have b : |64*(exponent 33 20001 + 20002 + 2)| ≤ coefficient := by
    unfold coefficient
    linarith
  have sq : coefficient ≤ coefficient^2 := le_self_pow₀ (by linarith [coefficient_big]) (by decide)
  refine ⟨A.room.lp,A.room.lg,by positivity,cp,by linarith only [claim],by norm_num,
    by linarith only [coefficient_big,sq],?_⟩
  linarith only [(le_abs_self _).trans b,sq]

lemma sufficient : 4*tolerance coefficient (√(log Λ/k)) 64000 < 1 := by
  change 4*error Λ k < 1
  linarith [A.small]

end Admissible

theorem eventually_accurate (ep : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ k : ℝ, scale d ≤ k →
      error (ambient d) k ≤ η := by
  let A := coefficient*(1+32*64000)
  have ap : 0 < A := by unfold A; have := coefficient_pos; positivity
  filter_upwards [cost_room ((A/η)^2) (sq_nonneg _)] with d le k lo
  have kp := (scale_pos d).trans_le lo
  have e : log (ambient d)/k ≤ (η/A)^2 := by
    have h := le.trans lo
    rw [div_le_iff₀ kp]
    rw [div_pow] at h ⊢
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [h]
  have h := Real.sqrt_le_sqrt e
  rw [Real.sqrt_sq (by positivity : 0 ≤ η/A),le_div_iff₀ ap] at h
  unfold A at h
  unfold error tolerance
  linarith only [h]

theorem eventually_admissible :
    ∀ᶠ d : ℕ in atTop, ∀ k : ℝ, scale d ≤ k → k ≤ scale d ^ 1080 →
      Admissible d (scale d) (ambient d) k := by
  filter_upwards [eventually_ready,eventually_accurate (by norm_num : (0:ℝ) < 1/8)]
    with d room small k lo hi
  exact ⟨room,lo,hi,small k lo⟩

end Lovasz.Ten.Layers
end

end PartPacketRates

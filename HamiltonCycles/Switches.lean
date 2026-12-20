module

public import HamiltonCycles.Estimates

/-! # Edge supply, short switches and two-factors -/

@[expose] public section

/- Lovasz.RelayHigh -/
section PartRelayHigh

/-! # Accuracy at the multiplier used for the packing -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Nine Lovasz.Nine.Interface
variable {d D Λ v t c θ : ℝ} {n : ℕ}

lemma high_error (r : Room d D Λ) :
    error Λ (D^1080) * D^500 = error Λ (D^80) := by
  have dp : 0 < D := by linarith only [r.big]
  have h : 0 ≤ log Λ / D^1080 := div_nonneg (by linarith [r.lg]) (by positivity)
  have e : √(log Λ / D^1080) * D^500 = √(log Λ / D^80) := by
    conv_lhs =>
      rhs
      rw [← Real.sqrt_sq (show 0 ≤ D^500 by positivity)]
    rw [← Real.sqrt_mul h]
    have eq : D^1080 = D^80*(D^500)^2 := by rw [← pow_mul,← pow_add]
    rw [eq,← div_div,div_mul_cancel₀ _ (by positivity)]
  unfold error tolerance
  rw [← e]
  ring

lemma eventually_high {c : ℝ} (cp : 0 < c) :
    ∀ᶠ n : ℕ in atTop, error (ambient n) (scale n^1080)*scale n^500 ≤ c := by
  filter_upwards [eventually_ready,eventually_accurate cp] with n r small
  rw [high_error r]
  exact small _ (le_self_pow₀ (by linarith only [r.big]) (by decide))

lemma relative_error (dp : 0 < D) (cp : 0 < c) (lower : 1 ≤ D^500*θ)
    (small : error Λ (D^1080)*D^500 ≤ c/16) :
    error Λ (D^1080) ≤ c*θ/16 := by
  apply le_of_mul_le_mul_right _ (show 0 < D^500 by positivity)
  linarith only [small,mul_le_mul_of_nonneg_left lower cp.le]

end Lovasz.Ten.Layers
end

end PartRelayHigh

/- Lovasz.PacketSum -/
section PartPacketSum

/-! # Counting both orientations in a weighted walk test -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

def sel (S : Finset V) (x : V) : ℝ := if x ∈ S then 1 else 0

omit [Fintype V] in
lemma sel_nn (S : Finset V) (x : V) : 0 ≤ sel S x := by
  unfold sel
  split <;> simp

omit [Fintype V] in
lemma sel_le (S : Finset V) (x : V) : sel S x ≤ 1 := by
  unfold sel
  split <;> simp

lemma sum_sel (S : Finset V) (z : V → ℝ) :
    ∑ x, sel S x * z x = ∑ x ∈ S, z x := by
  simp [sel,ite_mul]

def both (S : Finset V) (x y : V) := sel S x * sel S y

def toll (R : Weight V) (h z : V → V → ℝ) :=
  ∑ x, ∑ y, R.w x y * h x y * z x y

def gap (f : V → ℝ) (x y : V) := |f x - f y|

def cut (R : Weight V) (h : V → V → ℝ) (f : V → ℝ) := toll R h (gap f)

variable {a c z u : V → V → ℝ}

lemma toll_mono (R : Weight V) (an : ∀ x y, 0 ≤ a x y) (le : ∀ x y, z x y ≤ u x y) :
    toll R a z ≤ toll R a u :=
  sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (le x y) (mul_nonneg (R.nn x y) (an x y))

lemma toll_compare (zn : ∀ x y, 0 ≤ z x y)
    (le : ∀ x y, 0 < R.w x y → a x y ≤ c x y) : toll R a z ≤ toll R c z := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rcases (R.nn x y).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le x y h) h.le) (zn x y)

lemma toll_swap (R : Weight V) (a z : V → V → ℝ) :
    toll R a z = toll R (fun x y => a y x) (fun x y => z y x) := by
  unfold toll
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [R.symm y x]

lemma toll_left (R : Weight V) (a z : V → V → ℝ) (c : ℝ) :
    toll R (fun x y => c*a x y) z = c*toll R a z := by
  simp only [toll,Finset.mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma toll_right (R : Weight V) (a z : V → V → ℝ) (c : ℝ) :
    toll R a (fun x y => c*z x y) = c*toll R a z := by
  simp only [toll,Finset.mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma toll_minus (R : Weight V) (a c z : V → V → ℝ) :
    toll R (fun x y => a x y-c x y) z = toll R a z - toll R c z := by
  simp only [toll,mul_sub,sub_mul,sum_sub_distrib]

lemma toll_plus (R : Weight V) (a c z : V → V → ℝ) :
    toll R (fun x y => a x y+c x y) z = toll R a z + toll R c z := by
  simp only [toll,mul_add,add_mul,sum_add_distrib]

omit [Fintype V] in
lemma gap_nn (f : V → ℝ) (x y : V) : 0 ≤ gap f x y := abs_nonneg _
omit [Fintype V] in
lemma gap_swap (f : V → ℝ) (x y : V) : gap f x y = gap f y x := abs_sub_comm _ _
omit [Fintype V] in
lemma both_nn (S : Finset V) (x y : V) : 0 ≤ both S x y :=
  mul_nonneg (sel_nn _ _) (sel_nn _ _)

lemma inside (R : Weight V) (S : Finset V) (f : V → ℝ) :
    cut R (both S) f = ∑ x ∈ S, ∑ y ∈ S, R.w x y * gap f x y := by
  unfold cut toll
  rw [← sum_sel S]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sel S,Finset.mul_sum]
  exact sum_congr rfl fun y _ => by unfold both; ring

omit [Fintype V] in
lemma binary_sq (bin : Binary f) (x y : V) : (f x - f y)^2 = gap f x y := by
  rcases bin x with h|h <;> rcases bin y with k|k <;> norm_num [gap,h,k]

lemma local_gap (R : Weight V) (bin : Binary f) (x : V) :
    ∑ y, R.w x y * gap f x y = |f x - R.avg f x| := by
  rcases bin x with h|h
  · rw [h,zero_sub,abs_neg,abs_of_nonneg (R.avg_unit (Weight.unit_of_binary bin) x).1]
    exact sum_congr rfl fun y _ => by rcases bin y with e|e <;> norm_num [gap,h,e]
  rw [h,abs_of_nonneg (sub_nonneg.mpr (R.avg_unit (Weight.unit_of_binary bin) x).2)]
  rw [← R.stochastic x,Weight.avg,← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by rcases bin y with e|e <;> simp [gap,h,e]

lemma all_gap (R : Weight V) (bin : Binary f) :
    (∑ x, ∑ y, R.w x y * gap f x y) = 2*R.energy f :=
  (sum_congr rfl fun x _ => local_gap R bin x).trans (R.gap_binary bin)

end Lovasz.Ten.Layers
end

end PartPacketSum

/- Lovasz.PacketIncidence -/
section PartPacketIncidence

/-! # Local incidence bounds for all row tests with a common block map -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation
variable {V I C : Type} [Fintype V] {Γ : SimpleGraph V} {R : Weight V}
  {key : V → I} {d m : ℕ} {H u η Λ : ℝ}

def fiber (key : V → I) (i : I) := univ.filter fun y => key y = i

def nbr (Γ : SimpleGraph V) (x : V) := univ.filter (Γ.Adj x)

def support (Γ : SimpleGraph V) (key : V → I) (x : V) := (nbr Γ x).image key

lemma mem_support {x : V} {i : I} :
    i ∈ support Γ key x ↔ ∃ y, Γ.Adj x y ∧ key y = i := by
  simp [support,nbr]

lemma neighbors (reg : Regular Γ d) (x : V) : (nbr Γ x).card = d := by
  have eq : (↑(nbr Γ x) : Set V) = Γ.neighborSet x := by ext y; simp [nbr]
  have a := reg x
  rwa [← eq,Set.ncard_coe_finset] at a

lemma support_size (reg : Regular Γ d) (key : V → I) (x : V) :
    (support Γ key x).card ≤ d := card_image_le.trans_eq (neighbors reg x)

lemma support_live (reg : Regular Γ d) (dp : 0 < d) (key : V → I) (x : V) :
    (support Γ key x).Nonempty := by
  have eq := neighbors reg x
  exact (card_pos.mp (by omega : 0 < (nbr Γ x).card)).image _

lemma support_through (reg : Regular Γ d) (bound : ∀ i, (fiber key i).card ≤ m) (i : I) :
    (univ.filter fun x => i ∈ support Γ key x).card ≤ m*d := by
  have sub : (univ.filter fun x => i ∈ support Γ key x) ⊆
      (fiber key i).biUnion (nbr Γ) := by
    intro x h
    obtain ⟨y,e,eq⟩ := mem_support.mp (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,eq⟩,mem_filter.mpr ⟨mem_univ _,e.symm⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ y ∈ fiber key i, (nbr Γ y).card := card_biUnion_le
    _ = (fiber key i).card*d := by simp [neighbors reg]
    _ ≤ _ := Nat.mul_le_mul_right d (bound i)

end Lovasz.Ten.Layers
end

end PartPacketIncidence

/- Lovasz.Exclusions -/
section PartExclusions

/-! # Combining simultaneous exclusions with different costs at each choice -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Sample

open Real Lovasz.Simplified Lovasz.Selection
variable {I : Type*} {B : Type} {Q : I → Type*} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ}

def fee (p : (i : I) → Q i → ℝ) (η : ℝ) (S : Finset I) (F : (∀ i, Q i) → Prop) :=
  prob p F * exp (2*η*S.card)

def bill (p : (i : I) → Q i → ℝ) (η : ℝ) [Fintype B] (U : B → Finset I)
    (F : B → (∀ i, Q i) → Prop) (i : I) :=
  ∑ b, if i ∈ U b then fee p η (U b) (F b) else 0

def Ensures (p : (i : I) → Q i → ℝ) (η : ℝ) (cost : I → ℝ)
    (P : (∀ i, Q i) → Prop) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (U : J → Finset I) (F : J → (∀ i, Q i) → Prop),
    (∀ j, Depends (U j) (F j)) ∧ (∀ j, (U j).Nonempty) ∧
    (∀ i, bill p η U F i ≤ cost i) ∧ ∀ x, (∀ j, ¬ F j x) → P x

namespace Ensures
variable {η : ℝ} {c d : I → ℝ} {P R : (∀ i, Q i) → Prop}

theorem realize (h : Ensures p η c P) (hp : ∀ i, p i ∈ laws (Q i)) (small : η ≤ 1/2)
    (cap : ∀ i, c i ≤ η) : ∃ x, 0 < joint p x ∧ P x := by
  obtain ⟨J,ft,U,F,dep,ne,pay,get⟩ := h
  obtain ⟨x,pos,ok⟩ := choices p hp F U dep ne small (fun i => (pay i).trans (cap i))
  exact ⟨x,pos,get x ok⟩

lemma weaken (h : Ensures p η c P) (pay : ∀ i, c i ≤ d i) (imp : ∀ x, P x → R x) :
    Ensures p η d R := by
  obtain ⟨J,ft,U,F,dep,ne,v,get⟩ := h
  exact ⟨J,ft,U,F,dep,ne,fun i => (v i).trans (pay i),fun x o => imp x (get x o)⟩

theorem combine (h : Ensures p η c P) (g : Ensures p η d R) :
    Ensures p η (fun i => c i + d i) (fun x => P x ∧ R x) := by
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
    rw [bill,Fintype.sum_sum_type]
    exact add_le_add (a i) (b i)
  · intro x ok
    exact ⟨s x fun j => ok (.inl j),t x fun k => ok (.inr k)⟩

theorem all {K : Type*} (S : Finset K) (pay : K → I → ℝ) (good : K → (∀ i, Q i) → Prop)
    (h : ∀ j, Ensures p η (pay j) (good j)) :
    Ensures p η (fun i => ∑ j ∈ S, pay j i) (fun x => ∀ j ∈ S, good j x) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Empty,inferInstance,fun _ => ∅,fun _ _ => False,by simp,by simp,
      by simp [bill],by simp⟩
  | @insert j S out ih =>
    exact ((h j).combine ih).weaken (fun i => by rw [sum_insert out])
      fun x ok k hk => by
        rcases mem_insert.mp hk with rfl|mem
        · exact ok.1
        · exact ok.2 _ mem
end Ensures

end Lovasz.Sample
end

end PartExclusions

/- Lovasz.PacketRowTest -/
section PartPacketRowTest

/-! # One row test, its local dependencies and its exponential tail -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Selection Lovasz.Simplified
variable {V I C : Type} [Fintype V] {Γ : SimpleGraph V} {R : Weight V}
  {key : V → I} {d m : ℕ} {H u η Λ : ℝ}
variable {Q : I → Type} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ} {T : Lovasz.Sample.Tests Q V} {a : ℝ}
  {x : V}

/-- Each location reads only the independent variable of its block. -/
def Local (T : Lovasz.Sample.Tests Q V) (key : V → I) := ∀ x, T.use x = {key x}

lemma mass_le_one (hp : ∀ i, p i ∈ laws (Q i)) (T : Lovasz.Sample.Tests Q V)
    (R : Weight V) (x : V) : T.mass p (R.w x) ≤ 1 := by
  refine le_trans ?_ (R.stochastic x).le
  refine sum_le_sum fun y _ => ?_
  rw [abs_of_nonneg (R.nn x y)]
  exact mul_le_of_le_one_right (R.nn x y) (T.prob_le hp y).2

omit [Fintype I] [∀ i, Fintype (Q i)] in
lemma Local.load (l : Local T key) (bound : ∀ i, (fiber key i).card ≤ m)
    (an : 0 ≤ a) (cap : ∀ x y, R.w x y ≤ a) (x : V) (i : I) :
    T.load (R.w x) i ≤ m*a := by
  have s : univ.filter (fun y => i ∈ T.use y) = fiber key i := by
    ext y
    simp [fiber,l y,eq_comm]
  rw [Lovasz.Sample.Tests.load,s]
  calc
    _ ≤ ∑ _ ∈ fiber key i, a :=
      sum_le_sum fun y _ => by rw [abs_of_nonneg (R.nn x y)]; exact cap x y
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound i) an

lemma Local.dep (l : Local T key) (w : Lovasz.Metric.OnGraph Γ R)
    (x : V) (u : ℝ) (p : (i : I) → Q i → ℝ) :
    Depends (support Γ key x) (fun s => u ≤ |T.err p (R.w x) s|) := by
  intro s t eq
  have e : T.total (R.w x) s = T.total (R.w x) t := by
    refine sum_congr rfl fun y _ => ?_
    by_cases adj : Γ.Adj x y
    · have same := T.reads y s t fun i h => eq i (mem_support.mpr
        ⟨y,adj,(mem_singleton.mp ((l y) ▸ h : i ∈ ({key y} : Finset I))).symm⟩)
      rw [same]
    rw [w x y adj,zero_mul,zero_mul]
  simp only [Lovasz.Sample.Tests.err,e]

theorem row_tail (hp : ∀ i, p i ∈ laws (Q i)) (T : Lovasz.Sample.Tests Q V)
    (R : Weight V) (x : V) (pos : 0 < H) (bound : ∀ i, T.load (R.w x) i ≤ H)
    (up : 0 < u) (us : u ≤ 1) (lp : 0 ≤ Λ) (room : 8*Λ*H ≤ u^2) :
    prob p (fun s => u ≤ |T.err p (R.w x) s|) ≤ 2 * exp (-Λ) := by
  refine (T.concentration hp (R.w x) pos bound up).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,div_le_iff₀ (by have := T.mass_nn hp (R.w x); positivity)]
  linarith only [room,mul_le_mul_of_nonneg_left
    (add_le_add (mass_le_one hp T R x) us) (mul_nonneg lp pos.le)]

end Lovasz.Ten.Layers
end

end PartPacketRowTest

/- Lovasz.PacketRowBill -/
section PartPacketRowBill

/-! # Local-lemma budget for a family of row tests -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Selection Lovasz.Simplified
variable {V I C : Type} [Fintype V] {Γ : SimpleGraph V} {R : Weight V}
  {key : V → I} {d m : ℕ} {H u η Λ : ℝ}
variable {Q : I → Type} [Fintype I] [∀ i, Fintype (Q i)]
  {p : (i : I) → Q i → ℝ} {T : Lovasz.Sample.Tests Q V} {a : ℝ}
  {x : V}

open Lovasz.Sample

def rowBill (m d : ℕ) (Λ : ℝ) := ((m:ℝ)*d) * (2*exp (-Λ) * exp 1)

structure Tolerance (d : ℕ) (H u η Λ : ℝ) : Prop where
  dp : 0 < d
  hp : 0 < H
  up : 0 < u
  us : u ≤ 1
  lp : 0 ≤ Λ
  en : 0 ≤ η
  scale : 8*Λ*H ≤ u^2
  cheap : 2*η*d ≤ 1

theorem local_rows (tol : Tolerance d H u η Λ)
    (hp : ∀ i, p i ∈ laws (Q i)) (reg : Regular Γ d) (w : Lovasz.Metric.OnGraph Γ R)
    (bound : ∀ i, (fiber key i).card ≤ m) (l : Local T key)
    (loads : ∀ x i, T.load (R.w x) i ≤ H) :
    Ensures p η (fun _ => rowBill m d Λ)
      (fun s => ∀ x, |T.err p (R.w x) s| < u) := by
  let bad := fun (x : V) s => u ≤ |T.err p (R.w x) s|
  refine ⟨V,inferInstance,support Γ key,bad,fun x => l.dep w x u p,
    support_live reg tol.dp key,?_,fun s h x => lt_of_not_ge (h x)⟩
  intro i
  have le (x : V) : fee p η (support Γ key x) (bad x) ≤ 2*exp (-Λ) * exp 1 := by
    have a := row_tail hp T R x tol.hp (loads x) tol.up tol.us tol.lp tol.scale
    have sz : ((support Γ key x).card:ℝ) ≤ d := by exact_mod_cast support_size reg key x
    have e : 2*η*(support Γ key x).card ≤ 1 :=
      (mul_le_mul_of_nonneg_left sz (mul_nonneg (by norm_num) tol.en)).trans tol.cheap
    exact mul_le_mul a (Real.exp_le_exp.mpr e) (exp_pos _).le (by positivity)
  rw [bill,← sum_filter]
  calc
    _ ≤ ∑ _x ∈ univ.filter (fun x => i ∈ support Γ key x), 2*exp (-Λ)*exp 1 :=
      sum_le_sum fun x _ => le x
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,rowBill]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_through reg bound i) (by positivity)

theorem local_family [Fintype C] (tol : Tolerance d H u η Λ)
    (hp : ∀ i, p i ∈ laws (Q i)) (reg : Regular Γ d) (w : Lovasz.Metric.OnGraph Γ R)
    (bound : ∀ i, (fiber key i).card ≤ m) (tests : C → Lovasz.Sample.Tests Q V)
    (l : ∀ c, Local (tests c) key) (an : 0 ≤ a)
    (cap : ∀ x y, R.w x y ≤ a) (price : (m:ℝ)*a ≤ H) :
    Ensures p η (fun _ => Fintype.card C * rowBill m d Λ)
      (fun s => ∀ c x, |(tests c).err p (R.w x) s| < u) := by
  have ok (c) := local_rows tol hp reg w bound (l c)
    (fun x i => ((l c).load bound an cap x i).trans price)
  have all := Ensures.all univ (fun _ _ => rowBill m d Λ)
    (fun c s => ∀ x, |(tests c).err p (R.w x) s| < u) ok
  exact all.weaken (fun _ => by simp) fun _ h c => h c (mem_univ c)

end Lovasz.Ten.Layers
end

end PartPacketRowBill

/- Lovasz.PacketLength -/
section PartPacketLength

/-! # Exact integral block length, including the ceiling and the two role counts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter
variable {d D Λ : ℝ} {h k : ℕ}

def blockSize (h : ℕ) (Λ : ℝ) := h * ⌈Λ^8 / h⌉₊

structure Length (h k : ℕ) (Λ : ℝ) : Prop where
  roles : 0 < h
  divides : h ∣ k
  lower : Λ^8 ≤ (k:ℝ)
  upper : (k:ℝ) ≤ 2 * Λ^8
  narrow : 16 * (h:ℝ)^3 ≤ Λ

namespace Room
variable (r : Room d D Λ)
include r

lemma counts : 0 < qCount D ∧ 256 * (qCount D:ℝ)^3 ≤ Λ := by
  obtain ⟨qp,_,cq,_⟩ := class_log (by linarith [r.big] : 8 ≤ D) le_rfl
  refine ⟨by exact_mod_cast qp,?_⟩
  have dp : 0 < D := by linarith [r.big]
  have a : log 256 ≤ log (D^2) := Real.log_le_log (by norm_num) (by nlinarith [r.big])
  rw [Real.log_pow] at a
  apply (Real.log_le_log_iff (by positivity) r.lp).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast at a ⊢
  linarith only [r.wide,r.ld,cq,a]

lemma block (hp : 0 < h) (cap : h ≤ 2*qCount D) : Length h (blockSize h Λ) Λ := by
  have lp := r.lp
  have pos : (0:ℝ) < h := by exact_mod_cast hp
  have nar : 16 * (h:ℝ)^3 ≤ Λ := by
    have h' : (h:ℝ) ≤ 2*qCount D := by exact_mod_cast cap
    have q := r.counts.2
    linarith only [pow_le_pow_left₀ pos.le h' 3,q,lp]
  have ub : (h:ℝ) ≤ Λ^8 := by
    have hp' : 1 ≤ (h:ℝ) := by exact_mod_cast hp
    have t : (h:ℝ) ≤ (h:ℝ)^3 := le_self_pow₀ hp' (by decide)
    exact le_trans (by linarith only [nar,t,hp'] : (h:ℝ) ≤ Λ) (le_self_pow₀ r.one (by decide))
  refine ⟨hp,dvd_mul_right _ _,?_,?_,nar⟩ <;> rw [blockSize,Nat.cast_mul,mul_comm]
  · exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have up := (Nat.ceil_lt_add_one (show 0 ≤ Λ^8 / h by positivity)).le
  have a := mul_le_mul_of_nonneg_right up pos.le
  rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul] at a
  linarith only [a,ub]

lemma block_fits : 2*Λ^8 ≤ d := by
  have lp := r.lp
  apply (Real.log_le_log_iff (by positivity) r.dp').mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  have a := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [r.large] : 2 ≤ Λ)
  linarith only [a,r.lg,r.ratio]

lemma budget (len : (k:ℝ) ≤ 2*Λ^8) :
    24*(k:ℝ) ≤ Λ^10 ∧ 64*(k:ℝ)*D^2 ≤ Λ^10 := by
  have lp := r.lp
  have dp : 0 < D := by linarith [r.big]
  have small : D^2 ≤ Λ := by
    apply (Real.log_le_log_iff (by positivity) lp).mp
    rw [Real.log_pow]
    push_cast
    linarith only [r.ld,r.wide]
  have num : 128 ≤ Λ := by linarith [r.large]
  have a : 128*Λ^9 ≤ Λ^10 := by
    simpa only [pow_succ' Λ 9] using mul_le_mul_of_nonneg_right num (pow_nonneg lp.le 9)
  constructor
  · linarith only [len,a,pow_le_pow_right₀ r.one (by decide : 8 ≤ 9),pow_nonneg lp.le 8]
  calc
    _ ≤ 64*(2*Λ^8)*Λ :=
      mul_le_mul (by linarith only [len]) small (by positivity) (by positivity)
    _ = 128*Λ^9 := by ring
    _ ≤ _ := a

end Room

end Lovasz.Ten.Layers
end

end PartPacketLength

/- Lovasz.PacketRowScale -/
section PartPacketRowScale

/-! # A common concentration scale for neighbor counts and colors -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Selection Lovasz.Simplified
variable {V I C : Type} [Fintype V] {Γ : SimpleGraph V} {R : Weight V}
  {key : V → I} {d m : ℕ} {H u η Λ : ℝ}

open Lovasz.Ten.Returns Lovasz.Unified Filter

def gauge (Λ : ℝ) (c : ℕ) := 1 / Λ^c
def tolerance (Λ : ℝ) := 1 / Λ^1600
def maxEntry (Λ : ℝ) := 1 / Λ^5000
def maxLoad (Λ : ℝ) := 1 / Λ^4000

variable {D : ℝ} {c k : ℕ}

namespace Room
variable (r : Room d D Λ)
include r

lemma price (len : (k:ℝ) ≤ 2*Λ^8) :
    (↑(4*k):ℝ)*maxEntry Λ ≤ maxLoad Λ := by
  have lp := r.lp
  unfold maxEntry maxLoad
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  push_cast
  calc
    _ ≤ Λ^9 * Λ^4000 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [pow_succ' Λ 8]
      linarith only [len,mul_le_mul_of_nonneg_right
        (by linarith [r.large] : 8 ≤ Λ) (pow_nonneg lp.le 8)]
    _ = Λ^4009 := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ r.one (by decide)

lemma small_entry : 2*(d:ℝ)^(-(1:ℝ)/2) ≤ maxEntry Λ := by
  have lp := r.lp
  have dp := r.dp'
  unfold maxEntry
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow dp,one_div,log_inv,Real.log_pow]
  push_cast
  have a := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [r.large] : 2 ≤ Λ)
  linarith only [a,r.ratio,r.lg]

lemma tight (hc : 20001 ≤ c) : 2*gauge Λ c * d ≤ 1 := by
  have lp := r.lp
  have dp := r.dp'
  unfold gauge
  apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
  rw [Real.log_mul (by positivity) dp.ne',Real.log_mul (by norm_num) (by positivity),
    one_div,log_inv,Real.log_pow,log_one]
  have a := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [r.large] : 2 ≤ Λ)
  linarith only [a,r.ratio,mul_le_mul_of_nonneg_right
    (by exact_mod_cast hc : (20001:ℝ) ≤ c) (by linarith [r.lg] : 0 ≤ log Λ)]

lemma tol (hc : 20001 ≤ c) :
    Tolerance d (maxLoad Λ) (tolerance Λ) (gauge Λ c) Λ := by
  have lp := r.lp
  refine ⟨by exact_mod_cast r.dp',by unfold maxLoad; positivity,
    by unfold tolerance; positivity,div_le_one_of_le₀ (one_le_pow₀ r.one) (by positivity),
    lp.le,by unfold gauge; positivity,?_,r.tight hc⟩
  unfold maxLoad tolerance
  rw [div_pow,one_pow,← pow_mul,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  calc
    _ ≤ Λ^2 * Λ^(1600*2) := mul_le_mul_of_nonneg_right
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith [r.large]) lp.le)
      (by positivity)
    _ = Λ^3202 := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ r.one (by decide)
end Room

end Lovasz.Ten.Layers
end

end PartPacketRowScale

/- Lovasz.PacketReserve -/
section PartPacketReserve

/-! # A common budget for all sufficiently large degrees -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Selection Lovasz.Simplified
variable {V I C : Type} [Fintype V] {Γ : SimpleGraph V} {R : Weight V}
  {key : V → I} {d m : ℕ} {H u η Λ : ℝ}

open Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Sample
variable {D : ℝ} {c k : ℕ}

/-- The exponent may be chosen arbitrarily large in advance. This lets
the row tests share a local lemma with later exclusions. -/
structure Reserve (d : ℕ) (D Λ : ℝ) (c : ℕ) : Prop extends Room d D Λ where
  high : 20001 ≤ c
  pay : ((c:ℝ)+23000)*log Λ ≤ Λ

theorem eventually_reserve (c : ℕ) (hc : 20001 ≤ c) :
    ∀ᶠ d : ℕ in atTop, Reserve d (scale d) (ambient d) c := by
  have grows : Tendsto (fun d : ℕ => ambient d) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/20000 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ready,grows.eventually
    (eventually_ge_atTop ((2*((c:ℝ)+23000))^2))] with d r big
  refine ⟨r,hc,?_⟩
  have lp := r.lp
  have sq : 2*((c:ℝ)+23000) ≤ √(ambient d) :=
    (Real.le_sqrt (by positivity) lp.le).mpr big
  have l := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos lp)
  rw [Real.log_sqrt lp.le] at l
  linarith only [Real.sq_sqrt lp.le,mul_le_mul_of_nonneg_right sq (Real.sqrt_nonneg (ambient d)),
    mul_le_mul_of_nonneg_left l (show 0 ≤ (c:ℝ)+23000 by positivity),
    show (0:ℝ) ≤ c by positivity]

namespace Reserve
variable (r : Reserve d D Λ c)
include r

lemma small : gauge Λ c ≤ 1/2 := by
  have lp := r.lp
  have dp := r.dp
  linarith only [r.toRoom.tight r.high,
    mul_le_mul_of_nonneg_left dp (show 0 ≤ 2*gauge Λ c by unfold gauge; positivity)]

lemma bill (len : (k:ℝ) ≤ 2*Λ^8) (cm : (m:ℝ) ≤ Λ^2000) :
    (m:ℝ) * rowBill (4*k) d Λ ≤ gauge Λ c / 4 := by
  have lp := r.lp
  have dp := r.dp'
  have up : (↑(4*k):ℝ) ≤ 8*Λ^8 := by push_cast; linarith only [len]
  refine le_trans (mul_le_mul cm
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right up dp.le)
      (by positivity : 0 ≤ 2*exp (-Λ)*exp 1))
    (by unfold rowBill; positivity) (by positivity)) ?_
  unfold gauge
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) dp.ne',Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_div (by positivity) (by norm_num),one_div,log_inv]
  simp only [Real.log_pow,Real.log_exp]
  push_cast
  have a (x : ℝ) (p : 0 < x) (h : x ≤ 8) : log x ≤ log Λ :=
    Real.log_le_log p (by linarith [r.large])
  linarith only [r.pay,r.ratio,r.lg,a 8 (by norm_num) le_rfl,a 2 (by norm_num) (by norm_num),
    a 4 (by norm_num) (by norm_num)]

end Reserve

end Lovasz.Ten.Layers
end

end PartPacketReserve

/- Lovasz.PacketPalette -/
section PartPacketPalette

/-! # A large but polynomial number of colors and a common tolerance -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Selection Lovasz.Simplified
variable {V I C : Type} [Fintype V] {Γ : SimpleGraph V} {R : Weight V}
  {key : V → I} {d m : ℕ} {H u η Λ : ℝ}
variable {D : ℝ}

def hues (Λ : ℝ) : ℕ := ⌈Λ^1500⌉₊

namespace Room
variable (r : Room d D Λ)
include r

lemma palette : 0 < hues Λ ∧ (hues Λ:ℝ) ≤ Λ^1600 ∧
    (hues Λ:ℝ) ≤ Λ^2000 ∧ 2/(hues Λ:ℝ) ≤ (1/Λ)/16 := by
  have lp := r.lp
  have lb : Λ^1500 ≤ (hues Λ:ℝ) := Nat.le_ceil _
  have hp := (show 0 < Λ^1500 by positivity).trans_le lb
  have he : (hues Λ:ℝ) < Λ^1500 + 1 := Nat.ceil_lt_add_one (by positivity)
  have up : (hues Λ:ℝ) ≤ Λ^1600 := by
    calc
      _ ≤ Λ^1501 := by
        rw [show Λ^1501 = Λ*Λ^1500 from pow_succ' Λ 1500]
        linarith only [he,show 1 ≤ Λ^1500 from one_le_pow₀ r.one,mul_le_mul_of_nonneg_right
          (by linarith [r.large] : 2 ≤ Λ) (pow_nonneg lp.le 1500)]
      _ ≤ _ := pow_le_pow_right₀ r.one (by decide)
  refine ⟨by exact_mod_cast hp,up,up.trans (pow_le_pow_right₀ r.one (by decide)),?_⟩
  rw [show (1/Λ)/16 = 1/(Λ*16) by field_simp,div_le_div_iff₀ hp (by positivity)]
  have a : Λ^2 ≤ Λ^1500 := pow_le_pow_right₀ r.one (by decide)
  linarith only [a,lb,mul_le_mul_of_nonneg_right
    (by linarith [r.large] : 32 ≤ Λ) lp.le]

lemma tol_small : 2*tolerance Λ ≤ 1/Λ^1000 := by
  have lp := r.lp
  rw [tolerance,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ Λ * Λ^1000 := mul_le_mul_of_nonneg_right (by linarith [r.large]) (by positivity)
    _ = Λ^1001 := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ r.one (by decide)

end Room

end Lovasz.Ten.Layers
end

end PartPacketPalette

/- Lovasz.PacketQuota -/
section PartPacketQuota

/-! # Integral multiplicities for all roles, including the optional omission -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Roles
variable {b q n m k : ℕ} {j : Fin q}

/-- The parameter b is one on a single bipartite shore and two when
both lifts of an original compete for a slot. The index j is the last class. -/
def count (b : ℕ) (j : Fin q) (n : ℕ) (i : Fin q) :=
  n / (b*q) + if i = j then n % (b*q) / b else 0

def missed (b q n : ℕ) := (n % (b*q)) % b

def quota (j : Fin q) (n : ℕ) : Option (Fin b × Fin q) → ℕ
  | none => missed b q n
  | some a => count b j n a.2

lemma divide (b q n : ℕ) : b*(q*(n/(b*q)) + n%(b*q)/b) + missed b q n = n := by
  rw [Nat.mul_add,← Nat.mul_assoc,add_assoc,missed,Nat.div_add_mod,Nat.div_add_mod]

lemma ordinary (b : ℕ) (j : Fin q) (n : ℕ) :
    ∑ i, count b j n i = q*(n/(b*q)) + n%(b*q)/b := by
  simp [count,sum_add_distrib]

theorem total (b : ℕ) (j : Fin q) (n : ℕ) :
    ∑ i : Option (Fin b × Fin q), quota j n i = n := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [quota,ordinary,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [add_comm,divide]

lemma missing (b q n : ℕ) : missed b q n = n % b := by
  exact Nat.mod_mod_of_dvd n (dvd_mul_right b q)

lemma full (dv : b*q ∣ k) (j : Fin q) (i : Fin q) :
    count b j k i = k / (b*q) := by
  simp [count,Nat.mod_eq_zero_of_dvd dv]

lemma full_missed (dv : b*q ∣ k) : missed b q k = 0 := by
  simp [missed,Nat.mod_eq_zero_of_dvd dv]

lemma class_total (bp : 0 < b) (j : Fin q) (n : ℕ) : ∑ i, count b j n i = n/b := by
  have a := divide b q n
  rw [missing] at a
  have eq := Nat.div_add_mod n b
  rw [ordinary]
  exact Nat.eq_of_mul_eq_mul_left bp (Nat.add_right_cancel (a.trans eq.symm))

def seats (b : ℕ) (j : Fin q) (n : ℕ) (I : Finset (Fin q)) :=
  ∑ i ∈ I, count b j n i

lemma seats_eq (b : ℕ) (j : Fin q) (n : ℕ) (I : Finset (Fin q)) :
    seats b j n I = I.card*(n/(b*q)) + if j ∈ I then n%(b*q)/b else 0 := by
  simp [seats,count,sum_add_distrib]

lemma seats_bound (bp : 0 < b) (j : Fin q) (n : ℕ) (I : Finset (Fin q)) :
    seats b j n I ≤ n := by
  have a : seats b j n I ≤ ∑ i, count b j n i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [class_total bp] at a
  exact a.trans (Nat.div_le_self _ _)

end Roles

end Lovasz.Ten.Layers
end

end PartPacketQuota

/- Lovasz.PacketDensity -/
section PartPacketDensity

/-! # Uniform and exceptional-block errors of union densities -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Roles
variable {b q n m k : ℕ} {j : Fin q}

variable {I : Finset (Fin q)}

def ideal (b : ℕ) (I : Finset (Fin q)) := (I.card:ℝ) / ↑(b*q)
def rate (b : ℕ) (j : Fin q) (I : Finset (Fin q)) (n : ℕ) := (seats b j n I:ℝ) / n

lemma ideal_unit (bp : 0 < b) (I : Finset (Fin q)) :
    0 ≤ ideal b I ∧ ideal b I ≤ 1 := by
  have c : I.card ≤ b*q :=
    (show I.card ≤ q by simpa using I.card_le_univ).trans (Nat.le_mul_of_pos_left _ bp)
  exact ⟨by unfold ideal; positivity,div_le_one_of_le₀ (by exact_mod_cast c) (by positivity)⟩

lemma rate_unit (bp : 0 < b) (j : Fin q) (I : Finset (Fin q)) (n : ℕ) :
    0 ≤ rate b j I n ∧ rate b j I n ≤ 1 :=
  ⟨by unfold rate; positivity,
    div_le_one_of_le₀ (by exact_mod_cast seats_bound bp j n I) (by positivity)⟩

lemma ideal_count (hp : 0 < b*q) (I : Finset (Fin q)) :
    ideal b I * ↑(b*q) = (I.card:ℝ) :=
  div_mul_cancel₀ _ (by exact_mod_cast hp.ne')

lemma uniform (hp : 0 < b*q) (dv : b*q ∣ n) (j : Fin q) (I : Finset (Fin q)) :
    (seats b j n I : ℝ) = ideal b I * n := by
  have e : (n:ℝ) = ↑(b*q) * (↑(n/(b*q)):ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' dv).symm
  have t : seats b j n I = I.card*(n/(b*q)) := by
    simp [seats_eq,Nat.mod_eq_zero_of_dvd dv]
  rw [t,Nat.cast_mul]
  conv_rhs => rw [e,← mul_assoc,ideal_count hp]

lemma rounding (hp : 0 < b*q) (j : Fin q) (I : Finset (Fin q)) (n : ℕ) :
    |(seats b j n I:ℝ)-ideal b I * n| ≤ ↑(b*q) := by
  let u := if j ∈ I then n%(b*q)/b else 0
  have eq : (seats b j n I:ℝ) = (I.card:ℝ) * ↑(n/(b*q)) + u := by
    exact_mod_cast seats_eq b j n I
  have rem : (n:ℝ) = ↑(b*q) * (↑(n/(b*q)):ℝ) + ↑(n%(b*q)) := by
    exact_mod_cast (Nat.div_add_mod n (b*q)).symm
  have mod : (↑(n%(b*q)):ℝ) ≤ ↑(b*q) := by exact_mod_cast (Nat.mod_lt n hp).le
  have um : (u:ℝ) ≤ ↑(n%(b*q)) := by
    have a : u ≤ n%(b*q) := by
      unfold u
      split
      · exact Nat.div_le_self _ _
      exact Nat.zero_le _
    exact_mod_cast a
  have bp : 0 < b := Nat.pos_of_mul_pos_right hp
  obtain ⟨i,j'⟩ := ideal_unit bp I
  have a := mul_le_mul_of_nonneg_right j' (show (0:ℝ) ≤ ↑(n%(b*q)) by positivity)
  rw [eq]
  conv_lhs => arg 1; rhs; rw [rem,mul_add,← mul_assoc,ideal_count hp]
  rw [abs_le]
  constructor <;> linarith only [um,mod,a,show (0:ℝ) ≤ u by positivity,
    show (0:ℝ) ≤ ideal b I * ↑(n%(b*q)) by positivity]

lemma rate_error (hp : 0 < b*q) (j : Fin q) (I : Finset (Fin q))
    (np : 0 < n) :
    |rate b j I n-ideal b I| * n ≤ ↑(b*q) := by
  have pos : (0:ℝ) < n := by exact_mod_cast np
  rw [← abs_of_pos pos,← abs_mul,sub_mul,rate,div_mul_cancel₀ _ pos.ne']
  exact rounding hp j I n

end Roles

end Lovasz.Ten.Layers
end

end PartPacketDensity

/- Lovasz.PacketSeat -/
section PartPacketSeat

/-! # Allocating distinct slots with the prescribed multiplicities -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Roles
variable {b q n m k : ℕ} {j : Fin q}

variable {X : Type} [Fintype X]

abbrev Slot (b : ℕ) (j : Fin q) (n : ℕ) :=
  Σ a : Option (Fin b × Fin q), Fin (quota j n a)

def pack (b : ℕ) (j : Fin q) (X : Type) [Fintype X] :
    X ≃ Slot b j (Fintype.card X) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sigma]; simp [total b j])

def role (b : ℕ) (j : Fin q) (x : X) : Option (Fin b × Fin q) := (pack b j X x).1

lemma alloc (j : Fin q) (e : Equiv.Perm X) (a : Option (Fin b × Fin q)) :
    (∑ x : X, if role b j (e x) = a then 1 else 0) = quota j (Fintype.card X) a := by
  let f := fun u : Slot b j (Fintype.card X) => if u.1 = a then (1:ℕ) else 0
  change ∑ x, f ((e.trans (pack b j X)) x) = _
  rw [Equiv.sum_comp,Fintype.sum_sigma]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · simp [f]
  intro c _ ne
  simp [f,ne]

def accepts (a : Fin b) (I : Finset (Fin q)) (r : Option (Fin b × Fin q)) :=
  ∃ i ∈ I, r = some (a,i)

def eligible (j : Fin q) (a : Fin b) (I : Finset (Fin q)) (X : Type) [Fintype X] :=
  univ.filter fun x : X => accepts a I (role b j x)

lemma mem_eligible (j : Fin q) (a : Fin b) (I : Finset (Fin q)) (x : X) :
    x ∈ eligible j a I X ↔ accepts a I (role b j x) := by
  simp [eligible]

lemma separate {a c : Fin b} (ne : a ≠ c) (I J : Finset (Fin q)) (j : Fin q)
    (X : Type) [Fintype X] :
    Disjoint (eligible j a I X) (eligible j c J X) := by
  refine disjoint_left.mpr fun x l r => ?_
  obtain ⟨i,_,hi⟩ := (mem_eligible ..).mp l
  obtain ⟨u,_,hu⟩ := (mem_eligible ..).mp r
  exact ne (congrArg Prod.fst (Option.some.inj (hi.symm.trans hu)))

lemma eligible_card (j : Fin q) (a : Fin b) (I : Finset (Fin q)) (X : Type)
    [Fintype X] : (eligible j a I X).card = seats b j (Fintype.card X) I := by
  have local_eq (x : X) :
      (if accepts a I (role b j x) then 1 else 0) =
        ∑ i ∈ I, if role b j x = some (a,i) then (1:ℕ) else 0 := by
    split
    · next h =>
      obtain ⟨i,hi,e⟩ := h
      simp [e,hi]
    · next h =>
      exact (sum_eq_zero fun i hi => by simp [show role b j x ≠ some (a,i) from
        fun e => h ⟨i,hi,e⟩]).symm
  have eq : (eligible j a I X).card =
      ∑ x : X, if accepts a I (role b j x) then (1:ℕ) else 0 := by
    simp [eligible]
  rw [eq]
  simp only [local_eq]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => alloc j (Equiv.refl X) (some (a,i))

end Roles

end Lovasz.Ten.Layers
end

end PartPacketSeat

/- Lovasz.PacketShuffle -/
section PartPacketShuffle

/-! # A uniform permutation at each block with the product law -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Shuffle
open Lovasz.Sample Lovasz.Simplified
variable {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)] {i j : I}

abbrev Draw (X : I → Type) := ∀ i, Equiv.Perm (X i)

def law (X : I → Type) [∀ i, Fintype (X i)] (i : I) (_ : Equiv.Perm (X i)) :=
  1 / (Fintype.card (Equiv.Perm (X i)) : ℝ)

omit [Fintype I] in
lemma valid (X : I → Type) [∀ i, Fintype (X i)] (i : I) :
    law X i ∈ laws (Equiv.Perm (X i)) := by
  have h : (0:ℝ) < Fintype.card (Equiv.Perm (X i)) := by exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => by unfold law; positivity,?_⟩
  simp [law,h.ne']

def avg (f : Draw X → ℝ) := E (law X) f

lemma const (a : ℝ) : avg (fun _ : Draw X => a) = a := E_const (valid X) a

lemma sum {Y : Type} (S : Finset Y) (z : Draw X → Y → ℝ) :
    avg (fun t => ∑ a ∈ S, z t a) = ∑ a ∈ S, avg (fun t => z t a) := E_sum _ S z

lemma scale (a : ℝ) (f : Draw X → ℝ) :
    avg (fun t => a*f t) = a*avg f := E_mul _ _ _

lemma uniform (e : Equiv.Perm (Draw X)) (f : Draw X → ℝ) :
    avg (fun t => f (e t)) = avg f := by
  unfold avg E
  exact Equiv.sum_comp e (fun t => joint (law X) t * f t)

def changeAt (i : I) (e : Equiv.Perm (X i)) : Draw X :=
  Function.update (fun k => Equiv.refl (X k)) i e

def shuffle (p : Draw X) : Equiv.Perm (Draw X) where
  toFun t i := (p i).trans (t i)
  invFun t i := (p i).symm.trans (t i)
  left_inv t := by ext; simp
  right_inv t := by ext; simp

def swap (i : I) (x y : X i) := shuffle (changeAt i (Equiv.swap x y))

omit [Fintype I] [∀ i, Fintype (X i)] in
lemma swap_at (i : I) (x y z : X i) (t : Draw X) :
    swap i x y t i z = t i (Equiv.swap x y z) := by
  simp [swap,shuffle,changeAt]

omit [Fintype I] [∀ i, Fintype (X i)] in
lemma swap_away (ne : i ≠ j) (x y : X i) (t : Draw X) :
    swap i x y t j = t j := by
  ext
  simp [swap,shuffle,changeAt,ne.symm]

lemma sel_sum {Y : Type} [Fintype Y] (A : Finset Y) (e : Equiv.Perm Y) :
    ∑ x, sel A (e x) = (A.card:ℝ) := by
  rw [Equiv.sum_comp]
  simpa using sum_sel A (fun _ => 1)

end Shuffle

end Lovasz.Ten.Layers
end

end PartPacketShuffle

/- Lovasz.PacketMarginal -/
section PartPacketMarginal

/-! # Exact marginals and joint probabilities on different blocks -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Shuffle
open Lovasz.Sample Lovasz.Simplified
variable {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)] {i j : I}

variable {a u : X i} {v : X j} {A B : Finset (X i)} {C : Finset (X j)}

/-- Average over all the permitted source positions. Outside these
positions the product is zero, which includes the forbidden diagonal. -/
lemma exchange (a : X i) (A D : Finset (X i)) (g : Draw X → ℝ)
    (stable : ∀ u ∈ D, ∀ t, g (swap i a u t) = g t)
    (zero : ∀ u ∉ D, ∀ t : Draw X, sel A (t i u) * g t = 0) :
    (D.card:ℝ) * avg (fun t : Draw X => sel A (t i a)*g t) = A.card * avg g := by
  have eq (u : X i) (h : u ∈ D) :
      avg (fun t : Draw X => sel A (t i a)*g t) =
        avg (fun t : Draw X => sel A (t i u)*g t) := by
    rw [← uniform (swap i a u) (fun t => sel A (t i a)*g t)]
    simp only [stable u h,swap_at,Equiv.swap_apply_left]
  calc
    _ = ∑ _u ∈ D, avg (fun t : Draw X => sel A (t i a)*g t) := by
      rw [sum_const,nsmul_eq_mul]
    _ = ∑ u ∈ D, avg (fun t : Draw X => sel A (t i u)*g t) := sum_congr rfl eq
    _ = avg (fun t : Draw X => ∑ u ∈ D, sel A (t i u)*g t) :=
      (sum D (fun t u => sel A (t i u)*g t)).symm
    _ = avg (fun t : Draw X => A.card*g t) := by
      congr 1
      funext t
      have e : ∑ u ∈ D, sel A (t i u)*g t = ∑ u, sel A (t i u)*g t :=
        sum_subset (subset_univ D) (fun u _ nu => zero u nu t)
      rw [e,← Finset.sum_mul,sel_sum]
    _ = _ := scale _ _

def fraction {Y : Type} [Fintype Y] (A : Finset Y) := (A.card:ℝ)/Fintype.card Y

lemma marginal (a : X i) (A : Finset (X i)) :
    avg (fun t : Draw X => sel A (t i a)) = fraction A := by
  have h := exchange a A univ (fun _ => 1) (by simp) (by simp)
  simp only [mul_one,const,card_univ] at h
  have pos : (0:ℝ) < Fintype.card (X i) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩)
  exact (eq_div_iff pos.ne').mpr ((mul_comm _ _).trans h)

lemma independent (ne : i ≠ j) (a : X i) (v : X j)
    (A : Finset (X i)) (C : Finset (X j)) :
    avg (fun t : Draw X => sel A (t i a) * sel C (t j v)) = fraction A * fraction C := by
  have h := exchange a A univ (fun t => sel C (t j v))
    (fun u _ t => by rw [swap_away ne]) (by simp)
  rw [card_univ,marginal] at h
  have pos : (0:ℝ) < Fintype.card (X i) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩)
  rw [fraction,div_mul_eq_mul_div,eq_div_iff pos.ne',mul_comm]
  exact h
end Shuffle

end Lovasz.Ten.Layers
end

end PartPacketMarginal

/- Lovasz.PacketJoint -/
section PartPacketJoint

/-! # Sampling without replacement within a block -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Shuffle
open Lovasz.Sample Lovasz.Simplified
variable {I : Type} [Fintype I] {X : I → Type} [∀ i, Fintype (X i)] {i j : I}

variable {a u : X i} {A B : Finset (X i)}

lemma without_replacement (ne : a ≠ u) (dis : Disjoint A B) :
    ((Fintype.card (X i):ℝ)-1) *
      avg (fun t : Draw X => sel A (t i a) * sel B (t i u)) =
        A.card * fraction B := by
  have h := exchange a A (univ.erase u) (fun t => sel B (t i u))
  have stable : ∀ v ∈ univ.erase u, ∀ t : Draw X,
      sel B (swap i a v t i u) = sel B (t i u) := by
    intro v hv t
    rw [swap_at,Equiv.swap_apply_of_ne_of_ne ne.symm (ne_of_mem_erase hv).symm]
  have zero : ∀ v ∉ univ.erase u, ∀ t : Draw X, sel A (t i v) * sel B (t i u) = 0 := by
    intro v nv t
    have eq : v = u := by simpa using nv
    subst v
    by_cases e : t i u ∈ A
    · simp [sel,disjoint_left.mp dis e]
    simp [sel,e]
  have eq := h stable zero
  have pos : 0 < Fintype.card (X i) := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub pos,Nat.cast_one,marginal] at eq
  exact eq

lemma joint_unit (a u : X i) (A B : Finset (X i)) :
    let p := avg (fun t : Draw X => sel A (t i a) * sel B (t i u))
    0 ≤ p ∧ p ≤ 1 := by
  refine ⟨E_nn (valid X) (fun _ => mul_nonneg (sel_nn _ _) (sel_nn _ _)),?_⟩
  refine le_trans (E_le (valid X) (g := fun _ => 1) ?_) (const (X := X) 1).le
  intro t
  simpa using mul_le_mul (sel_le A (t i a)) (sel_le B (t i u)) (sel_nn _ _) zero_le_one

theorem joint_error (ne : a ≠ u) (dis : Disjoint A B) :
    |avg (fun t : Draw X => sel A (t i a) * sel B (t i u)) - fraction A * fraction B| ≤
      1 / Fintype.card (X i) := by
  have h := without_replacement ne dis
  have pos : (0:ℝ) < Fintype.card (X i) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩)
  have mul : fraction A * fraction B * Fintype.card (X i) = A.card * fraction B := by
    rw [fraction,mul_right_comm,div_mul_cancel₀ _ pos.ne']
  obtain ⟨lo,hi⟩ := joint_unit a u A B
  rw [le_div_iff₀ pos,← abs_of_pos pos,← abs_mul,sub_mul,mul,abs_le]
  constructor <;> linarith only [lo,hi,h]

end Shuffle

end Lovasz.Ten.Layers
end

end PartPacketJoint

/- Lovasz.PacketAddress -/
section PartPacketAddress

/-! # Addresses for one location or two competing lifts of an original -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Shuffle Roles
variable {V I : Type} {X : I → Type} {q b : ℕ} {j : Fin q} {u v : Sigma X}
  {a c : Fin b} {L M : Finset (Fin q)}

variable [∀ i, Fintype (X i)]

def onSlot (j : Fin q) (a : Fin b) (L : Finset (Fin q)) (u : Sigma X)
    (t : Draw X) := accepts a L (role b j (t u.1 u.2))

variable [Fintype I]

def signal (j : Fin q) (a : Fin b) (L : Finset (Fin q)) (u : Sigma X)
    (t : Draw X) := sel (eligible j a L (X u.1)) (t u.1 u.2)

omit [Fintype I] in
lemma signal_eq (j : Fin q) (a : Fin b) (L : Finset (Fin q)) (u : Sigma X) (t : Draw X) :
    signal j a L u t = if onSlot j a L u t then 1 else 0 := by
  exact if_congr (mem_eligible j a L _) rfl rfl

lemma signal_mean (j : Fin q) (a : Fin b) (L : Finset (Fin q)) (u : Sigma X) :
    avg (signal j a L u) = rate b j L (Fintype.card (X u.1)) := by
  unfold signal
  rw [Shuffle.marginal,fraction,eligible_card,rate]

/-- Two addresses of distinct originals. When the addresses name the
same block, the two eligible sets of roles must be disjoint. -/
theorem signal_pair (ne : u ≠ v) (apart : u.1 = v.1 → a ≠ c) :
    |avg (fun t => signal j a L u t * signal j c M v t) -
      avg (signal j a L u) * avg (signal j c M v)| ≤ 1 / Fintype.card (X u.1) := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨k,y⟩
  unfold signal
  rw [Shuffle.marginal,Shuffle.marginal]
  by_cases h : i = k
  · subst k
    have distinct : x ≠ y := fun e => ne (by rw [e])
    exact joint_error distinct (separate (apart rfl) L M j (X i))
  rw [Shuffle.independent h,sub_self,abs_zero]
  positivity

/-- Addresses record the block and the original position inside it.
A tag says which lift may accept this role. -/
structure Address (V : Type) (X : I → Type) (b : ℕ) where
  slot : V → Sigma X
  tag : V → Fin b

namespace Address
variable (p : Address V X b) (j : Fin q) (J : V → Finset (Fin q))

def mark (x : V) := signal j (p.tag x) (J x) (p.slot x)

def pick [Fintype V] (t : Draw X) :=
  univ.filter fun x => onSlot j (p.tag x) (J x) (p.slot x) t

omit [Fintype I] in
lemma label [Fintype V] (t : Draw X) (x : V) :
    sel (p.pick j J t) x = p.mark j J x t := by
  simp [mark,signal_eq,pick,sel]

lemma mean (x : V) : avg (p.mark j J x) =
    rate b j (J x) (Fintype.card (X (p.slot x).1)) := signal_mean ..

end Address

end Lovasz.Ten.Layers
end

end PartPacketAddress

/- Lovasz.PacketSplit -/
section PartPacketSplit

/-! # Splitting a connected set across a specified edge -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

variable {V : Type} {r : V → V → Prop} {A B C : Finset V} {x y z u v : V}

/-- Connectivity by propagation of arbitrary predicates within a finite set. -/
def Inside (r : V → V → Prop) (A : Finset V) (x y : V) : Prop :=
  ∀ p : V → Prop, p x → (∀ u ∈ A, ∀ v ∈ A, p u → r u v → p v) → p y

def Linked (r : V → V → Prop) (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, Inside r A x y

lemma Inside.refl (r : V → V → Prop) (A : Finset V) (x : V) :
    Inside r A x x := fun _ h _ => h

lemma Inside.step (e : Inside r A x y) (hy : y ∈ A) (hz : z ∈ A)
    (yz : r y z) : Inside r A x z :=
  fun p h go => go y hy z hz (e p h go) yz

lemma Inside.back (s : ∀ a b, r a b → r b a) (e : Inside r A x y) :
    Inside r A y x := by
  intro p h go
  by_contra no
  apply (e (fun u => ¬p u) no _) h
  exact fun u hu v hv a b c => a (go v hv u hu c (s _ _ b))

lemma linked_of_root (s : ∀ a b, r a b → r b a)
    (e : ∀ y ∈ A, Inside r A x y) : Linked r A :=
  fun u hu v hv p a go => e v hv p ((e u hu).back s p a go) go

lemma has_neighbor (h : Linked r A) (hx : x ∈ A) (many : 1 < A.card) :
    ∃ y ∈ A, x ≠ y ∧ r x y := by
  by_contra! no
  have sub : A ⊆ {x} := by
    intro z hz
    apply mem_singleton.mpr
    apply h x hx z hz (fun u => u = x) rfl
    rintro _ _ v hv rfl e
    exact (Classical.byContradiction fun ne => no v hv (Ne.symm ne) e)
  have a := card_le_card sub
  rw [card_singleton] at a
  omega

/-- Keep the part accessible from x while avoiding y, then put everything
else with y. Both parts remain connected. -/
theorem split_linked (s : ∀ a b, r a b → r b a) (h : Linked r A)
    (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) :
    ∃ B C : Finset V, B ∪ C = A ∧ Disjoint B C ∧ x ∈ B ∧ y ∈ C ∧
      Linked r B ∧ Linked r C := by
  let D := A.erase y
  let L := D.filter (Inside r D x)
  let M := A \ L
  have ld : L ⊆ D := filter_subset _ _
  have da : D ⊆ A := erase_subset _ _
  have la := ld.trans da
  have xl : x ∈ L := mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hx⟩,.refl _ _ _⟩
  have ym : y ∈ M := mem_sdiff.mpr ⟨hy,fun l => notMem_erase y A (ld l)⟩
  have grow (a b) (ha : a ∈ L) (hb : b ∈ D) (e : r a b) : b ∈ L :=
    mem_filter.mpr ⟨hb,(mem_filter.mp ha).2.step (ld ha) hb e⟩
  refine ⟨L,M,union_sdiff_of_subset la,disjoint_sdiff_self_right,xl,ym,?_,?_⟩
  · apply linked_of_root (x := x) s
    intro z hz p start go
    have g := (mem_filter.mp hz).2
    apply (g (fun u => u ∈ L ∧ p u) ⟨xl,start⟩ _).2
    rintro a _ b hb ⟨al,pa⟩ e
    have bl := grow a b al hb e
    exact ⟨bl,go a al b bl pa e⟩
  apply linked_of_root (x := y) s
  intro z hz p start go
  obtain ⟨za,zl⟩ := mem_sdiff.mp hz
  apply (h y hy z za (fun u => u ∈ L ∨ p u) (Or.inr start) _).resolve_left zl
  intro a ha b hb pa e
  by_cases bl : b ∈ L
  · exact .inl bl
  by_cases by' : b = y
  · exact .inr (by rw [by']; exact start)
  have al : a ∉ L := fun l => bl (grow _ _ l (mem_erase.mpr ⟨by',hb⟩) e)
  exact .inr (go a (mem_sdiff.mpr ⟨ha,al⟩) b (mem_sdiff.mpr ⟨hb,bl⟩)
    (pa.resolve_left al) e)

end Lovasz.Ten.Layers
end

end PartPacketSplit

/- Lovasz.PathChoice -/
section PartPathChoice

/-! # Simultaneous choice of disjoint path supports in the short-switch lemma -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Simplified

variable {V I : Type*} {Q : I → Type*} [Fintype V] [Fintype I] [∀ i, Fintype (Q i)]

private lemma cross_terms (u v e f : V → ℝ) {B R : ℝ} (bn : 0 ≤ B)
    (us : ∑ x, (u x)^2 ≤ B^2) (vs : ∑ x, (v x)^2 ≤ B^2)
    (em : ∑ x, e x ≤ R) (fm : ∑ x, f x ≤ R)
    (en : ∀ x, 0 ≤ e x) (fn : ∀ x, 0 ≤ f x)
    (sep : ∀ x, e x * f x = 0) :
    ∑ x, (u x + e x) * (v x + f x) ≤ B^2 + 2*B*R := by
  have point (w : V → ℝ) (cost : ∑ x, (w x)^2 ≤ B^2) (x : V) : w x ≤ B :=
    le_of_sq_le_sq ((single_le_sum (f := fun y => w y ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ x)).trans cost) bn
  have su : ∑ x, 2*((u x + e x) * (v x + f x)) ≤
      ∑ x, ((u x)^2 + (v x)^2 + 2*B*e x + 2*B*f x) := by
    apply sum_le_sum
    intro x _
    nlinarith only [sq_nonneg (u x - v x),sep x,
      mul_le_mul_of_nonneg_right (point u us x) (fn x),
      mul_le_mul_of_nonneg_right (point v vs x) (en x)]
  simp only [sum_add_distrib,← Finset.mul_sum] at su
  linarith only [su,us,vs,mul_le_mul_of_nonneg_left em bn,mul_le_mul_of_nonneg_left fm bn]

omit [Fintype V] [Fintype I] in
private lemma marginal_nn (p : (i : I) → Q i → ℝ) (hp : ∀ i, p i ∈ laws (Q i))
    (s : (i : I) → Q i → Set V) (i : I) (x : V) : 0 ≤ marginal p s i x :=
  sum_nonneg fun b _ => mul_nonneg ((hp i).1 b) (hit_nn _ _)

/-- Q i is the finite nonempty family of admissible candidates for pair i.
The end portions are confined to disjoint balls across pairs. No separation
between a middle and another pair's end portions is assumed. -/
theorem disjoint_paths_of_cheap_middle [∀ i, Nonempty (Q i)]
    (M H : (i : I) → Q i → Set V) {B R : ℝ} (bn : 0 ≤ B) (rn : 0 ≤ R)
    (separate : ∀ i j, i ≠ j → ∀ a b, Disjoint (H i a) (H j b))
    (ends : ∀ i a, ∑ x, hit (H i a) x ≤ R)
    (cheap : ∀ i, ∀ w : V → ℝ, (∀ x, 0 ≤ w x) → (∑ x, w x ^ 2) = 1 →
      ∃ a, ∑ x, w x * hit (M i a) x ≤ B)
    (few : (Fintype.card I : ℝ)^2 * (B^2 + 2*B*R) < 1) :
    ∃ y : (i : I) → Q i, ∀ i j, i ≠ j →
      Disjoint (M i (y i) ∪ H i (y i)) (M j (y j) ∪ H j (y j)) := by
  have choice (i : I) := middle_distribution (fun a => hit (M i a))
    (fun a x => hit_nn _ _) bn (cheap i)
  choose p hp cost using choice
  let u := marginal p M
  let h := marginal p H
  let S := fun i a => M i a ∪ H i a
  have hm (i : I) : ∑ x, h i x ≤ R := by
    unfold h marginal
    rw [sum_comm]
    calc
      _ ≤ ∑ b, p i b * R := sum_le_sum fun b _ => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ends i b) ((hp i).1 b)
      _ = _ := by rw [← Finset.sum_mul,(hp i).2,one_mul]
  have dom (i : I) (x : V) : marginal p S i x ≤ u i x + h i x := by
    unfold u h marginal
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro b _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ ((hp i).1 b)
    by_cases m : x ∈ M i b <;> by_cases a : x ∈ H i b <;> norm_num [S,hit,m,a]
  apply disjoint_of_means p hp S (by positivity) _ few
  intro i j ne
  have sep (x : V) : h i x * h j x = 0 := by
    unfold h marginal
    rw [Finset.sum_mul]
    apply sum_eq_zero
    intro a _
    rw [Finset.mul_sum]
    apply sum_eq_zero
    intro b _
    by_cases hx : x ∈ H i a
    · have no := Set.disjoint_left.mp (separate i j ne a b) hx
      simp [hit,no]
    · simp [hit,hx]
  refine le_trans ?_ (cross_terms (u i) (u j) (h i) (h j) bn (cost i) (cost j)
    (hm i) (hm j) (marginal_nn p hp H i) (marginal_nn p hp H j) sep)
  exact sum_le_sum fun x _ => mul_le_mul (dom i x) (dom j x) (marginal_nn p hp S j x)
    ((marginal_nn p hp S i x).trans (dom i x))

end Lovasz.Simplified
end

end PartPathChoice

/- Lovasz.Pruning -/
section PartPruning

/-! # The deletion argument at the start of Section 6 -/


open SimpleGraph
open scoped Classical
namespace Lovasz

variable {V : Type*} {G : SimpleGraph V}

lemma edges_eq [Fintype V] [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_edgeSet]

theorem Regular.edge_count [Fintype V] {d : ℕ} (reg : Regular G d) :
    2 * G.edgeSet.ncard = Fintype.card V * d := by
  classical
  rw [edges_eq, ← G.sum_degrees_eq_twice_card_edges]
  have eq (v : V) : G.degree v = d := regular_iff.mp reg v
  simp [eq]

/-- Deleting one low-degree vertex leaves a strict surplus of edges. -/
theorem surplus_after_delete [Fintype V] {k : ℕ} (dense : k * Fintype.card V ≤ G.edgeSet.ncard)
    (x : V) (low : (G.neighborSet x).ncard < k) :
    k * Fintype.card ({x}ᶜ : Set V) < (G.induce {x}ᶜ).edgeSet.ncard := by
  classical
  rw [ncard_neighborSet] at low
  rw [edges_eq] at dense
  rw [edges_eq, G.card_edgeFinset_induce_compl_singleton,
    G.card_edgeFinset_deleteIncidenceSet, Fintype.card_compl_set, @Fintype.card_unique ({x} : Set V)]
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have h : k * (Fintype.card V - 1) + k = k * Fintype.card V := by
    rw [← Nat.mul_succ, show (Fintype.card V - 1).succ = Fintype.card V by omega]
  omega

private theorem vertices_of_edge {V : Type*} (G : SimpleGraph V)
    (h : 0 < G.edgeSet.ncard) : Nonempty V := by
  obtain ⟨e, _⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
  induction e with
  | h x y => exact ⟨x⟩

universe u

/-- A nonempty graph with at least k times as many edges as vertices
has a nonempty induced subgraph of minimum degree at least k.
The embedding retains the bound on its order. -/
theorem prune {k : ℕ} {V : Type u} [Fintype V] (G : SimpleGraph V)
    (ne : Nonempty V) (dense : k * Fintype.card V ≤ G.edgeSet.ncard) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
      Fintype.card W ≤ Fintype.card V ∧ Nonempty (H ↪g G) ∧
      ∀ x, k ≤ (H.neighborSet x).ncard := by
  classical
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases good : ∀ x, k ≤ (G.neighborSet x).ncard
    · exact ⟨V, inferInstance, G, ne, hn.le, ⟨RelEmbedding.refl _⟩, good⟩
    push Not at good
    obtain ⟨x, low⟩ := good
    have step := surplus_after_delete dense x low
    have smaller : Fintype.card ({x}ᶜ : Set V) < n := by
      rw [Fintype.card_compl_set, @Fintype.card_unique ({x} : Set V), hn]
      have pos := Fintype.card_pos_iff.mpr ne
      omega
    have ne' := vertices_of_edge _ (lt_of_le_of_lt (Nat.zero_le _) step)
    obtain ⟨W, fw, H, nw, size, ⟨emb⟩, deg⟩ :=
      ih _ smaller (G.induce {x}ᶜ) ne' step.le rfl
    exact ⟨W, fw, H, nw, size.trans smaller.le,
      ⟨emb.trans (SimpleGraph.Embedding.induce _)⟩, deg⟩

end Lovasz

end PartPruning

/- Lovasz.RealPruning -/
section PartRealPruning

/-! # Pruning with the actual real-valued cutoff of Section 4 -/


open SimpleGraph
open scoped Classical
namespace Lovasz.Simplified

variable {V : Type*} {G : SimpleGraph V}

theorem surplus_real [Fintype V] {k : ℝ} (dense : k * Fintype.card V ≤ G.edgeSet.ncard)
    (x : V) (low : ((G.neighborSet x).ncard : ℝ) < k) :
    k * Fintype.card ({x}ᶜ : Set V) < ((G.induce {x}ᶜ).edgeSet.ncard : ℝ) := by
  classical
  rw [ncard_neighborSet] at low
  rw [edges_eq] at dense
  rw [edges_eq, G.card_edgeFinset_induce_compl_singleton,
    G.card_edgeFinset_deleteIncidenceSet, Fintype.card_compl_set, @Fintype.card_unique ({x} : Set V)]
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [Nat.cast_sub pos, Nat.cast_one]
  have cut : (G.edgeFinset.card : ℝ) ≤ ((G.edgeFinset.card - G.degree x : ℕ) : ℝ) + G.degree x := by
    have t : G.edgeFinset.card ≤ (G.edgeFinset.card - G.degree x) + G.degree x := by omega
    exact_mod_cast t
  linarith

private theorem vertices_of_edge {V : Type*} (G : SimpleGraph V)
    (h : 0 < G.edgeSet.ncard) : Nonempty V := by
  obtain ⟨e, _⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
  induction e with
  | h x y => exact ⟨x⟩

universe u

/-- A nonempty graph with at least k times as many edges as vertices
has a nonempty induced subgraph of minimum degree at least k.
The embedding retains the bound on its order. -/
theorem prune_real {k : ℝ} (kn : 0 ≤ k) {V : Type u} [Fintype V] (G : SimpleGraph V)
    (ne : Nonempty V) (dense : k * Fintype.card V ≤ G.edgeSet.ncard) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
      Fintype.card W ≤ Fintype.card V ∧ Nonempty (H ↪g G) ∧
      ∀ x, k ≤ ((H.neighborSet x).ncard : ℝ) := by
  classical
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases good : ∀ x, k ≤ (G.neighborSet x).ncard
    · exact ⟨V, inferInstance, G, ne, hn.le, ⟨RelEmbedding.refl _⟩, good⟩
    push Not at good
    obtain ⟨x, low⟩ := good
    have step := surplus_real dense x low
    have smaller : Fintype.card ({x}ᶜ : Set V) < n := by
      rw [Fintype.card_compl_set, @Fintype.card_unique ({x} : Set V), hn]
      have pos := Fintype.card_pos_iff.mpr ne
      omega
    have ep := (mul_nonneg kn (Nat.cast_nonneg (Fintype.card ({x}ᶜ : Set V)))).trans_lt step
    have ne' := vertices_of_edge (G.induce {x}ᶜ) (by exact_mod_cast ep)
    obtain ⟨W, fw, H, nw, size, ⟨emb⟩, deg⟩ :=
      ih _ smaller (G.induce {x}ᶜ) ne' step.le rfl
    exact ⟨W, fw, H, nw, size.trans smaller.le,
      ⟨emb.trans (SimpleGraph.Embedding.induce _)⟩, deg⟩

end Lovasz.Simplified

end PartRealPruning

/- Lovasz.Switch -/
section PartSwitch

/-!
# Two states of a switch

Name opposite terminals a and d so they are never paired. The other two
terminals are indexed by a Boolean. Flipping the Boolean exchanges them.
The two decompositions may use entirely different internal edges.
-/


open SimpleGraph
open scoped Classical
namespace Lovasz

variable {V : Type*} {G H : SimpleGraph V} {u v x : V}

abbrev traceGraph (p : G.Walk u v) : SimpleGraph V := p.toSubgraph.spanningCoe

lemma trace_reach (p : G.Walk u v) (le : traceGraph p ≤ H)
    (hx : x ∈ p.support) : H.Reachable u x := by
  have h := p.toSubgraph_connected ⟨u, p.start_mem_verts_toSubgraph⟩
    ⟨x, p.mem_verts_toSubgraph.mpr hx⟩
  exact h.map (⟨Subtype.val, fun e => le e⟩ : p.toSubgraph.coe →g H)

lemma trace_degree (p : G.Walk u v) (hp : p.IsPath) (hn : u ≠ v)
    (hx : x ∈ p.support) :
    ((traceGraph p).neighborSet x).ncard = if x = u ∨ x = v then 1 else 2 := by
  change (p.toSubgraph.neighborSet x).ncard = _
  by_cases hs : x = u
  · subst x
    rw [hp.neighborSet_toSubgraph_startpoint (Walk.not_nil_of_ne hn)]
    simp
  by_cases he : x = v
  · subst x
    rw [hp.neighborSet_toSubgraph_endpoint (Walk.not_nil_of_ne hn)]
    simp
  rw [ite_eq_right (not_or.mpr ⟨hs, he⟩)]
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  exact hp.ncard_neighborSet_toSubgraph_internal_eq_two
    (fun h => hs (by simp [h])) (lt_of_le_of_ne hi (fun h => he (by simp [h])))

/-- In a finite union of cycles a simple path can be bypassed along the rest
of its cycle. The path is given in the ambient graph G, so transfer it to H. -/
theorem bypass_path [Finite V] (h : H.IsCycles) (p : G.Walk u v)
    (hp : p.IsPath) (le : traceGraph p ≤ H) :
    (H \ traceGraph p).Reachable u v := by
  have he : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e
    induction e with
    | h a b =>
      intro hab
      exact le (Walk.adj_toSubgraph_iff_mem_edges.mpr hab)
  have eq : traceGraph (p.transfer H he) = traceGraph p := by
    ext a b
    simp only [traceGraph, Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges,
      Walk.edges_transfer]
  rw [← eq]
  exact (h.reachable_sdiff_toSubgraph_spanningCoe _ (hp.transfer he)).symm

/-- The definition at the start of Section 4, with a fixed naming of the
four terminals and with all unused edges discarded. -/
structure Switch (G : SimpleGraph V) where
  site : Set V
  a : V
  d : V
  mid : Bool → V
  left : ∀ b, G.Walk a (mid b)
  right : ∀ b, G.Walk d (mid (!b))
  left_path : ∀ b, (left b).IsPath
  right_path : ∀ b, (right b).IsPath
  left_ne : ∀ b, a ≠ mid b
  right_ne : ∀ b, d ≠ mid (!b)
  separate : ∀ b x, x ∈ (left b).support → x ∈ (right b).support → False
  cover : ∀ b x, x ∈ site ↔ x ∈ (left b).support ∨ x ∈ (right b).support

namespace Switch
variable (S : Switch G)

def terminal (x : V) : Prop := x = S.a ∨ x = S.d ∨ ∃ b, x = S.mid b

def state (b : Bool) := traceGraph (S.left b) ⊔ traceGraph (S.right b)

theorem state_le (b : Bool) : S.state b ≤ G :=
  sup_le (S.left b).toSubgraph.spanningCoe_le (S.right b).toSubgraph.spanningCoe_le

theorem mem_of_adj {b : Bool} (e : (S.state b).Adj u v) : u ∈ S.site := by
  rw [S.cover b]
  exact Or.imp Walk.mem_support_of_adj_toSubgraph Walk.mem_support_of_adj_toSubgraph e

theorem a_mem : S.a ∈ S.site := (S.cover false _).mpr (.inl (S.left false).start_mem_support)
theorem d_mem : S.d ∈ S.site := (S.cover false _).mpr (.inr (S.right false).start_mem_support)

theorem terminal_iff (b : Bool) :
    S.terminal x ↔ (x = S.a ∨ x = S.mid b) ∨ (x = S.d ∨ x = S.mid (!b)) := by
  cases b <;> simp only [terminal, Bool.exists_bool, Bool.not_true, Bool.not_false] <;> tauto

theorem degree (b : Bool) (hx : x ∈ S.site) :
    ((S.state b).neighborSet x).ncard = if S.terminal x then 1 else 2 := by
  rcases (S.cover b x).mp hx with l | r
  · have out := S.separate b x l
    have eq : (S.state b).neighborSet x = (traceGraph (S.left b)).neighborSet x := by
      ext y
      exact ⟨fun h => Or.resolve_right h (fun e => out (Walk.mem_support_of_adj_toSubgraph e)),
        Or.inl⟩
    have other : ¬ (x = S.d ∨ x = S.mid (!b)) := by
      rintro (rfl | rfl)
      · exact out (S.right b).start_mem_support
      · exact out (S.right b).end_mem_support
    rw [eq, trace_degree _ (S.left_path b) (S.left_ne b) l, S.terminal_iff b, or_iff_left other]
    split <;> simp
  · have out : x ∉ (S.left b).support := fun l => S.separate b x l r
    have eq : (S.state b).neighborSet x = (traceGraph (S.right b)).neighborSet x := by
      ext y
      exact ⟨fun h => Or.resolve_left h (fun e => out (Walk.mem_support_of_adj_toSubgraph e)),
        Or.inr⟩
    have other : ¬ (x = S.a ∨ x = S.mid b) := by
      rintro (rfl | rfl)
      · exact out (S.left b).start_mem_support
      · exact out (S.left b).end_mem_support
    rw [eq, trace_degree _ (S.right_path b) (S.right_ne b) r, S.terminal_iff b, or_iff_right other]
    split <;> simp

theorem reach_site {b : Bool} (le : S.state b ≤ H) (join : H.Reachable S.a S.d)
    (hx : x ∈ S.site) : H.Reachable S.a x := by
  rcases (S.cover b x).mp hx with l | r
  · exact trace_reach _ (le_sup_left.trans le) l
  · exact join.trans (trace_reach _ (le_sup_right.trans le) r)

/-- If the two old paths are on different cycles, deleting both still
leaves the first pair of endpoints joined outside the switch. -/
theorem bypass_split [Finite V] {b : Bool} (cycles : H.IsCycles)
    (le : S.state b ≤ H) (split : ¬ H.Reachable S.a S.d) :
    (H \ S.state b).Reachable S.a (S.mid b) := by
  have h := bypass_path cycles (S.left b) (S.left_path b) (le_sup_left.trans le)
  apply lift_reachable h
  intro x y hx e
  apply Adj.reachable
  refine ⟨e.1, fun bad => ?_⟩
  have r := Or.resolve_left bad e.2
  have hd : H.Reachable S.d x :=
    trace_reach (S.right b) (le_sup_right.trans le) (Walk.mem_support_of_adj_toSubgraph r)
  exact split ((hx.mono sdiff_le).trans hd.symm)

/-- The new pairing joins the two old cycles, even if the switch reroutes
every internal vertex. Only the exterior of the switch must be preserved. -/
theorem join_flip [Finite V] {b : Bool} {K : SimpleGraph V} (cycles : H.IsCycles)
    (le : S.state b ≤ H) (split : ¬ H.Reachable S.a S.d)
    (outside : H \ S.state b ≤ K) (newState : S.state (!b) ≤ K) :
    K.Reachable S.a S.d := by
  have ha := (S.bypass_split cycles le split).mono outside
  have hd := trace_reach (S.right (!b)) (le_sup_right.trans newState)
    (S.right (!b)).end_mem_support
  rw [Bool.not_not] at hd
  exact ha.trans hd.symm

end Switch
end Lovasz

end PartSwitch

/- Lovasz.Translates -/
section PartTranslates

/-!
# Disjoint translates with adjacent roots

A counting proof of the first step of Section 5.1. Count automorphisms,
so no probability distribution or choice of random representatives is needed.
-/


open SimpleGraph
namespace Lovasz
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Transport a switch along any injective graph homomorphism. -/
def Switch.map (S : Switch G) (f : G →g H) (hf : Function.Injective f) : Switch H where
  site := f '' S.site
  a := f S.a
  d := f S.d
  mid b := f (S.mid b)
  left b := (S.left b).map f
  right b := (S.right b).map f
  left_path b := (S.left_path b).map hf
  right_path b := (S.right_path b).map hf
  left_ne b h := S.left_ne b (hf h)
  right_ne b h := S.right_ne b (hf h)
  separate b x := by
    simp only [Walk.support_map, List.mem_map]
    rintro ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    exact S.separate b u hu (hf he ▸ hv)
  cover b x := by
    simp only [Set.mem_image, Walk.support_map, List.mem_map, S.cover b]
    constructor
    · rintro ⟨v, h | h, rfl⟩
      · exact .inl ⟨v, h, rfl⟩
      · exact .inr ⟨v, h, rfl⟩
    · rintro (⟨v, h, rfl⟩ | ⟨v, h, rfl⟩)
      · exact ⟨v, .inl h, rfl⟩
      · exact ⟨v, .inr h, rfl⟩

@[simp] theorem Switch.map_size (S : Switch G) (f : G →g H) (hf : Function.Injective f) :
    (S.map f hf).site.ncard = S.site.ncard :=
  Set.ncard_image_of_injective _ hf

private def sends (G : SimpleGraph V) (x y : V) : Set (G ≃g G) := {φ | φ x = y}

private theorem sends_card (ht : VertexTransitive G) (r x y : V) :
    (sends G x y).ncard = (sends G r r).ncard := by
  obtain ⟨α, hα⟩ := ht r x
  obtain ⟨β, hβ⟩ := ht r y
  refine Set.ncard_congr' {
    toFun := fun φ => ⟨(α.trans φ.val).trans β.symm, ?_⟩
    invFun := fun ψ => ⟨(α.symm.trans ψ.val).trans β, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · change β.symm (φ.val (α r)) = r
    rw [hα, show φ.val x = y from φ.property, ← hβ, β.symm_apply_apply]
  · change β (ψ.val (α.symm x)) = y
    rw [← hα, α.symm_apply_apply, show ψ.val r = r from ψ.property, hβ]
  · intro φ
    apply Subtype.ext
    ext z
    change β (β.symm (φ.val (α (α.symm z)))) = φ.val z
    simp
  · intro ψ
    apply Subtype.ext
    ext z
    change β.symm (β (ψ.val (α.symm (α z)))) = ψ.val z
    simp

/-- A general avoidance estimate. If more than |A||B| target vertices
are available, an automorphism sends r to a target while moving A off B. -/
theorem VertexTransitive.avoid [Fintype V] (ht : VertexTransitive G)
    (r : V) (A B T : Set V) (bound : A.ncard * B.ncard < T.ncard) :
    ∃ φ : G ≃g G, φ r ∈ T ∧ Disjoint (φ '' A) B := by
  classical
  let : Finite (G ≃g G) := Finite.of_injective (fun φ : G ≃g G => (φ : V → V))
    (fun _ _ h => RelIso.ext (congrFun h))
  let k := (sends G r r).ncard
  have pos : 0 < k := (Set.ncard_pos (Set.toFinite _)).mpr ⟨RelIso.refl _, rfl⟩
  let good : T → Set (G ≃g G) := fun y => sends G r y.val
  let bad : A × B → Set (G ≃g G) := fun p => sends G p.1.val p.2.val
  have exactCount : (⋃ y, good y).ncard = T.ncard * k := by
    have disj : Pairwise (fun y z => Disjoint (good y) (good z)) := by
      intro y z ne
      exact Set.disjoint_left.mpr fun φ hy hz => ne (Subtype.ext
        ((show φ r = y.val from hy).symm.trans (show φ r = z.val from hz)))
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) disj, finsum_eq_sum_of_fintype]
    simp only [good, sends_card ht r, k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
      Set.fintypeCard_eq_ncard]
  have upper : (⋃ p, bad p).ncard ≤ A.ncard * B.ncard * k := by
    refine (Set.ncard_iUnion_le_of_fintype bad).trans ?_
    simp only [bad, sends_card ht r, k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
      Fintype.card_prod, Set.fintypeCard_eq_ncard, le_refl]
  by_contra! h
  have incl : (⋃ y, good y) ⊆ ⋃ p, bad p := by
    intro φ hφ
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hφ
    have htgt : φ r ∈ T := (show φ r = y.val from hy).symm ▸ y.property
    obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := Set.not_disjoint_iff.mp (h φ htgt)
    exact Set.mem_iUnion.mpr ⟨(⟨x, hx⟩, ⟨φ x, hz⟩), rfl⟩
  exact (Nat.mul_lt_mul_of_pos_right bound pos).not_ge
    (exactCount ▸ (Set.ncard_le_ncard incl).trans upper)

/-- Two disjoint copies with adjacent access terminals. -/
theorem Switch.adjacent_translate [Fintype V] (S : Switch G) (ht : VertexTransitive G)
    (bound : S.site.ncard ^ 2 < (G.neighborSet S.a).ncard) :
    ∃ φ : G ≃g G, G.Adj S.a (φ S.a) ∧
      Disjoint (S.map φ.toHom φ.injective).site S.site := by
  rw [sq] at bound
  exact ht.avoid S.a S.site S.site (G.neighborSet S.a) bound

end Lovasz

end PartTranslates

/- Lovasz.UniformWitness -/
section PartUniformWitness

/-! # Dense witnesses and switch-free intersections, under the new threshold d / D^1000 -/


open SimpleGraph Filter Real Lovasz.Simplified
namespace Lovasz.Unified

def Dense {V : Type} (G : SimpleGraph V) (d : ℕ) (U : Set V) : Prop :=
  U.Nonempty ∧ density d * (U.ncard : ℝ) ≤ ((G.induce U).edgeSet.ncard : ℝ)

def LeastDense {V : Type} (G : SimpleGraph V) (d : ℕ) (U : Set V) : Prop :=
  Dense G d U ∧ ∀ T, Dense G d T → U.ncard ≤ T.ncard

variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}

theorem leastDense_exists (ne : Nonempty V) (reg : Regular G d)
    (h : 2 * density d ≤ d) : ∃ U, LeastDense G d U := by
  classical
  have hU : Dense G d Set.univ := by
    have eq : (G.induce Set.univ).edgeSet.ncard = G.edgeSet.ncard := by
      rw [edges_eq, edges_eq, (induceUnivIso G).card_edgeFinset_eq]
    refine ⟨Set.univ_nonempty, ?_⟩
    rw [eq, Set.ncard_univ, Nat.card_eq_fintype_card]
    have edges : 2 * (G.edgeSet.ncard : ℝ) = (Fintype.card V : ℝ) * d := by
      exact_mod_cast reg.edge_count
    linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  exact Set.exists_min_image {U | Dense G d U} Set.ncard (Set.toFinite _) ⟨_, hU⟩

def Pruned (G : SimpleGraph V) (d a : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
    Fintype.card W ≤ a ∧ Nonempty (H ↪g G) ∧
    ∀ v, density d ≤ ((H.neighborSet v).ncard : ℝ)

theorem pruned_of_dense {U : Set V} (h : Dense G d U) : Pruned G d U.ncard := by
  classical
  have size := h.2
  rw [← Set.fintypeCard_eq_ncard] at size
  obtain ⟨W,fw,H,ne,card,⟨emb⟩,deg⟩ :=
    prune_real (by unfold density; have := scale_pos d; positivity) (G.induce U) h.1.to_subtype size
  refine ⟨W,fw,H,ne,?_,⟨emb.trans (SimpleGraph.Embedding.induce _)⟩,deg⟩
  rwa [← Set.fintypeCard_eq_ncard]

/-- The exact short-switch statement of the revision, with nonempty graphs.
Nonemptiness rules out vacuous satisfaction of the pointwise degree premise. -/
def ShortSwitch (k : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Nonempty W →
    (∀ v, k ≤ (H.neighborSet v).ncard) →
    ∃ S : Switch H, (S.site.ncard : ℝ) ≤ switchBound (Fintype.card W)

def SwitchLemma : Prop := ∃ k : ℕ, ShortSwitch k

def NoShort {W : Type} (I : SimpleGraph W) (a : ℕ) : Prop :=
  ∀ S : Switch I, switchLimit a < S.site.ncard

/-- Every nonempty intersection of order ≤ 2a inside a switch-free graph
has fewer than k edges per vertex. The embedding into I need not be induced. -/
theorem intersection_bound {k a : ℕ} (short : ShortSwitch k)
    {T : Type} {I : SimpleGraph T} (free : NoShort I a)
    (ne : Nonempty V) (emb : G →g I) (inj : Function.Injective emb)
    (size : Fintype.card V ≤ 2*a) :
    G.edgeSet.ncard < k * Fintype.card V := by
  by_contra! dense
  obtain ⟨W,fw,H,nw,sm,⟨e⟩,deg⟩ := prune G ne dense
  obtain ⟨S,le⟩ := short W H nw deg
  have pos := Fintype.card_pos_iff.mpr nw
  have ok : S.site.ncard ≤ switchLimit a := by
    exact_mod_cast le.trans (switchBound_le_limit pos (sm.trans size))
  have bad := free (S.map (emb.comp e.toHom) (inj.comp e.injective))
  exact bad.not_ge ((S.map_size (emb.comp e.toHom) (inj.comp e.injective)).trans_le ok)

/-- The averaging calculation in (switchfree). Here p is the translate
law, n and m are the order and size of the intersection, q is the common
vertex-inclusion probability, r the degree before normalization, and c
the total normalized weight of the tested subgraph. -/
theorem switchfree_average {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (n m : Ω → ℕ)
    {k : ℕ} {q r c N b : ℝ} (pn : ∀ i, 0 ≤ p i)
    (each : ∀ i, m i ≤ k * n i) (qp : 0 < q) (bp : 0 < b) (br : b ≤ r)
    (cn : 0 ≤ c) (vertices : ∑ i, p i * n i = q * N)
    (edges : ∑ i, p i * m i = q * (r * c)) :
    c ≤ k / b * N := by
  have bound : q * (r * c) ≤ q * (k * N) := by
    calc
      _ = ∑ i, p i * m i := edges.symm
      _ ≤ ∑ i, p i * ((k:ℝ) * n i) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast each i) (pn i)
      _ = k * ∑ i, p i * n i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [vertices]; ring
  rw [div_mul_eq_mul_div,le_div_iff₀' bp]
  exact (mul_le_mul_of_nonneg_right br cn).trans ((mul_le_mul_iff_right₀ qp).mp bound)

end Lovasz.Unified

end PartUniformWitness

/- Lovasz.Cover -/
section PartCover

/-! # The ambient bipartite double cover of Section 2 -/


open SimpleGraph
namespace Lovasz.Cover
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Forget the sheet, retaining the original vertex. -/
def original : G.bipartiteDoubleCover →g G where
  toFun := Sum.elim id id
  map_rel' := by
    intro x y h
    cases x <;> cases y
    · exact False.elim h
    · exact h
    · exact h
    · exact False.elim h

def reflect : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by intro x y; cases x <;> cases y <;> rfl

def lift (φ : G ≃g G) : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover where
  toEquiv := Equiv.sumCongr φ.toEquiv φ.toEquiv
  map_rel_iff' := by
    intro x y
    cases x <;> cases y
    · rfl
    · exact φ.map_rel_iff
    · exact φ.map_rel_iff
    · rfl

theorem transitive (h : VertexTransitive G) : VertexTransitive G.bipartiteDoubleCover := by
  rintro (x | x) (y | y) <;> obtain ⟨φ, rfl⟩ := h x y
  · exact ⟨lift φ, rfl⟩
  · exact ⟨(lift φ).trans reflect, rfl⟩
  · exact ⟨(lift φ).trans reflect, rfl⟩
  · exact ⟨lift φ, rfl⟩

theorem regular {d : ℕ} (h : Regular G d) : Regular G.bipartiteDoubleCover d := by
  rintro (v | v)
  · have eq : G.bipartiteDoubleCover.neighborSet (.inl v) =
        (Sum.inr : V → V ⊕ V) '' G.neighborSet v := by
      ext y
      cases y <;> simp [mem_neighborSet]
    rw [eq, Set.ncard_image_of_injective _ Sum.inr_injective, h v]
  · have eq : G.bipartiteDoubleCover.neighborSet (.inr v) =
        (Sum.inl : V → V ⊕ V) '' G.neighborSet v := by
      ext y
      cases y <;> simp [mem_neighborSet]
    rw [eq, Set.ncard_image_of_injective _ Sum.inl_injective, h v]

/-- A walk reaches one of the two locations of its endpoint. -/
lemma reach_one {u v : V} (path : G.Reachable u v) :
    G.bipartiteDoubleCover.Reachable (.inl u) (.inl v) ∨
    G.bipartiteDoubleCover.Reachable (.inl u) (.inr v) := by
  rw [reachable_iff_reflTransGen] at path
  induction path with
  | refl => exact .inl .rfl
  | tail _ e ih =>
    rcases ih with l | r
    · exact .inr (l.trans (Adj.reachable e))
    · exact .inl (r.trans (Adj.reachable e))

/-- If the two copies of a fixed vertex cannot reach one another, the
reachable sheets give a bipartition of the original connected graph. -/
lemma reach_twin (conn : G.Connected) (odd : ¬G.IsBipartite) (u : V) :
    G.bipartiteDoubleCover.Reachable (.inl u) (.inr u) := by
  let L := {x | G.bipartiteDoubleCover.Reachable (.inl u) (.inl x)}
  let R := {x | G.bipartiteDoubleCover.Reachable (.inl u) (.inr x)}
  by_contra sep
  apply odd
  suffices G.IsBipartiteWith L R from this.isBipartite
  constructor
  · refine Set.disjoint_left.mpr ?_
    intro x hl hr
    have h : G.bipartiteDoubleCover.Reachable (.inr u) (.inl x) :=
      Reachable.map (reflect (G := G)).toHom hr
    exact sep (Reachable.trans hl h.symm)
  · intro x y e
    rcases reach_one (conn.preconnected u x) with h | h
    · exact .inl ⟨h, h.trans (Adj.reachable e)⟩
    · exact .inr ⟨h, h.trans (Adj.reachable e)⟩

theorem connected (conn : G.Connected) (odd : ¬G.IsBipartite) :
    G.bipartiteDoubleCover.Connected := by
  obtain ⟨u⟩ := conn.nonempty
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl u, ?_⟩
  rintro (v | v) <;> rcases reach_one (conn.preconnected u v) with l | r
  · exact l
  · exact r.trans (reach_twin conn odd v).symm
  · exact l.trans (reach_twin conn odd v)
  · exact r

/-- Projection on a set with distinct originals is an injective graph
homomorphism. Its image is a subgraph, which need not be induced in G. -/
def projection (G : SimpleGraph V) (S : Set (V ⊕ V)) :
    G.bipartiteDoubleCover.induce S →g G :=
  original.comp (SimpleGraph.Embedding.induce _).toHom

theorem projection_injective {S : Set (V ⊕ V)}
    (unique : Set.InjOn (original (G := G)) S) :
    Function.Injective (projection G S) :=
  fun x y h => Subtype.ext (unique x.property y.property h)

theorem project_switch {S : Set (V ⊕ V)}
    (unique : Set.InjOn (original (G := G)) S)
    (Y : Switch (G.bipartiteDoubleCover.induce S)) :
    ∃ T : Switch G, T.site.ncard = Y.site.ncard :=
  ⟨Y.map (projection G S) (projection_injective unique), Y.map_size _ _⟩

/-- Either keep G or use its double cover. The graph remains connected,
bipartite, transitive and regular of the same degree. -/
theorem ambient [Fintype V] {d : ℕ} (conn : G.Connected) (tr : VertexTransitive G)
    (reg : Regular G d) :
    ∃ (W : Type u) (_ : Fintype W) (Γ : SimpleGraph W) (π : Γ →g G),
      Γ.Connected ∧ Γ.IsBipartite ∧ VertexTransitive Γ ∧ Regular Γ d ∧
      Function.Surjective π ∧
      (Fintype.card W = Fintype.card V ∨ Fintype.card W = 2 * Fintype.card V) := by
  by_cases h : G.IsBipartite
  · exact ⟨V, inferInstance, G, Hom.id, conn, h, tr, reg, Function.surjective_id, .inl rfl⟩
  · refine ⟨V ⊕ V, inferInstance, G.bipartiteDoubleCover, original,
      connected conn h, isBipartite_bipartiteDoubleCover, transitive tr, regular reg,
      fun x => ⟨.inl x, rfl⟩, .inr ?_⟩
    rw [Fintype.card_sum, two_mul]

end Lovasz.Cover

end PartCover

/- Lovasz.InsideCounts -/
section PartInsideCounts

/-! # Induced edge counts as ordered sums of indicators -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six

open Real Lovasz.Simplified Lovasz.Unified
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

lemma hit_sum (U : Set V) (f : V → ℝ) :
    (∑ x, hit U x * f x) = ∑ x : U, f x := by
  simp only [hit,ite_mul,one_mul,zero_mul,← sum_filter]
  exact sum_subtype _ (fun _ => by simp) f

lemma hit_card (U : Set V) : ∑ x, hit U x = (U.ncard:ℝ) := by
  simpa only [mul_one,sum_const,card_univ,nsmul_eq_mul,Set.fintypeCard_eq_ncard] using hit_sum U (fun _ => 1)

lemma ordered_count (G : SimpleGraph V) :
    (∑ x, ∑ y, if G.Adj x y then (1:ℝ) else 0) = 2 * (G.edgeSet.ncard:ℝ) := by
  have rows (x : V) : (∑ y, if G.Adj x y then (1:ℝ) else 0) = G.degree x := by
    have e : univ.filter (fun y => G.Adj x y) = G.neighborFinset x := by ext; simp
    simp only [← sum_filter,e,sum_const,nsmul_eq_mul,mul_one,card_neighborFinset_eq_degree]
  simp_rw [rows]
  rw [edges_eq]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

lemma count_inside (G : SimpleGraph V) (U : Set V) :
    (∑ x, ∑ y, if G.Adj x y then hit U x * hit U y else 0) =
      2 * ((G.induce U).edgeSet.ncard:ℝ) := by
  rw [← ordered_count]
  calc
    _ = ∑ x, hit U x * ∑ y, hit U y * (if G.Adj x y then 1 else 0) := by
      apply sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro y _
      split <;> simp
    _ = _ := by
      rw [hit_sum]
      apply sum_congr rfl
      intro x _
      rw [hit_sum]
      rfl

def total (A : Ω → Set V) (x : V) := ∑ i, hit (A i) x
def together (A : Ω → Set V) (x y : V) := ∑ i, hit (A i) x * hit (A i) y

lemma total_count (A : Ω → Set V) : ∑ x, total A x = ∑ i, ((A i).ncard:ℝ) := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun i _ => hit_card _

lemma together_count (G : SimpleGraph V) (A : Ω → Set V) :
    (∑ x, ∑ y, if G.Adj x y then together A x y else 0) =
      ∑ i, 2 * ((G.induce (A i)).edgeSet.ncard:ℝ) := by
  simp_rw [← count_inside]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases e : G.Adj x y <;> simp [e,together]

omit [Fintype V] in
lemma together_le (A : Ω → Set V) (x y : V) : together A x y ≤ total A x := by
  apply sum_le_sum
  intro i _
  by_cases e : y ∈ A i
  · simp [hit,e]
  simpa [hit,e] using (hit_nn (A i) x)

omit [Fintype V] in
lemma together_symm (A : Ω → Set V) (x y : V) : together A x y = together A y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

end Lovasz.Six
end

end PartInsideCounts

/- Lovasz.FrequentAverage -/
section PartFrequentAverage

/-! # Finite double counting for the averaging argument -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six

open Real Lovasz.Simplified Lovasz.Unified
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

variable {q K c : ℝ} {A : Ω → Set V}

lemma count_total (eq : ∀ x, total A x = q) :
    ∑ i, ((A i).ncard:ℝ) = (Fintype.card V:ℝ) * q := by
  rw [← total_count]
  simp only [eq,sum_const,card_univ,nsmul_eq_mul]

/-- Each ambient edge occurs in enough of the induced graphs. -/
theorem frequent_average (qp : 0 < q) (kn : 0 ≤ K) (eq : ∀ x, total A x = q)
    (freq : ∀ x y, G.Adj x y → q ≤ K * together A x y)
    (each : ∀ i, ((G.induce (A i)).edgeSet.ncard:ℝ) ≤ c * (A i).ncard) :
    (G.edgeSet.ncard:ℝ) ≤ c * K * Fintype.card V := by
  have sum : q * (2*(G.edgeSet.ncard:ℝ)) ≤
      K * ∑ i, 2 * ((G.induce (A i)).edgeSet.ncard:ℝ) := by
    rw [← ordered_count,← together_count,Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum
    intro x _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum
    intro y _
    by_cases adj : G.Adj x y
    · simpa only [ite_eq_left adj,mul_one] using freq x y adj
    · simp [adj]
  have up : ∑ i, 2 * ((G.induce (A i)).edgeSet.ncard:ℝ) ≤
      2 * (c * (Fintype.card V * q)) := by
    rw [← count_total eq,Finset.mul_sum,Finset.mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (each i) (by norm_num)
  apply le_of_mul_le_mul_left _ qp
  linarith only [sum.trans (mul_le_mul_of_nonneg_left up kn)]

/-- The graph of frequent edges as a subgraph of the ambient graph. -/
def frequent (G : SimpleGraph V) (A : Ω → Set V) (q K : ℝ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ q ≤ K * together A x y
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm,by rw [together_symm]; exact h.2⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

theorem frequent_large (qp : 0 < q) (kp : 0 < K) (eq : ∀ x, total A x = q)
    (reg : Regular G d) (dense : ∀ i, (d:ℝ) * (A i).ncard ≤
        K * (G.induce (A i)).edgeSet.ncard) :
    (Fintype.card V:ℝ)*d ≤ K * (2*((frequent G A q K).edgeSet.ncard:ℝ)) := by
  let T := frequent G A q K
  have sum : K * (∑ i, 2 * ((G.induce (A i)).edgeSet.ncard:ℝ)) ≤
      q * (2*(G.edgeSet.ncard:ℝ)) + K*q*(2*(T.edgeSet.ncard:ℝ)) := by
    rw [← together_count,← ordered_count,← ordered_count,Finset.mul_sum,
      Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    by_cases adj : G.Adj x y
    · by_cases yes : q ≤ K * together A x y
      · have comp := (together_le A x y).trans_eq (eq x)
        have e : T.Adj x y := ⟨adj,yes⟩
        simp only [ite_eq_left adj,ite_eq_left e,mul_one]
        exact (mul_le_mul_of_nonneg_left comp kp.le).trans (le_add_of_nonneg_left qp.le)
      · have no : ¬ T.Adj x y := fun h => yes h.2
        simpa [adj,no] using (le_of_not_ge yes)
    · have no : ¬ T.Adj x y := fun h => adj h.1
      simp [adj,no]
  have low : 2 * ((d:ℝ) * (Fintype.card V*q)) ≤
      K * (∑ i, 2 * ((G.induce (A i)).edgeSet.ncard:ℝ)) := by
    rw [← count_total eq,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    exact sum_le_sum fun i _ => by linarith only [dense i]
  have ec : 2*(G.edgeSet.ncard:ℝ) = Fintype.card V * (d:ℝ) := by exact_mod_cast reg.edge_count
  rw [ec] at sum
  change _ ≤ K * (2*(T.edgeSet.ncard:ℝ))
  apply le_of_mul_le_mul_left _ qp
  linarith only [low,sum]

end Lovasz.Six
end

end PartFrequentAverage

/- Lovasz.SwitchReserve -/
section PartSwitchReserve

/-! # A logarithmic cost reserve for growing the two sets -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Short

open Real Filter
variable {x y m : ℝ} {B : ℕ}

def height (x : ℝ) := log (2*x)
def reserve (x : ℝ) := 1/(height x)^4
def toll (x : ℝ) := 1/(800*(height x)^7)
def step (x : ℝ) := 1/(400*(height x)^2)

lemma height_mono (xp : 0 < x) (le : x ≤ y) : height x ≤ height y :=
  log_le_log (by positivity) (by linarith)

lemma reserve_mono (xp : 0 < x) (size : 1 ≤ height x) (le : x ≤ y) : reserve y ≤ reserve x :=
  one_div_le_one_div_of_le (by unfold height at size ⊢; positivity)
    (pow_le_pow_left₀ (by linarith : 0 ≤ height x) (height_mono xp le) 4)

lemma step_mono (xp : 0 < x) (size : 1 ≤ height x) (le : x ≤ y) : step y ≤ step x := by
  have p : 0 < height x := by linarith
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le (height_mono xp le) 2) (by norm_num))

lemma step_small (size : 1 ≤ height x) : step x ≤ height x := by
  refine le_trans ?_ size
  have h := one_le_pow₀ (n := 2) size
  unfold step
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma log_increment (xp : 0 < x) (size : 1 ≤ height x)
    (gain : x+x/(200*height x^2) ≤ y) : height x + step x ≤ height y := by
  have u : 0 < height x := by linarith
  let d := 1/(200*height x^2)
  have dp : 0 < d := by unfold d; positivity
  have d1 : d ≤ 1 := by
    unfold d
    rw [div_le_iff₀ (by positivity)]
    linarith only [one_le_pow₀ (n := 2) size]
  have logd : d/2 ≤ log (1+d) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+d)⁻¹)
    rw [Real.log_inv] at h
    have lt : (1+d)⁻¹ ≤ 1-d/2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < 1+d)]
      nlinarith only [mul_le_mul_of_nonneg_left d1 dp.le]
    linarith
  have eq : step x = d/2 := by unfold step d; ring
  have le : x*(1+d) ≤ y := by
    refine le_trans (le_of_eq ?_) gain
    unfold d; ring
  refine le_trans ?_ (height_mono (by positivity) le)
  rw [height,height,← mul_assoc,Real.log_mul (by positivity : (2*x) ≠ 0)
    (by positivity : (1+d) ≠ 0),eq]
  linarith

lemma reserve_falls (size : 1 ≤ height x) (inc : height x + step x ≤ height y) :
    reserve y + toll x ≤ reserve x := by
  have xp : 0 < height x := by linarith
  have sp : 0 < step x := by unfold step; positivity
  have yp : 0 < height y := by linarith
  have ratio : (height x)^4/(height y)^4 ≤ height x/(height x+step x) := by
    rw [← div_pow]
    have z : height x/height y ≤ 1 := (div_le_one yp).mpr (by linarith)
    exact (pow_le_of_le_one (by positivity : 0 ≤ height x/height y) z (by decide : (4:ℕ) ≠ 0)).trans
      (div_le_div_of_nonneg_left xp.le (by positivity) inc)
  have gap : height x/(height x+step x) + step x/(2*height x) ≤ 1 := by
    have h := div_le_div_of_nonneg_left sp.le (by positivity : 0 < height x+step x)
      (by linarith only [step_small size] : height x+step x ≤ 2*height x)
    refine le_trans (add_le_add le_rfl h) ?_
    rw [← add_div,div_self (by positivity)]
  have eq : toll x * height x^4 = step x/(2*height x) := by
    unfold toll step
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (by positivity : 0 < height x^4)
  rw [add_mul,eq,reserve,reserve,one_div,one_div,inv_mul_cancel₀ (by positivity),
    inv_mul_eq_div]
  exact (add_le_add ratio le_rfl).trans gap

end Lovasz.Short
end

end PartSwitchReserve

/- Lovasz.SwitchBase -/
section PartSwitchBase

/-! # An absolute branching base and the number of vertices that can be lost -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Short

open Real Filter
variable {x y m : ℝ} {B : ℕ}

structure Base (B : ℕ) : Prop where
  pos : 0 < (B:ℝ)
  large : 100 ≤ log (B:ℝ)
  scale : ∀ x : ℝ, (B:ℝ) ≤ x → 1000000000*height x^16 ≤ x

lemma base_exists : ∃ B, Base B := by
  have dom : ∀ᶠ x : ℝ in atTop, 2000000000*x^16 ≤ exp x := by
    filter_upwards [eventually_ge_atTop (2000000000*((17:ℕ).factorial:ℝ)),
      eventually_gt_atTop 0] with x big xp
    refine le_trans ?_ (Real.pow_div_factorial_le_exp x xp.le 17)
    rw [le_div_iff₀ (by positivity),pow_succ]
    exact le_trans (le_of_eq (by ring : 2000000000*x^16*((17:ℕ).factorial:ℝ) =
      x^16*(2000000000*((17:ℕ).factorial:ℝ)))) (mul_le_mul_of_nonneg_left big (by positivity))
  obtain ⟨T,h⟩ := eventually_atTop.mp dom
  obtain ⟨B,b⟩ := exists_nat_gt (exp (max T 100))
  have bp := (exp_pos _).trans b
  have logB := (max_le_iff.mp ((Real.lt_log_iff_exp_lt bp).mpr b).le)
  refine ⟨B,bp,logB.2,?_⟩
  intro x low
  have xp := bp.trans_le low
  have le : T ≤ height x := logB.1.trans (Real.log_le_log bp (by linarith))
  have good := h _ le
  rw [height,Real.exp_log (by positivity)] at good
  unfold height
  linarith only [good]

variable {r g : ℕ}

lemma Base.one (b : Base B) : 1 ≤ (B:ℝ) := by
  exact (Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 100)).trans
    ((Real.exp_le_exp.mpr b.large).trans_eq (Real.exp_log b.pos))

lemma Base.seed (b : Base B) (rp : 0 < r) (low : (B:ℝ)^r ≤ x) :
    (B:ℝ) ≤ x ∧ 100*(r:ℝ) ≤ height x := by
  have p := b.pos
  refine ⟨(le_self_pow₀ b.one rp.ne').trans low,?_⟩
  have a := Real.log_le_log (by positivity : 0 < (B:ℝ)^r)
    (show (B:ℝ)^r ≤ 2*x by linarith [show (0:ℝ) < (B:ℝ)^r by positivity])
  rw [Real.log_pow] at a
  exact le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left b.large (by positivity)) a

lemma Base.room (b : Base B) (low : (B:ℝ) ≤ x) (big : 1 ≤ height x)
    (gs : (g:ℝ) ≤ height x) :
    (g:ℝ) + (800*height x^7)^2 ≤ x/(200*height x^2) := by
  have xp : 0 < height x := by linarith
  rw [le_div_iff₀ (by positivity)]
  have pw := pow_le_pow_right₀ big (by decide : 3 ≤ 16)
  have small := mul_le_mul_of_nonneg_right gs (sq_nonneg (height x))
  linarith only [small,pw,b.scale _ low,pow_nonneg xp.le 16]

end Lovasz.Short
end

end PartSwitchBase

/- Lovasz.SwitchBonus -/
section PartSwitchBonus

/-! # Numerical constants for the extremal subgraph -/


noncomputable section
open scoped Classical
namespace Lovasz.Short

open Real

def bonus (x : ℝ) := 1 + 1 / height x

variable {u v m t h : ℝ}

lemma height_one (hu : 1 ≤ u) : 1/2 ≤ height u := by
  have log2 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at log2
  exact (by linarith : (1:ℝ)/2 ≤ log 2).trans
    (log_le_log (by norm_num) (by linarith))

lemma bonus_bounds (hu : 1 ≤ u) : 1 ≤ bonus u ∧ bonus u ≤ 3 := by
  have b := height_one hu
  have pos : 0 < height u := by linarith
  have t : 1 / height u ≤ 2 := (div_le_iff₀ pos).mpr (by linarith)
  unfold bonus
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

lemma bonus_anti (hu : 1 ≤ u) (le : u ≤ v) : bonus v ≤ bonus u :=
  add_le_add le_rfl (one_div_le_one_div_of_le (by linarith [height_one hu])
    (height_mono (by linarith) le))

lemma fractional_gain (lo : 1/2 ≤ h) (vp : 0 < v) (up : v ≤ 2*h)
    (gap : v + 1/4 ≤ m) :
    1/m + 3/(100*h^2) ≤ 1/v := by
  have hp : 0 < h := by linarith
  have first := one_div_le_one_div_of_le (by positivity) gap
  refine (add_le_add first le_rfl).trans ?_
  have prod := mul_le_mul up (by linarith : v + 1/4 ≤ 3*h) (by positivity) (by positivity)
  field_simp
  nlinarith only [prod,sq_nonneg h]

lemma bonus_gain (hu : 1 ≤ u) (lo : u ≤ t) (half : 2*u ≤ m) (up : 2*t ≤ 3*u) :
    (1+1/(100*height u^2))*bonus m ≤ bonus t := by
  have hp : 0 < height u := by linarith [height_one hu]
  have tp : 0 < t := by linarith
  have vt : height t ≤ 2*height u := by
    have tr := Real.log_le_log (show 0 < 2*t by positivity)
      (show 2*t ≤ (2*u)^2 by nlinarith)
    unfold height
    simpa only [Real.log_pow,Nat.cast_ofNat] using tr
  have gap : height t + 1/4 ≤ height m := by
    have b := Real.log_le_sub_one_of_pos (by norm_num : 0 < ((4:ℝ)/3)⁻¹)
    rw [Real.log_inv] at b
    have l := Real.log_le_log (show 0 < 2*t*(4/3) by positivity)
      (show 2*t*(4/3) ≤ 2*m by linarith)
    rw [Real.log_mul (by positivity) (by norm_num)] at l
    unfold height
    linarith
  have g := fractional_gain (height_one hu) (by linarith [height_one (hu.trans lo)]) vt gap
  have le := mul_le_mul_of_nonneg_left (bonus_bounds (by linarith : 1 ≤ m)).2
    (by positivity : (0:ℝ) ≤ 1/(100*height u^2))
  unfold bonus at *
  rw [show 3/(100*height u^2) = 1/(100*height u^2)*3 by ring] at g
  linarith only [g,le]

lemma trivial_gain (hu : 1 ≤ u) (large : 3*u ≤ 2*t) :
    u + u/(100*height u^2) ≤ t := by
  have hp : 1/2 ≤ height u := height_one hu
  have bound : u/(100*height u^2) ≤ u/2 := by
    refine div_le_div_of_nonneg_left (by linarith) (by norm_num) ?_
    nlinarith
  linarith

end Lovasz.Short
end

end PartSwitchBonus

/- Lovasz.SwitchRoute -/
section PartSwitchRoute

/-! # Simple paths with a prescribed set of internal vertices -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Short

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {a b c d e f z : V} {I J K : Set V}

def Via (G : SimpleGraph V) (a b : V) (I : Set V) : Prop :=
  ∃ p : G.Walk a b, p.IsPath ∧ ∀ x, x ∈ p.support ↔ x = a ∨ x = b ∨ x ∈ I

lemma direct (h : G.Adj a b) : Via G a b ∅ := by
  refine ⟨.cons h .nil,?_,fun x => by simp⟩
  simpa [Walk.isPath_def] using h.ne

lemma Via.rev (p : Via G a b I) : Via G b a I := by
  obtain ⟨r,h,w⟩ := p
  exact ⟨r.reverse,h.reverse,fun x => by simp only [Walk.support_reverse,List.mem_reverse,w]; tauto⟩

lemma path_join {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (sep : ∀ x, x ∈ p.support → x ∈ q.support → x = b) : (p.append q).IsPath := by
  refine (Walk.isPath_append p q).mpr ⟨hp,hq.tail,?_⟩
  intro x hx hy
  have h := sep x hx (List.mem_of_mem_tail hy)
  subst x
  have no := hq.support_nodup
  rw [← q.cons_tail_support] at no
  exact (List.nodup_cons.mp no).1 hy

lemma Via.join (p : Via G a b I) (q : Via G b c J)
    (sep : ∀ x, (x = a ∨ x ∈ I) → (x = c ∨ x ∈ J) → False) :
    Via G a c (insert b (I ∪ J)) := by
  obtain ⟨r,h,w⟩ := p
  obtain ⟨s,k,v⟩ := q
  refine ⟨r.append s,path_join h k ?_,?_⟩
  · intro x rx sx
    rw [w] at rx
    rw [v] at sx
    by_contra no
    exact sep x (by tauto) (by tauto)
  · intro x
    simp only [Walk.mem_support_append_iff,w,v,Set.mem_insert_iff,Set.mem_union]
    tauto

lemma Via.carry (p : Via G a z I) (q : Via G z b J) (r : G.Adj b c)
    (ab : a ≠ b) (ac : a ≠ c) (zc : z ≠ c)
    (ib : b ∉ I) (ic : c ∉ I) (ja : a ∉ J) (jc : c ∉ J) (ij : Disjoint I J) :
    Via G a c (insert z (insert b (I ∪ J))) := by
  have first := p.join q (by
    have dis := Set.disjoint_left.mp ij
    intro x l h
    grind)
  have merged := first.join (direct r) (by
    simp only [Set.mem_insert_iff,Set.mem_union,Set.notMem_empty,or_false]
    grind)
  rwa [Set.union_empty,Set.insert_comm] at merged

lemma Via.carry' (ab : G.Adj a b) (q : Via G b z J) (p : Via G z d I)
    (az : a ≠ z) (ad : a ≠ d) (bd : b ≠ d)
    (ia : a ∉ I) (ib : b ∉ I) (ja : a ∉ J) (jd : d ∉ J) (ij : Disjoint I J) :
    Via G a d (insert z (insert b (I ∪ J))) := by
  have first := q.join p (by
    have dis := Set.disjoint_left.mp ij
    intro x l h
    grind)
  have merged := (direct ab).join first (by
    simp only [Set.mem_insert_iff,Set.mem_union,Set.notMem_empty,or_false]
    grind)
  rwa [Set.empty_union,Set.union_comm,Set.insert_comm] at merged

end Lovasz.Short
end

end PartSwitchRoute

/- Lovasz.FoldPlan -/
section PartFoldPlan

/-! # Disjoint pairs and their realizations outside the protected set -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Short

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {a b c d e f z : V} {I J K : Set V}

variable {P : Finset (V × V)} {k : ℝ}

def tips (p : V × V) : Set V := {p.1,p.2}

structure Pairing (C : Set V) (P : Finset (V × V)) : Prop where
  inside : ∀ p ∈ P, tips p ⊆ C
  neq : ∀ p ∈ P, p.1 ≠ p.2
  sep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (tips p) (tips q)

def Supply (G : SimpleGraph V) (C : Set V) (P : Finset (V × V)) (k : ℝ) :=
  ∃ D : V × V → Set V,
    (∀ p ∈ P, Via G p.1 p.2 (D p) ∧ Disjoint (D p) C ∧ ((D p).ncard:ℝ) ≤ k) ∧
    ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (D p) (D q)

lemma Pairing.add {C C' : Set V} (h : Pairing C P) (sub : C ⊆ C') (x : a ∈ C') (y : b ∈ C')
    (ne : a ≠ b) (no : a ∉ C) (nb : b ∉ C) : Pairing C' (insert (a,b) P) := by
  have dis (p) (hp : p ∈ P) : Disjoint (tips (a,b)) (tips p) := by
    refine Set.disjoint_left.mpr (fun z hz hzp => ?_)
    have hz' := h.inside p hp hzp
    simp [tips] at hz
    grind
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl|hi
    · intro z hz
      simp [tips] at hz
      grind
    · exact (h.inside p hi).trans sub
  · intro p hp
    rcases mem_insert.mp hp with rfl|hi
    · exact ne
    · exact h.neq p hi
  · intro p hp q hq pq
    rcases mem_insert.mp hp with rfl|hi
    · exact dis _ ((mem_insert.mp hq).resolve_left (Ne.symm pq))
    rcases mem_insert.mp hq with rfl|hj
    · exact (dis _ hi).symm
    · exact h.sep _ hi _ hj pq

lemma Supply.peel {C : Set V} {p : V × V} (h : Supply G C (insert p P) k) (miss : p ∉ P) :
    ∃ D, Via G p.1 p.2 D ∧ Disjoint D C ∧ (D.ncard:ℝ) ≤ k ∧ Supply G (C ∪ D) P k := by
  obtain ⟨D,ok,sep⟩ := h
  obtain ⟨path,out,cap⟩ := ok p (mem_insert_self _ _)
  refine ⟨D p,path,out,cap,D,?_,fun i hi j hj =>
    sep _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj)⟩
  intro q hq
  have hq' : q ∈ insert p P := mem_insert_of_mem hq
  obtain ⟨r,u,m⟩ := ok _ hq'
  refine ⟨r,Set.disjoint_union_right.mpr ⟨u,sep _ hq' _ (mem_insert_self _ _) ?_⟩,m⟩
  exact fun eq => miss (eq ▸ hq)

end Lovasz.Short
end

end PartFoldPlan

/- Lovasz.FoldClose -/
section PartFoldClose

/-! # Closing the last four terminals -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Short

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {a b c d e f z : V} {I J K : Set V}

lemma close_four (l : Via G z a I) (r : Via G z d I)
    (ab : G.Adj a b) (bd : G.Adj b d) (za : z ≠ a) (zd : z ≠ d) (zb : z ≠ b)
    (ad : a ≠ d) (ia : a ∉ I) (ib : b ∉ I) (id' : d ∉ I) :
    ∃ S : Switch G, S.site = insert z (insert a (insert b (insert d I))) := by
  obtain ⟨p,hp,lp⟩ := l
  obtain ⟨q,hq,rq⟩ := r
  have ba := ab.ne
  have db := bd.ne
  refine ⟨{
    site := insert z (insert a (insert b (insert d I)))
    a := z
    d := b
    mid := fun t => if t then d else a
    left := fun t => match t with
      | false => p
      | true => q
    right := fun t => match t with
      | false => .cons bd .nil
      | true => .cons ab.symm .nil
    left_path := ?_
    right_path := ?_
    left_ne := ?_
    right_ne := ?_
    separate := ?_
    cover := ?_
  },rfl⟩
  · rintro (_|_) <;> assumption
  · rintro (_|_) <;> simp [Walk.isPath_def,db,Ne.symm ba]
  · rintro (_|_) <;> simp [za,zd]
  · rintro (_|_) <;> simp [db,Ne.symm ba]
  · rintro (_|_) x <;> simp [lp,rq] <;> grind
  · rintro (_|_) x <;> simp [lp,rq] <;> tauto

end Lovasz.Short
end

end PartFoldClose

/- Lovasz.FoldStep -/
section PartFoldStep

/-! # Reducing an alternating cycle by two terminals -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Short

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {a b c d e f z : V} {I J K : Set V}

variable {n : ℕ} {C : Set V}

def track (z : V) (p : G.Walk a d) : Set V := {x | x = z ∨ x ∈ p.support}

def Fold (z : V) (p : G.Walk a d) (n : ℕ) :=
  ∃ P, Pairing (track z p) P ∧ P.card ≤ n ∧
    ∀ (C I : Set V) (k : ℝ), track z p ⊆ C → I ⊆ C → Disjoint I (track z p) →
    Via G z a I → Via G z d I → Supply G C P k →
    ∃ S : Switch G, (S.site.ncard:ℝ) ≤ C.ncard + n*k

lemma track_ends (p : G.Walk a d) (z : V) : a ∈ track z p ∧ d ∈ track z p :=
  ⟨Or.inr p.start_mem_support,Or.inr p.end_mem_support⟩

lemma fold_base [Finite V] (ab : G.Adj a b) (bd : G.Adj b d) (ad : a ≠ d)
    (za : z ≠ a) (zb : z ≠ b) (zd : z ≠ d) :
    Fold z (.cons ab (.cons bd .nil)) 0 := by
  refine ⟨∅,⟨by simp,by simp,by simp⟩,by simp,?_⟩
  intro C I k sub ic sep l r _
  have dis := Set.disjoint_left.mp sep
  obtain ⟨S,eq⟩ := close_four l r ab bd za zd zb ad (fun h => dis h (by simp [track]))
    (fun h => dis h (by simp [track])) (fun h => dis h (by simp [track]))
  have cover : S.site ⊆ C := by
    rw [eq]
    intro x hx
    simp only [Set.mem_insert_iff] at hx
    rcases hx with h|h|h|h|h
    · apply sub; simp [track,h]
    · apply sub; simp [track,h]
    · apply sub; simp [track,h]
    · apply sub; simp [track,h]
    · exact ic h
  exact ⟨S,by simpa using (Nat.cast_le (α := ℝ)).mpr (Set.ncard_mono cover)⟩

lemma fold_next [Finite V] (ab : G.Adj a b) (bc : G.Adj b c) (p : G.Walk c d)
    (za : z ≠ a) (zb : z ≠ b) (zp : z ∉ p.support)
    (ap : a ∉ p.support) (bp : b ∉ p.support) (ih : Fold a p n) :
    Fold z (.cons ab (.cons bc p)) (n+1) := by
  let q := Walk.cons ab (.cons bc p)
  have sub : track a p ⊆ track z q := by
    intro x hx
    simp only [track,q,Set.mem_ofPred_eq,Walk.support_cons,List.mem_cons] at hx ⊢
    tauto
  have no : z ∉ track a p := by simp [track,za,zp]
  have nb : b ∉ track a p := by simp [track,ab.ne.symm,bp]
  have zq : z ∈ track z q := .inl rfl
  have bq : b ∈ track z q := by simp [track,q]
  obtain ⟨P,pair,num,merge⟩ := ih
  have miss : (z,b) ∉ P := fun h => no (pair.inside (z,b) h (by simp [tips]))
  refine ⟨insert (z,b) P,pair.add sub zq bq zb no nb,by rw [card_insert_of_notMem miss]; omega,?_⟩
  intro C I k cover ic clean l r ready
  obtain ⟨J,path,out,cap,more⟩ := ready.peel miss
  have iz (x : V) (h : x ∈ track z q) : x ∉ I := fun ix => Set.disjoint_left.mp clean ix h
  have jz (x : V) (h : x ∈ track z q) : x ∉ J :=
    fun jx => Set.disjoint_left.mp out jx (cover h)
  have aq : a ∈ track z q := sub (.inl rfl)
  have cq := sub (track_ends p a).1
  have dq := sub (track_ends p a).2
  have ij : Disjoint I J := out.symm.mono_left ic
  have left := l.rev.carry path bc ab.ne (fun h => ap (h.symm ▸ p.start_mem_support))
    (fun h => zp (h.symm ▸ p.start_mem_support)) (iz b bq) (iz c cq) (jz a aq) (jz c cq) ij
  have right := Via.carry' ab path.rev r za.symm (fun h => ap (h.symm ▸ p.end_mem_support))
    (fun h => bp (h.symm ▸ p.end_mem_support)) (iz a aq) (iz b bq) (jz a aq) (jz d dq) ij
  have new : insert z (insert b (I ∪ J)) ⊆ C ∪ J := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact Or.inl (cover zq)
    rcases Set.mem_insert_iff.mp h with rfl | h
    · exact Or.inl (cover bq)
    exact Or.imp_left (fun t => ic t) h
  have sep : Disjoint (insert z (insert b (I ∪ J))) (track a p) := by
    refine Set.disjoint_left.mpr (fun x hx hh => ?_)
    simp only [Set.mem_insert_iff,Set.mem_union] at hx
    rcases hx with rfl|rfl|h|h
    · exact no hh
    · exact nb hh
    · exact iz x (sub hh) h
    · exact jz x (sub hh) h
  obtain ⟨S,size⟩ := merge _ _ k (sub.trans (cover.trans Set.subset_union_left)) new sep left right more
  refine ⟨S,?_⟩
  have bound : ((C ∪ J).ncard:ℝ) ≤ C.ncard + (J.ncard:ℝ) := by exact_mod_cast Set.ncard_union_le C J
  push_cast
  linarith only [size,cap,bound]

end Lovasz.Short
end

end PartFoldStep

/- Lovasz.FoldCycle -/
section PartFoldCycle

/-! # A matching of chord requests on an even cycle suffices for a switch -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Short

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {a b c d e f z : V} {I J K : Set V}

theorem fold_path [Finite V] (p : G.Walk a d) (hp : p.IsPath) (miss : z ∉ p.support)
    (n : ℕ) (len : p.length = 2*n+2) : Fold z p n := by
  induction n generalizing a z with
  | zero =>
    cases p with
    | nil => simp at len
    | cons ab t =>
      cases t with
      | nil => simp at len
      | cons bd u =>
        cases u with
        | cons _ _ => simp only [Walk.length_cons] at len; omega
        | nil =>
          simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,
            or_false,not_or] at miss
          have out := ((Walk.cons_isPath_iff _ _).mp hp).2
          exact fold_base ab bd (fun eq => out (by simp [eq])) miss.1 miss.2.1 miss.2.2
  | succ n ih =>
    cases p with
    | nil => simp at len
    | cons ab t =>
      cases t with
      | nil => simp at len
      | cons bc p =>
        obtain ⟨hh,out⟩ := (Walk.cons_isPath_iff _ _).mp hp
        obtain ⟨ph,bp⟩ := (Walk.cons_isPath_iff _ _).mp hh
        simp only [Walk.support_cons,List.mem_cons,not_or] at miss out
        simp only [Walk.length_cons] at len
        exact fold_next ab bc p miss.1 miss.2.1 miss.2.2 out.2 bp (ih p ph out.2 (by omega))

def foot (p : G.Walk a b) : Set V := {x | x ∈ p.support}

lemma foot_count {p : G.Walk z z} (h : p.IsCycle) : (foot p).ncard = p.length := by
  have eq : foot p = (p.support.tail.toFinset : Set V) := by
    ext x
    simp only [foot,Set.mem_ofPred_eq,mem_coe,List.mem_toFinset]
    exact ⟨fun hx => by
      rw [← p.cons_tail_support,List.mem_cons] at hx
      rcases hx with rfl|hy
      · exact p.end_mem_tail_support h.not_nil
      · exact hy, List.mem_of_mem_tail⟩
  rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup h.support_nodup,
    List.length_tail,Walk.length_support]
  omega

theorem cycle_plan_count [Finite V] {p : G.Walk z z} (h : p.IsCycle) (even : Even p.length) :
    ∃ P, Pairing (foot p) P ∧ 2*P.card + 4 ≤ p.length ∧
      ∀ k : ℝ, 0 ≤ k → Supply G (foot p) P k →
      ∃ S : Switch G, (S.site.ncard:ℝ) ≤ p.length + (p.length:ℝ)/2*k := by
  have gl := h.three_le_length
  obtain ⟨m,he⟩ := even
  let q := p.tail
  have lq : q.length + 1 = p.length := Walk.length_tail_add_one h.not_nil
  have nq : ¬ q.Nil := by intro e; have := Walk.length_eq_zero_iff.mpr e; omega
  have path : q.IsPath := h.isPath_tail
  have miss : z ∉ q.dropLast.support := by
    have nd := path.support_nodup
    rw [← Walk.support_dropLast_concat nq,List.nodup_append'] at nd
    exact fun hm => nd.2.2 hm (by simp)
  have eq : track z q.dropLast = foot p := by
    have s : z :: q.support = p.support := by
      unfold q
      rw [Walk.support_tail_of_not_nil _ h.not_nil,p.cons_tail_support]
    ext x
    simp only [track,foot,Set.mem_ofPred_eq,← s,← Walk.support_dropLast_concat nq,
      List.mem_cons,List.mem_append]
    tauto
  obtain ⟨P,matched,card,go⟩ := fold_path q.dropLast path.dropLast miss (m-2)
    (by rw [Walk.length_dropLast]; omega)
  refine ⟨P,eq ▸ matched,by omega,?_⟩
  intro k kn ok
  obtain ⟨S,size⟩ := go (foot p) ∅ k eq.subset (Set.empty_subset _) (by simp)
    (direct (p.adj_snd h.not_nil)) (direct (Walk.adj_penultimate nq).symm) ok
  rw [foot_count h] at size
  refine ⟨S,size.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ kn))⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  exact_mod_cast (show (m-2)*2 ≤ p.length by omega)

theorem cycle_plan [Finite V] {p : G.Walk z z} (h : p.IsCycle) (even : Even p.length) :
    ∃ P, Pairing (foot p) P ∧ 2*P.card ≤ p.length ∧
      ∀ k : ℝ, 0 ≤ k → Supply G (foot p) P k →
      ∃ S : Switch G, (S.site.ncard:ℝ) ≤ p.length + (p.length:ℝ)/2*k := by
  obtain ⟨P,matchP,num,go⟩ := cycle_plan_count h even
  exact ⟨P,matchP,by omega,go⟩

end Lovasz.Short
end

end PartFoldCycle

/- Lovasz.ShortArc -/
section PartShortArc

/-! # Uniqueness of short paths and separation after deleting the cycle -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Short

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {a b c d e f z : V} {I J K : Set V}

variable {u v w : V} {p : G.Walk z z} {r g t : ℕ}

def Minimum (p : G.Walk z z) := ∀ x (q : G.Walk x x), q.IsCycle → p.length ≤ q.length

lemma Minimum.unique (h : Minimum p) {q s : G.Walk a b} (hq : q.IsPath) (hs : s.IsPath)
    (small : q.length + s.length < p.length) : q = s := by
  by_contra ne
  obtain ⟨x,_,_,u,c,le⟩ := hq.exists_isCycle_length_le_add_of_ne hs ne
  exact small.not_ge ((h x u c).trans le)

lemma single_path (e : G.Adj a b) : (Walk.cons e .nil).IsPath := by
  simpa [Walk.isPath_def] using e.ne

lemma Minimum.fresh (h : Minimum p) {q : G.Walk a b} (hq : q.IsPath) (e : G.Adj a c)
    (small : q.length + 1 < p.length) (away : c ≠ q.snd) : c ∉ q.support := by
  intro hit
  have eq := h.unique (hq.takeUntil hit) (single_path e)
    (by simpa only [Walk.length_cons,Walk.length_nil] using
      (Nat.add_le_add_right (q.length_takeUntil_le_length hit) 1).trans_lt small)
  apply away
  apply hq.eq_snd_of_mem_edges
  apply q.edges_takeUntil_subset_edges hit
  simp [eq]

lemma short_arc (hp : p.IsCycle) (ha : a ∈ foot p) (hb : b ∈ foot p) (ne : a ≠ b) :
    ∃ q : G.Walk a b, q.IsPath ∧ 2*q.length ≤ p.length ∧ q.edges ⊆ p.edges := by
  change a ∈ p.support at ha
  change b ∈ p.support at hb
  let u := p.rotate a ha
  have hit : b ∈ u.support := (p.mem_support_rotate_iff a ha).mpr hb
  let t := u.takeUntil b hit
  let s := u.dropUntil b hit
  have rot : (t.append s).IsCycle := by
    unfold t s
    rw [Walk.take_spec]
    exact hp.rotate ha
  have size : t.length + s.length = p.length := by
    rw [← Walk.length_append]
    unfold t s u
    rw [Walk.take_spec,Walk.length_rotate]
  have sub : u.edges ⊆ p.edges := (p.rotate_edges a ha).perm.subset
  rcases le_total t.length s.length with h|h
  · exact ⟨t,rot.isPath_of_append_left (Walk.not_nil_of_ne ne.symm),by omega,
      fun _ he => sub (u.edges_takeUntil_subset_edges hit he)⟩
  · refine ⟨s.reverse,(rot.isPath_of_append_right (Walk.not_nil_of_ne ne)).reverse,?_,?_⟩
    · rw [Walk.length_reverse]; omega
    · intro e he
      rw [Walk.edges_reverse,List.mem_reverse] at he
      exact sub (u.edges_dropUntil_subset_edges hit he)

theorem Minimum.separate (h : Minimum p) (hp : p.IsCycle) (ha : a ∈ foot p)
    (hb : b ∈ foot p) (q : G.Walk a b) (off : List.Disjoint q.edges p.edges)
    (len : 2*q.length < p.length) : a = b := by
  by_contra ne
  obtain ⟨s,hs,le,sub⟩ := short_arc hp ha hb ne
  have eq := h.unique q.bypass_isPath hs (by have := q.length_bypass_le_length; omega)
  have out : List.Disjoint s.edges s.edges := by
    intro e he he'
    apply off _ (sub he')
    apply q.edges_bypass_subset_edges
    rwa [eq]
  cases s with
  | nil => exact ne rfl
  | cons e s =>
    rw [Walk.edges_cons] at out
    exact out List.mem_cons_self List.mem_cons_self

end Lovasz.Short
end

end PartShortArc

/- Lovasz.TreeBalls -/
section PartTreeBalls

/-! # Disjoint rooted balls and paths back to the cycle -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Short

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {a b c d e f z : V} {I J K : Set V}

variable {u v w : V} {p : G.Walk z z} {r g t : ℕ}

def TreeBall (p : G.Walk z z) (a : V) (r : ℕ) : Set V :=
  {x | ∃ q : G.Walk x a, q.IsPath ∧ q.length ≤ r ∧ q.edges.Disjoint p.edges}

lemma center (p : G.Walk z z) (a : V) (r : ℕ) : a ∈ TreeBall p a r :=
  ⟨.nil,by simp,by simp,by simp⟩

lemma TreeBall.paths (h : b ∈ TreeBall p a r) :
    ∃ q : G.Walk b a, q.IsPath ∧ q.length ≤ r ∧ foot q ⊆ TreeBall p a r := by
  obtain ⟨q,hq,len,out⟩ := h
  refine ⟨q,hq,len,?_⟩
  intro x hx
  change x ∈ q.support at hx
  exact ⟨q.dropUntil x hx,hq.dropUntil hx,(q.length_dropUntil_le_length hx).trans len,
    fun _ e => out (q.edges_dropUntil_subset_edges hx e)⟩

lemma Minimum.disjoint (h : Minimum p) (hp : p.IsCycle) (ha : a ∈ foot p) (hb : b ∈ foot p)
    (ne : a ≠ b) (short : 4*r < p.length) : Disjoint (TreeBall p a r) (TreeBall p b r) := by
  refine Set.disjoint_left.mpr (fun x hx hy => ?_)
  obtain ⟨s,_,sl,so⟩ := hx
  obtain ⟨t,_,tl,to'⟩ := hy
  refine ne (h.separate hp ha hb (s.reverse.append t) ?_ ?_)
  · intro e he
    simp only [Walk.edges_append,Walk.edges_reverse,List.mem_append,List.mem_reverse] at he
    exact he.elim (fun h => so h) (fun h => to' h)
  · rw [Walk.length_append,Walk.length_reverse]; omega

lemma Minimum.single (h : Minimum p) (hp : p.IsCycle) (ha : a ∈ foot p)
    (short : 4*r < p.length) (x : V) (hx : x ∈ TreeBall p a r) (xc : x ∈ foot p) : x = a := by
  by_contra ne
  exact Set.disjoint_left.mp (h.disjoint hp ha xc (Ne.symm ne) short) hx (center _ _ _)

lemma cycle_degree [Finite V] (hp : p.IsCycle) (a : V) :
    (p.toSubgraph.neighborSet a).ncard ≤ 2 := by
  by_cases ha : a ∈ p.support
  · exact (hp.ncard_neighborSet_toSubgraph_eq_two ha).le
  · have eq : p.toSubgraph.neighborSet a = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun _ h => ha (Walk.mem_support_of_adj_toSubgraph h)
    simp [eq]

end Lovasz.Short
end

end PartTreeBalls

/- Lovasz.TreeGrowth -/
section PartTreeGrowth

/-! # Branching from every center in the graph with cycle edges removed -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Short

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {a b c d e f z : V} {I J K : Set V}

variable {u v w : V} {p : G.Walk z z} {r g t : ℕ}

variable [Fintype V] {B : ℕ}

def layer (p : G.Walk z z) (a : V) (t : ℕ) : Finset V :=
  univ.filter fun x => ∃ q : G.Walk x a, q.IsPath ∧ q.length = t ∧ q.edges.Disjoint p.edges

def sons (p : G.Walk z z) (a : V) (t : ℕ) (x : V) : Finset V :=
  univ.filter fun y => ∃ q : G.Walk y a,
    q.IsPath ∧ q.length = t+1 ∧ q.edges.Disjoint p.edges ∧ q.snd = x

lemma sons_count (h : Minimum p) (hp : p.IsCycle)
    (deg : ∀ x, B+3 ≤ (G.neighborSet x).ncard) (small : t+1 < p.length)
    (x : V) (hx : x ∈ layer p a t) : B ≤ (sons p a t x).card := by
  obtain ⟨q,hq,eq,out⟩ := (mem_filter.mp hx).2
  let bad := insert q.snd (p.toSubgraph.neighborSet x)
  have size : bad.ncard ≤ 3 := (Set.ncard_insert_le _ _).trans
    (Nat.add_le_add_right (cycle_degree hp x) 1)
  have sub : G.neighborSet x \ bad ⊆ (sons p a t x : Set V) := by
    rintro y ⟨adj,ok⟩
    change G.Adj x y at adj
    have miss : y ≠ q.snd := fun e => ok (Or.inl e)
    have no := h.fresh hq adj (by omega) miss
    refine mem_filter.mpr ⟨mem_univ _,.cons adj.symm q,hq.cons no,by simp [eq],?_,by simp⟩
    intro e he hit
    rcases List.mem_cons.mp (show e ∈ s(y,x) :: q.edges from he) with rfl|ee
    · apply ok
      right
      exact (Walk.adj_toSubgraph_iff_mem_edges.mpr hit).symm
    · exact out ee hit
  have count := Set.ncard_le_ncard_sdiff_add_ncard (G.neighborSet x) bad
  have le := Set.ncard_mono sub
  rw [Set.ncard_coe_finset] at le
  have dg := deg x
  omega

lemma layer_count (h : Minimum p) (hp : p.IsCycle)
    (deg : ∀ x, B+3 ≤ (G.neighborSet x).ncard) (a : V) (short : 4*r < p.length) :
    B^r ≤ (layer p a r).card := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,.nil,by simp,rfl,by simp⟩⟩
  | succ r ih =>
    have sub : (layer p a r).biUnion (sons p a r) ⊆ layer p a (r+1) := by
      intro y hy
      obtain ⟨x,_,hy⟩ := mem_biUnion.mp hy
      obtain ⟨q,hq,lq,no,_⟩ := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _,q,hq,lq,no⟩
    have dis : (layer p a r : Set V).PairwiseDisjoint (sons p a r) := by
      intro x _ y _ ne
      refine Finset.disjoint_left.mpr (fun z zx zy => ne ?_)
      obtain ⟨q,hq,lq,_,eq⟩ := (mem_filter.mp zx).2
      obtain ⟨s,hs,ls,_,es⟩ := (mem_filter.mp zy).2
      rw [← eq,← es,h.unique hq hs (by omega)]
    refine le_trans ?_ (card_le_card sub)
    rw [card_biUnion dis,pow_succ]
    refine (Nat.mul_le_mul_right B (ih (by omega))).trans ?_
    simpa using (sum_le_sum (s := layer p a r) (f := fun _ => B)
      (g := fun x => (sons p a r x).card) (sons_count h hp deg (by omega)))

theorem balls_large (h : Minimum p) (hp : p.IsCycle)
    (deg : ∀ x, B+3 ≤ (G.neighborSet x).ncard) (a : V) (short : 4*r < p.length) :
    B^r ≤ (TreeBall p a r).ncard := by
  refine (layer_count h hp deg a short).trans ?_
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_mono
  intro x hx
  obtain ⟨q,hq,lq,no⟩ := (mem_filter.mp hx).2
  exact ⟨q,hq,lq.le,no⟩

end Lovasz.Short
end

end PartTreeGrowth

/- Lovasz.SwitchGrowth -/
section PartSwitchGrowth

/-! # Growth after removing the cycle and high-cost vertices -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Short

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {a b c d e f z : V} {I J K : Set V}

variable {u v w : V} {p : G.Walk z z} {r g t : ℕ}

variable [Fintype V] {B : ℕ}

open Real Filter Lovasz.Simplified
variable {A : Finset V} {C : Set V} {wgt : V → ℝ}

def closed (G : SimpleGraph V) (A : Finset V) : Finset V :=
  univ.filter fun y => y ∈ A ∨ ∃ x ∈ A, G.Adj x y

def Expands (G : SimpleGraph V) := ∀ A : Finset V, 0 < A.card → 2*A.card ≤ Fintype.card V →
  (A.card:ℝ) + A.card/(100*height (A.card:ℝ)^2) ≤ (closed G A).card

def grow (G : SimpleGraph V) (C : Set V) (w : V → ℝ) (A : Finset V) :=
  A ∪ (closed G A).filter (fun y => y ∉ C ∧ w y ≤ toll (A.card:ℝ))

lemma kept (G : SimpleGraph V) (C : Set V) (w : V → ℝ) (A : Finset V) :
    A ⊆ grow G C w A := subset_union_left

def heavy (w : V → ℝ) (a : ℝ) := univ.filter fun y => toll a < w y

lemma few_heavy (unit : (∑ x, wgt x ^ 2) = 1) {x : ℝ} (big : 1 ≤ height x) :
    ((heavy wgt x).card:ℝ) ≤ (800*height x^7)^2 := by
  have xp : 0 < height x := by linarith
  have c : ((heavy wgt x).card:ℝ)*toll x^2 ≤ 1 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g := fun a => wgt a ^ 2) fun a ha =>
      pow_le_pow_left₀ (by unfold toll; positivity) (mem_filter.mp ha).2.le 2).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans_eq unit
  rw [toll,div_pow,one_pow,← div_eq_mul_one_div,div_le_iff₀ (by positivity),one_mul] at c
  exact c

lemma count_grow (G : SimpleGraph V) (C : Set V) (w : V → ℝ) (A : Finset V) :
    (closed G A).card ≤ (grow G C w A).card + (C.ncard + (heavy w (A.card:ℝ)).card) := by
  have sub : closed G A ⊆ grow G C w A ∪ (C.toFinset ∪ heavy w (A.card:ℝ)) := by
    intro x hx
    by_cases h : x ∈ C
    · exact mem_union_right _ (mem_union_left _ (by simpa using h))
    by_cases e : toll (A.card:ℝ) < w x
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩))
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,h,le_of_not_gt e⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  simpa only [Set.toFinset_card,Set.fintypeCard_eq_ncard] using card_union_le C.toFinset (heavy w (A.card:ℝ))

theorem grow_step (ex : Expands G) (base : Base B) (unit : (∑ x, wgt x ^ 2) = 1)
    (rp : 0 < r) (low : B^r ≤ A.card) (small : 2*A.card ≤ Fintype.card V)
    (size : C.ncard ≤ 8*r) :
    height A.card + step (Fintype.card V) ≤ height (grow G C wgt A).card ∧
    reserve (grow G C wgt A).card + toll A.card ≤ reserve A.card := by
  obtain ⟨lo,h⟩ := base.seed rp (x := A.card) (by exact_mod_cast low)
  have xp := base.pos.trans_le lo
  have r1 : 1 ≤ (r:ℝ) := by exact_mod_cast rp
  have big : 1 ≤ height A.card := by linarith
  have gs : (C.ncard:ℝ) ≤ height A.card := by
    have l : (C.ncard:ℝ) ≤ 8*(r:ℝ) := by exact_mod_cast size
    linarith
  have co : ((closed G A).card:ℝ) ≤
      ((grow G C wgt A).card:ℝ) + (C.ncard + ((heavy wgt A.card).card:ℝ)) := by
    exact_mod_cast count_grow G C wgt A
  have inc := log_increment (y := (grow G C wgt A).card) xp big (by
    have double : (A.card:ℝ)/(100*height A.card^2) = 2*(A.card/(200*height A.card^2)) := by ring
    linarith only [co,ex A (by exact_mod_cast xp) small,double,base.room lo big gs,few_heavy unit big])
  exact ⟨(add_le_add le_rfl (step_mono xp big (by exact_mod_cast card_le_univ A))).trans inc,
    reserve_falls big inc⟩

end Lovasz.Short
end

end PartSwitchGrowth

/- Lovasz.SwitchCore -/
section PartSwitchCore

/-! # A minimal induced graph meeting the weighted threshold -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Short

open Real Lovasz.Simplified
variable {V : Type} {G : SimpleGraph V} {a b x y z : V} {p : G.Walk z z}
variable [Fintype V] {r B : ℕ} {w : V → ℝ}

variable {d : ℝ}

def Rich (G : SimpleGraph V) (d : ℝ) : Prop :=
  d * Fintype.card V ≤ (G.edgeSet.ncard:ℝ) * bonus (Fintype.card V)

structure Core (G : SimpleGraph V) (d : ℝ) : Prop where
  nonempty : Nonempty V
  rich : Rich G d
  thin : ∀ U : Set V, U.Nonempty → U.ncard < Fintype.card V →
    ((G.induce U).edgeSet.ncard:ℝ) * bonus U.ncard ≤ d * U.ncard

theorem exists_core (ne : Nonempty V) (dense : Rich G d) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), Core H d ∧
      Fintype.card W ≤ Fintype.card V ∧ Nonempty (H ↪g G) := by
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases minimal : ∀ U : Set V, U.Nonempty → U.ncard < Fintype.card V →
        ((G.induce U).edgeSet.ncard:ℝ) * bonus U.ncard ≤ d * U.ncard
    · exact ⟨V,inferInstance,G,⟨ne,dense,minimal⟩,hn.le,⟨RelEmbedding.refl _⟩⟩
    push Not at minimal
    obtain ⟨U,has,sm,more⟩ := minimal
    have small : Fintype.card U < n := by rwa [Set.fintypeCard_eq_ncard,← hn]
    have rich : Rich (G.induce U) d := by
      unfold Rich
      rw [Set.fintypeCard_eq_ncard]
      exact more.le
    obtain ⟨W,ft,H,core,le,⟨e⟩⟩ := ih _ small has.to_subtype rich rfl
    exact ⟨W,ft,H,core,le.trans small.le,⟨e.trans (SimpleGraph.Embedding.induce _)⟩⟩

lemma Core.order (h : Core G d) : 1 ≤ (Fintype.card V:ℝ) := by
  exact_mod_cast Fintype.card_pos_iff.mpr h.nonempty

lemma Core.density (h : Core G d) :
    d / bonus (Fintype.card V) * Fintype.card V ≤ (G.edgeSet.ncard:ℝ) := by
  have pos := lt_of_lt_of_le zero_lt_one (bonus_bounds h.order).1
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  exact h.rich

lemma Core.smaller (h : Core G d) {U : Set V} (has : U.Nonempty)
    (small : U.ncard < Fintype.card V) :
    ((G.induce U).edgeSet.ncard:ℝ) * bonus (Fintype.card V) ≤ d * U.ncard := by
  have up := bonus_anti (by exact_mod_cast (Set.ncard_pos (Set.toFinite U)).mpr has : 1 ≤ (U.ncard:ℝ))
    (by exact_mod_cast small.le : (U.ncard:ℝ) ≤ Fintype.card V)
  exact (mul_le_mul_of_nonneg_left up (by positivity)).trans (h.thin U has small)

lemma Core.degree (h : Core G d) (pos : 0 < d) (x : V) :
    d / bonus (Fintype.card V) ≤ ((G.neighborSet x).ncard:ℝ) := by
  by_contra! low
  have bad := surplus_real h.density x low
  have bp := lt_of_lt_of_le zero_lt_one (bonus_bounds h.order).1
  let U := ({x}ᶜ : Set V)
  have small : U.ncard < Fintype.card V := by
    unfold U
    rw [← Set.fintypeCard_eq_ncard,Fintype.card_compl_set,@Fintype.card_unique ({x} : Set V)]
    have := Fintype.card_pos_iff.mpr h.nonempty
    omega
  have en : 0 < (G.induce U).edgeSet.ncard := by
    have e : (0:ℝ) < (G.induce U).edgeSet.ncard := lt_of_le_of_lt (by positivity) bad
    exact_mod_cast e
  have has : U.Nonempty := by
    obtain ⟨e,_⟩ := Set.nonempty_of_ncard_ne_zero en.ne'
    induction e with
    | h a b => exact ⟨a.val,a.property⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ bp,Set.fintypeCard_eq_ncard] at bad
  exact bad.not_ge (h.smaller has small)

lemma Core.lower (h : Core G d) (pos : 0 < d) :
    d / 3 ≤ d / bonus (Fintype.card V) :=
  div_le_div_of_nonneg_left pos.le (lt_of_lt_of_le zero_lt_one (bonus_bounds h.order).1)
    (bonus_bounds h.order).2

end Lovasz.Short
end

end PartSwitchCore

/- Lovasz.SwitchExpand -/
section PartSwitchExpand

/-! # Expansion in the minimal weighted graph -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Short

open Real Lovasz.Simplified
variable {V : Type} {G : SimpleGraph V} {a b x y z : V} {p : G.Walk z z}
variable [Fintype V] {r B : ℕ} {w : V → ℝ}

/-- Number of edges is at most the sum of the induced edge counts on a cover of edges. -/
lemma edge_cover (G : SimpleGraph V) (U T : Set V)
    (cover : ∀ u v, G.Adj u v → (u ∈ U ∧ v ∈ U) ∨ (u ∈ T ∧ v ∈ T)) :
    G.edgeSet.ncard ≤ (G.induce U).edgeSet.ncard + (G.induce T).edgeSet.ncard := by
  let E (S : Set V) := Sym2.map (Subtype.val : S → V) '' (G.induce S).edgeSet
  have mem (S : Set V) (u v : V) (adj : G.Adj u v) (h : u ∈ S ∧ v ∈ S) :
      s(u,v) ∈ E S := ⟨s((⟨u,h.1⟩ : S),(⟨v,h.2⟩ : S)),adj,rfl⟩
  have sub : G.edgeSet ⊆ E U ∪ E T := by
    intro e
    induction e with
    | h u v =>
      intro adj
      exact (cover u v adj).imp (mem U u v adj) (mem T u v adj)
  have cost (S : Set V) : (E S).ncard ≤ (G.induce S).edgeSet.ncard := Set.ncard_image_le
  exact (Set.ncard_mono sub).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (cost U) (cost T)))

lemma in_closed (G : SimpleGraph V) (A : Finset V) : A ⊆ closed G A :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,.inl hx⟩

lemma closed_edges (G : SimpleGraph V) (A : Finset V) :
    G.edgeSet.ncard ≤ (G.induce (A : Set V)ᶜ).edgeSet.ncard +
      (G.induce (closed G A : Set V)).edgeSet.ncard := by
  apply edge_cover
  intro u v adj
  by_cases hu : u ∈ A
  · exact .inr ⟨in_closed G A hu,mem_filter.mpr ⟨mem_univ _,.inr ⟨u,hu,adj⟩⟩⟩
  by_cases hv : v ∈ A
  · exact .inr ⟨mem_filter.mpr ⟨mem_univ _,.inr ⟨v,hv,adj.symm⟩⟩,in_closed G A hv⟩
  exact .inl ⟨hu,hv⟩

variable {d : ℝ}

lemma Core.local_mass (h : Core G d) (A : Finset V) (nz : 0 < A.card)
    (small : 2*A.card ≤ Fintype.card V) :
    d * A.card ≤ ((G.induce (closed G A : Set V)).edgeSet.ncard:ℝ) *
      bonus (Fintype.card V) := by
  let U := (A : Set V)ᶜ
  have size : U.ncard + A.card = Fintype.card V := by
    simpa only [Set.ncard_coe_finset,Nat.card_eq_fintype_card] using
      Set.ncard_compl_add_ncard (A : Set V)
  have comp := h.smaller (U := U) ((Set.ncard_pos (Set.toFinite U)).mp (by omega)) (by omega)
  have bound : (G.edgeSet.ncard:ℝ) ≤ (G.induce U).edgeSet.ncard +
      ((G.induce (closed G A : Set V)).edgeSet.ncard:ℝ) := by exact_mod_cast closed_edges G A
  have bp : 0 ≤ bonus (Fintype.card V) := zero_le_one.trans (bonus_bounds h.order).1
  have add : (U.ncard:ℝ) + A.card = Fintype.card V := by exact_mod_cast size
  have rich := h.rich
  unfold Rich at rich
  linarith only [mul_le_mul_of_nonneg_right bound bp,comp,rich,congrArg (d * ·) add]

theorem Core.expansion (h : Core G d) (pos : 0 < d) : Expands G := by
  intro A nz small
  let T := closed G A
  let N := Fintype.card V
  have lower : A.card ≤ T.card := card_le_card (in_closed G A)
  have one : 1 ≤ (A.card:ℝ) := by exact_mod_cast nz
  have lo : (A.card:ℝ) ≤ T.card := by exact_mod_cast lower
  by_cases large : 3*A.card ≤ 2*T.card
  · exact trivial_gain one (by exact_mod_cast large)
  have upper := h.thin (T : Set V) (by exact Finset.card_pos.mp (nz.trans_le lower))
    (by rw [Set.ncard_coe_finset]; omega)
  rw [Set.ncard_coe_finset] at upper
  have low := h.local_mass A nz small
  have bp := lt_of_lt_of_le zero_lt_one (bonus_bounds h.order).1
  have bt := lt_of_lt_of_le zero_lt_one (bonus_bounds (one.trans lo)).1
  have gain := bonus_gain one lo (by exact_mod_cast small : 2*(A.card:ℝ) ≤ N)
    (by exact_mod_cast (lt_of_not_ge large).le)
  apply le_of_mul_le_mul_left _ (mul_pos pos bp)
  have d0 : 0 ≤ d * A.card := by positivity
  have inc := mul_le_mul_of_nonneg_left gain d0
  have eq : (A.card:ℝ) / (100*height A.card^2) = A.card * (1/(100*height A.card^2)) := by ring
  rw [eq]
  change d * bonus N * _ ≤ d * bonus N * (T.card:ℝ)
  change d * A.card ≤ ((G.induce (T : Set V)).edgeSet.ncard:ℝ) * bonus N at low
  linarith only [inc,mul_le_mul_of_nonneg_right low bt.le,
    mul_le_mul_of_nonneg_right upper bp.le]

end Lovasz.Short
end

end PartSwitchExpand

/- Lovasz.SwitchTrace -/
section PartSwitchTrace

/-! # Paths traced back through the growing sets -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Short

open Real Lovasz.Simplified
variable {V : Type} {G : SimpleGraph V} {a b x y z : V} {p : G.Walk z z}
variable [Fintype V] {r B : ℕ} {w : V → ℝ}

def price (w : V → ℝ) (M : Set V) := ∑ x, w x * hit M x

lemma price_union (pos : ∀ x, 0 ≤ w x) (M N : Set V) :
    price w (M ∪ N) ≤ price w M + price w N := by
  unfold price
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pos x)
  by_cases u : x ∈ M <;> by_cases v : x ∈ N <;> norm_num [hit,u,v]

lemma price_insert (pos : ∀ x, 0 ≤ w x) (M : Set V) (y : V) :
    price w (insert y M) ≤ price w M + w y := by
  have eq : price w {y} = w y := by simp [price,hit]
  simpa only [Set.union_singleton,eq] using price_union pos M {y}

omit [Fintype V] in
lemma foot_le {q : G.Walk x a} : (foot q).ncard ≤ q.length + 1 := by
  have eq : foot q = (q.support.toFinset : Set V) := by ext v; simp [foot]
  rw [eq,Set.ncard_coe_finset,← Walk.length_support]
  exact List.toFinset_card_le q.support

/-- The end set is inside the original ball. Only the middle set is charged. -/
def Trace (p : G.Walk z z) (a : V) (r : ℕ) (w : V → ℝ) (x : V) (l k : ℝ) :=
  ∃ (q : G.Walk x a) (M H : Set V),
    foot q ⊆ M ∪ H ∧ Disjoint M (foot p) ∧ H ⊆ TreeBall p a r ∧ H.ncard ≤ r + 1 ∧
    (q.length : ℝ) ≤ l ∧ price w M ≤ k

lemma trace_seed (w : V → ℝ) (hx : x ∈ TreeBall p a r) :
    Trace p a r w x r 0 := by
  obtain ⟨q,_,len,sub⟩ := TreeBall.paths hx
  exact ⟨q,∅,foot q,Set.subset_union_right,by simp,sub,
    foot_le.trans (Nat.add_le_add_right len _),by exact_mod_cast len,by simp [price,hit]⟩

variable {l k l' k' : ℝ}

lemma Trace.weaken (t : Trace p a r w x l k) (len : l ≤ l') (cost : k ≤ k') :
    Trace p a r w x l' k' := by
  obtain ⟨q,M,H,sub,out,ball,num,hq,hm⟩ := t
  exact ⟨q,M,H,sub,out,ball,num,hq.trans len,hm.trans cost⟩

lemma Trace.extend (t : Trace p a r w x l k) (pos : ∀ v, 0 ≤ w v)
    (edge : G.Adj x y) (off : y ∉ foot p) :
    Trace p a r w y (l+1) (k+w y) := by
  obtain ⟨q,M,H,sub,out,ball,num,hq,hm⟩ := t
  refine ⟨.cons edge.symm q,insert y M,H,?_,?_,ball,num,?_,
    (price_insert pos M y).trans (add_le_add hm le_rfl)⟩
  · intro v hv
    rcases List.mem_cons.mp (show v ∈ y :: q.support from hv) with rfl|h
    · exact .inl (Set.mem_insert _ _)
    · exact Or.imp_left (fun h => Set.mem_insert_of_mem _ h) (sub h)
  · exact Set.disjoint_left.mpr fun v hv h => by
      rcases Set.mem_insert_iff.mp hv with rfl|h'
      · exact off h
      · exact Set.disjoint_left.mp out h' h
  · simpa only [Walk.length_cons,Nat.cast_add,Nat.cast_one] using
      add_le_add hq (le_refl (1:ℝ))

lemma trace_step {A : Finset V} (pos : ∀ v, 0 ≤ w v)
    (prev : ∀ x ∈ A, Trace p a r w x l k)
    (free : 0 ≤ toll A.card) (cost : k + toll A.card ≤ k') :
    ∀ y ∈ grow G (foot p) w A, Trace p a r w y (l+1) k' := by
  have old (y) (h : y ∈ A) := (prev y h).weaken (show l ≤ l+1 by linarith)
    (show k ≤ k' by linarith)
  intro y hy
  rcases mem_union.mp hy with h|h
  · exact old y h
  obtain ⟨hc,off,low⟩ := mem_filter.mp h
  rcases (mem_filter.mp hc).2 with ha|⟨x,hx,adj⟩
  · exact old y ha
  exact ((prev x hx).extend pos adj off).weaken le_rfl (by linarith)

end Lovasz.Short
end

end PartSwitchTrace

/- Lovasz.SwitchHalf -/
section PartSwitchHalf

/-! # A bounded number of growth steps reaches more than half the vertices -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Short

open Real Lovasz.Simplified
variable {V : Type} {G : SimpleGraph V} {a b x y z : V} {p : G.Walk z z}
variable [Fintype V] {r B : ℕ} {w : V → ℝ}

def budget (r : ℕ) : ℝ := 1/(100*(r:ℝ))^4

def radiusCost (n r : ℕ) : ℝ := (r:ℝ) + 400 * height n ^ 3

lemma Base.bounds (base : Base B) (rp : 0 < r) {A : Finset V} (low : B^r ≤ A.card) :
    1 ≤ height A.card ∧ 100*(r:ℝ) ≤ height (Fintype.card V) ∧
    height A.card ≤ height (Fintype.card V) ∧ reserve A.card ≤ budget r := by
  obtain ⟨lo,h⟩ := base.seed rp (x := A.card) (by exact_mod_cast low)
  have up := height_mono (base.pos.trans_le lo) (by exact_mod_cast card_le_univ A :
    (A.card:ℝ) ≤ Fintype.card V)
  have r1 : 1 ≤ (r:ℝ) := by exact_mod_cast rp
  exact ⟨by linarith,h.trans up,up,one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) h 4)⟩

theorem grow_half (ex : Expands G) (base : Base B) (rp : 0 < r)
    (large : B^r ≤ (TreeBall p a r).ncard) (size : (foot p).ncard ≤ 8*r)
    (pos : ∀ x, 0 ≤ w x) (unit : (∑ x, w x ^ 2) = 1) :
    ∃ A : Finset V, Fintype.card V < 2*A.card ∧
      ∀ x ∈ A, Trace p a r w x (radiusCost (Fintype.card V) r) (budget r) := by
  let start := (TreeBall p a r).toFinset
  have seed : B^r ≤ start.card := by
    simpa only [start,Set.toFinset_card,Set.fintypeCard_eq_ncard] using large
  let N := Fintype.card V
  have hp : 0 < height N := by
    have ⟨h,_,u,_⟩ := base.bounds rp seed
    exact lt_of_lt_of_le (by linarith : 0 < height start.card) u
  have sp : 0 < step N := by unfold step; positivity
  by_contra none
  have iterate (j : ℕ) : ∃ A : Finset V, B^r ≤ A.card ∧ (j:ℝ)*step N ≤ height A.card ∧
      ∀ x ∈ A, Trace p a r w x ((r:ℝ)+j) (budget r - reserve A.card) := by
    induction j with
    | zero =>
      obtain ⟨big,_,_,le⟩ := base.bounds rp seed
      refine ⟨start,seed,by simpa using (show 0 ≤ height start.card by linarith),?_⟩
      intro x hx
      exact (trace_seed w (by simpa [start] using hx : x ∈ TreeBall p a r)).weaken
        (by simp) (sub_nonneg.mpr le)
    | succ j ih =>
      obtain ⟨A,low,level,prev⟩ := ih
      obtain ⟨big,_,up,_⟩ := base.bounds rp low
      have small : 2*A.card ≤ N := by
        by_contra! enough
        refine none ⟨A,enough,fun x hx => (prev x hx).weaken ?_ ?_⟩
        · have bound : (j:ℝ) ≤ height N / step N := (le_div_iff₀ sp).mpr (level.trans up)
          have eq : height N / step N = 400 * height N ^ 3 := by
            unfold step
            rw [div_div_eq_mul_div]
            ring
          exact add_le_add le_rfl (bound.trans_eq eq)
        · exact sub_le_self _ (by unfold reserve; positivity)
      obtain ⟨inc,pay⟩ := grow_step ex base unit rp low small size
      refine ⟨grow G (foot p) w A, low.trans (card_le_card (kept _ _ _ _)),?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact (add_le_add level le_rfl).trans inc
      · rw [Nat.cast_succ,← add_assoc]
        exact trace_step pos prev (by unfold toll; positivity) (by linarith only [pay])
  obtain ⟨j,hj⟩ := exists_nat_gt (height N / step N)
  obtain ⟨A,low,level,_⟩ := iterate j
  exact ((div_lt_iff₀ sp).mp hj).not_ge (level.trans (base.bounds rp low).2.2.1)

lemma meet_halves {A D : Finset V} (left : Fintype.card V < 2*A.card)
    (right : Fintype.card V < 2*D.card) : ∃ x, x ∈ A ∧ x ∈ D := by
  have eq := card_union_add_card_inter A D
  have cap := card_le_univ (A ∪ D)
  obtain ⟨x,h⟩ := card_pos.mp (show 0 < (A ∩ D).card by omega)
  exact ⟨x,mem_inter.mp h⟩

end Lovasz.Short
end

end PartSwitchHalf

/- Lovasz.SwitchCheap -/
section PartSwitchCheap

/-! # Joining the two traces and erasing loops -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Short

open Real Lovasz.Simplified
variable {V : Type} {G : SimpleGraph V} {a b x y z : V} {p : G.Walk z z}
variable [Fintype V] {r B : ℕ} {w : V → ℝ}

def wings (p : G.Walk z z) (a b : V) (r : ℕ) :=
  TreeBall p a r ∪ TreeBall p b r

def lengthCap (n r : ℕ) := 2 * radiusCost n r + 1

def Candidate (p : G.Walk z z) (a b : V) (r : ℕ) (t : Set V × Set V) : Prop :=
  t.2 ⊆ wings p a b r ∧ t.2.ncard ≤ 2*(r+1) ∧
    ∃ D, Via G a b D ∧ Disjoint D (foot p) ∧
      (D.ncard:ℝ) ≤ lengthCap (Fintype.card V) r ∧ D ⊆ t.1 ∪ t.2

lemma erase_walk {M H : Set V} {q : G.Walk a b}
    (len : (q.length:ℝ) ≤ 2 * radiusCost (Fintype.card V) r)
    (sub : foot q ⊆ M ∪ H) (out : Disjoint M (foot p))
    (one : ∀ v ∈ H, v ∈ foot p → v = a ∨ v = b)
    (wing : H ⊆ wings p a b r) (num : H.ncard ≤ 2*(r+1)) :
    Candidate p a b r (M,H) := by
  let D := foot q.bypass \ {a,b}
  have inc : D ⊆ foot q.bypass := Set.sdiff_subset
  have small : D ⊆ M ∪ H := fun v hv => sub (q.support_bypass_subset_support (inc hv))
  refine ⟨wing,num,D,⟨q.bypass,q.bypass_isPath,?_⟩,?_,?_,small⟩
  · intro v
    refine ⟨fun h => ?_,?_⟩
    · by_cases e : v = a ∨ v = b
      · exact e.imp_right Or.inl
      exact .inr (.inr ⟨h,e⟩)
    · rintro (rfl|rfl|h)
      · exact Walk.start_mem_support _
      · exact Walk.end_mem_support _
      · exact h.1
  · refine Set.disjoint_left.mpr (fun v hv h => ?_)
    exact (small hv).elim (fun m => Set.disjoint_left.mp out m h)
      (fun he => hv.2 (one v he h))
  · have bd := ((Set.ncard_mono inc).trans foot_le).trans
      (Nat.add_le_add_right q.length_bypass_le_length 1)
    have bd' : (D.ncard:ℝ) ≤ (q.length:ℝ) + 1 := by exact_mod_cast bd
    exact bd'.trans (add_le_add len le_rfl)

lemma join_traces (h : Minimum p) (hp : p.IsCycle) (short : 4*r < p.length)
    (ha : a ∈ foot p) (hb : b ∈ foot p) (pos : ∀ v, 0 ≤ w v)
    (l : Trace p a r w x (radiusCost (Fintype.card V) r) (budget r))
    (u : Trace p b r w x (radiusCost (Fintype.card V) r) (budget r)) :
    ∃ t, Candidate p a b r t ∧ price w t.1 ≤ 2*budget r := by
  obtain ⟨s,M,H,sm,mo,ha',hc,sl,mc⟩ := l
  obtain ⟨q,N,K,qn,no,hb',kc,ql,nc⟩ := u
  refine ⟨(M ∪ N,H ∪ K),erase_walk (q := s.reverse.append q) ?_ ?_
    (Set.disjoint_union_left.mpr ⟨mo,no⟩) ?_ (Set.union_subset_union ha' hb') ?_,?_⟩
  · rw [Walk.length_append,Walk.length_reverse,Nat.cast_add,two_mul]
    exact add_le_add sl ql
  · intro v hv
    simp only [foot,Set.mem_ofPred_eq,Walk.mem_support_append_iff,
      Walk.support_reverse,List.mem_reverse] at hv
    rcases hv with e|e
    · exact (sm e).imp (fun i => Or.inl i) (fun i => Or.inl i)
    · exact (qn e).imp (fun i => Or.inr i) (fun i => Or.inr i)
  · intro v hv vc
    exact Or.imp (fun hh => h.single hp ha short v (ha' hh) vc)
      (fun hh => h.single hp hb short v (hb' hh) vc) hv
  · exact (Set.ncard_union_le H K).trans (by omega)
  · rw [two_mul]
    exact (price_union pos M N).trans (add_le_add mc nc)

theorem cheap_path (ex : Expands G) (base : Base B) (rp : 0 < r)
    (h : Minimum p) (hp : p.IsCycle) (short : 4*r < p.length) (len : p.length ≤ 8*r)
    (deg : ∀ v, B+3 ≤ (G.neighborSet v).ncard) (ha : a ∈ foot p) (hb : b ∈ foot p)
    (pos : ∀ v, 0 ≤ w v) (unit : (∑ v, w v ^ 2) = 1) :
    ∃ t, Candidate p a b r t ∧ price w t.1 ≤ 2*budget r := by
  have sz := (foot_count hp).trans_le len
  obtain ⟨A,lc,left⟩ := grow_half ex base rp (balls_large h hp deg a short) sz pos unit
  obtain ⟨D,rc,right⟩ := grow_half ex base rp (balls_large h hp deg b short) sz pos unit
  obtain ⟨v,hv,kv⟩ := meet_halves lc rc
  exact join_traces h hp short ha hb pos (left v hv) (right v kv)

end Lovasz.Short
end

end PartSwitchCheap

/- Lovasz.SwitchSupply -/
section PartSwitchSupply

/-! # Independent selection of all requested paths -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Short

open Real Lovasz.Simplified
variable {V : Type} {G : SimpleGraph V} {a b x y z : V} {p : G.Walk z z}
variable [Fintype V] {r B : ℕ} {w : V → ℝ}

lemma small_overlap {m : ℕ} (rp : 0 < r) (few : m ≤ 8*r) :
    (m:ℝ)^2 * ((2*budget r)^2 + 2*(2*budget r)*(2*((r:ℝ)+1))) < 1 := by
  have r1 : 1 ≤ (r:ℝ) := by exact_mod_cast rp
  have r0 : 0 < (r:ℝ) := by linarith
  have ml : (m:ℝ) ≤ 8*(r:ℝ) := by exact_mod_cast few
  have bp : 0 < budget r := by unfold budget; positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ml 2) (by positivity))
  have b : 2*budget r ≤ 1 := by
    unfold budget
    rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact (by norm_num : (2:ℝ) ≤ 100^4).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) 4)
  have cheap : (2*budget r)^2 + 2*(2*budget r)*(2*((r:ℝ)+1)) ≤
      2*budget r * (9*r) := by
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 2*budget r + 2*(2*((r:ℝ)+1)) ≤ 9*r by linarith) (show 0 ≤ 2*budget r by positivity)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left cheap (by positivity))
  unfold budget
  field_simp
  linarith

lemma sum_hit (H : Set V) : ∑ v, hit H v = (H.ncard:ℝ) := by
  have eq : univ.filter (fun v => v ∈ H) = H.toFinset := by ext; simp
  simp only [hit,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,
    Set.toFinset_card,Set.fintypeCard_eq_ncard]

variable {P : Finset (V × V)}

omit [Fintype V] in
lemma separate_wings (h : Minimum p) (hp : p.IsCycle) (short : 4*r < p.length)
    (matched : Pairing (foot p) P) {i j : V × V} (hi : i ∈ P) (hj : j ∈ P) (ne : i ≠ j) :
    Disjoint (wings p i.1 i.2 r) (wings p j.1 j.2 r) := by
  have go (u v) (hu : u ∈ tips i) (hv : v ∈ tips j) :=
    h.disjoint hp (matched.inside i hi hu) (matched.inside j hj hv)
      (fun e => Set.disjoint_left.mp (matched.sep i hi j hj ne) hu (e.symm ▸ hv)) short
  unfold wings
  rw [Set.disjoint_union_left,Set.disjoint_union_right,Set.disjoint_union_right]
  exact ⟨⟨go _ _ (by simp [tips]) (by simp [tips]),go _ _ (by simp [tips]) (by simp [tips])⟩,
    ⟨go _ _ (by simp [tips]) (by simp [tips]),go _ _ (by simp [tips]) (by simp [tips])⟩⟩

theorem supply_paths (ex : Expands G) (base : Base B) (rp : 0 < r)
    (h : Minimum p) (hp : p.IsCycle) (short : 4*r < p.length) (len : p.length ≤ 8*r)
    (deg : ∀ v, B+3 ≤ (G.neighborSet v).ncard) (matched : Pairing (foot p) P)
    (count : P.card ≤ p.length) : Supply G (foot p) P (lengthCap (Fintype.card V) r) := by
  let Q (i : ↥P) := {t // Candidate p i.val.1 i.val.2 r t}
  let M (i : ↥P) (t : Q i) := t.val.1
  let H (i : ↥P) (t : Q i) := t.val.2
  have cheap (i : ↥P) (c : V → ℝ) (pos : ∀ x, 0 ≤ c x) (unit : (∑ x, c x ^ 2) = 1) :
      ∃ t : Q i, ∑ x, c x * hit (M i t) x ≤ 2*budget r := by
    have ins := matched.inside i.val i.property
    obtain ⟨t,ok,cost⟩ := cheap_path ex base rp h hp short len deg
      (ins (by simp [tips] : i.val.1 ∈ tips i.val))
      (ins (by simp [tips] : i.val.2 ∈ tips i.val)) pos unit
    exact ⟨⟨t,ok⟩,cost⟩
  have nonempty (i : ↥P) : Nonempty (Q i) := by
    obtain ⟨t,_⟩ := cheap i (fun x => if x = z then 1 else 0)
      (fun x => by split <;> norm_num) (by simp)
    exact ⟨t⟩
  have sep (i j : ↥P) (ne : i ≠ j) (s : Q i) (t : Q j) : Disjoint (H i s) (H j t) :=
    (separate_wings h hp short matched i.property j.property
      (fun e => ne (Subtype.ext e))).mono s.property.1 t.property.1
  have ends (i : ↥P) (s : Q i) : ∑ x, hit (H i s) x ≤ 2*((r:ℝ)+1) := by
    rw [sum_hit]
    exact_mod_cast s.property.2.1
  have few : Fintype.card (↥P) ≤ 8*r := by simpa using count.trans len
  obtain ⟨choice,dis⟩ := disjoint_paths_of_cheap_middle M H (by unfold budget; positivity)
    (by positivity) sep ends cheap (small_overlap rp few)
  choose D path out bound sub using fun i : ↥P => (choice i).property.2.2
  refine ⟨fun i => if hi : i ∈ P then D ⟨i,hi⟩ else ∅,?_,?_⟩
  · intro i hi
    simp only [dite_eq_left hi]
    exact ⟨path ⟨i,hi⟩,out ⟨i,hi⟩,bound ⟨i,hi⟩⟩
  · intro i hi j hj ne
    simp only [dite_eq_left hi,dite_eq_left hj]
    exact (dis ⟨i,hi⟩ ⟨j,hj⟩ (fun e => ne (congrArg Subtype.val e))).mono (sub _) (sub _)

end Lovasz.Short
end

end PartSwitchSupply

/- Lovasz.SwitchInCore -/
section PartSwitchInCore

/-! # The short-switch bound inside an expanding core -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Short

open Real Lovasz.Simplified
variable {V : Type} {G : SimpleGraph V} {a b x y z : V} {p : G.Walk z z}
variable [Fintype V] {r B : ℕ} {w : V → ℝ}

lemma final_count {g n : ℕ} {L : ℝ} (gl : g ≤ 8*r)
    (low : 100*(r:ℝ) ≤ height n) (big : 1 ≤ L) (up : height n ≤ L) :
    0 ≤ lengthCap n r ∧ (g:ℝ) + (g:ℝ)/2 * lengthCap n r ≤ 1000 * L ^ 4 := by
  have h0 : 0 ≤ height n := le_trans (by positivity) low
  have l0 : 0 ≤ L := h0.trans up
  have gl' : (g:ℝ) ≤ 8*(r:ℝ) := by exact_mod_cast gl
  have g1 : (g:ℝ) ≤ L := by linarith
  have k0 : 0 ≤ lengthCap n r := by unfold lengthCap radiusCost; positivity
  have k1 : lengthCap n r ≤ 803 * L^3 := by
    unfold lengthCap radiusCost
    linarith [pow_le_pow_left₀ h0 up 3,le_self_pow₀ big (by decide : (3:ℕ) ≠ 0)]
  refine ⟨k0,(add_le_add g1 (mul_le_mul (by linarith : (g:ℝ)/2 ≤ L)
    k1 k0 l0)).trans ?_⟩
  linarith [le_self_pow₀ big (by decide : (4:ℕ) ≠ 0),pow_nonneg l0 4]

theorem switch_from_cycle (ex : Expands G) (base : Base B)
    (deg : ∀ v, B+3 ≤ (G.neighborSet v).ncard)
    (h : Minimum p) (hp : p.IsCycle) (even : Even p.length)
    {L : ℝ} (big : 1 ≤ L) (up : height (Fintype.card V) ≤ L) :
    ∃ S : Switch G, (S.site.ncard:ℝ) ≤ 1000 * L ^ 4 := by
  obtain ⟨P,pair,count,go⟩ := cycle_plan_count hp even
  obtain ⟨m,hm⟩ := even
  have gl := hp.three_le_length
  by_cases four : p.length = 4
  · have nil : P = ∅ := card_eq_zero.mp (by omega)
    have supplied : Supply G (foot p) P 0 := by
      subst P
      exact ⟨fun _ => ∅,by simp,by simp⟩
    obtain ⟨S,bd⟩ := go 0 le_rfl supplied
    rw [four] at bd
    refine ⟨S,?_⟩
    rw [mul_zero,add_zero,Nat.cast_ofNat] at bd
    linarith only [bd,one_le_pow₀ (n := 4) big]
  let r := (p.length-1)/4
  have rp : 0 < r := by unfold r; omega
  have small : 4*r < p.length := by unfold r; omega
  have len : p.length ≤ 8*r := by unfold r; omega
  have low : B^r ≤ Fintype.card V :=
    (balls_large h hp deg z small).trans (by
      simpa only [Set.ncard_univ,Nat.card_eq_fintype_card] using
        Set.ncard_mono (Set.subset_univ (TreeBall p z r)))
  have sz := (base.seed rp (x := Fintype.card V) (by exact_mod_cast low)).2
  obtain ⟨kn,cap⟩ := final_count len sz big up
  obtain ⟨S,bd⟩ := go _ kn (supply_paths ex base rp h hp small len deg pair (by omega))
  exact ⟨S,bd.trans cap⟩

theorem shortest_cycle (ne : Nonempty V) (many : Fintype.card V ≤ G.edgeSet.ncard) :
    ∃ (z : V) (p : G.Walk z z), p.IsCycle ∧ Minimum p := by
  obtain ⟨x,c,hc⟩ := exists_isCycle_of_card_le
    (G := G) (by simpa only [Nat.card_eq_fintype_card] using many)
  let T (n : ℕ) := ∃ (y : V) (q : G.Walk y y), q.IsCycle ∧ q.length = n
  have someT : ∃ n, T n := ⟨_,x,c,hc,rfl⟩
  obtain ⟨v,p,hp,len⟩ := Nat.find_spec someT
  exact ⟨v,p,hp,fun y q hq => len.trans_le (Nat.find_min' someT ⟨y,q,hq,rfl⟩)⟩

end Lovasz.Short
end

end PartSwitchInCore

/- Lovasz.SwitchInput -/
section PartSwitchInput

/-! # Short switches in dense bipartite graphs, sixth draft, lines 451–517 -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Short

open Real Lovasz.Simplified
variable {V : Type} {G : SimpleGraph V} {a b x y z : V} {p : G.Walk z z}
variable [Fintype V] {r B : ℕ} {w : V → ℝ}

def limit (n : ℕ) : ℝ := 1000 * log (4*(n:ℝ)) ^ 4

lemma log_four (n : ℕ) (pos : 0 < n) : 1 ≤ log (4*(n:ℝ)) := by
  have h := height_one (le_refl (1:ℝ))
  unfold height at h
  rw [mul_one] at h
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast pos
  have le := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
    (by linarith : (2:ℝ)^2 ≤ 4*(n:ℝ))
  rw [Real.log_pow,Nat.cast_ofNat] at le
  linarith

def InputAt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V → G.IsBipartite →
    d * Fintype.card V ≤ G.edgeSet.ncard →
    ∃ S : Switch G, (S.site.ncard:ℝ) ≤ limit (Fintype.card V)

theorem input_at_base (base : Base B) : InputAt (3*(B+3)) := by
  intro V ft G ne bip many
  let d : ℝ := 3*((B:ℝ)+3)
  have dp : 0 < d := by unfold d; positivity
  have n1 : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ne
  have lower : d * Fintype.card V ≤ (G.edgeSet.ncard:ℝ) := by
    unfold d
    exact_mod_cast many
  have rich : Rich G d := lower.trans (le_mul_of_one_le_right (by positivity)
    (bonus_bounds n1).1)
  obtain ⟨W,fw,H,core,size,⟨e⟩⟩ := exists_core ne rich
  have cut : (B:ℝ)+3 ≤ d / bonus (Fintype.card W) :=
    le_trans (by unfold d; linarith) (core.lower dp)
  have degree (x : W) : B+3 ≤ (H.neighborSet x).ncard := by
    exact_mod_cast cut.trans (core.degree dp x)
  have card : Fintype.card W ≤ H.edgeSet.ncard := by
    have big : 1 ≤ d / bonus (Fintype.card W) := by linarith [Nat.cast_nonneg (α := ℝ) B]
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (Fintype.card W)) big).trans
      core.density
  obtain ⟨z,p,hp,h⟩ := shortest_cycle core.nonempty card
  have even := isBipartite_iff_forall_walk_even_length.mp (Colorable.of_hom e.toHom bip) z p
  have up : height (Fintype.card W) ≤ log (4*(Fintype.card V:ℝ)) := by
    have h1 := core.order
    have size' : (Fintype.card W:ℝ) ≤ Fintype.card V := by exact_mod_cast size
    exact Real.log_le_log (by linarith) (by linarith)
  obtain ⟨S,cap⟩ := switch_from_cycle (core.expansion dp) base degree h hp even
    (log_four _ (Fintype.card_pos_iff.mpr ne)) up
  exact ⟨S.map e.toHom e.injective,(Nat.cast_le.mpr
    (S.map_size e.toHom e.injective).le).trans cap⟩

/-- The sixth draft's short-switch lemma, with the explicit choice C_* = 1000. -/
theorem switchinput : ∃ d : ℕ, 0 < d ∧ InputAt d := by
  obtain ⟨B,base⟩ := base_exists
  exact ⟨3*(B+3),by omega,input_at_base base⟩

end Lovasz.Short
end

end PartSwitchInput

/- Lovasz.SwitchFree -/
section PartSwitchFree

/-! # Every switch-free subgraph of the frequent graph has few edges -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six

open Real Lovasz.Simplified Lovasz.Unified
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

open Lovasz.Short

def maxOrder (a : ℕ) : ℕ := ⌈1000 * log (8*(a:ℝ)) ^ 4⌉₊

lemma order_cap {n : ℕ} (hn : 0 < n) (size : n ≤ 2*a) : limit n ≤ (maxOrder a : ℝ) := by
  have le : (n:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast size
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have lg := Real.log_le_log (by positivity : 0 < 4*(n:ℝ)) (by linarith : 4*(n:ℝ) ≤ 8*a)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (log_four n hn)) lg 4)
    (by norm_num : (0:ℝ) ≤ 1000)).trans (Nat.le_ceil _)

def Free (G : SimpleGraph V) (a : ℕ) := ∀ S : Switch G, maxOrder a < S.site.ncard

theorem no_dense_piece (input : InputAt k) (bip : H.IsBipartite)
    (free : Free H a) (U : Set W) (small : U.ncard ≤ 2*a) :
    (H.induce U).edgeSet.ncard ≤ k * U.ncard := by
  by_contra! dense
  have ne : Nonempty U := by
    obtain ⟨e,_⟩ := Set.nonempty_of_ncard_ne_zero
      (lt_of_le_of_lt (Nat.zero_le _) dense).ne'
    induction e with
    | h x y => exact ⟨x⟩
  rw [← Set.fintypeCard_eq_ncard] at small dense
  let f : H.induce U ↪g H := SimpleGraph.Embedding.induce _
  obtain ⟨S,bd⟩ := input U (H.induce U) ne (Colorable.of_hom f.toHom bip) dense.le
  have le : S.site.ncard ≤ maxOrder a :=
    Nat.cast_le.mp (bd.trans (order_cap (Fintype.card_pos_iff.mpr ne) small))
  exact (free (S.map f.toHom f.injective)).not_ge ((S.map_size _ _).trans_le le)

variable {q K : ℝ} {A : Ω → Set V}

theorem switchfree (input : InputAt k) (bip : G.IsBipartite) (qp : 0 < q)
    (kn : 0 ≤ K) (eq : ∀ x, total A x = q) (small : ∀ i, (A i).ncard ≤ 2*a)
    (f : H →g frequent G A q K) (inj : Function.Injective f) (free : Free H a) :
    (H.edgeSet.ncard:ℝ) ≤ (k:ℝ)*K*Fintype.card W := by
  let I := fun i => f ⁻¹' A i
  have b : H.IsBipartite := Colorable.of_hom
    (⟨f,fun e => (f.map_adj e).1⟩ : H →g G) bip
  have freq (x y : W) (adj : H.Adj x y) : q ≤ K * together I x y := by
    simpa only [together,I,hit,Set.mem_preimage] using (f.map_adj adj).2
  have same (x : W) : total I x = q := by
    simpa only [total,I,hit,Set.mem_preimage] using eq (f x)
  refine frequent_average qp kn same freq (fun i => ?_)
  have size : (I i).ncard ≤ 2*a := by
    rw [← Set.ncard_image_of_injective (I i) inj]
    exact (Set.ncard_mono (Set.image_preimage_subset f (A i))).trans (small i)
  exact_mod_cast no_dense_piece input b free (I i) size

end Lovasz.Six
end

end PartSwitchFree

/- Lovasz.FrequentCopies -/
section PartFrequentCopies

/-! # Uniform counts and invariance under graph automorphisms -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six

open Real Lovasz.Simplified Lovasz.Unified
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

/-- Inverse images give the same uniform translate law as images. -/
def copies (G : SimpleGraph V) (U : Set V) (φ : G ≃g G) := φ ⁻¹' U

omit [Fintype V] in
lemma copies_card (U : Set V) (φ : G ≃g G) : (copies G U φ).ncard = U.ncard :=
  Set.ncard_preimage_of_injective_subset_range φ.injective (by simp [φ.surjective.range_eq])

lemma copies_edges (U : Set V) (φ : G ≃g G) :
    (G.induce (copies G U φ)).edgeSet.ncard = (G.induce U).edgeSet.ncard := by
  have onto : Set.BijOn φ (copies G U φ) U :=
    ⟨fun _ h => h,φ.injective.injOn,fun y hy => ⟨φ.symm y,by simp [copies,hy],by simp⟩⟩
  rw [edges_eq,edges_eq,(φ.induce onto).card_edgeFinset_eq]

def shift (ψ : G ≃g G) : (G ≃g G) ≃ (G ≃g G) where
  toFun φ := ψ.trans φ
  invFun φ := ψ.symm.trans φ
  left_inv φ := by ext x; change φ (ψ (ψ.symm x)) = φ x; simp
  right_inv φ := by ext x; change φ (ψ.symm (ψ x)) = φ x; simp

variable [Fintype (G ≃g G)] {U : Set V}

omit [Fintype V] in
lemma total_shift (U : Set V) (ψ : G ≃g G) (x : V) :
    total (copies G U) (ψ x) = total (copies G U) x := by
  simpa only [shift,total,hit,copies,Set.mem_preimage,Equiv.coe_fn_mk,RelIso.trans_apply]
    using (Equiv.sum_comp (shift ψ) (fun φ => hit (copies G U φ) x))

omit [Fintype V] in
lemma together_shift (U : Set V) (ψ : G ≃g G) (x y : V) :
    together (copies G U) (ψ x) (ψ y) = together (copies G U) x y := by
  simpa only [shift,together,hit,copies,Set.mem_preimage,Equiv.coe_fn_mk,RelIso.trans_apply]
    using (Equiv.sum_comp (shift ψ) (fun φ => hit (copies G U φ) x * hit (copies G U φ) y))

omit [Fintype V] in
lemma uniform_copies (vt : VertexTransitive G) (ne : U.Nonempty) :
    ∃ q : ℝ, 0 < q ∧ ∀ x, total (copies G U) x = q := by
  obtain ⟨x,hx⟩ := ne
  refine ⟨total (copies G U) x,?_,?_⟩
  · have one := single_le_sum (f := fun φ => hit (copies G U φ) x)
      (fun φ _ => hit_nn _ _) (mem_univ (RelIso.refl G.Adj))
    exact lt_of_lt_of_le (by simp [hit,copies,hx]) one
  · intro y
    obtain ⟨ψ,rfl⟩ := vt x y
    exact total_shift _ ψ _

omit [Fintype V] in
theorem frequent_transitive (vt : VertexTransitive G) (U : Set V) (q K : ℝ) :
    VertexTransitive (frequent G (copies G U) q K) := by
  intro x y
  obtain ⟨ψ,h⟩ := vt x y
  refine ⟨⟨ψ.toEquiv,?_⟩,h⟩
  intro a b
  change (G.Adj (ψ a) (ψ b) ∧ q ≤ K*together (copies G U) (ψ a) (ψ b)) ↔
    (G.Adj a b ∧ q ≤ K*together (copies G U) a b)
  rw [ψ.map_adj_iff,together_shift]

end Lovasz.Six
end

end PartFrequentCopies

/- Lovasz.FrequentGraph -/
section PartFrequentGraph

/-! # The regular frequent subgraph and the switch-free estimate -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six

open Real Lovasz.Simplified Lovasz.Unified
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

def factor (d : ℕ) := scale d ^ 500

lemma factor_pos (d : ℕ) : 0 < factor d := pow_pos (scale_pos d) _

def Dense (G : SimpleGraph V) (d : ℕ) (U : Set V) : Prop :=
  U.Nonempty ∧ (d:ℝ) * U.ncard ≤ factor d * (G.induce U).edgeSet.ncard

structure FrequentData (G T : SimpleGraph V) (d a k : ℕ) : Prop where
  sub : T ≤ G
  transitive : VertexTransitive T
  degree : ∃ t, Regular T t ∧ (d:ℝ) ≤ factor d * t
  sparse : ∀ {W : Type} [Fintype W] {H : SimpleGraph W} (f : H →g T),
    Function.Injective f → Free H a →
      (H.edgeSet.ncard:ℝ) ≤ (k:ℝ) * factor d * Fintype.card W
  piece : ∀ {W : Type} [Fintype W] {H : SimpleGraph W} (f : H →g T),
    Function.Injective f → ∀ c : ℝ, c * factor d * Fintype.card W < (H.edgeSet.ncard:ℝ) →
    ∃ S : Set W, S.ncard ≤ 2*a ∧ c * S.ncard < ((H.induce S).edgeSet.ncard:ℝ)

theorem has_piece {q K : ℝ} {A : Ω → Set V} (qp : 0 < q) (kn : 0 ≤ K)
    (eq : ∀ x, total A x = q) (small : ∀ i, (A i).ncard ≤ 2*a)
    (f : H →g frequent G A q K) (inj : Function.Injective f) (c : ℝ)
    (h : c * K * Fintype.card W < (H.edgeSet.ncard:ℝ)) :
    ∃ S : Set W, S.ncard ≤ 2*a ∧ c * S.ncard < ((H.induce S).edgeSet.ncard:ℝ) := by
  by_contra! none
  let I := fun i => f ⁻¹' A i
  have freq (x y : W) (adj : H.Adj x y) : q ≤ K * together I x y := by
    simpa only [together,I,hit,Set.mem_preimage] using (f.map_adj adj).2
  have same (x : W) : total I x = q := by
    simpa only [total,I,hit,Set.mem_preimage] using eq (f x)
  apply h.not_ge
  refine frequent_average qp kn same freq (fun i => none (I i) ?_)
  rw [← Set.ncard_image_of_injective (I i) inj]
  exact (Set.ncard_mono (Set.image_preimage_subset f (A i))).trans (small i)

theorem frequent_graph (input : Short.InputAt k) (bip : G.IsBipartite)
    (vt : VertexTransitive G) (reg : Regular G d) {U : Set V}
    (dense : Dense G d U) (size : U.ncard ≤ 2*a) :
    ∃ T, FrequentData G T d a k := by
  let : Finite (G ≃g G) := Finite.of_injective (fun φ : G ≃g G => (φ : V → V))
    (fun _ _ h => RelIso.ext (congrFun h))
  let : Fintype (G ≃g G) := Fintype.ofFinite _
  obtain ⟨q,qp,eq⟩ := uniform_copies vt dense.1
  let T := frequent G (copies G U) q (factor d)
  have trans : VertexTransitive T := frequent_transitive vt _ _ _
  have small (i : G ≃g G) : (copies G U i).ncard ≤ 2*a := (copies_card U i).trans_le size
  have low (i : G ≃g G) : (d:ℝ) * (copies G U i).ncard ≤
      factor d * (G.induce (copies G U i)).edgeSet.ncard := by
    rw [copies_card,copies_edges]
    exact dense.2
  refine ⟨T,fun _ _ e => e.1,trans,?_,?_,?_⟩
  · obtain ⟨x,_⟩ := dense.1
    have regT := trans.regular x
    refine ⟨_,regT,?_⟩
    have large := frequent_large qp (factor_pos d) eq reg low
    have cards : 2*(T.edgeSet.ncard:ℝ) =
        (Fintype.card V:ℝ)*(T.neighborSet x).ncard := by exact_mod_cast regT.edge_count
    have np : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty V from ⟨x⟩)
    change _ ≤ factor d * (2*(T.edgeSet.ncard:ℝ)) at large
    rw [cards] at large
    apply le_of_mul_le_mul_left _ np
    linarith only [large]
  · intro W fw H f inj free
    exact switchfree input bip qp (factor_pos d).le eq small f inj free
  · intro W fw H f inj c large
    exact has_piece qp (factor_pos d).le eq small f inj c large

end Lovasz.Six
end

end PartFrequentGraph

/- Lovasz.SixWitness -/
section PartSixWitness

/-! # Least dense witnesses and their full lifts -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six

open Real Lovasz.Simplified Lovasz.Unified
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

def Least (G : SimpleGraph V) (d : ℕ) (U : Set V) :=
  Dense G d U ∧ ∀ S, Dense G d S → U.ncard ≤ S.ncard

theorem least_exists (ne : Nonempty V) (reg : Regular G d) (big : 2 ≤ scale d) :
    ∃ U, Least G d U := by
  have full : Dense G d Set.univ := by
    have eq : (G.induce Set.univ).edgeSet.ncard = G.edgeSet.ncard := by
      rw [edges_eq,edges_eq,(induceUnivIso G).card_edgeFinset_eq]
    refine ⟨Set.univ_nonempty,?_⟩
    rw [eq,Set.ncard_univ,Nat.card_eq_fintype_card,mul_comm]
    have edges : (Fintype.card V:ℝ)*d = 2*(G.edgeSet.ncard:ℝ) := by
      exact_mod_cast reg.edge_count.symm
    rw [edges]
    exact mul_le_mul_of_nonneg_right
      (big.trans (le_self_pow₀ (by linarith) (by decide : (500:ℕ) ≠ 0))) (by positivity)
  exact Set.exists_min_image {U | Dense G d U} Set.ncard (Set.toFinite _) ⟨_,full⟩

def lifted (U : Set V) := (Sum.elim (id : V → V) id) ⁻¹' U

lemma lifted_order (U : Set V) : (lifted U).ncard = 2*U.ncard := by
  have eq : ((lifted U).ncard:ℝ) = 2*(U.ncard:ℝ) := by
    rw [← hit_card,← hit_card,Fintype.sum_sum_type,two_mul]
    rfl
  exact_mod_cast eq

lemma lifted_edges (G : SimpleGraph V) (U : Set V) :
    (G.bipartiteDoubleCover.induce (lifted U)).edgeSet.ncard =
      2*(G.induce U).edgeSet.ncard := by
  have eq : 2*((G.bipartiteDoubleCover.induce (lifted U)).edgeSet.ncard:ℝ) =
      2*((G.induce U).edgeSet.ncard:ℝ) + 2*((G.induce U).edgeSet.ncard:ℝ) := by
    rw [← count_inside,← count_inside,Fintype.sum_sum_type]
    congr 1 <;> apply sum_congr rfl <;> intro x _ <;> rw [Fintype.sum_sum_type] <;>
      simp [hit,lifted]
  have le : ((G.bipartiteDoubleCover.induce (lifted U)).edgeSet.ncard:ℝ) =
      2*((G.induce U).edgeSet.ncard:ℝ) := by linarith
  exact_mod_cast le

lemma Dense.lift {U : Set V} (h : Dense G d U) :
    Dense G.bipartiteDoubleCover d (lifted U) := by
  obtain ⟨x,hx⟩ := h.1
  refine ⟨⟨.inl x,hx⟩,?_⟩
  rw [lifted_order,lifted_edges]
  push_cast
  linarith only [h.2]

theorem prune_at_witness {U : Set V} (h : Dense G d U) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), Nonempty W ∧
      Fintype.card W ≤ U.ncard ∧ Nonempty (H ↪g G) ∧
      ∀ x, (d:ℝ)/factor d ≤ (H.neighborSet x).ncard := by
  have pos := factor_pos d
  have rich : (d:ℝ)/factor d * Fintype.card U ≤ ((G.induce U).edgeSet.ncard:ℝ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pos,Set.fintypeCard_eq_ncard,mul_comm _ (factor d)]
    exact h.2
  obtain ⟨W,fw,H,ne,sm,⟨e⟩,deg⟩ :=
    prune_real (by positivity) (G.induce U) h.1.to_subtype rich
  rw [Set.fintypeCard_eq_ncard] at sm
  exact ⟨W,fw,H,ne,sm,⟨e.trans (SimpleGraph.Embedding.induce _)⟩,deg⟩

end Lovasz.Six
end

end PartSixWitness

/- Lovasz.ArcSparse -/
section PartArcSparse

/-! # Sparse paths and cycles for an arbitrary family of vertex sets -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six.Arcs

open Lovasz.Short Real
variable {V W I : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {x y o : V} {p : G.Walk x o} {n m h : ℕ} {S : I → Set V} {k : I → ℕ}

def Sparse (p : G.Walk x o) (S : I → Set V) (k : I → ℕ) : Prop :=
  ∀ i, (foot p ∩ S i).ncard ≤ k i

def Goal (G : SimpleGraph V) (S : I → Set V) (k : I → ℕ) (m : ℕ) : Prop :=
  ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ 2*m ∧ Sparse c S (fun i => 2*(k i+1))

lemma Sparse.down {a b : V} {q : G.Walk a b} (sp : Sparse p S k)
    (sub : q.support ⊆ p.support) : Sparse q S k :=
  fun i => (Set.ncard_mono (show foot q ∩ S i ⊆ foot p ∩ S i from
    fun _ h => ⟨sub h.1,h.2⟩)).trans (sp i)

omit [Fintype V] in
lemma Sparse.loose (sp : Sparse p S k) : Sparse p S (fun i => k i + 1) :=
  fun i => (sp i).trans (Nat.le_succ _)

lemma Sparse.cons (sp : Sparse p S k) (edge : G.Adj y x) :
    Sparse (.cons edge p) S (fun i => k i + 1) := by
  intro i
  have sub : foot (Walk.cons edge p) ∩ S i ⊆ insert y (foot p ∩ S i) := by
    intro v hv
    rcases List.mem_cons.mp (show v ∈ y :: p.support from hv.1) with e|h
    · exact .inl e
    · exact .inr ⟨h,hv.2⟩
  exact (Set.ncard_mono sub).trans ((Set.ncard_insert_le _ _).trans
    (Nat.add_le_add_right (sp i) _))

lemma unique_short (no : ¬ Goal G S k m) {q : G.Walk x o}
    (hp : p.IsPath) (hq : q.IsPath) (lp : p.length ≤ m) (lq : q.length ≤ m)
    (sp : Sparse p S (fun i => k i + 1)) (sq : Sparse q S (fun i => k i + 1)) :
    p = q := by
  by_contra diff
  obtain ⟨w,_,_,c,hc,sub⟩ := hp.exists_isCycle_sublist_of_ne hq diff
  apply no
  refine ⟨w,c,hc,?_,?_⟩
  · have le := sub.length_le
    simp only [List.length_append,List.length_tail,List.length_reverse,Walk.length_support] at le
    omega
  · intro i
    have cover : foot c ∩ S i ⊆ (foot p ∩ S i) ∪ (foot q ∩ S i) := by
      rintro v ⟨h,hs⟩
      rcases List.mem_append.mp (sub.subset h) with e|e
      · exact .inl ⟨e,hs⟩
      · exact .inr ⟨List.mem_reverse.mp (List.mem_of_mem_tail e),hs⟩
    simp only [two_mul]
    exact (Set.ncard_mono cover).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add (sp i) (sq i)))

lemma fresh (no : ¬ Goal G S k m) (hp : p.IsPath) (lp : p.length < m)
    (sp : Sparse p S k) (adj : G.Adj x y) (ne : y ≠ p.snd) : y ∉ p.support := by
  intro hit
  let q := Walk.cons adj .nil
  have one : Sparse q S (fun i => k i + 1) := by
    have sub : q.support ⊆ p.support := by
      intro v hv
      simp [q] at hv
      rcases hv with rfl|rfl
      · exact p.start_mem_support
      · exact hit
    exact (sp.down sub).loose
  have eq := unique_short no (hp.takeUntil hit) (single_path adj)
    ((p.length_takeUntil_le_length hit).trans lp.le) (by simp; omega)
    (sp.loose.down (p.support_takeUntil_subset_support hit)) one
  apply ne
  apply hp.eq_snd_of_mem_edges
  apply p.edges_takeUntil_subset_edges hit
  simp [eq]

end Lovasz.Six.Arcs
end

end PartArcSparse

/- Lovasz.ArcVisit -/
section PartArcVisit

/-! # Charging a failed extension to an earlier visit -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six.Arcs

open Lovasz.Short Real
variable {V W I : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {x y o : V} {p : G.Walk x o} {n m h : ℕ} {S : I → Set V} {k : I → ℕ}

def endpoints (G : SimpleGraph V) (o : V) (S : I → Set V) (k : I → ℕ) (n : ℕ) :=
  univ.filter fun x => ∃ p : G.Walk x o, p.IsPath ∧ p.length = n ∧ Sparse p S k

def close (S : I → Set V) (k : I → ℕ) (h : ℕ) (v : V) :=
  univ.filter fun y => ∃ i, v ∈ S i ∧ y ∈ S i ∧ k i ≤ h

def lost (G : SimpleGraph V) (o : V) (S : I → Set V) (k : I → ℕ) (n : ℕ) :=
  (range (n+1)).biUnion fun j => (endpoints G o S k j).biUnion (close S k (n+1-j))

lemma late_visit (p : G.Walk x o) (U : Set V) (pos : 0 < h)
    (many : h ≤ (foot p ∩ U).ncard) :
    ∃ j ≤ p.length, h ≤ j+1 ∧ p.getVert j ∈ U := by
  by_contra! early
  let F := (range (h-1)).image p.getVert
  have sub : foot p ∩ U ⊆ (F : Set V) := by
    rintro v ⟨hv,inside⟩
    obtain ⟨j,eq,le⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    refine mem_image.mpr ⟨j,mem_range.mpr ?_,eq⟩
    have prev : ¬h ≤ j+1 := fun t => early j le t (eq.symm ▸ inside)
    omega
  have size := many.trans (Set.ncard_mono sub)
  rw [Set.ncard_coe_finset] at size
  have bound : F.card ≤ h-1 := card_image_le.trans_eq (card_range _)
  omega

lemma extension (hp : p.IsPath) (len : p.length = n) (sp : Sparse p S k)
    (kp : ∀ i, 0 < k i) (e : G.Adj y x) (path : (Walk.cons e p).IsPath) :
    y ∈ endpoints G o S k (n+1) ∪ lost G o S k n := by
  by_cases ok : Sparse (Walk.cons e p) S k
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,_,path,by simp [len],ok⟩)
  unfold Sparse at ok
  push Not at ok
  obtain ⟨i,bad⟩ := ok
  have hit : y ∈ S i := by
    by_contra miss
    have sub : foot (.cons e p) ∩ S i ⊆ foot p ∩ S i := by
      rintro v ⟨h,hv⟩
      exact ⟨(List.mem_cons.mp (show v ∈ y :: p.support from h)).resolve_left
        (fun eq => miss (eq ▸ hv)),hv⟩
    exact bad.not_ge ((Set.ncard_mono sub).trans (sp i))
  have sub : foot (.cons e p) ∩ S i ⊆ insert y (foot p ∩ S i) := by
    rintro v ⟨hv,hi⟩
    exact (List.mem_cons.mp (show v ∈ y :: p.support from hv)).imp_right (fun hv => ⟨hv,hi⟩)
  have le := (Set.ncard_mono sub).trans (Set.ncard_insert_le _ _)
  obtain ⟨j,hj,late,inS⟩ := late_visit p (S i) (kp i) (by omega)
  have reach : p.getVert j ∈ endpoints G o S k (n-j) := by
    refine mem_filter.mpr ⟨mem_univ _,p.drop j,hp.drop j,?_,?_⟩
    · rw [Walk.drop_length,len]
    · exact sp.down (p.isSubwalk_drop j).support_subset
  exact mem_union_right _ (mem_biUnion.mpr ⟨n-j,mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨p.getVert j,reach,mem_filter.mpr ⟨mem_univ _,i,inS,hit,by omega⟩⟩⟩)

end Lovasz.Six.Arcs
end

end PartArcVisit

/- Lovasz.ArcBalls -/
section PartArcBalls

/-! # Ambient balls and the number of possible earlier visits -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six.Arcs

open Lovasz.Short Real
variable {V W I : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {x y o : V} {p : G.Walk x o} {n m h : ℕ} {S : I → Set V} {k : I → ℕ}

variable {d r : ℕ}

def ball (G : SimpleGraph V) (c : V) (r : ℕ) : Set V :=
  {v | ∃ p : G.Walk v c, p.length ≤ r}

lemma volume (reg : Regular G d) (c : V) (r : ℕ) :
    (ball G c r).ncard ≤ (d+1)^r := by
  induction r with
  | zero =>
    have sub : ball G c 0 ⊆ {c} := by
      rintro v ⟨p,hp⟩
      cases p with
      | nil => exact rfl
      | cons _ _ => simp at hp
    exact (Set.ncard_mono sub).trans (by simp)
  | succ r ih =>
    let A := (ball G c r).toFinset
    let B := fun x => (insert x (G.neighborSet x)).toFinset
    have sub : ball G c (r+1) ⊆ (A.biUnion B : Set V) := by
      rintro v ⟨p,hp⟩
      cases p with
      | nil =>
        exact mem_biUnion.mpr ⟨c,Set.mem_toFinset.mpr ⟨.nil,Nat.zero_le _⟩,
          Set.mem_toFinset.mpr (.inl rfl)⟩
      | @cons u v _ e t =>
        rw [Walk.length_cons] at hp
        exact mem_biUnion.mpr ⟨v,Set.mem_toFinset.mpr ⟨t,by omega⟩,
          Set.mem_toFinset.mpr (.inr e.symm)⟩
    have size (x : V) : (B x).card ≤ d+1 := by
      unfold B
      rw [Set.toFinset_card,Set.fintypeCard_eq_ncard]
      simpa only [reg x] using Set.ncard_insert_le x (G.neighborSet x)
    have old : A.card ≤ (d+1)^r := by
      simpa only [A,Set.toFinset_card,Set.fintypeCard_eq_ncard] using ih
    rw [pow_succ]
    refine (Set.ncard_mono sub).trans ?_
    rw [Set.ncard_coe_finset]
    refine card_biUnion_le.trans ((sum_le_sum (fun x _ => size x)).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ old

def zone (G : SimpleGraph V) (f : W → V) (i : V × ℕ) : Set W := f ⁻¹' ball G i.1 i.2

def allowance (V : Type) (d : ℕ) (i : V × ℕ) := ⌊10 * (i.2:ℝ) * log (d:ℝ)⌋₊ + 2

lemma two_log (big : 2 ≤ d) : 1/2 ≤ log (d:ℝ) := by
  have lo := height_one (le_refl (1:ℝ))
  unfold height at lo
  rw [mul_one] at lo
  exact lo.trans (log_le_log (by norm_num) (by exact_mod_cast big))

def span (d h : ℕ) := ⌊(h:ℝ)/(4*log (d:ℝ))⌋₊

lemma span_size (big : 2 ≤ d) (h : ℕ) : (d+1)^(span d h) ≤ 2^h := by
  have lp : 0 < log (d:ℝ) := by linarith [two_log big]
  have dp : (2:ℝ) ≤ d := by exact_mod_cast big
  have ld : log ((d:ℝ)+1) ≤ 2 * log (d:ℝ) := by
    have t := log_le_log (by positivity : 0 < (d:ℝ)+1)
      (by nlinarith : (d:ℝ)+1 ≤ (d:ℝ)^2)
    simpa only [log_pow,Nat.cast_ofNat] using t
  have low := two_log (le_refl 2)
  norm_num only [Nat.cast_ofNat] at low
  have sp : (span d h:ℝ) * (4 * log (d:ℝ)) ≤ h :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  suffices ((d:ℝ)+1)^(span d h) ≤ (2:ℝ)^h by exact_mod_cast this
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow]
  linarith only [sp,mul_le_mul_of_nonneg_left ld (Nat.cast_nonneg (span d h)),
    mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) h)]

end Lovasz.Six.Arcs
end

end PartArcBalls

/- Lovasz.ArcFront -/
section PartArcFront

/-! # Counting one-step extensions by their distinct endpoints -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six.Arcs

open Lovasz.Short Real
variable {V W I : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {x y o : V} {p : G.Walk x o} {n m h : ℕ} {S : I → Set V} {k : I → ℕ}

def exits (G : SimpleGraph V) (o : V) (S : I → Set V) (k : I → ℕ) (n : ℕ) (x : V) :=
  univ.filter fun y => ∃ q : G.Walk x o, q.IsPath ∧ q.length = n ∧ Sparse q S k ∧
    G.Adj x y ∧ y ≠ q.snd

lemma exits_many (degree : ∀ v, 100 ≤ (G.neighborSet v).ncard)
    (x : V) (hx : x ∈ endpoints G o S k n) : 99 ≤ (exits G o S k n x).card := by
  obtain ⟨q,hq,len,sp⟩ := (mem_filter.mp hx).2
  have sub : G.neighborSet x \ {q.snd} ⊆ (exits G o S k n x : Set V) :=
    fun y h => mem_filter.mpr ⟨mem_univ _,q,hq,len,sp,h.1,h.2⟩
  have count := Set.ncard_le_ncard_sdiff_add_ncard (G.neighborSet x) {q.snd}
  have le := Set.ncard_mono sub
  rw [Set.ncard_coe_finset] at le
  rw [Set.ncard_singleton] at count
  have low := degree x
  omega

lemma comes_from (no : ¬ Goal G S k m) (sm : n < m)
    (hy : y ∈ exits G o S k n x) :
    ∃ t : G.Walk y o, t.IsPath ∧ t.length = n+1 ∧
      Sparse t S (fun i => k i + 1) ∧ t.snd = x := by
  obtain ⟨q,hq,len,sp,e,ne⟩ := (mem_filter.mp hy).2
  exact ⟨.cons e.symm q,hq.cons (fresh no hq (by omega) sp e ne),
    by simp [len],sp.cons _,by simp⟩

lemma branch_count (o : V) (no : ¬ Goal G S k m) (sm : n < m)
    (degree : ∀ v, 100 ≤ (G.neighborSet v).ncard) (kp : ∀ i, 0 < k i) :
    99 * (endpoints G o S k n).card ≤
      (endpoints G o S k (n+1)).card + (lost G o S k n).card := by
  let A := endpoints G o S k n
  let B := exits G o S k n
  have sub : A.biUnion B ⊆ endpoints G o S k (n+1) ∪ lost G o S k n := by
    intro y hy
    obtain ⟨x,_,h⟩ := mem_biUnion.mp hy
    obtain ⟨q,hq,len,sp,e,ne⟩ := (mem_filter.mp h).2
    exact extension hq len sp kp e.symm (hq.cons (fresh no hq (by omega) sp e ne))
  have dis : (A : Set V).PairwiseDisjoint B := by
    intro u _ v _ ne
    refine Finset.disjoint_left.mpr fun y hu hv => ne ?_
    obtain ⟨p,hp,pl,ps,pu⟩ := comes_from no sm hu
    obtain ⟨q,hq,ql,qs,qv⟩ := comes_from no sm hv
    rw [← pu,← qv,unique_short no hp hq (by omega) (by omega) ps qs]
  refine le_trans ?_ ((card_le_card sub).trans (card_union_le _ _))
  rw [card_biUnion dis,mul_comm]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
    sum_le_sum (s := A) (f := fun _ => 99) (g := fun x => (B x).card) (exits_many degree)

def cost (s : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range (n+1), s j * 2^(n-j)

lemma cost_succ (s : ℕ → ℕ) (n : ℕ) :
    cost s (n+1) = cost s n * 2 + s (n+1) := by
  unfold cost
  rw [sum_range_succ,Nat.sub_self,pow_zero,mul_one,Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [show n+1-j = n-j+1 by have := mem_range.mp hj; omega,pow_succ,mul_assoc]

lemma lost_count (o : V) (n : ℕ) (few : ∀ h v, (close S k h v).card ≤ 2^h) :
    (lost G o S k n).card ≤ cost (fun j => (endpoints G o S k j).card) n * 2 := by
  apply card_biUnion_le.trans
  unfold cost
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro j hj
  refine card_biUnion_le.trans ?_
  rw [mul_assoc,← pow_succ,show n-j+1 = n+1-j by have := mem_range.mp hj; omega]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using (sum_le_sum (s := endpoints G o S k j)
    (f := fun v => (close S k (n+1-j) v).card) (g := fun _ => 2^(n+1-j)) (fun v _ => few _ v))


lemma find_cycle (o : V) (degree : ∀ v, 100 ≤ (G.neighborSet v).ncard)
    (kp : ∀ i, 0 < k i) (few : ∀ h v, (close S k h v).card ≤ 2^h)
    (large : Fintype.card V < 8^m) : Goal G S k m := by
  by_contra no
  let s := fun n => (endpoints G o S k n).card
  have many (n : ℕ) (small : n ≤ m) : 8^n ≤ s n ∧ cost s n ≤ 2*s n := by
    induction n with
    | zero =>
      have init : o ∈ endpoints G o S k 0 := by
        refine mem_filter.mpr ⟨mem_univ _,.nil,by simp,rfl,?_⟩
        intro i
        have sub : foot (Walk.nil (u := o) (G := G)) ∩ S i ⊆ {o} := by
          intro v hv
          simpa [foot] using hv.1
        exact (Set.ncard_mono sub).trans (by rw [Set.ncard_singleton]; exact kp i)
      have pos : 0 < s 0 := card_pos.mpr ⟨o,init⟩
      simp only [cost,pow_zero,Nat.reduceAdd,range_one,sum_singleton,Nat.sub_zero,mul_one]
      omega
    | succ n ih =>
      obtain ⟨low,le⟩ := ih (by omega)
      have count : 99*s n ≤ s (n+1) + (lost G o S k n).card :=
        branch_count o no small degree kp
      have waste : (lost G o S k n).card ≤ cost s n * 2 := lost_count o n few
      rw [cost_succ,pow_succ]
      omega
  exact large.not_ge ((many m le_rfl).1.trans (card_le_univ _))

end Lovasz.Six.Arcs
end

end PartArcFront

/- Lovasz.ArcGeometry -/
section PartArcGeometry

/-! # A sparse cycle in a small graph of large minimum degree -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six.Arcs

open Lovasz.Short Real
variable {V W I : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {x y o : V} {p : G.Walk x o} {n m h : ℕ} {S : I → Set V} {k : I → ℕ}

variable {a d r : ℕ}

lemma close_count (reg : Regular G d) (big : 2 ≤ d) (f : W → V)
    (inj : Function.Injective f) (h : ℕ) (w : W) :
    (close (zone G f) (allowance V d) h w).card ≤ 2^h := by
  let A := close (zone G f) (allowance V d) h w
  have sub : f '' (A : Set W) ⊆ ball G (f w) (span d h) := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨⟨c,r⟩,hw,he,le⟩ := (mem_filter.mp hy).2
    obtain ⟨p,hp⟩ := (show f w ∈ ball G c r from hw)
    obtain ⟨q,hq⟩ := (show f y ∈ ball G c r from he)
    have lp : 0 < log (d:ℝ) := by linarith [two_log big]
    have reach : 2*r ≤ span d h := by
      apply Nat.le_floor
      rw [le_div_iff₀ (by positivity)]
      have l : ⌊10 * (r:ℝ) * log (d:ℝ)⌋₊ + 1 ≤ h := by
        change ⌊10 * (r:ℝ) * log (d:ℝ)⌋₊ + 2 ≤ h at le
        omega
      have lr : 10*(r:ℝ)*log (d:ℝ) ≤ (h:ℝ) :=
        (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast l)
      push_cast
      linarith only [lr,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) lp.le]
    exact ⟨q.append p.reverse,by rw [Walk.length_append,Walk.length_reverse]; omega⟩
  have bound := (Set.ncard_mono sub).trans ((volume reg _ _).trans (span_size big h))
  rw [Set.ncard_image_of_injective _ inj,Set.ncard_coe_finset] at bound
  exact bound

def depth (a : ℕ) := ⌈log (8*(a:ℝ))⌉₊

lemma depth_bound (pos : 0 < a) : 2*a < 8^(depth a) ∧ 2*depth a ≤ maxOrder a := by
  have a1 : 1 ≤ (a:ℝ) := by exact_mod_cast pos
  have low : 1 ≤ log (8*(a:ℝ)) :=
    (log_four a pos).trans (log_le_log (by positivity) (by linarith))
  have lg : (1:ℝ) ≤ log 8 := by simpa using (show 1 ≤ log (8*((1:ℕ):ℝ)) from
    (log_four 1 (by decide)).trans (log_le_log (by norm_num) (by norm_num)))
  have up : log (8*(a:ℝ)) ≤ depth a := Nat.le_ceil _
  have lp : 0 < log (8*(a:ℝ)) := by linarith
  constructor
  · have le : 8*(a:ℝ) ≤ (8:ℝ)^(depth a) := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow]
      exact up.trans (le_mul_of_one_le_right (by positivity) lg)
    have bound : 8*a ≤ 8^depth a := by exact_mod_cast le
    omega
  · have dep : (depth a:ℝ) < log (8*(a:ℝ)) + 1 := Nat.ceil_lt_add_one lp.le
    have lim : 1000 * log (8*(a:ℝ)) ^ 4 ≤ (maxOrder a:ℝ) := Nat.le_ceil _
    have u := le_self_pow₀ low (by decide : (4:ℕ) ≠ 0)
    exact_mod_cast (show 2*(depth a:ℝ) ≤ maxOrder a by linarith)

omit [Fintype V] in
lemma allowance_bound (big : 2 ≤ d) (rp : 1 ≤ r) (c : V) :
    ((2 * (allowance V d (c,r) + 1) : ℕ):ℝ) ≤ 32 * r * log (d:ℝ) := by
  have lp := two_log big
  have prod := mul_le_mul (by exact_mod_cast rp : 1 ≤ (r:ℝ)) lp (by norm_num) (by positivity)
  have nn : 0 ≤ 10*(r:ℝ)*log (d:ℝ) := by linarith
  unfold allowance
  dsimp only
  push_cast
  linarith only [prod,Nat.floor_le nn]

end Lovasz.Six.Arcs
end

end PartArcGeometry

/- Lovasz.SixArcs -/
section PartSixArcs

/-! # Short cycles sparse in every ambient ball, sixth draft, lines 562–592 -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six.Arcs

open Lovasz.Short Real
variable {V W I : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {x y o : V} {p : G.Walk x o} {n m h : ℕ} {S : I → Set V} {k : I → ℕ}

variable {a d t : ℕ} {T : SimpleGraph V}

omit [Fintype V] in
lemma map_bound {Z : Type} [Fintype Z] {J : SimpleGraph Z} {z : Z} {q : J.Walk z z}
    (f : W → V) (g : J →g H) (c : V) (r : ℕ) :
    (foot (q.map g) ∩ f ⁻¹' ball G c r).ncard ≤
      (foot q ∩ zone G (f ∘ g) (c,r)).ncard := by
  have sub : foot (q.map g) ∩ f ⁻¹' ball G c r ⊆ g '' (foot q ∩ zone G (f ∘ g) (c,r)) := by
    rintro y ⟨h,close⟩
    change y ∈ (q.map g).support at h
    rw [Walk.support_map] at h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact ⟨v,⟨hv,close⟩,rfl⟩
  exact (Set.ncard_mono sub).trans Set.ncard_image_le

/-- The subgraph can have a different vertex type. The map f embeds its vertices
into T and the bound counts those whose images are in a closed ball of G. -/
theorem arcs (reg : Regular G d) (big : 2 ≤ d) (data : FrequentData G T d a t)
    (f : H →g T) (inj : Function.Injective f)
    (many : 100 * factor d * Fintype.card W < (H.edgeSet.ncard:ℝ)) :
    ∃ (w : W) (q : H.Walk w w), q.IsCycle ∧ q.length ≤ maxOrder a ∧
      ∀ (c : V) (r : ℕ), 1 ≤ r →
        ((foot q ∩ f ⁻¹' ball G c r).ncard:ℝ) ≤ 32 * r * log (d:ℝ) := by
  obtain ⟨U,sm,dense⟩ := data.piece f inj 100 many
  have dense' : 100 * U.ncard < (H.induce U).edgeSet.ncard := by exact_mod_cast dense
  have ne : Nonempty U := by
    obtain ⟨e,_⟩ := Set.nonempty_of_ncard_ne_zero
      (lt_of_le_of_lt (Nat.zero_le _) dense').ne'
    induction e with
    | h x y => exact ⟨x⟩
  rw [← Set.fintypeCard_eq_ncard] at sm dense'
  obtain ⟨Z,ft,J,nz,sz,⟨emb⟩,deg⟩ := prune (H.induce U) ne dense'.le
  let g : J ↪g H := emb.trans (SimpleGraph.Embedding.induce _)
  have pos := Fintype.card_pos_iff.mpr nz
  obtain ⟨growth,length⟩ := depth_bound (by omega : 0 < a)
  have few := close_count reg big (f ∘ g) (inj.comp g.injective)
  obtain ⟨u⟩ := nz
  obtain ⟨z,q,hq,lq,sq⟩ := find_cycle u deg (fun i => by unfold allowance; omega)
    few ((sz.trans sm).trans_lt growth)
  refine ⟨g z,q.map g.toHom,hq.map g.injective,?_,?_⟩
  · rw [Walk.length_map]
    exact lq.trans length
  intro c r rp
  have le := (map_bound (G := G) (q := q) f g.toHom c r).trans (sq (c,r))
  exact (Nat.cast_le.mpr le).trans (allowance_bound big rp c)

end Lovasz.Six.Arcs
end

end PartSixArcs

/- Lovasz.NineArcs -/
section PartNineArcs

/-! # The sharpened cycle length and ball bound of the ninth draft -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Six.Arcs

open SimpleGraph Lovasz.Short
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {a d t : ℕ} {T : SimpleGraph V}

/-- The earlier good-arc construction gives sparsity even for short cycles.
Here we retain the length estimate before weakening it to the switch bound. -/
theorem ninth (reg : Regular G d) (big : 2 ≤ d) (data : FrequentData G T d a t)
    (f : H →g T) (inj : Function.Injective f)
    (many : 100 * factor d * Fintype.card W < (H.edgeSet.ncard:ℝ)) :
    ∃ (w : W) (q : H.Walk w w), q.IsCycle ∧ q.length ≤ 2*depth a ∧ 2*depth a ≤ maxOrder a ∧
      ∀ (c : V) (r : ℕ), 1 ≤ r →
        ((foot q ∩ f ⁻¹' ball G c r).ncard:ℝ) ≤ 32 * r * log (d:ℝ) := by
  obtain ⟨U,sm,dense⟩ := data.piece f inj 100 many
  have dense' : 100 * U.ncard < (H.induce U).edgeSet.ncard := by exact_mod_cast dense
  have ne : Nonempty U := by
    obtain ⟨e,_⟩ := Set.nonempty_of_ncard_ne_zero
      (lt_of_le_of_lt (Nat.zero_le _) dense').ne'
    induction e with
    | h x y => exact ⟨x⟩
  rw [← Set.fintypeCard_eq_ncard] at sm dense'
  obtain ⟨Z,ft,J,nz,sz,⟨emb⟩,deg⟩ := prune (H.induce U) ne dense'.le
  let g : J ↪g H := emb.trans (SimpleGraph.Embedding.induce _)
  have pos := Fintype.card_pos_iff.mpr nz
  obtain ⟨growth,length⟩ := depth_bound (by omega : 0 < a)
  have few := close_count reg big (f ∘ g) (inj.comp g.injective)
  obtain ⟨u⟩ := nz
  obtain ⟨z,q,hq,lq,sq⟩ := find_cycle u deg (fun i => by unfold allowance; omega)
    few ((sz.trans sm).trans_lt growth)
  refine ⟨g z,q.map g.toHom,hq.map g.injective,?_,length,?_⟩
  · rw [Walk.length_map]
    exact lq
  intro c r rp
  have le := (map_bound (G := G) (q := q) f g.toHom c r).trans (sq (c,r))
  exact (Nat.cast_le.mpr le).trans (allowance_bound big rp c)

end Lovasz.Six.Arcs
end

end PartNineArcs

/- Lovasz.TenHops -/
section PartTenHops

/-! # Decomposing walks at the last shortcut, even when it is used repeatedly -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Shortcuts

open SimpleGraph Lovasz.Six.Arcs
variable {V : Type} {G : SimpleGraph V} {R same : V → V → Prop} {x y a b u v : V}
  {i j m n D : ℕ}

/-- The edges of an unweighted walk, with exact length. -/
inductive Hops (R : V → V → Prop) : V → V → ℕ → Prop
  | nil (x : V) : Hops R x x 0
  | cons {x y z : V} {n : ℕ} : R x y → Hops R y z n → Hops R x z (n+1)

def Pair (a b u v : V) := (u = a ∧ v = b) ∨ (u = b ∧ v = a)
def extend (R : V → V → Prop) (a b x y : V) := R x y ∨ Pair a b x y

lemma Pair.ends (e : Pair a b x y) (f : Pair a b u v) : v = x ∨ Pair a b x v := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Pair]

/-- Repeated occurrences of the last shortcut can be erased. There
is no need to assume that the given walk is simple. -/
theorem Hops.split (p : Hops (extend R a b) x y n) :
    (∃ m ≤ n, Hops R x y m) ∨
    ∃ u v i j, Pair a b u v ∧ i+j+1 ≤ n ∧ Hops R x u i ∧ Hops R v y j := by
  induction p with
  | nil => exact Or.inl ⟨0,le_rfl,.nil _⟩
  | @cons x y z n e _ ih =>
    rcases e with old|added
    · rcases ih with ⟨m,le,q⟩|⟨u,v,i,j,f,le,l,r⟩
      · exact Or.inl ⟨m+1,by omega,.cons old q⟩
      · exact Or.inr ⟨u,v,i+1,j,f,by omega,.cons old l,r⟩
    · rcases ih with ⟨m,le,q⟩|⟨u,v,i,j,f,le,l,r⟩
      · exact Or.inr ⟨x,y,0,m,added,by omega,.nil x,q⟩
      rcases added.ends f with rfl|h
      · exact Or.inl ⟨j,by omega,r⟩
      exact Or.inr ⟨x,v,0,j,h,by omega,.nil x,r⟩

def Close (G : SimpleGraph V) (x y : V) (m : ℕ) := x ∈ Lovasz.Six.Arcs.ball G y m

lemma Close.mono (h : Close G x y m) (le : m ≤ n) : Close G x y n := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp.trans le⟩

lemma Close.flip (h : Close G x y m) : Close G y x m := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by simpa using hp⟩

lemma Hops.distance (p : Hops R x y m)
    (cost : ∀ u v, R u v → Close G u v n) : Close G x y (n*m) := by
  induction p with
  | nil => exact ⟨.nil,by simp⟩
  | @cons x u v k e _ ih =>
    obtain ⟨l,hl⟩ := cost x u e
    obtain ⟨r,hr⟩ := ih
    exact ⟨l.append r,by rw [Walk.length_append,Nat.mul_succ]; omega⟩

end Lovasz.Ten.Shortcuts
end

end PartTenHops

/- Lovasz.PacketShore -/
section PartPacketShore

/-! # The two-step relation is connected on each shore -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts
variable {V : Type} {H Γ : SimpleGraph V} {S : Finset V} {x y : V}

def shore (H : SimpleGraph V) (S : Finset V) :=
  ∀ u v, H.Adj u v → (u ∈ S ↔ v ∉ S)

def two (H : SimpleGraph V) (x y : V) := ∃ a, H.Adj x a ∧ H.Adj a y

lemma two_symm (H : SimpleGraph V) (x y : V) (e : two H x y) : two H y x := by
  obtain ⟨a,l,r⟩ := e
  exact ⟨a,r.symm,l.symm⟩

lemma walk_closed (p : V → Prop) (go : ∀ a b, H.Adj a b → p a → p b)
    (w : H.Walk x y) (h : p x) : p y := by
  induction w with
  | nil => exact h
  | cons e _ ih => exact ih (go _ _ e h)

lemma shore_linked (h : H.Connected) (s : shore H S) : Linked (two H) S := by
  intro x hx y hy p px go
  let q := fun u => (u ∈ S ∧ p u) ∨ (u ∉ S ∧ ∃ a ∈ S, p a ∧ H.Adj a u)
  have closed (u v) (e : H.Adj u v) (hu : q u) : q v := by
    rcases hu with ⟨m,b⟩|⟨m,a,ha,b,k⟩
    · exact .inr ⟨(s _ _ e).mp m,u,m,b,e⟩
    have hv := (s _ _ e.symm).mpr m
    exact .inl ⟨hv,go a ha v hv b ⟨u,k,e⟩⟩
  obtain ⟨w⟩ := h x y
  rcases walk_closed q closed w (.inl ⟨hx,px⟩) with a|a
  · exact a.2
  exact False.elim (a.1 hy)

lemma two_near (sub : H ≤ Γ) (a b : V) (e : a = b ∨ two H a b) :
    Close Γ a b 2 := by
  rcases e with rfl|⟨u,l,r⟩
  · exact ⟨.nil,by simp⟩
  exact ⟨.cons (sub l) (.cons (sub r) .nil),by simp⟩

end Lovasz.Ten.Layers
end

end PartPacketShore

/- Lovasz.PacketTour -/
section PartPacketTour

/-! # Lists with distinct endpoints tracked, exact costs, and composable gaps -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

variable {V : Type} {r : V → V → Prop} {A B C : Finset V} {x y z u v : V}

variable {L M : List V} {w w' : (V → ℝ) → ℝ}

/-- The weight records the path variation for all labels at once. -/
inductive Tour (r : V → V → Prop) :
    V → List V → V → ((V → ℝ) → ℝ) → Prop
  | single (x : V) : Tour r x [x] x (fun _ => 0)
  | step {x y z : V} {L : List V} {w : (V → ℝ) → ℝ} :
      r x y → Tour r y L z w → Tour r x (x :: L) z (fun f => gap f x y + w f)

lemma Tour.mem (p : Tour r x L y w) : x ∈ L ∧ y ∈ L := by
  induction p with
  | single => simp
  | step _ _ ih => exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ ih.2⟩

lemma Tour.pos (p : Tour r x L y w) (f : V → ℝ) : 0 ≤ w f := by
  induction p with
  | single => exact le_rfl
  | step _ _ ih => exact add_nonneg (gap_nn _ _ _) ih

lemma Tour.join (p : Tour r x L y w) (q : Tour r u M v w') (e : r y u) :
    Tour r x (L ++ M) v (fun f => w f + gap f y u + w' f) := by
  induction p with
  | single => simpa using Tour.step e q
  | step a _ ih => simpa only [List.cons_append,add_assoc] using Tour.step a (ih e)

lemma Tour.flip (s : ∀ a b, r a b → r b a) (p : Tour r x L y w) :
    Tour r y L.reverse x w := by
  induction p with
  | single => exact Tour.single _
  | @step a b c L w e _ ih =>
    have h := ih.join (Tour.single a) (s _ _ e)
    simpa only [add_zero, gap_swap _ b a, add_comm (w _),List.reverse_cons] using h

lemma gap_trans (f : V → ℝ) (x y z : V) :
    gap f x z ≤ gap f x y + gap f y z := abs_sub_le _ _ _

lemma Tour.gap_le (p : Tour r x L y w) (f : V → ℝ) (hu : u ∈ L) :
    gap f x u ≤ w f := by
  induction p with
  | single =>
    simp only [List.mem_singleton] at hu
    simp [gap,hu]
  | @step a b c L w e q ih =>
    rcases List.mem_cons.mp hu with rfl|h
    · simpa [gap] using (Tour.step e q).pos f
    exact (gap_trans f a b u).trans (add_le_add le_rfl (ih h))

theorem Tour.split (p : Tour r x L y w) {k : ℕ} (pos : 0 < k) (lt : k < L.length) :
    ∃ u v w₁ w₂, Tour r x (L.take k) u w₁ ∧ Tour r v (L.drop k) y w₂ ∧
      ∀ f, w₁ f + w₂ f ≤ w f := by
  induction p generalizing k with
  | single => simp only [List.length_singleton] at lt; omega
  | @step a b c L w e q ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        refine ⟨a,b,_,_,.single _,q,fun f => ?_⟩
        simpa using add_le_add_left (gap_nn f a b) (w f)
      | succ k =>
        rw [List.length_cons] at lt
        obtain ⟨u,v,w₁,w₂,l,m,le⟩ := ih (k := k+1) (by omega) (by omega)
        refine ⟨u,v,_,_,.step e l,m,fun f => ?_⟩
        change gap f a b + w₁ f + w₂ f ≤ gap f a b + w f
        rw [add_assoc]
        exact add_le_add le_rfl (le f)

end Lovasz.Ten.Layers
end

end PartPacketTour

/- Lovasz.PacketFuel -/
section PartPacketFuel

/-! # Charging the join to the two directions of a crossing edge -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

variable {V : Type} {r : V → V → Prop} {A B C : Finset V} {x y z u v : V}

def fuel (r : V → V → Prop) (A : Finset V) (f : V → ℝ) :=
  ∑ u ∈ A, ∑ v ∈ A, if r u v then gap f u v else 0

lemma fuel_bridge (r : V → V → Prop) (hx : x ∈ B) (hy : y ∈ C)
    (xy : r x y) (f : V → ℝ) :
    gap f x y ≤ ∑ u ∈ B, ∑ v ∈ C, if r u v then gap f u v else 0 := by
  have nn (u v : V) : 0 ≤ if r u v then gap f u v else 0 := by
    split
    · exact gap_nn _ _ _
    exact le_rfl
  calc
    _ = (if r x y then gap f x y else 0) := by simp [xy]
    _ ≤ ∑ v ∈ C, if r x v then gap f x v else 0 :=
      single_le_sum (f := fun v => if r x v then gap f x v else 0) (fun v _ => nn x v) hy
    _ ≤ _ := single_le_sum (f := fun u => ∑ v ∈ C, if r u v then gap f u v else 0)
      (fun u _ => sum_nonneg fun v _ => nn u v) hx

lemma fuel_join (s : ∀ a b, r a b → r b a)
    (dis : Disjoint B C) (hx : x ∈ B) (hy : y ∈ C) (xy : r x y) (f : V → ℝ) :
    fuel r B f + fuel r C f + 2*gap f x y ≤ fuel r (B ∪ C) f := by
  have a := fuel_bridge r hx hy xy f
  have b := fuel_bridge r hy hx (s _ _ xy) f
  rw [gap_swap f y x] at b
  simp only [fuel,sum_union dis,sum_add_distrib]
  linarith only [a,b]

/-- At most three steps. Using equality at an outer step permits
either or both of the two parts to be singletons. -/
def jump (r : V → V → Prop) (u v : V) : Prop :=
  ∃ x y, (u = x ∨ r u x) ∧ r x y ∧ (v = y ∨ r v y)

lemma jump_symm (s : ∀ a b, r a b → r b a) (u v : V) (e : jump r u v) :
    jump r v u := by
  obtain ⟨x,y,a,b,c⟩ := e
  exact ⟨y,x,c,s _ _ b,a⟩

end Lovasz.Ten.Layers
end

end PartPacketFuel

/- Lovasz.PacketSpan -/
section PartPacketSpan

/-! # Bounding the distances and oscillations within one piece of the order -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts
variable {V : Type} {H Γ : SimpleGraph V} {S : Finset V} {x y : V}

variable {L : List V} {w : (V → ℝ) → ℝ} {m n k : ℕ}

lemma joined_close {z : V} (l : Close Γ x y m) (r : Close Γ y z n) :
    Close Γ x z (m+n) := by
  obtain ⟨p,a⟩ := l
  obtain ⟨q,b⟩ := r
  exact ⟨p.append q,by rw [Walk.length_append]; omega⟩

lemma jump_near (sub : H ≤ Γ) (e : jump (two H) x y) : Close Γ x y 6 := by
  obtain ⟨a,b,l,c,r⟩ := e
  exact joined_close (joined_close (two_near sub _ _ l)
    (two_near sub _ _ (Or.inr c))) (two_near sub _ _ r).flip

lemma Tour.close (p : Tour (jump (two H)) x L y w) (sub : H ≤ Γ) (a : V)
    (ha : a ∈ L) : Close Γ x a (6*L.length) := by
  induction p with
  | single =>
    rw [List.mem_singleton] at ha
    subst a
    exact ⟨.nil,by simp⟩
  | step e _ ih =>
    rcases List.mem_cons.mp ha with eq|mem
    · subst a
      exact ⟨.nil,by simp⟩
    exact (joined_close (jump_near sub e) (ih mem)).mono (by rw [List.length_cons]; omega)

lemma Tour.diameter (p : Tour (jump (two H)) x L y w) (sub : H ≤ Γ)
    (len : L.length ≤ 2*k) (a b : V) (ha : a ∈ L.toFinset) (hb : b ∈ L.toFinset) :
    Close Γ a b (24*k) := by
  rw [List.mem_toFinset] at ha hb
  exact (joined_close (p.close sub _ ha).flip (p.close sub _ hb)).mono (by omega)

lemma Tour.charge {r : V → V → Prop} (p : Tour r x L y w)
    (len : L.length ≤ 2*k) (f : V → ℝ) (z : V → V)
    (internal : ∀ a ∈ L.toFinset, z a ∈ L.toFinset) :
    ∑ a ∈ L.toFinset, gap f a (z a) ≤ 4*(k:ℝ)*w f := by
  have h : (L.toFinset.card:ℝ) ≤ 2*k := by
    exact_mod_cast (List.toFinset_card_le (l := L)).trans len
  calc
    _ ≤ ∑ _a ∈ L.toFinset, 2*w f := by
      refine sum_le_sum fun a ha => ?_
      have b := p.gap_le f (List.mem_toFinset.mp (internal a ha))
      have c := p.gap_le f (List.mem_toFinset.mp ha)
      rw [gap_swap f x a] at c
      linarith only [gap_trans f a x (z a),b,c]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right h (p.pos f)]

end Lovasz.Ten.Layers
end

end PartPacketSpan

/- Lovasz.PacketTiles -/
section PartPacketTiles

/-! # A partition into full blocks and one marked last block -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts
variable {V : Type} {H Γ : SimpleGraph V} {S : Finset V} {x y : V}
variable {P : Finset (Finset V)} {T A B C : Finset V} {k : ℕ}

/-- The last block absorbs the remainder and is also marked when full. -/
structure Tiles (Γ : SimpleGraph V) (A : Finset V) (k : ℕ)
    (P : Finset (Finset V)) (T : Finset V) : Prop where
  last : T ∈ P
  cover : ∀ x, x ∈ A ↔ ∃ B ∈ P, x ∈ B
  unique : ∀ B ∈ P, ∀ C ∈ P, ∀ x ∈ B, x ∈ C → B = C
  size : ∀ B ∈ P, k ≤ B.card ∧ B.card < 2*k
  full : ∀ B ∈ P, B ≠ T → B.card = k
  near : ∀ B ∈ P, ∀ x y, x ∈ B → y ∈ B → Close Γ x y (24*k)

lemma Tiles.sub (p : Tiles Γ A k P T) (b : B ∈ P) : B ⊆ A :=
  fun _ h => (p.cover _).mpr ⟨B,b,h⟩

lemma Tiles.add (p : Tiles Γ A k P T) (d : Disjoint B A) (size : B.card = k)
    (kp : 0 < k) (near : ∀ x y, x ∈ B → y ∈ B → Close Γ x y (24*k)) :
    Tiles Γ (B ∪ A) k (insert B P) T := by
  refine ⟨mem_insert_of_mem p.last,?_,?_,?_,?_,?_⟩
  · intro x
    simp only [mem_union,p.cover,mem_insert]
    constructor
    · rintro (h|⟨C,c,h⟩)
      · exact ⟨B,Or.inl rfl,h⟩
      exact ⟨C,Or.inr c,h⟩
    rintro ⟨C,rfl|c,h⟩
    · exact Or.inl h
    exact Or.inr ⟨C,c,h⟩
  · intro L l M m x xl xm
    rcases mem_insert.mp l with rfl|a <;> rcases mem_insert.mp m with rfl|b
    · rfl
    · exact False.elim (disjoint_left.mp d xl (p.sub b xm))
    · exact False.elim (disjoint_left.mp d xm (p.sub a xl))
    exact p.unique _ a _ b _ xl xm
  · intro L l
    rcases mem_insert.mp l with rfl|a
    · omega
    exact p.size _ a
  · intro L l ne
    rcases mem_insert.mp l with rfl|a
    · exact size
    exact p.full _ a ne
  intro L l
  rcases mem_insert.mp l with rfl|a
  · exact near
  exact p.near _ a

lemma Tiles.single (Γ : SimpleGraph V) (size : k ≤ A.card ∧ A.card < 2*k)
    (near : ∀ x y, x ∈ A → y ∈ A → Close Γ x y (24*k)) :
    Tiles Γ A k {A} A := by
  refine ⟨by simp,by simp,?_,?_,?_,?_⟩ <;> simp [size]
  exact near

def Within (P : Finset (Finset V)) (z : V → V) :=
  ∀ B ∈ P, ∀ x ∈ B, z x ∈ B

lemma Tiles.card (p : Tiles Γ A k P T) (x : V) (h : x ∈ A) :
    ∃ B ∈ P, x ∈ B ∧ k ≤ B.card ∧ B.card < 2*k := by
  obtain ⟨B,b,m⟩ := (p.cover x).mp h
  exact ⟨B,b,m,p.size _ b⟩

end Lovasz.Ten.Layers
end

end PartPacketTiles

/- Lovasz.PacketDivide -/
section PartPacketDivide

/-! # Cutting the order into blocks while controlling every internal anchor map -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Ten.Shortcuts
variable {V : Type} {H Γ : SimpleGraph V} {S : Finset V} {x y : V}
variable {P : Finset (Finset V)} {T A B C : Finset V} {k : ℕ}

/-- Each complete block has k vertices. The final block has between k
and 2k−1, and all possible choices of anchors obey the same cut bound. -/
theorem Tour.divide {x y : V} {L : List V} {w : (V → ℝ) → ℝ}
    (p : Tour (jump (two H)) x L y w)
    (sub : H ≤ Γ) (nd : L.Nodup) (kp : 0 < k) (size : k ≤ L.length) :
    ∃ P T, Tiles Γ L.toFinset k P T ∧ ∀ f z, Within P z →
      ∑ a ∈ L.toFinset, gap f a (z a) ≤ 4*(k:ℝ)*w f := by
  by_cases short : L.length < 2*k
  · have sz : k ≤ L.toFinset.card ∧ L.toFinset.card < 2*k := by
      rw [List.toFinset_card_of_nodup nd]
      exact ⟨size,short⟩
    refine ⟨_,_,Tiles.single Γ sz (p.diameter sub short.le),fun f z hz =>
      p.charge short.le f z (hz _ (mem_singleton_self _))⟩
  obtain ⟨u,v,w₁,w₂,a,b,le⟩ := p.split kp (by omega)
  have lens : (L.take k).length = k := by simp [min_eq_left size]
  have len : k ≤ (L.drop k).length := by rw [List.length_drop]; omega
  have n : (L.take k ++ L.drop k).Nodup := by rwa [List.take_append_drop]
  rw [List.nodup_append'] at n
  have dis : Disjoint (L.take k).toFinset (L.drop k).toFinset :=
    disjoint_left.mpr fun _ h l => n.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp l)
  have eq : L.toFinset = (L.take k).toFinset ∪ (L.drop k).toFinset := by
    rw [← List.toFinset_append,List.take_append_drop]
  obtain ⟨P,T,t,cost⟩ := b.divide sub n.2.1 kp len
  rw [eq]
  refine ⟨_,_,t.add dis ((List.toFinset_card_of_nodup n.1).trans lens) kp
    (a.diameter sub (by omega)),fun f z hz => ?_⟩
  rw [sum_union dis]
  have r := a.charge (k := k) (by omega) f z (hz _ (mem_insert_self _ _))
  have m := cost f z (fun C hc => hz C (mem_insert_of_mem hc))
  refine (add_le_add r m).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (le f) (by positivity)
termination_by L.length
decreasing_by rw [List.length_drop]; omega

end Lovasz.Ten.Layers
end

end PartPacketDivide

/- Lovasz.PacketOrdering -/
section PartPacketOrdering

/-! # A bounded-gap ordering, paying its variation from the ambient edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

variable {V : Type} {r : V → V → Prop} {A B C : Finset V} {x y z u v : V}

/-- A traversal rooted at any specified vertex, with the root at one end
and one of its neighbors (or itself) at the other end. Its closing step
is included in the cost. -/
theorem ordering (s : ∀ a b, r a b → r b a) (h : Linked r A) (hx : x ∈ A) :
    ∃ (y : V) (L : List V) (w : (V → ℝ) → ℝ),
      Tour (jump r) x L y w ∧ (y = x ∨ r y x) ∧ L.Nodup ∧ L.toFinset = A ∧
      ∀ f, w f + gap f y x ≤ fuel r A f := by
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    by_cases one : A.card ≤ 1
    · have eq : A = {x} := by
        ext v
        rw [mem_singleton]
        exact ⟨fun b => card_le_one.mp one v b x hx,fun e => e.symm ▸ hx⟩
      refine ⟨x,[x],_,.single _,Or.inl rfl,by simp,by simp [eq],?_⟩
      intro f
      simp [fuel,eq,gap]
    obtain ⟨y,hy,ne,e⟩ := has_neighbor h hx (by omega)
    obtain ⟨B,C,eq,d,b,c,l,m⟩ := split_linked s h hx hy ne
    have bl : B ⊂ A := by
      rw [← eq]
      exact ⟨subset_union_left,fun sub => disjoint_left.mp d (sub (mem_union_right _ c)) c⟩
    have cl : C ⊂ A := by
      rw [← eq]
      exact ⟨subset_union_right,fun sub => disjoint_left.mp d b (sub (mem_union_left _ b))⟩
    obtain ⟨u,L,w,p,ux,nl,el,cost⟩ := ih B bl l b
    obtain ⟨v,M,w',q,vy,nm,em,cost'⟩ := ih C cl m c
    have t := p.join (q.flip (jump_symm s)) ⟨x,y,ux,e,vy⟩
    refine ⟨y,L ++ M.reverse,_,t,Or.inr (s _ _ e),?_,?_,?_⟩
    · rw [List.nodup_append']
      refine ⟨nl,by simpa using nm,?_⟩
      intro a ha hb
      have al : a ∈ B := by simpa only [← el,List.mem_toFinset] using ha
      have ar : a ∈ C := by simpa only [← em,List.mem_toFinset,List.mem_reverse] using hb
      exact disjoint_left.mp d al ar
    · simp [el,em,eq]
    intro f
    have j := fuel_join s d b c e f
    rw [eq] at j
    linarith only [cost f,cost' f,j,gap_trans f u x v,gap_trans f x y v,
      gap_swap f y x,gap_swap f y v]

end Lovasz.Ten.Layers
end

end PartPacketOrdering

/- Lovasz.PacketMajority -/
section PartPacketMajority

/-! # Majority labels on the full graph and the cost of restoring prescribed labels -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

structure Rows (R : Weight V) (S : Finset V) (t : ℝ) : Prop where
  tp : 0 < t
  ts : t ≤ 1
  lower : ∀ x, t/2 ≤ R.mass x S
  upper : ∀ x, R.mass x S ≤ 2*t

def vote (R : Weight V) (S : Finset V) (f : V → ℝ) (x : V) (u : ℝ) :=
  ∑ y ∈ S, if f y = u then R.w x y else 0

def majority (R : Weight V) (S : Finset V) (f : V → ℝ) (x : V) : ℝ :=
  if vote R S f x 1 ≤ vote R S f x 0 then 0 else 1

def restore (S : Finset V) (f b : V → ℝ) (x : V) := if x ∈ S then f x else b x

lemma majority_binary (R : Weight V) (S : Finset V) (f : V → ℝ) :
    Binary (majority R S f) := by
  intro x
  unfold majority
  split <;> simp

omit [Fintype V] in
lemma restore_binary (hf : Binary f) (hb : Binary b) (S : Finset V) :
    Binary (restore S f b) := by
  intro x
  unfold restore
  split
  · exact hf x
  · exact hb x

omit [Fintype V] in
lemma restore_on (f b : V → ℝ) {x : V} (hx : x ∈ S) : restore S f b x = f x :=
  ite_eq_left hx

lemma majority_weight (row : Rows R S t) (hf : Binary f) (x : V) :
    t/4 ≤ vote R S f x (majority R S f x) := by
  have h : vote R S f x 0 + vote R S f x 1 = R.mass x S := by
    unfold vote Weight.mass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => by rcases hf y with e|e <;> norm_num [e]
  unfold majority
  split <;> linarith [row.lower x]

lemma keep_votes (R : Weight V) (S : Finset V) (f b : V → ℝ) (x : V) (u : ℝ) :
    vote R S (restore S f b) x u = vote R S f x u :=
  sum_congr rfl fun y hy => by rw [restore_on f b hy]

lemma restoration
    (good : ∀ x, t/4 ≤ vote R S f x (b x)) :
    t * Weight.gap (restore S f b) b ≤ 4 * cut R (both S) f := by
  have eq : Weight.gap (restore S f b) b = ∑ x ∈ S, |f x-b x| := by
    rw [← sum_sel S]
    unfold Weight.gap
    exact sum_congr rfl fun x _ => by by_cases hx : x ∈ S <;> simp [sel,restore,hx]
  rw [eq,inside,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h : vote R S f x (b x) * |f x-b x| ≤ ∑ y ∈ S, R.w x y * gap f x y := by
    unfold vote
    rw [sum_mul]
    refine sum_le_sum fun y _ => ?_
    split
    · next same => simp [gap,same]
    rw [zero_mul]
    exact mul_nonneg (R.nn x y) (gap_nn _ _ _)
  linarith only [(mul_le_mul_of_nonneg_right (good x) (abs_nonneg (f x-b x))).trans h]

lemma cut_same (R : Weight V) (eq : ∀ x ∈ S, f x = g x) :
    cut R (both S) f = cut R (both S) g := by
  rw [inside,inside]
  exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [gap,gap,eq x hx,eq y hy]

def premium (S : Finset V) (t : ℝ) (x y : V) :=
  t^2 + t*sel S x + t*sel S y

omit [Fintype V] in
lemma premium_symm (S : Finset V) (t : ℝ) (x y : V) :
    premium S t x y = premium S t y x := by unfold premium; ring

omit [Fintype V] in
lemma premium_nn (S : Finset V) (tn : 0 ≤ t) (x y : V) :
    0 ≤ premium S t x y :=
  add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg tn (sel_nn _ _))) (mul_nonneg tn (sel_nn _ _))

omit [Fintype V] in
lemma premium_cap (S : Finset V) (tn : 0 ≤ t) (ts : t ≤ 1) (x y : V) :
    premium S t x y ≤ 3*t := by
  unfold premium
  linarith only [mul_le_mul_of_nonneg_left ts tn,mul_le_mul_of_nonneg_left (sel_le S x) tn,
    mul_le_mul_of_nonneg_left (sel_le S y) tn]

lemma edge_errors (R : Weight V) (f g : V → ℝ) :
    (∑ x, ∑ y, R.w x y * (|f x-g x| + |f y-g y|)) = 2 * Weight.gap f g := by
  simp only [mul_add,sum_add_distrib]
  have h : (∑ x, ∑ y, R.w x y * |f x-g x|) = Weight.gap f g := by
    simp only [← sum_mul,R.stochastic,one_mul,Weight.gap]
  rw [h,two_mul]
  exact congrArg (Weight.gap f g + ·) (R.avg_total (fun y => |f y-g y|))

lemma premium_change (row : Rows R S t) (f g : V → ℝ) :
    cut R (premium S t) f ≤ cut R (premium S t) g + 6*t*Weight.gap f g := by
  have tn := row.tp.le
  rw [show 6*t*Weight.gap f g = 3*t*(2*Weight.gap f g) by ring,← edge_errors R]
  unfold cut toll
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have change : gap f x y ≤ gap g x y + (|f x-g x| + |f y-g y|) := by
    unfold gap
    linarith only [abs_sub_le (f x) (g x) (f y),abs_sub_le (g x) (g y) (f y),
      abs_sub_comm (g y) (f y)]
  have bound := mul_le_mul_of_nonneg_left change
    (mul_nonneg (R.nn x y) (premium_nn S tn x y))
  have extra := mul_le_mul_of_nonneg_right (premium_cap S tn row.ts x y)
    (mul_nonneg (R.nn x y) (add_nonneg (abs_nonneg (f x-g x)) (abs_nonneg (f y-g y))))
  linarith only [bound,extra]

def penalty (R : Weight V) (S : Finset V) (f : V → ℝ) :=
  ∑ x ∈ S, |f x - R.avg f x|

theorem premium_identity (R : Weight V) (S : Finset V) (t : ℝ) (hf : Binary f) :
    cut R (premium S t) f = 2*(t^2 * R.energy f + t*penalty R S f) := by
  let h := fun (x _ : V) => sel S x
  have a : toll R h (gap f) = penalty R S f := by
    unfold toll penalty
    rw [← sum_sel S]
    refine sum_congr rfl fun x _ => ?_
    rw [← local_gap R hf,Finset.mul_sum]
    exact sum_congr rfl fun y _ => by unfold h; ring
  have b : toll R (fun x y => h y x) (gap f) = penalty R S f := by
    rw [toll_swap]
    have eq : (fun x y => gap f y x) = gap f := funext fun x => funext fun y => gap_swap _ y x
    rwa [eq]
  have c : toll R (fun _ _ => t^2) (gap f) = t^2*(2 * R.energy f) := by
    rw [← all_gap R hf]
    simp only [toll,Finset.mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  change toll R (fun x y => t^2 + t*h x y + t*h y x) (gap f) = _
  rw [toll_plus,toll_plus,toll_left R h,toll_left R (fun x y => h y x),a,b,c]
  ring

/-- The two end positions in a three-step test can use different
admissible sets, but the same rule with the middle edge reversed. -/
def spread (A : V → V → V → ℝ) (f : V → ℝ) (x y : V) :=
  ∑ a, ∑ b, A x y a * A y x b * gap f a b

def free (R : Weight V) (x _y a : V) := R.w x a

def thin (R : Weight V) (S : Finset V) {C : Type} (c : V → C) (x y a : V) :=
  if a ∈ S ∧ c a ≠ c x ∧ c a ≠ c y then R.w x a else 0

def slice (R : Weight V) (S : Finset V) (x a : V) :=
  if a ∈ S then R.w x a else 0

lemma spread_nn {A : V → V → V → ℝ} (nn : ∀ x y a, 0 ≤ A x y a) (f : V → ℝ) (x y : V) :
    0 ≤ spread A f x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (nn _ _ _) (nn _ _ _)) (gap_nn _ _ _)

lemma spread_swap (A : V → V → V → ℝ) (f : V → ℝ) (x y : V) :
    spread A f x y = spread A f y x := by
  unfold spread
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by
    rw [gap_swap f a b,mul_comm (A x y a)]

lemma agree_mass {A : V → V → V → ℝ} (nn : ∀ x y a, 0 ≤ A x y a)
    (f b : V → ℝ) (x y : V) :
    (∑ a, if f a = b x then A x y a else 0) *
      (∑ a, if f a = b y then A y x a else 0) * gap b x y ≤ spread A f x y := by
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum,sum_mul]
  refine sum_le_sum fun d _ => ?_
  have n := mul_nonneg (mul_nonneg (nn x y a) (nn y x d)) (gap_nn f a d)
  by_cases e : f a = b x
  · by_cases l : f d = b y
    · simp [e,l,gap]
    simp [l,n]
  simp [e,n]

variable {C : Type} {c : V → C}

def Colors (R : Weight V) (c : V → C) (t : ℝ) :=
  ∀ x z, (∑ a, if c a = z then R.w x a else 0) ≤ t/16

lemma thin_nn (R : Weight V) (S : Finset V) (c : V → C) (x y a : V) :
    0 ≤ thin R S c x y a := by
  unfold thin
  split
  · exact R.nn _ _
  exact le_rfl

lemma thin_vote (col : Colors R c t) {x : V}
    (good : t/4 ≤ vote R S f x (b x)) (y : V) :
    t/8 ≤ ∑ a, if f a = b x then thin R S c x y a else 0 := by
  have le : vote R S f x (b x) ≤
      (∑ a, if f a = b x then thin R S c x y a else 0) +
      (∑ a, if c a = c x then R.w x a else 0) +
      (∑ a, if c a = c y then R.w x a else 0) := by
    unfold vote
    rw [← sum_sel S,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have nn := R.nn x a
    by_cases e : c a = c x
    · simp only [thin,sel]
      split_ifs <;> linarith
    by_cases h : c a = c y
    · simp only [thin,sel]
      split_ifs <;> linarith
    by_cases m : a ∈ S <;> simp [e,h,m,thin,sel]
  linarith only [le,good,col x (c x),col x (c y)]

lemma thin_lower (tp : 0 < t) (col : Colors R c t)
    (good : ∀ x, t/4 ≤ vote R S f x (b x)) (x y : V) :
    (t^2/64) * gap b x y ≤ spread (thin R S c) f x y := by
  have l := mul_le_mul (thin_vote col (good x) y) (thin_vote col (good y) x)
    (by positivity) ((show 0 ≤ t/8 by positivity).trans (thin_vote col (good x) y))
  rw [show t^2/64 = t/8*(t/8) by ring]
  exact (mul_le_mul_of_nonneg_right l (gap_nn _ _ _)).trans
    (agree_mass (thin_nn R S c) f b x y)

end Lovasz.Ten.Layers
end

end PartPacketMajority

/- Lovasz.PacketWalk -/
section PartPacketWalk

/-! # Bounding three-step walks by charging each possible crossing -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

def localGap (R : Weight V) (S : Finset V) (f : V → ℝ) (x : V) :=
  ∑ a ∈ S, R.w x a * gap f x a

lemma localGap_nn (R : Weight V) (S : Finset V) (f : V → ℝ) (x : V) :
    0 ≤ localGap R S f x :=
  sum_nonneg fun a _ => mul_nonneg (R.nn x a) (gap_nn _ _ _)

lemma spread_slice (R : Weight V) (S : Finset V) (f : V → ℝ) (x y : V) :
    spread (fun u _ => slice R S u) f x y =
      ∑ a ∈ S, ∑ b ∈ S, R.w x a*R.w y b*gap f a b := by
  unfold spread
  rw [← sum_sel S]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sel S,Finset.mul_sum]
  exact sum_congr rfl fun b _ => by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [slice,sel,ha,hb]

lemma spread_mono {A : V → V → V → ℝ} (nn : ∀ x y a, 0 ≤ A x y a)
    (le : ∀ x y a, A x y a ≤ slice R S x a) (f : V → ℝ) (x y : V) :
    spread A f x y ≤ spread (fun u _ => slice R S u) f x y :=
  sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
    (mul_le_mul (le x y a) (le y x b) (nn _ _ _) ((nn _ _ _).trans (le x y a))) (gap_nn _ _ _)

omit [Fintype V] in
lemma three_gap (f : V → ℝ) (x y a b : V) :
    gap f a b ≤ gap f x a + gap f x y + gap f y b := by
  unfold gap
  linarith only [abs_sub_le (f a) (f x) (f b),abs_sub_le (f x) (f y) (f b),
    abs_sub_comm (f a) (f x)]

lemma spread_bound (R : Weight V) (S : Finset V) (f : V → ℝ) (x y : V) :
    spread (fun u _ => slice R S u) f x y ≤
      R.mass y S * localGap R S f x + (R.mass x S * R.mass y S) * gap f x y +
        R.mass x S * localGap R S f y := by
  rw [spread_slice]
  have e : (R.mass x S * R.mass y S)*gap f x y =
      ∑ a ∈ S, ∑ b ∈ S, R.w x a*R.w y b*gap f x y := by
    simp only [Weight.mass,sum_mul,Finset.mul_sum]
    rw [sum_comm]
  have l : R.mass y S * localGap R S f x =
      ∑ a ∈ S, ∑ b ∈ S, R.w x a * R.w y b * gap f x a := by
    unfold localGap
    rw [Finset.mul_sum]
    exact sum_congr rfl fun a _ => by rw [← sum_mul,← Finset.mul_sum,Weight.mass]; ring
  have r : R.mass x S * localGap R S f y =
      ∑ a ∈ S, ∑ b ∈ S, R.w x a * R.w y b * gap f y b := by
    simp only [Weight.mass,localGap,sum_mul,Finset.mul_sum,mul_assoc]
    rw [sum_comm]
  rw [e,l,r,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (three_gap f x y a b) (mul_nonneg (R.nn _ _) (R.nn _ _))

lemma spread_unit {M : ℝ} (cap : ∀ x, R.mass x S ≤ M)
    (f : V → ℝ) (x y : V) :
    spread (fun u _ => slice R S u) f x y ≤
      M * localGap R S f x + M^2 * gap f x y + M * localGap R S f y := by
  have nn (v) : 0 ≤ R.mass v S := sum_nonneg fun a _ => R.nn v a
  refine (spread_bound R S f x y).trans ?_
  rw [sq M]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (cap y) (localGap_nn _ _ _ _))
    (mul_le_mul_of_nonneg_right (mul_le_mul (cap x) (cap y) (nn y) ((nn x).trans (cap x)))
      (gap_nn _ _ _))) (mul_le_mul_of_nonneg_right (cap x) (localGap_nn _ _ _ _))

lemma toll_both (R : Weight V) (S : Finset V) (z : V → V → ℝ) :
    toll R (both S) z = ∑ x ∈ S, ∑ y ∈ S, R.w x y * z x y := by
  unfold toll
  rw [← sum_sel S]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sel S,Finset.mul_sum]
  exact sum_congr rfl fun y _ => by unfold both; ring

lemma charge_end {M : ℝ} (cap : ∀ x, R.mass x S ≤ M)
    (mn : 0 ≤ M) (f : V → ℝ) :
    toll R (both S) (fun x _ => M * localGap R S f x) ≤ M^2 * cut R (both S) f := by
  rw [toll_both,inside,Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  change R.mass x S * (M * localGap R S f x) ≤ M^2 * localGap R S f x
  rw [← mul_assoc,sq M]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cap x) mn)
    (localGap_nn _ _ _ _)

lemma charge_other {M : ℝ} (cap : ∀ x, R.mass x S ≤ M)
    (mn : 0 ≤ M) (f : V → ℝ) :
    toll R (both S) (fun _ y => M * localGap R S f y) ≤ M^2 * cut R (both S) f := by
  rw [toll_swap]
  have eq : (fun x y => both S y x) = both S := funext fun x => funext fun y => mul_comm _ _
  rw [eq]
  exact charge_end cap mn f

/-- Crossing in one of the three steps, with the two remaining
coordinates each incurring one factor of the row bound. -/
theorem inside_walk {M : ℝ} {A : V → V → V → ℝ} (cap : ∀ x, R.mass x S ≤ M)
    (mn : 0 ≤ M) (nn : ∀ x y a, 0 ≤ A x y a)
    (le : ∀ x y a, A x y a ≤ slice R S x a) (f : V → ℝ) :
    toll R (both S) (spread A f) ≤ 3*M^2 * cut R (both S) f := by
  have h := toll_mono R (both_nn S) (fun x y =>
    (spread_mono nn le f x y).trans (spread_unit cap f x y))
  have eq (g h : V → V → ℝ) : toll R (both S) (fun x y => g x y+h x y) =
      toll R (both S) g + toll R (both S) h := by
    simp only [toll,mul_add,sum_add_distrib]
  rw [eq,eq,toll_right R (both S) (gap f)] at h
  unfold cut at *
  linarith only [h,show toll R (both S) (fun x _ => M * localGap R S f x) ≤
    M^2 * toll R (both S) (gap f) from charge_end cap mn f,
    show toll R (both S) (fun _ y => M * localGap R S f y) ≤
    M^2 * toll R (both S) (gap f) from charge_other cap mn f]

lemma free_cost (R : Weight V) (hf : Binary f) :
    toll R (fun _ _ => 1) (spread (free R) f) ≤ 6*R.energy f := by
  have h := inside_walk (S := univ) (M := 1) (A := free R) (R := R)
    (fun x => (R.stochastic x).le) (by norm_num)
    (fun x _ a => R.nn x a)
    (fun x y a => by simp [free,slice]) f
  rw [inside,all_gap R hf] at h
  have eq : both (univ : Finset V) = fun _ _ => 1 := by funext x y; simp [both,sel]
  rw [eq] at h
  linarith only [h]

lemma thin_cost {C : Type} (row : Rows R S t) (c : V → C) (f : V → ℝ) :
    toll R (both S) (spread (thin R S c) f) ≤ 12*t^2 * cut R (both S) f := by
  have h (x y a) : thin R S c x y a ≤ slice R S x a := by
    unfold thin slice
    by_cases m : a ∈ S
    · rw [ite_eq_left m]
      split
      · exact le_rfl
      exact R.nn _ _
    simp [m]
  have b := inside_walk row.upper (by linarith [row.tp]) (thin_nn R S c) h f
  linarith only [b]

lemma spread_free (R : Weight V) (f : V → ℝ) (x y : V) :
    gap (R.avg f) x y ≤ spread (free R) f x y := by
  have eq : R.avg f x - R.avg f y = ∑ a, ∑ b, R.w x a * R.w y b * (f a - f b) := by
    simp only [mul_sub,sum_sub_distrib]
    congr 1
    · simp only [← sum_mul,← Finset.mul_sum,R.stochastic,mul_one,Weight.avg]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => by rw [← sum_mul,← sum_mul,R.stochastic,one_mul]
  unfold gap
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
  simp only [free,gap,abs_mul,abs_of_nonneg (R.nn x a),abs_of_nonneg (R.nn y b),le_refl]

end Lovasz.Ten.Layers
end

end PartPacketWalk

/- Lovasz.PacketCompare -/
section PartPacketCompare

/-! # Two sublist tests suffice for the weighted cost of a majority cut -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

/-- The expectations of the two single indicators and the joint one.
The pair bounds are needed only on the support of the ambient graph. -/
structure Means (R : Weight V) (t : ℝ) where
  one : V → ℝ
  pair : V → V → ℝ
  one_nn : ∀ x, 0 ≤ one x
  one_le : ∀ x, one x ≤ 2*t
  pair_nn : ∀ x y, 0 ≤ pair x y
  lower : ∀ x y, 0 < R.w x y → t^2/4 ≤ pair x y
  upper : ∀ x y, 0 < R.w x y → pair x y ≤ 4*t^2

/-- An absolute walk test on the two end positions. -/
def Controlled (R : Weight V) (a e : V → V → ℝ) (A : V → V → V → ℝ) (ε : ℝ) :=
  ∀ f, Binary f →
    |toll R (fun x y => a x y-e x y) (spread A f)| ≤ ε*R.energy f

structure Tests (R : Weight V) (S : Finset V) {C : Type} (c : V → C)
    (t ε : ℝ) (P : Means R t) : Prop where
  full : Controlled R (both S) P.pair (free R) ε
  joint : Controlled R (both S) P.pair (thin R S c) ε
  single : Controlled R (fun x _ => sel S x) (fun x _ => P.one x) (thin R S c) ε

variable {P : Means R t} {C : Type} {c : V → C}

lemma Controlled.bound {a e : V → V → ℝ} {A : V → V → V → ℝ}
    (h : Controlled R a e A ε) (hf : Binary f) :
    |toll R a (spread A f) - toll R e (spread A f)| ≤ ε*R.energy f := by
  rw [← toll_minus]
  exact h f hf

/-- Reversing a three-step walk gives the second single test for free. -/
lemma Tests.second (T : Tests R S c t ε P) :
    Controlled R (fun _ y => sel S y) (fun _ y => P.one y) (thin R S c) ε := by
  intro f hf
  rw [toll_swap]
  have eq : (fun x y => spread (thin R S c) f y x) = spread (thin R S c) f :=
    funext fun x => funext fun y => spread_swap _ _ _ _
  rw [eq]
  exact T.single f hf

lemma premium_toll (R : Weight V) (S : Finset V) (t : ℝ) (z : V → V → ℝ) :
    toll R (premium S t) z =
      toll R (fun _ _ => t^2) z + t*toll R (fun x _ => sel S x) z +
        t*toll R (fun _ y => sel S y) z := by
  unfold premium
  rw [toll_plus,toll_plus,toll_left R (fun x _ => sel S x),toll_left R (fun _ y => sel S y)]

lemma basic_toll (R : Weight V) (p : V → ℝ) (t : ℝ) (z : V → V → ℝ) :
    toll R (fun x y => t^2+t*p x+t*p y) z =
      toll R (fun _ _ => t^2) z + t*toll R (fun x _ => p x) z +
        t*toll R (fun _ y => p y) z := by
  rw [toll_plus,toll_plus,toll_left R (fun x _ => p x),toll_left R (fun _ y => p y)]

theorem Tests.filtered (T : Tests R S c t ε P) (row : Rows R S t)
    (en : 0 ≤ ε) (hf : Binary f) :
    toll R (premium S t) (spread (thin R S c) f) ≤
      240*t^2 * cut R (both S) f + 22*ε*R.energy f := by
  let z := spread (thin R S c) f
  have zn := spread_nn (thin_nn R S c) f
  have tn := row.tp.le
  have dom : toll R (fun x y => t^2+t*P.one x+t*P.one y) z ≤
      20*toll R P.pair z := by
    rw [← toll_left]
    refine toll_compare zn fun x y pos => ?_
    linarith only [P.lower x y pos,mul_le_mul_of_nonneg_left (P.one_le x) tn,
      mul_le_mul_of_nonneg_left (P.one_le y) tn]
  rw [basic_toll] at dom
  rw [premium_toll]
  have extra := mul_le_of_le_one_left (mul_nonneg en (R.energy_nonneg f)) row.ts
  have a := mul_le_mul_of_nonneg_left (le_of_abs_le (T.single.bound hf)) tn
  have b := mul_le_mul_of_nonneg_left (le_of_abs_le (T.second.bound hf)) tn
  have j := (abs_le.mp (T.joint.bound hf)).1
  unfold z at dom
  linarith only [a,b,j,dom,extra,thin_cost row c f]

theorem Tests.pair (T : Tests R S c t ε P) (hf : Binary f) :
    cut R (both S) (R.avg f) ≤ (24*t^2+ε)*R.energy f := by
  have full := le_of_abs_le (T.full.bound hf)
  have dom : toll R P.pair (spread (free R) f) ≤
      (4*t^2)*toll R (fun _ _ => 1) (spread (free R) f) := by
    rw [← toll_left]
    exact toll_compare (spread_nn (A := free R) (fun x _ a => R.nn x a) f)
      fun x y pos => (P.upper x y pos).trans_eq (mul_one _).symm
  refine (toll_mono R (both_nn S) (spread_free R f)).trans ?_
  linarith only [full,dom,mul_le_mul_of_nonneg_left (free_cost R hf) (sq_nonneg t)]

lemma Tests.major (T : Tests R S c t ε P) (row : Rows R S t)
    (col : Colors R c t) (en : 0 ≤ ε) (hf : Binary f)
    (good : ∀ x, t/4 ≤ vote R S f x (b x)) :
    t^2/64 * cut R (premium S t) b ≤
      240*t^2 * cut R (both S) f + 22*ε*R.energy f := by
  unfold cut
  rw [← toll_right]
  exact (toll_mono R (premium_nn S row.tp.le)
    (thin_lower row.tp col good)).trans (T.filtered row en hf)

end Lovasz.Ten.Layers
end

end PartPacketCompare

/- Lovasz.PacketExtension -/
section PartPacketExtension

/-! # Absorbing the walk error and extending arbitrary binary data on a layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

def Extension (R : Weight V) (S : Finset V) (t : ℝ) :=
  ∀ f, Binary f → ∃ F, Binary F ∧ (∀ x ∈ S, F x = f x) ∧
    t^2 * R.energy F + t*penalty R S F ≤ 16000 * cut R (both S) f

lemma penalty_nn (R : Weight V) (S : Finset V) (F : V → ℝ) :
    0 ≤ penalty R S F := sum_nonneg fun _ _ => abs_nonneg _

lemma inside_nn (R : Weight V) (S : Finset V) (f : V → ℝ) :
    0 ≤ cut R (both S) f := by
  rw [inside]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (R.nn _ _) (gap_nn _ _ _)

lemma absorb {E H p B : ℝ} (tp : 0 < t) (ep : 1408*ε ≤ t^4)
    (hn : 0 ≤ H) (en : 0 ≤ E) (pn : 0 ≤ p)
    (a : t^2/64 * B ≤ 240*t^2*H + 22*ε*E)
    (b : 2*(t^2 * E+t*p) ≤ B+24*H) :
    t^2*E+t*p ≤ 16000*H := by
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  linarith only [a,mul_le_mul_of_nonneg_left b (sq_nonneg t),
    mul_le_mul_of_nonneg_right ep en,mul_nonneg (sq_nonneg t) hn,
    mul_nonneg (pow_nonneg tp.le 3) pn]

variable {P : Means R t} {C : Type} {c : V → C}

/-- The extension argument in lines 789–829. The original label f is
only used on S. We count each internal edge in both orientations. -/
theorem Tests.extension (T : Tests R S c t ε P) (row : Rows R S t)
    (col : Colors R c t) (en : 0 ≤ ε) (ep : 1408*ε ≤ t^4) : Extension R S t := by
  intro f hf
  let b := majority R S f
  let F := restore S f b
  have onS : ∀ x ∈ S, F x = f x := fun _ hx => restore_on f b hx
  have bin : Binary F := restore_binary hf (majority_binary _ _ _) S
  have votes : ∀ x, t/4 ≤ vote R S F x (b x) := by
    intro x
    rw [show F = restore S f b from rfl,keep_votes]
    exact majority_weight row hf x
  have m := T.major row col en bin votes
  rw [cut_same R onS] at m
  refine ⟨F,bin,onS,absorb row.tp ep (inside_nn _ _ _) (R.energy_nonneg _) (penalty_nn _ _ _) m ?_⟩
  rw [← premium_identity R S t bin]
  have restore_cost : t * Weight.gap F b ≤ 4 * cut R (both S) f :=
    restoration (majority_weight row hf)
  exact (premium_change row F b).trans (add_le_add le_rfl (by linarith only [restore_cost]))

end Lovasz.Ten.Layers
end

end PartPacketExtension

/- Lovasz.PacketSign -/
section PartPacketSign

/-! # The signed layer deficit as a vertex error and an edge gradient -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

/-- Signs of the two shores. Every positive entry joins opposite signs. -/
structure Sides (R : Weight V) (σ : V → ℝ) : Prop where
  sign : ∀ x, σ x = 1 ∨ σ x = -1
  opposite : ∀ x y, 0 < R.w x y → σ x = -σ y

variable {σ : V → ℝ}

lemma Sides.abs (h : Sides R σ) (x : V) : |σ x| = 1 := by
  rcases h.sign x with e|e <;> norm_num [e]

lemma Sides.reverse (h : Sides R σ) (x y : V) :
    R.w x y * σ x = -(R.w y x * σ y) := by
  rw [R.symm y x]
  rcases (R.nn x y).eq_or_lt with z|p
  · simp [← z]
  rw [h.opposite x y p,mul_neg]

lemma Sides.zero (h : Sides R σ) : ∑ x, σ x = 0 := by
  have id : ∑ x, ∑ y, R.w x y * σ x = ∑ x, σ x := by
    simp only [← sum_mul,R.stochastic,one_mul]
  have eq : (∑ x, ∑ y, R.w x y * σ x) = -(∑ x, ∑ y, R.w x y * σ x) := by
    refine (sum_comm (f := fun x y => R.w x y * σ x)).trans ?_
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => h.reverse _ _
  linarith

def defect (R : Weight V) (S : Finset V) (t : ℝ) (σ : V → ℝ) (x : V) :=
  σ x * sel S x * (t - R.mass x S)

def gradient (σ f : V → ℝ) (x y : V) := σ x * (f x - f y)

def vertex (σ a f : V → ℝ) := ∑ x, σ x * a x * f x

lemma signed_parts (h : Sides R σ) {p : V → V → ℝ} (symm : ∀ x y, p x y = p y x)
    (f : V → ℝ) :
    toll R p (gradient σ f) = 2 * ∑ x, ∑ y, R.w x y * p x y * σ x * f x := by
  have rhs : (∑ x, ∑ y, R.w x y * p x y * σ x * f y) =
      -(∑ x, ∑ y, R.w x y * p x y * σ x * f x) := by
    rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [symm x y]
    have z := h.reverse x y
    linarith only [congrArg (fun t => t*p y x*f y) z]
  simp only [toll,gradient,mul_sub,← mul_assoc,sum_sub_distrib,rhs]
  ring

lemma centered_row (R : Weight V) (S : Finset V) (t : ℝ) (x : V) :
    ∑ y, R.w x y * (both S x y - t^2) = sel S x * R.mass x S - t^2 := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,R.stochastic,one_mul]
  congr 1
  unfold Weight.mass
  rw [← sum_sel S,Finset.mul_sum]
  exact sum_congr rfl fun y _ => by unfold both; ring

theorem signed_identity (h : Sides R σ) (S : Finset V) (t : ℝ) (f : V → ℝ) :
    2 * (∑ x, defect R S t σ x * f x) =
      2*t*vertex σ (fun x => sel S x - t) f -
        toll R (fun x y => both S x y - t^2) (gradient σ f) := by
  rw [signed_parts h (fun x y => by unfold both; rw [mul_comm (sel S x)])]
  unfold vertex
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul,← sum_mul,centered_row]
  unfold defect
  ring

lemma defect_sup (h : Sides R σ) (close : ∀ x, |R.mass x S - t| ≤ ε) (x : V) :
    |defect R S t σ x| ≤ ε := by
  rw [defect,abs_mul,abs_mul,h.abs,one_mul,abs_of_nonneg (sel_nn _ _),abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sel_le _ _)).trans (close x)

lemma replace (R : Weight V) (hf : Binary f)
    (cap : ∀ x, |g x| ≤ ε) :
    |(∑ x, g x*f x) - ∑ x, g x*R.avg f x| ≤ ε*(2*R.energy f) := by
  rw [← sum_sub_distrib,← R.gap_binary hf,Weight.gap,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (cap x) (abs_nonneg _)

end Lovasz.Ten.Layers
end

end PartPacketSign

/- Lovasz.PacketEdges -/
section PartPacketEdges

/-! # A concrete edge orientation on any union of opposite classes -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

variable {σ : V → ℝ}

/-- Each positive entry with both endpoints selected is counted
exactly once, directed from the positive to the negative shore. -/
def arcs (R : Weight V) (S : Finset V) (σ : V → ℝ) :=
  (S ×ˢ S).filter fun e => σ e.1 = 1 ∧ 0 < R.w e.1 e.2

lemma arc_data (i : ↥(arcs R S σ)) :
    (i.val.1 ∈ S ∧ i.val.2 ∈ S) ∧ σ i.val.1 = 1 ∧ 0 < R.w i.val.1 i.val.2 :=
  ⟨mem_product.mp (mem_filter.mp i.property).1,(mem_filter.mp i.property).2⟩

def ori (R : Weight V) (S : Finset V) (σ : V → ℝ) : Orientation ↥S ↥(arcs R S σ) where
  tail i := ⟨i.val.1,(arc_data i).1.1⟩
  head i := ⟨i.val.2,(arc_data i).1.2⟩

def raw (R : Weight V) (S : Finset V) (σ : V → ℝ) (i : ↥(arcs R S σ)) :=
  R.w i.val.1 i.val.2

lemma arc_pos (i : ↥(arcs R S σ)) : 0 < raw R S σ i := (arc_data i).2.2

lemma arc_shores (s : Sides R σ) (S : Finset V) :
    (ori R S σ).Shores (fun x => σ x.val) := by
  refine ⟨fun x => s.sign x.val,fun i => (arc_data i).2.1,?_⟩
  intro i
  change σ i.val.2 = -1
  linarith only [s.opposite _ _ (arc_pos i),(arc_data i).2.1]

def half (R : Weight V) (σ : V → ℝ) (z : V → V → ℝ) (x y : V) :=
  if σ x = 1 then R.w x y*z x y else 0

lemma sum_arcs (R : Weight V) (S : Finset V) (σ : V → ℝ) (z : V → V → ℝ) :
    ∑ i : ↥(arcs R S σ), raw R S σ i * z i.val.1 i.val.2 =
      ∑ x ∈ S, ∑ y ∈ S, half R σ z x y := by
  unfold raw
  rw [← sum_subtype (arcs R S σ) (fun _ => Iff.rfl)
    (fun p => R.w p.1 p.2 * z p.1 p.2)]
  unfold arcs
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rcases (R.nn x y).eq_or_lt with h|h
  · simp [half,← h]
  simp [half,h]

lemma twice_arcs (s : Sides R σ) (S : Finset V) (z : V → V → ℝ)
    (sym : ∀ x y, z x y = z y x) :
    2*(∑ i : ↥(arcs R S σ), raw R S σ i * z i.val.1 i.val.2) =
      ∑ x ∈ S, ∑ y ∈ S, R.w x y * z x y := by
  rw [sum_arcs,two_mul]
  have e : (∑ x ∈ S, ∑ y ∈ S, half R σ z x y) =
      ∑ x ∈ S, ∑ y ∈ S, half R σ z y x := sum_comm
  conv_lhs => rhs; rw [e]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold half
  rw [R.symm y x,sym y x]
  rcases (R.nn x y).eq_or_lt with eq|pos
  · simp [← eq]
  rcases s.sign x with h|h
  · have hy : σ y = -1 := by linarith [s.opposite x y pos]
    norm_num [h,hy]
  · have hy : σ y = 1 := by linarith [s.opposite x y pos]
    norm_num [h,hy]

lemma arc_mass (s : Sides R σ) (S : Finset V) (x : ↥S) :
    (ori R S σ).mass (raw R S σ) x = R.mass x.val S := by
  let z (u v : V) := (if u = x.val then (1:ℝ) else 0) + if v = x.val then 1 else 0
  have eq : (ori R S σ).mass (raw R S σ) x =
      ∑ i : ↥(arcs R S σ), raw R S σ i * z i.val.1 i.val.2 := by
    unfold Orientation.mass
    exact sum_congr rfl fun i _ => by simp only [ori,z,Subtype.ext_iff]
  have e : (∑ u ∈ S, ∑ v ∈ S, R.w u v*(if v = x.val then 1 else 0)) =
      R.mass x.val S := by
    rw [sum_comm]
    simp [mul_ite,x.property,Weight.mass,R.symm _ x.val]
  have a : (∑ u ∈ S, ∑ v ∈ S, R.w u v*(if u = x.val then 1 else 0)) =
      R.mass x.val S := by
    simp [mul_ite,x.property,Weight.mass]
  have h := twice_arcs s S z (fun u v => add_comm _ _)
  simp only [z,mul_add,sum_add_distrib,e,a] at h
  rw [eq]
  unfold z
  simp only [mul_add,sum_add_distrib]
  linarith only [h]

def restrict (S : Finset V) (f : V → ℝ) (x : ↥S) := f x.val
def pad (S : Finset V) (g : ↥S → ℝ) (x : V) := if h : x ∈ S then g ⟨x,h⟩ else 0

omit [Fintype V] in
lemma pad_on (g : ↥S → ℝ) (x : ↥S) : pad S g x.val = g x := by simp [pad,x.property]

omit [Fintype V] in
lemma pad_binary {g : ↥S → ℝ} (bin : Binary g) : Binary (pad S g) := by
  intro x
  by_cases m : x ∈ S
  · simpa [pad,m] using bin ⟨x,m⟩
  simp [pad,m]

theorem arc_energy (s : Sides R σ) (S : Finset V) (hf : Binary f) :
    2*(ori R S σ).energy (raw R S σ) (restrict S f) = cut R (both S) f := by
  rw [inside,← twice_arcs s S _ (gap_swap f)]
  congr 1
  exact sum_congr rfl fun i _ => by
    change raw R S σ i * (f i.val.1 - f i.val.2)^2 = _
    rw [binary_sq hf]

end Lovasz.Ten.Layers
end

end PartPacketEdges

/- Lovasz.CubicCut -/
section PartCubicCut

/-! # Replacing F by the cubic test in signedtest -/


noncomputable section
open Finset
namespace Lovasz.Weight
variable {V : Type*} [Fintype V] (R : Weight V)

def fluct (J : V → ℝ) (x : V) := J x * (1 - J x)
def cube (J : V → ℝ) (x : V) := (J x)^3
def phi (J : V → ℝ) (x : V) := R.avg (cube J) x + 3 * R.avg J x * R.avg (fluct J) x

omit [Fintype V] in
lemma fluct_bounds {J : V → ℝ} (unit : UnitRange J) (x : V) :
    0 ≤ fluct J x ∧ fluct J x ≤ J x ∧ fluct J x ≤ 1 - J x := by
  obtain ⟨lo,hi⟩ := unit x
  unfold fluct
  exact ⟨mul_nonneg lo (sub_nonneg.mpr hi),
    mul_le_of_le_one_right lo (by linarith),mul_le_of_le_one_left (sub_nonneg.mpr hi) hi⟩

lemma fluct_sum {J F : V → ℝ} (unit : UnitRange J) (bin : Orientation.Binary F) :
    ∑ x, fluct J x ≤ gap F J := by
  apply sum_le_sum
  intro x _
  rcases bin x with h|h
  · rw [h,zero_sub,abs_neg]
    exact (fluct_bounds unit x).2.1.trans (le_abs_self _)
  · rw [h]
    exact (fluct_bounds unit x).2.2.trans (le_abs_self _)

lemma cube_gap {J : V → ℝ} (unit : UnitRange J) :
    gap J (cube J) ≤ 2*∑ x, fluct J x := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x _
  have eq : J x - cube J x = fluct J x * (1+J x) := by unfold cube fluct; ring
  have nn := (fluct_bounds unit x).1
  rw [eq,abs_of_nonneg (mul_nonneg nn (by linarith [unit x])),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith [unit x]) nn

lemma last_gap {J : V → ℝ} (unit : UnitRange J) :
    gap (R.avg (cube J)) (R.phi J) ≤ 3*∑ x, fluct J x := by
  rw [← R.avg_total (fluct J),Finset.mul_sum]
  apply sum_le_sum
  intro x _
  have k := R.avg_unit unit x
  have nn := R.avg_nonneg (f := fluct J) (fun y => (fluct_bounds unit y).1) x
  unfold phi
  rw [sub_add_cancel_left,abs_neg,abs_of_nonneg (mul_nonneg (by linarith [k.1]) nn)]
  exact mul_le_mul_of_nonneg_right (by linarith [k.2]) nn

theorem phi_gap {F : V → ℝ} (bin : Orientation.Binary F) :
    gap F (R.phi (R.avg F)) ≤ 7*gap F (R.avg F) := by
  let J := R.avg F
  have unit : UnitRange J := R.avg_unit (unit_of_binary bin)
  have t := R.gap_twice F
  have u := (R.contract J (cube J)).trans (cube_gap unit)
  have v := R.last_gap unit
  have w := fluct_sum unit bin
  refine (gap_tri _ (R.avg J) _).trans ?_
  refine le_trans (add_le_add t (gap_tri _ (R.avg (cube J)) _)) ?_
  change 2*gap F J + (gap (R.avg J) (R.avg (cube J)) + gap (R.avg (cube J)) (R.phi J)) ≤ 7*gap F J
  linarith only [u,v,w]

theorem replace_phi {F h : V → ℝ} (bin : Orientation.Binary F) {M : ℝ}
    (mn : 0 ≤ M) (cap : ∀ x, |h x| ≤ M) :
    |(∑ x, h x * F x) - ∑ x, h x * R.phi (R.avg F) x| ≤ 7*M*gap F (R.avg F) := by
  rw [← sum_sub_distrib,mul_comm 7 M,mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (R.phi_gap bin) mn))
  unfold gap
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (cap x) (abs_nonneg _)

end Lovasz.Weight
end

end PartCubicCut

/- Lovasz.Polarization -/
section PartPolarization

/-! # Recovering the gradient of the cubic test at opposite shores -/


noncomputable section
open Finset
namespace Lovasz.Weight
variable {V : Type*} [Fintype V] (R : Weight V)

def mix3 (J : V → ℝ) (x y : V) :=
  ∑ z, ∑ w, R.w x z * R.w y w * (J z - J w)^3

def tilt (J s : V → ℝ) (x : V) := J x + s x * fluct J x

omit [Fintype V] in
lemma tilt_unit {J s : V → ℝ} (unit : UnitRange J) (sign : ∀ x, s x = 1 ∨ s x = -1) :
    UnitRange (tilt J s) := by
  intro x
  have h := fluct_bounds unit x
  rcases sign x with hx|hx <;> unfold tilt <;> rw [hx] <;>
    constructor <;> linarith only [h,unit x]

lemma avg_tilt (J s : V → ℝ) (x : V) (a : ℝ)
    (compat : ∀ z, R.w x z ≠ 0 → s z = a) :
    R.avg (tilt J s) x = R.avg J x + a * R.avg (fluct J) x := by
  unfold avg
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : R.w x z = 0
  · simp [h]
  unfold tilt
  rw [compat z h]
  ring

lemma mix3_expand (J : V → ℝ) (x y : V) :
    R.mix3 J x y =
      R.avg (cube J) x - R.avg (cube J) y -
      3 * (R.avg J x - R.avg (fluct J) x) * R.avg J y +
      3 * R.avg J x * (R.avg J y - R.avg (fluct J) y) := by
  have row (z : V) :
      ∑ w, R.w x z * R.w y w * (J z - J w)^3 =
        R.w x z * (cube J z - R.avg (cube J) y -
          3 * (J z - fluct J z) * R.avg J y +
          3 * J z * (R.avg J y - R.avg (fluct J) y)) := by
    have one : cube J z = ∑ w, R.w y w * cube J z := by rw [← sum_mul,R.stochastic,one_mul]
    rw [one]
    simp only [avg,← sum_sub_distrib,Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    unfold cube fluct
    ring
  unfold mix3
  simp_rw [row]
  have eq : R.avg (cube J) x - R.avg (cube J) y =
      ∑ z, R.w x z * (cube J z - R.avg (cube J) y) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,R.stochastic,one_mul]
    rfl
  rw [eq]
  have lin (f : V → ℝ) : R.avg f x = ∑ z, R.w x z * f z := rfl
  rw [lin J,lin (fluct J),← sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,
    Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun z _ => by ring

lemma phi_expansion (J : V → ℝ) (x y : V) :
    R.phi J x - R.phi J y = R.mix3 J x y +
      3*(R.avg J x - R.avg J y)*(R.avg (fluct J) x + R.avg (fluct J) y) := by
  rw [R.mix3_expand]
  unfold phi
  ring

/-- On the j-step law the sign function s is (-1)^j times the shore sign. -/
theorem polarize (J s : V → ℝ) (x y : V) {a : ℝ} (ha : a = 1 ∨ a = -1)
    (left : ∀ z, R.w x z ≠ 0 → s z = a)
    (right : ∀ z, R.w y z ≠ 0 → s z = -a) :
    R.phi J x - R.phi J y = R.mix3 J x y + 3/4 * a *
      ((R.avg (tilt J s) x - R.avg (tilt J s) y)^2 -
       (R.avg (tilt J (-s)) x - R.avg (tilt J (-s)) y)^2) := by
  have ln (z) (hz : R.w x z ≠ 0) : (-s) z = -a := by simp [left z hz]
  have rn (z) (hz : R.w y z ≠ 0) : (-s) z = a := by simp [right z hz]
  rw [R.phi_expansion,R.avg_tilt _ _ _ _ left,R.avg_tilt _ _ _ _ right,
    R.avg_tilt _ _ _ _ ln,R.avg_tilt _ _ _ _ rn]
  rcases ha with h|h <;> rw [h] <;> ring

end Lovasz.Weight
end

end PartPolarization

/- Lovasz.SignedSum -/
section PartSignedSum

/-! # Reducing a signed error to one cubic and two quadratic tests -/


noncomputable section
open Finset
namespace Lovasz.Orientation
open Weight
variable {V E : Type*} [Fintype V] [Fintype E] (A : Orientation V E) (R : Weight V)

def cubes (l : E → ℝ) (F : V → ℝ) :=
  ∑ e, l e * R.mix3 (R.avg F) (A.tail e) (A.head e)

def squares (l : E → ℝ) (σ H : V → ℝ) :=
  ∑ e, l e * σ (A.tail e) * (A.grad (R.avg H) e)^2

structure Parity (σ s : V → ℝ) : Prop where
  sign : ∀ x, σ x = 1 ∨ σ x = -1
  tiltSign : ∀ x, s x = 1 ∨ s x = -1
  across : ∀ e, σ (A.head e) = -σ (A.tail e)
  compatible : ∀ x z, R.w x z ≠ 0 → s z = σ x

lemma signed_identity (l : E → ℝ) {σ s : V → ℝ} (h : A.Parity R σ s) (F : V → ℝ) :
    ∑ x, A.div l x * R.phi (R.avg F) x =
      A.cubes R l F + 3/4 * (A.squares R l σ (tilt (R.avg F) s)
        - A.squares R l σ (tilt (R.avg F) (-s))) := by
  rw [A.pair]
  unfold cubes squares
  rw [← sum_sub_distrib,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have right (z : V) (hz : R.w (A.head e) z ≠ 0) : s z = -σ (A.tail e) :=
    (h.compatible _ _ hz).trans (h.across e)
  unfold grad
  rw [R.polarize _ s _ _ (h.sign (A.tail e)) (h.compatible (A.tail e)) right]
  ring

theorem signed_sum (l : E → ℝ) {σ s : V → ℝ} (h : A.Parity R σ s)
    {F : V → ℝ} (bin : Binary F)
    {M U T : ℝ} (mn : 0 ≤ M) (cap : ∀ x, |A.div l x| ≤ M)
    (cu : |A.cubes R l F| ≤ U)
    (p : |A.squares R l σ (tilt (R.avg F) s)| ≤ T)
    (n : |A.squares R l σ (tilt (R.avg F) (-s))| ≤ T) :
    |∑ x, A.div l x * F x| ≤ 7*M*gap F (R.avg F) + U + 3/2*T := by
  have err := R.replace_phi bin mn cap
  rw [A.signed_identity R l h F] at err
  obtain ⟨a,b⟩ := abs_le.mp err
  obtain ⟨c,d⟩ := abs_le.mp cu
  obtain ⟨e,f⟩ := abs_le.mp p
  obtain ⟨i,j⟩ := abs_le.mp n
  rw [abs_le]
  constructor <;> linarith only [a,b,c,d,e,f,i,j]

end Lovasz.Orientation
end

end PartSignedSum

/- Lovasz.Comparison -/
section PartComparison

/-! # Extending the low-space comparison to all vectors in (SC6) -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Orientation
variable {V E : Type*} [Fintype E] (A : Orientation V E)

lemma energy_nn {J : E → ℝ} (hn : ∀ e, 0 ≤ J e) (f : V → ℝ) :
    0 ≤ A.energy J f := sum_nonneg fun e _ => mul_nonneg (hn e) (sq_nonneg _)

lemma energy_triangle {J : E → ℝ} (hn : ∀ e, 0 ≤ J e) (f g : V → ℝ) :
    A.energy J f ≤ 2 * A.energy J g + 2 * A.energy J (f - g) := by
  unfold energy
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [mul_left_comm (2 : ℝ), mul_left_comm (2 : ℝ) (J e), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hn e)
  have eq : A.grad (f - g) e = A.grad f e - A.grad g e := by
    simp only [grad, Pi.sub_apply]
    ring
  rw [eq]
  nlinarith [sq_nonneg (A.grad f e - 2 * A.grad g e)]

lemma energy_neg_sub (J : E → ℝ) (f g : V → ℝ) :
    A.energy J (f - g) = A.energy J (g - f) := by
  apply sum_congr rfl
  intro e _
  have eq : A.grad (f - g) e = -A.grad (g - f) e := by
    simp only [grad, Pi.sub_apply]
    ring
  rw [eq, neg_sq]

lemma energy_mix (J K : E → ℝ) (a b : ℝ) (f : V → ℝ) :
    A.energy (fun e => a * J e + b * K e) f = a * A.energy J f + b * A.energy K f := by
  simp [energy, add_mul, Finset.mul_sum, sum_add_distrib, mul_assoc]

variable [Fintype V]
lemma sum_endpoints (J : E → ℝ) (f : V → ℝ) :
    (∑ e, J e * (f (A.tail e) + f (A.head e))) = ∑ x, A.mass J x * f x := by
  simp only [mass, Finset.sum_mul]
  rw [sum_comm (s := univ) (t := univ)]
  apply sum_congr rfl
  intro e _
  simp [mul_add, add_mul, sum_add_distrib, ite_mul, mul_ite]

lemma energy_of_mass_bound {J : E → ℝ} (hn : ∀ e, 0 ≤ J e) {B : ℝ}
    (hb : ∀ x, A.mass J x ≤ B) (f : V → ℝ) :
    A.energy J f ≤ 2 * B * ∑ x, f x ^ 2 := by
  calc
    _ ≤ 2 * (∑ e, J e * (f (A.tail e) ^ 2 + f (A.head e) ^ 2)) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun e _ => ?_
      rw [mul_left_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (hn e)
      unfold grad
      nlinarith [sq_nonneg (f (A.tail e) + f (A.head e))]
    _ ≤ _ := by
      rw [A.sum_endpoints J (fun x => f x ^ 2), mul_assoc, Finset.mul_sum _ _ B]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)) (by norm_num)

/-- The numerical low-space hypotheses needed for the comparison.
The first two bounds are supplied by the normalized low/high decomposition
of H₀. The last follows once the relative error in the low-space estimate
is at most 1/4. -/
structure LowComparison (X H₀ H₁ : E → ℝ) (f p : V → ℝ) : Prop where
  residual : (∑ x, (f x - p x) ^ 2) ≤ 4 * A.energy H₀ f
  projection : A.energy H₀ p ≤ A.energy H₀ f
  lower : (1 / 2) * A.energy X p - (1 / 4) * (A.energy X p + A.energy H₀ p) ≤
    A.energy H₁ p

/-- The constants are deliberately loose. The comparison is independent
of the size of the slot graph and the duration of any walk. -/
theorem energy_comparison (X H₀ H₁ : E → ℝ)
    (xn : ∀ e, 0 ≤ X e) (hn : ∀ e, 0 ≤ H₁ e) (mx : ∀ x, A.mass X x ≤ 2)
    (mh : ∀ x, A.mass H₁ x ≤ 2)
    (low : ∀ f, ∃ p, A.LowComparison X H₀ H₁ f p) (f : V → ℝ) :
    A.energy X f ≤ 58000 * A.energy (fun e => (1/200) * H₀ e + (199/200) * H₁ e) f := by
  obtain ⟨p, hyp⟩ := low f
  have h₁ := A.energy_triangle hn p f
  rw [A.energy_neg_sub H₁ p f] at h₁
  have hx := A.energy_of_mass_bound xn mx (f - p)
  have hh := A.energy_of_mass_bound hn mh (f - p)
  simp only [Pi.sub_apply] at hx hh
  rw [A.energy_mix]
  linarith only [hyp.residual, hyp.projection, hyp.lower, hx, hh, h₁,
    A.energy_triangle xn f p, A.energy_nn hn f]

end Lovasz.Orientation
end

end PartComparison

/- Lovasz.CutVariation -/
section PartCutVariation

/-! # Variation budgets for smoothed cuts

The double sum TV counts each unordered pair twice. The oriented sum
tv counts each listed pair once and permits repeated pairs.
-/


noncomputable section
open Finset
namespace Lovasz.Weight
variable {V : Type*} [Fintype V] (R : Weight V)

def osc (J : V → ℝ) (x : V) := ∑ z, R.w x z * |J x - J z|
def TV (J : V → ℝ) := ∑ x, R.osc J x

lemma TV_bound {F : V → ℝ} (bin : Orientation.Binary F) (J : V → ℝ) :
    R.TV J ≤ 2*R.energy F + 2*gap F J := by
  let a := fun x => |F x - J x|
  have atX (x : V) : R.osc J x ≤ R.star x F + a x + R.avg a x := by
    have eq : (∑ z, R.w x z * a x) = a x := by rw [← sum_mul,R.stochastic,one_mul]
    refine le_trans ?_ (le_of_eq (congrArg (fun b => R.star x F + b + R.avg a x) eq))
    unfold star localCost avg
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (R.nn _ _)
    have b : |F x-F y| = (F x-F y)^2 := by
      rcases bin x with h|h <;> rcases bin y with k|k <;> norm_num [h,k]
    unfold a
    linarith only [b,abs_sub_le (J x) (F x) (J y),abs_sub_le (F x) (F y) (J y),
      abs_sub_comm (J x) (F x)]
  have h := sum_le_sum (s := univ) fun x _ => atX x
  rw [sum_add_distrib,sum_add_distrib,R.avg_total] at h
  have idn : ∑ x, R.star x F = 2*R.energy F := by
    unfold energy
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rfl
  rw [idn] at h
  unfold TV gap
  unfold a at h
  linarith only [h]

lemma tilt_gap {F s : V → ℝ} (bin : Orientation.Binary F) (hs : ∀ x, s x = 1 ∨ s x = -1) :
    gap F (tilt (R.avg F) s) ≤ 2*gap F (R.avg F) ∧
    gap F (R.avg (tilt (R.avg F) s)) ≤ 3*gap F (R.avg F) := by
  let J := R.avg F
  have unit := R.avg_unit (unit_of_binary bin)
  have a : gap J (tilt J s) ≤ gap F J := by
    refine le_trans ?_ (fluct_sum unit bin)
    apply sum_le_sum
    intro x _
    unfold tilt
    rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_nonneg (fluct_bounds unit x).1]
    rcases hs x with h|h <;> simp [h,J]
  have t : gap F (tilt J s) ≤ 2*gap F J :=
    (gap_tri _ J _).trans (by rw [two_mul];exact add_le_add le_rfl a)
  refine ⟨t,(gap_tri _ J _).trans ?_⟩
  have b : gap J (R.avg (tilt J s)) ≤ 2*gap F J := (R.contract F _).trans t
  change _ ≤ 3*gap F J
  linarith only [b]

end Lovasz.Weight

namespace Lovasz.Orientation
open Weight
variable {V E : Type*} [Fintype V] [Fintype E] (A : Orientation V E)
def tv (Z : E → ℝ) (J : V → ℝ) := ∑ e, Z e * |A.grad J e|

lemma tv_bound {Z : E → ℝ} (nn : ∀ e, 0 ≤ Z e)
    {D : ℝ} (cap : ∀ x, A.mass Z x ≤ D) {F : V → ℝ} (bin : Binary F) (J : V → ℝ) :
    A.tv Z J ≤ A.energy Z F + D * gap F J := by
  let a := fun x => |F x - J x|
  have cost : ∑ x, A.mass Z x * a x ≤ D*gap F J := by
    unfold gap
    rw [Finset.mul_sum]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (cap x) (abs_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl cost)
  rw [← A.sum_endpoints]
  unfold energy
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (nn e)
  let x := A.tail e
  let y := A.head e
  have b : |F x-F y| = (F x-F y)^2 := by
    rcases bin x with h|h <;> rcases bin y with k|k <;> norm_num [h,k]
  change |J x-J y| ≤ (F x-F y)^2 + (|F x-J x| + |F y-J y|)
  linarith only [b,abs_sub_le (J x) (F x) (J y),abs_sub_le (F x) (F y) (J y),
    abs_sub_comm (J x) (F x)]

end Lovasz.Orientation
end

end PartCutVariation

/- Lovasz.PacketDeficit -/
section PartPacketDeficit

/-! # Signed discrepancy without estimating conditional expectations of the deficit -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

variable {σ : V → ℝ} {P : Means R t} {d : ℝ} {z : V → V}

/-- The discrepancy used for the signed test is intentionally much
larger than the errors of the walk tests. -/
structure Accuracy (R : Weight V) (S : Finset V) (t : ℝ) (P : Means R t)
    (d ε : ℝ) (σ : V → ℝ) : Prop where
  nn : 0 ≤ ε
  rows : ∀ x, |R.mass x S - t| ≤ ε
  vertex_error : ∀ x, |P.one x-t| ≤ ε
  total : ∑ x, |P.one x-t| ≤ ε*d^(1/5:ℝ)
  edge_error : ∀ x y, 0 < R.w x y → |P.pair x y-t^2| ≤ ε
  balance : ∑ x, σ x * (P.one x-t) = 0

structure Fluctuations (R : Weight V) (S : Finset V) (t : ℝ) (P : Means R t)
    (ε : ℝ) (σ : V → ℝ) (z : V → V) : Prop where
  center : ∀ a, ∑ x ∈ univ.filter (fun x => z x = a), σ x*(sel S x-P.one x) = 0
  vertices : ∀ f, Binary f →
    |∑ x, σ x*(sel S x-P.one x)*(R.avg f x-R.avg f (z x))| ≤ ε*R.energy f
  edges : ∀ f, Binary f →
    |toll R (fun x y => both S x y - P.pair x y) (gradient σ (R.avg f))| ≤ ε*R.energy f

lemma over_fibers (z : V → V) (g a : V → ℝ) :
    ∑ x, a x * g (z x) =
      ∑ y, (∑ x ∈ univ.filter (fun x => z x = y), a x) * g y := by
  simp only [sum_filter,sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp [ite_mul]

lemma Fluctuations.anchor (A : Fluctuations R S t P ε σ z) (hf : Binary f) :
    |vertex σ (fun x => sel S x-P.one x) (R.avg f)| ≤ ε * R.energy f := by
  have h := A.vertices f hf
  simp only [mul_sub (σ _ * _),sum_sub_distrib] at h
  rw [over_fibers z (R.avg f) (fun x => σ x*(sel S x-P.one x))] at h
  simpa only [vertex,A.center,zero_mul,sum_const_zero,sub_zero] using h

lemma Accuracy.smooth {G : SimpleGraph V} {k : ℕ}
    (A : Accuracy R S t P k ε σ) (signs : Sides R σ) (hf : Binary f)
    (w : Lovasz.Metric.Good G k R) (conn : G.Connected) (reg : Regular G k)
    (large : Lovasz.Metric.Large k) :
    |vertex σ (fun x => P.one x-t) (R.avg f)| ≤ 259*ε*R.energy f := by
  let a := fun x => σ x*(P.one x-t)
  have abs_a (x) : |a x| = |P.one x-t| := by unfold a; rw [abs_mul,signs.abs,one_mul]
  have bound (x) : |a x| ≤ ε := (abs_a x).trans_le (A.vertex_error x)
  have h := w.tiny conn reg large hf a A.balance A.nn bound
  have tp := Real.rpow_pos_of_pos large.1 (1/5:ℝ)
  have total : (∑ x, |a x|)/(k:ℝ)^(1/5:ℝ) ≤ ε := by
    rw [div_le_iff₀ tp]
    simp_rw [abs_a]
    exact A.total
  have l := mul_le_mul_of_nonneg_right total (R.energy_nonneg f)
  have r := replace R hf bound
  change |∑ x, a x*R.avg f x| ≤ _
  rw [abs_le] at r h ⊢
  constructor <;> linarith only [l,r.1,r.2,h.1,h.2]

lemma Accuracy.edges (A : Accuracy R S t P d ε σ) (signs : Sides R σ) (hf : Binary f) :
    |toll R (fun x y => P.pair x y-t^2) (gradient σ (R.avg f))| ≤
      6*ε*R.energy f := by
  have le : |toll R (fun x y => P.pair x y-t^2) (gradient σ (R.avg f))| ≤
      ε*R.TV (R.avg f) := by
    unfold Weight.TV Weight.osc toll
    rw [Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rcases (R.nn x y).eq_or_lt with eq|pos
    · simp [← eq]
    rw [gradient,abs_mul,abs_mul,abs_mul,signs.abs,one_mul,abs_of_pos pos]
    rw [mul_left_comm ε,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (A.edge_error x y pos) pos.le)
      (abs_nonneg _)
  have h := R.TV_bound hf (R.avg f)
  rw [R.gap_binary hf] at h
  linarith only [le,mul_le_mul_of_nonneg_left h A.nn]

def Deficit (R : Weight V) (S : Finset V) (t : ℝ) (σ : V → ℝ) (δ : ℝ) :=
  ∀ f, Binary f → |∑ x, defect R S t σ x * f x| ≤ δ*R.energy f

/-- Only the realized defect needs an infinity norm estimate. We
bound the two mean errors separately after centering at t and t². -/
theorem deficit_of_tests {G : SimpleGraph V} {k : ℕ}
    (A : Accuracy R S t P k ε σ) (F : Fluctuations R S t P ε σ z)
    (signs : Sides R σ) (row : Rows R S t)
    (w : Lovasz.Metric.Good G k R) (conn : G.Connected) (reg : Regular G k)
    (large : Lovasz.Metric.Large k) :
    Deficit R S t σ (266*ε) := by
  intro f hf
  have v : |vertex σ (fun x => sel S x-t) (R.avg f)| ≤ 260*ε*R.energy f := by
    have eq : vertex σ (fun x => sel S x-t) (R.avg f) =
        vertex σ (fun x => sel S x-P.one x) (R.avg f) +
        vertex σ (fun x => P.one x-t) (R.avg f) := by
      unfold vertex
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [eq]
    refine (abs_add_le _ _).trans ?_
    linarith only [F.anchor hf,A.smooth signs hf w conn reg large]
  have e : |toll R (fun x y => both S x y-t^2) (gradient σ (R.avg f))| ≤
      7*ε*R.energy f := by
    have eq : (fun x y => both S x y-t^2) =
        fun x y => (both S x y-P.pair x y)+(P.pair x y-t^2) := by funext x y; ring
    rw [eq,toll_plus]
    refine (abs_add_le _ _).trans ?_
    linarith only [F.edges f hf,A.edges signs hf]
  have s := signed_identity signs S t (R.avg f)
  have r := replace R hf (defect_sup signs A.rows)
  have abs_v := (mul_le_of_le_one_left (abs_nonneg _) row.ts).trans v
  rw [← abs_of_nonneg row.tp.le,← abs_mul,abs_of_nonneg row.tp.le] at abs_v
  have nn := mul_nonneg A.nn (R.energy_nonneg f)
  rw [abs_le] at e r abs_v ⊢
  constructor <;> linarith only [s,r.1,r.2,e.1,e.2,abs_v.1,abs_v.2,nn]

end Lovasz.Ten.Layers
end

end PartPacketDeficit

/- Lovasz.PacketMargins -/
section PartPacketMargins

/-! # Stochastic weights on the selected layer from the two packet estimates -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

variable {σ : V → ℝ} {δ : ℝ}

theorem Extension.lift (ext : Extension R S t) (s : Sides R σ)
    {u : ↥S → ℝ} (hu : Binary u) :
    ∃ F, Binary F ∧ restrict S F = u ∧
      t^2 * R.energy F + t * penalty R S F ≤
        32000 * (ori R S σ).energy (raw R S σ) u := by
  obtain ⟨F,bin,eq,h⟩ := ext _ (pad_binary hu)
  have id : restrict S F = u := funext fun x => (eq _ x.property).trans (pad_on u x)
  rw [← cut_same R eq,← arc_energy s S bin,id] at h
  exact ⟨F,bin,id,by linarith only [h]⟩

lemma deficit_eq (s : Sides R σ) (S : Finset V) (t : ℝ) (f : V → ℝ) :
    ∑ x, defect R S t σ x * f x =
      ∑ x : ↥S, σ x.val * (t - (ori R S σ).mass (raw R S σ) x) * restrict S f x := by
  have e : ∑ x, defect R S t σ x * f x =
      ∑ x ∈ S, σ x * (t - R.mass x S)*f x := by
    rw [← sum_sel S]
    exact sum_congr rfl fun x _ => by unfold defect; ring
  rw [e,sum_subtype S (fun _ => Iff.rfl)]
  exact sum_congr rfl fun x _ => by rw [arc_mass s]; rfl

lemma correction_test (s : Sides R σ) (ext : Extension R S t)
    (D : Deficit R S t σ ε) (en : 0 ≤ ε) (tp : 0 < t)
    (room : 32000*ε ≤ δ*t^2) {u : ↥S → ℝ} (hu : Binary u) :
    |∑ x : ↥S, σ x.val * (t - (ori R S σ).mass (raw R S σ) x) * u x| ≤
      δ * (ori R S σ).energy (raw R S σ) u := by
  obtain ⟨F,bin,eq,h⟩ := ext.lift s hu
  have id := deficit_eq s S t F
  rw [eq] at id
  rw [← id]
  refine (D F bin).trans ?_
  have le := (le_add_of_nonneg_right
    (mul_nonneg tp.le (penalty_nn R S F))).trans h
  have non : 0 ≤ (ori R S σ).energy (raw R S σ) u :=
    sum_nonneg fun i _ => mul_nonneg (arc_pos i).le (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (pow_pos tp 2)
  linarith only [mul_le_mul_of_nonneg_right room non,mul_le_mul_of_nonneg_left le en]

/-- The corrected weights live on exactly the positive entries of
the induced layer. The approximation is stated before dividing by t. -/
structure Weights (R : Weight V) (S : Finset V) (σ : V → ℝ) (t δ : ℝ) where
  X : ↥(arcs R S σ) → ℝ
  stochastic : ∀ x, (ori R S σ).mass X x = 1
  positive : ∀ i, 0 < X i
  lower : ∀ i, (1-δ)*raw R S σ i ≤ t*X i
  upper : ∀ i, t*X i ≤ (1+δ)*raw R S σ i

/-- Degree correction for arbitrary pairs of opposite unions. -/
theorem weights (s : Sides R σ) (ext : Extension R S t)
    (D : Deficit R S t σ ε) (en : 0 ≤ ε) (tp : 0 < t)
    (dn : 0 ≤ δ) (ds : δ < 1) (room : 32000*ε ≤ δ*t^2) :
    Nonempty (Weights R S σ t δ) := by
  obtain ⟨H,m,b,_,pos⟩ := (ori R S σ).correct_degrees (arc_shores s S) (raw R S σ)
    (fun _ => t) (fun i => (arc_pos i).le) dn ds (fun _ => correction_test s ext D en tp room)
  let X := fun i => H i / t
  have id (i) : t*X i = H i := mul_div_cancel₀ _ tp.ne'
  refine ⟨X,?_,fun i => div_pos ((pos i).mpr (arc_pos i)) tp,?_,?_⟩
  · intro x
    have eq : (ori R S σ).mass X x = (ori R S σ).mass H x / t := by
      unfold Orientation.mass
      rw [div_eq_mul_inv,Finset.sum_mul]
      exact sum_congr rfl fun i _ => by unfold X; rw [div_eq_mul_inv]; ring
    rw [eq,m]
    exact div_self tp.ne'
  · exact fun i => (b i).1.trans_eq (id i).symm
  exact fun i => (id i).trans_le (b i).2

end Lovasz.Ten.Layers
end

end PartPacketMargins

/- Lovasz.PacketInterface -/
section PartPacketInterface

/-! # Feeding the corrected layer weights to the matching interface -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f g b : V → ℝ} {t ε : ℝ}

open Lovasz.Eight.Pattern Lovasz.Nine
variable {σ : V → ℝ} {δ τ : ℝ}

namespace Weights
variable (W : Weights R S σ t δ)

lemma le_one (i : ↥(arcs R S σ)) : W.X i ≤ 1 := by
  rw [← W.stochastic ((ori R S σ).tail i)]
  unfold Orientation.mass
  refine le_trans ?_ (single_le_sum ?_ (mem_univ i))
  · have hi := W.positive i
    simp only [ite_true]
    split <;> linarith
  intro e _
  have he := W.positive e
  split_ifs <;> positivity

def pairs (p : 0 < τ) : Pairs ↥(arcs R S σ) V where
  W := R
  a i := i.val.1
  b i := i.val.2
  μ := W.X
  τ := τ
  pos := p
  nn i := (W.positive i).le
  small := W.le_one

lemma endpoints (p : 0 < τ) : Cost.ends (W.pairs p) ⊆ S := by
  intro x hx
  rcases mem_union.mp hx with l|r
  · obtain ⟨i,_,rfl⟩ := mem_image.mp l
    exact (arc_data i).1.1
  obtain ⟨i,_,rfl⟩ := mem_image.mp r
  exact (arc_data i).1.2

lemma raw_le (small : δ ≤ 1/2) (i : ↥(arcs R S σ)) :
    raw R S σ i ≤ 2*t * W.X i := by
  linarith only [W.lower i,mul_le_mul_of_nonneg_right small (arc_pos i).le]

lemma energy (small : δ ≤ 1/2) (u : ↥S → ℝ) :
    (ori R S σ).energy (raw R S σ) u ≤ 2*t*(ori R S σ).energy W.X u := by
  unfold Orientation.energy
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc (2*t)]
  exact mul_le_mul_of_nonneg_right (W.raw_le small i) (sq_nonneg _)

/-- This is the actual extension input used by the simultaneous
random edge selection on the induced graph. -/
theorem extends_layer (p : 0 < τ) (le : τ ≤ t) (small : δ ≤ 1/2)
    (s : Sides R σ) (ext : Extension R S t) :
    Interface.Extends (W.pairs p) (ori R S σ) 64000 := by
  intro u bin
  obtain ⟨F,hf,id,cost⟩ := ext.lift s bin
  refine ⟨F,hf,?_,?_⟩
  · rw [← id]; rfl
  have ends : ∑ x ∈ Cost.ends (W.pairs p), |F x-R.avg F x| ≤ penalty R S F :=
    sum_le_sum_of_subset_of_nonneg (W.endpoints p) (fun _ _ _ => abs_nonneg _)
  change τ*R.energy F + _ ≤ 64000*(ori R S σ).energy W.X u
  apply le_of_mul_le_mul_left _ (p.trans_le le)
  change t*(τ*R.energy F + ∑ x ∈ Cost.ends (W.pairs p), |F x-R.avg F x|) ≤ _
  have tn := (p.trans_le le).le
  linarith only [mul_le_mul_of_nonneg_left ends tn, cost,W.energy small u,
    mul_le_mul_of_nonneg_right le (mul_nonneg tn (R.energy_nonneg F))]

end Weights

end Lovasz.Ten.Layers
end

end PartPacketInterface

/- Lovasz.SevenConvex -/
section PartSevenConvex

/-! # Convexity of smoothed edge bounds and the sharp row estimate -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric.Seven

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P X Y : Weight V} {c d : ℝ}

lemma mix_cost {t : ℝ} (tn : 0 ≤ t) (ts : t ≤ 1/2) (X Y : Weight V) (f : V → ℝ) :
    (mix X Y tn ts).energy f = (1-t)*X.energy f + t*Y.energy f := by
  simp only [Weight.energy,cross,localCost,mix,add_mul,mul_assoc,
    sum_add_distrib,← Finset.mul_sum]
  ring

lemma affine_control {a b x y u v : ℝ} (an : 0 ≤ a) (bn : 0 ≤ b)
    (un : 0 ≤ u) (vn : 0 ≤ v) (h : x^2 ≤ a*u) (j : y^2 ≤ b*v) :
    (x+y)^2 ≤ (a+b)*(u+v) := by
  have aux : (2*x*y)^2 ≤ (a*v+b*u)^2 := by
    nlinarith only [mul_le_mul h j (sq_nonneg _) (mul_nonneg an un),sq_nonneg (a*v-b*u)]
  have cross : 2*x*y ≤ a*v+b*u := le_of_sq_le_sq aux (by positivity)
  linarith

lemma mix_control {x y : V} {a b t : ℝ} (tn : 0 ≤ t) (ts : t ≤ 1/2)
    (A : Sharp X X x y a) (B : Sharp Y Y x y b) :
    Controls (mix X Y tn ts) (mix X Y tn ts) x y ((1-t)*a+t*b) := by
  intro f
  rw [mix_cost,mix_avg,mix_avg,show (1-t)*X.avg f x+t*Y.avg f x-((1-t)*X.avg f y+t*Y.avg f y) =
    (1-t)*(X.avg f x-X.avg f y)+t*(Y.avg f x-Y.avg f y) by ring]
  have nn : 0 ≤ 1-t := by linarith
  refine affine_control (mul_nonneg nn A.nn) (mul_nonneg tn B.nn)
    (mul_nonneg nn (X.energy_nonneg f)) (mul_nonneg tn (Y.energy_nonneg f)) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left (A.bound f) (sq_nonneg (1-t))]
  · linarith only [mul_le_mul_of_nonneg_left (B.bound f) (sq_nonneg t)]

lemma row (cn : 0 ≤ c) (cs : c ≤ 1/2) (u : Uniform G P d) (deg : 1/d = c^2)
    (X : Weight V) (x : V) : rowSq (mix P X cn cs) x ≤ 2*c^2 := by
  have z : 0 ≤ 1-c := by linarith
  have le : rowSq (mix P X cn cs) x ≤
      ∑ y, ((1-c)^2*c^2*P.w x y + (2*(1-c)*c*c^2+c^2)*X.w x y) := by
    refine sum_le_sum fun y _ => ?_
    have p := (u.cap x y).trans_eq deg
    have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p (P.nn x y)) (sq_nonneg (1-c))
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p (X.nn x y))
      (show 0 ≤ 2*(1-c)*c by positivity)
    have e := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (X.nn x y) (entry_one X x y)) (sq_nonneg c)
    simp only [mix]
    linarith only [a,b,e]
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,P.stochastic,X.stochastic] at le
  linarith only [le,sq_nonneg (c^2)]

end Lovasz.Metric.Seven
end

end PartSevenConvex

/- Lovasz.SevenCompact -/
section PartSevenCompact

/-! # Compact minimization with a variable upper bound on each edge constant -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric.Seven

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P X Y : Weight V} {c d : ℝ}

abbrev Point (V : Type) := (V → V → ℝ) × (V → ℝ)

def entry (P : Weight V) (c : ℝ) (z : Point V) (x y : V) :=
  (1-c)*P.w x y + c*z.1 x y

def test (P : Weight V) (c : ℝ) (z : Point V) (x y : V) (f : V → ℝ) :=
  ((∑ b, entry P c z x b * f b) - ∑ b, entry P c z y b * f b)^2 ≤
  z.2 y * ((∑ a, ∑ b, entry P c z a b * (f a - f b)^2)/2)

def room (G : SimpleGraph V) (P : Weight V) (c : ℝ) (v : V) : Set (Point V) :=
  Set.Icc 0 ((1 : V → V → ℝ),fun _ => 8) ∩
    {z | (∀ x y, z.1 x y = z.1 y x) ∧
      (∀ x, ∑ y, z.1 x y = 1) ∧
      (∀ x y, ¬G.Adj x y → z.1 x y = 0) ∧
      (∀ (a : G ≃g G) x y, z.1 (a x) (a y) = z.1 x y) ∧
      (∀ y, G.Adj v y → ∀ f, test P c z v y f)}

lemma compact_room (G : SimpleGraph V) (P : Weight V) (c : ℝ) (v : V) :
    IsCompact (room G P c v) := by
  refine isCompact_Icc.inter_right ?_
  simp only [Set.ofPred_and,Set.ofPred_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
  all_goals first
    | exact isClosed_eq (by fun_prop) (by fun_prop)
    | unfold test entry; exact isClosed_le (by fun_prop) (by fun_prop)

def objective (c : ℝ) (a : V → ℝ) := ∑ y, max (a y-4*c) 0 ^ 2

lemma objective_mono (c : ℝ) {a b : V → ℝ} (le : ∀ y, a y ≤ b y) :
    objective c a ≤ objective c b :=
  sum_le_sum fun y _ => pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_right (le y) _) le_rfl) _

lemma min_room {v : V} (ne : (room G P c v).Nonempty) :
    ∃ z ∈ room G P c v, ∀ w ∈ room G P c v, objective c z.2 ≤ objective c w.2 := by
  have cont : Continuous fun z : Point V => objective c z.2 := by unfold objective; fun_prop
  obtain ⟨z,h,minimal⟩ := (compact_room _ _ _ _).exists_isMinOn ne cont.continuousOn
  exact ⟨z,h,fun _ hw => minimal hw⟩

end Lovasz.Metric.Seven
end

end PartSevenCompact

/- Lovasz.SevenBest -/
section PartSevenBest

/-! # A minimizing invariant walk from the trace certificates -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric.Seven

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P X Y : Weight V} {c d : ℝ}

structure Params (G : SimpleGraph V) (P : Weight V) (d c : ℝ) : Prop where
  graph : G.Connected
  vt : VertexTransitive G
  u : Uniform G P d
  pos : 0 < c
  small : c ≤ 1/2
  degree : 1/d = c^2

structure Move (G : SimpleGraph V) where
  X : Weight V
  supp : OnGraph G X
  inv : Invariant G X

namespace Params
variable (S : Params G P d c) (A : Move G)

def walk : Weight V := mix P A.X S.pos.le S.small

lemma supp : OnGraph G (S.walk A) := mix_supp S.pos.le S.small S.u.supp A.supp
lemma inv : Invariant G (S.walk A) := mix_inv S.pos.le S.small S.u.inv A.inv

def cert : Certificate G (S.walk A) (S.walk A) :=
  certificate S.graph (S.supp A) (mix_pos S.pos.le S.small A.X S.u.positive) (S.supp A).comm

lemma trace (v : V) : (∑ y, (S.walk A).w v y/2 * (S.cert A).a v y) ≤ 2*c^2 :=
  (S.cert A).row_bound S.vt (S.inv A) (S.inv A) (row S.pos.le S.small S.u S.degree A.X) v

lemma cap (v y : V) : (S.cert A).a v y ≤ 8 := by
  by_cases h : G.Adj v y
  · have wt := mix_ge S.pos.le S.small P A.X v y
    rw [S.u.edge _ _ h,S.degree] at wt
    have le := (S.cert A).edge_bound S.vt (S.inv A) (S.inv A)
      (row S.pos.le S.small S.u S.degree A.X) v y
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos S.pos)
    change c^2/2 ≤ (S.walk A).w v y at wt
    linarith only [le,mul_le_mul_of_nonneg_right wt ((S.cert A).nn v y)]
  · rw [(S.cert A).zero v y h]
    norm_num

lemma feasible (v : V) : (A.X.w,(S.cert A).a v) ∈ room G P c v := by
  exact ⟨⟨⟨A.X.nn,(S.cert A).nn v⟩,⟨entry_one A.X,S.cap A v⟩⟩,
    A.X.symm,A.X.stochastic,A.supp,A.inv,fun y h => ((S.cert A).optimal v y h).bound⟩

theorem best (v : V) : ∃ B : Move G, ∀ C : Move G,
    objective c ((S.cert B).a v) ≤ objective c ((S.cert C).a v) := by
  have ne : (room G P c v).Nonempty := ⟨_,S.feasible ⟨P,S.u.supp,S.u.inv⟩ v⟩
  obtain ⟨z,⟨box,sym,st,supp,inv,ok⟩,minimal⟩ := min_room ne
  let B : Move G := ⟨⟨z.1,box.1.1,sym,st⟩,supp,inv⟩
  have comp (y) : (S.cert B).a v y ≤ z.2 y := by
    have n : 0 ≤ z.2 y := box.1.2 y
    by_cases h : G.Adj v y
    · exact ((S.cert B).optimal v y h).min _ n (ok y h)
    · rw [(S.cert B).zero v y h]
      exact n
  exact ⟨B,fun C => (objective_mono c comp).trans (minimal _ (S.feasible C v))⟩

end Params

end Lovasz.Metric.Seven
end

end PartSevenBest

/- Lovasz.SevenDerivative -/
section PartSevenDerivative

/-! # First variation of the sum of squares of the excesses -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric.Seven

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P X Y : Weight V} {c d : ℝ}

def excess (c x : ℝ) : ℝ := max (x-4*c) 0

lemma upper (a b c t : ℝ) :
    excess c ((1-t)*a+t*b)^2 ≤ (excess c a + t*(b-a))^2 := by
  have e : a-4*c ≤ excess c a := le_max_left _ _
  by_cases h : (1-t)*a+t*b-4*c ≤ 0
  · rw [excess,max_eq_right h]
    simpa using sq_nonneg (excess c a+t*(b-a))
  · rw [excess,max_eq_left (le_of_not_ge h)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

lemma derivative (a b : V → ℝ)
    (best : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 →
      objective c a ≤ objective c (fun y => (1-t)*a y + t*b y)) :
    0 ≤ ∑ y, excess c (a y) * (b y-a y) := by
  let D := ∑ y, (b y-a y)^2
  let z := ∑ y, excess c (a y) * (b y-a y)
  have dn : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have tangent (t : ℝ) (tn : 0 ≤ t) (ts : t ≤ 1/2) : 0 ≤ 2*t*z+t^2*D := by
    have le : objective c a ≤ objective c a + 2*t*z+t^2*D := by
      refine (best t tn ts).trans ?_
      unfold objective z D
      rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro y _
      refine (upper (a y) (b y) c t).trans_eq ?_
      unfold excess
      ring
    linarith
  change 0 ≤ z
  by_contra! neg
  have pos : 0 < D+1 := by linarith
  let t := min (1/2) (-z/(D+1))
  have tp : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr neg) pos)
  have le : t*(D+1) ≤ -z := (le_div_iff₀ pos).mp (min_le_right _ _)
  have h : 2*z+t*D < 0 := by linarith
  linarith only [mul_neg_of_pos_of_neg tp h,tangent t tp.le (min_le_left _ _)]

end Lovasz.Metric.Seven
end

end PartSevenDerivative

/- Lovasz.SevenDirection -/
section PartSevenDirection

/-! # Moving toward any other invariant walk -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric.Seven

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P X Y : Weight V} {c d : ℝ}

def between (A B : Move G) {t : ℝ} (tn : 0 ≤ t) (ts : t ≤ 1/2) : Move G :=
  ⟨mix A.X B.X tn ts,mix_supp tn ts A.supp B.supp,mix_inv tn ts A.inv B.inv⟩

lemma same_walk (h : X.w = Y.w) : X = Y := by
  cases X
  cases Y
  congr

namespace Params
variable (S : Params G P d c) (A B : Move G)

lemma segment {t : ℝ} (tn : 0 ≤ t) (ts : t ≤ 1/2) :
    S.walk (between A B tn ts) = mix (S.walk A) (S.walk B) tn ts := by
  apply same_walk
  funext x y
  simp only [walk,between,mix]
  ring

lemma convex {t : ℝ} (tn : 0 ≤ t) (ts : t ≤ 1/2) (v y : V) :
    (S.cert (between A B tn ts)).a v y ≤ (1-t)*(S.cert A).a v y + t*(S.cert B).a v y := by
  have nn := add_nonneg (mul_nonneg (show 0 ≤ 1-t by linarith) ((S.cert A).nn v y))
    (mul_nonneg tn ((S.cert B).nn v y))
  by_cases h : G.Adj v y
  · apply ((S.cert (between A B tn ts)).optimal v y h).min _ nn
    rw [S.segment]
    exact mix_control tn ts ((S.cert A).optimal _ _ h) ((S.cert B).optimal _ _ h)
  · rw [(S.cert _).zero _ _ h]
    exact nn

theorem stationary (v : V) (best : ∀ C : Move G,
    objective c ((S.cert A).a v) ≤ objective c ((S.cert C).a v)) :
    0 ≤ ∑ y, excess c ((S.cert A).a v y) * ((S.cert B).a v y-(S.cert A).a v y) := by
  apply derivative
  intro t tn ts
  exact (best (between A B tn ts)).trans (objective_mono c (S.convex A B tn ts v))

lemma trace_direction (v : V) :
    (∑ y, A.X.w v y * (S.cert A).a v y) ≤ 4*c := by
  have le : c * (∑ y, A.X.w v y * (S.cert A).a v y) ≤
      2 * (∑ y, (S.walk A).w v y/2 * (S.cert A).a v y) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_le_sum
    intro y _
    have low : c*A.X.w v y ≤ (S.walk A).w v y := mix_lower S.pos.le S.small P A.X _ _
    linarith only [mul_le_mul_of_nonneg_right low ((S.cert A).nn v y)]
  apply le_of_mul_le_mul_left _ S.pos
  linarith only [le,S.trace A v]

end Params

end Lovasz.Metric.Seven
end

end PartSevenDirection

/- Lovasz.SevenExcess -/
section PartSevenExcess

/-! # Normalize the excess edge constants into a competing invariant walk -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric.Seven

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P X Y : Weight V} {c d : ℝ}

lemma excess_mul (c a : ℝ) : excess c a * a = excess c a * (4*c) + excess c a ^ 2 := by
  unfold excess
  rcases le_total (a-4*c) 0 with h|h
  · rw [max_eq_right h]
    ring
  · rw [max_eq_left h]
    ring

lemma improve {a b p : V → ℝ} {m : ℝ} (mp : 0 < m)
    (st : ∑ y, p y = 1) (id : ∀ y, m*p y = excess c (a y))
    (cap : (∑ y, p y * b y) ≤ 4*c) (y : V) (bad : 4*c < a y) :
    (∑ y, excess c (a y) * (b y-a y)) < 0 := by
  have pos : 0 < ∑ y, excess c (a y)^2 := by
    have h : 0 < excess c (a y) := (sub_pos.mpr bad).trans_le (le_max_left _ _)
    exact (sq_pos_of_pos h).trans_le
      (single_le_sum (f := fun y => excess c (a y)^2) (fun _ _ => sq_nonneg _) (mem_univ y))
  have eq : (∑ y, excess c (a y) * (b y-a y)) =
      m * ((∑ y, p y * b y) - (∑ y, p y) * (4*c)) - ∑ y, excess c (a y)^2 := by
    rw [sum_mul,← sum_sub_distrib,Finset.mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sub,mul_sub m,← mul_assoc m,← mul_assoc m,id,excess_mul]
    ring
  rw [eq,st,one_mul]
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos mp.le (sub_nonpos.mpr cap)).trans_lt pos)

namespace Params
variable (S : Params G P d c) (A B : Move G)

theorem direction (v : V) (y : V) (bad : 4*c < (S.cert A).a v y) :
    ∃ (B : Move G) (m : ℝ), 0 < m ∧ ∀ x, m*B.X.w v x = excess c ((S.cert A).a v x) := by
  let e := fun x z => excess c ((S.cert A).a x z)
  let m := ∑ z, e v z
  have non (x z) : 0 ≤ e x z := le_max_right _ _
  have pos : 0 < m := ((sub_pos.mpr bad).trans_le (le_max_left _ 0)).trans_le
    (single_le_sum (f := e v) (fun z _ => non _ z) (mem_univ y))
  have inv (σ : G ≃g G) (x z : V) : e (σ x) (σ z) = e x z := by
    unfold e
    rw [(S.cert A).inv (S.inv A) (S.inv A)]
  have total (x) : ∑ z, e x z = m := by
    obtain ⟨σ,h⟩ := S.vt x v
    exact Fintype.sum_equiv σ.toEquiv _ _ fun z => show e x z = e v (σ z) by rw [← h,inv]
  let w := fun x z => e x z / m
  have nn (x z) : 0 ≤ w x z := div_nonneg (non x z) pos.le
  have sym (x z) : w x z = w z x := by unfold w e; rw [(S.cert A).symm x z]
  have st (x) : ∑ z, w x z = 1 := by unfold w; simp only [div_eq_mul_inv,← sum_mul,total,mul_inv_cancel₀ pos.ne']
  refine ⟨⟨⟨w,nn,sym,st⟩,?_,?_⟩,m,pos,?_⟩
  · intro x z h
    change w x z = 0
    unfold w e excess
    rw [(S.cert A).zero x z h,max_eq_right (by linarith [S.pos] : 0-4*c ≤ 0),zero_div]
  · intro σ x z
    change w (σ x) (σ z) = w x z
    unfold w
    rw [inv]
  · intro x
    change m * (e v x / m) = e v x
    field_simp

end Params

end Lovasz.Metric.Seven
end

end PartSevenExcess

/- Lovasz.SevenMetric -/
section PartSevenMetric

/-! # The seventh draft's invariant metric with edge constant 4 / √d -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric.Seven

open SimpleGraph Orientation Weight Real
variable {V : Type} [Fintype V] {G : SimpleGraph V} {P X Y : Weight V} {c d : ℝ}

theorem Params.min_bound (S : Params G P d c) :
    ∃ A : Move G, ∀ x y, (S.cert A).a x y ≤ 4*c := by
  obtain ⟨v⟩ := S.graph.nonempty
  obtain ⟨A,best⟩ := S.best v
  have bound (y) : (S.cert A).a v y ≤ 4*c := by
    by_contra! bad
    obtain ⟨B,m,mp,norm⟩ := S.direction A v y bad
    have neg := improve mp (B.X.stochastic v) norm (S.trace_direction B v) y bad
    exact neg.not_ge (S.stationary A B v best)
  refine ⟨A,fun x y => ?_⟩
  obtain ⟨σ,h⟩ := S.vt x v
  have le := bound (σ y)
  rwa [← h,(S.cert A).inv (S.inv A) (S.inv A)] at le

def Low (G : SimpleGraph V) (d : ℝ) (W : Weight V) :=
  ∀ x y, G.Adj x y → ∀ f, (W.avg f x-W.avg f y)^2 ≤ 4*d^(-(1:ℝ)/2)*W.energy f

theorem metric (conn : G.Connected) (ht : VertexTransitive G)
    (u : Uniform G P d) (large : 4 ≤ d) :
    ∃ W : Weight V, Good G d W ∧ Blend P W d ∧ Low G d W := by
  let T := certificate conn u.supp u.positive u.supp.comm
  have dp := u.pos
  let c := d^(-(1:ℝ)/2)
  have cp : 0 < c := by unfold c; positivity
  have degree : 1/d = c^2 := by
    unfold c
    rw [pow_two,← Real.rpow_add dp,show -(1:ℝ)/2 + -1/2 = -1 by norm_num,
      Real.rpow_neg_one,one_div]
  have cs : c ≤ 1/2 := by
    have h : 1/d ≤ 1/4 := by rw [div_le_iff₀ dp]; linarith
    nlinarith only [h,degree]
  let S : Params G P d c := ⟨conn,ht,u,cp,cs,degree⟩
  obtain ⟨A,bound⟩ := S.min_bound
  let W := S.walk A
  have better : Low G d W := fun x y h f =>
    (((S.cert A).optimal x y h).bound f).trans
      (mul_le_mul_of_nonneg_right (bound x y) (W.energy_nonneg _))
  refine ⟨W,⟨S.supp A,mix_pos cp.le cs A.X u.positive,S.inv A,
    ?_,mix_cap cp.le cs u degree A.X,W.avg_error_sq,?_,?_⟩,⟨A.X,cp.le,cs,rfl⟩,better⟩
  · intro x y h
    have z := mix_ge cp.le cs P A.X x y
    rw [u.edge _ _ h] at z
    exact le_trans (le_of_eq (by ring)) z
  · intro x y h f
    have le : c ≤ d^(-(1:ℝ)/4) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact (better x y h f).trans
      (mul_le_mul_of_nonneg_right (show 4*c ≤ 1284*d^(-(1:ℝ)/4) by linarith only [le,cp]) (W.energy_nonneg f))
  · intro x y h f
    have z := uniform_raw u T ht h f
    have g : P.energy f ≤ 2*W.energy f := mix_energy cp.le cs P A.X f
    linarith only [z,g]

theorem regular_metric {k : ℕ} (conn : G.Connected) (ht : VertexTransitive G)
    (reg : Regular G k) (large : 4 ≤ k) :
    ∃ (P W : Weight V), Uniform G P k ∧ Good G k W ∧ Blend P W k ∧ Low G k W := by
  obtain ⟨P,u⟩ := uniform_exists reg (by omega)
  obtain ⟨W,w⟩ := metric conn ht u (by exact_mod_cast large)
  exact ⟨P,W,u,w⟩

end Lovasz.Metric.Seven
end

end PartSevenMetric

/- Lovasz.Hall -/
section PartHall

/-! # Hall's theorem for the active vertices of a fractional matching -/


open SimpleGraph
open scoped Classical
namespace Lovasz
variable {V : Type*} {G : SimpleGraph V}

/-- Fractional unit row and column sums imply the global Hall inequalities. -/
theorem hall_bound [Fintype V] (w : V → V → ℝ)
    (nonneg : ∀ x y, 0 ≤ w x y)
    (row : ∀ x, ∑ y, w x y = 1) (col : ∀ y, ∑ x, w x y = 1)
    (edge : ∀ x y, w x y ≠ 0 → G.Adj x y) (S : Set V) :
    S.ncard ≤ (⋃ x ∈ S, G.neighborSet x).ncard := by
  let T := ⋃ x ∈ S, G.neighborSet x
  let s := S.toFinset
  let t := T.toFinset
  have h : (s.card : ℝ) ≤ t.card := by
    calc
      (s.card : ℝ) = ∑ x ∈ s, ∑ y, w x y := by simp [row]
      _ = ∑ x ∈ s, ∑ y ∈ t, w x y := by
        apply Finset.sum_congr rfl
        intro x hx
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro y _ hy
        by_contra hxy
        exact hy (Set.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr
          ⟨Set.mem_toFinset.mp hx, edge x y hxy⟩⟩))
      _ = ∑ y ∈ t, ∑ x ∈ s, w x y := Finset.sum_comm
      _ ≤ ∑ y ∈ t, ∑ x, w x y := Finset.sum_le_sum fun y _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => nonneg x y)
      _ = t.card := by simp [col]
  have : s.card ≤ t.card := by exact_mod_cast h
  exact (Set.ncard_eq_toFinset_card' S).trans_le (this.trans_eq
    (Set.ncard_eq_toFinset_card' T).symm)

/-- The predicate R is read from the designated left side to the right side. -/
def Across (left : V → Prop) (R : V → V → Prop) (x y : V) : Prop :=
  (left x ∧ ¬left y ∧ R x y) ∨ (left y ∧ ¬left x ∧ R y x)

def MatchingOn (M : SimpleGraph V) (P : Set V) : Prop :=
  ∀ x, (M.neighborSet x).ncard = if x ∈ P then 1 else 0

lemma MatchingOn.mem [Finite V] {M : SimpleGraph V} {P : Set V} (h : MatchingOn M P)
    {x y : V} (e : M.Adj x y) : x ∈ P := by
  by_contra hn
  exact (Set.ncard_ne_zero_of_mem (show y ∈ M.neighborSet x from e)) (by simpa [hn] using h x)

lemma MatchingOn.exists_adj {M : SimpleGraph V} {P : Set V} (h : MatchingOn M P)
    {x : V} (hx : x ∈ P) : ∃ y, M.Adj x y :=
  Set.nonempty_of_ncard_ne_zero (s := M.neighborSet x) (by rw [h x]; simp [hx])

/-- A weighting is given only on the active vertices. -/
structure Fractional (G : SimpleGraph V) (P : Set V) [Fintype P]
    (left : V → Prop) (R : V → V → Prop) where
  w : P → P → ℝ
  nonneg : ∀ x y, 0 ≤ w x y
  symm : ∀ x y, w x y = w y x
  row : ∀ x, ∑ y, w x y = 1
  edge : ∀ x y, w x y ≠ 0 → G.Adj x y ∧ Across left R x y

/-- Round a fractional matching, retaining the side and order restrictions.
All vertices outside P are isolated in the resulting spanning graph. -/
theorem Fractional.round {P : Set V} [Fintype P] {left : V → Prop} {R : V → V → Prop}
    (F : Fractional G P left R) :
    ∃ M : SimpleGraph V, M ≤ G ∧ MatchingOn M P ∧ ∀ x y, M.Adj x y → Across left R x y := by
  let K : SimpleGraph P :=
    { Adj := fun x y => F.w x y ≠ 0
      symm := ⟨fun x y h => by rw [F.symm]; exact h⟩
      loopless := ⟨fun x h => (F.edge x x h).1.ne rfl⟩ }
  have bip : K.IsBipartiteWith {x | left x} {x | ¬ left x} := by
    refine ⟨Set.disjoint_left.mpr (fun _ a b => b a), ?_⟩
    intro x y e
    rcases (F.edge x y e).2 with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr ⟨h.2.1, h.1⟩
  have col (y : P) : ∑ x, F.w x y = 1 := by
    rw [← F.row y]
    exact Finset.sum_congr rfl fun x _ => F.symm x y
  obtain ⟨m, pm⟩ := exists_isPerfectMatching_of_forall_ncard_le bip
    (hall_bound F.w F.nonneg F.row col (fun _ _ h => h))
  let emb : P ↪ V := Function.Embedding.subtype _
  let M := m.spanningCoe.map emb
  have valid (x y : V) (e : M.Adj x y) : G.Adj x y ∧ Across left R x y := by
    obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj emb m.spanningCoe x y).mp e
    exact F.edge a b (m.spanningCoe_le hab)
  refine ⟨M, fun x y e => (valid x y e).1, ?_, fun x y e => (valid x y e).2⟩
  intro x
  by_cases hx : x ∈ P
  · let u : P := ⟨x, hx⟩
    rw [ite_eq_left hx]
    change (m.spanningCoe.map emb |>.neighborSet (emb u)).ncard = 1
    rw [neighborSet_map, Set.ncard_image_of_injective _ emb.injective]
    obtain ⟨y, hy, unique⟩ := Subgraph.isPerfectMatching_iff.mp pm u
    refine Set.ncard_eq_one.mpr ⟨y, ?_⟩
    ext z
    exact ⟨fun hz => unique z hz, fun hz => (Set.mem_singleton_iff.mp hz).symm ▸ hy⟩
  · have eq : M.neighborSet x = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y e
      obtain ⟨a, b, _, he, _⟩ := (map_adj emb m.spanningCoe x y).mp e
      exact hx (he ▸ a.property)
    simp [eq, hx]

end Lovasz

end PartHall

/- Lovasz.Ordered -/
section PartOrdered

/-! # The two ordered matchings at the end of Section 5 -/


open SimpleGraph
open scoped Classical
namespace Lovasz

variable {V : Type*} {G K M N : SimpleGraph V} {U R : Set V}

noncomputable def needed (U R : Set V) (x : V) : ℕ :=
  if x ∈ U then 2 else if x ∈ R then 1 else 0

/-- A path system on the unused vertices U and roots R. Degree two on U,
degree one on R, and reachability of R exclude every closed component. -/
structure RootCover (K : SimpleGraph V) (U R : Set V) where
  paths : SimpleGraph V
  allowed : paths ≤ K
  degree : ∀ x, (paths.neighborSet x).ncard = needed U R x
  escapes : ∀ x ∈ U, ∃ y ∈ R, paths.Reachable x y

lemma degree_sup [Finite V] (hd : ∀ x y, M.Adj x y → ¬ N.Adj x y) (x : V) :
    ((M ⊔ N).neighborSet x).ncard = (M.neighborSet x).ncard + (N.neighborSet x).ncard := by
  change (M.neighborSet x ∪ N.neighborSet x).ncard = _
  exact Set.ncard_union_eq (Set.disjoint_left.mpr fun y => hd x y)

def Forward (R : Set V) (idx : V → ℕ) (x y : V) : Prop :=
  x ∈ R ∨ y ∈ R ∨ idx x < idx y

section
variable [Finite V] {left : V → Prop} {idx : V → ℕ}
    (sep : Disjoint U R)
    (m : MatchingOn M U) (n : MatchingOn N (U ∪ R))
    (same : ∀ x y, M.Adj x y → Across left (fun i j => idx i = idx j) x y)
    (next : ∀ x y, N.Adj x y → Across left (Forward R idx) x y)

include sep m same next in
theorem ordered_disjoint (x y : V) (e : M.Adj x y) : ¬ N.Adj x y := by
  intro h
  have hx := Set.disjoint_left.mp sep (m.mem e)
  have hy := Set.disjoint_left.mp sep (m.mem e.symm)
  have h₁ := same x y e
  have h₂ := next x y h
  unfold Across Forward at *
  rcases h₁ with ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;>
    rcases h₂ with ⟨_, _, hn⟩ | ⟨_, _, hn⟩ <;> simp [hx, hy, eq] at hn

include sep m n same next in
theorem ordered_escape (x : V) (hx : x ∈ U) :
    ∃ y ∈ R, (M ⊔ N).Reachable x y := by
  let C := {y | y ∈ U ∧ (M ⊔ N).Reachable x y}
  obtain ⟨y, hy, maxY⟩ := Set.exists_max_image C idx (Set.toFinite _) ⟨x, hx, .rfl⟩
  have leftMax : ∃ a ∈ C, left a ∧ idx a = idx y := by
    by_cases ly : left y
    · exact ⟨y, hy, ly, rfl⟩
    obtain ⟨a, ha⟩ := m.exists_adj hy.1
    have reach := hy.2.trans (ha.reachable.mono (le_sup_left : M ≤ M ⊔ N))
    rcases same y a ha with q | q
    · exact False.elim (ly q.1)
    · exact ⟨a, ⟨m.mem ha.symm, reach⟩, q.1, q.2.2⟩
  obtain ⟨a, ha, la, eq⟩ := leftMax
  obtain ⟨b, hb⟩ := n.exists_adj (Or.inl ha.1)
  have reach := ha.2.trans (hb.reachable.mono (le_sup_right : N ≤ M ⊔ N))
  by_cases br : b ∈ R
  · exact ⟨b, br, reach⟩
  have bu : b ∈ U := Or.resolve_right (n.mem hb.symm) br
  have bn := maxY b ⟨bu, reach⟩
  rcases next a b hb with ⟨_, _, ar | rb | lt⟩ | ⟨_, nl, _⟩
  · exact False.elim (Set.disjoint_left.mp sep ha.1 ar)
  · exact False.elim (br rb)
  · exact False.elim (lt.not_ge (bn.trans_eq eq.symm))
  · exact False.elim (nl la)

include sep m n same next in
theorem ordered_cover (hM : M ≤ K) (hN : N ≤ K) : Nonempty (RootCover K U R) := by
  refine ⟨⟨M ⊔ N, sup_le hM hN, ?_, ordered_escape sep m n same next⟩⟩
  intro x
  rw [degree_sup (ordered_disjoint sep m same next), m x, n x]
  by_cases hx : x ∈ U <;> by_cases hr : x ∈ R <;> simp [needed, hx, hr]

end

/-- Once one location per original has been fixed and exact margins
restored, no extra acyclicity property of the rounding is needed. -/
theorem cover_from_margins [Fintype V] (sep : Disjoint U R) (left : V → Prop)
    (idx : V → ℕ) (first : Fractional K U left (fun i j => idx i = idx j))
    (second : Fractional K (U ∪ R) left (Forward R idx)) :
    Nonempty (RootCover K U R) := by
  obtain ⟨M, hm, m, same⟩ := first.round
  obtain ⟨N, hn, n, next⟩ := second.round
  exact ordered_cover sep m n same next hm hn

end Lovasz

end PartOrdered

/- Lovasz.Network -/
section PartNetwork

/-!
# Joining the cycles in both branches

The exterior consists of the exit paths and the paths pairing access
terminals, after expanding any contracted paths and projecting to G.
Exterior edges stay fixed throughout the proof.
-/


open SimpleGraph
open scoped Classical

namespace Lovasz
variable {V I : Type*} {G : SimpleGraph V}

/-- Two switches are linked if the exterior connects vertices of their sites.
Only the links from exit paths are needed to establish connectivity. -/
def Linked (S : I → Switch G) (E : SimpleGraph V) (i j : I) : Prop :=
  ∃ x ∈ (S i).site, ∃ y ∈ (S j).site, E.Reachable x y

/-- Local conditions on the exterior and its connections to the switches.
These do not require a choice of switch states or a connected 2-factor. -/
structure Network (G : SimpleGraph V) (I : Type*) where
  sw : I → Switch G
  ext : SimpleGraph V
  ext_le : ext ≤ G
  disjoint : ∀ i j x, x ∈ (sw i).site → x ∈ (sw j).site → i = j
  edge_disjoint : ∀ i b x y, ext.Adj x y → ¬ ((sw i).state b).Adj x y
  on_site : ∀ i x, x ∈ (sw i).site →
    (ext.neighborSet x).ncard = if (sw i).terminal x then 1 else 0
  off_site : ∀ x, (∀ i, x ∉ (sw i).site) → (ext.neighborSet x).ncard = 2
  meets : ∀ x, ∃ i, ∃ y ∈ (sw i).site, ext.Reachable x y
  links : ∀ i j, Relation.ReflTransGen (Linked sw ext) i j

namespace Network
variable (N : Network G I)

def factor (s : I → Bool) := N.ext ⊔ ⨆ i, (N.sw i).state (s i)

lemma factor_le (s : I → Bool) : N.factor s ≤ G :=
  sup_le N.ext_le (iSup_le fun i => (N.sw i).state_le _)

lemma ext_le_factor (s : I → Bool) : N.ext ≤ N.factor s := le_sup_left

lemma state_le_factor (s : I → Bool) (i : I) :
    (N.sw i).state (s i) ≤ N.factor s :=
  le_sup_of_le_right (le_iSup (fun j => (N.sw j).state (s j)) i)

lemma adj_iff (s : I → Bool) (x y : V) :
    (N.factor s).Adj x y ↔ N.ext.Adj x y ∨ ∃ i, ((N.sw i).state (s i)).Adj x y := by
  simp only [factor, sup_adj, iSup_adj]

/-- The degree calculation includes internal vertices whose role changes
between the two decompositions of a switch. -/
theorem regular [Finite V] (s : I → Bool) : Regular (N.factor s) 2 := by
  intro x
  by_cases h : ∃ i, x ∈ (N.sw i).site
  · obtain ⟨i, hi⟩ := h
    have eq : (N.factor s).neighborSet x =
        N.ext.neighborSet x ∪ ((N.sw i).state (s i)).neighborSet x := by
      ext y
      rw [mem_neighborSet, N.adj_iff]
      constructor
      · rintro (hxy | ⟨j, hj⟩)
        · exact Or.inl hxy
        · have hji := N.disjoint j i x ((N.sw j).mem_of_adj hj) hi
          subst j
          exact Or.inr hj
      · exact Or.imp id (fun e => ⟨i, e⟩)
    have hd : Disjoint (N.ext.neighborSet x) (((N.sw i).state (s i)).neighborSet x) :=
      Set.disjoint_left.mpr fun y hy => N.edge_disjoint i _ x y hy
    rw [eq, Set.ncard_union_eq hd, N.on_site i x hi, (N.sw i).degree _ hi]
    split <;> rfl
  · have eq : (N.factor s).neighborSet x = N.ext.neighborSet x := by
      ext y
      rw [mem_neighborSet, N.adj_iff, mem_neighborSet]
      exact or_iff_left (fun ⟨i, hi⟩ => h ⟨i, (N.sw i).mem_of_adj hi⟩)
    rw [eq]
    exact N.off_site x (not_exists.mp h)

private lemma keep_exterior {s t : I → Bool} {i : I} (same : ∀ j, j ≠ i → t j = s j) :
    N.factor s \ (N.sw i).state (s i) ≤ N.factor t := by
  intro x y e
  rcases (N.adj_iff s x y).mp e.1 with ex | ⟨j, hj⟩
  · exact N.ext_le_factor t ex
  by_cases hji : j = i
  · subst j
    exact False.elim (e.2 hj)
  · apply N.state_le_factor t j
    rwa [same j hji]

/-- A flip at a split switch coarsens the partition into components
strictly. In particular it cannot disconnect some other part of a cycle. -/
theorem improve [Finite V] (s : I → Bool) (i : I)
    (split : ¬ (N.factor s).Reachable (N.sw i).a (N.sw i).d) :
    ∃ t, (N.factor s).Reachable ≤ (N.factor t).Reachable ∧
      (N.factor t).Reachable (N.sw i).a (N.sw i).d := by
  let t := Function.update s i (!(s i))
  have keep : N.factor s \ (N.sw i).state (s i) ≤ N.factor t :=
    N.keep_exterior fun j h => Function.update_of_ne h _ _
  have newState : (N.sw i).state (!(s i)) ≤ N.factor t := by
    simpa [t] using N.state_le_factor t i
  have join := (N.sw i).join_flip (N.regular s).cycles (N.state_le_factor s i)
    split keep newState
  refine ⟨t, ?_, join⟩
  intro u v h
  apply lift_reachable h
  intro x y _ e
  by_cases hxy : ((N.sw i).state (s i)).Adj x y
  · have rx := (N.sw i).reach_site newState join ((N.sw i).mem_of_adj hxy)
    have ry := (N.sw i).reach_site newState join ((N.sw i).mem_of_adj hxy.symm)
    exact rx.symm.trans ry
  · exact (keep ⟨e, hxy⟩).reachable

theorem connected_of_joined [Nonempty V] (s : I → Bool)
    (joined : ∀ i, (N.factor s).Reachable (N.sw i).a (N.sw i).d) :
    (N.factor s).Connected := by
  have within (i : I) (x : V) (hx : x ∈ (N.sw i).site) :=
    (N.sw i).reach_site (N.state_le_factor s i) (joined i) hx
  have across (i j : I) : (N.factor s).Reachable (N.sw i).a (N.sw j).a := by
    have chain := N.links i j
    induction chain with
    | refl => exact .rfl
    | @tail k l _ link ih =>
      obtain ⟨x, hx, y, hy, ex⟩ := link
      exact ih.trans ((within k x hx).trans
        ((ex.mono (N.ext_le_factor s)).trans (within l y hy).symm))
  refine ⟨?_⟩
  intro u v
  obtain ⟨i, x, hx, hu⟩ := N.meets u
  obtain ⟨j, y, hy, hv⟩ := N.meets v
  have r := (hu.mono (N.ext_le_factor s)).trans (within i x hx).symm
  have q := (hv.mono (N.ext_le_factor s)).trans (within j y hy).symm
  exact r.trans ((across i j).trans q.symm)

/-- Maximize the reachability relation by inclusion. The improvement lemma
forbids a split switch in such a state. -/
theorem connected_factor [Finite V] [Nonempty V] [Finite I] :
    ∃ s, (N.factor s).Connected := by
  obtain ⟨s, _, maximal⟩ := Set.Finite.exists_maximalFor
    (fun s => (N.factor s).Reachable) Set.univ Set.finite_univ
    ⟨fun _ => false, Set.mem_univ _⟩
  refine ⟨s, N.connected_of_joined s ?_⟩
  intro i
  by_contra split
  obtain ⟨t, larger, join⟩ := N.improve s i split
  exact split (maximal (Set.mem_univ t) larger _ _ join)

/-- Final cycle-merging argument of Sections 5 and 17. -/
theorem hasTour [Fintype V] [Nonempty V] [Finite I] (N : Network G I) :
    HasTour G := by
  obtain ⟨s, hs⟩ := N.connected_factor
  exact tour_of_connected_two_factor (N.factor_le s) (N.regular s) hs

end Network
end Lovasz

end PartNetwork

/- Lovasz.Assembly -/
section PartAssembly

/-!
# Completing the fixed exit and access paths

A frame reserves a graph K for the complementary paths. It describes which
vertices still need two edges, which roots need one edge, and which vertices
have already received all their exterior edges. This also permits an access
consisting of the reserved edge at the exceptional vertex in odd order.
-/


open SimpleGraph
open scoped Classical
namespace Lovasz
variable {V I : Type*} {G : SimpleGraph V}

structure Frame (G : SimpleGraph V) (I : Type*) where
  sw : I → Switch G
  fixed : SimpleGraph V
  K : SimpleGraph V
  unused : Set V
  roots : Set V
  separate : Disjoint unused roots
  fixed_le : fixed ≤ G
  K_le : K ≤ G
  sites : ∀ i j x, x ∈ (sw i).site → x ∈ (sw j).site → i = j
  avoid : ∀ i b x y, (fixed ⊔ K).Adj x y → ¬ ((sw i).state b).Adj x y
  distinct : ∀ x y, fixed.Adj x y → ¬ K.Adj x y
  on_site : ∀ i x, x ∈ (sw i).site →
    (fixed.neighborSet x).ncard + needed unused roots x = if (sw i).terminal x then 1 else 0
  off_site : ∀ x, (∀ i, x ∉ (sw i).site) →
    (fixed.neighborSet x).ncard + needed unused roots x = 2
  access : ∀ x, x ∉ unused → ∃ i, ∃ y ∈ (sw i).site, fixed.Reachable x y
  exits : ∀ i j, Relation.ReflTransGen (Linked sw fixed) i j

namespace Frame
variable (F : Frame G I)

/-- Any pairing is allowed, provided it spans the unused vertices by paths. -/
def complete [Finite V] (C : RootCover F.K F.unused F.roots) : Network G I where
  sw := F.sw
  ext := F.fixed ⊔ C.paths
  ext_le := sup_le F.fixed_le (C.allowed.trans F.K_le)
  disjoint := F.sites
  edge_disjoint i b x y e := F.avoid i b x y (sup_le_sup_left C.allowed F.fixed e)
  on_site i x hx := by
    rw [degree_sup (fun u v h e => F.distinct u v h (C.allowed e)), C.degree]
    exact F.on_site i x hx
  off_site x hx := by
    rw [degree_sup (fun u v h e => F.distinct u v h (C.allowed e)), C.degree]
    exact F.off_site x hx
  meets x := by
    by_cases hx : x ∈ F.unused
    · obtain ⟨r, hr, hxr⟩ := C.escapes x hx
      obtain ⟨i, y, hy, hry⟩ := F.access r (F.separate.notMem_of_mem_right hr)
      exact ⟨i, y, hy, (hxr.mono le_sup_right).trans (hry.mono le_sup_left)⟩
    · obtain ⟨i, y, hy, hxy⟩ := F.access x hx
      exact ⟨i, y, hy, hxy.mono le_sup_left⟩
  links i j := by
    have chain := F.exits i j
    induction chain with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨x, hx, y, hy, path⟩ := h
      exact ih.tail ⟨x, hx, y, hy, path.mono le_sup_left⟩

/-- Full deterministic conclusion of Section 5 from the two fractional
systems on the retained copies, after identifying them with originals. -/
theorem from_margins [Fintype V] (left : V → Prop) (idx : V → ℕ)
    (first : Fractional F.K F.unused left (fun i j => idx i = idx j))
    (second : Fractional F.K (F.unused ∪ F.roots) left (Forward F.roots idx)) :
    Nonempty (Network G I) := by
  obtain ⟨C⟩ := cover_from_margins F.separate left idx first second
  exact ⟨F.complete C⟩

theorem tour_of_margins [Fintype V] [Nonempty V] [Finite I] (left : V → Prop) (idx : V → ℕ)
    (first : Fractional F.K F.unused left (fun i j => idx i = idx j))
    (second : Fractional F.K (F.unused ∪ F.roots) left (Forward F.roots idx)) :
    HasTour G := by
  obtain ⟨N⟩ := F.from_margins left idx first second
  exact N.hasTour

end Frame
end Lovasz

end PartAssembly

/- Lovasz.ProjectForest -/
section PartProjectForest

/-! # From acyclic degree data on selected locations to a projected root cover -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six

open Real Lovasz.Simplified Lovasz.Unified
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

structure Forest (H : SimpleGraph W) (U Q : Set W) where
  paths : SimpleGraph W
  allowed : paths ≤ H
  degree : ∀ x, (paths.neighborSet x).ncard = needed U Q x
  acyclic : paths.IsAcyclic

variable {U Q : Set W} (C : Forest H U Q)

lemma Forest.active (C : Forest H U Q) {x y : W} (e : C.paths.Adj x y) : x ∈ U ∪ Q := by
  have pos := (Set.ncard_pos (Set.toFinite (C.paths.neighborSet x))).mpr ⟨y,e⟩
  rw [C.degree,needed] at pos
  by_contra miss
  have hu : x ∉ U := fun h => miss (Or.inl h)
  have hq : x ∉ Q := fun h => miss (Or.inr h)
  simp [hu,hq] at pos

/-- A component without a root would be a finite graph of minimum degree two. -/
theorem Forest.escapes (C : Forest H U Q) (x : W) (hx : x ∈ U) :
    ∃ y ∈ Q, C.paths.Reachable x y := by
  by_contra! miss
  let S := {v | C.paths.Reachable x v}
  have inside (v : S) : v.val ∈ U := by
    have reach : C.paths.Reachable x v.val := v.property
    have no : v.val ∉ Q := fun q => miss _ q reach
    rcases reach with ⟨p⟩
    by_cases same : v.val = x
    · exact same.symm ▸ hx
    exact (C.active (p.reverse.adj_snd (Walk.not_nil_of_ne same))).resolve_right no
  have two : Regular (C.paths.induce S) 2 := by
    intro v
    have eq : (Subtype.val : S → W) '' (C.paths.induce S).neighborSet v =
        C.paths.neighborSet v.val := by
      ext u
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ht
      · intro e
        have reach : C.paths.Reachable x v.val := v.property
        exact ⟨⟨u,reach.trans (Adj.reachable e)⟩,e,rfl⟩
    rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun v => v ∈ S)),eq,
      C.degree,needed,ite_eq_left (inside v)]
  have ne : Nonempty S := ⟨⟨x,Reachable.rfl⟩⟩
  have many := two.edge_count
  have bad := (C.acyclic.induce S).ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card] at bad
  omega

omit [Fintype V] in
/-- The allowed graph at the original vertices may contain extra edges. -/
theorem project_cover (C : Forest H U Q) (f : W ↪ V)
    (ok : ∀ x ∈ U ∪ Q, ∀ y ∈ U ∪ Q, H.Adj x y → G.Adj (f x) (f y)) :
    Nonempty (RootCover G (f '' U) (f '' Q)) := by
  let P := C.paths.map f
  let g : C.paths →g P := ⟨f,fun e => map_adj_apply.mpr e⟩
  refine ⟨⟨P,?_,?_,?_⟩⟩
  · intro x y h
    obtain ⟨u,v,e,rfl,rfl⟩ := (SimpleGraph.map_adj f C.paths x y).mp h
    exact ok u (C.active e) v (C.active e.symm) (C.allowed e)
  · intro x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨v,rfl⟩ := hx
      unfold P
      rw [neighborSet_map,Set.ncard_image_of_injective _ f.injective,C.degree]
      simp only [needed,f.injective.mem_set_image]
    · have empty : P.neighborSet x = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun y h => ?_
        obtain ⟨u,_,_,e,_⟩ := (SimpleGraph.map_adj f C.paths x y).mp h
        exact hx ⟨u,e⟩
      have miss (A : Set W) : x ∉ f '' A := fun h => hx (Set.image_subset_range _ _ h)
      simp [empty,needed,miss]
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨u,hu,e⟩ := C.escapes v hv
    exact ⟨f u,Set.mem_image_of_mem f hu,e.map g⟩

end Lovasz.Six
end

end PartProjectForest

/- Lovasz.NormScale -/
section PartNormScale

/-! # Numerical absorption of the two lifts and the change of weighting -/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Metric

open Lovasz.Unified Real Filter

lemma log_scale_upper {d : ℕ} (dp : 1 ≤ d) :
    log (scale d) ≤ (log (d:ℝ))^((1:ℝ)/10) + 1 := by
  let a := (log (d:ℝ))^((1:ℝ)/10)
  have hn : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast dp)
  have an : 0 ≤ a := Real.rpow_nonneg hn _
  have cap : scale d ≤ exp a+1 := (Nat.ceil_lt_add_one (exp_pos a).le).le
  have le : scale d ≤ exp (a+1) := by
    rw [exp_add]
    have b := Real.add_one_le_exp 1
    have h := Real.add_one_le_exp a
    nlinarith only [an,cap,h,mul_le_mul_of_nonneg_left b (exp_pos a).le]
  exact (Real.log_le_log (scale_pos d) le).trans_eq (Real.log_exp _)

theorem scale_slower (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C * log (scale d) ≤ log (d:ℝ) := by
  have inner : Tendsto (fun d : ℕ => log (d : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have grow := (tendsto_rpow_atTop (show (0:ℝ) < 1/10 by norm_num)).comp inner
  filter_upwards [grow.eventually (eventually_ge_atTop (max 1 (2*|C|))),
    eventually_ge_atTop 1,scale_grows.eventually (eventually_ge_atTop 1)] with d le dp big
  let a := (log (d:ℝ))^((1:ℝ)/10)
  change max 1 (2*|C|) ≤ a at le
  obtain ⟨a1,ac⟩ := max_le_iff.mp le
  have hn : 0 ≤ log (d:ℝ) := log_nonneg (by exact_mod_cast dp)
  have eq : a^10 = log (d:ℝ) := by
    unfold a
    rw [← Real.rpow_mul_natCast hn]
    norm_num
  calc
    _ ≤ |C| * log (scale d) := mul_le_mul_of_nonneg_right (le_abs_self C) (log_nonneg big)
    _ ≤ |C| * (a+1) := mul_le_mul_of_nonneg_left (log_scale_upper dp) (abs_nonneg _)
    _ ≤ a^2 := by nlinarith only [mul_le_mul_of_nonneg_left a1 (abs_nonneg C),
        mul_le_mul_of_nonneg_right ac (by linarith : 0 ≤ a)]
    _ ≤ a^10 := pow_le_pow_right₀ a1 (by norm_num)
    _ = _ := eq

theorem norm_scale : ∀ᶠ d : ℕ in atTop,
    6/(scale d)^500+(d:ℝ)^(-(1:ℝ)/2) ≤ 1/(scale d)^490 := by
  filter_upwards [scale_slower 1000, Unified.eventually_large] with d h large
  have sp := scale_pos d
  have dp : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt large.2.2)
  have basic : (scale d)^500 ≤ (d:ℝ)^((1:ℝ)/2) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,Real.log_rpow dp]
    norm_num
    linarith only [h]
  have slack : 7 ≤ (scale d)^10 :=
    le_trans (by norm_num : (7:ℝ) ≤ 2^10) (pow_le_pow_left₀ (by norm_num) large.1 _)
  have r : (d:ℝ)^(-(1:ℝ)/2) ≤ 1/(scale d)^500 := by
    rw [neg_div,Real.rpow_neg dp.le,← one_div]
    exact one_div_le_one_div_of_le (by positivity) basic
  refine (add_le_add le_rfl r).trans ?_
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (scale d)^500 = (scale d)^10*(scale d)^490 := by rw [← pow_add]
  rw [one_mul,e,show (6:ℝ)+1 = 7 by norm_num]
  exact mul_le_mul_of_nonneg_right slack (by positivity)

end Lovasz.Metric
end

end PartNormScale

/- Lovasz.SixRoots -/
section PartSixRoots

/-! # Small signed charge of two special roots, lines 1644–1646 -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six

open Real Lovasz.Simplified Lovasz.Unified
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

open Filter Lovasz.Orientation

def priceAt (d m : ℕ) := 1 / scale d ^ m

theorem root_scale : ∀ᶠ d : ℕ in atTop,
    256 * (2 * (d:ℝ)^(-(1:ℝ)/2)) + 2 / (d:ℝ)^((1:ℝ)/5) ≤ priceAt d 90 := by
  filter_upwards [Metric.scale_slower 500, Unified.eventually_large] with d logd large
  have sp := scale_pos d
  have dp : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt large.2.2)
  have big : 1 ≤ (d:ℝ) := by exact_mod_cast large.2.2.le
  have base : (scale d)^100 ≤ (d:ℝ)^((1:ℝ)/5) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,Real.log_rpow dp]
    norm_num
    linarith only [logd]
  have c : (d:ℝ)^(-(1:ℝ)/2) ≤ 1/(scale d)^100 := by
    rw [neg_div,Real.rpow_neg dp.le,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (base.trans
      (Real.rpow_le_rpow_of_exponent_le big (by norm_num)))
  have small := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by positivity) base
  have slack : 514 ≤ (scale d)^10 :=
    le_trans (by norm_num : (514:ℝ) ≤ 2^10) (pow_le_pow_left₀ (by norm_num) large.1 _)
  have bound : 514 / (scale d)^100 ≤ priceAt d 90 := by
    unfold priceAt
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show (scale d)^100 = (scale d)^10*(scale d)^90 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right slack (by positivity)
  have eq : 514 / (scale d)^100 = 512 * (1/(scale d)^100) + 2/(scale d)^100 := by ring
  linarith only [bound,eq,small,c]

variable {R : Weight V}

def RootDiff (R : Weight V) (d : ℕ) :=
  ∀ F, Binary F → ∀ x y, |R.avg F x - R.avg F y| ≤ priceAt d 90 * R.energy F

theorem metric_roots : ∀ᶠ d : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → VertexTransitive G → Regular G d →
    ∃ R : Weight V, Metric.Good G (d:ℝ) R ∧ RootDiff R d := by
  filter_upwards [Metric.metric_tiny,root_scale,eventually_gt_atTop 0]
    with d metric cap dp V ft G conn vt reg
  obtain ⟨R,w,tiny⟩ := metric V G conn vt reg
  refine ⟨R,w,?_⟩
  intro F bin x y
  let h (u : V) := R.w x u - R.w y u
  have bal : ∑ u, h u = 0 := by simp [h,sum_sub_distrib,R.stochastic]
  have point (u : V) : |h u| ≤ 2 * (d:ℝ)^(-(1:ℝ)/2) := by
    unfold h
    exact abs_le.mpr ⟨by linarith [w.cap y u,R.nn x u],by linarith [w.cap x u,R.nn y u]⟩
  have l1 : ∑ u, |h u| ≤ 2 := by
    have le (u : V) : |h u| ≤ R.w x u + R.w y u := by
      unfold h
      simpa [abs_of_nonneg (R.nn x u),abs_of_nonneg (R.nn y u)] using
        abs_sub (R.w x u) (R.w y u)
    refine (sum_le_sum (s := univ) (fun u _ => le u)).trans ?_
    rw [sum_add_distrib,R.stochastic,R.stochastic]
    norm_num
  have test := tiny F bin h bal _ (by positivity) point
  have eval : ∑ u, h u * F u = R.avg F x - R.avg F y := by
    simp only [h,sub_mul,sum_sub_distrib,Weight.avg]
  rw [eval] at test
  exact test.trans (mul_le_mul_of_nonneg_right
    ((add_le_add le_rfl (div_le_div_of_nonneg_right l1 (by positivity))).trans cap)
    (R.energy_nonneg F))

end Lovasz.Six
end

end PartSixRoots

/- Lovasz.SpecialRoots -/
section PartSpecialRoots

/-! # Deleting the network, with two roots of degree one

The vertex type here is the selected set A. Keep its old edge indexing and
give removed edges weight zero. The analytical estimates on binary extensions
are hypotheses. Their consequences for signed degrees are proved below.
-/


noncomputable section
open Finset
open scoped Classical
namespace Lovasz.Orientation

variable {V E : Type*} [Fintype V] [Fintype E] (A : Orientation V E)

def kept (Z : Set V) (x : V) : ℝ := if x ∈ Z then 0 else 1
def chargeSet (σ : V → ℝ) (Z : Set V) (f : V → ℝ) :=
  ∑ x, if x ∈ Z then σ x * f x else 0

/-- Both special roots are subtracted from the degree-two profile. -/
def specialDegrees (Z : Set V) (p n : V) (D : E → ℝ) : Prop :=
  ∀ x, A.mass D x = (if x ∈ Z then 2 else 0) -
    (if x = p then 1 else 0) - (if x = n then 1 else 0)

lemma special_charge {σ : V → ℝ} (sh : A.Shores σ)
    (Z : Set V) (p n : V) (plus : σ p = 1) (minus : σ n = -1)
    (D : E → ℝ) (two : specialDegrees A Z p n D) (g : V → ℝ) :
    ∑ x, A.div D x * g x = 2 * chargeSet σ Z g - (g p - g n) := by
  have eq (x : V) : A.div D x * g x =
      2 * (if x ∈ Z then σ x * g x else 0) -
        (if x = p then σ p * g p else 0) - (if x = n then σ n * g n else 0) := by
    rw [A.div_mass sh,two]
    split_ifs <;> subst_vars <;> ring
  simp only [eq,sum_sub_distrib,← Finset.mul_sum,sum_ite_eq',mem_univ,ite_true,plus,minus,
    chargeSet]
  ring

theorem special_balance {σ : V → ℝ} (sh : A.Shores σ)
    (Z : Set V) (p n : V) (plus : σ p = 1) (minus : σ n = -1)
    (D : E → ℝ) (two : specialDegrees A Z p n D) :
    chargeSet σ Z (fun _ => 1) = 0 := by
  have eq := A.special_charge sh Z p n plus minus D two (fun _ => 1)
  simp only [mul_one,A.sum_div] at eq
  linarith

theorem special_cut {σ : V → ℝ} (sh : A.Shores σ)
    (Z : Set V) (p n : V) (plus : σ p = 1) (minus : σ n = -1)
    (D : E → ℝ) (dn : ∀ e, 0 ≤ D e) (two : specialDegrees A Z p n D)
    (g : V → ℝ) (gbin : Binary g) :
    2 * |chargeSet σ Z g| ≤ A.energy D g + |g p - g n| := by
  have tmp := A.cuts_of_flow D D (fun e => (abs_of_nonneg (dn e)).le) g gbin
  rw [A.special_charge sh Z p n plus minus D two] at tmp
  have tri := abs_sub_le (2 * chargeSet σ Z g) (g p - g n) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at tri
  exact tri.trans (add_le_add tmp le_rfl)

/-- Apply the signed cut criterion to the undeleted vertices using the
extension estimates, including the discrepancy of the two roots. -/
theorem special_correction {σ : V → ℝ} (sh : A.Shores σ)
    (Z : Set V) (p n : V) (plus : σ p = 1) (minus : σ n = -1) (T K D : E → ℝ)
    (row : ∀ x, A.mass T x = 1) (kn : ∀ e, 0 ≤ K e) (sub : ∀ e, K e ≤ T e)
    (removed : ∀ x ∈ Z, A.mass K x = 0)
    (dn : ∀ e, 0 ≤ D e) (two : specialDegrees A Z p n D)
    {a b c : ℝ} (nonneg : 0 ≤ a+b+c) (small : a+b+c < 1)
    (est : ∀ f, Binary f → ∃ g, Binary g ∧ (∀ x, x ∉ Z → g x = f x) ∧
      A.energy (T-K) g ≤ a * A.energy K f ∧
      A.energy D g ≤ 2*b * A.energy K f ∧
      |g p - g n| ≤ 2*c * A.energy K f) :
    ∃ H : E → ℝ, A.mass H = kept Z ∧
      (∀ e, (1-(a+b+c))*K e ≤ H e ∧ H e ≤ (1+(a+b+c))*K e) ∧
      (∀ e, 0 ≤ H e) ∧ (∀ e, 0 < H e ↔ 0 < K e) := by
  apply A.correct_degrees sh K (kept Z) kn nonneg small
  intro f bin
  obtain ⟨g,gbin,agree,loss,internal,extra⟩ := est f bin
  have key : ∑ x, σ x * (kept Z x - A.mass K x) * f x =
      (∑ x, A.div (T-K) x * g x) - chargeSet σ Z g := by
    unfold chargeSet
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    have eq : A.mass (T-K) x = A.mass T x - A.mass K x := by
      simp [mass,sub_mul,sum_sub_distrib]
    rw [A.div_mass sh,eq,row]
    by_cases hx : x ∈ Z
    · simp [hx,kept,removed x hx]
    · simp [hx,kept,agree x hx]
  have inc := A.cuts_of_flow (T-K) (T-K)
    (fun e => (abs_of_nonneg (sub_nonneg.mpr (sub e))).le) g gbin
  have tmp := A.special_cut sh Z p n plus minus D dn two g gbin
  have bound : |chargeSet σ Z g| ≤ (b+c) * A.energy K f := by
    linarith only [tmp,internal,extra]
  rw [key,add_assoc,add_mul]
  exact (abs_sub _ _).trans (add_le_add (inc.trans loss) bound)

end Lovasz.Orientation
end

end PartSpecialRoots

/- Lovasz.SixCharge -/
section PartSixCharge

/-! # The signed removal test for the chosen network -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six

open Real Lovasz.Simplified Lovasz.Unified
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

open Lovasz.Orientation

variable {X E : Type} [Fintype X] [Fintype E] {R : Weight W}
  {σ : X → ℝ} {Z Q : Set X} {p n : X}

def Charge (ι : X → W) (σ : X → ℝ) (R : Weight W) (S : Set X) (d m : ℕ) :=
  ∀ F : W → ℝ, Binary F →
    |chargeSet σ S (R.avg F ∘ ι)| ≤ priceAt d m * R.energy F

def Profile (A : Orientation X E) (Z Q : Set X) (p n : X) :=
  ∀ x, A.mass (fun _ => 1) x = (if x ∈ Z then 2 else 0) -
    (if x ∈ Q then 1 else 0) - (if x = p then 1 else 0) - (if x = n then 1 else 0)

lemma charge_formula (A : Orientation X E) (sh : A.Shores σ) (plus : σ p = 1)
    (minus : σ n = -1) (deg : Profile A Z Q p n) (g : X → ℝ) :
    ∑ e, A.grad g e = 2 * chargeSet σ Z g - chargeSet σ Q g - (g p - g n) := by
  have eq (x : X) : A.div (fun _ => 1) x * g x =
      2 * (if x ∈ Z then σ x * g x else 0) -
        (if x ∈ Q then σ x * g x else 0) -
        (if x = p then σ p * g p else 0) - (if x = n then σ n * g n else 0) := by
    rw [A.div_mass sh,deg]
    split_ifs <;> subst_vars <;> ring
  have ev := A.pair (fun _ => 1) g
  simp only [eq,sum_sub_distrib,← Finset.mul_sum,sum_ite_eq',mem_univ,ite_true,plus,minus,
    one_mul,neg_one_mul] at ev
  unfold chargeSet
  linarith only [ev]

lemma remove_budget (big : 2 ≤ scale d) : 3 * priceAt d 90 ≤ 2 * priceAt d 80 := by
  have slack := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) big 10
  have pos := scale_pos d
  unfold priceAt
  rw [← div_eq_mul_one_div,← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
    show scale d ^ 90 = scale d ^ 10 * scale d ^ 80 by rw [← pow_add],← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem removal (big : 2 ≤ scale d) (tiny : RootDiff R d) (ι : X → W)
    (roots : Charge ι σ R Q d 90) (A : Orientation X E)
    (sh : A.Shores σ) (plus : σ p = 1) (minus : σ n = -1) (deg : Profile A Z Q p n)
    (variation : ∀ F, Binary F →
      ∑ e, |A.grad (R.avg F ∘ ι) e| ≤ priceAt d 90 * R.energy F) :
    Charge ι σ R Z d 80 := by
  intro F bin
  let g := R.avg F ∘ ι
  have net := (Finset.abs_sum_le_sum_abs (fun e => A.grad g e) univ).trans (variation F bin)
  rw [charge_formula A sh plus minus deg] at net
  have q : |chargeSet σ Q g| ≤ priceAt d 90 * R.energy F := roots F bin
  have pair : |g p - g n| ≤ priceAt d 90 * R.energy F := tiny F bin _ _
  have bd := mul_le_mul_of_nonneg_right (remove_budget big) (R.energy_nonneg F)
  change |chargeSet σ Z g| ≤ _
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp net).1,(abs_le.mp net).2,
    (abs_le.mp q).1,(abs_le.mp q).2,(abs_le.mp pair).1,(abs_le.mp pair).2,bd]

end Lovasz.Six
end

end PartSixCharge

/- Lovasz.SixFinish -/
section PartSixFinish

/-! # Using the two constructions in the required order, sixth draft, lines 1632–1655 -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six

open Real Lovasz.Simplified Lovasz.Unified
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

open Lovasz.Orientation
variable {Γ : SimpleGraph W} {orig : Γ →g G} {R : Weight W}

structure Pool (orig : Γ →g G) where
  selected : Set W
  single : Set.InjOn orig selected
  zone : Set selected
  ordinary : Set selected
  block : selected → ℕ
  sign : selected → ℝ
  pos : selected
  neg : selected
  plus : sign pos = 1
  minus : sign neg = -1
  away : pos ∉ ordinary ∧ neg ∉ ordinary
  distinct : block pos ≠ block neg
  separate : ∀ x ∈ ordinary, block x ≠ block pos ∧ block x ≠ block neg

namespace Pool
variable (P : Pool orig)

/-- The location set is a subtype, so Zᶜ here means A_sel minus Z. -/
def proj : P.selected ↪ V := ⟨fun x => orig x.val,
  fun x y h => Subtype.ext (P.single x.property y.property h)⟩

def Eligible (Q : Set P.selected) : Prop :=
  Q ⊆ P.ordinary ∧ Set.InjOn P.block Q ∧
    (∑ x : P.selected, if x ∈ Q then P.sign x else 0) = 0

def Cover (R : Weight W) (d : ℕ) : Prop :=
  ∃ Q, P.Eligible Q ∧ Charge Subtype.val P.sign R Q d 90 ∧
    ∀ Z, Q ⊆ Z → Z ⊆ P.zone → Charge Subtype.val P.sign R Z d 80 →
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
    ∑ e, |A.grad (R.avg F ∘ Subtype.val) e| ≤ priceAt d 90 * R.energy F
  switches : ℕ
  frame : Frame G (Fin switches)
  unused : frame.unused = P.proj '' usedᶜ
  roots : frame.roots = P.proj '' Q
  allowed : ∀ x ∈ usedᶜ ∪ Q, ∀ y ∈ usedᶜ ∪ Q,
    (Γ.induce P.selected).Adj x y → frame.K.Adj (P.proj x) (P.proj y)

def Access (R : Weight W) (d : ℕ) : Prop :=
  ∀ Q, P.Eligible Q → Nonempty (P.Realization R d Q)

theorem finish [Nonempty V] (big : 2 ≤ scale d) (diff : RootDiff R d)
    (cover : P.Cover R d) (access : P.Access R d) : HasTour G := by
  obtain ⟨Q,ok,roots,build⟩ := cover
  obtain ⟨D⟩ := access Q ok
  have charge := removal big diff _ roots D.A D.shores P.plus P.minus D.degrees D.variation
  obtain ⟨C⟩ := build D.used D.contains D.inside charge
  have complete : Nonempty (RootCover D.frame.K D.frame.unused D.frame.roots) := by
    rw [D.unused,D.roots]
    exact project_cover C P.proj D.allowed
  obtain ⟨paths⟩ := complete
  exact (D.frame.complete paths).hasTour
end Pool

end Lovasz.Six
end

end PartSixFinish

/- Lovasz.SixMain -/
section PartSixMain

/-! # A reduction for the sixth draft using the proved switch and averaging estimates -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Six

open Real Lovasz.Simplified Lovasz.Unified
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

open Filter

/-- Record the two permitted choices of locations, up to an isomorphism. -/
def Standard {Γ : SimpleGraph W} (orig : Γ →g G) :=
  (G.IsBipartite ∧ ∃ e : Γ ≃g G, ∀ x, orig x = e x) ∨
  (¬G.IsBipartite ∧ ∃ e : Γ ≃g G.bipartiteDoubleCover, ∀ x, orig x = Cover.original (G := G) (e x))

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
  special : RootDiff R d

theorem prepare (input : Short.InputAt k) :
    ∀ᶠ d : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → VertexTransitive G → Regular G d →
    ∃ (W : Type) (_ : Fintype W) (Γ T : SimpleGraph W) (orig : Γ →g G)
      (U : Set V) (R : Weight W), Prepared G Γ T orig U R d k := by
  filter_upwards [Unified.eventually_large,metric_roots] with d big metric V ft G conn vt reg
  obtain ⟨U,least⟩ := least_exists conn.nonempty reg big.1
  by_cases bip : G.IsBipartite
  · obtain ⟨T,data⟩ := frequent_graph input bip vt reg least.1 (by omega : U.ncard ≤ 2*U.ncard)
    obtain ⟨R,good,diff⟩ := metric V G conn vt reg
    exact ⟨V,ft,G,T,Hom.id,U,R,conn,vt,reg,least,
      Or.inl ⟨bip,RelIso.refl _,fun _ => rfl⟩,conn,bip,vt,reg,data,good,diff⟩
  · have c := Cover.connected conn bip
    have v := Cover.transitive vt
    have r := Cover.regular reg
    obtain ⟨T,data⟩ := frequent_graph input isBipartite_bipartiteDoubleCover v r
      least.1.lift (lifted_order U).le
    obtain ⟨R,good,diff⟩ := metric _ _ c v r
    exact ⟨V ⊕ V,inferInstance,G.bipartiteDoubleCover,T,Cover.original,U,R,conn,vt,reg,least,
      Or.inr ⟨bip,RelIso.refl _,fun _ => rfl⟩,c,isBipartite_bipartiteDoubleCover,v,r,data,good,diff⟩

/-- The open construction includes the layers and the compatible access and cover
constructions on the same selected locations. No switch lemma is assumed here. -/
def Construction : Prop :=
  ∀ k : ℕ, ∀ᶠ d : ℕ in atTop, ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (Γ T : SimpleGraph W) (orig : Γ →g G) (U : Set V) (R : Weight W),
    Prepared G Γ T orig U R d k → ∃ P : Pool orig, P.Cover R d ∧ P.Access R d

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
  exact P.finish big.1 data.special cover access

end Lovasz.Six
end

end PartSixMain

/- Lovasz.SevenRoots -/
section PartSevenRoots

/-! # The stronger walk and the signed test for the special roots in the seventh draft -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Seven

open Real Lovasz.Simplified Lovasz.Unified Lovasz.Six Lovasz.Orientation
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

open Filter

theorem root_scale (k : ℕ) : ∀ᶠ d : ℕ in atTop,
    256 * (2 * (d:ℝ)^(-(1:ℝ)/2)) + 2 / (d:ℝ)^((1:ℝ)/5) ≤ priceAt d k := by
  filter_upwards [Metric.scale_slower (5*((k:ℝ)+10)), Unified.eventually_large] with d logd large
  have sp := scale_pos d
  have dp : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt large.2.2)
  have big : 1 ≤ (d:ℝ) := by exact_mod_cast large.2.2.le
  have base : (scale d)^(10+k) ≤ (d:ℝ)^((1:ℝ)/5) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,Real.log_rpow dp]
    norm_num
    linarith only [logd]
  have c : (d:ℝ)^(-(1:ℝ)/2) ≤ 1/(scale d)^(10+k) := by
    rw [neg_div,Real.rpow_neg dp.le,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (base.trans
      (Real.rpow_le_rpow_of_exponent_le big (by norm_num)))
  have small := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by positivity) base
  have slack : 514 ≤ (scale d)^10 :=
    le_trans (by norm_num : (514:ℝ) ≤ 2^10) (pow_le_pow_left₀ (by norm_num) large.1 _)
  have bound : 514 / (scale d)^(10+k) ≤ priceAt d k := by
    unfold priceAt
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show (scale d)^(10+k) = (scale d)^10*(scale d)^k by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right slack (by positivity)
  have eq : 514 / (scale d)^(10+k) = 512 * (1/(scale d)^(10+k)) + 2/(scale d)^(10+k) := by ring
  linarith only [bound,eq,small,c]

variable {R : Weight V}

def RootBound (R : Weight V) (d k : ℕ) :=
  ∀ F, Binary F → ∀ x y, |R.avg F x - R.avg F y| ≤ priceAt d k * R.energy F

theorem metric_roots (k : ℕ) : ∀ᶠ d : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → VertexTransitive G → Regular G d →
    ∃ R : Weight V, Metric.Good G (d:ℝ) R ∧ Metric.Seven.Low G d R ∧
      (∃ P, Metric.Uniform G P d ∧ Metric.Blend P R d) ∧ RootBound R d k := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually Metric.eventually_large,
    root_scale k,eventually_ge_atTop 4] with d size cap large V ft G conn vt reg
  obtain ⟨P,R,u,w,mix,low⟩ := Metric.Seven.regular_metric conn vt reg large
  have dp : 0 < d := by omega
  refine ⟨R,w,low,⟨P,u,mix⟩,?_⟩
  intro F bin x y
  let h (u : V) := R.w x u - R.w y u
  have bal : ∑ u, h u = 0 := by simp [h,sum_sub_distrib,R.stochastic]
  have point (u : V) : |h u| ≤ 2 * (d:ℝ)^(-(1:ℝ)/2) := by
    unfold h
    exact abs_le.mpr ⟨by linarith [w.cap y u,R.nn x u],by linarith [w.cap x u,R.nn y u]⟩
  have l1 : ∑ u, |h u| ≤ 2 := by
    have le (u : V) : |h u| ≤ R.w x u + R.w y u := by
      unfold h
      simpa [abs_of_nonneg (R.nn x u),abs_of_nonneg (R.nn y u)] using
        abs_sub (R.w x u) (R.w y u)
    refine (sum_le_sum (s := univ) (fun u _ => le u)).trans ?_
    rw [sum_add_distrib,R.stochastic,R.stochastic]
    norm_num
  have test := w.tiny conn reg size bin h bal (by positivity) point
  have eval : ∑ u, h u * F u = R.avg F x - R.avg F y := by
    simp only [h,sub_mul,sum_sub_distrib,Weight.avg]
  rw [eval] at test
  exact test.trans (mul_le_mul_of_nonneg_right
    ((add_le_add le_rfl (div_le_div_of_nonneg_right l1 (by positivity))).trans cap)
    (R.energy_nonneg F))


end Lovasz.Seven
end

end PartSevenRoots

/- Lovasz.SevenCharge -/
section PartSevenCharge

/-! # The signed deletion bound and the single remaining insertion in the seventh draft -/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Seven

open Real Lovasz.Simplified Lovasz.Unified Lovasz.Six Lovasz.Orientation
variable {V W Ω : Type} [Fintype V] [Fintype W] [Fintype Ω]
variable {G : SimpleGraph V} {H : SimpleGraph W} {d a k : ℕ}

variable {X E : Type} [Fintype X] [Fintype E] {R : Weight W}
  {σ : X → ℝ} {Z Q : Set X} {p n : X}

lemma remove_budget (big : 2 ≤ scale d) {l m : ℕ} (gap : m < l) :
    3 * priceAt d l ≤ 2 * priceAt d m := by
  have sp := scale_pos d
  have lower : 2 * scale d ^ m ≤ scale d ^ l := by
    have h := pow_le_pow_right₀ (by linarith : 1 ≤ scale d) (show m+1 ≤ l from gap)
    rw [pow_succ'] at h
    exact (mul_le_mul_of_nonneg_right big (by positivity)).trans h
  unfold priceAt
  rw [← div_eq_mul_one_div,← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [lower,pow_pos sp m]

theorem removal (big : 2 ≤ scale d) (tiny : RootBound R d 2900) (ι : X → W)
    (roots : Charge ι σ R Q d 2900) (A : Orientation X E)
    (sh : A.Shores σ) (plus : σ p = 1) (minus : σ n = -1) (deg : Profile A Z Q p n)
    (variation : ∀ F, Binary F →
      ∑ e, |A.grad (R.avg F ∘ ι) e| ≤ priceAt d 2900 * R.energy F) :
    Charge ι σ R Z d 2800 := by
  intro F bin
  let g := R.avg F ∘ ι
  have net := (Finset.abs_sum_le_sum_abs (fun e => A.grad g e) univ).trans (variation F bin)
  rw [charge_formula A sh plus minus deg] at net
  have q : |chargeSet σ Q g| ≤ priceAt d 2900 * R.energy F := roots F bin
  have pair : |g p - g n| ≤ priceAt d 2900 * R.energy F := tiny F bin _ _
  have bd := mul_le_mul_of_nonneg_right (remove_budget big (by decide : 2800 < 2900)) (R.energy_nonneg F)
  change |chargeSet σ Z g| ≤ _
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp net).1,(abs_le.mp net).2,
    (abs_le.mp q).1,(abs_le.mp q).2,(abs_le.mp pair).1,(abs_le.mp pair).2,bd]

/-- Giving the unused part of the zone demand two costs at most D^(-2799) E
for D ≥ 4. The zone bound D^(-2800) E suffices. -/
lemma insertion (big : 4 ≤ scale d) (ι : X → W) {U : Set X} (sub : Z ⊆ U)
    (zone : Charge ι σ R U d 2800) (del : Charge ι σ R Z d 2800)
    (F : W → ℝ) (bin : Binary F) :
    |2 * chargeSet σ (U \ Z) (R.avg F ∘ ι)| ≤ priceAt d 2799 * R.energy F := by
  let g := R.avg F ∘ ι
  have eq : chargeSet σ (U \ Z) g = chargeSet σ U g - chargeSet σ Z g := by
    unfold chargeSet
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ Z
    · simp [hx,sub hx]
    · simp [hx]
  have sp := scale_pos d
  have cost : 4 * priceAt d 2800 ≤ priceAt d 2799 := by
    have e : scale d ^ 2800 = scale d * scale d ^ 2799 := pow_succ' _ 2799
    unfold priceAt
    rw [← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,e]
    exact mul_le_mul_of_nonneg_right big (by positivity)
  change |2 * chargeSet σ (U \ Z) g| ≤ _
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hu : |chargeSet σ U g| ≤ _ := zone F bin
  have hz : |chargeSet σ Z g| ≤ _ := del F bin
  linarith only [hu,hz,abs_sub (chargeSet σ U g) (chargeSet σ Z g),
    mul_le_mul_of_nonneg_right cost (R.energy_nonneg F)]

end Lovasz.Seven
end

end PartSevenCharge

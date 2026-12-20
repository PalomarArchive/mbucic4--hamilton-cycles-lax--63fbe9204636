module

public import HamiltonCycles.Layers

/-! # Transport, separated paths and cycle packings -/

@[expose] public section

/- Lovasz.RelayBlend -/
section PartRelayBlend

/-! # The additive cost of replacing the uniform walk by its mixture -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Metric Lovasz.Ten.Returns Lovasz.Unified Filter
variable {J : SimpleGraph V} {P F : Weight V} {θ τ c : ℝ}

lemma mass_between (P : Weight V) (x : V) (S : Finset V) :
    0 ≤ P.mass x S ∧ P.mass x S ≤ 1 := by
  refine ⟨sum_nonneg fun _ _ => P.nn _ _,?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => P.nn x y)).trans_eq
    (P.stochastic x)

lemma mix_bounds (h : Blend P R d) (x : V) (S : Finset V) :
    P.mass x S / 2 ≤ R.mass x S ∧ R.mass x S ≤ P.mass x S + d^(-(1:ℝ)/2) := by
  obtain ⟨Y,cn,cs,rfl⟩ := h
  have eq : (Lovasz.Metric.mix P Y cn cs).mass x S =
      (1-d^(-(1:ℝ)/2))*P.mass x S + d^(-(1:ℝ)/2)*Y.mass x S := by
    simp only [Weight.mass,Lovasz.Metric.mix,sum_add_distrib,Finset.mul_sum]
  rw [eq]
  have b := mass_between P x S
  have y := mass_between Y x S
  constructor
  · linarith only [mul_le_mul_of_nonneg_right cs b.1,mul_nonneg cn y.1]
  linarith only [mul_le_mul_of_nonneg_left y.2 cn,mul_nonneg cn b.1]

def frequentSet (J : SimpleGraph V) (x : V) (S : Finset V) := S.filter (fun y => J.Adj x y)

omit [Fintype V] in
lemma frequent_subset (J : SimpleGraph V) (x : V) (S : Finset V) :
    frequentSet J x S ⊆ S := filter_subset _ _

lemma frequent_identity (reg : Uniform Γ P d) (u : Uniform J F w) (sub : J ≤ Γ)
    (x : V) (S : Finset V) : P.mass x (frequentSet J x S) = (w/d)*F.mass x S := by
  unfold Weight.mass frequentSet
  rw [sum_filter,Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases e : J.Adj x y
  · rw [ite_eq_left e,reg.edge _ _ (sub e),u.edge _ _ e]
    have hp := u.pos
    field_simp
  rw [ite_eq_right e,u.supp _ _ e,mul_zero]

end Lovasz.Ten.Layers
end

end PartRelayBlend

/- Lovasz.RelayMassScale -/
section PartRelayMassScale

/-! # The mixture error is small even on the thinnest frequent piece -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Ten.Returns Lovasz.Unified Filter
open Lovasz.Nine Lovasz.Nine.Interface
variable {d D Λ v t c θ : ℝ} {n : ℕ}

lemma Room.dilution (r : Room d D Λ) (width : 1/Λ ≤ v) (lower : 1 ≤ D^500*θ) :
    d^(-(1:ℝ)/2) ≤ θ*v := by
  have lp := r.lp
  have dp := r.dp'
  have big : 1 ≤ D := by linarith only [r.big]
  have h : D^500 ≤ Λ := by
    apply (Real.log_le_log_iff (by positivity) lp).mp
    rw [Real.log_pow]
    push_cast
    linarith only [r.wide,Real.log_nonneg big]
  have a : 1/Λ ≤ θ :=
    (one_div_le_one_div_of_le (by positivity) h).trans ((div_le_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact lower))
  refine le_trans ?_ (mul_le_mul a width (by positivity) (le_trans (by positivity) a))
  rw [one_div_mul_one_div,← pow_two]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow dp,one_div,Real.log_inv,Real.log_pow]
  push_cast
  linarith only [r.ratio,r.lg]

lemma load_floor (big : 1 ≤ D) (lower : 1 ≤ D^500*θ) :
    D^580 ≤ D^1080*θ := by
  calc
    _ ≤ D^580*(D^500*θ) := le_mul_of_one_le_right (by positivity) lower
    _ = _ := by rw [← mul_assoc,← pow_add]

end Lovasz.Ten.Layers
end

end PartRelayMassScale

/- Lovasz.RelayFrequentMass -/
section PartRelayFrequentMass

/-! # Uniform two-sided bounds for the frequent neighbors in a layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Metric Lovasz.Ten.Returns Lovasz.Unified Filter
variable {J : SimpleGraph V} {P F : Weight V} {θ τ c : ℝ}

theorem frequent_mass (reg : Uniform Γ P d) (u : Uniform J F w) (sub : J ≤ Γ)
    (mixing : Blend P R d) (r : Room d D Λ) (width : 1/Λ ≤ t)
    (lower : 1 ≤ D^500*(w/d)) (rows : Rows F S t) (x : V) :
    (w/d)*t/4 ≤ R.mass x (frequentSet J x S) ∧
      R.mass x (frequentSet J x S) ≤ 3*(w/d)*t := by
  have h := mix_bounds mixing x (frequentSet J x S)
  rw [frequent_identity reg u sub] at h
  have nn := (div_pos u.pos reg.pos).le
  constructor
  · linarith only [h.1,mul_le_mul_of_nonneg_left (rows.lower x) nn]
  linarith only [h.2,mul_le_mul_of_nonneg_left (rows.upper x) nn,r.dilution width lower]

end Lovasz.Ten.Layers
end

end PartRelayFrequentMass

/- Lovasz.RelayBand -/
section PartRelayBand

/-! # Equal-width layers of the final class assignment -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}

/-- An actual pair of unions of classes of the assignment. The two lists
of indices need not match and either list may use the exceptional index. -/
def Band (p : Plan R orig q (ambient d)) (j : Fin q) (s : Draw (Positions p.parts))
    (S : Finset V) (t : ℝ) : Prop :=
  ∃ L M : Finset (Fin q), (p.pos j s L).Nonempty ∧
    (p.pos j s L).card = (p.neg j s M).card ∧
    S = p.pos j s L ∪ p.neg j s M ∧
    t = (p.pos j s L).card / (p.A.card:ℝ)

namespace Band

lemma nonempty (b : Band p j s S t) : S.Nonempty := by
  obtain ⟨L,M,⟨x,h⟩,_,rfl,_⟩ := b
  exact ⟨x,mem_union_left _ h⟩

lemma cardinality (b : Band p j s S t) :
    S.card = 2*(S.card / 2) ∧ t = ↑(S.card/2:ℕ) / (p.A.card:ℝ) := by
  obtain ⟨L,M,_,e,rfl,rfl⟩ := b
  rw [card_union_of_disjoint (p.apart j s L M),← e,← two_mul,Nat.mul_div_cancel_left _ (by decide)]
  exact ⟨rfl,rfl⟩

lemma realizes (b : Band p j s S t) (pkg : Packets J d a p j s W F) :
    Nonempty (Layer R S (signs p.A) a d (scale d) (ambient d) t) := by
  obtain ⟨L,M,ne,e,rfl,rfl⟩ := b
  exact ⟨pkg.layer ne e⟩

def layer (b : Band p j s S t) (pkg : Packets J d a p j s W F) :=
  Classical.choice (b.realizes pkg)

lemma positive (b : Band p j s S t) (pkg : Packets J d a p j s W F) : 0 < t :=
  (b.layer pkg).row.tp

end Band

end Lovasz.Ten.Layers
end

end PartRelayBand

/- Lovasz.RelayWalkRows -/
section PartRelayWalkRows

/-! # Recovering row bounds for any of the three walks from the final assignment -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Lovasz.Metric Lovasz.Simplified Lovasz.Sample
variable {H : Weight V} {m : ℕ} {θ κ c τ : ℝ}

lemma Assigned.union_error (data : Assigned J d p j s W F) (r : Room d (scale d) (ambient d))
    (len : Length (p.b*q) (blockSize (p.b*q) (ambient d)) (ambient d))
    (wh : OnGraph Γ H) (mem : H ∈ ({R,W,F} : Finset (Weight V)))
    (lm : rate p.b j L p.A.card = t) (rm : rate p.b j M p.Aᶜ.card = t) (x : V) :
    |H.mass x (p.pos j s L ∪ p.neg j s M) - t| ≤ 1/(ambient d)^7 := by
  unfold Plan.pos Plan.neg
  rw [← Address.both_unions]
  have aux (N : Finset (Fin q)) (n : ℕ) (size : blockSize (p.b*q) (ambient d) ≤ n)
      (eq : rate p.b j N n = t) (common : ∀ y, Γ.Adj x y → lists p.A L M y = N) :
      |H.mass x (p.addr.pick j (lists p.A L M) s) - t| ≤ 1/(ambient d)^7 := by
    refine (abs_sub_le _ (ideal p.b N) _).trans ((add_le_add ?_ ?_).trans (union_numeric r len))
    · have e : ideal p.b N = ∑ _i ∈ N, 1/(↑(p.b*q):ℝ) := by
        rw [sum_const,nsmul_eq_mul,ideal,mul_one_div]
      rw [mass_unions wh p.addr j s x common,e,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ N, 1/(ambient d)^1000 := by
          refine sum_le_sum fun i _ => ?_
          rw [← p.table.opposite wh j i s x]
          exact data.rows i x H mem
        _ ≤ _ := by
          have lp := r.lp
          rw [sum_const,nsmul_eq_mul]
          have le : N.card ≤ q := by simpa using N.card_le_univ
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
    rw [abs_sub_comm,← eq]
    exact local_rate len size
  by_cases h : x ∈ p.A
  · exact aux M _ p.table.right.size rm fun y e =>
      negative_list _ _ _ _ (mem_compl.mpr ((p.table.side _ _ e).mp h))
  exact aux L _ p.table.left.size lm fun y e =>
    positive_list _ _ _ _ ((p.table.side _ _ e.symm).mpr h)

end Lovasz.Ten.Layers
end

end PartRelayWalkRows

/- Lovasz.RelayReserve -/
section PartRelayReserve

/-! # Ordinary and exceptional class sizes as integral counts -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}

lemma Length.role_square {u : ℕ} (len : Length u k Λ) (fits : k ≤ n) :
    u ≤ n/u := by
  apply (Nat.le_div_iff_mul_le len.roles).mpr
  have up : 1 ≤ (u:ℝ) := by exact_mod_cast len.roles
  have lp : 1 ≤ Λ := by linarith only [up,len.role_le]
  have sq : (u:ℝ)^2 ≤ Λ^8 := calc
    _ ≤ (u:ℝ)^3 := pow_le_pow_right₀ up (by decide)
    _ ≤ Λ := by linarith only [len.narrow,lp]
    _ ≤ _ := le_self_pow₀ lp (by decide)
  rw [pow_two] at sq
  exact le_trans (by exact_mod_cast sq.trans len.lower : u*u ≤ k) fits

open Roles

lemma seats_floor {b q : ℕ} {j : Fin q} {L : Finset (Fin q)} (ne : L.Nonempty) :
    n/(b*q) ≤ seats b j n L := by
  rw [seats_eq]
  exact le_add_right (Nat.le_mul_of_pos_left _ (card_pos.mpr ne))

lemma seats_spare {b q : ℕ} {j : Fin q} {L : Finset (Fin q)}
    (len : Length (b*q) k Λ) (fits : k ≤ n) :
    seats b j n L ≤ (L.erase j).card*(n/(b*q)) + 2*(n/(b*q)) := by
  have rem : n%(b*q)/b ≤ n/(b*q) := (Nat.div_le_self _ _).trans
    ((Nat.mod_lt _ len.roles).le.trans (len.role_square fits))
  rw [seats_eq]
  by_cases h : j ∈ L
  · rw [ite_eq_left h]
    have e := congrArg (·*(n/(b*q))) (card_erase_add_one h)
    rw [add_mul,one_mul] at e
    omega
  rw [ite_eq_right h,erase_eq_of_notMem h]
  omega

end Lovasz.Ten.Layers
end

end PartRelayReserve

/- Lovasz.RelayUnit -/
section PartRelayUnit

/-! # Width of one ordinary class and the room for taking a subset -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))

def Plan.unitWidth (p : Plan R orig q (ambient d)) :=
  (↑(p.A.card/(p.b*q) : ℕ) : ℝ) / p.A.card

include pkg cnt

lemma Packets.len :
    Length (p.b*q) (blockSize (p.b*q) (ambient d)) (ambient d) :=
  p.scale_ok pkg.2.2.2.1 cnt

lemma Packets.unit_pos : 0 < p.unitWidth := by
  have len := pkg.len cnt
  have np : 0 < p.A.card := len.kp.trans_le p.table.left.size
  have hp : 0 < p.A.card/(p.b*q) := len.roles.trans_le (len.role_square p.table.left.size)
  unfold Plan.unitWidth
  positivity

lemma Packets.unit_le (b : Band p j s S t) : p.unitWidth ≤ t := by
  obtain ⟨L,M,ne,_,_,rfl⟩ := b
  have e : (p.pos j s L).card = seats p.b j p.A.card L :=
    p.addr.union_size j s p.A L p.table.left (pkg.len cnt)
  rw [e,Plan.unitWidth]
  exact div_le_div_of_nonneg_right (by exact_mod_cast seats_floor (p.addr.nonempty j s ne))
    (Nat.cast_nonneg _)

lemma Packets.enough {z : ℕ}
    (room : (z:ℝ)*p.unitWidth + 2*p.unitWidth ≤ (seats p.b j p.A.card L:ℝ)/p.A.card) :
    z ≤ (L.erase j).card := by
  have upper := seats_spare (j := j) (L := L) (pkg.len cnt) p.table.left.size
  have u : (seats p.b j p.A.card L:ℝ)/p.A.card ≤ (↑(L.erase j).card)*p.unitWidth +
      2*p.unitWidth := by
    unfold Plan.unitWidth
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast upper) (Nat.cast_nonneg _)
  have zle : (z:ℝ) ≤ (↑(L.erase j).card:ℝ) := le_of_mul_le_mul_right
    (le_of_add_le_add_right (room.trans u)) (pkg.unit_pos cnt)
  exact_mod_cast zle

end Lovasz.Ten.Layers
end

end PartRelayUnit

/- Lovasz.RelayExtract -/
section PartRelayExtract

/-! # Extracting the requested equal numbers of ordinary classes -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))

lemma Plan.numbers (p : Plan R orig q (ambient d)) (j : Fin q) (s : Draw (Positions p.parts))
    (len : Length (p.b*q) (blockSize (p.b*q) (ambient d)) (ambient d)) :
    (p.pos j s L).card = seats p.b j p.A.card L ∧
    (p.neg j s M).card = seats p.b j p.A.card M := by
  refine ⟨p.addr.union_size j s _ L p.table.left len,?_⟩
  exact (p.addr.union_size j s _ M p.table.right len).trans (by rw [p.table.equal])

include pkg cnt

lemma Packets.extract (b : Band p j s S t) {z : ℕ} (zp : 0 < z)
    (room : (z:ℝ)*p.unitWidth + 2*p.unitWidth ≤ t) :
    ∃ Y ⊆ S, Band p j s Y ((z:ℝ)*p.unitWidth) := by
  obtain ⟨L,M,_,eq,rfl,rfl⟩ := b
  have len := pkg.len cnt
  obtain ⟨l,r⟩ := p.numbers (L := L) (M := M) j s len
  obtain ⟨K,kl,kz⟩ := exists_subset_card_eq
    (pkg.enough cnt (L := L) (z := z) (by rw [← l]; exact room))
  obtain ⟨N,nm,nz⟩ := exists_subset_card_eq
    (pkg.enough cnt (L := M) (z := z) (by rw [← r,← eq]; exact room))
  have lk : j ∉ K := fun h => (notMem_erase _ _) (kl h)
  have rn : j ∉ N := fun h => (notMem_erase _ _) (nm h)
  obtain ⟨h,g⟩ := p.numbers (L := K) (M := N) j s len
  rw [seats_eq,kz,ite_eq_right lk,add_zero] at h
  rw [seats_eq,nz,ite_eq_right rn,add_zero] at g
  refine ⟨p.pos j s K ∪ p.neg j s N,union_subset_union ?_ ?_,K,N,?_,h.trans g.symm,rfl,?_⟩
  · exact biUnion_subset_biUnion_of_subset_left _ (kl.trans (erase_subset _ _))
  · exact biUnion_subset_biUnion_of_subset_left _ (nm.trans (erase_subset _ _))
  · rw [← card_pos,h]
    exact Nat.mul_pos zp (len.roles.trans_le (len.role_square p.table.left.size))
  rw [h,Nat.cast_mul,Plan.unitWidth,mul_div_assoc]

end Lovasz.Ten.Layers
end

end PartRelayExtract

/- Lovasz.RelayRows -/
section PartRelayRows

/-! # Rows of the uniform frequent walk on every layer -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Lovasz.Metric Lovasz.Simplified Lovasz.Sample
variable {H : Weight V} {m : ℕ} {θ κ c τ : ℝ}

include pkg cnt

theorem Packets.walk_rows (b : Band p j s S t) (sup : OnGraph Γ H)
    (mem : H ∈ ({R,W,F} : Finset (Weight V))) : Rows H S t := by
  have r := pkg.2.2.2.1
  have len := pkg.len cnt
  have l := b.layer pkg
  refine row_estimates (by linarith only [r.large]) l.width l.row.ts ?_
  obtain ⟨L,M,_,eq,rfl,rfl⟩ := b
  obtain ⟨left,right⟩ := p.numbers (L := L) (M := M) j s len
  apply pkg.2.2.1.union_error r len sup mem
  · rw [rate,left]
  rw [rate,← p.table.equal,← right,← eq]

include prep

lemma Packets.frequent_rows (b : Band p j s S t) : Rows F S t := by
  obtain ⟨_,_,u⟩ := pkg.2.2.1.walks.frequent
  exact pkg.walk_rows cnt b (fun x y no => u.supp x y fun e => no (prep.graph.sub e)) (by simp)

omit cnt in
lemma Packets.frequent_walk :
    ∃ m : ℕ, Regular J m ∧ Uniform J F m ∧ 1 ≤ scale d ^ 500 * ((m:ℝ)/d) := by
  obtain ⟨m,h,u⟩ := pkg.2.2.1.walks.frequent
  obtain ⟨k,hk,lower⟩ := prep.graph.degree
  obtain ⟨y⟩ := prep.linked.nonempty
  have e := (hk y).symm.trans (h y)
  subst k
  refine ⟨m,h,u,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ pkg.2.2.2.1.dp',one_mul]
  exact lower

end Lovasz.Ten.Layers
end

end PartRelayRows

/- Lovasz.RelayPiece -/
section PartRelayPiece

/-! # The mass estimates apply to the same sublayers used for contacts -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Lovasz.Metric Lovasz.Simplified Lovasz.Sample
variable {H : Weight V} {m : ℕ} {θ κ c τ : ℝ}

lemma Band.mono (b : Band p j s T v) (l : Band p j s S t) (sub : T ⊆ S) :
    v ≤ t := by
  rw [b.cardinality.2,l.cardinality.2]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.div_le_div_right (card_le_card sub))
    (Nat.cast_nonneg _)

include pkg cnt prep in
theorem Packets.mass (u : Uniform J F m) (lower : 1 ≤ scale d ^ 500*((m:ℝ)/d))
    (b : Band p j s T v) (x : V) :
    ((m:ℝ)/d)*v/4 ≤ R.mass x (frequentSet J x T) ∧
      R.mass x (frequentSet J x T) ≤ 3*((m:ℝ)/d)*v :=
  frequent_mass pkg.2.2.1.walks.ordinary u prep.graph.sub pkg.2.2.1.walks.blend
    pkg.2.2.2.1 (b.layer pkg).width lower (pkg.frequent_rows cnt prep b) x

/-- Each vertex can have its own prescribed sublayer. The choices need
not be the parts of a partition for the probability estimate. -/
def Pieces (p : Plan R orig q (ambient d)) (j : Fin q) (s : Draw (Positions p.parts))
    (S : Finset V) (t c : ℝ) (part : V → Finset V) : Prop :=
  ∀ x ∈ S, part x ⊆ S ∧ ∃ v, Band p j s (part x) v ∧ c*t ≤ v

end Lovasz.Ten.Layers
end

end PartRelayPiece

/- Lovasz.PacketLinked -/
section PartPacketLinked

/-! # Connectivity and degrees on each nonempty rounded layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface SimpleGraph
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f : V → ℝ} {t : ℝ} {Γ : SimpleGraph V}
  {σ : V → ℝ} {a d D Λ k α : ℝ} {x : ↥(arcs R S σ) → Bool}

/-- The simple graph with vertex type restricted to the participating locations. -/
def induced (x : ↥(arcs R S σ) → Bool) (s : Sides R σ) : SimpleGraph ↥S :=
  (graph x s).induce (↑S : Set V)

lemma kept_edge (s : Sides R σ) (i : ↥(arcs R S σ)) (h : kept x i = 1) :
    (induced x s).Adj ((ori R S σ).tail i) ((ori R S σ).head i) := by
  change entry x i.val.1 i.val.2 = 1
  simp [entry,oriented,i.property,reverse_absent s i.property,h]

lemma boundary_zero (x : ↥(arcs R S σ) → Bool) (s : Sides R σ) (u : ↥S) :
    (ori R S σ).energy (kept x) (sel (univ.filter ((induced x s).Reachable u))) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rcases is_binary x i with z|h
  · rw [z,zero_mul]
  have e := (kept_edge s i h).reachable
  have r : (induced x s).Reachable u ((ori R S σ).tail i) ↔
      (induced x s).Reachable u ((ori R S σ).head i) :=
    ⟨fun a => a.trans e,fun a => a.trans e.symm⟩
  simp [Orientation.grad,sel,r]

theorem Layer.connected (L : Layer R S σ a d D Λ t) (A : Admissible d D Λ k)
    (H : Rounded (ori R S σ) L.weights.X k (error Λ k) x)
    (good : Lovasz.Metric.Good Γ d R) (conn : Γ.Connected) (ne : S.Nonempty) :
    (induced x L.signs).Connected := by
  obtain ⟨p,hp⟩ := ne
  have : Nonempty ↥S := ⟨⟨p,hp⟩⟩
  refine ⟨?_⟩
  intro u v
  let B := univ.filter ((induced x L.signs).Reachable u)
  obtain ⟨F,_,eq,cost⟩ := L.send_extension A H (sel_binary B)
  rw [show (ori R S σ).energy (kept x) (sel B) = 0 from boundary_zero x L.signs u,mul_zero] at cost
  have h := nonpos_of_mul_nonpos_right cost A.pos
  have h' : t * R.energy F ≤ 0 := by linarith only [h,penalty_nn R S F]
  have zero := le_antisymm (nonpos_of_mul_nonpos_right h' L.row.tp) (R.energy_nonneg F)
  have same : restrict S F u = restrict S F v := ambient_constant good conn zero u.val v.val
  rw [eq] at same
  by_contra no
  simp [B,sel,no] at same

lemma isolated_energy (s : Sides R σ) (u : ↥S) (w : ↥(arcs R S σ) → ℝ) :
    (ori R S σ).energy w (sel {u}) = (ori R S σ).mass w u := by
  have sh := arc_shores s S
  unfold Orientation.energy Orientation.mass Orientation.grad
  refine sum_congr rfl fun i _ => ?_
  have ne : (ori R S σ).tail i ≠ (ori R S σ).head i := by
    intro h
    have e := sh.plus i
    rw [h,sh.minus] at e
    norm_num at e
  by_cases l : (ori R S σ).tail i = u
  · have r : (ori R S σ).head i ≠ u := fun h => ne (l.trans h.symm)
    simp [sel,l,r]
  by_cases r : (ori R S σ).head i = u <;> simp [sel,l,r]

lemma selected_degree (s : Sides R σ) (x : ↥(arcs R S σ) → Bool) (u : ↥S) :
    (((graph x s).neighborSet u.val).ncard:ℝ) = (ori R S σ).energy (kept x) (sel {u}) := by
  have e := edgeCost_eq x s (sel {u.val})
  have h : restrict S (sel {u.val}) = sel {u} := by
    funext v
    by_cases e : v = u
    · subst v
      simp [restrict,sel]
    have ne : v.val ≠ u.val := fun h => e (Subtype.ext h)
    simp [restrict,sel,e,ne]
  rw [point_cost,h,tv_binary _ _ (sel_binary _)] at e
  linarith only [e]

theorem Layer.degrees (L : Layer R S σ a d D Λ t) (H : Rounded (ori R S σ)
    L.weights.X k (error Λ k) x) (u : ↥S) :
    |(((graph x L.signs).neighborSet u.val).ncard:ℝ) - k| ≤ 2 * (error Λ k * k) := by
  have h := H.cuts _ (sel_binary {u})
  rw [isolated_energy L.signs u L.weights.X,L.weights.stochastic,mul_one,mul_one] at h
  rw [selected_degree]
  exact h

end Lovasz.Ten.Layers
end

end PartPacketLinked

/- Lovasz.RelayFan -/
section PartRelayFan

/-! # Incident trials pointing to an arbitrary set of neighbors -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}

def fan (R : Weight V) (S : Finset V) (σ : V → ℝ) (u : V) (B : Finset V) :=
  univ.filter fun i : ↥(arcs R S σ) =>
    i.val.1 = u ∧ i.val.2 ∈ B ∨ i.val.2 = u ∧ i.val.1 ∈ B

def tick (u : V) (B : Finset V) (x y : V) : ℝ :=
  if x = u ∧ y ∈ B then 1 else 0

lemma fan_iff : i ∈ fan R S σ u B ↔
    i.val.1 = u ∧ i.val.2 ∈ B ∨ i.val.2 = u ∧ i.val.1 ∈ B := by
  simp only [fan,mem_filter,mem_univ,true_and]

lemma fan_few (N : V → Finset V) (i : ↥(arcs R S σ)) :
    (univ.filter fun u => i ∈ fan R S σ u (N u)).card ≤ 2 := by
  have h : (univ.filter fun u => i ∈ fan R S σ u (N u)) ⊆ {i.val.1,i.val.2} := by
    intro u m
    rcases fan_iff.mp (mem_filter.mp m).2 with l|r
    · exact mem_insert.mpr (.inl l.1.symm)
    exact mem_insert.mpr (.inr (mem_singleton.mpr r.1.symm))
  exact (card_le_card h).trans ((card_insert_le _ _).trans (by simp))

lemma fan_empty (h : u ∉ S) (B : Finset V) : fan R S σ u B = ∅ := by
  refine eq_empty_of_forall_notMem fun i e => ?_
  rcases fan_iff.mp e with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact h (arc_data i).1.1
  exact h (arc_data i).1.2

lemma fan_small (L : Layer R S σ a d D Λ t) (u : V) (B : Finset V) :
    ∑ i ∈ fan R S σ u B, L.weights.X i ≤ 1 := by
  by_cases h : u ∈ S
  · refine le_trans ?_ (L.weights.stochastic ⟨u,h⟩).le
    unfold Orientation.mass
    rw [fan,sum_filter]
    refine sum_le_sum fun i _ => ?_
    have nn := (L.weights.positive i).le
    split
    · next e =>
      rcases e with e|e
      · have l : (ori R S σ).tail i = ⟨u,h⟩ := Subtype.ext e.1
        rw [ite_eq_left l]
        split <;> linarith
      have r : (ori R S σ).head i = ⟨u,h⟩ := Subtype.ext e.1
      rw [ite_eq_left r]
      split <;> linarith
    split_ifs <;> linarith
  simp [fan_empty h]

lemma fan_sum (s : Sides R σ) (w : ↥(arcs R S σ) → ℝ) (u : V) (B : Finset V) :
    (∑ i ∈ fan R S σ u B, w i) =
      ∑ i, w i * (tick u B i.val.1 i.val.2 + tick u B i.val.2 i.val.1) := by
  rw [fan,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have ne : i.val.1 ≠ i.val.2 := by
    intro h
    have e := s.opposite _ _ (arc_pos i)
    rw [h] at e
    rcases s.sign i.val.2 with z|z <;> linarith
  by_cases l : i.val.1 = u ∧ i.val.2 ∈ B
  · have r : ¬(i.val.2 = u ∧ i.val.1 ∈ B) := fun h => ne (l.1.trans h.1.symm)
    unfold tick
    rw [ite_eq_left (Or.inl l),ite_eq_left l,ite_eq_right r,add_zero,mul_one]
  unfold tick
  rw [ite_eq_right l,zero_add]
  by_cases r : i.val.2 = u ∧ i.val.1 ∈ B
  · rw [ite_eq_left (Or.inr r),ite_eq_left r,mul_one]
  rw [ite_eq_right (not_or.mpr ⟨l,r⟩),ite_eq_right r,mul_zero]

end Lovasz.Ten.Layers
end

end PartRelayFan

/- Lovasz.RelayRaw -/
section PartRelayRaw

/-! # Incidence of the original weights on selected neighbor sets -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}

omit [Fintype V] in
lemma tick_sum (M : V → V → ℝ) (h : u ∈ S) (B : Finset V) :
    (∑ x ∈ S, ∑ y ∈ S, M x y * tick u B x y) = ∑ y ∈ S ∩ B, M u y := by
  rw [sum_eq_single_of_mem u h]
  · rw [show S ∩ B = S.filter (fun y => y ∈ B) by ext; simp,sum_filter]
    simp [tick,mul_ite]
  exact fun x _ n => by simp [tick,n]

lemma fan_weight (s : Sides R σ) (h : u ∈ S) (B : Finset V) :
    (∑ i ∈ fan R S σ u B, raw R S σ i) = R.mass u (S ∩ B) := by
  have e := twice_arcs s S (fun v w => tick u B v w + tick u B w v)
    (fun _ _ => add_comm _ _)
  rw [← fan_sum s] at e
  simp only [mul_add,sum_add_distrib] at e
  have sym : (∑ x ∈ S, ∑ y ∈ S, R.w x y * tick u B y x) = ∑ y ∈ S ∩ B, R.w u y := by
    rw [sum_comm]
    exact (sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
      congrArg (· * tick u B y x) (R.symm x y)).trans (tick_sum R.w h B)
  rw [tick_sum _ h,sym] at e
  unfold Weight.mass
  linarith only [e]

lemma fan_bound (L : Layer R S σ a d D Λ t) (r : Room d D Λ) (h : u ∈ S) (B : Finset V) :
    R.mass u (S ∩ B) / 2 ≤ t * ∑ i ∈ fan R S σ u B, L.weights.X i ∧
    t * ∑ i ∈ fan R S σ u B, L.weights.X i ≤ 2 * R.mass u (S ∩ B) := by
  rw [← fan_weight L.signs h,Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
  constructor <;> refine sum_le_sum fun i _ => ?_
  · linarith only [L.weights.lower i,mul_le_mul_of_nonneg_right r.half (arc_pos i).le]
  linarith only [L.weights.upper i,mul_le_mul_of_nonneg_right r.half (arc_pos i).le,(arc_pos i).le]

end Lovasz.Ten.Layers
end

end PartRelayRaw

/- Lovasz.RelayCount -/
section PartRelayCount

/-! # Counting a selected subset of independent edge trials -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Nine Lovasz.Nine.Interface Lovasz.Sample Lovasz.Selection Lovasz.Simplified
variable {I B : Type} [Fintype I] [Fintype B] {w : I → ℝ} {k δ Λ : ℝ}

namespace Count

def fail (w : I → ℝ) (k δ : ℝ) (s : Finset I) (x : I → Bool) :=
  δ*k ≤ |(∑ i ∈ s, kept x i) - k * ∑ i ∈ s, w i|

omit [Fintype I] in
lemma reads (s : Finset I) : Depends s (fail w k δ s) := by
  intro x y h
  have eq : ∑ i ∈ s, kept x i = ∑ i ∈ s, kept y i := by
    exact sum_congr rfl fun i m => congrArg Draw.pick (h i m)
  unfold fail
  rw [eq]

lemma tail (s : Finset I) (kp : 0 < k) (dp : 0 < δ)
    (v : Draw.Valid (fun i => k*w i)) :
    prob (draw w k) (fail w k δ s) ≤
      2 * exp (-(δ*k)^2 / (4*(k * (∑ i ∈ s, w i) + δ*k))) := by
  let Z := (experiment I k kp).Z
  have obs (i) : E (draw w k) (Z.obs i) = k*w i := observation kp w i
  have load (i) : Z.load (sel s) i ≤ 1 := by
    have h : univ.filter (fun j => i ∈ Z.use j) = {i} := by
      ext j
      simp [Z,experiment,eq_comm]
    rw [Tests.load,h,sum_singleton,abs_of_nonneg (sel_nn s i)]
    exact sel_le _ _
  have mass : Z.mass (draw w k) (sel s) = k * ∑ i ∈ s, w i := by
    unfold Tests.mass
    simp only [abs_of_nonneg (sel_nn s _),obs]
    rw [sum_sel,Finset.mul_sum]
  have total : E (draw w k) (Z.total (sel s)) = k * ∑ i ∈ s, w i := by
    rw [Z.total_E]
    simp only [obs]
    rw [sum_sel,Finset.mul_sum]
  have eq (x : I → Bool) : Z.total (sel s) x = ∑ i ∈ s, kept x i := by
    unfold Tests.total
    rw [sum_sel]
    rfl
  have h := Z.concentration (p := draw w k) (Draw.law v) (sel s) (by norm_num : (0:ℝ) < 1)
    load (mul_pos dp kp)
  simp only [mass,mul_one,Tests.err,total,eq] at h
  exact h

end Count

end Lovasz.Ten.Layers
end

end PartRelayCount

/- Lovasz.RelayPrice -/
section PartRelayPrice

/-! # Using the existing rounding accuracy for the new local degree tests -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Nine Lovasz.Nine.Interface Lovasz.Sample Lovasz.Selection Lovasz.Simplified
variable {I B : Type} [Fintype I] [Fintype B] {w : I → ℝ} {k δ Λ : ℝ}
variable {d D : ℝ}

namespace Count

/-- A test may use a whole star. Its cost depends on the sum of
trial weights on that star, which is at most one. -/
lemma price {z δ k : ℝ} (r : Room d D Λ) (kp : 0 < k) (dp : 0 < δ) (ds : δ ≤ 1)
    (scale : 8 * 20004 * log Λ ≤ δ^2*k) (zn : 0 ≤ z) (zs : z ≤ 1) :
    2 * exp (-(δ*k)^2 / (4*(k*z+δ*k))) * exp z ≤ Λ^(-(20002:ℝ)) := by
  have lp := r.lp
  have lg : 0 ≤ log Λ := by linarith [r.lg]
  have h : 4*(k*z + δ*k) ≤ 8*k := by
    linarith only [mul_le_of_le_one_right kp.le zs,mul_le_of_le_one_left kp.le ds]
  have c : -(δ*k)^2 / (4*(k*z + δ*k)) ≤ -20004 * log Λ := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right scale kp.le,
      mul_le_mul_of_nonneg_left h (show 0 ≤ 20004 * log Λ by positivity)]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_exp,Real.log_exp,Real.log_rpow lp]
  linarith only [c,zs,r.lg,Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ Λ by linarith [r.large])]

end Count

namespace Admissible
variable (A : Admissible d D Λ k)
include A

lemma err_pos : 0 < error Λ k := by
  have kp := A.pos
  have c := coefficient_pos
  have lg : 0 < log Λ := by linarith [A.room.lg]
  unfold error Interface.tolerance
  positivity

lemma concentration_scale : 8 * 20004 * log Λ ≤ (error Λ k)^2 * k := by
  let b := coefficient*(1+32*64000)
  have kp := A.pos
  have lg : 0 ≤ log Λ := by linarith [A.room.lg]
  have high : 500 ≤ b := by unfold b; linarith only [coefficient_big]
  have e : error Λ k = b*√(log Λ/k) := by unfold b error Interface.tolerance; ring
  rw [e,mul_pow,Real.sq_sqrt (by positivity),mul_assoc (b^2),div_mul_cancel₀ _ kp.ne']
  exact mul_le_mul_of_nonneg_right (by nlinarith only [high]) lg

end Admissible

end Lovasz.Ten.Layers
end

end PartRelayPrice

/- Lovasz.RelayLocal -/
section PartRelayLocal

/-! # Simultaneous concentration with at most two tests reading each edge -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Nine Lovasz.Nine.Interface Lovasz.Sample Lovasz.Selection Lovasz.Simplified
variable {I B : Type} [Fintype I] [Fintype B] {w : I → ℝ} {k δ Λ : ℝ}
variable {d D : ℝ}
namespace Count

lemma affordable' (A : Admissible d D Λ k) (v : Draw.Valid (fun i => k*w i))
    (s : Finset I) (small : ∑ i ∈ s, w i ≤ 1) :
    prob (draw w k) (fail w k (error Λ k) s) * exp (2 * ∑ i ∈ s, w i/2) ≤
      Λ^(-(20002:ℝ)) := by
  have nn := sum_nonneg (s := s) (f := w)
    (fun i _ => nonneg_of_mul_nonneg_right (v i).1 A.pos)
  rw [← Finset.sum_div,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (mul_le_mul_of_nonneg_right (tail s A.pos A.err_pos v) (exp_pos _).le).trans
    (price A.room A.pos A.err_pos (A.small.trans (by norm_num)) A.concentration_scale nn small)

def through (s : B → Finset I) (i : I) := univ.filter fun b => i ∈ s b

theorem guaranteed (A : Admissible d D Λ k) (v : Draw.Valid (fun i => k*w i))
    (s : B → Finset I) (small : ∀ b, ∑ i ∈ s b, w i ≤ 1)
    (few : ∀ i, (through s i).card ≤ 2) :
    Guaranteed (draw w k) (fun i => w i/2) (fun _ => 2*Λ^(-(20002:ℝ)))
      (fun x => ∀ b, ¬ fail w k (error Λ k) (s b) x) := by
  have hp : ∀ i, draw w k i ∈ laws Bool := Draw.law v
  have lp := A.room.lp
  refine Guaranteed.allow_empty hp _ _ s (fun b => fail w k (error Λ k) (s b))
    (fun _ => reads _) (fun b => ?_) (fun i => ?_)
  · have nn : 0 ≤ prob (draw w k) (fail w k (error Λ k) (s b)) := by
      unfold prob
      exact sum_nonneg fun z _ => by split; exact joint_pos _ hp z; exact le_rfl
    have pos : 0 ≤ 2 * ∑ i ∈ s b, w i/2 :=
      mul_nonneg (by norm_num) (sum_nonneg fun i _ =>
        div_nonneg (nonneg_of_mul_nonneg_right (v i).1 A.pos) (by norm_num))
    have bound := affordable' A v (s b) (small b)
    exact ((le_mul_of_one_le_right nn (Real.one_le_exp_iff.mpr pos)).trans bound).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by linarith [A.room.large]) (by norm_num))
  rw [← sum_filter]
  calc
    _ ≤ ∑ _b ∈ univ.filter (fun b => i ∈ s b), Λ^(-(20002:ℝ)) :=
      sum_le_sum fun b _ => affordable' A v _ (small b)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast few i) (by positivity)

end Count

end Lovasz.Ten.Layers
end

end PartRelayLocal

/- Lovasz.RelaySample -/
section PartRelaySample

/-! # Joint rounding and all requested local edge counts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}

/-- In addition to every cut one can monitor specified substars, with
each edge charged at most twice. Empty substars require no events. -/
theorem Layer.sample {B : Type} [Fintype B] (L : Layer R S σ a d D Λ t)
    (A : Admissible d D Λ k) (good : Lovasz.Metric.Good Γ d R)
    (low : Lovasz.Metric.Seven.Low Γ d R)
    (s : B → Finset ↥(arcs R S σ))
    (small : ∀ b, ∑ i ∈ s b, L.weights.X i ≤ 1)
    (few : ∀ i, (Count.through s i).card ≤ 2) :
    ∃ x, Rounded (ori R S σ) L.weights.X k (error Λ k) x ∧
      ∀ b, |(∑ i ∈ s b, kept x i) - k * ∑ i ∈ s b, L.weights.X i| < error Λ k*k := by
  let M := L.batch A good low
  have valid : Draw.Valid (fun i => k * L.weights.X i) :=
    fun i => ⟨mul_nonneg A.pos.le (L.weights.positive i).le, M.cap i⟩
  have tests := Count.guaranteed A valid s small few
  have aux := Interface.guarantee M.rates M.ext M.smooth M.low M.big M.cap M.sh M.one M.mn
    M.small (η := fun i => L.weights.X i / 2)
    (fun i => div_nonneg (L.weights.positive i).le (by norm_num))
    (fun i => by change 2 * (L.weights.X i/2) ≤ L.weights.X i; linarith)
    (trial_scale (by linarith [M.rates.big]) (by linarith [M.big]))
  have bound (i) : 2*Λ^(-(20002:ℝ)) ≤ L.weights.X i/4 :=
    Interface.affordable M.lp M.room (M.low i)
  have h := (aux.combine tests).realize (Draw.law valid)
    (fun i => by linarith only [L.weights.le_one i])
    (fun i => by change 2*Λ^(-(20002:ℝ)) + 2*Λ^(-(20002:ℝ)) ≤ L.weights.X i/2
                 linarith only [bound i])
  obtain ⟨y,_,r,ok⟩ := h
  exact ⟨y,r,fun b => lt_of_not_ge (ok b)⟩

end Lovasz.Ten.Layers
end

end PartRelaySample

/- Lovasz.RelayMeasured -/
section PartRelayMeasured

/-! # The actual simple graph degrees into prescribed neighbor sets -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}

def amount (G : SimpleGraph V) (u : V) (B : Finset V) :=
  ∑ v ∈ B, if G.Adj u v then (1 : ℝ) else 0

lemma fan_kept (s : Sides R σ) (x : ↥(arcs R S σ) → Bool) (u : V) (B : Finset V) :
    (∑ i ∈ fan R S σ u B, kept x i) = amount (graph x s) u B := by
  rw [fan_sum s,← oriented_sum x (fun y z => tick u B y z + tick u B z y)]
  simp only [mul_add,sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  rw [tick_sum _ (mem_univ u) B,tick_sum (fun y z => oriented x z y) (mem_univ u) B,
    univ_inter,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  change entry x u v = if entry x u v = 1 then 1 else 0
  rcases entry_bits x s u v with h|h <;> simp [h]

lemma through_fan (N : V → Finset V) (i : ↥(arcs R S σ)) :
    (Count.through (fun u => fan R S σ u (N u)) i).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (fan_few N i)
  intro u h
  simp only [Count.through,mem_filter] at h ⊢
  exact h

theorem Layer.measured (L : Layer R S σ a d D Λ t) (A : Admissible d D Λ k)
    (good : Lovasz.Metric.Good Γ d R) (low : Lovasz.Metric.Seven.Low Γ d R)
    (N : V → Finset V) :
    ∃ x, Rounded (ori R S σ) L.weights.X k (error Λ k) x ∧
      ∀ u, |amount (graph x L.signs) u (N u) -
        k * ∑ i ∈ fan R S σ u (N u), L.weights.X i| < error Λ k*k := by
  obtain ⟨x,h,test⟩ := L.sample A good low (fun u => fan R S σ u (N u))
    (fun u => fan_small L u _) (through_fan N)
  refine ⟨x,h,fun u => ?_⟩
  rw [← fan_kept L.signs]
  exact test u

end Lovasz.Ten.Layers
end

end PartRelayMeasured

/- Lovasz.RelayMeans -/
section PartRelayMeans

/-! # Expected incident weights for a comparable sublayer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Metric Lovasz.Ten.Returns Lovasz.Unified Filter
variable {J : SimpleGraph V} {P F : Weight V} {θ τ c : ℝ}

lemma Layer.expected (L : Layer R S σ a d D Λ t) (h : u ∈ S) (rm : Room d D Λ)
    (p : 0 < θ) (sub : T ⊆ S) (lo : c*t ≤ τ) (hi : τ ≤ t)
    (mass : θ*τ/4 ≤ R.mass u (frequentSet J u T) ∧
      R.mass u (frequentSet J u T) ≤ 3*θ*τ) :
    c*θ/8 ≤ ∑ i ∈ fan R S σ u (frequentSet J u T), L.weights.X i ∧
    ∑ i ∈ fan R S σ u (frequentSet J u T), L.weights.X i ≤ 6*θ := by
  have est := fan_bound L rm h (frequentSet J u T)
  rw [inter_eq_right.mpr ((frequent_subset J u T).trans sub)] at est
  constructor <;> apply le_of_mul_le_mul_left _ L.row.tp
  · linarith only [mass.1,est.1,mul_le_mul_of_nonneg_left lo p.le]
  linarith only [mass.2,est.2,mul_le_mul_of_nonneg_left hi p.le]

lemma frequent_counts {l m e : ℝ} (p : 0 < θ) (kp : 0 < k) (small : c ≤ 1)
    (lo : c*θ/8 ≤ m) (hi : m ≤ 6*θ)
    (acc : e ≤ c*θ/16) (meas : |l-k*m| < e*k) :
    c*(k*θ)/16 ≤ l ∧ l ≤ 7*(k*θ) := by
  have ep := mul_le_mul_of_nonneg_right acc kp.le
  rw [abs_lt] at meas
  constructor
  · linarith only [mul_le_mul_of_nonneg_left lo kp.le,ep,meas.1]
  linarith only [mul_le_mul_of_nonneg_left hi kp.le,ep,meas.2,
    mul_le_mul_of_nonneg_right small (mul_pos kp p).le,mul_pos kp p]

end Lovasz.Ten.Layers
end

end PartRelayMeans

/- Lovasz.RelaySamplePiece -/
section PartRelaySamplePiece

/-! # Measured frequent degrees on each prescribed piece -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Lovasz.Metric Lovasz.Simplified Lovasz.Sample
variable {H : Weight V} {m : ℕ} {θ κ c τ : ℝ}

include pkg cnt prep

theorem Packets.piece_sample (u : Uniform J F m) (lower : 1 ≤ scale d^500*((m:ℝ)/d))
    (b : Band p j s S t) (part : V → Finset V) (pieces : Pieces p j s S t c part)
    (cp : 0 < c) (cs : c ≤ 1)
    (small : error (ambient d) (scale d^1080)*scale d^500 ≤ c/16) :
    ∃ y, Rounded (ori R S (signs p.A)) (b.layer pkg).weights.X (scale d^1080)
      (error (ambient d) (scale d^1080)) y ∧
    ∀ x ∈ S, let l := amount (graph y (b.layer pkg).signs) x (frequentSet J x (part x))
             let κ := scale d^1080 * ((m:ℝ)/d)
             c*κ/16 ≤ l ∧ l ≤ 7*κ := by
  have r := pkg.2.2.2.1
  have big : 1 ≤ scale d := by linarith only [r.big]
  have A := pkg.2.2.2.2.1 _ (le_self_pow₀ big (by decide : (1080:ℕ) ≠ 0)) le_rfl
  have pos := div_pos u.pos r.dp'
  have acc := relative_error (scale_pos d) cp lower small
  obtain ⟨y,hy,counts⟩ := (b.layer pkg).measured A prep.metric prep.low
    (fun x => frequentSet J x (part x))
  refine ⟨y,hy,?_⟩
  intro x hx
  obtain ⟨sub,v,l,h⟩ := pieces x hx
  have mass := pkg.mass cnt prep u lower l x
  obtain ⟨lo,hi⟩ := (b.layer pkg).expected hx r pos sub h (l.mono b sub) mass
  exact frequent_counts pos A.pos cs lo hi acc (counts x)

end Lovasz.Ten.Layers
end

end PartRelaySamplePiece

/- Lovasz.PacketContact -/
section PartPacketContact

/-! # The contact variation estimate from the auxiliary graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface SimpleGraph
variable {V : Type} [Fintype V] {R : Weight V} {S : Finset V}
  {f : V → ℝ} {t : ℝ} {Γ : SimpleGraph V}
  {σ : V → ℝ} {a d D Λ k α : ℝ} {x : ↥(arcs R S σ) → Bool}

variable {U T : Finset V} {v : ℝ}

/-- A simple contact matrix, with rows indexed by the sources. The
receiving set can include locations outside the auxiliary layer. -/
def crossing (G : SimpleGraph V) (U S : Finset V) (i : ↥U) (j : ↥S) : ℝ :=
  if G.Adj i.val j.val then 1 else 0

lemma crossing_cost (G : SimpleGraph V) (U S : Finset V) (g : V → ℝ) :
    (∑ i : ↥U, ∑ j : ↥S, crossing G U S i j * |g i.val-g j.val|) ≤ edgeCost G g := by
  let z := fun i j => if G.Adj i j then gap g i j else 0
  have nn (i j) : 0 ≤ z i j := by unfold z; split; exact gap_nn _ _ _; exact le_rfl
  have keep (A : Finset V) (h : V → ℝ) (a : ∀ i, 0 ≤ h i) :
      (∑ i : ↥A, h i.val) ≤ ∑ i, h i := by
    rw [← sum_subtype A (fun _ => Iff.rfl) h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => a i)
  refine le_trans ?_ (keep U (fun i => ∑ j, z i j) (fun i => sum_nonneg fun j _ => nn i j))
  refine sum_le_sum fun i _ => le_trans ?_ (keep S (z i.val) (nn i.val))
  exact sum_le_sum fun j _ => by simp [crossing,ite_mul,z,gap]

/-- On a narrow auxiliary layer only the forward and reverse degree
bounds need to be supplied. Variation follows from rounded cuts. -/
def Layer.contacts (L : Layer R T σ a d D Λ v) (A : Admissible d D Λ k)
    {x : ↥(arcs R T σ) → Bool}
    (H : Rounded (ori R T σ) L.weights.X k (error Λ k) x)
    (width : 200*v ≤ α*t)
    (outgoing : ∀ i, k/2 ≤ ∑ j, crossing (graph x L.signs) U S i j)
    (incoming : ∀ j, ∑ i, crossing (graph x L.signs) U S i j ≤ α*k/2) :
    Contacts R S (fun i : ↥U => i.val) t α := by
  refine normalize (crossing (graph x L.signs) U S) A.pos
    (fun i j => by unfold crossing; split <;> norm_num) outgoing incoming ?_
  intro f bin
  refine (crossing_cost _ _ _ _).trans ?_
  rw [edgeCost_eq]
  have l := L.linkenergy A H bin
  have h := mul_le_mul_of_nonneg_right width (mul_nonneg A.pos.le (R.energy_nonneg f))
  linarith only [l,h]

end Lovasz.Ten.Layers
end

end PartPacketContact

/- Lovasz.RelaySupport -/
section PartRelaySupport

/-! # Support of the contact edges and their endpoint counts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}

lemma graph_inside (s : Sides R σ) (e : (graph x s).Adj u v) : u ∈ S ∧ v ∈ S := by
  by_cases a : (u,v) ∈ arcs R S σ
  · exact (arc_data ⟨(u,v),a⟩).1
  by_cases b : (v,u) ∈ arcs R S σ
  · exact (arc_data ⟨(v,u),b⟩).1.symm
  change entry x u v = 1 at e
  simp [entry,oriented,a,b] at e

lemma amount_all (G : SimpleGraph V) (u : V) :
    amount G u univ = ((G.neighborSet u).ncard:ℝ) := by
  have eq : G.neighborSet u = (↑(univ.filter (fun v => G.Adj u v)) : Set V) := by
    ext v
    simp
  rw [eq,Set.ncard_coe_finset,amount,← sum_filter]
  simp

omit [Fintype V] in
lemma amount_out (G : SimpleGraph V) (U S : Finset V) (i : ↥U) :
    (∑ j, crossing G U S i j) = amount G i.val S := by
  rw [amount,sum_subtype S (fun _ => Iff.rfl)]
  rfl

omit [Fintype V] in
lemma amount_in (G : SimpleGraph V) (U S : Finset V) (j : ↥S) :
    (∑ i, crossing G U S i j) = amount G j.val U := by
  rw [amount,sum_subtype U (fun _ => Iff.rfl)]
  refine sum_congr rfl fun i _ => ?_
  simp only [crossing,show G.Adj j.val i.val ↔ G.Adj i.val j.val from G.adj_comm _ _]

lemma amount_cover (cover : ∀ w, G.Adj u w → w ∈ U ∪ S) :
    amount G u univ ≤ amount G u U + amount G u S := by
  have eq (B : Finset V) : amount G u B =
      ∑ v, if v ∈ B then (if G.Adj u v then (1:ℝ) else 0) else 0 := by
    rw [← sum_filter,show univ.filter (fun v => v ∈ B) = B by ext; simp]
    rfl
  rw [eq U,eq S,← sum_add_distrib,amount]
  refine sum_le_sum fun v _ => ?_
  by_cases h : G.Adj u v
  · rcases mem_union.mp (cover v h) with m | m <;> simp only [ite_eq_left m,ite_eq_left h] <;>
      split_ifs <;> norm_num
  simp [h]

end Lovasz.Ten.Layers
end

end PartRelaySupport

/- Lovasz.RelayBridges -/
section PartRelayBridges

/-! # Uniform contact distributions supported by actual edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}

/-- Only edges with one endpoint in each of the given sets are used. -/
structure Bridges (Γ : SimpleGraph V) (R : Weight V) (U S : Finset V) (k t α : ℝ) where
  support : SimpleGraph V
  le : support ≤ Γ
  forward : ∀ i, k/2 ≤ ∑ j, crossing support U S i j
  reverse : ∀ j, ∑ i, crossing support U S i j ≤ α*k/2
  cost : ∀ f, Binary f →
    ∑ i, ∑ j, crossing support U S i j * |R.avg f i.val-R.avg f j.val| ≤
      α*k*t/2*R.energy f

namespace Bridges
variable (B : Bridges Γ R U S k t α)

def uniform (B : Bridges Γ R U S k t α) (kp : 0 < k) :
    Contacts R S (fun i : ↥U => i.val) t α :=
  normalize (crossing B.support U S) kp (fun i j => by
    unfold crossing
    split <;> norm_num) B.forward B.reverse B.cost

lemma uniform_apply (kp : 0 < k) (i : ↥U) (j : ↥S) :
    (B.uniform kp).μ i j = crossing B.support U S i j / amount B.support i.val S := by
  rw [← amount_out B.support U S i]
  rfl

lemma uniform_adj (kp : 0 < k) {i : ↥U} {j : ↥S}
    (nz : (B.uniform kp).μ i j ≠ 0) : Γ.Adj i.val j.val := by
  refine B.le ?_
  by_contra no
  simp [B.uniform_apply,crossing,no] at nz

lemma uniform_bound (kp : 0 < k) (i : ↥U) (j : ↥S) :
    (B.uniform kp).μ i j ≤ 2/k := by
  rw [B.uniform_apply,← amount_out B.support U S i]
  have lo := B.forward i
  have hi : crossing B.support U S i j ≤ 1 := by unfold crossing; split <;> norm_num
  rw [div_le_div_iff₀ (by linarith) kp]
  linarith only [lo,mul_le_mul_of_nonneg_right hi kp.le]

end Bridges

end Lovasz.Ten.Layers
end

end PartRelayBridges

/- Lovasz.RelayForward -/
section PartRelayForward

/-! # Recovering the forward degrees by subtracting reverse degrees -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}

theorem Layer.forward (L : Layer R T σ a d D Λ w) (A : Admissible d D Λ k)
    {y : ↥(arcs R T σ) → Bool}
    (hy : Rounded (ori R T σ) L.weights.X k (error Λ k) y)
    (inc : U ⊆ T) (cov : T ⊆ U ∪ S) (small : δ ≤ 1/4)
    (rev : ∀ u, amount (graph y L.signs) u U ≤ δ*k) (i : ↥U) :
    k/2 ≤ ∑ j, crossing (graph y L.signs) U S i j := by
  rw [amount_out]
  have total : amount (graph y L.signs) i.val univ ≤
      amount (graph y L.signs) i.val U + amount (graph y L.signs) i.val S :=
    amount_cover fun _ e => cov (graph_inside L.signs e).2
  rw [amount_all] at total
  have h := L.degrees hy ⟨i.val,inc i.property⟩
  linarith only [(abs_le.mp h).1,total,rev i.val,
    mul_le_mul_of_nonneg_right small A.pos.le,mul_le_mul_of_nonneg_right A.small A.pos.le]

end Lovasz.Ten.Layers
end

end PartRelayForward

/- Lovasz.RelayReverse -/
section PartRelayReverse

/-! # Small reverse degrees, with a uniform estimate over all vertices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}

theorem Layer.reverse_small (L : Layer R T σ a d D Λ w) (A : Admissible d D Λ k)
    (good : Lovasz.Metric.Good Γ d R) (low : Lovasz.Metric.Seven.Low Γ d R)
    (src : Rows R U r) (inc : U ⊆ T) (thin : 8*r ≤ δ*w) (err : error Λ k ≤ δ/2) :
    ∃ y, Rounded (ori R T σ) L.weights.X k (error Λ k) y ∧
      ∀ u, amount (graph y L.signs) u U ≤ δ*k := by
  obtain ⟨y,hy,test⟩ := L.measured A good low (fun _ => U)
  refine ⟨y,hy,fun u => ?_⟩
  have bound : (∑ i ∈ fan R T σ u U, L.weights.X i) ≤ δ/2 := by
    apply le_of_mul_le_mul_left _ L.row.tp
    by_cases h : u ∈ T
    · have b := (fan_bound L A.room h U).2
      rw [inter_eq_right.mpr inc] at b
      linarith only [b,src.upper u,thin]
    rw [fan_empty h,sum_empty,mul_zero]
    linarith only [thin,src.tp]
  have h : |amount (graph y L.signs) u U - k * ∑ i ∈ fan R T σ u U, L.weights.X i| <
      error Λ k*k := test u
  linarith only [(abs_lt.mp h).2,mul_le_mul_of_nonneg_right err A.pos.le,
    mul_le_mul_of_nonneg_left bound A.pos.le]

end Lovasz.Ten.Layers
end

end PartRelayReverse

/- Lovasz.RelayChoose -/
section PartRelayChoose

/-! # Simultaneous contact degree and variation guarantees -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}

/-- Given an auxiliary layer, use just the edges crossing between the
two sets. The error in each incident count is at most δ k / 2. -/
theorem Layer.bridges (L : Layer R T σ a d D Λ w) (A : Admissible d D Λ k)
    (good : Lovasz.Metric.Good Γ d R) (low : Lovasz.Metric.Seven.Low Γ d R)
    (src : Rows R U r) (inc : U ⊆ T) (cov : T ⊆ U ∪ S)
    (thin : 8*r ≤ δ*w) (width : 100*w ≤ δ*t)
    (small : δ ≤ 1/4) (err : error Λ k ≤ δ/2) :
    Nonempty (Bridges Γ R U S k t (2*δ)) := by
  obtain ⟨y,hy,rev⟩ := L.reverse_small A good low src inc thin err
  refine ⟨⟨graph y L.signs,graph_le y L.signs good,
    L.forward A hy inc cov small rev,?_,?_⟩⟩
  · intro j
    rw [amount_in]
    linarith only [rev j.val]
  intro f bin
  refine (crossing_cost _ _ _ _).trans ?_
  rw [edgeCost_eq]
  linarith only [L.linkenergy A hy bin,mul_le_mul_of_nonneg_right width
    (mul_nonneg A.pos.le (R.energy_nonneg f))]

end Lovasz.Ten.Layers
end

end PartRelayChoose

/- Lovasz.RelayCutoff -/
section PartRelayCutoff

/-! # Rounding an auxiliary width to a whole number of classes -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

variable {m v t δ : ℝ} {u b q k n : ℕ} {Λ : ℝ}

/-- A convenient integer alternative to rounding the geometric mean.
The width of the source is at least the ordinary class width m. -/
lemma choose_classes (mp : 0 < m) (step : m ≤ v) (dp : 0 < δ) (ds : δ ≤ 1/4)
    (light : 1000*v ≤ δ^2*t) :
    ∃ z : ℕ, 0 < z ∧ (z:ℝ)*m + 2*m ≤ t ∧
      8*v ≤ δ*(v+(z:ℝ)*m) ∧ 100*(v+(z:ℝ)*m) ≤ δ*t := by
  let z := ⌈8*v/(δ*m)⌉₊
  have vp := mp.trans_le step
  have lo : 8*v ≤ (z:ℝ)*(δ*m) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hi : (z:ℝ)*(δ*m) ≤ 8*v + δ*m := by
    have e : (z:ℝ) < 8*v/(δ*m) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h := (lt_div_iff₀ (show 0 < δ*m by positivity)).mp
      (show (z:ℝ)-1 < 8*v/(δ*m) by linarith only [e])
    linarith only [h]
  have width : 100*(v+(z:ℝ)*m) ≤ δ*t := by
    apply le_of_mul_le_mul_left _ dp
    linarith only [hi,light,mul_le_mul_of_nonneg_right ds mp.le,
      mul_le_mul_of_nonneg_right ds vp.le,step,vp]
  have tp : 0 < t := pos_of_mul_pos_right (by linarith only [light,vp] : 0 < δ^2*t)
    (sq_nonneg _)
  refine ⟨z,Nat.ceil_pos.mpr (by positivity),?_,?_,width⟩
  · linarith only [width,mul_le_mul_of_nonneg_right ds tp.le,step,vp,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) z) mp.le]
  linarith only [lo,mul_pos dp vp]

end Lovasz.Ten.Layers
end

end PartRelayCutoff

/- Lovasz.RelayJoin -/
section PartRelayJoin

/-! # Combining disjoint layers without changing the assignment -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}

lemma Plan.pos_union : p.pos j s (L ∪ K) = p.pos j s L ∪ p.pos j s K := by
  ext x
  simp only [Plan.pos,Address.bundle_iff,mem_union]
  grind

lemma Plan.neg_union : p.neg j s (M ∪ N) = p.neg j s M ∪ p.neg j s N := by
  ext x
  simp only [Plan.neg,Address.bundle_iff,mem_union]
  grind

lemma Band.join (b : Band p j s S t) (c : Band p j s T w) (dis : Disjoint S T) :
    Band p j s (S ∪ T) (t+w) := by
  obtain ⟨L,M,ne,e,rfl,rfl⟩ := b
  obtain ⟨K,N,_,h,rfl,rfl⟩ := c
  have left : Disjoint (p.pos j s L) (p.pos j s K) :=
    dis.mono subset_union_left subset_union_left
  have right : Disjoint (p.neg j s M) (p.neg j s N) :=
    dis.mono subset_union_right subset_union_right
  refine ⟨L ∪ K,M ∪ N,?_⟩
  rw [Plan.pos_union,Plan.neg_union,card_union_of_disjoint left,
    card_union_of_disjoint right,Nat.cast_add,add_div]
  exact ⟨ne.mono subset_union_left,congrArg₂ (·+·) e h,by ac_rfl,rfl⟩

end Lovasz.Ten.Layers
end

end PartRelayJoin

/- Lovasz.RelayAuxiliary -/
section PartRelayAuxiliary

/-! # Choosing the auxiliary layer on the actual assigned classes -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))

include pkg cnt

theorem Packets.auxiliary (src : Band p j s T v) (tgt : Band p j s S t)
    (dis : Disjoint T S) (dp : 0 < δ) (ds : δ ≤ 1/4) (light : 1000*v ≤ δ^2*t) :
    ∃ Y w, Band p j s Y w ∧ T ⊆ Y ∧ Y ⊆ T ∪ S ∧
      8*v ≤ δ*w ∧ 100*w ≤ δ*t := by
  obtain ⟨z,zp,room,thin,width⟩ := choose_classes (pkg.unit_pos cnt) (pkg.unit_le cnt src)
    dp ds light
  obtain ⟨P,sub,b⟩ := pkg.extract cnt tgt zp room
  exact ⟨T ∪ P,_,src.join b (dis.mono_right sub),subset_union_left,
    union_subset_union (Subset.refl _) sub,thin,width⟩

end Lovasz.Ten.Layers
end

end PartRelayAuxiliary

/- Lovasz.RelayBridgePlan -/
section PartRelayBridgePlan

/-! # Degree and variation bounds for contacts between assigned layers -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)

include pkg

lemma Packets.base_rate : Admissible d (scale d) (ambient d) (scale d) := by
  apply pkg.2.2.2.2.1 _ le_rfl
  exact le_self_pow₀ (by linarith only [pkg.2.2.2.1.big]) (by decide)

include cnt prep

theorem Packets.bridges (src : Band p j s T v) (tgt : Band p j s S t) (dis : Disjoint T S)
    (dp : 0 < δ) (ds : δ ≤ 1/4) (light : 1000*v ≤ δ^2*t)
    (err : error (ambient d) (scale d) ≤ δ/2) :
    Nonempty (Bridges Γ R T S (scale d) t (2*δ)) := by
  obtain ⟨Y,w,b,inc,cov,thin,width⟩ := pkg.auxiliary cnt src tgt dis dp ds light
  exact (b.layer pkg).bridges pkg.base_rate prep.metric prep.low
    (src.layer pkg).row inc cov thin width ds err

end Lovasz.Ten.Layers
end

end PartRelayBridgePlan

/- Lovasz.RelayReceiver -/
section PartRelayReceiver

/-! # A single receiving graph with signed transport for arbitrary contact sets -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}

/-- The same graph can serve all the incoming charges. -/
structure Receiver (Γ : SimpleGraph V) (R : Weight V) (S : Finset V)
    (σ : V → ℝ) (a d D Λ t : ℝ) where
  layer : Layer R S σ a d D Λ t
  allowed : Admissible d D Λ D
  x : ↥(arcs R S σ) → Bool
  rounded : Rounded (ori R S σ) layer.weights.X D (error Λ D) x
  sub : graph x layer.signs ≤ Γ
  connected : (induced x layer.signs).Connected
  degree : ∀ u : ↥S, |(((graph x layer.signs).neighborSet u.val).ncard:ℝ) - D| ≤
    2 * (error Λ D * D)
  variation : ∀ f, Binary f → edgeCost (graph x layer.signs) (R.avg f) ≤ 100*D*t*R.energy f

namespace Receiver

variable (H : Receiver Γ R S σ a d D Λ t)

theorem route (B : Bridges Γ R U S D t α) (an : 0 ≤ α)
    {h : ↥U → ℝ} (cap : ∀ i, |h i| ≤ 1)
    (test : ∀ f, Binary f → |∑ i, h i * R.avg f i.val| ≤ α*t*R.energy f) :
    ∃ l, (ori R S σ).div l = (B.uniform H.allowed.pos).send h ∧
      ∀ i, |l i| ≤ 256000*α/D * kept H.x i :=
  (B.uniform H.allowed.pos).transport H.layer H.allowed H.rounded an cap test

end Receiver

theorem Layer.receive (L : Layer R S σ a d D Λ t) (A : Admissible d D Λ D)
    (good : Lovasz.Metric.Good Γ d R) (low : Lovasz.Metric.Seven.Low Γ d R)
    (conn : Γ.Connected) (ne : S.Nonempty) :
    Nonempty (Receiver Γ R S σ a d D Λ t) := by
  obtain ⟨y,h⟩ := L.rounded A good low
  refine ⟨⟨L,A,y,h,graph_le y L.signs good,L.connected A h good conn ne,L.degrees h,?_⟩⟩
  intro f hf
  rw [edgeCost_eq]
  linarith only [L.linkenergy A h hf]

end Lovasz.Ten.Layers
end

end PartRelayReceiver

/- Lovasz.RelayRouting -/
section PartRelayRouting

/-! # Simultaneous contacts and transport for an entire class assignment -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)

/-- The receiving graph is fixed before the source, the precision, and
the signed charge. All choices take place after the class assignment. -/
def Routing (p : Plan R orig q (ambient d)) (j : Fin q) (s : Draw (Positions p.parts))
    (a : ℕ) : Prop :=
  ∀ S t, Band p j s S t →
  ∃ H : Receiver Γ R S (signs p.A) a d (scale d) (ambient d) t,
  ∀ T v, Band p j s T v → Disjoint T S →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/4 → 1000*v ≤ δ^2*t → error (ambient d) (scale d) ≤ δ/2 →
  ∃ B : Bridges Γ R T S (scale d) t (2*δ),
  ∀ h : ↥T → ℝ, (∀ i, |h i| ≤ 1) →
    (∀ f, Binary f → |∑ i, h i * R.avg f i.val| ≤ 2*δ*t*R.energy f) →
    ∃ l, (ori R S (signs p.A)).div l = (B.uniform H.allowed.pos).send h ∧
      ∀ i, |l i| ≤ 256000*(2*δ)/scale d * kept H.x i

include pkg cnt prep in
theorem Packets.routing : Routing p j s a := by
  intro S t tgt
  obtain ⟨H⟩ := (tgt.layer pkg).receive pkg.base_rate prep.metric prep.low prep.linked tgt.nonempty
  refine ⟨H,?_⟩
  intro T v src dis δ dp ds lt err
  obtain ⟨B⟩ := pkg.bridges cnt prep src tgt dis dp ds lt err
  exact ⟨B,fun _ cap test => H.route B (by positivity) cap test⟩

/-- The two conclusions use exactly the same assignments. -/
theorem eventually_routing :
    ∀ᶠ d : ℕ in atTop, ∀ (U V : Type) [Fintype U] [Fintype V]
      (G : SimpleGraph U) (Γ J : SimpleGraph V) (orig : Γ →g G) (Z : Set U)
      (R : Weight V) (n : ℕ), Seven.Prepared G Γ J orig Z R d n →
      ∃ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
        (s : Draw (Positions p.parts)) (W F : Weight V),
        Packets J d Z.ncard p j s W F ∧ Routing p j s Z.ncard := by
  filter_upwards [eventually_packets] with d choose U V fu fv G Γ J orig Z R n data
  obtain ⟨p,j,s,W,F,pkg⟩ := choose U V G Γ J orig Z R n data
  exact ⟨p,j,s,W,F,pkg,pkg.routing rfl data⟩

end Lovasz.Ten.Layers
end

end PartRelayRouting

/- Lovasz.RelayPrecision -/
section PartRelayPrecision

/-! # Uniform little-o bounds for thin sources and small signed charges -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)

/-- One choice of tolerances works for every graph of a sufficiently
large degree. In particular there is no order dependence in these bounds. -/
theorem routing_precision {ε : ℝ} (ep : 0 < ε) :
    ∃ δ ρ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ 0 < ρ ∧ ρ ≤ 2*δ ∧
      2*δ ≤ ε ∧ 256000*(2*δ) ≤ ε ∧
      (∀ v t : ℝ, v ≤ ρ*t → 1000*v ≤ δ^2*t) ∧
      ∀ᶠ d : ℕ in atTop, error (ambient d) (scale d) ≤ δ/2 := by
  let δ : ℝ := min (1/4) (ε/512000)
  have dp : 0 < δ := lt_min (by norm_num) (by positivity)
  have ds : δ ≤ 1/4 := min_le_left _ _
  have de : δ ≤ ε/512000 := min_le_right _ _
  refine ⟨δ,δ^2/1000,dp,ds,by positivity,?_,?_,?_,?_,?_⟩
  · nlinarith only [ds,dp]
  · linarith only [de,ep]
  · linarith only [de]
  · intro v t h
    linarith only [h]
  filter_upwards [eventually_accurate (show 0 < δ/2 by positivity)] with d h
  exact h _ le_rfl

end Lovasz.Ten.Layers
end

end PartRelayPrecision

/- Lovasz.RelayPacking -/
section PartRelayPacking

/-! # One simple connected graph supplying all the frequent degrees -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Lovasz.Metric Lovasz.Simplified Lovasz.Sample
variable {H : Weight V} {m : ℕ} {θ κ c τ : ℝ}

/-- For a given choice of sublayers use one rounded graph. Its total
degree, frequent degrees, and cut estimates are simultaneous. -/
structure PackingGraph (Γ J : SimpleGraph V) (R : Weight V) (S : Finset V)
    (σ : V → ℝ) (a d D Λ t c κ : ℝ) (part : V → Finset V) where
  layer : Layer R S σ a d D Λ t
  x : ↥(arcs R S σ) → Bool
  rounded : Rounded (ori R S σ) layer.weights.X (D^1080) (error Λ (D^1080)) x
  sub : graph x layer.signs ≤ Γ
  connected : (induced x layer.signs).Connected
  degree : ∀ u : ↥S, |(((graph x layer.signs).neighborSet u.val).ncard:ℝ) - D^1080| ≤
    2 * (error Λ (D^1080) * D^1080)
  frequent : ∀ y ∈ S, let l := amount (graph x layer.signs) y (frequentSet J y (part y))
                      c*κ/16 ≤ l ∧ l ≤ 7*κ

def FrequentLinks (J : SimpleGraph V) (p : Plan R orig q (ambient d)) (j : Fin q)
    (s : Draw (Positions p.parts)) (a : ℕ) : Prop :=
  ∃ m : ℕ, Regular J m ∧ 1 ≤ scale d^500*((m:ℝ)/d) ∧
    let κ := scale d^1080 * ((m:ℝ)/d)
    scale d^580 ≤ κ ∧
    ∀ S t, Band p j s S t → ∀ c, 0 < c → c ≤ 1 →
      error (ambient d) (scale d^1080)*scale d^500 ≤ c/16 →
      ∀ part, Pieces p j s S t c part →
      Nonempty (PackingGraph Γ J R S (signs p.A) a d (scale d) (ambient d) t c κ part)

include pkg cnt prep in
theorem Packets.frequent_links : FrequentLinks J p j s a := by
  have big : 1 ≤ scale d := by linarith only [pkg.2.2.2.1.big]
  obtain ⟨m,h,u,lower⟩ := pkg.frequent_walk prep
  refine ⟨m,h,lower,load_floor big lower,?_⟩
  intro S t b c cp cs small part pieces
  have A := pkg.2.2.2.2.1 _ (le_self_pow₀ big (by decide : (1080:ℕ) ≠ 0)) le_rfl
  obtain ⟨y,hy,test⟩ := pkg.piece_sample cnt prep u lower b part pieces cp cs small
  exact ⟨⟨b.layer pkg,y,hy,graph_le y (b.layer pkg).signs prep.metric,
    (b.layer pkg).connected A hy prep.metric prep.linked b.nonempty,
    (b.layer pkg).degrees hy,test⟩⟩

end Lovasz.Ten.Layers
end

end PartRelayPacking

/- Lovasz.RelayLinks -/
section PartRelayLinks

/-! # Joint transport and frequent counts from one preparation -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Lovasz.Metric Lovasz.Simplified Lovasz.Sample
variable {H : Weight V} {m : ℕ} {θ κ c τ : ℝ}

theorem eventually_links :
    ∀ᶠ d : ℕ in atTop, ∀ (U V : Type) [Fintype U] [Fintype V]
      (G : SimpleGraph U) (Γ J : SimpleGraph V) (orig : Γ →g G) (Z : Set U)
      (R : Weight V) (n : ℕ), Seven.Prepared G Γ J orig Z R d n →
      ∃ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
        (s : Draw (Positions p.parts)) (W F : Weight V),
        Packets J d Z.ncard p j s W F ∧ Routing p j s Z.ncard ∧
        FrequentLinks J p j s Z.ncard := by
  filter_upwards [eventually_routing] with d choose U V fu fv G Γ J orig Z R n data
  obtain ⟨p,j,s,W,F,pkg,route⟩ := choose U V G Γ J orig Z R n data
  exact ⟨p,j,s,W,F,pkg,route,pkg.frequent_links rfl data⟩

end Lovasz.Ten.Layers
end

end PartRelayLinks

/- Lovasz.RelayPieces -/
section PartRelayPieces

/-! # Prescribing a receiving piece for each location -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lovasz.Nine Lovasz.Nine.Interface

def piece (S : Finset V) (color : V → I) (i : I) := S.filter fun x => color x = i

omit [Fintype V] in
lemma piece_sub (S : Finset V) (color : V → I) (i : I) : piece S color i ⊆ S :=
  filter_subset _ _

omit [Fintype V] in
lemma piece_apart (S : Finset V) (color : V → I) (i j : I) (ne : i ≠ j) :
    Disjoint (piece S color i) (piece S color j) :=
  disjoint_left.mpr fun _ h g => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)

omit [Fintype V] in
lemma piece_same (hx : x ∈ S) :
    piece S color (color x) ⊆ S ∧ ∀ y ∈ piece S color (color x), x ∈ piece S color (color y) :=
  ⟨piece_sub _ _ _,fun _ h => mem_filter.mpr ⟨hx,(mem_filter.mp h).2.symm⟩⟩

/-- On S the colors specify its partition. On the sources they specify
the desired destination independently for each source. -/
def Division (p : Plan R orig q (ambient d)) (j : Fin q) (s : Draw (Positions p.parts))
    (S : Finset V) (t c : ℝ) (color : V → I) :=
  ∀ i, ∃ w, Band p j s (piece S color i) w ∧ c*t ≤ w

lemma Division.pieces (h : Division p j s S t c color) :
    Pieces p j s S t c (fun x => piece S color (color x)) :=
  fun x _ => ⟨piece_sub _ _ _,h (color x)⟩

end Trees

end Lovasz.Ten.Layers
end

end PartRelayPieces

/- Lovasz.RelayConstants -/
section PartRelayConstants

/-! # Choosing the capacity and source-to-receiver width ratio uniformly -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lovasz.Nine Lovasz.Nine.Interface

structure Bounds (n d : ℕ) (c ρ δ : ℝ) (C : ℕ) : Prop where
  cp : 0 < c
  cs : c ≤ 1
  pos : 0 < C
  large : 896 ≤ (C:ℝ)*c
  dp : 0 < δ
  ds : δ ≤ 1/4
  small : 200*(C:ℝ)*(2*δ) ≤ 1/2
  thin : 1000*ρ = δ^2*c
  big : 2 ≤ d
  margin : 256*((n:ℝ)+100) ≤ c*scale d^80
  err : error (ambient d) (scale d) ≤ δ/2
  high : error (ambient d) (scale d^1080)*scale d^500 ≤ c/16

lemma eventually_bounds (n : ℕ) (cp : 0 < c) (cs : c ≤ 1) :
    ∃ C : ℕ, ∃ ρ δ : ℝ, 0 < ρ ∧ ∀ᶠ d : ℕ in atTop, Bounds n d c ρ δ C := by
  let C := ⌈896/c⌉₊
  let δ : ℝ := 1/(800*C)
  have pos : 0 < C := Nat.ceil_pos.mpr (by positivity)
  have one : (1:ℝ) ≤ C := by exact_mod_cast pos
  have dp : 0 < δ := by unfold δ; positivity
  have ds : δ ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [one])
  have small : 200*(C:ℝ)*(2*δ) ≤ 1/2 := by
    unfold δ
    field_simp
    norm_num
  refine ⟨C,δ^2*c/1000,δ,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_accurate (show 0 < δ/2 by positivity),
    eventually_high (show 0 < c/16 by positivity),
    scale_grows.eventually (eventually_ge_atTop (256*((n:ℝ)+100)/c)),
    eventually_ready] with d big a b h room
  refine ⟨cp,cs,pos,(div_le_iff₀ cp).mp (Nat.le_ceil _),dp,ds,small,by ring,big,?_,a _ le_rfl,b⟩
  have lo := (div_le_iff₀ cp).mp h
  rw [mul_comm c]
  exact lo.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by linarith only [room.big]) (by decide)) cp.le)

end Trees

end Lovasz.Ten.Layers
end

end PartRelayConstants

/- Lovasz.RelayDeletion -/
section PartRelayDeletion

/-! # Orienting frequent edges away from high indegree on the uncovered vertices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}

def SparseRemainder (G : SimpleGraph V) (M : Finset V) (r : ℝ) : Prop :=
  ∀ T ⊆ M, ∑ x ∈ T, amount G x T ≤ r*T.card

def Later (G : SimpleGraph V) (M : Finset V) (r : ℝ) (rank : V → ℕ) : Prop :=
  ∀ x ∈ M, amount G x (M.filter fun y => rank x ≤ rank y) ≤ r

lemma SparseRemainder.order (h : SparseRemainder G M r) : ∃ rank, Later G M r rank := by
  let K : Kernel V := ⟨fun x y => if G.Adj x y then 1 else 0,
    fun _ _ => by split <;> norm_num⟩
  exact (Kernel.sparse_of_mass (K := K) h).rank

/-- Discard only the edges from an uncovered vertex to uncovered
vertices with greater or equal rank. -/
def useEdge (G : SimpleGraph V) (M : Finset V) (rank : V → ℕ) (x y : V) : ℝ :=
  if G.Adj x y ∧ ¬ (y ∈ M ∧ rank x ≤ rank y) then 1 else 0

lemma use_nn (G : SimpleGraph V) (M : Finset V) (rank : V → ℕ) (x y : V) :
    0 ≤ useEdge G M rank x y := by
  unfold useEdge
  split <;> norm_num

lemma use_adj {y : V} (h : 0 < useEdge G M rank x y) : G.Adj x y := by
  by_contra no
  simp [useEdge,no] at h

lemma Later.outgoing (h : Later G M r rank) (sub : M ⊆ S) (hx : x ∈ M) :
    amount G x S ≤ (∑ y ∈ S, useEdge G M rank x y) + r := by
  refine le_trans ?_ (add_le_add le_rfl (h x hx))
  have eq : M.filter (fun y => rank x ≤ rank y) =
      S.filter (fun y => y ∈ M ∧ rank x ≤ rank y) := by
    ext y
    simp only [mem_filter]
    exact ⟨fun p => ⟨sub p.1,p⟩,fun p => p.2⟩
  rw [eq,amount,amount,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  unfold useEdge
  split_ifs <;> norm_num
  tauto

end Trees

end Lovasz.Ten.Layers
end

end PartRelayDeletion

/- Lovasz.RelayArrival -/
section PartRelayArrival

/-! # Incoming requests at nonpositions and at positions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}

lemma Later.incoming (h : Later G M r rank) (hx : x ∈ M) :
    ∑ y ∈ M, useEdge G M rank y x ≤ r := by
  refine le_trans ?_ (h x hx)
  rw [amount,sum_filter]
  refine sum_le_sum fun y _ => ?_
  by_cases e : G.Adj y x ∧ ¬(x ∈ M ∧ rank y ≤ rank x)
  · have a : rank x ≤ rank y := le_of_not_ge (fun q => e.2 ⟨hx,q⟩)
    rw [useEdge,ite_eq_left e,ite_eq_left a,ite_eq_left e.1.symm]
  rw [useEdge,ite_eq_right e]
  split_ifs <;> norm_num

lemma incoming_all (G : SimpleGraph V) (rank : V → ℕ) (sub : M ⊆ S) (x : V) :
    ∑ y ∈ M, useEdge G M rank y x ≤ amount G x S := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => use_nn _ _ _ _ _)) ?_
  refine sum_le_sum fun y _ => ?_
  unfold useEdge
  split
  · next h => rw [ite_eq_left h.1.symm]
  split <;> norm_num

end Trees

end Lovasz.Ten.Layers
end

end PartRelayArrival

/- Lovasz.RelayConflicts -/
section PartRelayConflicts

/-! # Conflict neighborhoods on a finite set of distinguishable edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {N : E → Finset E}

/-- No edge conflicts with itself. Equal endpoints need not mean equal labels. -/
structure Conflicts (N : E → Finset E) (Δ : ℕ) : Prop where
  symm : ∀ {e f}, f ∈ N e → e ∈ N f
  irrel : ∀ e, e ∉ N e
  degree : ∀ e, (N e).card ≤ Δ

def Compatible (N : E → Finset E) (e : E) (A : Finset E) := ∀ f ∈ A, f ∉ N e

def Clear (N : E → Finset E) (A : Finset E) := ∀ e ∈ A, Compatible N e A

lemma Compatible.subset (h : Compatible N e A) (sub : B ⊆ A) : Compatible N e B :=
  fun f hf => h f (sub hf)

lemma Clear.subset (h : Clear N A) (sub : B ⊆ A) : Clear N B :=
  fun f hf => (h f (sub hf)).subset sub

lemma Clear.insert (h : Clear N A) (law : Conflicts N Δ) (ok : Compatible N e A) :
    Clear N (insert e A) := by
  intro f hf g hg
  rcases mem_insert.mp hf with rfl|a <;> rcases mem_insert.mp hg with rfl|b
  · exact law.irrel _
  · exact ok _ b
  · exact fun x => ok _ a (law.symm x)
  exact h _ a _ b

lemma Clear.join (a : Clear N A) (b : Clear N B) (law : Conflicts N Δ)
    (sep : Disjoint A (B.biUnion N)) : Clear N (A ∪ B) := by
  have h : ∀ e ∈ A, ∀ f ∈ B, e ∉ N f :=
    fun e he f hf x => disjoint_left.mp sep he (mem_biUnion.mpr ⟨f,hf,x⟩)
  intro e he f hf
  rcases mem_union.mp he with l|r <;> rcases mem_union.mp hf with i|j
  · exact a _ l _ i
  · exact fun x => h _ l _ j (law.symm x)
  · exact h _ i _ r
  exact b _ r _ j

lemma Clear.avoid (a : Clear N A) (l : X ⊆ A) (r : B ⊆ A) : Disjoint X (B.biUnion N) := by
  refine disjoint_left.mpr fun _ h e => ?_
  obtain ⟨f,hf,b⟩ := mem_biUnion.mp e
  exact a _ (r hf) _ (l h) b

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayConflicts

/- Lovasz.RelayPull -/
section PartRelayPull

/-! # Restricting a conflict relation to an injective collection of choices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}

variable {I : Type} {N : E → Finset E}

/-- The concrete injection lets the degree bound pass to the restricted labels. -/
def pull [Fintype I] (N : E → Finset E) (f : I → E) (i : I) :=
  univ.filter fun j => f j ∈ N (f i)

lemma pull_iff [Fintype I] {f : I → E} {i j : I} :
    j ∈ pull N f i ↔ f j ∈ N (f i) := by simp [pull]

lemma Conflicts.pullback [Fintype I] (law : Conflicts N Δ) {f : I → E}
    (inj : Function.Injective f) : Conflicts (pull N f) Δ := by
  refine ⟨fun h => pull_iff.mpr (law.symm (pull_iff.mp h)),
    fun i h => law.irrel _ (pull_iff.mp h),?_⟩
  intro i
  have sub : (pull N f i).image f ⊆ N (f i) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact pull_iff.mp hj
  rw [← card_image_of_injective _ inj]
  exact (card_le_card sub).trans (law.degree _)

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayPull

/- Lovasz.RelayEnumerate -/
section PartRelayEnumerate

/-! # Numbering fixed-size subsets of disjoint lists -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}

variable {I : Type} {S : I → Finset E}

lemma enumerate_lists (size : ∀ i, m ≤ (S i).card)
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ f : I × Fin m → E, Function.Injective f ∧ ∀ i k, f (i,k) ∈ S i := by
  choose T sub count using fun i => exists_subset_card_eq (size i)
  let u (i : I) : Fin m ≃ ↥(T i) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,count])).symm
  let f := fun p : I × Fin m => (u p.1 p.2).val
  have mem (i k) : f (i,k) ∈ S i := sub i (u i k).property
  refine ⟨f,?_,mem⟩
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have eq : i = j := by
    by_contra no
    exact disjoint_left.mp (sep i j no) (mem i k) (h.symm ▸ mem j l)
  subst j
  have w : k = l := (u i).injective (Subtype.ext h)
  exact congrArg (fun z => (i,z)) w

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayEnumerate

/- Lovasz.RelaySpan -/
section PartRelaySpan

/-! # Finite closure and one-edge exchanges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}

/-- The closure of graph edges consists of all edges within components.
The selection proof only uses the following three rules. -/
structure Span (E : Type) where
  cl : Finset E → Finset E
  inc : ∀ A, A ⊆ cl A
  absorb : ∀ {A B}, A ⊆ cl B → cl A ⊆ cl B
  swap : ∀ {A e f}, e ∉ cl A → e ∈ cl (insert f A) → f ∈ cl (insert e A)

namespace Span
variable (L : Span E)

lemma mono (h : A ⊆ B) : L.cl A ⊆ L.cl B := L.absorb (h.trans (L.inc B))

lemma append (h : A ⊆ L.cl B) (X : Finset E) : A ∪ X ⊆ L.cl (B ∪ X) :=
  union_subset (h.trans (L.mono subset_union_left)) (subset_union_right.trans (L.inc _))

lemma push (h : A ⊆ L.cl B) (f : E) : insert f A ⊆ L.cl (insert f B) :=
  insert_subset (L.inc _ (mem_insert_self _ _)) (h.trans (L.mono (subset_insert _ _)))

lemma exchange (outside : e ∉ L.cl A) (inside : e ∈ L.cl (insert f A)) :
    insert f A ⊆ L.cl (insert e A) :=
  insert_subset (L.swap outside inside) ((subset_insert _ _).trans (L.inc _))

/-- Replace an element in the designated part X, keeping the rest
intact. An inclusion of closures suffices for the minimization. -/
theorem swap_out (outside : e ∉ L.cl A) (inside : e ∈ L.cl (A ∪ X)) :
    ∃ f ∈ X, A ∪ X ⊆ L.cl (insert e (A ∪ X.erase f)) := by
  induction X using Finset.induction_on with
  | empty => simp [outside] at inside
  | @insert g X hg ih =>
    rw [union_insert] at inside
    by_cases h : e ∈ L.cl (A ∪ X)
    · obtain ⟨f,hf,inc⟩ := ih h
      have ne : g ≠ f := fun w => hg (w.symm ▸ hf)
      refine ⟨f,mem_insert_of_mem hf,?_⟩
      rw [erase_insert_of_ne ne,union_insert,union_insert,insert_comm e g]
      exact L.push inc g
    exact ⟨g,mem_insert_self _ _,by
      rw [erase_insert hg,union_insert]
      exact L.exchange h inside⟩

end Span

end Exchange

end Lovasz.Ten.Layers
end

end PartRelaySpan

/- Lovasz.RelayFlat -/
section PartRelayFlat

/-! # Binary cuts for edges with arbitrary labels and parallel copies -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}
variable {V : Type} {l r : E → V} {u v : V} {a b : V → Bool}
namespace Labels

def Flat (l r : E → V) (A : Finset E) (b : V → Bool) : Prop :=
  ∀ e ∈ A, b (l e) = b (r e)

def Joined (l r : E → V) (A : Finset E) (u v : V) : Prop :=
  ∀ b : V → Bool, Flat l r A b → b u = b v

def Connected (l r : E → V) (A : Finset E) : Prop := ∀ u v, Joined l r A u v

lemma flat_insert (h : Flat l r A b) (eq : b (l e) = b (r e)) : Flat l r (insert e A) b := by
  intro f hf
  rcases mem_insert.mp hf with rfl|x
  · exact eq
  exact h f x

lemma flat_xor (p : Flat l r A a) (q : Flat l r A b) :
    Flat l r A (fun x => Bool.xor (a x) (b x)) := by
  intro f hf
  exact congrArg₂ Bool.xor (p f hf) (q f hf)

lemma xor_same {x y z t : Bool} (p : x ≠ y) (q : z ≠ t) :
    Bool.xor x z = Bool.xor y t := by
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all

lemma xor_cancel {x y z : Bool} (p : Bool.xor x z = Bool.xor y z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

end Labels

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayFlat

/- Lovasz.RelayPaths -/
section PartRelayPaths

/-! # The binary cut criterion is equivalent to paths along the labeled edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}
variable {V : Type} {l r : E → V} {u v : V} {a b : V → Bool}
namespace Labels

/-- Reachability in the undirected multigraph with exactly these edge
labels. Each step can use a label in either direction. -/
inductive Path (l r : E → V) (A : Finset E) : V → V → Prop
  | refl (x : V) : Path l r A x x
  | edge (e : E) (h : e ∈ A) : Path l r A (l e) (r e)
  | reverse {x y} : Path l r A x y → Path l r A y x
  | append {x y z} : Path l r A x y → Path l r A y z → Path l r A x z

lemma Path.joined (p : Path l r A u v) : Joined l r A u v := by
  intro b hb
  induction p with
  | refl => rfl
  | edge e h => exact hb e h
  | reverse _ ih => exact ih.symm
  | append _ _ l r => exact l.trans r

lemma Joined.path (p : Joined l r A u v) : Path l r A u v := by
  let b := fun x => decide (Path l r A u x)
  have h : Flat l r A b := by
    intro e he
    have q : Path l r A (l e) (r e) := .edge e he
    have both : Path l r A u (l e) ↔ Path l r A u (r e) :=
      ⟨fun a => a.append q,fun a => a.append q.reverse⟩
    simp only [b,both]
  have eq := p b h
  exact of_decide_eq_true (eq.symm.trans (decide_eq_true (Path.refl u)))

theorem connected_iff : Connected l r A ↔ ∀ x y, Path l r A x y :=
  ⟨fun h x y => (h x y).path,fun h x y => (h x y).joined⟩

def Tree (l r : E → V) (A : Finset E) : Prop :=
  (∀ x y, Path l r A x y) ∧ ∀ e ∈ A, ¬ Path l r (A.erase e) (l e) (r e)

end Labels

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayPaths

/- Lovasz.RelayState -/
section PartRelayState

/-! # Keeping just the live forest and the set of excluded labels -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}

def Span.Full (L : Span E) (A : Finset E) := ∀ e, e ∈ L.cl A

lemma Span.Full.of_cover (h : L.Full A) (inc : A ⊆ L.cl B) : L.Full B :=
  fun e => L.absorb inc (h e)

/-- K contains both the marked labels and neighbors of fixed labels.
A is the part of the reference forest that remains after deletion. -/
structure Candidate (L : Span E) (N : E → Finset E) (K A B : Finset E) : Prop where
  clear : Clear N B
  out : Disjoint B K
  size : B.card = A.card
  cover : A ⊆ L.cl B
  back : B ⊆ L.cl A

lemma Candidate.refl (clear : Clear N A) (out : Disjoint A K) : Candidate L N K A A :=
  ⟨clear,out,rfl,L.inc _,L.inc _⟩

/-- Saturation is needed for every candidate with the same closure as the live forest. -/
def Saturated (L : Span E) (N : E → Finset E) (K A : Finset E) : Prop :=
  ∀ ⦃B⦄, Candidate L N K A B → ∀ ⦃e⦄, e ∉ K → Compatible N e B → e ∈ L.cl B

def Budget (L : Span E) (m : ℕ) (K A : Finset E) : Prop :=
  ∀ F, L.Full F → K.card + m*A.card < m*F.card

structure State (L : Span E) (N : E → Finset E) (m : ℕ) (K A : Finset E) : Prop where
  clear : Clear N A
  out : Disjoint A K
  count : Budget L m K A
  sat : Saturated L N K A

lemma State.self (h : State L N m K A) : Candidate L N K A A :=
  Candidate.refl h.clear h.out

def SpanningCopies (L : Span E) (P : Fin m → Finset E) : Prop :=
  (∀ i, L.Full (P i)) ∧ ∀ i j, i ≠ j → Disjoint (P i) (P j)

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayState

/- Lovasz.RelayComponents -/
section PartRelayComponents

/-! # Exchange for graph components using the symmetric difference of cuts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}
variable {V : Type} {l r : E → V} {u v : V} {a b : V → Bool}
namespace Labels

lemma swap_joined (no : ¬ Joined l r A (l e) (r e))
    (hit : Joined l r (insert f A) (l e) (r e)) :
    Joined l r (insert e A) (l f) (r f) := by
  unfold Joined at no
  push Not at no
  obtain ⟨a,ha,bad⟩ := no
  have af : a (l f) ≠ a (r f) := fun h => bad (hit a (flat_insert ha h))
  intro b hb
  by_contra bf
  have h : Flat l r A b := fun g hg => hb _ (mem_insert_of_mem hg)
  have z := hit _ (flat_insert (flat_xor ha h) (e := f) (xor_same af bf))
  change Bool.xor (a (l e)) (b (l e)) = Bool.xor (a (r e)) (b (r e)) at z
  rw [hb e (mem_insert_self _ _)] at z
  exact bad (xor_cancel z)

variable [Fintype E]

def closure (l r : E → V) (A : Finset E) :=
  univ.filter fun e => Joined l r A (l e) (r e)

lemma closed : e ∈ closure l r A ↔ Joined l r A (l e) (r e) := by
  simp only [closure,mem_filter,mem_univ,true_and]

def graphical (l r : E → V) : Span E where
  cl := closure l r
  inc _ e he := closed.mpr fun _ h => h e he
  absorb ab _ he := closed.mpr fun b h =>
    closed.mp he b fun _ hf => closed.mp (ab hf) b h
  swap out hit := closed.mpr (swap_joined (fun j => out (closed.mpr j)) (closed.mp hit))

lemma Connected.spans (c : Connected l r A) : (graphical l r).Full A :=
  fun _ => closed.mpr (c _ _)

end Labels

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayComponents

/- Lovasz.RelayExtrema -/
section PartRelayExtrema

/-! # Extremal choices in the finite selection argument -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}

lemma least {I : Type} [Fintype I] (P : I → Prop) (c : I → ℕ) (ex : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → c i ≤ c j := by
  obtain ⟨i,hi⟩ := ex
  obtain ⟨a,ha,b⟩ := exists_min_image (univ.filter P) c ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨a,(mem_filter.mp ha).2,fun j h => b j (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

lemma most {I : Type} [Fintype I] (P : I → Prop) (c : I → ℕ) (ex : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → c j ≤ c i := by
  obtain ⟨i,hi⟩ := ex
  obtain ⟨a,ha,b⟩ := exists_max_image (univ.filter P) c ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨a,(mem_filter.mp ha).2,fun j h => b j (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

lemma smallest [Fintype E] (L : Span E) :
    ∃ F, L.Full F ∧ ∀ X, L.Full X → F.card ≤ X.card :=
  least L.Full card ⟨univ,fun _ => L.inc _ (mem_univ _)⟩

/-- A conflict-free part of a spanning collection of minimum size. -/
def Initial (L : Span E) (N : E → Finset E) (r : ℕ) (A : Finset E) : Prop :=
  Clear N A ∧ ∃ X, L.Full (A ∪ X) ∧ A.card + X.card ≤ r

lemma initial_empty (full : L.Full X) : Initial L N X.card ∅ := by
  exact ⟨by simp [Clear],X,by simpa using full,by simp⟩

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayExtrema

/- Lovasz.RelayStart -/
section PartRelayStart

/-! # The first saturated family by a minimum-size completion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}

lemma initial_saturated {r : ℕ} (law : Conflicts N Δ) (h : Initial L N r A)
    (best : ∀ B, Initial L N r B → B.card ≤ A.card) :
    Saturated L N ∅ A := by
  obtain ⟨_,X,full,le⟩ := h
  intro B b e _ ok
  by_contra no
  have rich : L.Full (B ∪ X) := full.of_cover (L.append b.cover _)
  obtain ⟨f,hf,inc⟩ := L.swap_out no (rich e)
  have ne : e ∉ B := fun x => no (L.inc _ x)
  have count := card_erase_add_one hf
  have cover : L.Full (insert e B ∪ X.erase f) := by
    rw [insert_union]
    exact rich.of_cover inc
  have larger : Initial L N r (insert e B) := by
    refine ⟨b.clear.insert law ok,X.erase f,cover,?_⟩
    rw [card_insert_of_notMem ne,b.size]
    omega
  have fail := best _ larger
  rw [card_insert_of_notMem ne,b.size] at fail
  omega

theorem begin_selection [Fintype E] (L : Span E) (law : Conflicts N Δ) (pos : 0 < m) :
    (∃ A, Clear N A ∧ L.Full A) ∨ ∃ A, State L N m ∅ A := by
  obtain ⟨F,full,minimal⟩ := smallest L
  obtain ⟨A,h,best⟩ := most (Initial L N F.card) card ⟨∅,initial_empty full⟩
  by_cases done : L.Full A
  · exact .inl ⟨A,h.1,done⟩
  refine .inr ⟨A,h.1,by simp,?_,initial_saturated law h best⟩
  obtain ⟨X,cover,le⟩ := h.2
  have ne : 0 < X.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
    intro eq
    simp [eq,done] at cover))
  intro B b
  rw [card_empty,zero_add]
  exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (by omega : A.card < F.card) (minimal B b)) pos

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayStart

/- Lovasz.RelayBarred -/
section PartRelayBarred

/-! # Exclusions paid for by the new fixed edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}

def barred (N : E → Finset E) (K D X : Finset E) : Finset E :=
  (K ∪ D) ∪ X.biUnion N

lemma barred_parts : Disjoint Z (barred N K D X) ↔
    Disjoint Z K ∧ Disjoint Z D ∧ Disjoint Z (X.biUnion N) := by
  simp only [barred,disjoint_union_right,and_assoc]

lemma barred_avoid (b : Candidate L N K A (Y ∪ X)) (out : Disjoint Y D) :
    Disjoint Y (barred N K D X) :=
  barred_parts.mpr ⟨b.out.mono_left subset_union_left,out,
    b.clear.avoid subset_union_left subset_union_right⟩

lemma barred_bound (law : Conflicts N Δ) (many : 2*Δ ≤ m) (small : D.card ≤ Δ)
    (pos : 0 < X.card) : (barred N K D X).card ≤ K.card + m*X.card := by
  have h : (X.biUnion N).card ≤ X.card * Δ := calc
    _ ≤ ∑ e ∈ X, (N e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ X, Δ := sum_le_sum fun e _ => law.degree e
    _ = _ := by rw [sum_const,smul_eq_mul]
  have j := card_union_le (K ∪ D) (X.biUnion N)
  have i := card_union_le K D
  have a := Nat.mul_le_mul_right X.card many
  rw [mul_assoc,mul_comm Δ] at a
  have b := Nat.le_mul_of_pos_left Δ pos
  unfold barred
  omega

lemma Budget.next (h : Budget L m K A) (b : Candidate L N K A (Y ∪ X))
    (sep : Disjoint Y X) (cost : (barred N K D X).card ≤ K.card + m*X.card) :
    Budget L m (barred N K D X) Y := by
  intro F full
  have le := h F full
  rw [← b.size,card_union_of_disjoint sep,mul_add] at le
  omega

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayBarred

/- Lovasz.RelayRestore -/
section PartRelayRestore

/-! # Restoring the fixed part before testing an exchange -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}

lemma Candidate.restore (z : Candidate L N (barred N K D X) Y Z)
    (law : Conflicts N Δ) (b : Candidate L N K A (Y ∪ X))
    (inc : X ⊆ D) (sep : Disjoint Y X) :
    Candidate L N K A (Z ∪ X) := by
  obtain ⟨ok,a,c⟩ := barred_parts.mp z.out
  have free := b.clear.subset (show X ⊆ Y ∪ X from subset_union_right)
  refine ⟨z.clear.join free law c,disjoint_union_left.mpr ⟨ok,b.out.mono_left subset_union_right⟩,
    ?_,b.cover.trans (L.absorb (L.append z.cover X)),?_⟩
  · rw [card_union_of_disjoint (a.mono_right inc),z.size,
      ← card_union_of_disjoint sep,b.size]
  exact (L.append z.back X).trans (L.absorb b.back)

lemma unbarred (law : Conflicts N Δ) (g : e ∉ barred N K D X) (ok : Compatible N e Z) :
    e ∉ K ∧ e ∉ D ∧ Compatible N e (Z ∪ X) := by
  simp only [barred,mem_union,not_or] at g
  refine ⟨g.1.1,g.1.2,?_⟩
  intro f hf
  rcases mem_union.mp hf with h|h
  · exact ok f h
  exact fun i => g.2 (mem_biUnion.mpr ⟨f,h,law.symm i⟩)

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayRestore

/- Lovasz.RelayReplace -/
section PartRelayReplace

/-! # An exchange preserving the old restrictions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}

lemma Candidate.replace (b : Candidate L N K A (Z ∪ X)) (law : Conflicts N Δ)
    (sep : Disjoint Z X) (away : e ∉ Z ∪ X) (live : e ∉ K) (ok : Compatible N e (Z ∪ X))
    (span : e ∈ L.cl (Z ∪ X)) (hf : f ∈ X)
    (inc : Z ∪ X ⊆ L.cl (insert e (Z ∪ X.erase f))) :
    Candidate L N K A (insert e (Z ∪ X.erase f)) := by
  have sub : Z ∪ X.erase f ⊆ Z ∪ X := union_subset_union (Subset.refl _) (erase_subset _ _)
  refine ⟨(b.clear.subset sub).insert law (ok.subset sub),
    disjoint_insert_left.mpr ⟨live,b.out.mono_left sub⟩,?_,
    b.cover.trans (L.absorb inc),?_⟩
  · rw [card_insert_of_notMem (fun h => away (sub h)),
      card_union_of_disjoint (sep.mono_right (erase_subset _ _)),← b.size,
      card_union_of_disjoint sep,add_assoc,card_erase_add_one hf]
  exact insert_subset (L.absorb b.back span) (sub.trans b.back)

lemma fewer (sep : Disjoint Z D) (out : e ∉ D) (hf : f ∈ X) :
    (insert e (Z ∪ X.erase f) ∩ D).card < X.card := by
  have sub : insert e (Z ∪ X.erase f) ∩ D ⊆ X.erase f := by
    intro x hx
    obtain ⟨h,r⟩ := mem_inter.mp hx
    rcases mem_insert.mp h with rfl|t
    · exact (out r).elim
    exact (mem_union.mp t).resolve_left (fun z => disjoint_left.mp sep z r)
  exact (card_le_card sub).trans_lt (card_erase_lt_of_mem hf)

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayReplace

/- Lovasz.RelaySaturate -/
section PartRelaySaturate

/-! # One minimization preserves saturation for every later choice -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}

/-- In place of carrying the entire history of batches, preserve the
universal assertion about all candidates with the same live components. -/
lemma Saturated.next (sat : Saturated L N K A) (law : Conflicts N Δ)
    (b : Candidate L N K A (Y ∪ X)) (inc : X ⊆ D) (sep : Disjoint Y X)
    (least : ∀ C, Candidate L N K A C → X.card ≤ (C ∩ D).card) :
    Saturated L N (barred N K D X) Y := by
  intro Z z e live ok
  by_contra no
  obtain ⟨out,away,all⟩ := unbarred law live ok
  have restored := z.restore law b inc sep
  have forced := sat restored out all
  obtain ⟨f,hf,cover⟩ := L.swap_out no forced
  have fresh : e ∉ Z ∪ X := by
    intro h
    rcases mem_union.mp h with hz|hx
    · exact no (L.inc _ hz)
    exact away (inc hx)
  have zd := (barred_parts.mp z.out).2.1
  have alt := restored.replace law (zd.mono_right inc) fresh out all forced hf cover
  exact (not_lt_of_ge (least _ alt)) (fewer zd away hf)

end Exchange

end Lovasz.Ten.Layers
end

end PartRelaySaturate

/- Lovasz.RelayEscape -/
section PartRelayEscape

/-! # Counting unexcluded edges between the remaining components -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}

variable {P : Fin m → Finset E}

lemma intersections (copies : SpanningCopies L P) (K : Finset E) :
    ∑ i, (P i ∩ K).card ≤ K.card := by
  have sep : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun i => P i ∩ K) := by
    intro i _ j _ ne
    exact (copies.2 _ _ ne).mono inter_subset_left inter_subset_left
  rw [← card_biUnion sep]
  apply card_le_card
  exact biUnion_subset.mpr fun i _ => inter_subset_right

lemma Budget.escape [Fintype E] (h : Budget L m K A) (copies : SpanningCopies L P) :
    ∃ e, e ∉ K ∧ e ∉ L.cl A := by
  by_contra no
  obtain ⟨F,full,minimal⟩ := smallest L
  have le (i : Fin m) : F.card ≤ A.card + (P i ∩ K).card := by
    have inc : P i ⊆ L.cl (A ∪ (P i ∩ K)) := by
      intro e he
      by_cases inK : e ∈ K
      · exact L.inc _ (mem_union_right _ (mem_inter.mpr ⟨he,inK⟩))
      have hit : e ∈ L.cl A := Classical.byContradiction fun bad => no ⟨e,inK,bad⟩
      exact L.mono subset_union_left hit
    exact (minimal _ ((copies.1 i).of_cover inc)).trans (card_union_le _ _)
  have acc := sum_le_sum (s := univ) fun i _ => le i
  rw [sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul] at acc
  have upper := intersections copies K
  have lower := h F full
  omega

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayEscape

/- Lovasz.RelayStep -/
section PartRelayStep

/-! # A strictly smaller live forest with the same counting margin -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}

variable {P : Fin m → Finset E}

lemma State.hit (s : State L N m K A) (out : e ∉ K) (esc : e ∉ L.cl A)
    (b : Candidate L N K A B) : 0 < (B ∩ N e).card := by
  by_contra no
  have ok : Compatible N e B := fun f h x => no (card_pos.mpr ⟨f,mem_inter.mpr ⟨h,x⟩⟩)
  exact esc (L.absorb b.back (s.sat b out ok))

theorem State.step [Fintype E] (s : State L N m K A)
    (law : Conflicts N Δ) (copies : SpanningCopies L P) (many : 2*Δ ≤ m) :
    ∃ Y, Y.card < A.card ∧ ∃ K', State L N m K' Y := by
  obtain ⟨e,out,esc⟩ := s.count.escape copies
  obtain ⟨B,b,best⟩ := least (Candidate L N K A) (fun C => (C ∩ N e).card) ⟨A,s.self⟩
  let X := B ∩ N e
  let Y := B \ N e
  have hit : 0 < X.card := s.hit out esc b
  have eq : Y ∪ X = B := by ext; simp [Y,X]
  have sub : X ⊆ N e := inter_subset_right
  have dis : Disjoint Y (N e) := sdiff_disjoint
  have sep := dis.mono_right sub
  have cand : Candidate L N K A (Y ∪ X) := eq.symm ▸ b
  have cost := barred_bound (K := K) law many (law.degree e) hit
  refine ⟨Y,?_,barred N K (N e) X,cand.clear.subset subset_union_left,
    barred_avoid cand dis,s.count.next cand sep cost,s.sat.next law cand sub sep best⟩
  rw [← cand.size,card_union_of_disjoint sep]
  omega

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayStep

/- Lovasz.RelaySelect -/
section PartRelaySelect

/-! # Selection from disjoint spanning collections under bounded conflicts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}

variable {P : Fin m → Finset E} [Fintype E]

/-- The argument also gives the weak inequality when m is positive. -/
theorem select (law : Conflicts N Δ) (copies : SpanningCopies L P)
    (pos : 0 < m) (many : 2*Δ ≤ m) : ∃ A, Clear N A ∧ L.Full A := by
  rcases begin_selection L law pos with done|⟨B,b⟩
  · exact done
  obtain ⟨A,⟨K,s⟩,low⟩ := least (fun C => ∃ K, State L N m K C) card ⟨B,∅,b⟩
  obtain ⟨Y,lt,h⟩ := s.step law copies many
  exact ((not_lt_of_ge (low Y h)) lt).elim

theorem select_minimal (law : Conflicts N Δ) (copies : SpanningCopies L P)
    (pos : 0 < m) (many : 2*Δ ≤ m) :
    ∃ A, Clear N A ∧ L.Full A ∧ ∀ e ∈ A, e ∉ L.cl (A.erase e) := by
  obtain ⟨A,⟨ok,full⟩,best⟩ := least (fun C => Clear N C ∧ L.Full C) card
    (select law copies pos many)
  refine ⟨A,ok,full,?_⟩
  intro e he inside
  have sub : A ⊆ L.cl (A.erase e) := by
    intro f hf
    by_cases h : f = e
    · rw [h]; exact inside
    exact L.inc _ (mem_erase.mpr ⟨h,hf⟩)
  exact (not_lt_of_ge (best _ ⟨ok.subset (erase_subset _ _),full.of_cover sub⟩))
    (card_erase_lt_of_mem he)

end Exchange

end Lovasz.Ten.Layers
end

end PartRelaySelect

/- Lovasz.RelayTree -/
section PartRelayTree

/-! # A conflict-free spanning tree in a union of connected spanning multigraphs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}
variable {V : Type} {l r : E → V} {u v : V} {a b : V → Bool}
namespace Labels

variable [Fintype E] {P : Fin m → Finset E}

lemma Connected.extend (h : Connected l r B) (full : (graphical l r).Full A) :
    Connected l r A := by
  intro x y b hb
  exact h x y b fun e _ => closed.mp (full e) b hb

/-- Keeping distinct labels handles parallel edges, including edges
repeated in different members of the family. -/
theorem spanning_tree (law : Conflicts N Δ) (pos : 0 < m) (many : 2*Δ ≤ m)
    (each : ∀ i, Connected l r (P i))
    (apart : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    ∃ A, Clear N A ∧ Tree l r A := by
  have copies : SpanningCopies (graphical l r) P :=
    ⟨fun i => (each i).spans,apart⟩
  obtain ⟨A,clear,full,minimal⟩ := select_minimal law copies pos many
  have conn := (each ⟨0,pos⟩).extend full
  refine ⟨A,clear,connected_iff.mp conn,?_⟩
  exact fun e he path => minimal e he (closed.mpr path.joined)

end Labels

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayTree

/- Lovasz.RelayStar -/
section PartRelayStar

/-! # Independent representatives from parallel stars -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}
open Labels
variable {I : Type} [Fintype I] {R : I × Fin m → Finset (I × Fin m)}

def hub (_ : I × Fin m) : Option I := none

def leaf (e : I × Fin m) : Option I := some e.1

def spoke (k : Fin m) : Finset (I × Fin m) := univ.filter fun e => e.2 = k

lemma star_connected (k : Fin m) :
    Connected hub leaf (spoke (I := I) k) := by
  intro u v b hb
  have eq : ∀ x, b none = b x := by
    intro x
    cases x with
    | none => rfl
    | some i => exact hb (i,k) (by simp [spoke])
  exact (eq u).symm.trans (eq v)

omit [Fintype I] in
lemma star_hits {B : Finset (I × Fin m)} (conn : Connected hub leaf B) (i : I) :
    ∃ k, (i,k) ∈ B := by
  by_contra no
  let b := fun x : Option I => decide (x = some i)
  have flat : Flat hub leaf B b := by
    rintro ⟨j,k⟩ h
    have ne : j ≠ i := by
      intro w
      subst j
      exact no ⟨k,h⟩
    simp [b,hub,leaf,ne]
  have := conn none (some i) b flat
  simp [b] at this

theorem star_selection (law : Conflicts R Δ) (pos : 0 < m) (many : 2*Δ ≤ m) :
    ∃ f : I → Fin m, ∀ i j, (j,f j) ∉ R (i,f i) := by
  have sep (k l : Fin m) (ne : k ≠ l) :
      Disjoint (spoke (I := I) k) (spoke l) :=
    disjoint_left.mpr fun _ h g => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)
  obtain ⟨B,ok,t⟩ := spanning_tree law pos many star_connected sep
  choose f hf using star_hits (connected_iff.mpr t.1)
  exact ⟨f,fun i j => ok _ (hf i) _ (hf j)⟩

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayStar

/- Lovasz.RelayFamily -/
section PartRelayFamily

/-! # From a family of connected simple graphs to the labeled tree -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}
variable {V : Type} {l r : E → V} {u v : V} {a b : V → Bool}
namespace Labels

open SimpleGraph

lemma connected_of_graph {G : SimpleGraph V} (conn : G.Connected)
    (edges : ∀ u v, G.Adj u v → ∃ e ∈ A, l e = u ∧ r e = v ∨ l e = v ∧ r e = u) :
    Connected l r A := by
  intro u v b hb
  have h := conn.preconnected u v
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ e ih =>
    refine ih.trans ?_
    obtain ⟨f,hf,a|a⟩ := edges _ _ e
    · rw [← a.1,← a.2]
      exact hb f hf
    rw [← a.1,← a.2]
    exact (hb f hf).symm

/-- Each label has an owner, so the output can only use labeled copies
from the input family. The labels need not exclude parallel copies. -/
theorem family_tree [Fintype E] (G : Fin m → SimpleGraph V) (owner : E → Fin m)
    (law : Conflicts N Δ) (many : 2*Δ < m) (conn : ∀ i, (G i).Connected)
    (edge : ∀ e, (G (owner e)).Adj (l e) (r e))
    (all : ∀ i u v, (G i).Adj u v →
      ∃ e, owner e = i ∧ ((l e = u ∧ r e = v) ∨ (l e = v ∧ r e = u))) :
    ∃ A, Clear N A ∧ Tree l r A ∧ ∀ e ∈ A, (G (owner e)).Adj (l e) (r e) := by
  let P := fun i => univ.filter (fun e => owner e = i)
  have connected (i) : Connected l r (P i) := by
    apply connected_of_graph (conn i)
    intro u v h
    obtain ⟨e,he,sides⟩ := all i u v h
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,sides⟩
  have apart (i j) (ne : i ≠ j) : Disjoint (P i) (P j) :=
    disjoint_left.mpr fun _ x y => ne ((mem_filter.mp x).2.symm.trans (mem_filter.mp y).2)
  obtain ⟨A,h,t⟩ := spanning_tree law (by omega) many.le connected apart
  exact ⟨A,h,t,fun e _ => edge e⟩

end Labels

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayFamily

/- Lovasz.RelayLists -/
section PartRelayLists

/-! # A simultaneous conflict-free choice from the actual input lists -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Exchange
variable {E : Type} {A B C X Y Z D K : Finset E} {e f g : E} {m Δ : ℕ}
variable {L : Span E} {N : E → Finset E}

variable {I : Type} [Fintype I] {S : I → Finset E}

/-- The selected objects are distinct and conflict-free. The input lists
are allowed to be larger than the common lower bound. -/
theorem disjoint_lists (law : Conflicts N Δ) (pos : 0 < m) (many : 2*Δ ≤ m)
    (size : ∀ i, m ≤ (S i).card) (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ f : I → E, (∀ i, f i ∈ S i) ∧ Function.Injective f ∧ ∀ i j, f j ∉ N (f i) := by
  obtain ⟨g,inj,mem⟩ := enumerate_lists size sep
  obtain ⟨u,ok⟩ := star_selection (law.pullback inj) pos many
  refine ⟨fun i => g (i,u i),fun i => mem i _,?_,fun i j h => ok i j (pull_iff.mpr h)⟩
  exact fun _ _ h => congrArg Prod.fst (inj h)

theorem choose_lists (law : Conflicts N Δ) (many : 2*Δ < m)
    (size : ∀ i, m ≤ (S i).card) (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ f : I → E, (∀ i, f i ∈ S i) ∧ Function.Injective f ∧ ∀ i j, f j ∉ N (f i) :=
  disjoint_lists law (by omega) many.le size sep

end Exchange

end Lovasz.Ten.Layers
end

end PartRelayLists

/- Lovasz.RelaySpacing -/
section PartRelaySpacing

/-! # Spacing at distance at least three along a permutation -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Exchange
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}

structure Spacing (near : V → Finset V) : Prop where
  self : ∀ x, x ∈ near x
  symm : ∀ {x y}, y ∈ near x → x ∈ near y
  few : ∀ x, (near x).card ≤ 5

def cycleNear (f : Equiv.Perm V) (x : V) : Finset V :=
  {x, f x, f (f x), f.symm x, f.symm (f.symm x)}

lemma cycle_spacing (f : Equiv.Perm V) : Spacing (cycleNear f) := by
  refine ⟨fun x => by simp [cycleNear],?_,?_⟩
  · intro x y h
    simp only [cycleNear,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [cycleNear]
  intro x
  unfold cycleNear
  have h (a : V) (s : Finset V) := card_insert_le a s
  have a := h x {f x, f (f x), f.symm x, f.symm (f.symm x)}
  have b := h (f x) {f (f x), f.symm x, f.symm (f.symm x)}
  have c := h (f (f x)) {f.symm x, f.symm (f.symm x)}
  have d := h (f.symm x) {f.symm (f.symm x)}
  rw [card_singleton] at d
  omega

lemma switch_spacing : Spacing (fun x : V => {x}) :=
  ⟨fun _ => mem_singleton_self _,fun h => mem_singleton.mpr (mem_singleton.mp h).symm,
    fun _ => by simp⟩

end Trees

end Lovasz.Ten.Layers
end

end PartRelaySpacing

/- Lovasz.RelayCopies -/
section PartRelayCopies

/-! # At most five times the multiplicity conflicts per leaf copy -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Exchange
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}

def nearCopies (near : V → Finset V) (p : V × Fin C) :=
  ((near p.1) ×ˢ (univ : Finset (Fin C))).erase p

lemma near_law (sp : Spacing near) : Conflicts (nearCopies (C := C) near) (5*C) := by
  refine ⟨?_,fun _ => notMem_erase _ _,?_⟩
  · intro x y h
    obtain ⟨ne,w⟩ := mem_erase.mp h
    exact mem_erase.mpr ⟨ne.symm,mem_product.mpr
      ⟨sp.symm (mem_product.mp w).1,mem_univ _⟩⟩
  intro x
  refine (card_le_card (erase_subset _ _)).trans ?_
  rw [card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (sp.few _)

def projectCopy (x : ↥target × Fin C) : V × Fin C := (x.1.val,x.2)

lemma project_injective : Function.Injective (projectCopy (target := target) (C := C)) :=
  fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : V × Fin C => z.2) h)

lemma copy_cover (sp : Spacing near) {a b : ↥target × Fin C} (ne : a ≠ b)
    (h : b.1.val = a.1.val ∨ b.1.val ∈ near a.1.val) :
    b ∈ pull (nearCopies near) projectCopy a := by
  refine pull_iff.mpr (mem_erase.mpr ⟨(project_injective.ne ne).symm,mem_product.mpr ⟨?_,mem_univ _⟩⟩)
  change b.1.val ∈ near a.1.val
  rcases h with e|m
  · rw [e]
    exact sp.self _
  exact m

end Trees

end Lovasz.Ten.Layers
end

end PartRelayCopies

/- Lovasz.RelayBranch -/
section PartRelayBranch

/-! # The child assignment and its reachable levels -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M L : Type} [Fintype I] [Fintype M] [Fintype L] {C n k : ℕ}
  {i j : I} {x y : M ⊕ L} {u v : M} {a b : L}

/-- I indexes sources, M the nonpositions, and L individual leaf copies.
A child belongs to at most one parent and one request at that parent. -/
structure Branch (I M L : Type) (C : ℕ) where
  pick : (I × Fin (200*C)) ⊕ (M × Bool) → M ⊕ L
  inj : Function.Injective pick

namespace Branch
variable (B : Branch I M L C)

def seed (i : I) := univ.image fun r => B.pick (.inl (i,r))

def children : M ⊕ L → Finset (M ⊕ L)
  | .inl u => univ.image fun r => B.pick (.inr (u,r))
  | .inr _ => ∅

/-- Level zero here consists of the children at distance one. -/
def level (i : I) : ℕ → Finset (M ⊕ L)
  | 0 => B.seed i
  | n+1 => (level i n).biUnion B.children

omit [Fintype I] [Fintype M] [Fintype L] in
lemma start : x ∈ B.level i 0 ↔ ∃ r, B.pick (.inl (i,r)) = x := by
  simp [level,seed]

omit [Fintype I] [Fintype M] [Fintype L] in
lemma child : y ∈ B.children x ↔ ∃ u r, x = .inl u ∧ B.pick (.inr (u,r)) = y := by
  cases x <;> simp [children,eq_comm,or_comm]

omit [Fintype I] [Fintype M] [Fintype L] in
lemma next : y ∈ B.level i (n+1) ↔
    ∃ u r, Sum.inl u ∈ B.level i n ∧ B.pick (.inr (u,r)) = y := by
  rw [level,mem_biUnion]
  constructor
  · rintro ⟨x,h,e⟩
    obtain ⟨u,r,rfl,eq⟩ := B.child.mp e
    exact ⟨u,r,h,eq⟩
  rintro ⟨u,r,h,e⟩
  exact ⟨.inl u,h,B.child.mpr ⟨u,r,rfl,e⟩⟩

end Branch

end Trees

end Lovasz.Ten.Layers
end

end PartRelayBranch

/- Lovasz.RelayAncestry -/
section PartRelayAncestry

/-! # Unique source and unique depth for each reachable copy -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M L : Type} {C n k : ℕ}
  {i j : I} {x y : M ⊕ L} {u v : M} {a b : L}
namespace Branch
variable (B : Branch I M L C)

/-- No order assumption is needed once the child requests were assigned
injectively. A source can never occur as the parent of a later step. -/
theorem ancestry (h : x ∈ B.level i n) (g : x ∈ B.level j k) : i = j ∧ n = k := by
  induction n generalizing k x with
  | zero =>
    obtain ⟨r,rfl⟩ := B.start.mp h
    cases k with
    | zero =>
      obtain ⟨s,eq⟩ := B.start.mp g
      exact ⟨(congrArg Prod.fst (Sum.inl.inj (B.inj eq))).symm,rfl⟩
    | succ k =>
      obtain ⟨v,s,_,eq⟩ := B.next.mp g
      exact Sum.inr_ne_inl (B.inj eq) |>.elim
  | succ n ih =>
    obtain ⟨u,r,hu,rfl⟩ := B.next.mp h
    cases k with
    | zero =>
      obtain ⟨s,eq⟩ := B.start.mp g
      exact Sum.inl_ne_inr (B.inj eq) |>.elim
    | succ k =>
      obtain ⟨v,s,hv,eq⟩ := B.next.mp g
      have id : v = u := congrArg Prod.fst (Sum.inr.inj (B.inj eq))
      subst v
      obtain ⟨e,a⟩ := ih hu hv
      exact ⟨e,congrArg Nat.succ a⟩

lemma different_children (ne : x ≠ y) : Disjoint (B.children x) (B.children y) := by
  refine disjoint_left.mpr fun z h g => ?_
  obtain ⟨u,r,rfl,p⟩ := B.child.mp h
  obtain ⟨v,s,rfl,q⟩ := B.child.mp g
  exact ne (congrArg Sum.inl (congrArg Prod.fst (Sum.inr.inj (B.inj (p.trans q.symm)))))

end Branch

end Trees

end Lovasz.Ten.Layers
end

end PartRelayAncestry

/- Lovasz.RelayLeaves -/
section PartRelayLeaves

/-! # Exact growth and leaf counts in each reachable tree -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M L : Type} {C n k : ℕ}
  {i j : I} {x y : M ⊕ L} {u v : M} {a b : L}
namespace Branch
variable (B : Branch I M L C)

lemma first_size (i : I) : (B.level i 0).card = 200*C := by
  have inj : Function.Injective (fun r => B.pick (.inl (i,r))) :=
    fun _ _ h => congrArg Prod.snd (Sum.inl.inj (B.inj h))
  rw [level,seed,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

lemma arity (u : M) : (B.children (.inl u)).card = 2 := by
  have inj : Function.Injective (fun r => B.pick (.inr (u,r))) :=
    fun _ _ h => congrArg Prod.snd (Sum.inr.inj (B.inj h))
  rw [children,card_image_of_injective _ inj,card_univ,Fintype.card_bool]

variable [Fintype L]

def leaves (i : I) (n : ℕ) : Finset L := univ.filter fun a => Sum.inr a ∈ B.level i n

lemma leaf_mem : a ∈ B.leaves i n ↔ Sum.inr a ∈ B.level i n := by simp [leaves]

lemma leaf_count (i : I) (n : ℕ) :
    (B.level i (n+1)).card + 2*(B.leaves i n).card = 2*(B.level i n).card := by
  let S := B.level i n
  have parts : (↑S : Set (M ⊕ L)).PairwiseDisjoint B.children :=
    fun _ _ _ _ h => B.different_children h
  have eq : (B.leaves i n).image (Sum.inr : L → M ⊕ L) =
      S.filter (fun y => ∃ a, y = Sum.inr a) := by
    ext y
    cases y <;> simp [leaf_mem,S]
  have cnt : (B.leaves i n).card =
      ∑ y ∈ S, if ∃ a, y = Sum.inr a then 1 else 0 := by
    rw [← sum_filter,← eq,sum_const,smul_eq_mul,mul_one,
      card_image_of_injective _ Sum.inr_injective]
  rw [level,card_biUnion parts,cnt,Finset.mul_sum,← sum_add_distrib]
  have two : 2*S.card = ∑ _ ∈ S, 2 := by simp [mul_comm]
  rw [two]
  refine sum_congr rfl fun y _ => ?_
  cases y with
  | inl u => simp [B.arity]
  | inr a => simp [children]

end Branch

end Trees

end Lovasz.Ten.Layers
end

end PartRelayLeaves

/- Lovasz.RelayGrowth -/
section PartRelayGrowth

/-! # A single depth with exponentially many leaf copies -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M L : Type} {C n k : ℕ}
  {i j : I} {x y : M ⊕ L} {u v : M} {a b : L}
namespace Branch
variable (B : Branch I M L C)
variable [Fintype M] [Fintype L]

/-- Direct growth gives the slightly larger base 10/7. If every level
has too few leaves, the next level grows strictly forever. -/
theorem many_leaves (i : I) (cp : 0 < C) :
    ∃ n, 40*(C:ℝ)*(10/7:ℝ)^(n+1) ≤ (B.leaves i n).card := by
  by_contra! few
  have expand (n : ℕ) : n < (B.level i n).card ∧
      200*(C:ℝ)*(10/7:ℝ)^n ≤ (B.level i n).card := by
    induction n with
    | zero =>
      rw [B.first_size]
      constructor
      · exact Nat.mul_pos (by decide) cp
      norm_num
    | succ n ih =>
      have eq : ((B.level i (n+1)).card:ℝ) + 2*(B.leaves i n).card =
          2*(B.level i n).card := by exact_mod_cast B.leaf_count i n
      have h := few n
      rw [pow_succ] at h
      have more : ((B.level i n).card:ℝ) < (B.level i (n+1)).card := by
        have pos : 0 < (C:ℝ)*(10/7:ℝ)^n := by positivity
        linarith only [ih.2,eq,h,pos]
      constructor
      · have z := Nat.cast_lt.mp more
        omega
      rw [pow_succ]
      linarith only [ih.2,eq,h]
  exact (not_lt_of_ge (B.level i (Fintype.card (M ⊕ L))).card_le_univ)
    (expand _).1

end Branch

end Trees

end Lovasz.Ten.Layers
end

end PartRelayGrowth

/- Lovasz.RelayGroups -/
section PartRelayGroups

/-! # Whole groups of twenty times the multiplicity at the chosen depth -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M L : Type} {C n k : ℕ}
  {i j : I} {x y : M ⊕ L} {u v : M} {a b : L}
namespace Branch
variable (B : Branch I M L C)
variable [Fintype M] [Fintype L]

def groups (d : ℕ) := ⌈(10/7:ℝ)^d⌉₊

lemma groups_pos (d : ℕ) : 0 < groups d := Nat.ceil_pos.mpr (by positivity)

lemma groups_lower (d : ℕ) : (10/7:ℝ)^d ≤ groups d := Nat.le_ceil _

lemma groups_size {q : ℕ} (h : 40*(C:ℝ)*(10/7:ℝ)^n ≤ q) :
    groups n * (20*C) ≤ q := by
  have lo : 1 ≤ (10/7:ℝ)^n := one_le_pow₀ (by norm_num)
  have hi : (groups n:ℝ) ≤ 2*(10/7:ℝ)^n := by
    have z : (groups n:ℝ) < (10/7:ℝ)^n + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [z,lo]
  have bound := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) C)
  exact_mod_cast (by linarith only [bound,h] :
    (groups n:ℝ)*(20*C) ≤ q)

lemma number {A B : Type} [Fintype A] [Fintype B] (h : Fintype.card A ≤ Fintype.card B) :
    Nonempty (A ↪ B) := by
  let g : Fin (Fintype.card A) ↪ Fin (Fintype.card B) :=
    ⟨Fin.castLE h,fun _ _ e => Fin.ext (congrArg (fun z : Fin (Fintype.card B) => z.val) e)⟩
  exact ⟨(Fintype.equivFin A).toEmbedding.trans (g.trans (Fintype.equivFin B).symm.toEmbedding)⟩

lemma arrange (i : I) (cp : 0 < C) :
    ∃ n, Nonempty ((Fin (groups (n+1)) × Fin (20*C)) ↪ ↥(B.leaves i n)) := by
  obtain ⟨n,h⟩ := B.many_leaves i cp
  refine ⟨n,number ?_⟩
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
  exact groups_size h

end Branch

end Trees

end Lovasz.Ten.Layers
end

end PartRelayGroups

/- Lovasz.RelayDestinations -/
section PartRelayDestinations

/-! # Selecting spaced destinations simultaneously at all the chosen depths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M L : Type} {C n k : ℕ}
  {i j : I} {x y : M ⊕ L} {u v : M} {a b : L}
namespace Branch
variable (B : Branch I M L C)
variable [Fintype M] [Fintype L]
variable [Fintype I]
open Exchange

def Index (n : I → ℕ) := Σ i, Fin (groups (n i + 1))

/-- A choice for every group, jointly injective and conflict-free. -/
theorem destinations {N : L → Finset L} (cp : 0 < C) (law : Conflicts N (5*C)) :
    ∃ (n : I → ℕ) (dest : (Σ i, Fin (groups (n i + 1))) → L),
      (∀ p, dest p ∈ B.leaves p.1 (n p.1)) ∧ Function.Injective dest ∧
      ∀ p q, dest q ∉ N (dest p) := by
  choose n ok using fun i => B.arrange i cp
  let J := Σ i, Fin (groups (n i + 1))
  let e (i : I) := Classical.choice (ok i)
  let g := fun x : J × Fin (20*C) => (e x.1.1 (x.1.2,x.2)).val
  have inj : Function.Injective g := by
    rintro ⟨⟨i,k⟩,r⟩ ⟨⟨j,l⟩,s⟩ h
    have hi := B.leaf_mem.mp (e i (k,r)).property
    have hj := B.leaf_mem.mp (e j (l,s)).property
    change (e i (k,r)).val = (e j (l,s)).val at h
    rw [h] at hi
    have id := (B.ancestry hi hj).1
    subst j
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((e i).injective (Subtype.ext h))
    rfl
  have pos : 0 < 20*C := Nat.mul_pos (by decide) cp
  obtain ⟨f,hf⟩ := star_selection (law.pullback inj) pos (by omega)
  refine ⟨n,fun p => g (p,f p),fun p => (e p.1 (p.2,f p)).property,
    fun _ _ h => congrArg Prod.fst (inj h),fun p q h => hf p q (pull_iff.mpr h)⟩

end Branch

end Trees

end Lovasz.Ten.Layers
end

end PartRelayDestinations

/- Lovasz.RelayPlacement -/
section PartRelayPlacement

/-! # Realizing a child assignment by edges in the ambient graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M L : Type} {C n k : ℕ}
  {i j : I} {x y : M ⊕ L} {u v : M} {a b : L}

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {B : Branch I M L C} {z : V}

/-- Internal vertices have a unique label. Only leaves can have
several copies of the same vertex. -/
structure Placement (G : SimpleGraph V) (B : Branch I M L C) where
  root : I → V
  node : M ⊕ L → V
  roots : Function.Injective root
  apart : ∀ i y, root i ≠ node y
  inner : ∀ u y, node (.inl u) = node y → Sum.inl u = y
  start : ∀ i r, G.Adj (root i) (node (B.pick (.inl (i,r))))
  step : ∀ u r, G.Adj (node (.inl u)) (node (B.pick (.inr (u,r))))

namespace Placement
variable (P : Placement G B)

def Along (P : Placement G B) (i : I) (n : ℕ) (x : M ⊕ L) (z : V) :=
  z = P.root i ∨ z = P.node x ∨
  ∃ k < n, ∃ u : M, Sum.inl u ∈ B.level i k ∧ z = P.node (.inl u)

lemma extend (h : P.Along i n (.inl u) z) (hu : Sum.inl u ∈ B.level i n) (x : M ⊕ L) :
    P.Along i (n+1) x z := by
  rcases h with r|e|⟨k,lt,v,hv,g⟩
  · exact .inl r
  · exact .inr (.inr ⟨n,by omega,u,hu,e⟩)
  exact .inr (.inr ⟨k,by omega,v,hv,g⟩)

lemma fresh (h : Sum.inl u ∈ B.level i n) (hx : x ∈ B.level i (n+1)) :
    ¬ P.Along i n (.inl u) (P.node x) := by
  rintro (a|b|⟨k,lt,v,hv,e⟩)
  · exact P.apart i x a.symm
  · have eq := P.inner _ _ b.symm
    rw [← eq] at hx
    have := (B.ancestry h hx).2
    omega
  have eq := P.inner _ _ e.symm
  rw [← eq] at hx
  have := (B.ancestry hv hx).2
  omega

end Placement

end Trees

end Lovasz.Ten.Layers
end

end PartRelayPlacement

/- Lovasz.RelayRootPath -/
section PartRelayRootPath

/-! # Each reachable child has a simple path of the prescribed length -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M L : Type} {C n k : ℕ}
  {i j : I} {x y : M ⊕ L} {u v : M} {a b : L}

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {B : Branch I M L C} {z : V}
namespace Placement
variable (P : Placement G B)

lemma back (h : x ∈ B.level i n) :
    ∃ p : G.Walk (P.node x) (P.root i), p.IsPath ∧ p.length = n+1 ∧
      ∀ z ∈ p.support, P.Along i n x z := by
  induction n generalizing x with
  | zero =>
    obtain ⟨r,rfl⟩ := B.start.mp h
    refine ⟨.cons (P.start i r).symm .nil,?_,rfl,?_⟩
    · rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.nil,by simp [(P.apart _ _).symm]⟩
    intro z hz
    simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hz
    exact hz.elim (fun e => .inr (.inl e)) (fun e => .inl e)
  | succ n ih =>
    obtain ⟨u,r,hu,rfl⟩ := B.next.mp h
    obtain ⟨p,hp,len,ok⟩ := ih hu
    refine ⟨.cons (P.step u r).symm p,?_,?_,?_⟩
    · exact (Walk.cons_isPath_iff _ _).mpr ⟨hp,fun a => P.fresh hu h (ok _ a)⟩
    · rw [Walk.length_cons,len]
    intro z hz
    rw [Walk.support_cons,List.mem_cons] at hz
    exact hz.elim (fun e => .inr (.inl e)) (fun a => P.extend (ok _ a) hu _)

lemma path (h : x ∈ B.level i n) :
    ∃ p : G.Walk (P.root i) (P.node x), p.IsPath ∧ p.length = n+1 ∧
      ∀ z ∈ p.support, P.Along i n x z := by
  obtain ⟨p,hp,l,m⟩ := P.back h
  exact ⟨p.reverse,hp.reverse,by simpa,by simpa using m⟩

end Placement

end Trees

end Lovasz.Ten.Layers
end

end PartRelayRootPath

/- Lovasz.RelayApart -/
section PartRelayApart

/-! # Independence of path choices for different sources -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M L : Type} {C n k : ℕ}
  {i j : I} {x y : M ⊕ L} {u v : M} {a b : L}

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {B : Branch I M L C} {z : V}
namespace Placement
variable (P : Placement G B)

lemma apart_paths (ne : i ≠ j)
    (ends : P.node (.inr a) ≠ P.node (.inr b))
    (l : P.Along i n (.inr a) z) (r : P.Along j k (.inr b) z) : False := by
  rcases l with l|l|⟨d,_,u,h,l⟩ <;> rcases r with r|r|⟨e,_,v,g,r⟩
  · exact ne (P.roots (l.symm.trans r))
  · exact P.apart _ _ (l.symm.trans r)
  · exact P.apart _ _ (l.symm.trans r)
  · exact P.apart _ _ (r.symm.trans l)
  · exact ends (l.symm.trans r)
  · exact Sum.inl_ne_inr (P.inner _ _ (r.symm.trans l))
  · exact P.apart _ _ (r.symm.trans l)
  · exact Sum.inl_ne_inr (P.inner _ _ (l.symm.trans r))
  have id := Sum.inl.inj (P.inner _ _ (l.symm.trans r))
  subst v
  exact ne (B.ancestry h g).1

end Placement

end Trees

end Lovasz.Ten.Layers
end

end PartRelayApart

/- Lovasz.RelayOptions -/
section PartRelayOptions

/-! # Paths of a common length at each root, with globally spaced destinations -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M L : Type} {C n k : ℕ}
  {i j : I} {x y : M ⊕ L} {u v : M} {a b : L}

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {B : Branch I M L C} {z : V}

open Branch

/-- Every combination of one option per root is a vertex-disjoint
family of paths. All the destination vertices are distinct, even
among the alternatives at a single root. -/
structure Options (G : SimpleGraph V) (start : I → V) (inside target : Finset V)
    (near : V → Finset V) where
  depth : I → ℕ
  dest : (Σ i, Fin (groups (depth i + 1))) → V
  walk : ∀ p : (Σ i, Fin (groups (depth i + 1))), G.Walk (start p.1) (dest p)
  path : ∀ p, (walk p).IsPath
  length : ∀ p, (walk p).length = depth p.1 + 1
  terminal : ∀ p, dest p ∈ target
  unique : Function.Injective dest
  spaced : ∀ p q, p ≠ q → dest q ∉ near (dest p)
  internal : ∀ p z, z ∈ (walk p).support → z = start p.1 ∨ z = dest p ∨ z ∈ inside
  separate : ∀ p q, p.1 ≠ q.1 → Disjoint (walk p).support.toFinset (walk q).support.toFinset

namespace Options
variable {start : I → V} {inside target : Finset V} {near : V → Finset V}
    (O : Options G start inside target near)

def list (i : I) := univ.image (fun k => O.dest ⟨i,k⟩)

lemma list_size (i : I) :
    (10/7:ℝ)^(O.depth i+1) ≤ (O.list i).card := by
  unfold list
  have h : Function.Injective (fun k => O.dest ⟨i,k⟩) := by
    intro k l e
    simpa using O.unique e
  rw [card_image_of_injective _ h,card_univ,Fintype.card_fin]
  exact groups_lower _

end Options

end Trees

end Lovasz.Ten.Layers
end

end PartRelayOptions

/- Lovasz.RelayOffers -/
section PartRelayOffers

/-! # Projected paths after conflicts between leaf copies are removed -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M L : Type} {C n k : ℕ}
  {i j : I} {x y : M ⊕ L} {u v : M} {a b : L}

open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {B : Branch I M L C} {z : V}
namespace Placement
variable (P : Placement G B)
open Exchange Branch
variable [Fintype I] [Fintype M] [Fintype L]
  {inside target : Finset V} {near : V → Finset V} {N : L → Finset L}

theorem options (cp : 0 < C) (law : Conflicts N (5*C))
    (within : ∀ u, P.node (.inl u) ∈ inside)
    (finish : ∀ a, P.node (.inr a) ∈ target)
    (cover : ∀ a b, a ≠ b → P.node (.inr b) = P.node (.inr a) ∨
      P.node (.inr b) ∈ near (P.node (.inr a)) → b ∈ N a) :
    Nonempty (Options G P.root inside target near) := by
  obtain ⟨n,dest,leaves,inj,ok⟩ := B.destinations cp law
  let J := Σ i, Fin (groups (n i+1))
  let endpt (p : J) := P.node (.inr (dest p))
  have unique : Function.Injective endpt := by
    intro p q e
    by_contra no
    exact ok p q (cover _ _ (inj.ne no) (Or.inl e.symm))
  choose walk path len used using fun p : J => P.path (B.leaf_mem.mp (leaves p))
  refine ⟨⟨n,endpt,walk,path,len,fun _ => finish _,unique,?_,?_,?_⟩⟩
  · exact fun p q ne h => ok p q (cover _ _ (inj.ne ne) (.inr h))
  · intro p z hz
    rcases used p z hz with h|h|⟨_,_,u,_,rfl⟩
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr (within u))
  intro p q ne
  have diff : p ≠ q := fun h => ne (congrArg Sigma.fst h)
  exact disjoint_left.mpr fun z h g => P.apart_paths ne (unique.ne diff)
    (used p z (List.mem_toFinset.mp h)) (used q z (List.mem_toFinset.mp g))

end Placement

end Trees

end Lovasz.Ten.Layers
end

end PartRelayOffers

/- Lovasz.RelayMatch -/
section PartRelayMatch

/-! # Hall rounding with unused child copies allowed -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M P L : Type} [Fintype I] [Fintype M] [Fintype P] [Fintype L]
  {C : ℕ} {p : I → M ⊕ P → ℝ} {q : M → M ⊕ P → ℝ}

lemma match_rows (w : I → L → ℝ) (nn : ∀ i j, 0 ≤ w i j)
    (one : ∀ i, ∑ j, w i j = 1) (bound : ∀ j, ∑ i, w i j ≤ 1) :
    ∃ f : I → L, Function.Injective f ∧ ∀ i, 0 < w i (f i) := by
  let r := fun i j => 0 < w i j
  have hall (B : Finset I) : B.card ≤ (univ.filter fun j => ∃ i ∈ B, r i j).card := by
    let allowed := fun j => ∃ i ∈ B, r i j
    have col (j) : (∑ i ∈ B, w i j) ≤ if allowed j then 1 else 0 := by
      split
      · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i j)).trans (bound j)
      next no => exact sum_nonpos fun i hi => le_of_not_gt fun h => no ⟨i,hi,h⟩
    apply Nat.cast_le (α := ℝ) |>.mp
    calc
      _ = ∑ i ∈ B, ∑ j, w i j := by simp [one]
      _ = ∑ j, ∑ i ∈ B, w i j := sum_comm
      _ ≤ ∑ j, if allowed j then (1:ℝ) else 0 := sum_le_sum fun j _ => col j
      _ = _ := by rw [← sum_filter]; simp [allowed]
  exact (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall

end Trees

end Lovasz.Ten.Layers
end

end PartRelayMatch

/- Lovasz.RelaySlots -/
section PartRelaySlots

/-! # Dividing each terminal column equally among its copies -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M P L : Type} [Fintype I] [Fintype M] [Fintype P] [Fintype L]
  {C : ℕ} {p : I → M ⊕ P → ℝ} {q : M → M ⊕ P → ℝ}

def slot : M ⊕ (P × Fin C) → M ⊕ P
  | .inl u => .inl u
  | .inr a => .inr a.1

def divide (w : M ⊕ P → ℝ) : M ⊕ (P × Fin C) → ℝ
  | .inl u => w (.inl u)
  | .inr a => w (.inr a.1) / C

lemma total_slots {w : M ⊕ P → ℝ} (cp : 0 < C) (sum : ∑ y, w y = 1) :
    ∑ x, divide (C := C) w x = 1 := by
  have pos : (0:ℝ) < C := by exact_mod_cast cp
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  rw [Fintype.sum_sum_type] at sum
  simpa only [divide,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ pos.ne'] using sum

omit [Fintype M] [Fintype P] in
lemma slot_pos {w : M ⊕ P → ℝ} {x : M ⊕ (P × Fin C)} (h : 0 < divide w x) :
    0 < w (slot x) := by
  cases x with
  | inl => exact h
  | inr y =>
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg C))) h

end Trees

end Lovasz.Ten.Layers
end

end PartRelaySlots

/- Lovasz.RelaySplit -/
section PartRelaySplit

/-! # Reading child copies as vertices of the layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Exchange
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}

def value : ↥M ⊕ ↥P → V
  | .inl x => x.val
  | .inr x => x.val

lemma value_mem (eq : M ∪ P = S) (y : ↥M ⊕ ↥P) : value y ∈ S := by
  rw [← eq]
  cases y with
  | inl v => exact mem_union_left _ v.property
  | inr v => exact mem_union_right _ v.property

lemma value_unique (dis : Disjoint M P) (u : ↥M) (y : ↥M ⊕ (↥P × Fin C))
    (eq : u.val = value (slot y)) : Sum.inl u = y := by
  cases y with
  | inl z => exact congrArg Sum.inl (Subtype.ext eq)
  | inr z => exact (disjoint_left.mp dis u.property
      (show u.val ∈ P from eq.symm ▸ z.1.property)).elim

lemma value_sum (eq : M ∪ P = S) (dis : Disjoint M P) (f : V → ℝ) :
    ∑ y : ↥M ⊕ ↥P, f (value y) = ∑ z ∈ S, f z := by
  rw [Fintype.sum_sum_type,← eq,sum_union dis,
    sum_subtype M (fun _ => Iff.rfl),sum_subtype P (fun _ => Iff.rfl)]
  rfl

end Trees

end Lovasz.Ten.Layers
end

end PartRelaySplit

/- Lovasz.RelayRequests -/
section PartRelayRequests

/-! # Separate requests at each source and each nonposition -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M P L : Type} [Fintype I] [Fintype M] [Fintype P] [Fintype L]
  {C : ℕ} {p : I → M ⊕ P → ℝ} {q : M → M ⊕ P → ℝ}

structure Requests (p : I → M ⊕ P → ℝ) (q : M → M ⊕ P → ℝ) (C : ℕ) : Prop where
  cp : 0 < C
  src : ∀ i y, 0 ≤ p i y
  inner : ∀ u y, 0 ≤ q u y
  total : ∀ i, ∑ y, p i y = 1
  inner_total : ∀ u, ∑ y, q u y = 1
  light : ∀ y, 200*(C:ℝ)*(∑ i, p i y) ≤ 1/2
  low : ∀ v, (∑ u, q u (.inl v)) ≤ 1/4
  leaf : ∀ a, (∑ u, q u (.inr a)) ≤ (C:ℝ)/4

def row (p : I → M ⊕ P → ℝ) (q : M → M ⊕ P → ℝ) :
    ((I × Fin (200*C)) ⊕ (M × Bool)) → (M ⊕ P → ℝ)
  | .inl r => p r.1
  | .inr r => q r.1

def capacity (C : ℕ) : M ⊕ P → ℝ
  | .inl _ => 1
  | .inr _ => C

lemma Requests.columns (h : Requests p q C) (y : M ⊕ P) :
    ∑ i, row (C := C) p q i y ≤ capacity C y := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [row,sum_const,card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,← Finset.mul_sum]
  cases y with
  | inl v => exact (show _ ≤ (1:ℝ) by linarith only [h.light (.inl v),h.low v])
  | inr a =>
    have big : (1:ℝ) ≤ C := by exact_mod_cast h.cp
    simp only [capacity]
    linarith only [h.light (.inr a),h.leaf a,big]

end Trees

end Lovasz.Ten.Layers
end

end PartRelayRequests

/- Lovasz.RelayChildren -/
section PartRelayChildren

/-! # An integral assignment of all requests to distinct child copies -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
variable {I M P L : Type} [Fintype I] [Fintype M] [Fintype P] [Fintype L]
  {C : ℕ} {p : I → M ⊕ P → ℝ} {q : M → M ⊕ P → ℝ}

theorem Requests.assign (h : Requests p q C) :
    ∃ B : Branch I M (P × Fin C) C,
      (∀ i r, 0 < p i (slot (B.pick (.inl (i,r))))) ∧
      (∀ u r, 0 < q u (slot (B.pick (.inr (u,r))))) := by
  let T := (I × Fin (200*C)) ⊕ (M × Bool)
  let w := fun i : T => divide (C := C) (row (C := C) p q i)
  have nn (i : T) (y) : 0 ≤ w i y := by
    have a (j) : 0 ≤ row (C := C) p q i j := by
      cases i with
      | inl x => exact h.src x.1 _
      | inr x => exact h.inner x.1 _
    cases y with
    | inl => exact a _
    | inr => exact div_nonneg (a _) (Nat.cast_nonneg _)
  have one (i : T) : ∑ y, w i y = 1 := by
    apply total_slots h.cp
    cases i with
    | inl x => exact h.total x.1
    | inr x => exact h.inner_total x.1
  have col (y) : ∑ i, w i y ≤ 1 := by
    cases y with
    | inl u => exact h.columns (.inl u)
    | inr x =>
      have cp : (0:ℝ) < C := by exact_mod_cast h.cp
      simp only [w,divide,← sum_div,div_le_iff₀ cp,one_mul]
      exact h.columns (.inr x.1)
  obtain ⟨f,inj,ok⟩ := match_rows w nn one col
  exact ⟨⟨f,inj⟩,fun i r => slot_pos (ok (.inl (i,r))),fun u r => slot_pos (ok (.inr (u,r)))⟩

end Trees

end Lovasz.Ten.Layers
end

end PartRelayChildren

/- Lovasz.RelayBoard -/
section PartRelayBoard

/-! # From fractional child requests to the simultaneous path options -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Exchange
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}

theorem Requests.paths (h : Requests p q C) (sp : Spacing near) (dis : Disjoint M P)
    (out : Disjoint U (M ∪ P)) (first : ∀ i y, 0 < p i y → G.Adj i.val (value y))
    (step : ∀ u y, 0 < q u y → G.Adj u.val (value y)) :
    Nonempty (Options G (fun i : ↥U => i.val) M P near) := by
  obtain ⟨B,s,b⟩ := h.assign
  let loc : Placement G B := {
    root := fun i => i.val
    node := fun z => value (slot z)
    roots := Subtype.val_injective
    apart := fun i z e => disjoint_left.mp out i.property
      (e.symm ▸ value_mem rfl (slot z))
    inner := value_unique dis
    start := fun i r => first _ _ (s i r)
    step := fun u r => step _ _ (b u r) }
  have law := (near_law (C := C) sp).pullback (project_injective (target := P))
  exact loc.options h.cp law (fun u => u.property) (fun y => y.1.property)
    (fun _ _ => copy_cover sp)

end Trees

end Lovasz.Ten.Layers
end

end PartRelayBoard

/- Lovasz.RelayUniform -/
section PartRelayUniform

/-! # Uniform distribution on the allowed outgoing edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}

def choices (G : SimpleGraph V) (M S : Finset V) (rank : V → ℕ) (x : V) :=
  ∑ y ∈ S, useEdge G M rank x y

def distribution (G : SimpleGraph V) (S : Finset V) (rank : V → ℕ)
    (x : ↥M) (y : ↥M ⊕ ↥P) :=
  useEdge G M rank x.val (value y) / choices G M S rank x.val

lemma dist_nonnegative (G : SimpleGraph V) (S : Finset V) (rank : V → ℕ)
    (x : ↥M) (y : ↥M ⊕ ↥P) : 0 ≤ distribution G S rank x y :=
  div_nonneg (use_nn _ _ _ _ _) (sum_nonneg fun _ _ => use_nn _ _ _ _ _)

lemma dist_adj (x : ↥M) (y : ↥M ⊕ ↥P) (pos : 0 < distribution G S rank x y) :
    G.Adj x.val (value y) := by
  by_contra no
  simp [distribution,useEdge,no] at pos

lemma dist_total (eq : M ∪ P = S) (dis : Disjoint M P)
    (many : ∀ x ∈ M, 0 < choices G M S rank x) (x : ↥M) :
    ∑ y : ↥M ⊕ ↥P, distribution G S rank x y = 1 := by
  unfold distribution
  rw [← sum_div,value_sum eq dis]
  exact div_self (many _ x.property).ne'

lemma dist_column (ap : 0 < a) (many : ∀ x ∈ M, a ≤ choices G M S rank x)
    (y : ↥M ⊕ ↥P) (few : (∑ x ∈ M, useEdge G M rank x (value y)) ≤ b*a) :
    ∑ x : ↥M, distribution G S rank x y ≤ b := by
  have col (x : ↥M) : distribution G S rank x y ≤ useEdge G M rank x.val (value y) / a :=
    div_le_div_of_nonneg_left (use_nn _ _ _ _ _) ap (many _ x.property)
  refine (sum_le_sum (s := univ) fun x _ => col x).trans ?_
  rw [← sum_div,div_le_iff₀ ap]
  rw [sum_subtype M (fun _ => Iff.rfl)] at few
  exact few

end Trees

end Lovasz.Ten.Layers
end

end PartRelayUniform

/- Lovasz.RelayLoad -/
section PartRelayLoad

/-! # The child request loads from induced sparsity and frequent degrees -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}

structure Entrances (G : SimpleGraph V) (U S : Finset V) (C : ℕ) where
  weight : ↥U → V → ℝ
  nn : ∀ i y, 0 ≤ weight i y
  one : ∀ i, ∑ y ∈ S, weight i y = 1
  light : ∀ y ∈ S, 200*(C:ℝ)*(∑ i, weight i y) ≤ 1/2
  edge : ∀ i y, 0 < weight i y → G.Adj i.val y

/-- The scale a is a lower bound on the number of surviving choices;
r bounds the average degree on all uncovered subsets. -/
theorem SparseRemainder.paths {H : SimpleGraph V}
    (sparse : SparseRemainder G M r) (p : Entrances H U S C) (sub : G ≤ H)
    (sp : Spacing near) (cp : 0 < C) (ap : 0 < a) (gap : r ≤ a/4)
    (eq : M ∪ P = S) (dis : Disjoint M P) (out : Disjoint U S)
    (lower : ∀ x ∈ M, 2*a ≤ amount G x S)
    (upper : ∀ x ∈ P, amount G x S ≤ (C:ℝ)/4*a) :
    Nonempty (Options H (fun i : ↥U => i.val) M P near) := by
  have inc : M ⊆ S := eq ▸ subset_union_left
  obtain ⟨rank,h⟩ := sparse.order
  have many (x) (hx : x ∈ M) : a ≤ choices G M S rank x := by
    unfold choices
    linarith only [h.outgoing inc hx,lower x hx,gap,ap]
  let Q := distribution (M := M) (P := P) G S rank
  let W := fun (i : ↥U) (y : ↥M ⊕ ↥P) => p.weight i (value y)
  have req : Requests W Q C := by
    refine ⟨cp,fun i _ => p.nn i _,dist_nonnegative _ _ _,
      fun i => (value_sum eq dis (p.weight i)).trans (p.one _),
      dist_total eq dis (fun x hx => ap.trans_le (many x hx)),
      fun y => p.light _ (value_mem eq y),?_,?_⟩
    · intro v
      apply dist_column ap many
      exact (h.incoming v.property).trans (by linarith only [gap])
    intro v
    apply dist_column ap many
    exact (incoming_all G rank inc v.val).trans (upper _ v.property)
  exact req.paths sp dis (by rwa [eq]) (fun i y m => p.edge i _ m)
    (fun u y pos => sub (dist_adj u y pos))

end Trees

end Lovasz.Ten.Layers
end

end PartRelayLoad

/- Lovasz.TransferHall -/
section PartTransferHall

/-! # The one-sided cut test in the transfer observation

We use Hall's theorem on a copy of every internal vertex on each shore.
An unused vertex is allowed to match its own copy. Each vertex of the
outer boundary of a set can account for at most half a unit of source
weight and half a unit of the cut term.
-/


noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Lovasz.Transfer

variable {X Y V : Type*}

def arc (H : SimpleGraph V) (p : X → V → ℝ) (q : Y → V → ℝ) :
    X ⊕ V → Y ⊕ V → Prop
  | .inl _, .inl _ => False
  | .inl x, .inr v => 0 < p x v
  | .inr v, .inl y => 0 < q y v
  | .inr v, .inr w => v = w ∨ H.Adj v w

variable [Fintype V]

/-- The binary energy, counting a crossing edge at its endpoint outside R. -/
def boundary (H : SimpleGraph V) (R : Finset V) : ℝ :=
  ∑ v ∈ Rᶜ, ((H.neighborSet v ∩ (R : Set V)).ncard : ℝ)

lemma boundary_le (H : SimpleGraph V) (R S : Finset V)
    (covered : ∀ u ∈ R, ∀ v, H.Adj u v → v ∈ S)
    {j : ℝ} (hd : ∀ v, ((H.neighborSet v).ncard : ℝ) ≤ j) :
    boundary H R ≤ ((S \ R).card : ℝ) * j := by
  have eq : boundary H R = ∑ v ∈ S \ R, ((H.neighborSet v ∩ (R : Set V)).ncard : ℝ) := by
    symm
    apply sum_subset (fun v hv => mem_compl.mpr (mem_sdiff.mp hv).2)
    intro v hv out
    have empty : H.neighborSet v ∩ (R : Set V) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact out (mem_sdiff.mpr ⟨covered u hu.2 v (show H.Adj v u from hu.1).symm,
        mem_compl.mp hv⟩)
    simp [empty]
  rw [eq, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v _
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left)).trans (hd v)

variable [Fintype X] [Fintype Y]

def a (p : X → V → ℝ) (v : V) := ∑ x, p x v
def b (q : Y → V → ℝ) (l : ℝ) (v : V) := l * ∑ y, q y v

/-- Only positive-probability entrance and exit edges are used. -/
structure Data (H : SimpleGraph V) (p : X → V → ℝ) (q : Y → V → ℝ) (j l : ℝ) : Prop where
  jpos : 0 < j
  scale : 0 ≤ l ∧ l ≤ 1
  degree : ∀ v, ((H.neighborSet v).ncard : ℝ) ≤ j
  pn : ∀ x v, 0 ≤ p x v
  qn : ∀ y v, 0 ≤ q y v
  pt : ∀ x, ∑ v, p x v = 1
  qt : ∀ y, ∑ v, q y v = 1
  load : ∀ v, a p v + b q l v ≤ 1/2
  cut : ∀ R : Finset V, (∑ v ∈ R, a p v) - (∑ v ∈ R, b q l v) ≤ boundary H R / (2*j)

variable {H : SimpleGraph V} {p : X → V → ℝ} {q : Y → V → ℝ} {j l : ℝ}

lemma Data.sources (d : Data H p q j l) (P : Finset X) (S : Finset V)
    (cover : ∀ x ∈ P, ∀ v, 0 < p x v → v ∈ S) :
    (P.card : ℝ) ≤ ∑ v ∈ S, a p v := by
  calc
    _ = ∑ x ∈ P, ∑ v, p x v := by simp [d.pt]
    _ = ∑ x ∈ P, ∑ v ∈ S, p x v := by
      apply sum_congr rfl
      intro x hx
      symm
      apply sum_subset (subset_univ _)
      intro v _ hv
      exact le_antisymm (le_of_not_gt fun h => hv (cover x hx v h)) (d.pn x v)
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun v _ => sum_le_sum_of_subset_of_nonneg (subset_univ P)
        (fun x _ _ => d.pn x v)

lemma Data.targets (d : Data H p q j l) (R : Finset V) (T : Finset Y)
    (cover : ∀ v ∈ R, ∀ y, 0 < q y v → y ∈ T) :
    (∑ v ∈ R, b q l v) ≤ T.card := by
  unfold b
  rw [← Finset.mul_sum]
  have bd (v : V) (hv : v ∈ R) : ∑ y, q y v = ∑ y ∈ T, q y v := by
    symm
    apply sum_subset (subset_univ _)
    intro y _ hy
    exact le_antisymm (le_of_not_gt fun h => hy (cover v hv y h)) (d.qn y v)
  rw [sum_congr rfl bd,sum_comm]
  refine (mul_le_of_le_one_left (sum_nonneg fun y _ => sum_nonneg fun v _ => d.qn y v)
    d.scale.2).trans ?_
  calc
    _ ≤ ∑ y ∈ T, ∑ v, q y v := sum_le_sum fun y _ =>
      sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun v _ _ => d.qn y v)
    _ = _ := by simp [d.qt]

theorem Data.hall (d : Data H p q j l) (P : Finset X) (R S : Finset V) (T : Finset Y)
    (sub : R ⊆ S) (src : ∀ x ∈ P, ∀ v, 0 < p x v → v ∈ S)
    (dst : ∀ v ∈ R, ∀ y, 0 < q y v → y ∈ T)
    (cross : ∀ u ∈ R, ∀ v, H.Adj u v → v ∈ S) :
    P.card + R.card ≤ T.card + S.card := by
  have ci : boundary H R / (2*j) ≤ ((S \ R).card : ℝ) / 2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) d.jpos)).mpr
    exact (boundary_le H R S cross d.degree).trans_eq (by ring)
  have outside : (∑ v ∈ S \ R, a p v) ≤ ((S \ R).card : ℝ) / 2 := by
    calc
      _ ≤ ∑ _v ∈ S \ R, (1:ℝ)/2 := by
        apply sum_le_sum
        intro v _
        have hn : 0 ≤ b q l v := mul_nonneg d.scale.1 (sum_nonneg fun y _ => d.qn y v)
        exact (le_add_of_nonneg_right hn).trans (d.load v)
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  have card : ((S \ R).card : ℝ) + R.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card sub
  have hc : (P.card : ℝ) + R.card ≤ (T.card : ℝ) + S.card := by
    linarith only [d.sources P S src,d.targets R T dst,(d.cut R).trans ci,outside,card,
      sum_sdiff (f := a p) sub]
  exact_mod_cast hc

theorem Data.assignment (d : Data H p q j l) :
    ∃ f : X ⊕ V → Y ⊕ V, Function.Injective f ∧ ∀ z, arc H p q z (f z) := by
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective (arc H p q)).mp
  intro D
  let N := univ.filter (fun v => ∃ z ∈ D, arc H p q z v)
  have step (z) (hz : z ∈ D) (v) (e : arc H p q z v) : v ∈ N :=
    mem_filter.mpr ⟨mem_univ _,z,hz,e⟩
  change D.card ≤ N.card
  rw [← card_toLeft_add_card_toRight (u := D),← card_toLeft_add_card_toRight (u := N)]
  apply d.hall
  · intro v hv
    exact mem_toRight.mpr (step _ (mem_toRight.mp hv) _ (Or.inl rfl))
  · exact fun _ hx _ h => mem_toRight.mpr (step _ (mem_toLeft.mp hx) _ h)
  · exact fun _ hu _ h => mem_toLeft.mpr (step _ (mem_toRight.mp hu) _ h)
  · exact fun _ hu _ h => mem_toRight.mpr (step _ (mem_toRight.mp hu) _ (Or.inr h))

end Lovasz.Transfer
end

end PartTransferHall

/- Lovasz.Transfer -/
section PartTransfer

/-! # Extracting disjoint paths from the integral assignment at line 276 -/


open SimpleGraph Relation
namespace Lovasz.Transfer
variable {X Y V : Type*} {f : X ⊕ V → Y ⊕ V} {H : SimpleGraph V}
    {p : X → V → ℝ} {q : Y → V → ℝ}

def next (f : X ⊕ V → Y ⊕ V) (a b : X ⊕ V) : Prop :=
  ∃ v, f a = .inr v ∧ b = .inr v

def zone (f : X ⊕ V → Y ⊕ V) (x : X) : Set V :=
  {v | ReflTransGen (next f) (.inl x) (.inr v)}

lemma origin (inj : Function.Injective f) {x x' : X} {a : X ⊕ V}
    (r : ReflTransGen (next f) (.inl x) a)
    (s : ReflTransGen (next f) (.inl x') a) : x = x' := by
  induction r with
  | refl =>
    rcases s.cases_tail with e | ⟨_,_,v,_,h⟩
    · exact Sum.inl.inj e
    · cases h
  | @tail b a r e ih =>
    obtain ⟨v,fb,rfl⟩ := e
    rcases s.cases_tail with h | ⟨c,sc,w,fc,eq⟩
    · cases h
    obtain rfl := Sum.inr.inj eq
    have same := inj (fb.trans fc.symm)
    exact ih (same.symm ▸ sc)

/-- A chain from a source cannot be trapped in a cycle. Otherwise its
finite reachable set would inject into itself while missing the source. -/
lemma reaches_exit [Fintype X] [Fintype V] (inj : Function.Injective f) (x : X) :
    ∃ a y, ReflTransGen (next f) (.inl x) a ∧ f a = .inl y := by
  classical
  by_contra no
  let C := {a : X ⊕ V | ReflTransGen (next f) (.inl x) a}
  have cont (a : C) : ∃ v, f a.val = .inr v := by
    cases eq : f a.val with
    | inl y => exact False.elim (no ⟨a.val,y,a.property,eq⟩)
    | inr v => exact ⟨v,rfl⟩
  choose v hv using cont
  let g : C → C := fun a => ⟨.inr (v a),a.property.tail ⟨v a,hv a,rfl⟩⟩
  have gi : Function.Injective g := by
    intro a b e
    apply Subtype.ext
    apply inj
    rw [hv,hv]
    exact congrArg (Sum.inr (α := Y)) (Sum.inr.inj (congrArg Subtype.val e))
  obtain ⟨a,h⟩ := Finite.surjective_of_injective gi ⟨.inl x,.refl⟩
  have eq : (Sum.inr (v a) : X ⊕ V) = .inl x := congrArg Subtype.val h
  cases eq

lemma internal (ok : ∀ a, arc H p q a (f a)) {x : X} {a : X ⊕ V}
    (r : ReflTransGen (next f) (.inl x) a) :
    ∀ v, a = .inr v → ∃ w z : zone f x, 0 < p x w ∧ z.val = v ∧
      (H.induce (zone f x)).Reachable w z := by
  induction r with
  | refl => intro v e; cases e
  | @tail b a r e ih =>
    intro v ha
    subst a
    have hz : v ∈ zone f x := r.tail e
    let z : zone f x := ⟨v,hz⟩
    obtain ⟨u,h,eq⟩ := e
    obtain rfl := Sum.inr.inj eq
    have arg := ok b
    rw [h] at arg
    cases b with
    | inl x' =>
      have same : x' = x := by
        rcases r.cases_tail with he | ⟨_,_,_,_,bad⟩
        · exact Sum.inl.inj he
        · cases bad
      subst x'
      exact ⟨z,z,arg,rfl,.rfl⟩
    | inr y =>
      obtain ⟨w,t,pos,eqt,path⟩ := ih y rfl
      refine ⟨w,z,pos,rfl,path.trans ?_⟩
      change y = v ∨ H.Adj y v at arg
      rcases arg with same | adj
      · have htz : t = z := Subtype.ext (eqt.trans same)
        rw [htz]
      · apply Adj.reachable
        exact induce_adj.mpr (show H.Adj t.val v by rw [eqt]; exact adj)

/-- A family of vertex-disjoint paths. X and Y are separate external
types. Each path enters H on a positive p-edge, follows a Mathlib simple
path inside its own zone, then leaves on a positive q-edge. An internal
path of length zero is allowed. -/
def LinkedPaths (H : SimpleGraph V) (p : X → V → ℝ) (q : Y → V → ℝ) : Prop :=
  ∃ (y : X → Y) (S : X → Set V), Function.Injective y ∧
    (∀ x x', x ≠ x' → Disjoint (S x) (S x')) ∧
    ∀ x, ∃ a b : S x, 0 < p x a ∧ 0 < q (y x) b ∧
      ∃ w : (H.induce (S x)).Walk a b, w.IsPath

theorem linked_of_assignment [Fintype X] [Fintype V] (inj : Function.Injective f)
    (ok : ∀ z, arc H p q z (f z)) : LinkedPaths H p q := by
  choose a y r h using reaches_exit inj
  refine ⟨y,zone f,?_,?_,?_⟩
  · intro x x' e
    have same := inj ((h x).trans ((congrArg Sum.inl e).trans (h x').symm))
    exact origin inj (r x) (same.symm ▸ r x')
  · intro x x' ne
    exact Set.disjoint_left.mpr fun _ hx hx' => ne (origin inj hx hx')
  · intro x
    have endArc := ok (a x)
    rw [h x] at endArc
    cases e : a x with
    | inl z => rw [e] at endArc; exact False.elim endArc
    | inr v =>
      rw [e] at endArc
      obtain ⟨w,t,pos,et,path⟩ := internal ok (r x) v e
      exact ⟨w,t,pos,show 0 < q (y x) t.val by rw [et]; exact endArc,path.exists_isPath⟩

theorem transfer [Fintype X] [Fintype Y] [Fintype V] {j l : ℝ}
    (d : Data H p q j l) : LinkedPaths H p q := by
  obtain ⟨_,inj,ok⟩ := d.assignment
  exact linked_of_assignment inj ok

end Lovasz.Transfer

end PartTransfer

/- Lovasz.RelayBoundary -/
section PartRelayBoundary

/-! # Edge variation of a binary test equals twice its outer boundary -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Transfer
variable {I O : Type} [Fintype I] [Fintype O]

def outer (G : SimpleGraph V) (S : Finset V) (u v : V) : ℝ :=
  if u ∉ S ∧ v ∈ S ∧ G.Adj u v then 1 else 0

lemma outer_sum (G : SimpleGraph V) (S : Finset V) :
    ∑ u, ∑ v, outer G S u v = boundary G S := by
  rw [boundary,show Sᶜ = univ.filter (fun u => u ∉ S) by ext; simp,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : u ∈ S
  · simp [h,outer]
  have e : G.neighborSet u ∩ (S : Set V) =
      (↑(univ.filter fun v => v ∈ S ∧ G.Adj u v) : Set V) := by
    ext v
    simp [and_comm]
  rw [ite_eq_left h,e,Set.ncard_coe_finset]
  simp only [outer,h,not_false_eq_true,true_and,← sum_filter]
  simp

lemma edge_boundary (G : SimpleGraph V) (S : Finset V) :
    edgeCost G (sel S) = 2 * boundary G S := by
  have h (u v) : (if G.Adj u v then gap (sel S) u v else 0) =
      outer G S u v + outer G S v u := by
    by_cases a : u ∈ S <;> by_cases b : v ∈ S <;> by_cases c : G.Adj u v <;>
      norm_num [outer,gap,sel,a,b,c,G.adj_comm v u]
  simp only [edgeCost,h,sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  rw [outer_sum,two_mul]

end Lovasz.Ten.Layers
end

end PartRelayBoundary

/- Lovasz.RelayInside -/
section PartRelayInside

/-! # The induced receiving graph has the same variation and local degrees -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}

lemma cost_inside (s : Sides R σ) (f : V → ℝ) :
    edgeCost (graph x s) f = edgeCost (induced x s) (restrict S f) := by
  let w := fun y z => if (graph x s).Adj y z then gap f y z else 0
  have eq : (∑ y ∈ S, ∑ z ∈ S, w y z) = ∑ y, ∑ z, w y z := by
    have h (y) : ∑ z ∈ S, w y z = ∑ z, w y z := by
      refine sum_subset (subset_univ _) fun z _ no => ?_
      exact ite_eq_right fun e => no (graph_inside s e).2
    simp_rw [h]
    refine sum_subset (subset_univ _) fun y _ no => sum_eq_zero fun z _ => ?_
    exact ite_eq_right fun e => no (graph_inside s e).1
  refine eq.symm.trans ?_
  rw [sum_subtype S (fun _ => Iff.rfl)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_subtype S (fun _ => Iff.rfl)]
  rfl

lemma degree_inside (s : Sides R σ) (u : ↥S) :
    (((induced x s).neighborSet u).ncard:ℝ) ≤
      (((graph x s).neighborSet u.val).ncard:ℝ) := by
  rw [← amount_all,← amount_all,amount]
  change (∑ v : ↥S, if (graph x s).Adj u.val v.val then (1:ℝ) else 0) ≤ _
  rw [← sum_subtype S (fun _ => Iff.rfl)
    (fun v => if (graph x s).Adj u.val v then (1:ℝ) else 0)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => by split <;> norm_num)

end Lovasz.Ten.Layers
end

end PartRelayInside

/- Lovasz.RelayCrossings -/
section PartRelayCrossings

/-! # Exact cut size on the receiving layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Transfer
variable {I O : Type} [Fintype I] [Fintype O]

lemma layer_boundary (s : Sides R σ) (C : Finset ↥S) :
    (ori R S σ).energy (kept x) (sel C) = boundary (induced x s) C := by
  let B := C.image Subtype.val
  have eq : restrict S (sel B) = sel C := by
    funext u
    have h : u.val ∈ B ↔ u ∈ C := by
      constructor
      · intro b
        obtain ⟨v,hv,e⟩ := mem_image.mp b
        exact (Subtype.ext e : v = u) ▸ hv
      exact fun b => mem_image.mpr ⟨u,b,rfl⟩
    simp [restrict,sel,h]
  have cost := edgeCost_eq x s (sel B)
  rw [cost_inside s,eq,edge_boundary,tv_binary _ _ (sel_binary _)] at cost
  linarith only [cost]

lemma boundary_flow (s : Sides R σ) {l : ↥(arcs R S σ) → ℝ}
    (cost : ∀ i, |l i| ≤ α * kept x i) (C : Finset ↥S) :
    ∑ u ∈ C, (ori R S σ).div l u ≤ α * boundary (induced x s) C := by
  have cut := (ori R S σ).cuts_of_flow l _ cost _ (sel_binary C)
  rw [← layer_boundary s]
  have eq : ∑ u, (ori R S σ).div l u * sel C u = ∑ u ∈ C, (ori R S σ).div l u := by
    have h : univ.filter (fun u => u ∈ C) = C := by ext; simp
    simp only [sel,mul_ite,mul_one,mul_zero,← sum_filter,h]
  rw [eq] at cut
  simp only [Orientation.energy,mul_assoc,← Finset.mul_sum] at cut
  exact (le_abs_self _).trans cut

end Lovasz.Ten.Layers
end

end PartRelayCrossings

/- Lovasz.RelaySigned -/
section PartRelaySigned

/-! # Signed endpoints of a family of paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Transfer
variable {I O : Type} [Fintype I] [Fintype O]
variable {left right : I → ↥U} {C : Contacts R S (fun i : ↥U => i.val) t α}

/-- The endpoints are indexed by a common finite type. Each side is
injective. The two sides can be tested against the same function. -/
def endpoints (left right : I → ↥U) (u : ↥U) :=
  sel (univ.image left) u - sel (univ.image right) u

omit [Fintype V] in
lemma endpoints_cap (left right : I → ↥U) (u : ↥U) :
    |endpoints left right u| ≤ 1 := by
  unfold endpoints sel
  split_ifs <;> norm_num

omit [Fintype V] in
lemma endpoints_pair (inj : Function.Injective left) (inj' : Function.Injective right)
    (g : ↥U → ℝ) :
    ∑ u, endpoints left right u * g u = ∑ i, (g (left i) - g (right i)) := by
  have aux (f : I → ↥U) (a : Function.Injective f) :
      ∑ u, sel (univ.image f) u * g u = ∑ i, g (f i) := by
    have e : univ.filter (fun u => u ∈ univ.image f) = univ.image f := by ext; simp
    simp only [sel,ite_mul,one_mul,zero_mul,← sum_filter,e,sum_image a.injOn]
  simp only [endpoints,sub_mul,sum_sub_distrib,aux _ inj,aux _ inj']

lemma Contacts.net (C : Contacts R S (fun i : ↥U => i.val) t α)
    (inj : Function.Injective left) (inj' : Function.Injective right) (v : ↥S) :
    C.send (endpoints left right) v =
      Transfer.a (fun i => C.μ (left i)) v - Transfer.b (fun i => C.μ (right i)) 1 v := by
  unfold send Transfer.a Transfer.b
  rw [endpoints_pair inj inj' (fun u => C.μ u v),sum_sub_distrib,one_mul]

lemma Contacts.restrict_load (C : Contacts R S (fun i : ↥U => i.val) t α)
    (inj : Function.Injective left) (v : ↥S) :
    ∑ i, C.μ (left i) v ≤ α := by
  have eq : (∑ u ∈ univ.image left, C.μ u v) = ∑ i, C.μ (left i) v :=
    sum_image inj.injOn
  rw [← eq]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => C.nn i v)).trans
    (C.light v)

end Lovasz.Ten.Layers
end

end PartRelaySigned

/- Lovasz.RelayHall -/
section PartRelayHall

/-! # The receiving graph satisfies the one-sided Hall cut test -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Transfer
variable {I O : Type} [Fintype I] [Fintype O]
variable {left right : I → ↥U} {C : Contacts R S (fun i : ↥U => i.val) t α}

namespace Receiver
variable (H : Receiver Γ R S σ a d D Λ t)

lemma max_degree (u : ↥S) :
    (((induced H.x H.layer.signs).neighborSet u).ncard:ℝ) ≤ 2*D := by
  refine (degree_inside H.layer.signs u).trans ?_
  linarith only [(abs_le.mp (H.degree u)).2,
    mul_le_mul_of_nonneg_right H.allowed.small H.allowed.pos.le,H.allowed.pos]

lemma hall (C : Contacts R S (fun i : ↥U => i.val) t α)
    (inj : Function.Injective left) (inj' : Function.Injective right)
    (small : α ≤ 1/1024000)
    {l : ↥(arcs R S σ) → ℝ}
    (eq : (ori R S σ).div l = C.send (endpoints left right))
    (cost : ∀ i, |l i| ≤ 256000*α/D * kept H.x i) :
    Transfer.Data (induced H.x H.layer.signs) (fun i => C.μ (left i))
      (fun i => C.μ (right i)) (2*D) 1 := by
  have dp := H.allowed.pos
  refine ⟨by positivity,⟨zero_le_one,le_rfl⟩,H.max_degree,fun _ _ => C.nn _ _,
    fun _ _ => C.nn _ _,fun _ => C.one _,fun _ => C.one _,?_,?_⟩
  · intro v
    unfold Transfer.a Transfer.b
    rw [one_mul]
    linarith only [C.restrict_load inj v,C.restrict_load inj' v,small]
  intro A
  have stronger (i) : |l i| ≤ (1/(2*(2*D))) * kept H.x i := by
    refine (cost i).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · rw [div_le_div_iff₀ dp (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right small dp.le]
    rcases is_binary H.x i with h|h <;> simp [h]
  have b := boundary_flow H.layer.signs stronger A
  rw [eq,one_div,inv_mul_eq_div] at b
  simp_rw [C.net inj inj'] at b
  rwa [sum_sub_distrib] at b

end Receiver

end Lovasz.Ten.Layers
end

end PartRelayHall

/- Lovasz.RelayPass -/
section PartRelayPass

/-! # From a small signed test to disjoint interior paths in the receiving graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Transfer
variable {I O : Type} [Fintype I] [Fintype O]
variable {left right : I → ↥U} {C : Contacts R S (fun i : ↥U => i.val) t α}

namespace Receiver
variable (H : Receiver Γ R S σ a d D Λ t)

/-- Each endpoint is used once. The interiors lie in disjoint zones in
the chosen receiving graph. An entrance and an exit may meet at one
receiving vertex, so every resulting path has nonempty interior. -/
def Passage (H : Receiver Γ R S σ a d D Λ t) (B : Bridges Γ R U S D t α)
    (left right : I → ↥U) : Prop :=
  ∃ (perm : Equiv.Perm I) (zone : I → Set ↥S),
    (∀ i j, i ≠ j → Disjoint (zone i) (zone j)) ∧
    ∀ i, ∃ u v : zone i, B.support.Adj (left i).val u.val.val ∧
      B.support.Adj (right (perm i)).val v.val.val ∧
      ∃ p : ((induced H.x H.layer.signs).induce (zone i)).Walk u v, p.IsPath

theorem pass (B : Bridges Γ R U S D t α)
    (inj : Function.Injective left) (inj' : Function.Injective right)
    (nn : 0 ≤ α) (small : α ≤ 1/1024000)
    (test : ∀ f, Binary f → |∑ i, (R.avg f (left i).val - R.avg f (right i).val)| ≤
      α*t*R.energy f) : H.Passage B left right := by
  have send (f) (hf : Binary f) :
      |∑ u, endpoints left right u * R.avg f u.val| ≤ α*t*R.energy f := by
    rw [endpoints_pair inj inj' (fun u => R.avg f u.val)]
    exact test f hf
  obtain ⟨l,eq,cost⟩ := H.route B nn (endpoints_cap left right) send
  obtain ⟨perm,zone,one,dis,paths⟩ := Transfer.transfer
    (H.hall (B.uniform H.allowed.pos) inj inj' small eq cost)
  refine ⟨Equiv.ofBijective perm ((Fintype.bijective_iff_injective_and_card _).mpr ⟨one,rfl⟩),zone,dis,fun i => ?_⟩
  obtain ⟨u,v,p,q,h⟩ := paths i
  have adj (x : ↥U) (y : ↥S) (z : 0 < (B.uniform H.allowed.pos).μ x y) :
      B.support.Adj x.val y.val := by
    by_contra no
    simp [B.uniform_apply,crossing,no] at z
  exact ⟨u,v,adj _ _ p,adj _ _ q,h⟩

end Receiver

end Lovasz.Ten.Layers
end

end PartRelayPass

/- Lovasz.RelayDisjoint -/
section PartRelayDisjoint

/-! # Disjointness of the completed paths including their terminals -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Transfer
variable {I O : Type} [Fintype I] [Fintype O]
variable {left right : I → ↥U} {C : Contacts R S (fun i : ↥U => i.val) t α}

omit [Fintype I] [Fintype V] in
lemma separate_ends (inj : Function.Injective left) (inj' : Function.Injective right)
    (no : ∀ i j, left i ≠ right j) {i j : I} (ne : i ≠ j) {x : V}
    (h : x = (left i).val ∨ x = (right i).val)
    (g : x = (left j).val ∨ x = (right j).val) : False := by
  rcases h with rfl|rfl <;> rcases g with a|a
  · exact ne (inj (Subtype.ext a))
  · exact no i j (Subtype.ext a)
  · exact no j i (Subtype.ext a.symm)
  exact ne (inj' (Subtype.ext a))

omit [Fintype V] [Fintype I] in
lemma separate_zones (inj : Function.Injective left) (inj' : Function.Injective right)
    (no : ∀ i j, left i ≠ right j) (dis : Disjoint U S)
    {zone : I → Set ↥S} (sep : ∀ i j, i ≠ j → Disjoint (zone i) (zone j))
    {i j : I} (ne : i ≠ j) {x : V}
    (h : x = (left i).val ∨ x = (right i).val ∨ ∃ w ∈ zone i, w.val = x)
    (g : x = (left j).val ∨ x = (right j).val ∨ ∃ w ∈ zone j, w.val = x) : False := by
  rw [← or_assoc] at h g
  have mem (i) (e : x = (left i).val ∨ x = (right i).val) : x ∈ U := by
    rcases e with rfl|rfl
    · exact (left i).property
    exact (right i).property
  rcases h with a|⟨w,hw,rfl⟩ <;> rcases g with b|⟨v,hv,hv'⟩
  · exact separate_ends inj inj' no ne a b
  · exact disjoint_left.mp dis (mem _ a) (hv' ▸ v.property)
  · exact disjoint_left.mp dis (mem _ b) w.property
  exact Set.disjoint_left.mp (sep _ _ ne) hw ((Subtype.ext hv' : v = w) ▸ hv)

end Lovasz.Ten.Layers
end

end PartRelayDisjoint

/- Lovasz.RelayExtend -/
section PartRelayExtend

/-! # Attaching entrance and exit edges to a simple path -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Transfer
variable {I O : Type} [Fintype I] [Fintype O]
variable {left right : I → ↥U} {C : Contacts R S (fun i : ↥U => i.val) t α}

omit [Fintype V] in
lemma attach_ends {a b : V} {p : Γ.Walk a b} (path : p.IsPath)
    (first : Γ.Adj u a) (last : Γ.Adj v b) (ne : u ≠ v)
    (miss : u ∉ p.support) (out : v ∉ p.support) :
    ∃ q : Γ.Walk u v, q.IsPath ∧ 2 ≤ q.length ∧
      ∀ z ∈ q.support, z = u ∨ z = v ∨ z ∈ p.support := by
  let tail := (Walk.cons last p.reverse).reverse
  have h : tail.IsPath := by
    apply Walk.IsPath.reverse
    rw [Walk.cons_isPath_iff]
    exact ⟨path.reverse,by simpa using out⟩
  refine ⟨.cons first tail,(Walk.cons_isPath_iff _ _).mpr ⟨h,?_⟩,?_,?_⟩
  · simp only [tail,Walk.support_reverse,Walk.support_cons,List.mem_reverse,List.mem_cons,ne,miss,or_self,not_false_eq_true]
  · simp only [tail,Walk.length_cons,Walk.length_reverse]
    omega
  intro z hz
  simpa only [tail,Walk.support_reverse,Walk.support_cons,List.mem_reverse,List.mem_cons] using hz

omit [Fintype V] in
lemma attach_zone {Z : Set ↥S} {G : SimpleGraph ↥S} {a b : Z}
    {p : (G.induce Z).Walk a b} (path : p.IsPath)
    (sub : ∀ x y, G.Adj x y → Γ.Adj x.val y.val)
    (first : Γ.Adj u a.val.val) (last : Γ.Adj v b.val.val)
    (ne : u ≠ v) (miss : u ∉ S) (out : v ∉ S) :
    ∃ q : Γ.Walk u v, q.IsPath ∧ 2 ≤ q.length ∧
      ∀ z ∈ q.support, z = u ∨ z = v ∨ ∃ w ∈ Z, w.val = z := by
  let inc : (G.induce Z) →g Γ := ⟨fun w => w.val.val,fun h => sub _ _ h⟩
  have inj : Function.Injective inc := fun x y e => Subtype.ext (Subtype.ext e)
  have ok : (p.map inc).IsPath := by
    rw [Walk.isPath_def,Walk.support_map,List.nodup_map_iff inj]
    exact path.support_nodup
  have inside (z : V) (h : z ∈ (p.map inc).support) : ∃ w ∈ Z, w.val = z := by
    rw [Walk.support_map,List.mem_map] at h
    obtain ⟨w,_,rfl⟩ := h
    exact ⟨w.val,w.property,rfl⟩
  have kept (z : V) (h : z ∈ (p.map inc).support) : z ∈ S := by
    obtain ⟨w,_,rfl⟩ := inside _ h
    exact w.property
  obtain ⟨q,hq,len,used⟩ := attach_ends ok first last ne
    (fun h => miss (kept _ h)) (fun h => out (kept _ h))
  exact ⟨q,hq,len,fun z h => (used z h).imp_right fun a => a.imp_right (inside z)⟩

end Lovasz.Ten.Layers
end

end PartRelayExtend

/- Lovasz.RelayPathsOut -/
section PartRelayPathsOut

/-! # From disjoint zones to simple paths in the prescribed graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Transfer
variable {I O : Type} [Fintype I] [Fintype O]
variable {left right : I → ↥U} {C : Contacts R S (fun i : ↥U => i.val) t α}

/-- The paths may permute the destinations. Their whole vertex sets are
disjoint, and every internal vertex lies in S. -/
def DisjointRoutes (G : SimpleGraph V) (S : Finset V) (start finish : I → V) : Prop :=
  ∃ (perm : Equiv.Perm I) (p : ∀ i, G.Walk (start i) (finish (perm i))),
    (∀ i, (p i).IsPath ∧ 2 ≤ (p i).length ∧
      ∀ z ∈ (p i).support, z = start i ∨ z = finish (perm i) ∨ z ∈ S) ∧
    ∀ i j, i ≠ j → Disjoint (p i).support.toFinset (p j).support.toFinset

omit [Fintype I] in
theorem Receiver.Passage.paths {H : Receiver Γ R S σ a d D Λ t}
    {B : Bridges Γ R U S D t α} (pass : H.Passage B left right)
    (inj : Function.Injective left) (inj' : Function.Injective right)
    (no : ∀ i j, left i ≠ right j) (dis : Disjoint U S)
    (inside : graph H.x H.layer.signs ≤ G) (bridge : ∀ u ∈ U, ∀ v ∈ S, B.support.Adj u v → G.Adj u v) :
    DisjointRoutes G S (fun i => (left i).val) (fun i => (right i).val) := by
  obtain ⟨perm,zone,sep,paths⟩ := pass
  have step (i) : ∃ q : G.Walk (left i).val (right (perm i)).val,
      q.IsPath ∧ 2 ≤ q.length ∧ ∀ z ∈ q.support, z = (left i).val ∨
        z = (right (perm i)).val ∨ ∃ w ∈ zone i, w.val = z := by
    obtain ⟨u,v,p,h,f,hf⟩ := paths i
    exact attach_zone hf (fun _ _ h => inside h) (bridge _ (left i).property _ u.val.property p)
      (bridge _ (right (perm i)).property _ v.val.property h)
      (fun e => no _ _ (Subtype.ext e)) (disjoint_left.mp dis (left i).property)
      (disjoint_left.mp dis (right (perm i)).property)
  choose p hp len used using step
  refine ⟨perm,p,fun i => ⟨hp i,len i,?_⟩,?_⟩
  · intro z hz
    rcases used i z hz with a|a|⟨w,_,rfl⟩
    · exact .inl a
    · exact .inr (.inl a)
    exact .inr (.inr w.property)
  intro i j ne
  refine disjoint_left.mpr fun z u v => ?_
  exact separate_zones inj (inj'.comp perm.injective) (fun i j => no i (perm j)) dis sep ne
    (used i z (List.mem_toFinset.mp u)) (used j z (List.mem_toFinset.mp v))

end Lovasz.Ten.Layers
end

end PartRelayPathsOut

/- Lovasz.RelayEdges -/
section PartRelayEdges

/-! # The subgraph consisting of just the cross-layer contacts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}

namespace Bridges
variable (B : Bridges Γ R U S D t α)

def edges (B : Bridges Γ R U S D t α) : SimpleGraph V where
  Adj u v := B.support.Adj u v ∧ (u ∈ U ∧ v ∈ S ∨ v ∈ U ∧ u ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun u h => B.support.loopless.irrefl u h.1⟩

lemma edges_le : B.edges ≤ Γ := fun _ _ h => B.le h.1

def directed (B : Bridges Γ R U S D t α) (g : V → ℝ) (u v : V) :=
  if u ∈ U ∧ v ∈ S ∧ B.support.Adj u v then gap g u v else 0

lemma directed_eq (g : V → ℝ) : ∑ u, ∑ v, B.directed g u v =
    ∑ i, ∑ j, crossing B.support U S i j * |g i.val-g j.val| := by
  let w := fun u v => if B.support.Adj u v then gap g u v else 0
  have h (u v) : B.directed g u v =
      if u ∈ U then (if v ∈ S then w u v else 0) else 0 := by
    by_cases l : u ∈ U <;> by_cases r : v ∈ S <;> simp [l,r,directed,w]
  have eq (u) : ∑ v, B.directed g u v = if u ∈ U then ∑ v ∈ S, w u v else 0 := by
    by_cases l : u ∈ U
    · simp only [h,ite_eq_left l,← sum_filter,show univ.filter (fun v => v ∈ S) = S by ext; simp]
    simp [h,l]
  simp_rw [eq]
  rw [← sum_filter,show univ.filter (fun u => u ∈ U) = U by ext; simp,
    sum_subtype U (fun _ => Iff.rfl)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_subtype S (fun _ => Iff.rfl)]
  exact sum_congr rfl fun j _ => by simp [crossing,w,ite_mul,gap]

end Bridges

end Lovasz.Ten.Layers
end

end PartRelayEdges

/- Lovasz.RelayTelescope -/
section PartRelayTelescope

/-! # Telescoping along paths without charging any edge twice -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Transfer
variable {I O : Type} [Fintype I] [Fintype O]

def travel (G : SimpleGraph V) (f : V → ℝ) (x y : V) :=
  if G.Adj x y then gap f x y else 0

omit [Fintype V] in
lemma travel_nn (G : SimpleGraph V) (f : V → ℝ) (x y : V) : 0 ≤ travel G f x y := by
  unfold travel
  split
  · exact gap_nn _ _ _
  exact le_rfl

lemma travel_first (f : V → ℝ) (h : G.Adj u v) : |f u-f v| ≤ ∑ y, travel G f u y := by
  have e := single_le_sum (f := travel G f u) (fun i _ => travel_nn G f u i) (mem_univ v)
  simpa only [travel,ite_eq_left h,gap] using e

lemma travel_path (f : V → ℝ) (p : G.Walk u v) (h : p.IsPath) :
    |f u-f v| ≤ ∑ x ∈ p.support.toFinset, ∑ y, travel G f x y := by
  induction p with
  | nil =>
    rw [sub_self,abs_zero]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => travel_nn _ _ _ _
  | @cons x y z edge p ih =>
    obtain ⟨hp,out⟩ := (Walk.cons_isPath_iff _ _).mp h
    rw [Walk.support_cons,List.toFinset_cons,sum_insert (by simpa using out)]
    exact (abs_sub_le _ (f y) _).trans (add_le_add (travel_first f edge) (ih hp))

lemma edge_telescope (f : V → ℝ) (h : G.Reachable u v) :
    |f u-f v| ≤ edgeCost G f := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  exact (travel_path f p hp).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun x _ _ => sum_nonneg fun _ _ => travel_nn _ _ _ _))

end Lovasz.Ten.Layers
end

end PartRelayTelescope

/- Lovasz.RelayTraffic -/
section PartRelayTraffic

/-! # Charging a whole family of edge-disjoint routes to the host graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Transfer
variable {I O : Type} [Fintype I] [Fintype O]

/-- Connectivity inside pairwise edge-disjoint subgraphs suffices.
Vertices may be shared freely between the original routes. -/
structure EdgeRoutes (G : SimpleGraph V) (start finish : I → V) where
  track : I → SimpleGraph V
  sub : ∀ i, track i ≤ G
  reach : ∀ i, (track i).Reachable (start i) (finish i)
  unique : ∀ i j u v, (track i).Adj u v → (track j).Adj u v → i = j

variable {start finish : I → V} (P : EdgeRoutes G start finish)

omit [Fintype V] in
lemma EdgeRoutes.once (P : EdgeRoutes G start finish) (f : V → ℝ) (x y : V) :
    ∑ i, travel (P.track i) f x y ≤ travel G f x y := by
  by_cases e : ∃ i, (P.track i).Adj x y
  · obtain ⟨i,h⟩ := e
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [travel,h,P.sub i h]
    exact fun j _ ne => ite_eq_right fun k => ne (P.unique j i x y k h)
  have z (i) : ¬(P.track i).Adj x y := fun h => e ⟨i,h⟩
  rw [sum_eq_zero (fun i _ => show travel (P.track i) f x y = 0 from ite_eq_right (z i))]
  exact travel_nn G f x y

lemma EdgeRoutes.cost (P : EdgeRoutes G start finish) (f : V → ℝ) :
    |∑ i, (f (start i)-f (finish i))| ≤ edgeCost G f := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => edge_telescope f
    (P.reach i)).trans ?_)
  unfold edgeCost
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun y _ => P.once f x y

end Lovasz.Ten.Layers
end

end PartRelayTraffic

/- Lovasz.RelayEdgeCost -/
section PartRelayEdgeCost

/-! # Variation on the contact graph and the union graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Transfer
variable {I O : Type} [Fintype I] [Fintype O]

lemma edge_union (G H : SimpleGraph V) (g : V → ℝ) :
    edgeCost (G ⊔ H) g ≤ edgeCost G g + edgeCost H g := by
  unfold edgeCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have join : (G ⊔ H).Adj u v ↔ G.Adj u v ∨ H.Adj u v := Iff.rfl
  have nn := gap_nn g u v
  by_cases a : G.Adj u v <;> by_cases b : H.Adj u v <;> simp [join,a,b,nn]

lemma Bridges.charge (B : Bridges Γ R U S D t α) {f : V → ℝ} (hf : Binary f) :
    edgeCost B.edges (R.avg f) ≤ α*D*t*R.energy f := by
  let g := R.avg f
  have h (u v) : (if B.edges.Adj u v then gap g u v else 0) ≤
      B.directed g u v + B.directed g v u := by
    have nn (u v) : 0 ≤ B.directed g u v := by
      unfold directed
      split
      · exact gap_nn g u v
      exact le_rfl
    split
    · next e =>
      rcases e with ⟨adj,⟨l,r⟩|⟨l,r⟩⟩
      · have eq : B.directed g u v = gap g u v := ite_eq_left ⟨l,r,adj⟩
        rw [eq]
        exact le_add_of_nonneg_right (nn _ _)
      have eq : B.directed g v u = gap g u v := (ite_eq_left
        (show v ∈ U ∧ u ∈ S ∧ B.support.Adj v u from ⟨l,r,adj.symm⟩)).trans (gap_swap _ _ _)
      rw [eq]
      exact le_add_of_nonneg_left (nn _ _)
    exact add_nonneg (nn _ _) (nn _ _)
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ => h u v).trans ?_
  simp only [sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  rw [B.directed_eq]
  unfold g
  linarith only [B.cost _ hf]

end Lovasz.Ten.Layers
end

end PartRelayEdgeCost

/- Lovasz.RelayTransfer -/
section PartRelayTransfer

/-! # Transferring edge-disjoint routes to vertex-disjoint paths -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

open SimpleGraph Lovasz.Orientation Lovasz.Nine Lovasz.Nine.Interface
open Lovasz.Simplified Lovasz.Selection Lovasz.Sample
variable {V : Type} [Fintype V] {R : Weight V} {S T U : Finset V}
  {Γ : SimpleGraph V} {σ : V → ℝ} {a d D Λ k t ε : ℝ}
  {x : ↥(arcs R S σ) → Bool}
variable {u v : V} {B : Finset V} {i : ↥(arcs R S σ)}
variable {G : SimpleGraph V} {r w δ α : ℝ}
open Lovasz.Transfer
variable {I O : Type} [Fintype I] [Fintype O]
variable {left right : I → ↥U} {C : Contacts R S (fun i : ↥U => i.val) t α}

namespace Receiver
variable (H : Receiver Γ R S σ a d D Λ t) (B : Bridges Γ R U S D t α)

/-- This graph is independent of both the endpoints and the input paths. -/
def network (H : Receiver Γ R S σ a d D Λ t) (B : Bridges Γ R U S D t α) :=
  graph H.x H.layer.signs ⊔ B.edges

lemma network_sub : H.network B ≤ Γ := sup_le H.sub B.edges_le

lemma network_cost {f : V → ℝ} (hf : Binary f) :
    edgeCost (H.network B) (R.avg f) ≤ (100+α)*D*t*R.energy f := by
  refine (edge_union _ _ _).trans ?_
  linarith only [H.variation f hf,B.charge hf]

/-- Lines 1141–1151. The new pairing may differ from the old one.
Every new path has at least one internal vertex, all in S. -/
theorem transfer (inj : Function.Injective left) (inj' : Function.Injective right)
    (no : ∀ i j, left i ≠ right j) (dis : Disjoint U S)
    (nn : 0 ≤ α) (small : α ≤ 1/1024000)
    (routes : EdgeRoutes G (fun i => (left i).val) (fun i => (right i).val))
    (variation : ∀ f, Binary f → edgeCost G (R.avg f) ≤ α*t*R.energy f) :
    DisjointRoutes (H.network B) S (fun i => (left i).val) (fun i => (right i).val) := by
  have result := H.pass B inj inj' nn small (fun f hf =>
    (routes.cost (R.avg f)).trans (variation f hf))
  refine result.paths inj inj' no dis le_sup_left ?_
  exact fun _ l _ r h => Or.inr ⟨h,Or.inl ⟨l,r⟩⟩

end Receiver

end Lovasz.Ten.Layers
end

end PartRelayTransfer

/- Lovasz.RelayReroute -/
section PartRelayReroute

/-! # One fixed graph for all families of paths meeting the test -/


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
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lovasz.Nine Lovasz.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)

theorem Routing.reroute (routing : Routing p j s a) (tgt : Band p j s S t)
    (src : Band p j s T v) (dis : Disjoint T S) (pos : 0 < δ) (small : 2*δ ≤ 1/1024000)
    (light : 1000*v ≤ δ^2*t) (err : error (ambient d) (scale d) ≤ δ/2) :
    ∃ H : SimpleGraph V, H ≤ Γ ∧
      (∀ f, Binary f → edgeCost H (R.avg f) ≤ (100+2*δ)*scale d*t*R.energy f) ∧
      ∀ (I : Type) [Fintype I] (left right : I → ↥T),
        Function.Injective left → Function.Injective right → (∀ i j, left i ≠ right j) →
        ∀ G : SimpleGraph V,
        EdgeRoutes G (fun i => (left i).val) (fun i => (right i).val) →
        (∀ f, Binary f → edgeCost G (R.avg f) ≤ 2*δ*t*R.energy f) →
        DisjointRoutes H S (fun i => (left i).val) (fun i => (right i).val) := by
  obtain ⟨H,serve⟩ := routing S t tgt
  obtain ⟨B,_⟩ := serve T v src dis δ pos (by linarith only [small]) light err
  refine ⟨H.network B,H.network_sub B,fun _ hf => H.network_cost B hf,?_⟩
  intro I fi left right inj inj' no G paths variation
  exact H.transfer B inj inj' no dis (by positivity) small paths variation

end Lovasz.Ten.Layers
end

end PartRelayReroute

/- Lovasz.RelayInput -/
section PartRelayInput

/-! # Turning uniform contacts into the source rows of the child assignment -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}
open Lovasz.Orientation
variable [Fintype V] {Γ : SimpleGraph V} {R : Weight V} {α t : ℝ}

variable (B : Bridges Γ R U S D t α)

def contactWeight (B : Bridges Γ R U S D t α) (dp : 0 < D) (i : ↥U) (x : V) :=
  if h : x ∈ S then (B.uniform dp).μ i ⟨x,h⟩ else 0

lemma contact_total (dp : 0 < D) (i : ↥U) :
    ∑ y ∈ S, contactWeight B dp i y = 1 := by
  rw [sum_subtype S (fun _ => Iff.rfl)]
  refine Eq.trans ?_ ((B.uniform dp).one i)
  exact sum_congr rfl fun y _ => by simp [contactWeight,y.property]

def entrance (B : Bridges Γ R U S D t α) (dp : 0 < D)
    (small : 200*(C:ℝ)*α ≤ 1/2) {H : SimpleGraph V} (sub : B.edges ≤ H) :
    Entrances H U S C where
  weight := contactWeight B dp
  nn i x := by
    unfold contactWeight
    split
    · exact (B.uniform dp).nn _ _
    exact le_rfl
  one := contact_total B dp
  light y h := by
    simp only [contactWeight,dite_eq_left h]
    exact (mul_le_mul_of_nonneg_left ((B.uniform dp).light ⟨y,h⟩) (by positivity)).trans small
  edge i y pos := by
    by_cases h : y ∈ S
    · refine sub ⟨?_,Or.inl ⟨i.property,h⟩⟩
      simp only [contactWeight,dite_eq_left h] at pos
      by_contra no
      simp [B.uniform_apply,crossing,no] at pos
    simp [contactWeight,h] at pos

end Trees

end Lovasz.Ten.Layers
end

end PartRelayInput

/- Lovasz.RelayAssigned -/
section PartRelayAssigned

/-! # Keeping just the contacts into the prescribed sublayer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}
variable {I : Type} {T : I → Finset V} (h : ∀ i, Entrances G U (T i) C)
  (dest : ↥U → I)

def directedTo (h : ∀ i, Entrances G U (T i) C) (dest : ↥U → I) (x : ↥U) (y : V) :=
  if y ∈ T (dest x) then (h (dest x)).weight x y else 0

lemma directedTo_nn (x : ↥U) (y : V) : 0 ≤ directedTo h dest x y := by
  unfold directedTo
  split
  · exact (h _).nn x y
  exact le_rfl

lemma directedTo_le (sep : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (i : I) (x : ↥U) (y : V) (hy : y ∈ T i) : directedTo h dest x y ≤ (h i).weight x y := by
  by_cases eq : dest x = i
  · subst i
    simp [directedTo,hy]
  have out : y ∉ T (dest x) := fun hm => disjoint_left.mp (sep _ _ eq) hm hy
  simpa [directedTo,out] using (h i).nn x y

def retain (h : ∀ i, Entrances G U (T i) C) (dest : ↥U → I) (sub : ∀ i, T i ⊆ S)
    (sep : ∀ i j, i ≠ j → Disjoint (T i) (T j)) : Entrances G U S C where
  weight := directedTo h dest
  nn := directedTo_nn h dest
  one x := by
    unfold directedTo
    rw [← sum_filter,show S.filter (fun y => y ∈ T (dest x)) = T (dest x) by
      ext y; exact mem_filter.trans ⟨fun a => a.2,fun a => ⟨sub _ a,a⟩⟩]
    exact (h _).one x
  light y _ := by
    by_cases hit : ∃ i, y ∈ T i
    · obtain ⟨i,hy⟩ := hit
      refine le_trans ?_ ((h i).light y hy)
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => directedTo_le h dest sep i x y hy)
        (by positivity)
    push Not at hit
    simp [directedTo,hit]
  edge x y pos := by
    unfold directedTo at pos
    split at pos
    · exact (h _).edge _ _ pos
    exact (lt_irrefl _ pos).elim

end Trees

end Lovasz.Ten.Layers
end

end PartRelayAssigned

/- Lovasz.RelayUnite -/
section PartRelayUnite

/-! # Variation of a finite union of support graphs -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}
open Lovasz.Orientation
variable [Fintype V] {Γ : SimpleGraph V} {R : Weight V} {α t : ℝ}
variable {I : Type} [Fintype I] {B : I → SimpleGraph V} {f : V → ℝ}

def unite (B : I → SimpleGraph V) : SimpleGraph V where
  Adj x y := ∃ i, (B i).Adj x y
  symm := ⟨by rintro _ _ ⟨i,h⟩; exact ⟨i,h.symm⟩⟩
  loopless := ⟨by rintro _ ⟨i,h⟩; exact h.ne rfl⟩

omit [Fintype V] [Fintype I] in
lemma unite_sub (le : ∀ i, B i ≤ G) : unite B ≤ G := by
  rintro _ _ ⟨i,h⟩
  exact le i h

lemma unite_cost (B : I → SimpleGraph V) (f : V → ℝ) :
    edgeCost (unite B) f ≤ ∑ i, edgeCost (B i) f := by
  have h (x y : V) : travel (unite B) f x y ≤ ∑ i, travel (B i) f x y := by
    by_cases e : (unite B).Adj x y
    · have eq : travel (unite B) f x y = gap f x y := ite_eq_left e
      obtain ⟨i,hi⟩ := e
      rw [eq]
      have z := single_le_sum (f := fun j => travel (B j) f x y)
        (fun j _ => travel_nn _ _ _ _) (mem_univ i)
      simpa only [travel,ite_eq_left hi] using z
    rw [travel,ite_eq_right e]
    exact sum_nonneg fun _ _ => travel_nn _ _ _ _
  unfold edgeCost
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun y _ => h x y

lemma cost_mono (sub : G ≤ Γ) (f : V → ℝ) : edgeCost G f ≤ edgeCost Γ f := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases e : G.Adj x y
  · rw [ite_eq_left e,ite_eq_left (sub e)]
  rw [ite_eq_right e]
  exact travel_nn _ _ _ _

end Trees

end Lovasz.Ten.Layers
end

end PartRelayUnite

/- Lovasz.RelayPortions -/
section PartRelayPortions

/-! # Choosing all contact graphs at the required precision -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lovasz.Nine Lovasz.Nine.Interface
variable [Fintype I] {H : SimpleGraph V} {width : I → ℝ}

omit [Fintype I] in
theorem Division.contacts (part : Division p j s S t c color) (src : Band p j s T v)
    (tgt : Band p j s S t) (out : Disjoint T S) (routing : Routing p j s a)
    (dp : 0 < δ) (ds : δ ≤ 1/4) (err : error (ambient d) (scale d) ≤ δ/2)
    (light : 1000*v ≤ δ^2*(c*t)) :
    ∃ width : I → ℝ, (∀ i, width i ≤ t) ∧
      Nonempty (∀ i, Bridges Γ R T (piece S color i) (scale d) (width i) (2*δ)) := by
  choose w b lo using part
  refine ⟨w,fun i => (b i).mono tgt (piece_sub _ _ i),?_⟩
  have e (i) : Nonempty (Bridges Γ R T (piece S color i) (scale d) (w i) (2*δ)) := by
    obtain ⟨_,send⟩ := routing _ _ (b i)
    have gap := light.trans (mul_le_mul_of_nonneg_left (lo i) (sq_nonneg _))
    obtain ⟨B,_⟩ := send T v src (out.mono_right (piece_sub _ _ i)) δ dp ds gap err
    exact ⟨B⟩
  exact ⟨fun i => Classical.choice (e i)⟩

theorem collection_cost (B : ∀ i, Bridges Γ R T (piece S color i) (scale d) (width i) (2*δ))
    (size : ∀ i, width i ≤ t) (dp : 0 < δ) {f : V → ℝ} (hf : Binary f) :
    edgeCost (unite (fun i => (B i).edges)) (R.avg f) ≤
      (Fintype.card I:ℝ)*(2*δ*scale d)*t*R.energy f := by
  refine (unite_cost _ _).trans ?_
  have h (i) := (B i).charge hf
  have pos := scale_pos d
  calc
    _ ≤ ∑ _i : I, 2*δ*scale d*t*R.energy f := by
      refine sum_le_sum fun i _ => (h i).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (size i) (by positivity))
        (R.energy_nonneg f)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

end Trees

end Lovasz.Ten.Layers
end

end PartRelayPortions

/- Lovasz.RelayColored -/
section PartRelayColored

/-! # Making the sublayer prescription part of the supporting graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V I : Type}

def within (G : SimpleGraph V) (color : V → I) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ color x = color y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma within_le (G : SimpleGraph V) (color : V → I) : within G color ≤ G := fun _ _ h => h.1

lemma preserve (G : SimpleGraph V) (color : V → I) {x y : V}
    (p : (within G color).Walk x y) (z : V) (hz : z ∈ p.support) : color z = color x := by
  induction p with
  | nil =>
    simp only [Walk.support_nil,List.mem_singleton] at hz
    exact congrArg color hz
  | cons edge p ih =>
    rw [Walk.support_cons,List.mem_cons] at hz
    exact hz.elim (congrArg color) (fun h => (ih h).trans edge.2.symm)

end Trees

end Lovasz.Ten.Layers
end

end PartRelayColored

/- Lovasz.RelayPrescribed -/
section PartRelayPrescribed

/-! # Contact weights supported only on the intended sublayer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lovasz.Nine Lovasz.Nine.Interface
variable [Fintype I] {H : SimpleGraph V} {width : I → ℝ}

def prescribed (B : ∀ i, Bridges Γ R T (piece S color i) (scale d) (width i) (2*δ))
    (small : 200*(C:ℝ)*(2*δ) ≤ 1/2) (sub : ∀ i, (B i).edges ≤ H) :
    Entrances (within H color) T S C := by
  let e (i) := entrance (B i) (scale_pos d) small (sub i)
  let dest : ↥T → I := fun x => color x.val
  let r := retain e dest (piece_sub S color) (piece_apart S color)
  refine ⟨r.weight,r.nn,r.one,r.light,?_⟩
  intro x y pos
  refine ⟨r.edge x y pos,?_⟩
  change 0 < directedTo e dest x y at pos
  by_contra no
  have out : y ∉ piece S color (dest x) := fun h => no (mem_filter.mp h).2.symm
  simp [directedTo,out] at pos

end Trees

end Lovasz.Ten.Layers
end

end PartRelayPrescribed

/- Lovasz.RelayPile -/
section PartRelayPile

/-! # Maximal packing by supports with witnesses supplied by the application -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}
variable {objects : Finset V → Prop} {A T : Finset V}

def Admitted (objects : Finset V → Prop) (S : Finset V) (parts : Finset (Finset V)) :=
  (∀ A ∈ parts, A.Nonempty ∧ A ⊆ S ∧ objects A) ∧
  ∀ A ∈ parts, ∀ B ∈ parts, A ≠ B → Disjoint A B

structure Packing (objects : Finset V → Prop) (S : Finset V) where
  parts : Finset (Finset V)
  valid : Admitted objects S parts
  maximal : ∀ T : Finset (Finset V), Admitted objects S T → T.card ≤ parts.card

theorem pack [Fintype V] (objects : Finset V → Prop) (S : Finset V) :
    Nonempty (Packing objects S) := by
  obtain ⟨P,h,m⟩ := Exchange.most (Admitted objects S) card ⟨∅,by simp [Admitted]⟩
  exact ⟨⟨P,h,m⟩⟩

namespace Packing
variable (W : Packing objects S)

def positions := W.parts.biUnion id
def remaining := S \ W.positions

lemma subset : W.positions ⊆ S := biUnion_subset.mpr fun A h => (W.valid.1 A h).2.1

lemma remaining_subset : W.remaining ⊆ S := sdiff_subset

lemma partition : W.remaining ∪ W.positions = S := sdiff_union_of_subset W.subset

lemma separate : Disjoint W.remaining W.positions := sdiff_disjoint

lemma absent (h : T ⊆ W.remaining) (n : T.Nonempty) (good : objects T) : False := by
  have apart (A) (ha : A ∈ W.parts) : Disjoint T A :=
    W.separate.mono h (show A ⊆ W.positions from subset_biUnion_of_mem id ha)
  have out : T ∉ W.parts := by
    intro m
    obtain ⟨x,hx⟩ := n
    exact disjoint_left.mp (apart T m) hx hx
  refine (not_le_of_gt (card_lt_card (ssubset_insert out))) (W.maximal _ ?_)
  constructor
  · intro A ha
    rcases mem_insert.mp ha with rfl|a
    · exact ⟨n,h.trans W.remaining_subset,good⟩
    exact W.valid.1 A a
  intro A ha B hb ne
  rcases mem_insert.mp ha with rfl|a <;> rcases mem_insert.mp hb with rfl|b
  · exact (ne rfl).elim
  · exact apart B b
  · exact (apart A a).symm
  exact W.valid.2 _ a _ b ne

end Packing

end Trees

end Lovasz.Ten.Layers
end

end PartRelayPile

/- Lovasz.RelayDensity -/
section PartRelayDensity

/-! # Turning a density threshold into sparseness on every uncovered subset -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}
variable {objects : Finset V → Prop} {A T : Finset V}
open Lovasz.Six Lovasz.Short Lovasz.Unified
variable {Γ : SimpleGraph V} {d m k : ℕ}

lemma amount_count (G : SimpleGraph V) (T : Finset V) :
    (∑ x ∈ T, amount G x T) = 2 * ((G.induce (T:Set V)).edgeSet.ncard:ℝ) := by
  rw [sum_subtype T (fun _ => Iff.rfl),← ordered_count]
  refine sum_congr rfl fun x _ => ?_
  rw [amount,sum_subtype T (fun _ => Iff.rfl)]
  rfl

/-- A single density-to-witness implication supplies a hereditary
degree estimate for any maximum packing. -/
lemma Packing.sparse (W : Packing objects S)
    (supply : ∀ T : Finset V, T ⊆ S → r*T.card < ((G.induce (T:Set V)).edgeSet.ncard:ℝ) →
      ∃ A ⊆ T, A.Nonempty ∧ objects A) : SparseRemainder G W.remaining (2*r) := by
  intro T ht
  rw [amount_count]
  by_contra! a
  obtain ⟨A,h,n,g⟩ := supply T (ht.trans W.remaining_subset) (by linarith only [a])
  exact W.absent (h.trans ht) n g

def subMap (T : Finset V) (sub : G ≤ J) : (G.induce (T:Set V)) →g J :=
  ⟨Subtype.val,fun h => sub h⟩

lemma subMap_inj (T : Finset V) (sub : G ≤ J) :
    Function.Injective (subMap T sub) := Subtype.val_injective

end Trees

end Lovasz.Ten.Layers
end

end PartRelayDensity

/- Lovasz.RelayCycles -/
section PartRelayCycles

/-! # Cycle packings with the actual logarithmic length and ball bounds -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}
variable {objects : Finset V → Prop} {A T : Finset V}
open Lovasz.Six Lovasz.Short Lovasz.Unified
variable [Fintype V] {Γ : SimpleGraph V} {d m k : ℕ}

open Lovasz.Six.Arcs

def CycleSite (Γ G : SimpleGraph V) (d m : ℕ) (A : Finset V) : Prop :=
  ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ foot p = (A:Set V) ∧
    p.length ≤ 2 * depth m ∧ 2 * depth m ≤ maxOrder m ∧
    ∀ (c : V) (r : ℕ), 1 ≤ r → ((foot p ∩ Arcs.ball Γ c r).ncard:ℝ) ≤ 32*r*log (d:ℝ)

lemma cycle_site (sub : G ≤ J) (data : FrequentData Γ J d m k)
    (reg : Regular Γ d) (big : 2 ≤ d) (T : Finset V)
    (dense : 100*factor d*T.card < ((G.induce (T:Set V)).edgeSet.ncard:ℝ)) :
    ∃ A ⊆ T, A.Nonempty ∧ CycleSite Γ G d m A := by
  obtain ⟨x,p,hp,len,up,few⟩ := ninth reg big data (subMap T sub) (subMap_inj T sub)
    (by rw [Set.fintypeCard_eq_ncard,Set.ncard_coe_finset]; exact dense)
  let g := subMap T (le_refl G)
  have inj := subMap_inj T (le_refl G)
  let q := p.map g
  refine ⟨q.support.toFinset,?_,⟨g x,List.mem_toFinset.mpr q.start_mem_support⟩,
    g x,q,hp.map inj,?_,by simpa [q] using len,up,?_⟩
  · intro y hy
    have a : y ∈ (p.map g).support := List.mem_toFinset.mp hy
    rw [Walk.support_map,List.mem_map] at a
    obtain ⟨z,_,rfl⟩ := a
    exact z.property
  · ext y
    simp [foot]
  intro c r rp
  have le := map_bound (G := Γ) (q := p) (id : V → V) g c r
  exact (Nat.cast_le.mpr le).trans (few c r rp)

theorem cycle_sparse (sub : G ≤ J) (data : FrequentData Γ J d m k) (reg : Regular Γ d)
    (big : 2 ≤ d) (W : Packing (CycleSite Γ G d m) S) :
    SparseRemainder G W.remaining (2*(100*factor d)) :=
  W.sparse fun T _ => cycle_site sub data reg big T

end Trees

end Lovasz.Ten.Layers
end

end PartRelayCycles

/- Lovasz.RelayRadius -/
section PartRelayRadius

/-! # The graph-distance-two spacing rule for a graph of maximum degree two -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}
open Lovasz.Orientation
variable [Fintype V] {Γ : SimpleGraph V} {R : Weight V} {α t : ℝ}

def neighbors (G : SimpleGraph V) (x : V) := univ.filter (G.Adj x)

lemma neighbor_mem : u ∈ neighbors G x ↔ G.Adj x u := by simp [neighbors]

lemma neighbor_count (G : SimpleGraph V) (x : V) :
    (neighbors G x).card = (G.neighborSet x).ncard := by
  have e : G.neighborSet x = (↑(neighbors G x) : Set V) := by ext; simp [neighbor_mem]
  rw [e,Set.ncard_coe_finset]

def twoSteps (G : SimpleGraph V) (x : V) :=
  insert x (neighbors G x ∪ (neighbors G x).biUnion (fun y => (neighbors G y).erase x))

lemma twoSteps_mem : u ∈ twoSteps G x ↔ u = x ∨ G.Adj x u ∨ ∃ y, G.Adj x y ∧ G.Adj y u := by
  simp only [twoSteps,mem_insert,mem_union,mem_biUnion,mem_erase,neighbor_mem]
  by_cases e : u = x <;> simp [e]

lemma spacing_two (degree : ∀ x, (G.neighborSet x).ncard ≤ 2) : Spacing (twoSteps G) := by
  refine ⟨fun _ => twoSteps_mem.mpr (.inl rfl),?_,?_⟩
  · intro x y h
    rw [twoSteps_mem] at h ⊢
    rcases h with e|e|⟨z,p,q⟩
    · exact .inl e.symm
    · exact .inr (.inl e.symm)
    exact .inr (.inr ⟨z,q.symm,p.symm⟩)
  intro x
  have deg (y) : (neighbors G y).card ≤ 2 := (neighbor_count _ _).le.trans (degree _)
  have cost : ((neighbors G x).biUnion fun y => (neighbors G y).erase x).card ≤ 2 := calc
    _ ≤ ∑ y ∈ neighbors G x, ((neighbors G y).erase x).card := card_biUnion_le
    _ ≤ ∑ _y ∈ neighbors G x, 1 := by
      refine sum_le_sum fun y hy => ?_
      have a := card_erase_add_one (neighbor_mem.mpr (neighbor_mem.mp hy).symm)
      have b := deg y
      omega
    _ ≤ 2 := by simpa using deg x
  unfold twoSteps
  refine (card_insert_le _ _).trans (add_le_add_left (card_union_le _ _) _ |>.trans ?_)
  have := deg x
  omega

end Trees

end Lovasz.Ten.Layers
end

end PartRelayRadius

/- Lovasz.RelayTraces -/
section PartRelayTraces

/-! # The selected cycles and their graph of allowed steps -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}
variable {objects : Finset V → Prop} {A T : Finset V}
open Lovasz.Six Lovasz.Short Lovasz.Unified
variable [Fintype V] {Γ : SimpleGraph V} {d m k : ℕ}
open Lovasz.Six.Arcs
variable (W : Packing (CycleSite Γ G d m) S)

structure RingData (Γ G : SimpleGraph V) (d m : ℕ) (A : Finset V) where
  base : V
  walk : G.Walk base base
  cycle : walk.IsCycle
  site : foot walk = (A:Set V)
  short : walk.length ≤ 2 * depth m
  order : 2 * depth m ≤ maxOrder m
  balls : ∀ (c : V) (r : ℕ), 1 ≤ r →
    ((foot walk ∩ Arcs.ball Γ c r).ncard:ℝ) ≤ 32*r*log (d:ℝ)

def Packing.cycle (W : Packing (CycleSite Γ G d m) S) (i : ↥W.parts) :
    RingData Γ G d m i.val := by
  apply Classical.choice
  obtain ⟨x,p,hp,site,l,o,b⟩ := (W.valid.1 i.val i.property).2.2
  exact ⟨⟨x,p,hp,site,l,o,b⟩⟩

def Packing.traces (W : Packing (CycleSite Γ G d m) S) : SimpleGraph V where
  Adj x y := ∃ i, (traceGraph (W.cycle i).walk).Adj x y
  symm := ⟨by rintro _ _ ⟨i,h⟩; exact ⟨i,h.symm⟩⟩
  loopless := ⟨by rintro _ ⟨i,h⟩; exact h.ne rfl⟩

omit [Fintype V] in
lemma Packing.member_of_trace (i : ↥W.parts) (h : (traceGraph (W.cycle i).walk).Adj x u) :
    x ∈ i.val := by
  have mem : x ∈ foot (W.cycle i).walk := Walk.mem_support_of_adj_toSubgraph h
  rw [(W.cycle i).site] at mem
  exact mem

omit [Fintype V] in
lemma Packing.trace_sub : W.traces ≤ G := by
  rintro x y ⟨i,h⟩
  exact (W.cycle i).walk.toSubgraph.spanningCoe_le h

end Trees

end Lovasz.Ten.Layers
end

end PartRelayTraces

/- Lovasz.RelaySpacingGraph -/
section PartRelaySpacingGraph

/-! # The spacing rule on all selected cycles simultaneously -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}
variable {objects : Finset V → Prop} {A T : Finset V}
open Lovasz.Six Lovasz.Short Lovasz.Unified
variable [Fintype V] {Γ : SimpleGraph V} {d m k : ℕ}
open Lovasz.Six.Arcs
variable (W : Packing (CycleSite Γ G d m) S)

lemma Packing.trace_degree (x : V) : (W.traces.neighborSet x).ncard ≤ 2 := by
  by_cases h : ∃ i : ↥W.parts, x ∈ i.val
  · obtain ⟨i,hi⟩ := h
    have sub : W.traces.neighborSet x ⊆ (traceGraph (W.cycle i).walk).neighborSet x := by
      rintro y ⟨j,hj⟩
      have eq : i = j := by
        by_contra no
        have sep := W.valid.2 _ i.property _ j.property (fun e => no (Subtype.ext e))
        exact disjoint_left.mp sep hi (W.member_of_trace j hj)
      subst j
      exact hj
    have mem : x ∈ foot (W.cycle i).walk := by rw [(W.cycle i).site]; exact hi
    exact (Set.ncard_le_ncard sub).trans
      ((W.cycle i).cycle.ncard_neighborSet_toSubgraph_eq_two mem).le
  have eq : W.traces.neighborSet x = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro y ⟨j,hj⟩
    exact h ⟨j,W.member_of_trace j hj⟩
  simp [eq]

theorem Packing.cycle_spacing : Spacing (twoSteps W.traces) :=
  spacing_two W.trace_degree

end Trees

end Lovasz.Ten.Layers
end

end PartRelaySpacingGraph

/- Lovasz.RelaySwitches -/
section PartRelaySwitches

/-! # A packing of actual switches of bounded order -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}
variable {objects : Finset V → Prop} {A T : Finset V}
open Lovasz.Six Lovasz.Short Lovasz.Unified
variable [Fintype V] {Γ : SimpleGraph V} {d m k : ℕ}

def SwitchSite (G : SimpleGraph V) (m : ℕ) (A : Finset V) : Prop :=
  ∃ Q : Switch G, Q.site = (A:Set V) ∧ Q.site.ncard ≤ maxOrder m

lemma switch_site (sub : G ≤ J) (data : FrequentData Γ J d m k) (T : Finset V)
    (dense : (k:ℝ)*factor d*T.card < ((G.induce (T:Set V)).edgeSet.ncard:ℝ)) :
    ∃ A ⊆ T, A.Nonempty ∧ SwitchSite G m A := by
  have no : ¬ Six.Free (G.induce (T:Set V)) m := by
    intro h
    have le := data.sparse (subMap T sub) (subMap_inj T sub) h
    rw [Set.fintypeCard_eq_ncard,Set.ncard_coe_finset] at le
    exact (not_lt_of_ge le) dense
  unfold Six.Free at no
  push Not at no
  obtain ⟨Q,hq⟩ := no
  let g := subMap T (le_refl G)
  have inj := subMap_inj T (le_refl G)
  let R := Q.map g inj
  have le : R.site.ncard ≤ maxOrder m := (Q.map_size g inj).le.trans hq
  refine ⟨R.site.toFinset,?_,⟨R.a,Set.mem_toFinset.mpr R.a_mem⟩,
    R,(Set.coe_toFinset R.site).symm,le⟩
  intro x hx
  have a : x ∈ R.site := Set.mem_toFinset.mp hx
  change x ∈ g '' Q.site at a
  obtain ⟨y,_,rfl⟩ := a
  exact y.property

theorem switch_sparse (sub : G ≤ J) (data : FrequentData Γ J d m k)
    (W : Packing (SwitchSite G m) S) :
    SparseRemainder G W.remaining (2*((k:ℝ)*factor d)) :=
  W.sparse fun T _ => switch_site sub data T

end Trees

end Lovasz.Ten.Layers
end

end PartRelaySwitches

/- Lovasz.RelayUsable -/
section PartRelayUsable

/-! # The frequent graph restricted to pairs in the same sublayer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}
open Lovasz.Orientation
variable [Fintype V] {Γ : SimpleGraph V} {R : Weight V} {α t : ℝ}
variable {d Λ : ℝ} {σ : V → ℝ} {part : V → Finset V}
  (H : PackingGraph Γ J R S σ a d D Λ t c κ part)

def usable (H : PackingGraph Γ J R S σ a d D Λ t c κ part) : SimpleGraph V where
  Adj x y := (graph H.x H.layer.signs).Adj x y ∧ J.Adj x y ∧ y ∈ part x ∧ x ∈ part y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩
  loopless := ⟨fun u h => J.loopless.irrefl u h.2.1⟩

lemma usable_sub : usable H ≤ Γ := fun _ _ h => H.sub h.1

lemma usable_frequent : usable H ≤ J := fun _ _ h => h.2.1

lemma usable_degree (hx : x ∈ S) (sub : part x ⊆ S)
    (same : ∀ y ∈ part x, x ∈ part y) :
    c*κ/16 ≤ amount (usable H) x S ∧ amount (usable H) x S ≤ 7*κ := by
  have eq : amount (usable H) x S =
      amount (graph H.x H.layer.signs) x (frequentSet J x (part x)) := by
    have e : frequentSet J x (part x) = S.filter (fun y => y ∈ part x ∧ J.Adj x y) := by
      ext y
      simp only [frequentSet,mem_filter]
      exact ⟨fun h => ⟨sub h.1,h⟩,fun h => h.2⟩
    rw [amount,amount,e,sum_filter]
    refine sum_congr rfl fun y _ => ?_
    have st : (usable H).Adj x y ↔ y ∈ part x ∧ J.Adj x y ∧
        (graph H.x H.layer.signs).Adj x y :=
      ⟨fun h => ⟨h.2.2.1,h.2.1,h.1⟩,fun h => ⟨h.2.2,h.2.1,h.1,same y h.1⟩⟩
    by_cases h : y ∈ part x <;> by_cases j : J.Adj x y <;> simp [st,h,j]
  rw [eq]
  exact H.frequent x hx

end Trees

end Lovasz.Ten.Layers
end

end PartRelayUsable

/- Lovasz.RelayFromPacking -/
section PartRelayFromPacking

/-! # The path choices from a packed graph and the prescribed contacts -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph
variable {V : Type} {C : ℕ} {near : V → Finset V} {target : Finset V}
variable {U S M P : Finset V} {G J : SimpleGraph V}
  {p : ↥U → ↥M ⊕ ↥P → ℝ} {q : ↥M → ↥M ⊕ ↥P → ℝ}
  {c κ r D : ℝ} {u x : V}
open Lovasz.Ten.Returns
variable {rank : V → ℕ} {a b : ℝ}
open Lovasz.Orientation
variable [Fintype V] {Γ : SimpleGraph V} {R : Weight V} {α t : ℝ}
variable {d Λ : ℝ} {σ : V → ℝ} {part : V → Finset V}
  (H : PackingGraph Γ J R S σ a d D Λ t c κ part)

theorem packed_paths {objects : Finset V → Prop} (W : Packing objects S)
    (sparse : SparseRemainder (usable H) W.remaining r)
    (parts : ∀ x ∈ S, part x ⊆ S ∧ ∀ y ∈ part x, x ∈ part y)
    (out : Disjoint U S) (inp : Entrances G U S C) (sub : usable H ≤ G)
    (sp : Spacing near) (cp : 0 < c) (kp : 0 < κ) (pos : 0 < C)
    (large : 896 ≤ (C:ℝ)*c) (small : 128*r ≤ c*κ) :
    Nonempty (Options G (fun i : ↥U => i.val) W.remaining W.positions near) := by
  have est (x) (hx : x ∈ S) := usable_degree H hx (parts x hx).1 (parts x hx).2
  refine sparse.paths (a := c*κ/32) inp sub sp pos (by positivity)
    (by linarith only [small]) W.partition W.separate out ?_ ?_
  · intro x hx
    linarith only [(est x (W.remaining_subset hx)).1]
  intro x hx
  refine (est x (W.subset hx)).2.trans ?_
  linarith only [mul_le_mul_of_nonneg_right large kp.le]

end Trees

end Lovasz.Ten.Layers
end

end PartRelayFromPacking

/- Lovasz.RelayHost -/
section PartRelayHost

/-! # A common low-variation graph for the two packing applications -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lovasz.Nine Lovasz.Nine.Interface
variable [Fintype I] {H : SimpleGraph V} {width : I → ℝ}
variable (pkg : Packets J d a p j s W F)
  (L : PackingGraph Γ J R S (signs p.A) a d (scale d) (ambient d) t c κ
    (fun x => piece S color (color x)))

include pkg in
omit [Fintype I] in
lemma large_graph_cost {f : V → ℝ} (hf : Binary f) :
    edgeCost (graph L.x L.layer.signs) (R.avg f) ≤ 100*scale d^1080*t*R.energy f := by
  have big : 1 ≤ scale d := by linarith only [pkg.2.2.2.1.big]
  have A := pkg.2.2.2.2.1 _ (le_self_pow₀ big (by decide : (1080:ℕ) ≠ 0)) le_rfl
  rw [edgeCost_eq]
  linarith only [L.layer.linkenergy A L.rounded hf]

include pkg in
theorem host (part : Division p j s S t c color) (src : Band p j s T v)
    (tgt : Band p j s S t) (out : Disjoint T S) (routing : Routing p j s a)
    (dp : 0 < δ) (ds : δ ≤ 1/4) (err : error (ambient d) (scale d) ≤ δ/2)
    (light : 1000*v ≤ δ^2*(c*t)) (small : 200*(C:ℝ)*(2*δ) ≤ 1/2) :
    ∃ H : SimpleGraph V, H ≤ Γ ∧ usable L ≤ within H color ∧
      Nonempty (Entrances (within H color) T S C) ∧
      ∀ f, Binary f → edgeCost H (R.avg f) ≤
        (100*scale d^1080+(Fintype.card I:ℝ)*(2*δ*scale d))*t*R.energy f := by
  obtain ⟨w,size,⟨B⟩⟩ := part.contacts src tgt out routing dp ds err light
  let H := graph L.x L.layer.signs ⊔ unite (fun i => (B i).edges)
  have sub (i) : (B i).edges ≤ H := by
    intro x y e
    exact Or.inr ⟨i,e⟩
  refine ⟨H,sup_le L.sub (unite_sub fun _ => Bridges.edges_le _),?_,
    ⟨prescribed B small sub⟩,?_⟩
  · intro x y e
    exact ⟨Or.inl e.1,(mem_filter.mp e.2.2.1).2.symm⟩
  intro f hf
  refine (edge_union _ _ _).trans ?_
  linarith only [large_graph_cost pkg L hf,collection_cost B size dp hf]

end Trees

end Lovasz.Ten.Layers
end

end PartRelayHost

/- Lovasz.RelayAlternatives -/
section PartRelayAlternatives

/-! # The switch and cycle alternatives on one frequent subgraph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lovasz.Nine Lovasz.Nine.Interface
variable [Fintype I] {H : SimpleGraph V} {width : I → ℝ}
variable (pkg : Packets J d a p j s W F)
  (L : PackingGraph Γ J R S (signs p.A) a d (scale d) (ambient d) t c κ
    (fun x => piece S color (color x)))
open Lovasz.Six
variable (prep : Seven.Prepared G Γ J orig Z R d n)

/-- B is the graph used for the packings. The paths may additionally
use the source contacts. -/
def Alternatives (Γ J H : SimpleGraph V) (T S : Finset V) (d a : ℕ) : Prop :=
  ∃ B : SimpleGraph V, B ≤ J ∧ B ≤ H ∧
    (∃ W : Packing (SwitchSite B a) S,
      Nonempty (Options H (fun i : ↥T => i.val) W.remaining W.positions (fun x => {x}))) ∧
    (∃ W : Packing (CycleSite Γ B d a) S,
      Nonempty (Options H (fun i : ↥T => i.val) W.remaining W.positions (twoSteps W.traces)))

lemma sparsity_cost (cp : 0 < c) (low : scale d^580 ≤ κ) {b : ℝ}
    (step : 256*b ≤ c*scale d^80) :
    128*(2*(b*factor d)) ≤ c*κ := by
  have e : scale d^80 * scale d^500 = scale d^580 := (pow_add _ 80 500).symm
  have nn : 0 ≤ scale d^500 := pow_nonneg (scale_pos _).le _
  have h := mul_le_mul_of_nonneg_right step nn
  rw [mul_assoc c,e] at h
  unfold factor
  linarith only [h,mul_le_mul_of_nonneg_left low cp.le]

include prep in
omit [Fintype I] in
theorem alternatives (out : Disjoint T S) (inp : Entrances H T S C) (sub : usable L ≤ H)
    (cp : 0 < c) (pos : 0 < C) (large : 896 ≤ (C:ℝ)*c)
    (low : scale d^580 ≤ κ) (big : 2 ≤ d)
    (margin : 256*((n:ℝ)+100) ≤ c*scale d^80) : Alternatives Γ J H T S d Z.ncard := by
  have parts := fun x (h : x ∈ S) => piece_same (color := color) h
  have kp := lt_of_lt_of_le (pow_pos (scale_pos d) 580) low
  refine ⟨usable L,usable_frequent L,sub,?_,?_⟩
  · obtain ⟨W⟩ := pack (SwitchSite (usable L) Z.ncard) S
    have sparse := switch_sparse (usable_frequent L) prep.graph W
    exact ⟨W,packed_paths L W sparse parts out inp sub switch_spacing cp kp pos large
      (sparsity_cost cp low (by linarith only [margin]))⟩
  obtain ⟨W⟩ := pack (CycleSite Γ (usable L) d Z.ncard) S
  have sparse := cycle_sparse (usable_frequent L) prep.graph prep.degrees big W
  exact ⟨W,packed_paths L W sparse parts out inp sub W.cycle_spacing cp kp pos large
    (sparsity_cost cp low (by linarith only [margin,Nat.cast_nonneg (α := ℝ) n]))⟩

end Trees

end Lovasz.Ten.Layers
end

end PartRelayAlternatives

/- Lovasz.RelaySystems -/
section PartRelaySystems

/-! # Paths to switches and sparse cycles for every prescribed subdivision -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lovasz.Nine Lovasz.Nine.Interface
variable {ρ : ℝ} (prep : Seven.Prepared G Γ J orig Z R d n)

/-- Lines 1022–1073. The choice of packing and possible paths takes
place after prescribing a piece for each source. Edges of the graph
used by the paths preserve the prescribed color. -/
def PathsToPacking (J : SimpleGraph V) (p : Plan R orig q (ambient d)) (j : Fin q)
    (s : Draw (Positions p.parts)) (a : ℕ) (c ρ : ℝ) : Prop :=
  ∀ S t, Band p j s S t → ∀ T v, Band p j s T v → Disjoint T S → v ≤ ρ*t →
    ∀ (I : Type) [Fintype I] (color : V → I), Division p j s S t c color →
      ∃ H : SimpleGraph V, H ≤ Γ ∧
        (∀ f, Binary f → edgeCost H (R.avg f) ≤
          (100+(Fintype.card I:ℝ))*scale d^1080*t*R.energy f) ∧
        Alternatives Γ J (within H color) T S d a

include prep in
theorem systems (pkg : Packets J d Z.ncard p j s W F) (routing : Routing p j s Z.ncard)
    (links : FrequentLinks J p j s Z.ncard) (b : Bounds n d c ρ δ C) :
    PathsToPacking J p j s Z.ncard c ρ := by
  intro S t tgt T v src out thin I fi color part
  obtain ⟨m,_,_,low,choose⟩ := links
  obtain ⟨L⟩ := choose S t tgt c b.cp b.cs b.high _ part.pieces
  have light : 1000*v ≤ δ^2*(c*t) := by
    linarith only [thin,congrArg (· * t) b.thin]
  obtain ⟨H,sub,use,⟨inp⟩,cost⟩ := host pkg L part src tgt out routing b.dp b.ds b.err light b.small
  refine ⟨H,sub,?_,alternatives L prep out inp use b.cp b.pos b.large low b.big b.margin⟩
  intro f hf
  refine (cost f hf).trans ?_
  have sc : 2*δ*scale d ≤ scale d^1080 :=
    (mul_le_of_le_one_left (scale_pos d).le (by linarith only [b.ds])).trans
      (le_self_pow₀ (by linarith only [pkg.2.2.2.1.big]) (by decide))
  rw [add_mul (100:ℝ) (Fintype.card I:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left sc (Nat.cast_nonneg _)))
    (tgt.positive pkg).le) (R.energy_nonneg f)

end Trees

end Lovasz.Ten.Layers
end

end PartRelaySystems

/- Lovasz.RelayLayerSystems -/
section PartRelayLayerSystems

/-! # A single assignment works for every sufficiently thin source layer -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lovasz.Nine Lovasz.Nine.Interface
variable {ρ : ℝ} (prep : Seven.Prepared G Γ J orig Z R d n)

/-- The width ratio depends only on the relative width c. The degree
threshold may depend on c and on the fixed switch constant n. -/
theorem eventually_systems (n : ℕ) (cp : 0 < c) (cs : c ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (U V : Type) [Fintype U] [Fintype V] (G : SimpleGraph U)
        (Γ J : SimpleGraph V) (orig : Γ →g G) (Z : Set U)
        (R : Weight V), Seven.Prepared G Γ J orig Z R d n →
        ∃ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
          (s : Draw (Positions p.parts)) (W F : Weight V),
          Packets J d Z.ncard p j s W F ∧ Routing p j s Z.ncard ∧
          FrequentLinks J p j s Z.ncard ∧ PathsToPacking J p j s Z.ncard c ρ := by
  obtain ⟨C,ρ,δ,rp,h⟩ := eventually_bounds n cp cs
  refine ⟨ρ,rp,?_⟩
  filter_upwards [eventually_links,h] with d pick b U V fu fv G Γ J orig Z R prep
  obtain ⟨p,j,s,W,F,pkg,route,links⟩ := pick U V G Γ J orig Z R n prep
  exact ⟨p,j,s,W,F,pkg,route,links,systems prep pkg route links b⟩

end Trees

end Lovasz.Ten.Layers
end

end PartRelayLayerSystems

/- Lovasz.RelayGraphs -/
section PartRelayGraphs

/-! # Balanced classes, contacts and path systems for the original graph hypotheses -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lovasz.Nine Lovasz.Nine.Interface

open Lovasz.Simplified Lovasz.Six

/-- One invariant preparation and one class assignment, with the
routing and both packing choices available after that assignment. -/
theorem packing_graphs (cp : 0 < c) (cs : c ≤ 1) :
    ∃ (n : ℕ) (ρ : ℝ), 0 < n ∧ 0 < ρ ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (U : Type) [Fintype U] (G : SimpleGraph U), G.Connected →
        VertexTransitive G → Regular G d →
        ∃ (V : Type) (_ : Fintype V) (Γ J : SimpleGraph V) (orig : Γ →g G)
          (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n ∧
          ∃ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
            (s : Draw (Positions p.parts)) (W F : Weight V),
            Packets J d Z.ncard p j s W F ∧ Routing p j s Z.ncard ∧
            FrequentLinks J p j s Z.ncard ∧ PathsToPacking J p j s Z.ncard c ρ := by
  obtain ⟨n,pos,input⟩ := Short.switchinput
  obtain ⟨ρ,rp,all⟩ := eventually_systems n cp cs
  refine ⟨n,ρ,pos,rp,?_⟩
  filter_upwards [Seven.prepare input,all] with d first last U fu G conn vt reg
  obtain ⟨V,fv,Γ,J,orig,Z,R,data⟩ := first U G conn vt reg
  exact ⟨V,fv,Γ,J,orig,Z,R,data,last U V G Γ J orig Z R data⟩

end Trees

end Lovasz.Ten.Layers
end

end PartRelayGraphs

/- Lovasz.TenHistory -/
section PartTenHistory

/-! # Bounding the distance of a closing jump in the original graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Shortcuts

open SimpleGraph Lovasz.Six.Arcs
variable {V : Type} {G : SimpleGraph V} {R same : V → V → Prop} {x y a b u v : V}
  {i j m n D : ℕ}

/-- The last shortcut is not allowed if its ends can already be
joined in fewer than N/D steps with a single permitted jump. -/
def Avoid (G : SimpleGraph V) (same R : V → V → Prop) (D N : ℕ) (a b : V) :=
  ∀ u v, Pair a b u v → ∀ x y i j, Hops R x u i → Hops R v y j →
    same x y → Close G x y (N^2) → N ≤ D*(i+j+1)

/-- Shortcuts in order of nondecreasing lengths, beginning with
all the edges of the original graph. -/
inductive History (G : SimpleGraph V) (same : V → V → Prop) (D : ℕ) :
    (V → V → Prop) → ℕ → Prop
  | base : History G same D G.Adj 1
  | add {R : V → V → Prop} {a b : V} {m n : ℕ} :
      History G same D R m → m ≤ n → Close G a b n →
      (D ≤ n → Avoid G same R D n a b) → History G same D (extend R a b) n

lemma History.bound (h : History G same D R n) : ∀ x y, R x y → Close G x y n := by
  induction h with
  | base => exact fun x y e => ⟨.cons e .nil,by simp⟩
  | add _ le near _ ih =>
    rintro x y (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact (ih x y e).mono le
    · exact near
    · exact near.flip

/-- Closing step in the original graph for every return in the
augmented graph, manuscript lines 1489–1497. -/
theorem History.close (h : History G same D R n) (big : 1 ≤ D)
    (p : Hops R x y m) (long : same x y) : Close G x y (D*m^2) := by
  induction h generalizing m with
  | base =>
    have le : m ≤ D*m^2 := by
      have h1 := Nat.le_mul_of_pos_left (m^2) big
      nlinarith
    exact
      (p.distance (G := G) (n := 1) (fun _ _ e => ⟨.cons e .nil,by simp⟩)).mono
        (show 1*m ≤ D*m^2 by simpa using le)
  | @add R a b q n prev inc near avoid ih =>
    have z := p.distance (History.bound (.add prev inc near avoid))
    by_cases small : n ≤ D*m
    · exact z.mono (by rw [sq,← mul_assoc]; exact Nat.mul_le_mul_right _ small)
    obtain ⟨k,le,path⟩|⟨u,v,i,j,atEnds,len,left,right⟩ := p.split
    · exact (ih path).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))
    have pos : 1 ≤ m := by omega
    have dm := Nat.le_mul_of_pos_right D pos
    have md := Nat.le_mul_of_pos_left m big
    have box : Close G x y (n^2) := z.mono (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega))
    have bad := avoid (by omega) u v atEnds x y i j left right long box
    exact (small (bad.trans (Nat.mul_le_mul_left D len))).elim

end Lovasz.Ten.Shortcuts
end

end PartTenHistory

/- Lovasz.TenLayerTrial -/
section PartTenLayerTrial

/-! # From the walk tests and a small ball to disjoint trial matrices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Returns.Kernel

variable {V : Type} [Fintype V] {K W : Kernel V} {s A : Finset V} {r b t D : ℝ}

variable {a d : ℝ} {J : Type} [Fintype J]

/-- The packet criterion at the same ball in each pair of layers,
followed by the disjoint block estimate for a trial type. -/
theorem trial_of_layers (P : J → Finset V) (s : Finset V) (col row : V → J)
    (width : J → ℝ) (wp : ∀ j, 0 < width j)
    (tests : ∀ j, W.LayerTest (P j) a d (width j) D)
    (big : 2 ≤ D) (small : (s.card:ℝ) < a/d^3)
    (mass : K.Mass (D^2)) (cap : K.Pointwise (d^(-49/100:ℝ)))
    (off : ∀ x y, row x ≠ col y → K.w x y = 0)
    (le : ∀ x y, K.w x y ≤ 4*D*
      (((W.window (P (row x))).window s).w x y / width (row x))) :
    Trial K D (d^(-49/100:ℝ)) (D^(-32:ℝ)) := by
  exact trial_all big mass cap
    (I := J) ⟨row,col,fun j => ((W.window (P j)).window s).scaleBy _ (wp j).le,off,le,
      fun j => (tests j).packet (wp j) big small⟩

end Lovasz.Ten.Returns.Kernel
end

end PartTenLayerTrial

/- Lovasz.TenClosing -/
section PartTenClosing

/-! # The closing step is available and has controlled row and column sums -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Shortcuts

open SimpleGraph Lovasz.Six.Arcs
variable {V : Type} {G : SimpleGraph V} {R same : V → V → Prop} {x y a b u v : V}
  {i j m n D : ℕ}

open Lovasz.Ten.Returns
variable {C : Type} [Fintype V] {d : ℝ} {r : ℕ}

/-- Short cycles have few positions in total. Only long cycles need
a bound on the number of positions inside an ambient ball. -/
structure Cycles (G : SimpleGraph V) (C : Type) (d : ℝ) where
  label : V → Option C
  long : C → Prop
  short : ∀ c, ¬long c → ((univ.filter fun x => label x = some c).card:ℝ) ≤ d^(2/5:ℝ)
  sparse : ∀ c, long c → ∀ x m, 1 ≤ m →
    ((univ.filter fun y => label y = some c ∧ Close G y x m).card:ℝ) ≤ 100*m*log d

namespace Cycles
variable (P : Cycles G C d)

def sameLong (x y : V) := ∃ c, P.label x = some c ∧ P.label y = some c ∧ P.long c

def permitted (n : ℕ) (x y : V) :=
  ∃ c, P.label x = some c ∧ P.label y = some c ∧ (P.long c → Close G y x n)

def matrix (n : ℕ) : Kernel V where
  w x y := if P.permitted n x y then 1 else 0
  nn x y := by split <;> simp

lemma symmetric (n : ℕ) : (P.matrix n).Symmetric := by
  have rev {u v} : P.permitted n u v → P.permitted n v u := by
    rintro ⟨c,a,b,z⟩
    exact ⟨c,b,a,fun h => (z h).flip⟩
  exact fun x y => if_congr ⟨rev,rev⟩ rfl rfl

lemma available (hist : History G P.sameLong D R n) (big : 1 ≤ D)
    (p : Hops R x y i) (len : i ≤ m) (c : C)
    (hx : P.label x = some c) (hy : P.label y = some c) :
    P.permitted (D*m^2) x y := by
  refine ⟨c,hx,hy,fun long => ?_⟩
  exact (hist.close big p ⟨c,hx,hy,long⟩).flip.mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len _))

lemma ordinary (n : ℕ) (x y : V) (h : P.permitted n x y)
    {c : C} (hx : P.label x = some c) :
    P.label y = some c ∧ (P.long c → Close G y x n) := by
  obtain ⟨b,eq,hy,last⟩ := h
  have : b = c := Option.some.inj (eq.symm.trans hx)
  exact this ▸ And.intro hy last

theorem mass (large : 1 ≤ d) (mn : 1 ≤ m)
    (room : 100*(m:ℝ)*log d ≤ d^(2/5:ℝ)*(r:ℝ)^2) :
    (P.matrix m).Mass (jump d r) := by
  have dp : 0 < d := by linarith
  have row (x) : ∑ y, (P.matrix m).w x y ≤ jump d r := by
    let s := univ.filter (P.permitted m x)
    have eq : (∑ y, (P.matrix m).w x y) = (s.card:ℝ) := by simp [s,matrix]
    rw [eq]
    by_cases ne : s.Nonempty
    · obtain ⟨y,hy⟩ := ne
      obtain ⟨c,hx,_⟩ := (mem_filter.mp hy).2
      have info (v) (hv : v ∈ s) := P.ordinary m x v (mem_filter.mp hv).2 hx
      by_cases long : P.long c
      · have sub : s ⊆ univ.filter (fun y => P.label y = some c ∧ Close G y x m) :=
          fun v hv => mem_filter.mpr ⟨mem_univ _,(info v hv).1,(info v hv).2 long⟩
        refine (Nat.cast_le.mpr (card_le_card sub)).trans
          ((P.sparse c long x m mn).trans (room.trans ?_))
        unfold jump
        rw [mul_add,mul_one]
        exact le_add_of_nonneg_left (by positivity)
      have sub : s ⊆ univ.filter (fun y => P.label y = some c) :=
        fun v hv => mem_filter.mpr ⟨mem_univ _,(info v hv).1⟩
      refine (Nat.cast_le.mpr (card_le_card sub)).trans ((P.short c long).trans ?_)
      unfold jump
      exact le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (r:ℝ)])
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    exact jump_nn dp _
  exact ⟨row,fun y => (sum_le_sum fun x _ => (P.symmetric m x y).le).trans (row y)⟩

end Cycles

end Lovasz.Ten.Shortcuts
end

end PartTenClosing

/- Lovasz.RelaySites -/
section PartRelaySites

/-! # Disjoint position sets supply the cycle labels for shortcut selection -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Six.Arcs
variable {V K : Type} {Γ G : SimpleGraph V} {d a : ℕ} {S : Finset V} {x y : V}

structure Sites (Γ : SimpleGraph V) (K : Type) (d : ℕ) where
  pos : K → Finset V
  separate : ∀ i j, i ≠ j → Disjoint (pos i) (pos j)
  local_count : ∀ i (x : V) (r : ℕ), 1 ≤ r →
    (((pos i : Set V) ∩ Lovasz.Six.Arcs.ball Γ x r).ncard:ℝ) ≤ 32*r*log (d:ℝ)

namespace Sites
variable (A : Sites Γ K d)

def tag (x : V) : Option K :=
  if h : ∃ i, x ∈ A.pos i then some h.choose else none

lemma tag_eq {i : K} : A.tag x = some i ↔ x ∈ A.pos i := by
  unfold tag
  split
  next h =>
    rw [Option.some.injEq]
    constructor
    · intro e
      exact e ▸ h.choose_spec
    intro hx
    by_contra diff
    exact disjoint_left.mp (A.separate _ _ diff) h.choose_spec hx
  next h => simp [show x ∉ A.pos i from fun e => h ⟨_,e⟩]

variable [Fintype V]
lemma positions (i : K) : (univ.filter fun x => A.tag x = some i) = A.pos i := by
  ext z
  simp [A.tag_eq]

lemma portion (i : K) (x : V) (r : ℕ) :
    ↑(univ.filter fun y => A.tag y = some i ∧ Close Γ y x r) =
      ((A.pos i : Set V) ∩ Lovasz.Six.Arcs.ball Γ x r) := by
  ext z
  simp [A.tag_eq,Close]

end Sites

end Trees

end Lovasz.Ten.Layers
end

end PartRelaySites

/- Lovasz.RelayLabels -/
section PartRelayLabels

/-! # Cycle packings instantiate the shortcut and return hypotheses -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Six.Arcs
variable {V K : Type} {Γ G : SimpleGraph V} {d a : ℕ} {S : Finset V} {x y : V}

namespace Sites

variable [Fintype V] (A : Sites Γ K d)

def cycles (big : 1 ≤ d) : Cycles Γ K d where
  label := A.tag
  long i := (d:ℝ)^(2/5:ℝ) < (A.pos i).card
  short i h := by rw [A.positions]; exact le_of_not_gt h
  sparse i _ x r rp := by
    rw [← Set.ncard_coe_finset,A.portion]
    apply (A.local_count i x r rp).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
      (log_nonneg (by exact_mod_cast big))

lemma same (big : 1 ≤ d) : (A.cycles big).sameLong x y ↔
    ∃ i, x ∈ A.pos i ∧ y ∈ A.pos i ∧ (d:ℝ)^(2/5:ℝ) < (A.pos i).card := by
  simp only [Cycles.sameLong,cycles,A.tag_eq]

end Sites

def Packing.sites (W : Packing (CycleSite Γ G d a) S) : Sites Γ (↥W.parts) d where
  pos i := i.val
  separate i j diff := W.valid.2 _ i.property _ j.property (fun e => diff (Subtype.ext e))
  local_count i x r rp := by
    rw [← (W.cycle i).site]
    exact (W.cycle i).balls x r rp

end Trees

end Lovasz.Ten.Layers
end

end PartRelayLabels

/- Lovasz.TenReach -/
section PartTenReach

/-! # Counting positions reachable within a prescribed number of augmented steps -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Shortcuts

open SimpleGraph Lovasz.Six.Arcs
variable {V : Type} {G : SimpleGraph V} {R same : V → V → Prop} {x y a b u v : V}
  {i j m n D : ℕ}

variable [Fintype V] {d : ℝ}

omit [Fintype V] in
lemma History.symmetric (h : History G same D R n) : ∀ x y, R x y → R y x := by
  induction h with
  | base => exact fun _ _ e => e.symm
  | add _ _ _ _ ih =>
    rintro x y (e|⟨u,v⟩|⟨u,v⟩)
    · exact Or.inl (ih x y e)
    · exact Or.inr (Or.inr ⟨v,u⟩)
    · exact Or.inr (Or.inl ⟨v,u⟩)

omit [Fintype V] in
lemma Hops.snoc (h : Hops R x y m) (e : R y v) : Hops R x v (m+1) := by
  induction h with
  | nil => exact .cons e (.nil _)
  | cons a _ ih => exact .cons a (ih e)

omit [Fintype V] in
lemma Hops.flip (h : Hops R x y m) (sym : ∀ u v, R u v → R v u) : Hops R y x m := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact ih.snoc (sym _ _ e)

def moves (R : V → V → Prop) (x : V) := univ.filter (fun y => x = y ∨ R x y)
def reaches (R : V → V → Prop) (x : V) := fun n : ℕ =>
  univ.filter (fun y => ∃ i ≤ n, Hops R x y i)

lemma Hops.mem (p : Hops R x y i) (le : i ≤ n) : y ∈ reaches R x n :=
  mem_filter.mpr ⟨mem_univ _,_,le,p⟩

lemma union_est {X Y : Type} (s : Finset X) (F : X → Finset Y)
    {A B : ℝ} (bn : 0 ≤ B) (cap : (s.card:ℝ) ≤ A)
    (le : ∀ x ∈ s, ((F x).card:ℝ) ≤ B) : ((s.biUnion F).card:ℝ) ≤ A*B := by
  have h : (s.biUnion F).card ≤ ∑ x ∈ s, (F x).card := card_biUnion_le
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum le).trans (by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right cap bn)

lemma reach_bound (dn : 0 ≤ d) (deg : ∀ u, ((moves R u).card:ℝ) ≤ d) (x : V) (n : ℕ) :
    ((reaches R x n).card:ℝ) ≤ d^n := by
  induction n generalizing x with
  | zero =>
    have sub : reaches R x 0 ⊆ {x} := by
      intro y hy
      obtain ⟨j,le,p⟩ := (mem_filter.mp hy).2
      obtain rfl : j = 0 := by omega
      cases p; exact mem_singleton_self _
    simpa using (Nat.cast_le.mpr (card_le_card sub) :
      ((reaches R x 0).card:ℝ) ≤ ({x} : Finset V).card)
  | succ n ih =>
    have sub : reaches R x (n+1) ⊆ (moves R x).biUnion (fun v => reaches R v n) := by
      intro y hy
      obtain ⟨j,le,p⟩ := (mem_filter.mp hy).2
      cases p with
      | nil =>
        exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,
          (Hops.nil _).mem (Nat.zero_le _)⟩
      | cons e q =>
        exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,Or.inr e⟩,q.mem (by omega)⟩
    rw [pow_succ']
    exact (Nat.cast_le.mpr (card_le_card sub)).trans
      (union_est _ _ (by positivity) (deg x) fun u _ => ih u)

end Lovasz.Ten.Shortcuts
end

end PartTenReach

/- Lovasz.TenDestinations -/
section PartTenDestinations

/-! # The forbidden destinations from two ordinary stretches and a jump -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Shortcuts

open SimpleGraph Lovasz.Six.Arcs
variable {V : Type} {G : SimpleGraph V} {R same : V → V → Prop} {x y a b u v : V}
  {i j m n D : ℕ}

open Lovasz.Ten.Returns
variable {C : Type} [Fintype V] {d : ℝ} {r : ℕ}

namespace Cycles
variable (P : Cycles G C d) {q N : ℕ} {bnd : ℝ}

def targets (N : ℕ) (x : V) :=
  univ.filter fun y => P.sameLong x y ∧ Close G x y (N^2)

lemma targets_size (large : 1 ≤ d) (pos : 1 ≤ N) (x : V) :
    ((P.targets N x).card:ℝ) ≤ 100*(N:ℝ)^2*log d := by
  by_cases ne : (P.targets N x).Nonempty
  · obtain ⟨y,hy⟩ := ne
    obtain ⟨c,hx,_,long⟩ := (mem_filter.mp hy).2.1
    have sub : P.targets N x ⊆
        univ.filter (fun v => P.label v = some c ∧ Close G v x (N^2)) := by
      intro v hv
      obtain ⟨⟨b,eq,z,_⟩,close⟩ := (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨mem_univ _,z.trans (eq.symm.trans hx),close.flip⟩
    refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
    simpa using P.sparse c long x (N^2) (one_le_pow₀ pos)
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
  exact mul_nonneg (by positivity) (log_nonneg large)

def excluded (R : V → V → Prop) (N q : ℕ) (a : V) :=
  (range (q+1)).biUnion fun i =>
    (reaches R a i).biUnion fun x =>
      (P.targets N x).biUnion fun y => reaches R y (q-i)

lemma rejected (sym : ∀ u v, R u v → R v u) (one : Hops R x a i) (two : Hops R b y j)
    (same : P.sameLong x y) (near : Close G x y (N^2)) (len : i+j ≤ q) :
    b ∈ P.excluded R N q a := by
  exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨x,(one.flip sym).mem le_rfl,
    mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,same,near⟩,(two.flip sym).mem (by omega)⟩⟩⟩

lemma avoid (sym : ∀ u v, R u v → R v u) (dp : 1 ≤ D)
    (free : b ∉ P.excluded R N (N/D) a) : Avoid G P.sameLong R D N a b := by
  intro u v pair x y i j one two same near
  by_contra! lt
  have le : i+j ≤ N/D := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_left D (by omega : i+j ≤ i+j+1)).trans lt.le
  apply free
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact P.rejected sym one two same near le
  obtain ⟨c,hx,hy,hl⟩ := same
  exact P.rejected sym (two.flip sym) (one.flip sym) ⟨c,hy,hx,hl⟩ near.flip (by omega)

end Cycles

end Lovasz.Ten.Shortcuts
end

end PartTenDestinations

/- Lovasz.TenExcluded -/
section PartTenExcluded

/-! # A finite bound for the list of forbidden destinations -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Shortcuts

open SimpleGraph Lovasz.Six.Arcs
variable {V : Type} {G : SimpleGraph V} {R same : V → V → Prop} {x y a b u v : V}
  {i j m n D : ℕ}

open Lovasz.Ten.Returns
variable {C : Type} [Fintype V] {d : ℝ} {r : ℕ}

namespace Cycles
variable (P : Cycles G C d) {q N : ℕ} {bnd : ℝ}

theorem excluded_size (large : 1 ≤ d) (pos : 1 ≤ N) (bn : 0 ≤ bnd)
    (deg : ∀ u, ((moves R u).card:ℝ) ≤ bnd) (q : ℕ) (a : V) :
    ((P.excluded R N q a).card:ℝ) ≤
      (q+1:ℝ) * (100*(N:ℝ)^2*log d*bnd^q) := by
  have ln := log_nonneg large
  refine union_est _ _ (by positivity) (by simp) ?_
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  have eq : 100*(N:ℝ)^2*log d*bnd^q =
      bnd^i * ((100*(N:ℝ)^2*log d)*bnd^(q-i)) := by
    rw [mul_left_comm (bnd^i),← pow_add,Nat.add_sub_of_le le]
  rw [eq]
  refine union_est _ _ (by positivity) (reach_bound bn deg a i) ?_
  exact fun x _ => union_est _ _ (by positivity) (P.targets_size large pos x)
    fun y _ => reach_bound bn deg y (q-i)

theorem choose (large : 1 ≤ d) (dp : 1 ≤ D) (hist : History G P.sameLong D R n)
    (step : n ≤ N) (bn : 0 ≤ bnd) (deg : ∀ u, ((moves R u).card:ℝ) ≤ bnd)
    (L : Finset V) (ne : L.Nonempty) (close : ∀ x ∈ L, Close G a x N)
    (many : D ≤ N → (((N/D:ℕ):ℝ)+1) * (100*(N:ℝ)^2*log d*bnd^(N/D)) < L.card) :
    ∃ b ∈ L, History G P.sameLong D (extend R a b) N := by
  by_cases small : D ≤ N
  · have few := P.excluded_size large (dp.trans small) bn deg (N/D) a
    have lt : (P.excluded R N (N/D) a).card < L.card :=
      Nat.cast_lt.mp (few.trans_lt (many small))
    obtain ⟨b,hb,out⟩ := exists_mem_notMem_of_card_lt_card lt
    exact ⟨b,hb,.add hist step (close b hb) (fun _ => P.avoid hist.symmetric dp out)⟩
  obtain ⟨b,hb⟩ := ne
  exact ⟨b,hb,.add hist step (close b hb) (fun e => (small e).elim)⟩

end Cycles

end Lovasz.Ten.Shortcuts
end

end PartTenExcluded

/- Lovasz.TenVolume -/
section PartTenVolume

/-! # Ball sizes after adding pairwise disjoint shortcut edges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Shortcuts

open SimpleGraph Lovasz.Six.Arcs
variable {V : Type} {G : SimpleGraph V} {R same : V → V → Prop} {x y a b u v : V}
  {i j m n D : ℕ}

variable [Fintype V] {d : ℝ}

lemma small_ball {a : ℝ} (ap : 0 < a) (dp : 0 < d)
    (deg : ∀ v, ((moves R v).card:ℝ) ≤ d+2)
    (room : (m+3:ℝ)*log (d+2) < log a) (x : V) :
    ((reaches R x m).card:ℝ) < a/d^3 := by
  have h : (d+2)^m*(d+2)^3 < a := by
    apply (Real.log_lt_log_iff (by positivity) ap).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    linarith
  rw [lt_div_iff₀ (by positivity)]
  exact lt_of_le_of_lt (mul_le_mul (reach_bound (by positivity) deg x m)
    (pow_le_pow_left₀ dp.le (by linarith) 3) (by positivity) (by positivity)) h

/-- At most one new neighbor at each vertex, because the shortcut
endpoints are disjoint. -/
def Limited (G : SimpleGraph V) (R : V → V → Prop) :=
  ∀ x y z, R x y → ¬ G.Adj x y → R x z → ¬ G.Adj x z → y = z

lemma Limited.degree (lim : Limited G R)
    (deg : ∀ v, ((G.neighborSet v).ncard:ℝ) ≤ d) (x : V) :
    ((moves R x).card:ℝ) ≤ d+2 := by
  let s := (G.neighborSet x).toFinset
  let extra := (moves R x).filter fun v => v ≠ x ∧ ¬ G.Adj x v
  have sub : moves R x ⊆ insert x (s ∪ extra) := by
    intro v h
    rw [mem_insert,mem_union]
    by_cases e : v = x
    · exact Or.inl e
    by_cases a : G.Adj x v
    · exact Or.inr (.inl (Set.mem_toFinset.mpr a))
    exact Or.inr (.inr (mem_filter.mpr ⟨h,e,a⟩))
  have one : extra.card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy,e,ay⟩ := mem_filter.mp hy
    obtain ⟨hz,f,az⟩ := mem_filter.mp hz
    exact lim x y z ((mem_filter.mp hy).2.resolve_left (Ne.symm e)) ay
      ((mem_filter.mp hz).2.resolve_left (Ne.symm f)) az
  have cnt := (card_le_card sub).trans (card_insert_le _ _)
  have nat : (moves R x).card ≤ s.card+2 := by have := card_union_le s extra; omega
  have ds : (s.card:ℝ) ≤ d := by simpa only [s,Set.toFinset_card,Set.fintypeCard_eq_ncard] using deg x
  exact (Nat.cast_le.mpr nat).trans (by push_cast; linarith)

end Lovasz.Ten.Shortcuts
end

end PartTenVolume

/- Lovasz.TenRequest -/
section PartTenRequest

/-! # Maintaining a matching of shortcuts as new endpoints are chosen -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Shortcuts

open SimpleGraph Lovasz.Six.Arcs
variable {V : Type} {G : SimpleGraph V} {R same : V → V → Prop} {x y a b u v : V}
  {i j m n D : ℕ}

variable [Fintype V] {d : ℝ}

def Fresh (G : SimpleGraph V) (R : V → V → Prop) (x : V) := ∀ y, R x y → G.Adj x y

omit [Fintype V] in
lemma Limited.add (lim : Limited G R) (fa : Fresh G R a) (fb : Fresh G R b) :
    Limited G (extend R a b) := by
  intro x y z e h f k
  rcases e with old|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases f with old'|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact lim _ _ _ old h old' k
    · exact (h (fa _ old)).elim
    · exact (h (fb _ old)).elim
  · rcases f with old|⟨_,rfl⟩|⟨eq,rfl⟩
    · exact (k (fa _ old)).elim
    · rfl
    · exact eq.symm
  · rcases f with old|⟨eq,rfl⟩|⟨_,rfl⟩
    · exact (k (fb _ old)).elim
    · exact eq.symm
    · rfl

omit [Fintype V] in
lemma Fresh.add (h : Fresh G R x) (sa : x ≠ a) (sb : x ≠ b) : Fresh G (extend R a b) x := by
  rintro y (old|⟨e,_⟩|⟨e,_⟩)
  · exact h y old
  · exact (sa e).elim
  · exact (sb e).elim

/-- A list of possible destinations from a boundary vertex. The
length N bounds the original tree paths, before adding shortcuts. -/
structure Request (V : Type) where
  src : V
  dest : Finset V
  N : ℕ

namespace Request
variable {L : List (Request V)} {s : Request V}

def ports (s : Request V) := insert s.src s.dest
def before (s t : Request V) := s.N ≤ t.N ∧ Disjoint s.ports t.ports

def Enough (G : SimpleGraph V) (D : ℕ) (d : ℝ) (s : Request V) :=
  1 ≤ s.N ∧ s.dest.Nonempty ∧ (∀ x ∈ s.dest, Close G s.src x s.N) ∧
  (D ≤ s.N → (((s.N/D:ℕ):ℝ)+1) * (100*(s.N:ℝ)^2*log d*(d+2)^(s.N/D)) < s.dest.card)

def Free (G : SimpleGraph V) (R : V → V → Prop) (s : Request V) :=
  ∀ x ∈ s.ports, Fresh G R x

omit [Fintype V] in
lemma Free.next {t : Request V} (h : t.Free G R) (lt : s.before t) (hb : b ∈ s.dest) :
    t.Free G (extend R s.src b) := by
  intro x hx
  apply (h x hx).add
  · intro e
    exact disjoint_left.mp lt.2 (mem_insert_self _ _) (e ▸ hx)
  · intro e
    exact disjoint_left.mp lt.2 (mem_insert_of_mem hb) (e ▸ hx)

/-- The final relation is obtained by choosing one destination from
each list, with no extra edges. -/
inductive Draw : List (Request V) → (V → V → Prop) → (V → V → Prop) → Prop
  | nil (R : V → V → Prop) : Draw [] R R
  | cons {s : Request V} {l : List (Request V)} {R T : V → V → Prop} {v : V} :
      v ∈ s.dest → Draw l (extend R s.src v) T → Draw (s::l) R T

end Request

end Lovasz.Ten.Shortcuts
end

end PartTenRequest

/- Lovasz.TenProcess -/
section PartTenProcess

/-! # Simultaneously fixing all shortcuts in order of increasing length -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Shortcuts

open SimpleGraph Lovasz.Six.Arcs
variable {V : Type} {G : SimpleGraph V} {R same : V → V → Prop} {x y a b u v : V}
  {i j m n D : ℕ}

open Lovasz.Ten.Returns
variable {C : Type} [Fintype V] {d : ℝ} {r : ℕ}

namespace Cycles
variable (P : Cycles G C d) {q N : ℕ} {bnd : ℝ}

variable {L : List (Request V)}

theorem process (large : 1 ≤ d) (dp : 1 ≤ D) (deg : ∀ v, ((G.neighborSet v).ncard:ℝ) ≤ d)
    (sorted : L.Pairwise Request.before) (data : ∀ s ∈ L, s.Enough G D d)
    (hist : History G P.sameLong D R n) (lim : Limited G R)
    (low : ∀ s ∈ L, n ≤ s.N) (free : ∀ s ∈ L, s.Free G R) :
    ∃ T m, Request.Draw L R T ∧ History G P.sameLong D T m ∧ Limited G T := by
  induction L generalizing R n with
  | nil => exact ⟨R,n,.nil _,hist,lim⟩
  | cons s l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨_,ne,close,many⟩ := data s List.mem_cons_self
    have step := low s List.mem_cons_self
    obtain ⟨b,hb,nextHist⟩ :=
      P.choose large dp hist step (by linarith : 0 ≤ d+2) (lim.degree deg) _ ne close many
    have openS := free s List.mem_cons_self
    have nextLim := lim.add (openS _ (mem_insert_self _ _)) (openS _ (mem_insert_of_mem hb))
    obtain ⟨T,m,draw,done,limited⟩ := ih tail
      (fun u hu => data u (List.mem_cons_of_mem _ hu)) nextHist nextLim
      (fun u hu => (head u hu).1)
      (fun u hu => (free u (List.mem_cons_of_mem _ hu)).next (head u hu) hb)
    exact ⟨T,m,.cons hb draw,done,limited⟩

/-- Choose the entire list before the variable links are paired.
The input supplies numerical room at the actual lengths. -/
theorem shortcuts (large : 1 ≤ d) (dp : 1 ≤ D)
    (deg : ∀ v, ((G.neighborSet v).ncard:ℝ) ≤ d)
    (sorted : L.Pairwise Request.before) (data : ∀ s ∈ L, s.Enough G D d) :
    ∃ T m, Request.Draw L G.Adj T ∧ History G P.sameLong D T m ∧
      ∀ v, ((moves T v).card:ℝ) ≤ d+2 := by
  have lim : Limited G G.Adj := fun _ _ _ e h => (h e).elim
  obtain ⟨T,m,draw,hist,bound⟩ := P.process large dp deg sorted data .base lim
    (fun s hs => (data s hs).1) (fun _ _ _ _ _ h => h)
  exact ⟨T,m,draw,hist,bound.degree deg⟩

end Cycles

end Lovasz.Ten.Shortcuts
end

end PartTenProcess

/- Lovasz.RelayLogs -/
section PartRelayLogs

/-! # Exponential room for avoiding all previously reachable destinations -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open Lovasz.Ten.Returns Lovasz.Ten.Shortcuts Lovasz.Unified Filter
variable {n d D : ℕ} {x y z : ℝ}

lemma base_log : 3/10 ≤ log (10/7) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/10)
  rw [show (10/7:ℝ) = (7/10:ℝ)⁻¹ by norm_num,Real.log_inv]
  linarith only [h]

lemma log_cost (h : 10000 ≤ x) : log 200 + 4*log x ≤ x/8 := by
  have p : 0 < x := by linarith
  have l := Real.log_le_sub_one_of_pos (show 0 < x/64 by positivity)
  rw [Real.log_div p.ne' (by norm_num)] at l
  linarith only [h,l,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 200)]

lemma log_degree_plus (h : 2 ≤ x) : log (x+2) ≤ 2*log x := by
  have xp : 0 < x := by linarith
  have l := Real.log_le_log (show 0 < x+2 by positivity)
    (show x+2 ≤ x^2 by nlinarith)
  rw [Real.log_pow,Nat.cast_ofNat] at l
  exact l

lemma avoid_growth (large : 10000 ≤ (n:ℝ)) (dp : 2 ≤ d) (h : 100*(D:ℝ)*log d ≤ n) :
    200*(n:ℝ)^4*((d:ℝ)+2)^D < (10/7:ℝ)^n := by
  have np : (0:ℝ) < n := by linarith
  have two : (2:ℝ) ≤ d := by exact_mod_cast dp
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  linarith only [large,log_cost large,h,mul_le_mul_of_nonneg_left
    (log_degree_plus two) (Nat.cast_nonneg (α := ℝ) D),mul_le_mul_of_nonneg_left base_log np.le]

end Trees

end Lovasz.Ten.Layers
end

end PartRelayLogs

/- Lovasz.RelayAvoid -/
section PartRelayAvoid

/-! # A uniform bound at every path length at least D -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open Lovasz.Ten.Returns Lovasz.Ten.Shortcuts Lovasz.Unified Filter
variable {n d D : ℕ} {x y z : ℝ}

def RoomForShortcuts (d : ℕ) :=
  ∀ n : ℕ, sizeD d ≤ n →
    (((n/sizeD d:ℕ):ℝ)+1)*(100*(n:ℝ)^2*log d*((d:ℝ)+2)^(n/sizeD d)) < (10/7:ℝ)^n

lemma shortcut_room (dp : 2 ≤ d) (big : 10000 ≤ scale d) (cheap : 100*log d ≤ scale d) :
    RoomForShortcuts d := by
  intro n sn
  have le : scale d ≤ (n:ℝ) := by unfold scale; exact_mod_cast sn
  have hn := big.trans le
  have dn : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have lg := Real.log_nonneg dn
  have s : (↑(n/sizeD d:ℕ):ℝ) * scale d ≤ n := by
    unfold scale
    exact_mod_cast Nat.div_mul_le_self n (sizeD d)
  have key : 100*(↑(n/sizeD d:ℕ):ℝ)*log d ≤ n := by
    linarith only [s,mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg (α := ℝ) (n/sizeD d))]
  refine lt_of_le_of_lt ?_ (avoid_growth hn dp key)
  have count : (↑(n/sizeD d:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.div_le_self _ _
  have lo : log d ≤ (n:ℝ) := by linarith only [cheap,le,lg]
  calc
    _ ≤ 2*(n:ℝ)*(100*(n:ℝ)^2*n*((d:ℝ)+2)^(n/sizeD d)) := by
      exact mul_le_mul (by linarith only [count,hn]) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left lo (by positivity)) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

theorem eventually_shortcuts : ∀ᶠ d : ℕ in atTop, RoomForShortcuts d := by
  filter_upwards [eventually_ready,eventually_ge_atTop 2,
    scale_grows.eventually (eventually_ge_atTop 10000),cost_room 2000000 (by norm_num)]
    with d r dp big cheap
  exact shortcut_room dp big (by linarith only [r.ratio,cheap])

end Trees

end Lovasz.Ten.Layers
end

end PartRelayAvoid

/- Lovasz.RelayRequest -/
section PartRelayRequest

/-! # The concrete path options satisfy the shortcut-request interface -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open Lovasz.Ten.Returns Lovasz.Ten.Shortcuts Lovasz.Unified Filter
variable {n d D : ℕ} {x y z : ℝ}
open SimpleGraph
variable {V I : Type} {G Γ : SimpleGraph V} {start : I → V} {inside target : Finset V}
  {near : V → Finset V} {i j : I} {z : V}
namespace Options
variable (O : Options G start inside target near)

def request (i : I) : Request V := ⟨start i,O.list i,O.depth i+1⟩

lemma listed {i : I} (h : z ∈ O.list i) :
    ∃ k, O.dest ⟨i,k⟩ = z := by simpa [list] using h

lemma list_nonempty (i : I) : (O.list i).Nonempty := by
  let k : Fin (Branch.groups (O.depth i+1)) := ⟨0,Branch.groups_pos _⟩
  exact ⟨_,mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩

lemma enough (sub : G ≤ Γ) (room : RoomForShortcuts d) (i : I) :
    (O.request i).Enough Γ (sizeD d) d := by
  refine ⟨Nat.succ_pos _,O.list_nonempty i,?_,fun h =>
    (room _ h).trans_le (O.list_size i)⟩
  intro z hz
  obtain ⟨k,rfl⟩ := O.listed hz
  let g : G →g Γ := ⟨id,fun e => sub e⟩
  have eq : ((O.walk ⟨i,k⟩).map g).length = O.depth i+1 := by rw [Walk.length_map,O.length]
  exact ⟨(O.walk ⟨i,k⟩).map g,eq.le⟩

lemma port (h : z ∈ (O.request i).ports) :
    ∃ k, z ∈ (O.walk ⟨i,k⟩).support := by
  rcases mem_insert.mp h with rfl | h
  · exact ⟨⟨0,Branch.groups_pos _⟩,(O.walk _).start_mem_support⟩
  obtain ⟨k,rfl⟩ := O.listed h
  exact ⟨k,(O.walk _).end_mem_support⟩

lemma apart (ne : i ≠ j) : Disjoint (O.request i).ports (O.request j).ports := by
  refine disjoint_left.mpr fun z h g => ?_
  obtain ⟨k,hk⟩ := O.port h
  obtain ⟨l,hl⟩ := O.port g
  exact disjoint_left.mp (O.separate ⟨i,k⟩ ⟨j,l⟩ ne)
    (List.mem_toFinset.mpr hk) (List.mem_toFinset.mpr hl)

end Options

end Trees

end Lovasz.Ten.Layers
end

end PartRelayRequest

/- Lovasz.RelayRecover -/
section PartRelayRecover

/-! # Recovering the chosen option at each source from a shortcut draw -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open Lovasz.Ten.Returns Lovasz.Ten.Shortcuts Lovasz.Unified Filter
variable {n d D : ℕ} {x y z : ℝ}
open SimpleGraph
variable {V I : Type} {G Γ : SimpleGraph V} {start : I → V} {inside target : Finset V}
  {near : V → Finset V} {i j : I} {z : V}
namespace Options
variable (O : Options G start inside target near)

variable {R T : V → V → Prop}

/-- The relation records exactly one pair for every index in the list. -/
lemma recover {l : List I} (nd : l.Nodup) (draw : Request.Draw (l.map O.request) R T) :
    ∃ f : ∀ i, Fin (Branch.groups (O.depth i + 1)), ∀ x y, T x y ↔
      R x y ∨ ∃ i ∈ l, Pair (start i) (O.dest ⟨i,f i⟩) x y := by
  induction l generalizing R with
  | nil =>
    cases draw
    exact ⟨fun _ => ⟨0,Branch.groups_pos _⟩,fun x y => by simp⟩
  | cons i l ih =>
    obtain ⟨miss,nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons] at draw
    cases draw with
    | @cons _ _ _ _ v hv tail =>
      obtain ⟨k,hk⟩ := O.listed hv
      obtain ⟨f,hf⟩ := ih nd' tail
      let g := Function.update f i k
      have gi : g i = k := Function.update_self _ _ _
      have gj (j) (hj : j ∈ l) : g j = f j :=
        Function.update_of_ne (show j ≠ i from fun e => miss (e ▸ hj)) _ _
      refine ⟨g,fun x y => ?_⟩
      rw [hf]
      change (R x y ∨ Pair (start i) v x y) ∨ _ ↔ _
      constructor
      · rintro ((old|here)|⟨j,hj,e⟩)
        · exact .inl old
        · exact .inr ⟨i,List.mem_cons_self,by rw [gi,hk]; exact here⟩
        exact .inr ⟨j,List.mem_cons_of_mem _ hj,by rw [gj _ hj]; exact e⟩
      rintro (old|⟨j,hj,e⟩)
      · exact .inl (.inl old)
      rcases List.mem_cons.mp hj with rfl|a
      · rw [gi,hk] at e
        exact .inl (.inr e)
      rw [gj _ a] at e
      exact .inr ⟨_,a,e⟩

end Options

end Trees

end Lovasz.Ten.Layers
end

end PartRelayRecover

/- Lovasz.RelaySorting -/
section PartRelaySorting

/-! # Ordering all finite shortcut requests by length -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open Lovasz.Ten.Returns Lovasz.Ten.Shortcuts Lovasz.Unified Filter
variable {n d D : ℕ} {x y z : ℝ}

variable {I V : Type} [Fintype I]

theorem request_order (R : I → Request V)
    (apart : ∀ i j, i ≠ j → Disjoint (R i).ports (R j).ports) :
    ∃ l : List I, l.Nodup ∧ (∀ i, i ∈ l) ∧ (l.map R).Pairwise Request.before := by
  let le := fun i j => decide ((R i).N ≤ (R j).N)
  let l := (univ : Finset I).toList
  have sorted : (l.mergeSort le).Pairwise fun i j => (R i).N ≤ (R j).N := by
    have h := List.pairwise_mergeSort (le := le)
      (by intro x y z; simp only [le,decide_eq_true_eq]; exact Nat.le_trans)
      (by intro x y; simpa [le] using le_total (R x).N (R y).N) l
    simpa [le] using h
  have perm := List.mergeSort_perm l le
  have nodup := perm.nodup_iff.mpr (nodup_toList (s := (univ : Finset I)))
  refine ⟨_,nodup,fun i => perm.mem_iff.mpr (by simp [l]),?_⟩
  rw [List.pairwise_map]
  exact List.pairwise_and_iff.mpr ⟨sorted,nodup.imp (fun {_ _} h => apart _ _ h)⟩

end Trees

end Lovasz.Ten.Layers
end

end PartRelaySorting

/- Lovasz.RelayDraw -/
section PartRelayDraw

/-! # Shortcut selection on the actual paths, with the chosen indices recovered -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open Lovasz.Ten.Returns Lovasz.Ten.Shortcuts Lovasz.Unified Filter
variable {n d D : ℕ} {x y z : ℝ}
open SimpleGraph
variable {V I : Type} {G Γ : SimpleGraph V} {start : I → V} {inside target : Finset V}
  {near : V → Finset V} {i j : I} {z : V}
namespace Options
variable (O : Options G start inside target near)
variable [Fintype I] [Fintype V] {K : Type} (P : Cycles Γ K d)

theorem schedule (sub : G ≤ Γ) (room : RoomForShortcuts d) (big : 1 ≤ d)
    (reg : Regular Γ d) :
    ∃ (f : ∀ i, Fin (Branch.groups (O.depth i + 1))) (T : V → V → Prop) (n : ℕ),
      History Γ P.sameLong (sizeD d) T n ∧ Limited Γ T ∧
      ∀ x y, T x y ↔ Γ.Adj x y ∨ ∃ i, Pair (start i) (O.dest ⟨i,f i⟩) x y := by
  obtain ⟨l,nd,full,sorted⟩ := request_order O.request (fun _ _ ne => O.apart ne)
  have data (s) (h : s ∈ l.map O.request) : s.Enough Γ (sizeD d) d := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact O.enough sub room _
  have dp : 1 ≤ sizeD d := by
    have h : 0 < sizeD d := by unfold sizeD; exact Nat.ceil_pos.mpr (exp_pos _)
    exact h
  have deg (x) : ((Γ.neighborSet x).ncard:ℝ) ≤ d := by rw [reg x]
  have lim : Limited Γ Γ.Adj := fun _ _ _ e h => (h e).elim
  obtain ⟨T,n,draw,hist,cap⟩ := P.process (by exact_mod_cast big) dp deg sorted data
    .base lim (fun s h => (data s h).1) (fun _ _ _ _ _ h => h)
  obtain ⟨f,eq⟩ := O.recover nd draw
  exact ⟨f,T,n,hist,cap,fun x y => by simpa only [full,true_and] using eq x y⟩

end Options

end Trees

end Lovasz.Ten.Layers
end

end PartRelayDraw

/- Lovasz.RelayDegreeBound -/
section PartRelayDegreeBound

/-! # One extra neighbor per vertex in the augmented simple graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open Lovasz.Ten.Returns Lovasz.Ten.Shortcuts Lovasz.Unified Filter
variable {n d D : ℕ} {x y : ℝ}
open SimpleGraph
variable {V I : Type} {G Γ : SimpleGraph V} {start : I → V} {inside target : Finset V}
  {near : V → Finset V} {i j : I} {z : V}

lemma degree_bound [Fintype V] (reg : Regular Γ d) (lim : Limited Γ G.Adj) (v : V) :
    (G.neighborSet v).ncard ≤ d+1 := by
  let s := (Γ.neighborSet v).toFinset
  let t := (G.neighborSet v).toFinset
  have small : (t \ s).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    obtain ⟨c,e⟩ := mem_sdiff.mp hy
    exact lim v x y (Set.mem_toFinset.mp a) (fun p => b (Set.mem_toFinset.mpr p))
      (Set.mem_toFinset.mp c) (fun p => e (Set.mem_toFinset.mpr p))
  have sub : t ⊆ s ∪ (t \ s) := by
    intro x h
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun a => mem_sdiff.mpr ⟨h,a⟩)
  have count := (card_le_card sub).trans ((card_union_le s _).trans (Nat.add_le_add_left small _))
  simpa only [s,t,Set.toFinset_card,Set.fintypeCard_eq_ncard,reg v] using count

lemma different_ends {u v : V} {p : G.Walk u v} (h : p.IsPath) (pos : 0 < p.length) :
    u ≠ v := by
  intro e
  subst v
  cases p with
  | nil => simp at pos
  | cons a p => exact ((Walk.cons_isPath_iff _ _).mp h).2 p.end_mem_support

end Trees

end Lovasz.Ten.Layers
end

end PartRelayDegreeBound

/- Lovasz.RelayAugment -/
section PartRelayAugment

/-! # Adding exactly the selected shortcut edges to the ambient graph -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open Lovasz.Ten.Returns Lovasz.Ten.Shortcuts Lovasz.Unified Filter
variable {n d D : ℕ} {x y z : ℝ}
open SimpleGraph
variable {V I : Type} {G Γ : SimpleGraph V} {start : I → V} {inside target : Finset V}
  {near : V → Finset V} {i j : I} {z : V}
namespace Options
variable (O : Options G start inside target near)

abbrev Pick := ∀ i, Fin (Branch.groups (O.depth i + 1))

def added (f : O.Pick) (x y : V) :=
  ∃ i, Pair (start i) (O.dest ⟨i,f i⟩) x y

lemma no_loop (f : O.Pick) (x : V) : ¬ O.added f x x := by
  rintro ⟨i,e⟩
  have diff := different_ends (O.path ⟨i,f i⟩) (by rw [O.length]; exact Nat.succ_pos _)
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · exact diff (a.symm.trans b)
  exact diff (b.symm.trans a)

def augmented (Γ : SimpleGraph V) (f : O.Pick) : SimpleGraph V where
  Adj x y := Γ.Adj x y ∨ O.added f x y
  symm := ⟨by
    rintro x y (e|⟨i,⟨a,b⟩|⟨a,b⟩⟩)
    · exact .inl e.symm
    · exact .inr ⟨i,.inr ⟨b,a⟩⟩
    exact .inr ⟨i,.inl ⟨b,a⟩⟩⟩
  loopless := ⟨by
    rintro x (old|extra)
    · exact old.ne rfl
    exact O.no_loop f x extra⟩

lemma extends_base (f : O.Pick) : Γ ≤ O.augmented Γ f := fun _ _ e => .inl e

lemma includes (f : O.Pick) (i : I) :
    (O.augmented Γ f).Adj (start i) (O.dest ⟨i,f i⟩) := .inr ⟨i,.inl ⟨rfl,rfl⟩⟩

variable [Fintype I] [Fintype V] {K : Type} (P : Cycles Γ K d)

theorem augment (sub : G ≤ Γ) (room : RoomForShortcuts d) (big : 1 ≤ d)
    (reg : Regular Γ d) :
    ∃ f : O.Pick, (∀ v, ((O.augmented Γ f).neighborSet v).ncard ≤ d+1) ∧
      ∃ n, History Γ P.sameLong (sizeD d) (O.augmented Γ f).Adj n := by
  obtain ⟨f,T,n,hist,lim,eq⟩ := O.schedule P sub room big reg
  have e : T = (O.augmented Γ f).Adj := funext fun x => funext fun y => propext (eq x y)
  rw [e] at hist lim
  exact ⟨f,degree_bound reg lim,n,hist⟩

end Options

end Trees

end Lovasz.Ten.Layers
end

end PartRelayAugment

/- Lovasz.RelayConnect -/
section PartRelayConnect

/-! # The closing-distance bound for paths chosen on the actual sites -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Shortcuts Lovasz.Ten.Returns Lovasz.Six.Arcs
variable {V K : Type} {Γ G : SimpleGraph V} {d a : ℕ} {S : Finset V} {x y : V}

open Lovasz.Unified

/-- The endpoints of every short walk along original edges and the selected shortcuts,
when on one long cycle, are close in the original graph. -/
theorem choose_paths [Fintype V] {I : Type} [Fintype I] {H : SimpleGraph V}
    {start : I → V} {inside target : Finset V} {near : V → Finset V}
    (A : Sites Γ K d) (O : Options H start inside target near)
    (sub : H ≤ Γ) (room : RoomForShortcuts d) (big : 1 ≤ d) (reg : Regular Γ d) :
    ∃ f : O.Pick, (∀ v, ((O.augmented Γ f).neighborSet v).ncard ≤ d+1) ∧
      (∃ n, History Γ (A.cycles big).sameLong (sizeD d) (O.augmented Γ f).Adj n) ∧
      ∀ (i : K), (d:ℝ)^(2/5:ℝ) < (A.pos i).card →
        ∀ x ∈ A.pos i, ∀ y ∈ A.pos i, ∀ m,
          Hops (O.augmented Γ f).Adj x y m → Close Γ x y (sizeD d*m^2) := by
  obtain ⟨f,deg,n,hist⟩ := O.augment (A.cycles big) sub room big reg
  refine ⟨f,deg,⟨n,hist⟩,?_⟩
  intro i long x hx y hy m walk
  have dp : 0 < sizeD d := by unfold sizeD; exact Nat.ceil_pos.mpr (exp_pos _)
  exact hist.close dp walk ((A.same big).mpr ⟨i,hx,hy,long⟩)

end Trees

end Lovasz.Ten.Layers
end

end PartRelayConnect

/- Lovasz.RelayEquipped -/
section PartRelayEquipped

/-! # Shortcut choices for the original graph hypotheses -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lovasz.Ten.Layers

namespace Trees
open SimpleGraph Lovasz.Ten.Returns Lovasz.Unified Filter Lovasz.Orientation
open Roles
open Shuffle (Draw)
variable {V U I : Type} [Fintype V] [Fintype U] {Γ J : SimpleGraph V} {G : SimpleGraph U}
  {orig : Γ →g G} {Z : Set U} {R W F : Weight V}
  {q d n a C : ℕ} {p : Plan R orig q (ambient d)} {j : Fin q}
  {s : Draw (Positions p.parts)} {S T : Finset V}
  {t v w δ c κ : ℝ} {color : V → I} {x y : V}
open Lovasz.Nine Lovasz.Nine.Interface

open Lovasz.Simplified Lovasz.Six


open Lovasz.Ten.Shortcuts
variable {ρ : ℝ}

/-- The packing, paths and actual augmented graph all use the same host. -/
def Selected (Γ J H : SimpleGraph V) (T S : Finset V) (d a : ℕ) : Prop :=
  ∃ B : SimpleGraph V, B ≤ J ∧ B ≤ H ∧
    ∃ (W : Packing (CycleSite Γ B d a) S)
      (O : Options H (fun i : ↥T => i.val) W.remaining W.positions (twoSteps W.traces))
      (f : O.Pick), (∀ v, ((O.augmented Γ f).neighborSet v).ncard ≤ d+1) ∧
        ∀ i : ↥W.parts, (d:ℝ)^(2/5:ℝ) < i.val.card →
          ∀ x ∈ i.val, ∀ y ∈ i.val, ∀ m,
            Hops (O.augmented Γ f).Adj x y m → Close Γ x y (sizeD d*m^2)

theorem Alternatives.select_paths {H : SimpleGraph V}
    (h : Alternatives Γ J H T S d a) (sub : H ≤ Γ) (room : RoomForShortcuts d)
    (big : 1 ≤ d) (reg : Regular Γ d) : Selected Γ J H T S d a := by
  obtain ⟨B,bj,bh,_,W,⟨O⟩⟩ := h
  obtain ⟨f,deg,_,ret⟩ := choose_paths W.sites O sub room big reg
  exact ⟨B,bj,bh,W,O,f,deg,ret⟩

def Equipped (J : SimpleGraph V) (p : Plan R orig q (ambient d)) (j : Fin q)
    (s : Draw (Positions p.parts)) (a : ℕ) (c ρ : ℝ) : Prop :=
  ∀ S t, Band p j s S t → ∀ T v, Band p j s T v → Disjoint T S → v ≤ ρ*t →
    ∀ (I : Type) [Fintype I] (color : V → I), Division p j s S t c color →
      ∃ H : SimpleGraph V, H ≤ Γ ∧
        (∀ f, Binary f → edgeCost H (R.avg f) ≤
          (100+(Fintype.card I:ℝ))*scale d^1080*t*R.energy f) ∧
        Alternatives Γ J (within H color) T S d a ∧
        Selected Γ J (within H color) T S d a

/-- A single assignment supports all admissible choices of one boundary band,
one receiving band and the prescribed pieces. -/
theorem shortcut_graphs (cp : 0 < c) (cs : c ≤ 1) :
    ∃ (n : ℕ) (ρ : ℝ), 0 < n ∧ 0 < ρ ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (U : Type) [Fintype U] (G : SimpleGraph U), G.Connected →
        VertexTransitive G → Regular G d →
        ∃ (V : Type) (_ : Fintype V) (Γ J : SimpleGraph V) (orig : Γ →g G)
          (Z : Set U) (R : Weight V), Seven.Prepared G Γ J orig Z R d n ∧
          ∃ (p : Plan R orig (qCount (scale d)) (ambient d)) (j : Fin (qCount (scale d)))
            (s : Draw (Positions p.parts)) (W F : Weight V),
            Packets J d Z.ncard p j s W F ∧ Routing p j s Z.ncard ∧
            FrequentLinks J p j s Z.ncard ∧ Equipped J p j s Z.ncard c ρ := by
  obtain ⟨n,ρ,np,rp,all⟩ := packing_graphs cp cs
  refine ⟨n,ρ,np,rp,?_⟩
  filter_upwards [all,eventually_shortcuts,eventually_ge_atTop 1] with d h room big U fu G conn vt reg
  obtain ⟨V,fv,Γ,J,orig,Z,R,prep,p,j,s,W,F,pkg,routing,links,paths⟩ := h U G conn vt reg
  refine ⟨V,fv,Γ,J,orig,Z,R,prep,p,j,s,W,F,pkg,routing,links,?_⟩
  intro S t tgt T v src dis light I fi color pieces
  obtain ⟨H,sub,cost,alts⟩ := paths S t tgt T v src dis light I color pieces
  exact ⟨H,sub,cost,alts,alts.select_paths ((within_le H color).trans sub) room big prep.degrees⟩

end Trees

end Lovasz.Ten.Layers
end

end PartRelayEquipped

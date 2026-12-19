import Lax983985Proofs.Returns

/-! # Compressed walks and the matrix estimates -/

/- Lax983985Proofs.TenRotate -/
section PartTenRotate

/- # Breaking a closed return at any distinguished trial and rotating its moves -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Returns

open Action
variable {V I E T : Type} {A : T → Action V I E} {i : I}
  {x y z : V} {c d : List E} {s u : Finset I} {w : List T}

theorem Action.Realized.append {l r : List (Action V I E)}
    (p : Realized l x y c s) (q : Realized r y z d u) (dis : Disjoint s u) :
    Realized (l++r) x z (c++d) (s ∪ u) := by
  induction p with
  | nil => simpa
  | fixed ok none _ ih => exact .fixed ok none (ih q dis)
  | trial ok flag fresh _ ih =>
    rw [disjoint_insert_left] at dis
    rw [insert_union]
    exact .trial ok flag (by simp [fresh,dis.1]) (ih q dis.2)

/-- Realize an ordered list of move types with a given set of trials. -/
def Runs (A : T → Action V I E) (w : List T) (x y : V) (s : Finset I) :=
  ∃ c, Realized (w.map A) x y c s

theorem Runs.cut (h : Runs A w x y s) (hi : i ∈ s) :
    ∃ l r t v e, w = l ++ t::r ∧ (A t).valid v e ∧ (A t).trial v e = some i ∧
      ∃ a b, Runs A l x v a ∧ Runs A r ((A t).dest v e) y b ∧
        Disjoint a b ∧ a ∪ b = s.erase i := by
  induction w generalizing x s with
  | nil =>
    obtain ⟨_,h⟩ := h
    cases h
    simp at hi
  | cons t w ih =>
    obtain ⟨_,h⟩ := h
    cases h with
    | fixed ok none p =>
      obtain ⟨l,r,k,v,e,eq,good,some',a,b,⟨cl,left⟩,right,dis,union⟩ :=
        ih ⟨_,p⟩ hi
      exact ⟨t::l,r,k,v,e,by simp [eq],good,some',a,b,
        ⟨_,.fixed ok none left⟩,right,dis,union⟩
    | @trial _ _ _ _ z cs U j ok paid fresh p =>
      rcases mem_insert.mp hi with rfl|hin
      · exact ⟨[],w,t,x,z,rfl,ok,paid,∅,U,⟨[],.nil x⟩,⟨cs,p⟩,
          disjoint_empty_left _,by simp [fresh]⟩
      obtain ⟨l,r,k,v,e,eq,good,some',a,b,⟨cl,left⟩,right,dis,union⟩ :=
        ih ⟨_,p⟩ hin
      have ne : j ≠ i := by intro h; apply fresh; exact h.symm ▸ hin
      have missing : j ∉ a ∪ b := by rw [union]; simp [fresh]
      rw [mem_union,not_or] at missing
      refine ⟨t::l,r,k,v,e,by simp [eq],good,some',insert j a,b,
        ⟨_,.trial ok paid missing.1 left⟩,right,
        disjoint_insert_left.mpr ⟨missing.2,dis⟩,?_⟩
      rw [insert_union,union,erase_insert_of_ne ne]

theorem Runs.rotate (h : Runs A w x x s) (hi : i ∈ s) :
    ∃ l r t v e, w = l ++ t::r ∧ (A t).valid v e ∧ (A t).trial v e = some i ∧
      Runs A (r++l) ((A t).dest v e) v (s.erase i) := by
  obtain ⟨l,r,t,v,e,eq,ok,pay,a,b,⟨cl,left⟩,⟨cr,right⟩,dis,union⟩ := h.cut hi
  refine ⟨l,r,t,v,e,eq,ok,pay,cr++cl,?_⟩
  rw [List.map_append,← union,union_comm]
  exact right.append left dis.symm

end Lax983985Proofs.Ten.Returns
end

end PartTenRotate

/- Lax983985Proofs.TenKind -/
section PartTenKind

/- # Counting the four types of moves in a compressed return -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Returns

open Action Kernel
variable {V I E T : Type} {A : T → Action V I E}
  {i : I} {x y : V} {s : Finset I} {w : List T}

/-- T may refine each of these kinds by layer parity, orientation,
and whether the move is the first or second step of a chain. -/
inductive Kind
  | free | passage | close | trial
  deriving DecidableEq

variable {k : T → Kind}

def number (k : T → Kind) (w : List T) (j : Kind) := (w.map k).count j

def Typed (A : T → Action V I E) (k : T → Kind) :=
  ∀ t x e, (A t).valid x e → ((A t).trial x e ≠ none ↔ k t = .trial)

theorem Runs.count_trials (h : Runs A w x y s) (type : Typed A k) :
    number k w .trial = s.card := by
  induction w generalizing x s with
  | nil =>
    obtain ⟨_,p⟩ := h
    cases p
    simp [number]
  | cons t w ih =>
    obtain ⟨_,p⟩ := h
    cases p with
    | fixed ok eq q =>
      have ne : k t ≠ .trial := fun e => (type t _ _ ok).mpr e eq
      have a := ih ⟨_,q⟩
      simpa [number,List.count_cons,ne] using a
    | trial ok eq fresh q =>
      have paid := (type t _ _ ok).mp (by rw [eq]; simp)
      have a := ih ⟨_,q⟩
      simp [number,paid,card_insert_of_notMem fresh] at a ⊢
      exact a

lemma number_rotated (k : T → Kind) (l r : List T) (t : T)
    (paid : k t = .trial) {j : Kind} (ne : j ≠ .trial) :
    number k (r++l) j = number k (l++t::r) j := by
  simp [number,List.count_append,paid,Ne.symm ne,add_comm]

variable [Fintype V] [Fintype E]
  {p : I → ℝ} {pn : ∀ i, 0 ≤ p i} {D e ρ C J : ℝ}

def Prices (p : I → ℝ) (pn : ∀ i, 0 ≤ p i) (D e ρ C J : ℝ)
    (A : T → Action V I E) (k : T → Kind) :=
  ∀ t, let K := (A t).matrix p pn
       match k t with
       | .free => K.Mass C
       | .passage => K.Mass (C*D^2)
       | .close => K.Mass J
       | .trial => Trial K D e ρ

theorem Prices.record (h : Prices p pn D e ρ C J A k) (w : List T) :
    Record D e ρ C J ((w.map A).map (matrix p pn)) (number k w .trial)
      (number k w .free + number k w .passage) (number k w .passage) (number k w .close) := by
  induction w with
  | nil => exact Record.nil
  | cons t w ih =>
    have z := h t
    cases ht : k t <;> simp only [ht] at z
    · simpa [number,List.count_cons,ht,Nat.add_right_comm] using Record.fixed z ih
    · simpa [number,List.count_cons,ht,Nat.add_assoc] using Record.slot z ih
    · simpa [number,List.count_cons,ht] using Record.close z ih
    · simpa [number,List.count_cons,ht] using Record.trial z ih

end Lax983985Proofs.Ten.Returns
end

end PartTenKind

/- Lax983985Proofs.TenCircuit -/
section PartTenCircuit

/- # Opening an actual return at a trial gives a certified product in either regime -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Returns

open Action Kernel
variable {V I E T : Type} {A : T → Action V I E}
  {i : I} {x y : V} {s : Finset I} {w : List T}

variable [Fintype V] [Fintype E] {p : I → ℝ} {pn : ∀ i, 0 ≤ p i} {D : ℝ}
  {m n r f : ℕ}

/-- Every letter designates a fixed matrix. A trial has its prescribed
oriented endpoints, up to the two allowed directions of traversal. -/
structure Moves (V I E T : Type) where
  step : T → Action V I E
  kind : T → Kind
  typed : Typed step kind
  ends : I → Bool → V × V
  edge : ∀ t x e i, (step t).valid x e → (step t).trial x e = some i →
    ∃ b, ends i b = ((step t).dest x e,x)

namespace Moves
variable (M : Moves V I E T)

def Budget (p : I → ℝ) (pn : ∀ i, 0 ≤ p i) (D : ℝ) (m r f : ℕ) (w : List T) :=
  2 ≤ f ∧ number M.kind w .free + number M.kind w .passage ≤ m*(r+f) ∧
  number M.kind w .passage ≤ r ∧ number M.kind w .close = 1 ∧
  ∃ d C ρ : ℝ, 0 < d ∧ 4 ≤ D ∧ 1 ≤ C ∧ 4*C^m ≤ D ∧
    Prices p pn D (d^(-49/100:ℝ)) ρ C (jump d r) M.step M.kind ∧
    ((ρ = D^2 ∧ 14*((r:ℝ)+f)*log D ≤ (9/100)*log d) ∨
    (ρ = D^(-32:ℝ) ∧ r ≤ f+1 ∧ 113*log D ≤ (2/25)*log d))

def Circuit (p : I → ℝ) (pn : ∀ i, 0 ≤ p i) (D : ℝ) (m r : ℕ) (s : Finset I) :=
  ∃ w x, Runs M.step w x x s ∧ M.Budget p pn D m r s.card w

variable {M}

theorem Budget.rotate {t : T} {l u : List T}
    (h : M.Budget p pn D m r f (l++t::u)) (paid : M.kind t = .trial) :
    M.Budget p pn D m r f (u++l) := by
  unfold Budget
  rw [number_rotated _ l u t paid (by decide : Kind.free ≠ Kind.trial),
      number_rotated _ l u t paid (by decide : Kind.passage ≠ Kind.trial),
      number_rotated _ l u t paid (by decide : Kind.close ≠ Kind.trial)]
  exact h

theorem Budget.certified (h : M.Budget p pn D m r f w)
    (num : number M.kind w .trial = f-1) :
    Certified D (r+f) ((w.map M.step).map (matrix p pn)) := by
  obtain ⟨two,steps,slots,last,d,C,ρ,dp,big,cn,large,prices,mode⟩ := h
  have record := prices.record w
  rw [last,num] at record
  rcases mode with ⟨rfl,short⟩|⟨rfl,many,short⟩
  · exact .one dp big cn large two steps slots short record
  · exact .all dp big cn large two steps slots many short record

lemma total (k : T → Kind) (w : List T) :
    w.length = number k w .free + number k w .passage +
      number k w .close + number k w .trial := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    cases eq : k t <;> simp [number,eq] at ih ⊢ <;> omega

theorem Circuit.open_at (h : M.Circuit p pn D m r s) (hi : i ∈ s) :
    ∃ (b : Bool) (u : List T), u.length ≤ (m+1)*(r+s.card) ∧
      Certified D (r+s.card) ((u.map M.step).map (matrix p pn)) ∧
      Runs M.step u (M.ends i b).1 (M.ends i b).2 (s.erase i) := by
  obtain ⟨w,x,run,budget⟩ := h
  obtain ⟨l,u,t,y,e,rfl,ok,used,path⟩ := run.rotate hi
  obtain ⟨b,eq⟩ := M.edge t y e i ok used
  have paid : M.kind t = .trial := (M.typed t y e ok).mp (by rw [used]; simp)
  have reduced := budget.rotate paid
  have num := path.count_trials M.typed
  rw [card_erase_of_mem hi] at num
  refine ⟨b,u++l,?_,reduced.certified num,by rw [eq]; exact path⟩
  obtain ⟨two,steps,_,close,_⟩ := reduced
  rw [total M.kind,Nat.add_mul,one_mul]
  omega

end Moves

end Lax983985Proofs.Ten.Returns
end

end PartTenCircuit

/- Lax983985Proofs.VistaPiece -/
section PartVistaPiece

/- # Concatenating realized portions of a walk -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Ten.Returns
namespace Traces
variable {V I E T : Type} {M : Moves V I E T} {x y z : V}
  {s t : Finset I} {b p c B P C : ℕ}

/-- The three bounds count free moves plus insertion passages,
insertion passages alone, and closing moves. -/
def Piece (M : Moves V I E T) (x y : V) (s : Finset I) (b p c : ℕ) :=
  ∃ w, Runs M.step w x y s ∧ number M.kind w .free + number M.kind w .passage ≤ b ∧
    number M.kind w .passage ≤ p ∧ number M.kind w .close = c

lemma Piece.join (a : Piece M x y s b p c) (d : Piece M y z t B P C)
    (sep : Disjoint s t) : Piece M x z (s ∪ t) (b+B) (p+P) (c+C) := by
  obtain ⟨l,⟨h,u⟩,f,g,k⟩ := a
  obtain ⟨r,⟨m,v⟩,e,j,w⟩ := d
  have q := u.append v sep
  rw [← List.map_append] at q
  refine ⟨l++r,⟨h++m,q⟩,?_⟩
  simp only [number,List.map_append,List.count_append] at *
  omega

lemma Piece.raise (a : Piece M x y s b p c) (l : b ≤ B) (r : p ≤ P) :
    Piece M x y s B P c := by
  obtain ⟨w,run,u,v,h⟩ := a
  exact ⟨w,run,u.trans l,v.trans r,h⟩

end Traces

end Lax983985Proofs.Ten.Layers
end

end PartVistaPiece

/- Lax983985Proofs.TenRelation -/
section PartTenRelation

/- # Adjacency steps and fixed stretches of matchings -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Returns

open Action Kernel
variable {V I : Type} [Fintype V] {R S : V → V → Prop} {b c D d : ℝ} {p : I → ℝ}
  {pn : ∀ i, 0 ≤ p i}

/-- A step with a unique move code for each possible destination. -/
def edgeStep (R : V → V → Prop) (mark : V → V → Option I) : Action V I V :=
  ⟨R,fun _ y => y,mark⟩

def plain (I : Type) (R : V → V → Prop) : Action V I V := edgeStep R (fun _ _ => none)

def adj (R : V → V → Prop) : Kernel V where
  w x y := if R x y then 1 else 0
  nn x y := by split <;> simp

lemma matrix_entry (p : I → ℝ) (pn : ∀ i, 0 ≤ p i) (R : V → V → Prop)
    (mark : V → V → Option I) (x y : V) :
    ((edgeStep R mark).matrix p pn).w x y = (edgeStep R mark).wt p x y := by
  simp only [matrix]
  rw [sum_eq_single y]
  · exact if_pos rfl
  · exact fun z _ hz => if_neg hz
  · exact fun h => (h (mem_univ _)).elim

lemma matrix_plain (p : I → ℝ) (pn : ∀ i, 0 ≤ p i) (R : V → V → Prop) :
    (plain I R).matrix p pn = adj R := by
  have ext : ∀ K L : Kernel V, K.w = L.w → K = L := by
    rintro ⟨w,_⟩ ⟨y,_⟩ h
    cases h
    rfl
  apply ext
  funext x y
  rw [plain,matrix_entry]
  by_cases h : R x y <;> simp [wt,edgeStep,adj,h]

lemma Kernel.Mass.of_le {L K : Kernel V} (m : K.Mass b) (le : ∀ x y, L.w x y ≤ K.w x y)
    (up : b ≤ c) : L.Mass c := by
  exact ⟨fun x => (sum_le_sum fun y _ => le x y).trans ((m.1 x).trans up),
    fun y => (sum_le_sum fun x _ => le x y).trans ((m.2 y).trans up)⟩

lemma adj_mass (row : ∀ x, ((univ.filter (R x)).card:ℝ) ≤ b)
    (col : ∀ y, ((univ.filter fun x => R x y).card:ℝ) ≤ b) : (adj R).Mass b := by
  constructor
  · intro x
    simpa [adj] using row x
  · intro y
    simpa [adj] using col y

/-- Compress any previously fixed stretch of a matching into its
partial bijection. Only uniqueness in both directions is needed. -/
lemma partial_matching (out : ∀ x y z, R x y → R x z → y = z)
    (inn : ∀ x y z, R y x → R z x → y = z) : (adj R).Mass 1 := by
  refine adj_mass (fun x => ?_) (fun y => ?_)
  · exact_mod_cast (card_le_one (s := univ.filter (R x))).mpr
      (fun y hy z hz => out x y z (mem_filter.mp hy).2 (mem_filter.mp hz).2)
  · exact_mod_cast (card_le_one (s := univ.filter (fun x => R x y))).mpr
      (fun x hx z hz => inn y x z (mem_filter.mp hx).2 (mem_filter.mp hz).2)

end Lax983985Proofs.Ten.Returns
end

end PartTenRelation

/- Lax983985Proofs.ModelTemplate -/
section PartModelTemplate

/- # Fixed stretches act as a partial permutation -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns
namespace Stretches
open Traces
variable {V I E T : Type} {G H Γ : SimpleGraph V} {A B : Finset V}
  {M : Moves V I E T} {x y z : V} {U : Finset I} {edge : I → Sym2 V}

/-- Exposed ends of a fixed stretch have at most one incident fixed edge. -/
def End (H : SimpleGraph V) (x : V) := (H.neighborSet x).ncard ≤ 1

def Stretch (H : SimpleGraph V) (x y : V) :=
  End H x ∧ End H y ∧ x ≠ y ∧ H.Reachable x y

lemma flip (h : Stretch H x y) : Stretch H y x :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩

class UseStretches : Prop where
  apply : ∀ {V : Type} {G H Γ : SimpleGraph V} {A B : Finset V} {x y z : V}
    [Fintype V], Mesh.Profile Γ G A B → H ≤ G →
    Stretch H x y → Stretch H x z → y = z

lemma unique [Fintype V] (pr : Mesh.Profile Γ G A B) (sub : H ≤ G)
    (a : Stretch H x y) (b : Stretch H x z) : y = z := by
  have h := pr.reduced sub
  have l := Mesh.Profile.is_leaf a.1 a.2.2.1 a.2.2.2
  have r := Mesh.Profile.is_leaf a.2.1 a.2.2.1.symm a.2.2.2.symm
  have s := Mesh.Profile.is_leaf b.2.1 b.2.2.1.symm b.2.2.2.symm
  exact h.unique_other l s b.2.2.1 b.2.2.2 a.2.2.2 r a.2.2.1

variable [Ten.Layers.Stretches.UseStretches] in
theorem partial_permutation [Fintype V] (pr : Mesh.Profile Γ G A B) (sub : H ≤ G) :
    (adj (Stretch H)).Mass 1 :=
  partial_matching (fun _ _ _ => UseStretches.apply pr sub)
    (fun _ _ _ a b => UseStretches.apply pr sub (flip a) (flip b))

/-- Both directions of each paid step are allowed. A fixed part with
coincident endpoints is empty and does not consume a move. -/
structure Template (H : SimpleGraph V) (M : Moves V I E T) (edge : I → Sym2 V)
    (U : Finset I) : Prop where
  fixed : ∀ x y, Stretch H x y → Piece M x y ∅ 1 0 0
  paid : ∀ i ∈ U, ∀ x y, s(x,y) = edge i →
    End H x ∧ End H y ∧ Piece M x y {i} 0 0 0
  one : Set.InjOn edge U

lemma Template.bridge (D : Template H M edge U)
    (l : End H x) (r : End H y) (p : H.Reachable x y) : Piece M x y ∅ 1 0 0 := by
  by_cases e : x = y
  · subst y
    exact ⟨[],⟨[],.nil x⟩,by simp [number]⟩
  exact D.fixed x y ⟨l,r,e,p⟩

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelTemplate

/- Lax983985Proofs.TenLottery -/
section PartTenLottery

/- # Row, column and entry estimates for a trial matrix with probabilities D times T -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Returns

open Action Kernel
variable {V I : Type} [Fintype V] {R S : V → V → Prop} {b c D d : ℝ} {p : I → ℝ}
  {pn : ∀ i, 0 ≤ p i}

def lottery (L : V → V → Option I) : Action V I V :=
  edgeStep (fun x y => L x y ≠ none) L

def entry (L : V → V → Option I) (w : I → ℝ) (x y : V) :=
  ((L x y).map w).getD 0

variable (L : V → V → Option I) (w : I → ℝ)
  (pn : ∀ i, 0 ≤ D*w i)

lemma trial_entry (x y : V) :
    ((lottery L).matrix (fun i => D*w i) pn).w x y = 2*D*entry L w x y := by
  rw [lottery,matrix_entry]
  cases h : L x y <;> simp [entry,wt,edgeStep,h,mul_assoc]

lemma trial_mass (big : 2 ≤ D)
    (rows : ∀ x, ∑ y, entry L w x y ≤ 1) (cols : ∀ y, ∑ x, entry L w x y ≤ 1) :
    ((lottery L).matrix (fun i => D*w i) pn).Mass (D^2) := by
  have d0 : 0 ≤ D := by linarith
  have le : 2*D*1 ≤ D^2 := by nlinarith
  constructor
  · intro x
    simp only [trial_entry,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (rows x) (by positivity)).trans le
  · intro y
    simp only [trial_entry,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (cols y) (by positivity)).trans le

lemma trial_cap {t : ℝ} (dp : 0 < d) (Dn : 0 ≤ D)
    (small : 8*D/t ≤ d^(1/100:ℝ))
    (cap : ∀ x y, entry L w x y ≤ 4*d^(-1/2:ℝ)/t) :
    ((lottery L).matrix (fun i => D*w i) pn).Pointwise (d^(-49/100:ℝ)) := by
  intro x y
  rw [trial_entry]
  calc
    _ ≤ 2*D*(4*d^(-1/2:ℝ)/t) :=
      mul_le_mul_of_nonneg_left (cap x y) (by positivity)
    _ = 8*D/t*d^(-1/2:ℝ) := by ring
    _ ≤ d^(1/100:ℝ)*d^(-1/2:ℝ) := mul_le_mul_of_nonneg_right small (by positivity)
    _ = _ := by rw [← Real.rpow_add dp]; norm_num

end Lax983985Proofs.Ten.Returns
end

end PartTenLottery

/- Lax983985Proofs.ModelBoard -/
section PartModelBoard

/- # Locating a trial from an ordered pair of vertices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns
namespace Stretches
open Traces
variable {V I : Type} {H : SimpleGraph V} {x y : V} {U : Finset I}

structure Board (V I : Type) where
  src : I → V
  dst : I → V
  phase : I → Bool
  one : Function.Injective (fun i => s(src i,dst i))

namespace Board
variable (B : Board V I) (S : Finset V) (b : Bool) {i : I}

def hit (x y : V) (i : I) : Prop :=
  B.phase i = b ∧ B.src i = x ∧ B.dst i = y ∧ x ∈ S ∧ y ∈ S

def lookup (x y : V) : Option I :=
  if h : ∃ i, B.hit S b x y i then some h.choose else none

lemma lookup_eq : B.lookup S b x y = some i ↔ B.hit S b x y i := by
  unfold lookup
  split
  next h =>
    rw [Option.some.injEq]
    refine ⟨fun e => e ▸ h.choose_spec,fun hi => B.one ?_⟩
    have hh := h.choose_spec
    change s(B.src h.choose,B.dst h.choose) = s(B.src i,B.dst i)
    rw [hh.2.1,hh.2.2.1,hi.2.1,hi.2.2.1]
  next h => exact iff_of_false (by simp) (fun hi => h ⟨i,hi⟩)

def direct (rev : Bool) (x y : V) : Option I :=
  if rev then B.lookup S b y x else B.lookup S b x y

def ends (i : I) (rev : Bool) : V × V :=
  if rev then (B.src i,B.dst i) else (B.dst i,B.src i)

lemma oriented {rev : Bool} (h : B.direct S b rev x y = some i) :
    B.ends i rev = (y,x) := by
  cases rev
  · have r := (B.lookup_eq S b).mp h
    exact Prod.ext r.2.2.1 r.2.1
  have r := (B.lookup_eq S b).mp h
  exact Prod.ext r.2.1 r.2.2.1

end Board

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelBoard

/- Lax983985Proofs.ModelMoves -/
section PartModelMoves

/- # A five-letter dictionary for ordinary links -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns
namespace Stretches
open Traces
variable {V I : Type} {H : SimpleGraph V} {x y : V} {U : Finset I}
namespace Board
variable (B : Board V I) (S : Finset V) (b : Bool) {i : I}

abbrev Code := Option (Bool × Bool)

def dictionary (H : SimpleGraph V) : Moves V I V Code where
  step t := t.elim (Returns.plain I (Stretch H)) (fun c => lottery (B.direct S c.1 c.2))
  kind t := t.elim .free (fun _ => .trial)
  typed := by
    rintro (_|t) u v ok
    · simp [Returns.plain,edgeStep]
    exact ⟨fun _ => rfl,fun _ => ok⟩
  ends := B.ends
  edge := by
    rintro (_|⟨b,rev⟩) u v j _ eq
    · contradiction
    exact ⟨rev,B.oriented S b (rev := rev) eq⟩

lemma fixed (h : Stretch H x y) : Piece (B.dictionary S H) x y ∅ 1 0 0 := by
  refine ⟨[none],⟨[y],.fixed ?_ rfl (.nil y)⟩,?_⟩
  · exact h
  simp [number,dictionary]

lemma step (H : SimpleGraph V) (rev : Bool) (h : B.direct S b rev x y = some i) :
    Piece (B.dictionary S H) x y {i} 0 0 0 := by
  refine ⟨[some (b,rev)],⟨[y],?_⟩,?_⟩
  · refine .trial (i := i) (s := ∅) ?_ h (notMem_empty _) (.nil y)
    change B.direct S b rev x y ≠ none
    simp [h]
  simp [number,dictionary]

end Board

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelMoves

/- Lax983985Proofs.ModelRealization -/
section PartModelRealization

/- # Coverage of every required edge in the region -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns
namespace Stretches
open Traces
variable {V I : Type} {H : SimpleGraph V} {x y : V} {U : Finset I}
namespace Board
variable (B : Board V I) (S : Finset V) (b : Bool) {i : I}

lemma both (H : SimpleGraph V) (hx : B.src i ∈ S) (hy : B.dst i ∈ S)
    (h : s(x,y) = s(B.src i,B.dst i)) : Piece (B.dictionary S H) x y {i} 0 0 0 := by
  have eq := (B.lookup_eq S (B.phase i) (x := B.src i) (y := B.dst i) (i := i)).mpr
    ⟨rfl,rfl,rfl,hx,hy⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact B.step S (B.phase i) H false eq
  exact B.step S (B.phase i) H true eq

lemma realizes (H : SimpleGraph V) (endpoints : ∀ i ∈ U,
    End H (B.src i) ∧ End H (B.dst i)) (inside : ∀ i ∈ U, B.src i ∈ S ∧ B.dst i ∈ S) :
    Template H (B.dictionary S H) (fun i => s(B.src i,B.dst i)) U := by
  refine ⟨fun _ _ => B.fixed S,?_,B.one.injOn⟩
  intro j hj x y h
  have t := B.both S H (inside j hj).1 (inside j hj).2 h
  obtain ⟨l,r⟩ := endpoints j hj
  rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨l,r,t⟩
  exact ⟨r,l,t⟩

end Board

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelRealization

/- Lax983985Proofs.VistaDistance -/
section PartVistaDistance

/- # Bounding distances by visits to the middle layers -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}
open Lax983985Proofs.Ten.Shortcuts
variable {z : V} {m n : ℕ}

lemma hop (a : G.Adj x y) : Close G x y 1 := ⟨.cons a .nil,by simp⟩
lemma self (x : V) : Close G x x n := ⟨.nil,by simp⟩

lemma connect (a : Close G x y n) (b : Close G y z m) : Close G x z (n+m) := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  exact ⟨l.append r,by rw [Walk.length_append]; omega⟩

/-- Only visits to W are counted. An arbitrarily long part of the
walk in H is charged two steps, using its two exposed endpoints. -/
lemma skip_walk (W : Finset V) (E : V → Prop)
    (cut : ∀ x y, E x → E y → H.Reachable x y → Close G x y 2)
    (away : ∀ x y, H.Adj x y → x ∉ W)
    (cross : ∀ x y, K.Adj x y → E x ∧ E y ∧ G.Adj x y ∧ (x ∈ W ∨ y ∈ W))
    (p : (H ⊔ K).Walk z y) (ey : E y) (ex : E x) (link : H.Reachable x z) :
    Close G x y (2 + 6*(p.support.filter (· ∈ W)).length + if z ∈ W then 0 else 3) := by
  induction p generalizing x with
  | nil => exact (cut _ _ ex ey link).mono (by omega)
  | @cons z u v a p ih =>
    rw [Walk.support_cons,List.filter_cons]
    rcases a with h|h
    · have r := ih ey ex (link.trans h.reachable)
      exact r.mono (by simp only [away _ _ h,decide_false,Bool.false_eq_true,↓reduceIte]; split <;> omega)
    obtain ⟨ez,eu,e,t⟩ := cross _ _ h
    have r := connect (connect (cut _ _ ex ez link) (hop e)) (ih ey eu .rfl)
    exact r.mono (by
      by_cases a : z ∈ W
      · simp only [a,decide_true,↓reduceIte,List.length_cons]; split <;> omega
      simp only [a,t.resolve_left a,decide_false,Bool.false_eq_true,↓reduceIte]; omega)

lemma skip_path (W : Finset V) (E : V → Prop)
    (cut : ∀ x y, E x → E y → H.Reachable x y → Close G x y 2)
    (away : ∀ x y, H.Adj x y → x ∉ W)
    (cross : ∀ x y, K.Adj x y → E x ∧ E y ∧ G.Adj x y ∧ (x ∈ W ∨ y ∈ W))
    (r : (H ⊔ K).Reachable x y) (ey : E y) (ex : E x)
    (B : Finset V) (mem : ∀ v ∈ W, (H ⊔ K).Reachable x v → v ∈ B) :
    Close G x y (5+6*B.card) := by
  obtain ⟨p⟩ := r
  let q := p.toPath
  have sub : (q.val.support.filter (· ∈ W)).toFinset ⊆ B := by
    intro v h
    obtain ⟨l,t⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    exact mem v (of_decide_eq_true t) ⟨q.val.takeUntil v l⟩
  have le := card_le_card sub
  rw [List.toFinset_card_of_nodup (q.property.support_nodup.filter _)] at le
  exact (skip_walk W E cut away cross q.val ey ex .rfl).mono (by split <;> omega)

end Mesh

end Lax983985Proofs.Ten.Layers
end

end PartVistaDistance

/- Lax983985Proofs.VistaPanelClose -/
section PartVistaPanelClose

/- # Two steps suffice from any outer port of an insertion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph
namespace Mesh
variable {V I : Type} [Fintype V] {H G K Γ : SimpleGraph V}
  {X Y U A B S T P Q Z : Finset V} {x y : V}
open Lax983985Proofs.Ten.Shortcuts
variable {m n : ℕ}

open Insertion
namespace Row
variable {J : SimpleGraph V} {a d : ℕ}
  (F : Trees.Frame Γ J T S d a) (z : F.Selection)
  (h : Fits G A B S (F.demand z))

include h in
lemma panel (m : x ∈ A ∪ B) :
    ∃ y ∈ (A ∪ B) ∪ F.ring.positions, x ≠ y ∧ G.Reachable x y ∧ Close G x y 2 := by
  obtain ⟨y,k⟩ := Set.ncard_eq_one.mp (h.outer _ m)
  have e : G.Adj x y := show y ∈ G.neighborSet x by rw [k]; simp
  have near (b : y ∈ A ∪ B ∪ F.ring.positions) :=
    show ∃ y ∈ (A ∪ B) ∪ F.ring.positions, x ≠ y ∧ G.Reachable x y ∧ Close G x y 2 from
      ⟨y,b,e.ne,e.reachable,(hop e).mono (by decide)⟩
  rcases h.edge e with t|t|t|t
  · exact near (mem_union_left _ (mem_union_right _ t.2))
  · exact near (mem_union_left _ (mem_union_left _ t.2))
  · exact near (mem_union_left _ t.2)
  by_cases pos : y ∈ F.ring.positions
  · exact near (mem_union_right _ pos)
  have cnt := h.amount y t.1
  have nn := Set.ncard_ne_zero_of_mem (show x ∈ G.neighborSet y from e.symm)
  have two : F.demand z y = 2 := by
    rw [cnt] at nn
    unfold Trees.Frame.demand at nn ⊢
    split
    · rename_i e
      rw [if_pos e] at nn
      exact (nn rfl).elim
    rfl
  obtain ⟨l,a,r,b,eq⟩ := h.through y t.1 two
  have step (w : V) (m : w ∈ A ∪ B) (d : x ≠ w) (f : G.Adj y w) :=
    show ∃ y ∈ (A ∪ B) ∪ F.ring.positions, x ≠ y ∧ G.Reachable x y ∧ Close G x y 2 from
      ⟨w,mem_union_left _ m,d,e.reachable.trans f.reachable,connect (hop e) (hop f)⟩
  by_cases t : x = r
  · subst x
    exact step l (mem_union_left _ a) (fun eq => disjoint_right.mp h.sep.st b (eq.symm ▸ a))
      (show l ∈ G.neighborSet y by rw [eq]; simp)
  exact step r (mem_union_right _ b) t (show r ∈ G.neighborSet y by rw [eq]; simp)

end Row

end Mesh

end Lax983985Proofs.Ten.Layers
end

end PartVistaPanelClose

/- Lax983985Proofs.TenPassages -/
section PartTenPassages

/- # Six possible turns and a quadratic bound for all allowed insertions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Returns

open Action Kernel
variable {V I : Type} [Fintype V] {R S : V → V → Prop} {b c D d : ℝ} {p : I → ℝ}
  {pn : ∀ i, 0 ≤ p i}

def atMostTwo (R : V → V → Prop) (x y : V) := R x y ∨ ∃ u, R x u ∧ R u y

lemma binary_step (h : ∀ x y, S x y → atMostTwo R x y) (x y : V) :
    (adj S).w x y ≤ (adj R).w x y + ((adj R).comp (adj R)).w x y := by
  by_cases e : S x y
  · rw [show (adj S).w x y = 1 from if_pos e]
    rcases h _ _ e with edge|⟨z,xz,zy⟩
    · rw [show (adj R).w x y = 1 from if_pos edge]
      exact le_add_of_nonneg_right (((adj R).comp (adj R)).nn x y)
    refine le_add_of_nonneg_of_le ((adj R).nn _ _) ?_
    have one : 1 = (adj R).w x z * (adj R).w z y := by simp [adj,xz,zy]
    exact one.trans_le (single_le_sum (s := univ)
      (f := fun w => (adj R).w x w * (adj R).w w y)
      (fun w _ => mul_nonneg ((adj R).nn _ _) ((adj R).nn _ _)) (mem_univ z))
  rw [show (adj S).w x y = 0 from if_neg e]
  exact add_nonneg ((adj R).nn x y) (((adj R).comp (adj R)).nn x y)

lemma two_step (h : ∀ x y, S x y → atMostTwo R x y)
    (mass : (adj R).Mass b) (bn : 0 ≤ b) : (adj S).Mass (b+b*b) := by
  have bound := mass.comp mass bn bn
  constructor
  · intro x
    refine (sum_le_sum fun y _ => binary_step h x y).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (mass.1 x) (bound.1 x)
  · intro y
    refine (sum_le_sum fun x _ => binary_step h x y).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (mass.2 y) (bound.2 y)

theorem passage (h : ∀ x y, S x y → atMostTwo R x y)
    (mass : (adj R).Mass (c*D)) (cn : 0 ≤ c) (big : 1 ≤ D) :
    (adj S).Mass ((c+c*c)*D^2) := by
  have dp : 0 < D := by linarith
  refine (two_step h mass (by positivity)).of_le (fun _ _ => le_rfl) ?_
  nlinarith only [mul_le_mul_of_nonneg_left big (show 0 ≤ c*D by positivity)]

open Lax983985Proofs.Ten.Phase
variable {C : Type}

def turnStep (Q : Phase.System V C) (x y : V) := ∃ b, Q.turn b x = y

theorem turn (Q : Phase.System V C) : (adj Q.Near).Mass 6 := by
  let P (x : V) := (univ : Finset Bool).image (fun b => Q.turn b x)
  have few (x : V) : ((P x).card:ℝ) ≤ 2 := by
    have le : (P x).card ≤ 2 := card_image_le.trans (by simp)
    exact_mod_cast le
  have bound : (adj (turnStep Q)).Mass 2 := by
    apply adj_mass
    · intro x
      apply le_trans _ (few x)
      exact Nat.cast_le.mpr (card_le_card (fun y hy => by
        obtain ⟨b,e⟩ := (mem_filter.mp hy).2
        exact mem_image.mpr ⟨b,mem_univ _,e⟩))
    · intro x
      apply le_trans _ (few x)
      exact Nat.cast_le.mpr (card_le_card (fun y hy => by
        obtain ⟨b,e⟩ := (mem_filter.mp hy).2
        exact mem_image.mpr ⟨b,mem_univ _,by rw [← e,Q.undo _ _]⟩))
  have sub : ∀ x y, Q.Near x y → atMostTwo (turnStep Q) x y := by
    intro x y h
    rcases h.2 with one|⟨a,b,e⟩
    · exact Or.inl one
    · exact Or.inr ⟨Q.turn a x,⟨a,rfl⟩,⟨b,e⟩⟩
  convert two_step sub bound (by norm_num) using 1
  norm_num

end Lax983985Proofs.Ten.Returns
end

end PartTenPassages

/- Lax983985Proofs.VistaLiftMass -/
section PartVistaLiftMass

/- # Row and column sums are preserved by embedding the positions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers


namespace Traces
open Lax983985Proofs.Ten.Returns
variable {V X : Type} [Fintype V] [Fintype X] (f : X → V) (S : X → X → Prop)
  {b : ℝ}

def liftRel (x y : V) := ∃ a c, f a = x ∧ f c = y ∧ S a c

lemma lift_row (inj : Function.Injective f)
    (row : ∀ a, ∑ c, (adj S).w a c ≤ b) (nn : 0 ≤ b) (x : V) :
    ((univ.filter (liftRel f S x)).card:ℝ) ≤ b := by
  by_cases t : ∃ a, f a = x
  · obtain ⟨a,rfl⟩ := t
    have sub : univ.filter (liftRel f S (f a)) ⊆ (univ.filter (S a)).image f := by
      intro y hy
      obtain ⟨k,c,eq,rfl,e⟩ := (mem_filter.mp hy).2
      exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,inj eq ▸ e⟩,rfl⟩
    exact (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)).trans
      (by simpa [adj] using row a)
  have zero : univ.filter (liftRel f S x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y h
    obtain ⟨a,_,m,_⟩ := (mem_filter.mp h).2
    exact t ⟨a,m⟩
  rwa [zero,card_empty,Nat.cast_zero]

lemma lift_mass (inj : Function.Injective f) (mass : (adj S).Mass b) (nn : 0 ≤ b) :
    (adj (liftRel f S)).Mass b := by
  refine adj_mass (lift_row f S inj mass.1 nn) ?_
  intro y
  have h := lift_row f (fun u v => S v u) inj mass.2 nn y
  have eq : (fun x => liftRel f S x y) = liftRel f (fun u v => S v u) y := by
    funext x
    apply propext
    constructor
    · rintro ⟨a,c,l,r,e⟩
      exact ⟨c,a,r,l,e⟩
    rintro ⟨a,c,l,r,e⟩
    exact ⟨c,a,r,l,e⟩
  have same : univ.filter (fun x => liftRel f S x y) =
      univ.filter (liftRel f (fun u v => S v u) y) := by
    ext x
    exact (mem_filter.trans ((and_congr_right fun _ => iff_of_eq (congrFun eq x)).trans mem_filter.symm))
  rwa [same]

end Traces

end Lax983985Proofs.Ten.Layers
end

end PartVistaLiftMass

/- Lax983985Proofs.VistaActualSteps -/
section PartVistaActualSteps

/- # Turning on the selected cycles and closing inside the shortcut ball -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)

open Trees

def turning : V → V → Prop := Traces.liftRel Subtype.val P.guide.Near
def enlarged : SimpleGraph V := Frame.augmented P.fixed.row L.rows P.fixed.picks
def closure (x : V) (r : ℕ) : V → V → Prop :=
  (Frame.allSites P.fixed.row L.rows).meets P.enlarged x (lengthBudget d r)

lemma turning_mass : (adj P.turning).Mass 6 :=
  Traces.lift_mass _ _ Subtype.val_injective (Returns.turn P.guide) (by norm_num)

lemma closure_mass (x : V) {r : ℕ} (rp : 1 ≤ r)
    (dp : 1 ≤ d) (room : ClosingRoom d) :
    (adj (P.closure x r)).Mass (Returns.jump d r) :=
  ((Frame.allSites P.fixed.row L.rows).closing_at_budget P.fixed.balls dp room x rp).2

def InBall (o : V) (r : ℕ) (x : ↥P.positions) :=
  Lax983985Proofs.Ten.Shortcuts.Close P.enlarged x.val o (lengthBudget d r)

lemma closure_step {o : V} {r : ℕ} {x y : ↥P.positions}
    (same : P.guide.label x = P.guide.label y)
    (l : P.InBall o r x) (b : P.InBall o r y) : P.closure o r y.val x.val := by
  have eq : P.label x = P.label y := P.number.injective same
  exact ⟨b,l,P.label y,P.labeled y,show x.val ∈ (P.label y).2.val by rw [← eq]; exact P.labeled x⟩

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaActualSteps

/- Lax983985Proofs.VistaRim -/
section PartVistaRim

/- # Each row pairs its exposed ends within two shortcut steps -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)

def rim := P.positions ∪ L.seam p s

lemma shortcut (i : Row d) (u : ↥(L.ends p s i)) :
    P.enlarged.Adj u.val (P.destination i u).val := by
  exact (Trees.Frame.augmented_iff P.fixed.row L.rows P.fixed.picks).mpr
    (Or.inr ⟨i,u,Or.inl ⟨rfl,rfl⟩⟩)

lemma walk_in {G : SimpleGraph V} (sub : G ≤ P.enlarged)
    (h : Close G x y k) : Close P.enlarged x y k := by
  obtain ⟨p,l⟩ := h
  exact ⟨p.map (.ofLE sub),by simpa using l⟩

lemma rim_close (a : x ∈ L.seam p s) (b : y ∈ P.rim) (r : P.rowGraph.Reachable x y) :
    Close P.enlarged x y 2 := by
  by_cases e : x = y
  · subst y; exact Mesh.self _
  have endx : x ∈ P.rim := mem_union_right _ a
  obtain ⟨i,_,u⟩ := mem_biUnion.mp a
  rcases mem_union.mp u with t|t
  · let w : ↥(L.ends p s i) := ⟨x,t⟩
    have goal := (P.destination i w).property
    have ne : x ≠ (P.destination i w).val :=
      fun e => disjoint_left.mp P.positions_clear (e.symm ▸ goal) a
    have eq := P.row_profile.unique_other endx b e r (P.path_to i w) (mem_union_left _ goal) ne
    rw [← eq]
    exact (Mesh.hop (P.shortcut i w)).mono (by decide)
  obtain ⟨w,h,ne,walk,small⟩ := Mesh.Row.panel _ _ (P.row_fits i) t
  have hw : w ∈ P.rim := by
    rcases mem_union.mp h with l|l
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ l⟩)
    exact mem_union_left _ (P.position i l)
  have sub : P.rowInsert i ≤ P.rowGraph := fun _ _ g => ⟨i,Or.inr g⟩
  have eq := P.row_profile.unique_other endx b e r (walk.mono sub) hw ne
  rw [← eq]
  exact P.walk_in ((P.row_sub i).trans (show Γ ≤ P.enlarged from fun _ _ g => Or.inl g)) small

lemma rim_pair (a : x ∈ P.rim) (b : y ∈ P.rim) (r : P.rowGraph.Reachable x y) :
    Close P.enlarged x y 2 := by
  by_cases e : x = y
  · subst y; exact Mesh.self _
  rcases mem_union.mp a with m|m
  · obtain ⟨z,l,f⟩ := P.at_seam ⟨x,m⟩
    have ne : x ≠ z := fun h => disjoint_left.mp P.positions_clear (h ▸ m) l
    have eq := P.row_profile.unique_other a b e r f (mem_union_right _ l) ne
    exact (P.rim_close (eq ▸ l) a r.symm).flip
  exact P.rim_close m b r

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaRim

/- Lax983985Proofs.VistaMiddleCount -/
section PartVistaMiddleCount

/- # Counting the middle vertices on an ordinary link -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)

def visits (u : ↥P.positions) (c : Option (Row d)) :=
  (L.cell p s (middle c)).filter (C.bare.Reachable u.val)

variable {Z₀ : Finset V} (H : P.Filled Z₀)

include H in
lemma visits_two (u : ↥P.positions) (c : Option (Row d)) : (C.visits u c).card ≤ 2 := by
  have t (x : ↥(C.visits u c)) := mem_filter.mp x.property
  choose f h using fun x : ↥(C.visits u c) => C.middle_end H (t x).1 (t x).2
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (C.only_middle (t x).1 (t y).1 (eq ▸ h x) (h y))
  simpa using Fintype.card_le_of_injective f inj

def mids (L : Design D) (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts)) :=
  univ.biUnion fun c => L.cell p s (middle c)

lemma no_mids (a : x ∈ L.allRows p s) : x ∉ mids L p s := by
  intro h
  obtain ⟨c,_,m⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (L.off_rows c) a m

def exposedPoint (P : Pipeline J p s L a) (x : V) := x ∈ P.rim ∨ x ∈ mids L p s

lemma boundary_both (h : C.chains.Adj x y) : exposedPoint P x := by
  have m := C.chain_profile.inside h
  rw [L.components] at m
  rcases mem_union.mp m with b|b
  · exact Or.inl (mem_union_right _ (L.border_sub b))
  exact Or.inr b

lemma chain_visits (h : C.chains.Adj x y) :
    exposedPoint P x ∧ exposedPoint P y ∧ P.enlarged.Adj x y ∧
      (x ∈ mids L p s ∨ y ∈ mids L p s) := by
  refine ⟨C.boundary_both h,C.boundary_both h.symm,Or.inl (C.chain_profile.sub h),?_⟩
  have out {z} (m : exposedPoint P z) (off : z ∉ L.allRows p s) :=
    m.resolve_left (fun e => off (P.row_profile.roots e))
  exact (C.cross h).imp (out (C.boundary_both h)) (out (C.boundary_both h.symm))

end Choices

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaMiddleCount

/- Lax983985Proofs.VistaBareDistance -/
section PartVistaBareDistance

/- # Bounding the distance between exposed points by the number of rows -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)

lemma rim_of_point (h : exposedPoint P x) (r : P.rowGraph.Reachable x y) (ne : x ≠ y) :
    x ∈ P.rim := by
  apply h.resolve_right
  obtain ⟨w⟩ := r
  cases w with
  | nil => exact (ne rfl).elim
  | cons e _ => exact no_mids (P.row_profile.inside e)

lemma jump_row (x y : V) (h : exposedPoint P x) (g : exposedPoint P y)
    (r : P.rowGraph.Reachable x y) : Close P.enlarged x y 2 := by
  by_cases eq : x = y
  · subst x; exact Mesh.self _
  exact P.rim_pair (rim_of_point h r eq) (rim_of_point g r.symm (Ne.symm eq)) r

def reachBound (d : ℕ) := 5+6*((count d + 2)*2)

variable {Z₀ : Finset V} (H : P.Filled Z₀)

include H in
theorem travel (u : ↥P.positions) (h : exposedPoint P x)
    (r : C.bare.Reachable u.val x) :
    Close P.enlarged u.val x (reachBound d) := by
  let B := univ.biUnion (C.visits u)
  have cnt : B.card ≤ (count d + 2)*2 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun c _ => C.visits_two H u c)).trans ?_)
    simp [Row,add_assoc]
  have mem (v) (a : v ∈ mids L p s) (e : C.bare.Reachable u.val v) : v ∈ B := by
    obtain ⟨c,_,m⟩ := mem_biUnion.mp a
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨m,e⟩⟩
  have t := Mesh.skip_path (mids L p s) (exposedPoint P) (jump_row (P := P))
    (fun _ _ e => no_mids (P.row_profile.inside e)) (fun _ _ e => C.chain_visits e)
    r h (Or.inl (mem_union_left _ u.property)) B mem
  exact t.mono (by unfold reachBound; omega)

end Choices

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaBareDistance

/- Lax983985Proofs.VistaLinkDistance -/
section PartVistaLinkDistance

/- # Uniform distance bound for ordinary and variable links -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)

open Choices

lemma along (e : Γ.Adj x y) : Close P.enlarged x y 1 := Mesh.hop (Or.inl e)

lemma near_turn (u w : ↥P.positions) (h : P.guide.Near u w) :
    Close P.enlarged u.val w.val 2 := by
  rcases h.2 with ⟨b,rfl⟩|⟨b,c,rfl⟩
  · exact (P.along (P.turns.edge u b)).mono (by decide)
  exact Mesh.connect (P.along (P.turns.edge u b))
    (P.along (P.turns.edge (P.turns.turn b u) c))

lemma across_variable (u w : ↥(L.ends p s 0))
    (pass : CrossingPath P u.val w.val) :
    Close P.enlarged (P.destination 0 u).val (P.destination 0 w).val 4 := by
  have step : Close P.enlarged u.val w.val 2 := by
    have sub := P.flexible.station.sub
    rcases pass with e|⟨z,_,a,b⟩
    · exact (P.along (sub e)).mono (by decide)
    exact Mesh.connect (P.along (sub a)) (P.along (sub b))
  exact Mesh.connect (Mesh.connect (Mesh.hop (P.shortcut _ u).symm) step)
    (Mesh.hop (P.shortcut _ w))

lemma link_distance (e : P.Passage) :
    Close P.enlarged e.src.val (e.choices.mate e.filling e.src).val (reachBound d) := by
  by_cases ordinary : P.variableEnd e.src
  · obtain ⟨u,h⟩ := ordinary
    obtain ⟨w,_,eq,pass⟩ := e.choices.direct e.filling u
    rw [← h,eq]
    exact (P.across_variable u w pass).mono (by unfold reachBound; omega)
  exact e.choices.travel e.filling e.src (Or.inl (mem_union_left _ (Subtype.property _)))
    (e.choices.stable e.filling ordinary)

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaLinkDistance

/- Lax983985Proofs.VistaRouteDistance -/
section PartVistaRouteDistance

/- # Paying for every link and every turn in a return -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Ten.Returns
open Lax983985Proofs.Ten.Shortcuts SimpleGraph Mesh
namespace RangeProof
variable {t : ℕ} {I : Fin t → Type} {X C L V E T : Type} {S : Phase.System X C}
  {N : Returns.Network S L I} {x y : X} {l : List L} {z : Fin t}
  {v : X → V}
variable {G : SimpleGraph V} {k : ℕ} {e : L}

lemma segment (r : N.Route x l y)
    (walk : ∀ e, Close G (v (N.src e)) (v (N.dst e)) k)
    (turn : ∀ a b, S.Near a b → Close G (v a) (v b) 2) :
    Close G (v x) (v y) (l.length*(k+2)) ∧
      ∀ e ∈ l, Close G (v x) (v (N.src e)) (l.length*(k+2)) := by
  induction r with
  | one e =>
    refine ⟨(walk e).mono (by simp),?_⟩
    intro f h
    rw [List.mem_singleton.mp h]
    exact Mesh.self _
  | @more e u w l h _ ih =>
    have step := Mesh.connect (walk e) (turn _ _ h)
    have eq : (e::l).length*(k+2) = k+2+l.length*(k+2) := by
      rw [List.length_cons,Nat.succ_mul,add_comm]
    rw [eq]
    refine ⟨Mesh.connect step ih.1,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|g
    · exact Mesh.self _
    exact Mesh.connect step (ih.2 f g)

lemma endpoints (r : N.Route x l y)
    (walk : ∀ e, Close G (v (N.src e)) (v (N.dst e)) k)
    (turn : ∀ a b, S.Near a b → Close G (v a) (v b) 2)
    {o : V} (he : e ∈ l) (near : Close G (v (N.src e)) o k) :
    Close G (v x) o (l.length*(3*(k+2))) ∧ Close G (v y) o (l.length*(3*(k+2))) := by
  obtain ⟨h,b⟩ := segment r walk turn
  have a := Mesh.connect (b e he) near
  have le := Nat.mul_le_mul_right (k+2) (show 1 ≤ l.length from r.positive)
  rw [one_mul] at le
  rw [mul_left_comm]
  exact ⟨a.mono (by omega),(Mesh.connect h.flip a).mono (by omega)⟩

end RangeProof

end Lax983985Proofs.Ten.Layers
end

end PartVistaRouteDistance

/- Lax983985Proofs.VistaBallMembers -/
section PartVistaBallMembers

/- # All returns through a prescribed trial fit inside its shortcut ball -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)

open Choices

lemma length_room (big : 250 ≤ scale d) (r : ℕ) :
    r*(5*(reachBound d+2)) ≤ Trees.lengthBudget d r := by
  have n : 250 ≤ sizeD d := by unfold scale at big; exact_mod_cast big
  have two : 1 ≤ sizeD d := by omega
  have c : 1 ≤ count d := by unfold count; exact one_le_pow₀ two
  have s : 250 ≤ sizeD d ^ 50 := n.trans (le_self_pow₀ two (by decide))
  rw [Trees.lengthBudget, mul_comm r,show (1250:ℕ) = 1200+50 from rfl,pow_add]
  apply Nat.mul_le_mul_right
  rw [← count]
  exact le_trans (by unfold reachBound; omega) (Nat.mul_le_mul_left (count d) s)

lemma trial_close (e : P.Passage) (i : P.Test rank z)
    (hi : i ∈ (P.network rank).trials e z) :
    Close P.enlarged e.src.val (P.tail i.1.val i.2) (reachBound d) := by
  obtain ⟨_,on,r⟩ := (e.choices.reads rank z).mp hi
  have a := e.choices.actual (c := i.1.val) (i := i.2) on
  exact e.choices.travel e.filling e.src (e.choices.boundary_both ⟨_,a⟩) r

theorem in_ball (big : 250 ≤ scale d)
    {x y : ↥P.positions} {l : List P.Passage} (r : (P.network rank).Return n x l y)
    {i : P.Test rank z} (hi : i ∈ (P.network rank).used l z) :
    P.InBall (P.tail i.1.val i.2) l.length x ∧ P.InBall (P.tail i.1.val i.2) l.length y := by
  obtain ⟨e,he,a⟩ := (P.network rank).mem_used.mp hi
  obtain ⟨u,v⟩ := RangeProof.endpoints (v := Subtype.val) r.route P.link_distance
    P.near_turn he (P.trial_close rank z e i a)
  have t := (Nat.mul_le_mul_left l.length (Nat.mul_le_mul_right (reachBound d+2)
    (show 3 ≤ 5 by decide))).trans (length_room big l.length)
  exact ⟨u.mono t,v.mono t⟩

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaBallMembers

/- Lax983985Proofs.VistaTrialRegion -/
section PartVistaTrialRegion

/- # Both ends of every current trial lie in one ball -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)

open Choices

abbrev origin (i : P.Test rank z) := P.tail i.1.val i.2
abbrev targetOf (i : P.Test rank z) := P.head i.1.val i.2

def region (o : V) (r : ℕ) :=
  univ.filter fun x => Close P.enlarged x o (Trees.lengthBudget d r)

lemma both_close (e : P.Passage) (i : P.Test rank z)
    (hi : i ∈ (P.network rank).trials e z) :
    Close P.enlarged e.src.val (P.origin rank z i) (reachBound d) ∧
      Close P.enlarged e.src.val (P.targetOf rank z i) (reachBound d) := by
  refine ⟨P.trial_close rank z e i hi,?_⟩
  obtain ⟨_,on,r⟩ := (e.choices.reads rank z).mp hi
  have a := e.choices.actual (c := i.1.val) (i := i.2) on
  have step : e.choices.chains.Adj (P.origin rank z i) (P.targetOf rank z i) := ⟨_,a⟩
  exact e.choices.travel e.filling e.src (e.choices.boundary_both step.symm)
    (r.trans (step.reachable.mono le_sup_right))

lemma region_mem (large : 250 ≤ scale d)
    {x y : ↥P.positions} {l : List P.Passage} (r : (P.network rank).Return n x l y)
    {i : P.Test rank z} (hi : i ∈ (P.network rank).used l z)
    {e : P.Passage} (he : e ∈ l) {w : V} (a : Close P.enlarged e.src.val w (reachBound d)) :
    w ∈ P.region (P.origin rank z i) l.length := by
  obtain ⟨u,hu,h⟩ := (P.network rank).mem_used.mp hi
  have b := (RangeProof.segment (v := Subtype.val) r.route P.link_distance P.near_turn).2
  have t := Mesh.connect (Mesh.connect (b e he) a).flip
    (Mesh.connect (b u hu) (P.trial_close rank z u i h))
  have le := Nat.mul_le_mul_right (reachBound d+2)
    (show 1 ≤ l.length from r.route.positive)
  rw [one_mul] at le
  apply mem_filter.mpr
  refine ⟨mem_univ _,t.mono (le_trans ?_ (length_room large _))⟩
  rw [mul_left_comm l.length]
  omega

theorem trial_region (large : 250 ≤ scale d)
    {x y : ↥P.positions} {l : List P.Passage} (r : (P.network rank).Return n x l y)
    {i : P.Test rank z} (hi : i ∈ (P.network rank).used l z)
    {e : P.Passage} (he : e ∈ l) {j₁ : P.Test rank z}
    (hj : j₁ ∈ (P.network rank).trials e z) :
    P.origin rank z j₁ ∈ P.region (P.origin rank z i) l.length ∧
    P.targetOf rank z j₁ ∈ P.region (P.origin rank z i) l.length := by
  obtain ⟨a,b⟩ := P.both_close rank z e j₁ hj
  exact ⟨P.region_mem rank z large r hi he a,P.region_mem rank z large r hi he b⟩

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaTrialRegion

/- Lax983985Proofs.ModelTrialShape -/
section PartModelTrialShape

/- # Physical endpoints and the trial witnessing each chosen edge -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
open Insertion
namespace Chains
variable {V : Type} [Fintype V] {Γ H G : SimpleGraph V} {R : Weight V}
  {S T B : Finset V} {σ : V → ℝ} {f : ↥(arcs R S σ) → ℝ} {x y : V}
  {a d D Λ t k : ℝ}

namespace Proposal
variable {P : Proposal Γ R σ S T a d D Λ t}

def fromTo (S T : Finset V) (x y : V) :=
  (x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S)

lemma endpoints (P : Proposal Γ R σ S T a d D Λ t) (i : P.Trial) :
    fromTo S T (P.tail i) (P.head i) := by
  rcases i with i|i
  · exact mixed_edge (arc_data i).1.1 (arc_data i).1.2
      (P.opposite (Layer.arc_adj P.metric i))
  exact (mixed_edge (arc_data i).1.1 (arc_data i).1.2
    (P.opposite (Layer.arc_adj P.metric i))).symm

lemma touching (P : Proposal Γ R σ S T a d D Λ t) (i : P.Trial) :
    P.tail i ∈ S ∪ T ∧ P.head i ∈ S ∪ T := by
  rcases P.endpoints i with h|h
  · exact ⟨mem_union_left _ h.1,mem_union_right _ h.2⟩
  exact ⟨mem_union_right _ h.1,mem_union_left _ h.2⟩

lemma tail_head (P : Proposal Γ R σ S T a d D Λ t) (i : P.Trial) :
    σ (P.tail i) = 1 ∧ σ (P.head i) = -1 := by
  refine ⟨tail_pos i,?_⟩
  have e : Γ.Adj (P.tail i) (P.head i) := by
    rcases i with i|i <;> exact Layer.arc_adj P.metric i
  linarith only [P.opposite e,tail_pos i]

lemma trial_of_edge (C : P.Choice) (h : C.edges.Adj x y) :
    ∃ i, C.vote i ≠ 0 ∧ s(x,y) = s(P.tail i,P.head i) := by
  obtain ⟨i,on,left⟩ := C.uses h
  have e := C.selected_edge i on
  have one := C.across.exact_degree
  refine ⟨i,on,?_⟩
  rcases left with a|a
  · rw [a] at e ⊢
    have d := one x
    rw [if_pos (C.across.exact_degree.inside h)] at d
    obtain ⟨v,r⟩ := Set.ncard_eq_one.mp d
    have hy : y ∈ C.edges.neighborSet x := h
    have hz : P.head i ∈ C.edges.neighborSet x := e
    rw [r] at hy hz
    exact congrArg (fun w => s(x,w)) ((show y = v from hy).trans (show P.head i = v from hz).symm)
  rw [a] at e ⊢
  have d := one y
  rw [if_pos (C.across.exact_degree.inside h.symm)] at d
  obtain ⟨v,r⟩ := Set.ncard_eq_one.mp d
  have hx : x ∈ C.edges.neighborSet y := h.symm
  have hz : P.head i ∈ C.edges.neighborSet y := e
  rw [r] at hx hz
  rw [show x = P.head i from (show x = v from hx).trans (show P.head i = v from hz).symm,
    Sym2.eq_swap]

end Proposal
end Chains

end Lax983985Proofs.Ten.Layers
end

end PartModelTrialShape

/- Lax983985Proofs.ModelDistinct -/
section PartModelDistinct

/- # Physical edges distinguish all the trials of one stage -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)

def edgeOf (i : P.Test rank z) : Sym2 V := s(P.origin rank z i,P.targetOf rank z i)

lemma within_track (c : Option (Row d)) (i : P.PairTrial c) :
    P.tail c i ∈ L.track p s c ∧ P.head c i ∈ L.track p s c := by
  rcases i with i|i
  · obtain ⟨l,r⟩ := (P.first c).touching i
    exact ⟨union_subset_union subset_union_left (Subset.refl _) l,
      union_subset_union subset_union_left (Subset.refl _) r⟩
  obtain ⟨l,r⟩ := (P.last c).touching i
  rw [union_comm] at l r
  exact ⟨union_subset_union subset_union_right (Subset.refl _) l,
    union_subset_union subset_union_right (Subset.refl _) r⟩

lemma signs_at (i : P.Test rank z) :
    signs p.A (P.origin rank z i) = 1 ∧ signs p.A (P.targetOf rank z i) = -1 := by
  rcases i with ⟨c,i|i⟩
  · exact (P.first c.val).tail_head i
  exact (P.last c.val).tail_head i

lemma distinct_layers (c : Option (Row d)) (i : (P.first c).Trial)
    (b : (P.last c).Trial) (t : (P.first c).tail i = (P.last c).tail b)
    (h : (P.first c).head i = (P.last c).head b) : False := by
  have e := (P.first c).endpoints i
  rw [t,h] at e
  rcases e with e|e <;> rcases (P.last c).endpoints b with f|f
  · exact disjoint_left.mp (L.first_clear c) e.1 f.1
  · exact disjoint_left.mp (L.columns c) e.1 f.1
  · exact disjoint_left.mp (L.columns c) e.2 f.2
  exact disjoint_left.mp (L.first_clear c) e.2 f.2

lemma pair_one {c : Option (Row d)} {i b : P.PairTrial c}
    (t : P.tail c i = P.tail c b) (h : P.head c i = P.head c b) : i = b := by
  rcases i with i|i <;> rcases b with b|b
  · exact congrArg Sum.inl (Proposal.trial_inj (P := P.first c) t h)
  · exact (P.distinct_layers c i b t h).elim
  · exact (P.distinct_layers c b i t.symm h.symm).elim
  exact congrArg Sum.inr (Proposal.trial_inj (P := P.last c) t h)

lemma edge_one : Function.Injective (P.edgeOf rank z) := by
  intro i b eq
  have e := Sym2.eq_iff.mp eq
  rcases e with ⟨t,h⟩|⟨t,h⟩
  · rcases i with ⟨c,i⟩
    rcases b with ⟨a,b⟩
    have ca : c = a := by
      apply Subtype.ext
      by_contra ne
      have l := (P.within_track c.val i).1
      change P.tail c.val i = P.tail a.val b at t
      rw [t] at l
      exact disjoint_left.mp (L.tracks _ _ ne) l (P.within_track a.val b).1
    subst a
    exact congrArg (Sigma.mk c) (P.pair_one (c := c.val) (i := i) (b := b) t h)
  have r := (P.signs_at rank z i).1
  rw [t,(P.signs_at rank z b).2] at r
  norm_num at r

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartModelDistinct

/- Lax983985Proofs.VistaMarginal -/
section PartVistaMarginal

/- # Projection of independent finite trials along any injection -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Nine Lax983985Proofs.Six.Cuts Lax983985Proofs.Eight.Pattern
open Lax983985Proofs.Sample Lax983985Proofs.Orientation Lax983985Proofs.Nine.Interface
namespace Joint
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {q : J → Bool → ℝ} {p : I → Bool → ℝ} {f : I → J}

lemma fiber (law : ∀ j, q j ∈ laws Bool) (inj : Function.Injective f) (x : I → Bool) :
    (∑ y : J → Bool, if y ∘ f = x then joint q y else 0) = joint (fun i => q (f i)) x := by
  let S := univ.image f
  let g (j : J) (b : Bool) := if ∀ i, f i = j → x i = b then q j b else 0
  have eval (y : J → Bool) :
      (if y ∘ f = x then joint q y else 0) = ∏ j, g j (y j) := by
    by_cases eq : y ∘ f = x
    · rw [if_pos eq]
      apply prod_congr rfl
      intro j _
      exact (if_pos (by rintro i rfl; exact (congrFun eq i).symm)).symm
    rw [if_neg eq]
    obtain ⟨i,ne⟩ := Function.ne_iff.mp eq
    refine (prod_eq_zero (mem_univ (f i)) ?_).symm
    exact if_neg (fun h => ne (h i rfl).symm)
  simp_rw [eval]
  rw [← Fintype.prod_sum]
  have out (j) (_ : j ∈ univ) (a : j ∉ S) : (∑ b, g j b) = 1 := by
    have dis : ∀ i, f i ≠ j := fun i e => a (mem_image.mpr ⟨i,mem_univ _,e⟩)
    simpa [g,dis] using (law j).2
  rw [← prod_subset (subset_univ S) out]
  unfold S
  rw [prod_image inj.injOn]
  apply prod_congr rfl
  intro i _
  simp [g,inj.eq_iff]

lemma marginal (law : ∀ j, q j ∈ laws Bool) (inj : Function.Injective f)
    (A : (I → Bool) → Prop) : prob q (fun y => A (y ∘ f)) = prob (fun i => q (f i)) A := by
  unfold prob
  have a (x) : (if A x then joint (fun i => q (f i)) x else 0) =
      ∑ y : J → Bool, if A x then (if y ∘ f = x then joint q y else 0) else 0 := by
    by_cases m : A x
    · simp only [if_pos m,fiber law inj x]
    simp [m]
  simp_rw [a]
  rw [sum_comm (s := (univ : Finset (I → Bool)))]
  apply sum_congr rfl
  intro y _
  symm
  rw [sum_eq_single (y ∘ f)]
  · simp
  · intro x _ h
    simp [Ne.symm h]
  simp

lemma restrict_pos (law : ∀ j, q j ∈ laws Bool) {y : J → Bool}
    (pos : 0 < joint q y) (f : I → J) : 0 < joint (fun i => q (f i)) (y ∘ f) := by
  apply prod_pos
  intro i _
  have nn := (law (f i)).1 (y (f i))
  refine lt_of_le_of_ne nn fun e => pos.ne' ?_
  exact prod_eq_zero (mem_univ (f i)) e.symm

end Joint

end Lax983985Proofs.Ten.Layers
end

end PartVistaMarginal

/- Lax983985Proofs.VistaTransport -/
section PartVistaTransport

/- # Transport of a local event budget to a larger block of trials -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Nine Lax983985Proofs.Six.Cuts Lax983985Proofs.Eight.Pattern
open Lax983985Proofs.Sample Lax983985Proofs.Orientation Lax983985Proofs.Nine.Interface
namespace Joint
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {q : J → Bool → ℝ} {p : I → Bool → ℝ} {f : I → J}

lemma transport (law : ∀ j, q j ∈ laws Bool) (inj : Function.Injective f)
    {η c : I → ℝ} {θ d : J → ℝ} (eq : ∀ i, p i = q (f i))
    (rates : ∀ i, η i = θ (f i)) (pay : ∀ i, c i ≤ d (f i)) (nn : ∀ j, 0 ≤ d j)
    {A : (I → Bool) → Prop} (h : Guaranteed p η c A) :
    Guaranteed q θ d (fun y => A (y ∘ f)) := by
  obtain ⟨B,fb,U,F,dep,ne,fee,good⟩ := h
  have a (b) : prob q (fun y => F b (y ∘ f)) = prob p (F b) := by
    rw [marginal law inj,← show p = fun i => q (f i) from funext eq]
  have m (b) : (∑ j ∈ (U b).image f, θ j) = ∑ i ∈ U b, η i := by
    rw [sum_image inj.injOn]
    exact sum_congr rfl fun i _ => (rates i).symm
  refine ⟨B,fb,fun b => (U b).image f,fun b y => F b (y ∘ f),?_,
    fun b => (ne b).image f,?_,fun y g => good _ g⟩
  · intro b y z same
    exact dep b _ _ fun i hi => same _ (mem_image_of_mem f hi)
  intro j
  by_cases attained : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := attained
    simpa only [mem_image,inj.eq_iff,exists_eq_right,a,m] using (fee i).trans (pay i)
  have miss (b) : j ∉ (U b).image f := by
    intro t
    obtain ⟨i,_,e⟩ := mem_image.mp t
    exact attained ⟨i,e⟩
  simp only [miss,↓reduceIte,sum_const_zero]
  exact nn j

end Joint

end Lax983985Proofs.Ten.Layers
end

end PartVistaTransport

/- Lax983985Proofs.VistaJob -/
section PartVistaJob

/- # A matching with a certificate on its own coordinates -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Nine Lax983985Proofs.Six.Cuts Lax983985Proofs.Eight.Pattern
open Lax983985Proofs.Sample Lax983985Proofs.Orientation Lax983985Proofs.Nine.Interface
namespace Joint
open Lax983985Proofs.Ten.Returns
variable {I J V U : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype U] {k : ℝ}

/-- A matching problem together with a certificate for its local bad events. -/
structure Job (I : Type) [Fintype I] (k : ℝ) where
  w : I → ℝ
  good : (I → ℝ) → Prop
  nn : ∀ i, 0 ≤ w i
  half : ∀ i, w i ≤ 1/2
  law : ∀ i, draw w k i ∈ laws Bool
  cert : Guaranteed (draw w k) (fun i => w i/2) (fun i => w i/4)
    (fun x => 0 < joint (draw w k) x → ∃ H, good H ∧ ∀ i, x i ≠ true → H i = 0)

def Job.fromBatch (B : Batch I V U) : Job I B.k where
  w := B.P.μ
  good := B.Good
  nn := B.P.nn
  half i := by linarith only [B.cap i,mul_le_mul_of_nonneg_right B.big (B.P.nn i)]
  law := Draw.law (fun i => ⟨B.pn i,B.cap i⟩)
  cert := by
    have kp : 0 < B.k := by linarith [B.big]
    have g := guarantee B.rates B.ext B.smooth B.low B.big B.cap B.sh B.one B.mn B.small
      (η := fun i => B.P.μ i/2) (fun i => div_nonneg (B.P.nn i) (by norm_num))
      (fun i => by linarith) (trial_scale (zero_lt_one.trans_le B.rates.big) kp)
    refine g.weaken (fun i => affordable B.lp B.room (B.low i)) ?_
    intro x round pos
    obtain ⟨H,bin,one,sub⟩ := round.matching
    exact ⟨H,⟨bin,one,x,pos,round,sub⟩,fun i e =>
      sub i (by simp [Lax983985Proofs.Nine.Interface.kept,Draw.pick,e])⟩

end Joint

end Lax983985Proofs.Ten.Layers
end

end PartVistaJob

/- Lax983985Proofs.VistaJobSigma -/
section PartVistaJobSigma

/- # Simultaneous sampling for many disjoint blocks -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Nine Lax983985Proofs.Six.Cuts Lax983985Proofs.Eight.Pattern
open Lax983985Proofs.Sample Lax983985Proofs.Orientation Lax983985Proofs.Nine.Interface
namespace Joint
open Lax983985Proofs.Ten.Returns
variable {I J V U : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype U] {k : ℝ}

namespace Job
variable {T : I → Type} [∀ i, Fintype (T i)]

def sigma (A : ∀ i, Job (T i) k) : Job (Σ i, T i) k where
  w j := (A j.1).w j.2
  good H := ∀ i, (A i).good (H ∘ Sigma.mk i)
  nn j := (A j.1).nn j.2
  half j := (A j.1).half j.2
  law j := (A j.1).law j.2
  cert := by
    let w : (Σ i, T i) → ℝ := fun j => (A j.1).w j.2
    let d (i : I) (j : Σ i, T i) := if i = j.1 then w j/4 else 0
    have law : ∀ j, draw w k j ∈ laws Bool := fun j => (A j.1).law j.2
    have nn (i : I) (j : Σ i, T i) : 0 ≤ d i j := by
      unfold d
      split
      · exact div_nonneg ((A j.1).nn _) (by norm_num)
      exact le_rfl
    have l (i : I) := transport law (show Function.Injective (Sigma.mk i : T i → Σ i, T i)
      from fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
      (θ := fun j => w j/2) (d := d i)
      (fun _ => rfl) (fun _ => rfl) (fun j => by simp [d,w]) (nn i) (A i).cert
    refine (Guaranteed.family univ d _ l).weaken ?_ ?_
    · intro j
      simp [d,w]
    intro x h pos
    have at_i (i : I) := h i (mem_univ _) (restrict_pos law pos (Sigma.mk i))
    choose F f u using at_i
    exact ⟨fun j => F j.1 j.2,f,fun j => u j.1 j.2⟩

end Job

end Joint

end Lax983985Proofs.Ten.Layers
end

end PartVistaJobSigma

/- Lax983985Proofs.VistaJobSum -/
section PartVistaJobSum

/- # Independent trial blocks for two matching directions -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Nine Lax983985Proofs.Six.Cuts Lax983985Proofs.Eight.Pattern
open Lax983985Proofs.Sample Lax983985Proofs.Orientation Lax983985Proofs.Nine.Interface
namespace Joint
open Lax983985Proofs.Ten.Returns
variable {I J V U : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype U] {k : ℝ}

namespace Job

def sum (A : Job I k) (B : Job J k) : Job (I ⊕ J) k where
  w := Sum.elim A.w B.w
  good H := A.good (H ∘ Sum.inl) ∧ B.good (H ∘ Sum.inr)
  nn := by rintro (i|i); exact A.nn i; exact B.nn i
  half := by rintro (i|i); exact A.half i; exact B.half i
  law := by rintro (i|i); exact A.law i; exact B.law i
  cert := by
    let w : I ⊕ J → ℝ := Sum.elim A.w B.w
    have law : ∀ i, draw w k i ∈ laws Bool := by
      rintro (i|i)
      · exact A.law i
      exact B.law i
    have l := transport law (Sum.inl_injective (α := I) (β := J))
      (θ := fun i => w i/2) (d := Sum.elim (fun i => A.w i/4) (fun _ => 0))
      (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl)
      (by rintro (i|i); exact div_nonneg (A.nn i) (by norm_num); exact le_rfl) A.cert
    have r := transport law (Sum.inr_injective (α := I) (β := J))
      (θ := fun i => w i/2) (d := Sum.elim (fun _ => 0) (fun i => B.w i/4))
      (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl)
      (by rintro (i|i); exact le_rfl; exact div_nonneg (B.nn i) (by norm_num)) B.cert
    refine (l.combine r).weaken ?_ ?_
    · rintro (i|i) <;> simp
    intro x h pos
    obtain ⟨F,f,u⟩ := h.1 (restrict_pos law pos Sum.inl)
    obtain ⟨G,g,v⟩ := h.2 (restrict_pos law pos Sum.inr)
    refine ⟨Sum.elim F G,⟨f,g⟩,?_⟩
    rintro (i|i)
    · exact u i
    exact v i

end Job

end Joint

end Lax983985Proofs.Ten.Layers
end

end PartVistaJobSum

/- Lax983985Proofs.VistaDirectionJobs -/
section PartVistaDirectionJobs

/- # Both directions of one layer as a joint matching problem -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Orientation Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Sample
open Insertion
namespace Chains
variable {V : Type} [Fintype V] {Γ H G : SimpleGraph V} {R : Weight V}
  {S T B : Finset V} {σ : V → ℝ} {f : ↥(arcs R S σ) → ℝ} {x y : V}
  {a d D Λ t k : ℝ}

namespace Proposal
variable (P : Proposal Γ R σ S T a d D Λ t)

def job : Joint.Job P.Trial D :=
  (Joint.Job.fromBatch P.positive).sum (Joint.Job.fromBatch P.negative)

def extract (f : P.Trial → ℝ) (h : P.job.good f) : P.Choice :=
  ⟨f ∘ Sum.inl,f ∘ Sum.inr,h.1,h.2⟩

end Proposal
end Chains

end Lax983985Proofs.Ten.Layers
end

end PartVistaDirectionJobs

/- Lax983985Proofs.VistaStageJobs -/
section PartVistaStageJobs

/- # Sampling both layers of all chains of a given rank -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)

def pairJob (c : Option (Row d)) : Joint.Job (P.PairTrial c) (scale d) :=
  (P.first c).job.sum (P.last c).job

def stage : Joint.Job (P.Test rank z) (scale d) :=
  Joint.Job.sigma (T := fun c : Group rank z => P.PairTrial c.val)
    (fun c => P.pairJob c.val)

theorem decode (G : ∀ z, P.Test rank z → ℝ)
    (h : ∀ z, (P.stage rank z).good (G z)) :
    ∃ C : P.Choices, C.present rank = G := by
  let f (c : Option (Row d)) (i : P.PairTrial c) := G (rank c) ⟨⟨c,rfl⟩,i⟩
  have ok (c) : (P.pairJob c).good (f c) := h (rank c) ⟨c,rfl⟩
  refine ⟨⟨fun c => (P.first c).extract (f c ∘ Sum.inl) (ok c).1,
            fun c => (P.last c).extract (f c ∘ Sum.inr) (ok c).2⟩,?_⟩
  funext z i
  rcases i with ⟨⟨c,hc⟩,(i|i)|(i|i)⟩ <;> subst z <;> rfl

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaStageJobs

/- Lax983985Proofs.ModelEarlier -/
section PartModelEarlier

/- # Choosing fixed stretches consistently with earlier stages -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Stretches Traces

namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)

lemma valid (z : Fin m) : (P.stage rank z).good (C.present rank z) := by
  intro c
  exact ⟨⟨(C.first c.val).first,(C.first c.val).second⟩,
    ⟨(C.last c.val).first,(C.last c.val).second⟩⟩

def earlier :=
  P.rowGraph ⊔ Trees.unite (fun c : {i // rank i < z} => C.segment c.val)

lemma earlier_sub : C.earlier rank z ≤ C.bare := by
  rintro x y (h|⟨i,h⟩)
  · exact Or.inl h
  exact Or.inr ⟨i.val,h⟩

lemma earlier_end (u : ↥P.positions) : Stretches.End (C.earlier rank z) u.val :=
  C.bare_profile.cap (C.earlier_sub rank z) (fixed_tip u.property)

variable [Ten.Layers.Stretches.UseStretches] in
lemma earlier_matrix : (adj (Stretch (C.earlier rank z))).Mass 1 :=
  partial_permutation C.bare_profile (C.earlier_sub rank z)

lemma earlier_thin (c : Group rank z) (a : x ∈ L.track p s c.val) :
    Stretches.End (C.earlier rank z) x := by
  have sub : (C.earlier rank z).neighborSet x ⊆ P.rowGraph.neighborSet x := by
    rintro y (h|⟨i,h⟩)
    · exact h
    have ne : c.val ≠ i.val := fun eq => (ne_of_lt i.property) ((congrArg rank eq.symm).trans c.property)
    have b : x ∈ L.track p s i.val :=
      (joined (C.first i.val).across (C.last i.val).across (L.columns i.val)).inside h
    exact (disjoint_left.mp (L.tracks _ _ ne) a b).elim
  refine (Set.ncard_le_ncard sub).trans ?_
  rw [P.row_profile.degree]
  rcases mem_union.mp a with b|b
  · have t : x ∈ L.borders p s := mem_biUnion.mpr ⟨_,mem_univ _,b⟩
    rw [if_pos (mem_union_right _ (L.border_sub t))]
  rw [if_neg (disjoint_right.mp (L.off_rows _) b)]
  split <;> decide

end Choices

lemma prior (G : ∀ z, P.Test rank z → ℝ) (good : ∀ i, i < z → (P.stage rank i).good (G i)) :
    ∃ C : P.Choices, ∀ i, i < z → C.present rank i = G i := by
  obtain ⟨C⟩ := P.choices
  let W (i : Fin m) := if i < z then G i else C.present rank i
  have h (i) : (P.stage rank i).good (W i) := by
    unfold W
    split
    · exact good i (by assumption)
    exact C.valid rank i
  obtain ⟨B,eq⟩ := P.decode rank W h
  exact ⟨B,fun i l => (congrFun eq i).trans (if_pos l)⟩

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartModelEarlier

/- Lax983985Proofs.ModelTracked -/
section PartModelTracked

/- # Classifying each actual chain edge by its stage -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Stretches Traces

lemma segment_trial {c : Option (Row d)} (h : (C.segment c).Adj x y) :
    ∃ i, C.indicator c i ≠ 0 ∧ s(x,y) = s(P.tail c i,P.head c i) := by
  rcases h with h|h
  · obtain ⟨i,a,b⟩ := Proposal.trial_of_edge (C.first c) h
    exact ⟨.inl i,a,b⟩
  obtain ⟨i,a,b⟩ := Proposal.trial_of_edge (C.last c) h
  exact ⟨.inr i,a,b⟩

lemma tracked (off : ¬P.variableEnd u) (r : C.bare.Reachable u.val x)
    (h : C.chains.Adj x y) :
    ∃ b, ∃ i ∈ C.requests rank u b, s(x,y) = P.edgeOf rank b i := by
  obtain ⟨c,g⟩ := h
  obtain ⟨i,on,e⟩ := C.segment_trial g
  refine ⟨rank c,⟨⟨c,rfl⟩,i⟩,?_,e⟩
  refine (C.reads rank _).mpr ⟨off,on,?_⟩
  change C.bare.Reachable u.val (P.tail c i)
  rcases Sym2.eq_iff.mp e with a|a
  · rw [← a.1]
    exact r
  rw [← a.2]
  exact r.trans (show C.bare.Adj x y from Or.inr ⟨c,g⟩).reachable

lemma earlier_edge (b : Fin m) (prior : b < z) (i : P.Test rank b)
    (on : C.present rank b i ≠ 0)
    (eq : s(x,y) = P.edgeOf rank b i) : (C.earlier rank z).Adj x y := by
  have a := C.actual (c := i.1.val) (i := i.2) on
  have g : (C.earlier rank z).Adj (P.origin rank b i) (P.targetOf rank b i) :=
    Or.inr ⟨⟨i.1.val,i.1.property.trans_lt prior⟩,a⟩
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g
  exact g.symm

end Choices

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartModelTracked

/- Lax983985Proofs.ModelSeen -/
section PartModelSeen

/- # Which trial edges a walk uses -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns
namespace Stretches
open Traces
variable {V I E T : Type} {G H Γ : SimpleGraph V} {A B : Finset V}
  {M : Moves V I E T} {x y z : V} {U : Finset I} {edge : I → Sym2 V}

def seen (edge : I → Sym2 V) (U : Finset I) (p : G.Walk x y) :=
  U.filter fun i => edge i ∈ p.edges

lemma seen_head {p : G.Walk y z} {a : G.Adj x y}
    (one : Set.InjOn edge U) {i : I} (hi : i ∈ U) (e : s(x,y) = edge i) :
    seen edge U (.cons a p) = insert i (seen edge U p) := by
  ext j
  simp only [seen,mem_filter,Walk.edges_cons,List.mem_cons,mem_insert,e]
  constructor
  · rintro ⟨m,t|t⟩
    · exact Or.inl (one m hi t)
    exact Or.inr ⟨m,t⟩
  rintro (rfl|⟨m,t⟩)
  · exact ⟨hi,Or.inl rfl⟩
  exact ⟨m,Or.inr t⟩

lemma seen_skip {p : G.Walk y z} {a : G.Adj x y}
    (free : ¬∃ i ∈ U, s(x,y) = edge i) :
    seen edge U (.cons a p) = seen edge U p := by
  ext j
  simp only [seen,mem_filter,Walk.edges_cons,List.mem_cons]
  exact and_congr_right fun m => or_iff_right (fun eq => free ⟨j,m,eq.symm⟩)

def Allowed (H : SimpleGraph V) (edge : I → Sym2 V) (U : Finset I)
    (p : G.Walk x y) : Prop :=
  ∀ u v, s(u,v) ∈ p.edges → H.Adj u v ∨ ∃ i ∈ U, s(u,v) = edge i

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelSeen

/- Lax983985Proofs.ModelFollow -/
section PartModelFollow

/- # Encoding all trials on a simple path, with at most one free step between them -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns
namespace Stretches
open Traces
variable {V I E T : Type} {G H Γ : SimpleGraph V} {A B : Finset V}
  {M : Moves V I E T} {x y z : V} {U : Finset I} {edge : I → Sym2 V}

theorem Template.follow (D : Template H M edge U) (w : G.Walk y z)
    (ok : Allowed H edge U w) (simple : w.edges.Nodup)
    (a : End H x) (b : End H z) (reach : H.Reachable x y) :
    Piece M x z (seen edge U w) (1+(seen edge U w).card) 0 0 := by
  induction w generalizing x with
  | nil => simpa [seen] using D.bridge a b reach
  | @cons y u z g w ih =>
    rw [Walk.edges_cons,List.nodup_cons] at simple
    have rest : Allowed H edge U w := by
      intro v t h
      exact ok v t (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ h)
    by_cases paid : ∃ i ∈ U, s(y,u) = edge i
    · obtain ⟨i,hi,e⟩ := paid
      obtain ⟨l,r,step⟩ := D.paid i hi y u e
      have next := ih rest simple.2 r b .rfl
      have fresh : i ∉ seen edge U w := fun h => simple.1 (e.symm ▸ (mem_filter.mp h).2)
      have t := (D.bridge a l reach).join step (disjoint_empty_left _)
      rw [empty_union] at t
      have k := t.join next (disjoint_singleton_left.mpr fresh)
      rw [singleton_union] at k
      rw [seen_head D.one hi e,card_insert_of_notMem fresh]
      exact k.raise (by omega) le_rfl
    have f := (ok y u (by rw [Walk.edges_cons]; exact List.mem_cons_self)).resolve_right paid
    rw [seen_skip paid]
    exact ih rest simple.2 a b (reach.trans f.reachable)

theorem Template.realize (D : Template H M edge U) (w : G.Walk x y)
    (ok : Allowed H edge U w) (simple : w.IsPath)
    (a : End H x) (b : End H y) (all : ∀ i ∈ U, edge i ∈ w.edges) :
    Piece M x y U (3+2*U.card) 1 0 := by
  have h := D.follow w ok simple.isTrail.edges_nodup a b .rfl
  have eq : seen edge U w = U := filter_true_of_mem all
  rw [eq] at h
  exact h.raise (by omega) (by decide)

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelFollow

/- Lax983985Proofs.ModelPathTrials -/
section PartModelPathTrials

/- # The trial set agrees exactly with the edges on the chosen path -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Stretches Traces

variable (A₀ : P.Choices)

lemma allowed_path (off : ¬P.variableEnd u) (w : C.bare.Walk u.val v.val)
    (prior : ∀ b, b < z → ∀ i ∈ C.requests rank u b, A₀.present rank b i ≠ 0)
    (future : ∀ b, z < b → C.requests rank u b = ∅) :
    Allowed (A₀.earlier rank z) (P.edgeOf rank z) (C.requests rank u z) w := by
  intro x y h
  have a : w.toSubgraph.Adj x y := Walk.adj_toSubgraph_iff_mem_edges.mpr h
  have path : C.bare.Reachable u.val x :=
    ⟨w.takeUntil x (Walk.mem_support_of_adj_toSubgraph a)⟩
  rcases (show C.bare.Adj x y from a.adj_sub) with k|k
  · exact Or.inl (Or.inl k)
  obtain ⟨b,i,m,e⟩ := C.tracked rank off path k
  rcases lt_trichotomy b z with l|eq|l
  · exact Or.inl (A₀.earlier_edge rank z b l i (prior _ l i m) e)
  · subst b
    exact Or.inr ⟨i,m,e⟩
  rw [future _ l] at m
  exact (notMem_empty _ m).elim

lemma all_trials (diff : u ≠ v) (w : C.bare.Walk u.val v.val) (simple : w.IsPath)
    (i : P.Test rank z) (m : i ∈ C.requests rank u z) : P.edgeOf rank z i ∈ w.edges := by
  obtain ⟨_,on,e⟩ := (C.reads rank z).mp m
  have h := C.actual (c := i.1.val) (i := i.2) on
  have left := fixed_tip u.property
  have right := fixed_tip v.property
  have ne : u.val ≠ v.val := fun a => diff (Subtype.ext a)
  have hit := C.bare_profile.all_reached left right ne simple e
  apply Walk.adj_toSubgraph_iff_mem_edges.mp
  change P.head i.1.val i.2 ∈ (traceGraph w).neighborSet (P.tail i.1.val i.2)
  rw [C.bare_profile.saturated left right ne simple hit]
  exact Or.inr ⟨i.1.val,h⟩

end Choices

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartModelPathTrials

/- Lax983985Proofs.ModelEncode -/
section PartModelEncode

/- # Every compatible ordinary link has a compressed walk -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
namespace Choices
variable {P : Pipeline J p s L a} (C : P.Choices)
variable {Z₀ : Finset V} (H : P.Filled Z₀)
variable {u v : ↥P.positions} {Z₁ : Finset V}
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Stretches Traces

variable (A₀ : P.Choices)

theorem encode {E T₀ : Type} {M : Moves V (P.Test rank z) E T₀}
    (off : ¬P.variableEnd u)
    (prior : ∀ b, b < z → ∀ i ∈ C.requests rank u b, A₀.present rank b i ≠ 0)
    (future : ∀ b, z < b → C.requests rank u b = ∅)
    (temp : Template (A₀.earlier rank z) M (P.edgeOf rank z) (C.requests rank u z)) :
    Piece M u.val (C.mate H u).val (C.requests rank u z) (3+2*(C.requests rank u z).card) 1 0 := by
  obtain ⟨w⟩ := C.stable H off
  let p := w.toPath
  have ok := C.allowed_path rank z A₀ (v := C.mate H u) off p.val prior future
  exact temp.realize p.val ok p.property (A₀.earlier_end rank z u)
    (A₀.earlier_end rank z (C.mate H u))
    (C.all_trials rank z (C.mate_ne H u) p.val p.property)

end Choices

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartModelEncode

/- Lax983985Proofs.VistaTransitMass -/
section PartVistaTransitMass

/- # Restricting a degree estimate to the two boundary sets -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers


namespace Traces
open SimpleGraph Lax983985Proofs.Ten.Returns
variable {V X : Type} [Fintype V] [Fintype X] {G : SimpleGraph V}
  {b : ℝ} {R : V → V → Prop}

lemma graph_mass (lim : Insertion.Bounded G b) : (adj G.Adj).Mass b := by
  refine adj_mass (fun x => ?_) (fun x => ?_)
  · rw [← Set.ncard_coe_finset]
    exact (Nat.cast_le.mpr (Set.ncard_le_ncard (show
      (↑(univ.filter (G.Adj x)) : Set V) ⊆ G.neighborSet x from
        fun y h => (mem_filter.mp h).2))).trans (lim x)
  rw [← Set.ncard_coe_finset]
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard (show
    (↑(univ.filter fun y => G.Adj y x) : Set V) ⊆ G.neighborSet x from
      fun y h => (mem_filter.mp h).2.symm))).trans (lim x)

lemma restrict_mass (f : X → V) (inj : Function.Injective f)
    (h : (adj R).Mass b) : (adj (fun x y => R (f x) (f y))).Mass b := by
  constructor
  · intro x
    have a := sum_le_sum_of_subset_of_nonneg (f := (adj R).w (f x))
      (subset_univ (univ.image f)) (fun i _ _ => (adj R).nn _ _)
    rw [sum_image inj.injOn] at a
    exact a.trans (h.1 _)
  intro y
  have a := sum_le_sum_of_subset_of_nonneg (f := fun i => (adj R).w i (f y))
    (subset_univ (univ.image f)) (fun i _ _ => (adj R).nn _ _)
  rw [sum_image inj.injOn] at a
  exact a.trans (h.2 _)

end Traces

end Lax983985Proofs.Ten.Layers
end

end PartVistaTransitMass

/- Lax983985Proofs.VistaCrossingMove -/
section PartVistaCrossingMove

/- # A move for all possible variable links with quadratic cost -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)

def arrival (x : ↥(L.ends p s 0)) : V := (P.destination 0 x).val

lemma arrival_one : Function.Injective P.arrival := by
  intro i j eq
  have a := ((P.frame 0).leg (P.selection 0) i).end_mem_support
  have b := ((P.frame 0).leg (P.selection 0) j).end_mem_support
  change P.arrival i ∈ _ at a
  rw [eq] at a
  exact (P.frame 0).leg_unique (P.selection 0) a b

def crossingMove : V → V → Prop :=
  Traces.liftRel P.arrival (fun x y => atMostTwo P.flexible.graph.Adj x.val y.val)

lemma crossing_mass (big : 1 ≤ scale d) :
    (adj P.crossingMove).Mass (72*scale d^2) := by
  have e := Traces.graph_mass P.flexible.station.degree
  have t := Returns.passage (S := atMostTwo P.flexible.graph.Adj)
    (fun _ _ h => h) e (by norm_num) big
  have a : (adj (atMostTwo P.flexible.graph.Adj)).Mass (72*scale d^2) := by
    convert t using 1
    norm_num
  exact Traces.lift_mass _ _ P.arrival_one
    (Traces.restrict_mass Subtype.val Subtype.val_injective a) (by positivity)

lemma variable_move (e : P.Passage) (h : P.variableEnd e.src) :
    P.crossingMove e.src.val (e.choices.mate e.filling e.src).val := by
  obtain ⟨x,a⟩ := h
  obtain ⟨y,_,k,t⟩ := e.choices.direct e.filling x
  rw [← a,k]
  refine ⟨x,y,rfl,rfl,?_⟩
  rcases t with t|⟨z,_,f,g⟩
  · exact Or.inl t
  exact Or.inr ⟨z,f,g⟩

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaCrossingMove

/- Lax983985Proofs.VistaEnlarge -/
section PartVistaEnlarge

/- # Adding the two deterministic moves to a dictionary -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Ten.Returns
namespace Traces
variable {V I T : Type} (M : Moves V I V T) (A B : V → V → Prop)
  {x y : V} {s : Finset I} {b p c : ℕ}

/-- Extend an existing set of moves by one free turn and one closing step. -/
def enlarge : Moves V I V (T ⊕ Bool) where
  step := Sum.elim M.step (fun b => Lax983985Proofs.Ten.Returns.plain I (if b then B else A))
  kind := Sum.elim M.kind (fun b => if b then .close else .free)
  typed := by
    rintro (t|b) x e h
    · exact M.typed t x e h
    cases b <;> simp [Lax983985Proofs.Ten.Returns.plain,edgeStep]
  ends := M.ends
  edge := by
    rintro (t|b) x e i h eq
    · exact M.edge t x e i h eq
    contradiction

lemma embed (h : Piece M x y s b p c) : Piece (enlarge M A B) x y s b p c := by
  obtain ⟨w,⟨z,run⟩,left,mid,right⟩ := h
  refine ⟨w.map Sum.inl,⟨z,?_⟩,?_⟩
  · rw [List.map_map]
    exact run
  simp only [number,List.map_map]
  exact ⟨left,mid,right⟩

lemma free (e : A x y) : Piece (enlarge M A B) x y ∅ 1 0 0 := by
  refine ⟨[.inr false],⟨[y],.fixed ?_ rfl (.nil y)⟩,?_⟩
  · exact e
  simp [number,enlarge]

lemma close (e : B x y) : Piece (enlarge M A B) x y ∅ 0 0 1 := by
  refine ⟨[.inr true],⟨[y],.fixed ?_ rfl (.nil y)⟩,?_⟩
  · exact e
  simp [number,enlarge]

end Traces

end Lax983985Proofs.Ten.Layers
end

end PartVistaEnlarge

/- Lax983985Proofs.VistaAddPass -/
section PartVistaAddPass

/- # Inserting one passage into a fixed family of moves -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Ten.Returns
namespace Traces
variable {V I T : Type} (M : Moves V I V T) (A B : V → V → Prop)
  {x y : V} {s : Finset I} {b p c : ℕ}

variable {D ε ρ C J : ℝ} {prob : I → ℝ} {nn : ∀ i, 0 ≤ prob i}

def insertPass : Moves V I V (Option T) where
  step t := t.elim (Lax983985Proofs.Ten.Returns.plain I A) M.step
  kind t := t.elim .passage M.kind
  typed := by
    rintro (_|t) x e h
    · simp [Lax983985Proofs.Ten.Returns.plain,edgeStep]
    exact M.typed t x e h
  ends := M.ends
  edge := by
    rintro (_|t) x e i h eq
    · contradiction
    exact M.edge t x e i h eq

lemma embed_pass (h : Piece M x y s b p c) : Piece (insertPass M A) x y s b p c := by
  obtain ⟨w,⟨z,run⟩,left,mid,right⟩ := h
  refine ⟨w.map some,⟨z,?_⟩,?_⟩
  · rw [List.map_map]
    exact run
  simp only [number,List.map_map]
  exact ⟨left,mid,right⟩

lemma cross (e : A x y) : Piece (insertPass M A) x y ∅ 1 1 0 := by
  refine ⟨[none],⟨[y],.fixed ?_ rfl (.nil y)⟩,?_⟩
  · exact e
  simp [number,insertPass]

lemma pass_cost [Fintype V] (h : Prices prob nn D ε ρ C J M.step M.kind)
    (lim : (adj A).Mass (C*D^2)) :
    Prices prob nn D ε ρ C J (insertPass M A).step (insertPass M A).kind := by
  rintro (_|t)
  · change ((Lax983985Proofs.Ten.Returns.plain I A).matrix prob nn).Mass (C*D^2)
    rwa [matrix_plain]
  exact h t

end Traces

end Lax983985Proofs.Ten.Layers
end

end PartVistaAddPass

/- Lax983985Proofs.VistaExtendedPrices -/
section PartVistaExtendedPrices

/- # Adding turn and closing costs without changing any trial -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Ten.Returns
namespace Traces
variable {V I T : Type} (M : Moves V I V T) (A B : V → V → Prop)
  {x y : V} {s : Finset I} {b p c : ℕ}

variable [Fintype V] {D ε ρ C J : ℝ} {prob : I → ℝ} {nn : ∀ i, 0 ≤ prob i}

lemma prices (h : Prices prob nn D ε ρ C J M.step M.kind)
    (turn : (adj A).Mass C) (last : (adj B).Mass J) :
    Prices prob nn D ε ρ C J (enlarge M A B).step (enlarge M A B).kind := by
  rintro (t|b)
  · exact h t
  cases b
  · change ((Lax983985Proofs.Ten.Returns.plain I A).matrix prob nn).Mass C
    rwa [matrix_plain]
  change ((Lax983985Proofs.Ten.Returns.plain I B).matrix prob nn).Mass J
  rwa [matrix_plain]

end Traces

end Lax983985Proofs.Ten.Layers
end

end PartVistaExtendedPrices

/- Lax983985Proofs.VistaFollowMoves -/
section PartVistaFollowMoves

/- # From the individual links and turns to a single closed walk -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Ten.Returns
namespace Traces
variable {t : ℕ} {I : Fin t → Type} {X C L V E T : Type} {S : Phase.System X C}
  {N : Returns.Network S L I} {x y : X} {l : List L} {z : Fin t}
  {M : Moves V (I z) E T} {v : X → V}

lemma disjoint {e : L} (sep : N.Separate (e::l)) :
    Disjoint (N.trials e z) (N.used l z) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨f,hf,mem⟩ := N.mem_used.mp hj
  exact disjoint_left.mp ((List.pairwise_cons.mp sep).1 f hf z) hi mem

/-- Each turn takes a single free move. An ordinary link may use
one fixed stretch on either side of every active chain. -/
theorem follow (r : N.Route x l y) (sep : N.Separate l)
    (turn : ∀ a b, S.Near a b → Piece M (v a) (v b) ∅ 1 0 0)
    (step : ∀ e ∈ l, Piece M (v (N.src e)) (v (N.dst e)) (N.trials e z)
      (3+2*(N.trials e z).card) 1 0) :
    Piece M (v x) (v y) (N.used l z) (4*l.length+2*(N.used l z).card) l.length 0 := by
  induction r with
  | one e =>
    have eq : N.used [e] z = N.trials e z := by ext; simp [Returns.Network.mem_used]
    rw [eq,List.length_singleton]
    exact (step e List.mem_cons_self).raise (by omega) le_rfl
  | @more e u w l near _ ih =>
    have a := (step e List.mem_cons_self).join (turn _ _ near) (disjoint_empty_right _)
    rw [union_empty] at a
    have f := ih (List.pairwise_cons.mp sep).2 (fun k h => step k (List.mem_cons_of_mem _ h))
    have b := a.join f (disjoint sep)
    have eq : N.used (e::l) z = N.trials e z ∪ N.used l z := by
      ext i
      simp [Returns.Network.mem_used]
    rw [← eq] at b
    refine b.raise ?_ ?_
    · rw [sep.count,List.length_cons]
      omega
    rw [List.length_cons]
    omega

theorem closed (r : N.Route x l y) (sep : N.Separate l)
    (turn : ∀ a b, S.Near a b → Piece M (v a) (v b) ∅ 1 0 0)
    (step : ∀ e ∈ l, Piece M (v (N.src e)) (v (N.dst e)) (N.trials e z)
      (3+2*(N.trials e z).card) 1 0)
    (last : Piece M (v y) (v x) ∅ 0 0 1) :
    Piece M (v x) (v x) (N.used l z) (4*(l.length+(N.used l z).card)) l.length 1 := by
  have h := (follow r sep turn step).join last (disjoint_empty_right _)
  rw [union_empty] at h
  exact h.raise (by omega) le_rfl

end Traces

end Lax983985Proofs.Ten.Layers
end

end PartVistaFollowMoves

/- Lax983985Proofs.VistaSample -/
section PartVistaSample

/- # Avoidance of distinct live sets alongside matching constraints -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Simplified Lax983985Proofs.Selection Lax983985Proofs.Nine Lax983985Proofs.Six.Cuts Lax983985Proofs.Eight.Pattern
open Lax983985Proofs.Sample Lax983985Proofs.Orientation Lax983985Proofs.Nine.Interface
namespace Joint
open Lax983985Proofs.Ten.Returns
variable {I J V U : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype U] {k : ℝ}

namespace Job
variable (B : Job I k)

/-- The charge for the distinct current return events through a trial. -/
def Load (R : Finset (Finset I)) : Prop :=
  ∀ i, (∑ b : ↥R, if i ∈ b.val then
    (2:ℝ)^b.val.card * prob (draw B.w k) (allSet b.val true) else 0) ≤ B.w i/4

theorem sample {R : Finset (Finset I)} (ne : ∀ s ∈ R, s.Nonempty) (load : B.Load R) :
    ∃ H, B.good H ∧ ∀ s ∈ R, ∃ i ∈ s, H i = 0 := by
  obtain ⟨E,ft,U,F,dep,nz,pay,get⟩ := B.cert
  obtain ⟨x,pos,ok,all⟩ := joint_avoid (draw B.w k) B.law
    (fun b : ↥R => allSet b.val true) Subtype.val F U (fun b => reads _ _) dep
    (fun b => ne _ b.property) nz B.w B.half load pay
  obtain ⟨H,h,sub⟩ := get x all pos
  refine ⟨H,h,?_⟩
  intro s hs
  have out : ¬ ∀ i ∈ s, x i = true := ok ⟨s,hs⟩
  push Not at out
  obtain ⟨i,hi,e⟩ := out
  exact ⟨i,hi,sub i e⟩

end Job

end Joint

end Lax983985Proofs.Ten.Layers
end

end PartVistaSample

/- Lax983985Proofs.VistaJointStages -/
section PartVistaJointStages

/- # Induction over groups of simultaneous matching problems -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Ten.Returns
namespace Joint
variable {t : ℕ} {I : Fin t → Type} [∀ a, Fintype (I a)] {k : ℝ}
  {J : Type} [Fintype J] (F : Family I J) (B : ∀ a, Job (I a) k) (H : ∀ a, I a → ℝ)

def Done (n : ℕ) :=
  (∀ a : Fin t, a.val < n → (B a).good (H a)) ∧
    ∀ j, (F.last j).val < n → ∃ a, a ≤ F.last j ∧ F.Hit H j a

/-- Only live trial sets in the current stage need to be charged. -/
def Counted :=
  ∀ a : Fin t, ∀ G, Done F B G a.val → (B a).Load (F.current G a)

variable {F B H}

lemma extend {a : Fin t} {L : I a → ℝ} (done : Done F B H a.val)
    (good : (B a).good L) (avoid : ∀ s ∈ F.current H a, ∃ i ∈ s, L i = 0) :
    Done F B (Function.update H a L) (a.val+1) := by
  have keep (b : Fin t) (lt : b < a) :
      Function.update H a L b = H b := Function.update_of_ne (ne_of_lt lt) _ _
  have pass (j) (b) (lt : b < a) (hit : F.Hit H j b) :
      F.Hit (Function.update H a L) j b := by
    unfold Family.Hit at hit ⊢
    rw [keep b lt]
    exact hit
  constructor
  · intro b hb
    rcases lt_or_eq_of_le (show b ≤ a from Nat.le_of_lt_succ hb) with lt | rfl
    · rw [keep b lt]
      exact done.1 b lt
    · rwa [Function.update_self]
  · intro j hj
    rcases lt_or_eq_of_le (show F.last j ≤ a from Nat.le_of_lt_succ hj) with lt | eq
    · obtain ⟨b,hb,hit⟩ := done.2 j lt
      exact ⟨b,hb,pass j b (hb.trans_lt lt) hit⟩
    rw [eq]
    by_cases early : ∃ b, b < a ∧ F.Hit H j b
    · obtain ⟨b,hb,hit⟩ := early
      exact ⟨b,hb.le,pass j b hb hit⟩
    push Not at early
    have mem : F.uses j a ∈ F.current H a :=
      mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,eq,early⟩,rfl⟩
    refine ⟨a,le_rfl,?_⟩
    unfold Family.Hit
    rw [Function.update_self]
    exact avoid _ mem

theorem choose (ready : Counted F B) :
    ∃ G, (∀ a, (B a).good (G a)) ∧ ∀ j, ∃ a, F.Hit G j a := by
  have step (n : ℕ) (small : n ≤ t) : ∃ G, Done F B G n := by
    induction n with
    | zero => exact ⟨fun _ _ => 0,by simp [Done]⟩
    | succ n ih =>
      obtain ⟨G,old⟩ := ih (by omega)
      let a : Fin t := ⟨n,small⟩
      obtain ⟨L,good,avoid⟩ := (B a).sample (F.nonempty G a) (ready a G old)
      exact ⟨_,extend (a := a) old good avoid⟩
  obtain ⟨G,done⟩ := step t le_rfl
  refine ⟨G,fun a => done.1 a a.isLt,fun j => ?_⟩
  obtain ⟨a,_,hit⟩ := done.2 j (F.last j).isLt
  exact ⟨a,hit⟩

end Joint

end Lax983985Proofs.Ten.Layers
end

end PartVistaJointStages

/- Lax983985Proofs.VistaJobOrders -/
section PartVistaJobOrders

/- # Summing the return estimates for a group of matchings -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Ten.Returns
namespace Joint
variable {I X E T : Type} [Fintype I] [Fintype X] [Fintype E] [Fintype T]
  {k : ℝ} {m : ℕ}

namespace Job
variable (B : Job I k)

def p (i : I) := k * B.w i
lemma pn (big : 2 ≤ k) (i : I) : 0 ≤ B.p i :=
  mul_nonneg (by linarith) (B.nn i)

theorem by_orders {R : Finset (Finset I)} (big : 2 ≤ k)
    (size : (↥R) → ℕ) {T : Type} [Fintype T] {m : ℕ}
    (letters : (Fintype.card T:ℝ)^m ≤ k)
    (h : ∀ i j, Orders T m B.p (B.pn big) k (j+1) Subtype.val i
      ((univ.filter fun b : ↥R => i ∈ b.val).filter fun b => size b = j)) :
    B.Load R := by
  intro i
  rw [← sum_filter]
  refine Lax983985Proofs.Nine.Returns.per_trial _ size _ big (by positivity) letters (B.nn i) ?_
  intro j
  exact (h i j).bound (fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2)
    (by linarith)

end Job

end Joint

end Lax983985Proofs.Ten.Layers
end

end PartVistaJobOrders

/- Lax983985Proofs.TenTag -/
section PartTenTag

/- # Encoding the direction, link count and order of move types -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Returns

variable {T : Type} {b b' : Bool} {r r' : ℕ} {l l' : List T}

abbrev Letter (T : Type) := Bool × Option T

def tag (b : Bool) (r : ℕ) (l : List T) : List (Letter T) :=
  (b,none) :: (List.replicate r (false,none) ++ l.map (fun t => (false,some t)))

lemma tag_len (b : Bool) (r : ℕ) (l : List T) :
    (tag b r l).length = r+l.length+1 := by simp [tag]

lemma untag (b : Bool) (r : ℕ) (l : List T) : (tag b r l).filterMap Prod.snd = l := by
  have empty : (List.replicate r (false,(none : Option T))).filterMap Prod.snd = [] := by simp
  have map : (l.map (fun t => (false,some t))).filterMap Prod.snd = l := by
    induction l <;> simp_all
  simp only [tag,List.filterMap_cons,List.filterMap_append,empty,map,List.nil_append]

lemma tag_inj (h : tag b r l = tag b' r' l') : b = b' ∧ r = r' ∧ l = l' := by
  have head := congrArg Prod.fst (List.cons.inj h).1
  have tail := congrArg (List.filterMap Prod.snd) h
  rw [untag,untag] at tail
  have len := congrArg List.length h
  rw [tag_len,tag_len,tail] at len
  exact ⟨head,by omega,tail⟩

lemma tag_size {m f : ℕ} (enough : 1 ≤ f) (le : l.length ≤ (m+1)*(r+f)) :
    (tag b r l).length ≤ (m+2)*(r+f) := by
  rw [tag_len,Nat.succ_mul (m+1)]
  omega

end Lax983985Proofs.Ten.Returns
end

end PartTenTag

/- Lax983985Proofs.TenCatalog -/
section PartTenCatalog

/- # Constructing a schedule from closed returns with a finite alphabet -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Returns

open Action Kernel
variable {V I E T : Type} {A : T → Action V I E}
  {i : I} {x y : V} {s : Finset I} {w : List T}

variable [Fintype V] [Fintype E] {p : I → ℝ} {pn : ∀ i, 0 ≤ p i} {D : ℝ}
  {m n r f : ℕ}

variable {J : Type*} {uses : J → Finset I} {F : Finset J} {links : J → ℕ}

/-- The same move dictionary is used when the paid trial, the link
count and the total size are fixed. Its matrices may be restricted
to the ball appropriate to that trial and that link count. -/
theorem schedule_of_circuits (M : ℕ → Moves V I E T)
    (all : ∀ b ∈ F, (M (links b)).Circuit p pn D m (links b) (uses b))
    (present : ∀ b ∈ F, i ∈ uses b)
    (sizes : ∀ b ∈ F, links b + (uses b).card = n) :
    Schedule (Letter T) (m+2) p pn D n uses i F := by
  have witness (b : J) :
      ∃ (dir : Bool) (l : List T), b ∈ F →
        (tag dir (links b) l).length ≤ (m+2)*n ∧
        Certified D n ((l.map (M (links b)).step).map (matrix p pn)) ∧
        Runs (M (links b)).step l ((M (links b)).ends i dir).1 ((M (links b)).ends i dir).2
          ((uses b).erase i) := by
    by_cases hb : b ∈ F
    · obtain ⟨dir,l,len,cert,run⟩ := (all b hb).open_at (present b hb)
      refine ⟨dir,l,fun _ => ?_⟩
      rw [← sizes b hb]
      exact ⟨tag_size (card_pos.mpr ⟨_,present b hb⟩) len,cert,run⟩
    exact ⟨false,[],fun h => (hb h).elim⟩
  choose dir l ok using witness
  let code (b) := tag (dir b) (links b) (l b)
  refine ⟨code,fun b hb => (ok _ hb).1,?_⟩
  intro t ht
  obtain ⟨b,hb⟩ := ht
  simp only [mem_filter] at hb
  obtain ⟨hb,eq⟩ := hb
  let X := M (links b)
  refine ⟨V,E,inferInstance,inferInstance,(l b).map X.step,
    (X.ends i (dir b)).1,(X.ends i (dir b)).2,(ok b hb).2.1,?_⟩
  intro a ha
  simp only [mem_filter] at ha
  obtain ⟨ha,ea⟩ := ha
  obtain ⟨e1,e2,e3⟩ := tag_inj (ea.trans eq.symm)
  have run := (ok a ha).2.2
  rw [e1,e2,e3] at run
  exact run

end Lax983985Proofs.Ten.Returns
end

end PartTenCatalog

/- Lax983985Proofs.VistaJobCircuits -/
section PartVistaJobCircuits

/- # Opening each closed return at its prescribed trial -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Ten.Returns
namespace Joint
variable {I X E T : Type} [Fintype I] [Fintype X] [Fintype E] [Fintype T]
  {k : ℝ} {m : ℕ}

namespace Job

/-- It suffices to supply one representation of each distinct set by
a closed return. The number of links may depend on the representative.
The move dictionary is indexed by trial, total size and link count. -/
theorem load_of_circuits (B : Job I k) (big : 2 ≤ k) (R : Finset (Finset I))
    (ne : ∀ s ∈ R, s.Nonempty) (M : I → ℕ → ℕ → Moves X I E T)
    (letters : (Fintype.card (Option (Letter T)):ℝ)^(m+2) ≤ k)
    (all : ∀ s ∈ R, ∃ r : ℕ, ∀ i ∈ s,
      (M i (r+s.card) r).Circuit B.p (B.pn big) k m r s) : B.Load R := by
  choose links run using fun b : ↥R => all b.val b.property
  let size (b : ↥R) := links b+b.val.card-1
  refine B.by_orders big size letters ?_
  intro i j
  refine Schedule.orders ?_ Subtype.val_injective
    (fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2)
  have eq (b : ↥R) (e : size b = j) : links b+b.val.card = j+1 := by
    have pos := card_pos.mpr (ne b.val b.property)
    unfold size at e
    omega
  refine schedule_of_circuits (links := links) (M i (j+1)) ?_ ?_ ?_
  · intro b hb
    have h := run b i (mem_filter.mp (mem_filter.mp hb).1).2
    rw [eq b (mem_filter.mp hb).2] at h
    exact h
  · exact fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2
  · exact fun b hb => eq b (mem_filter.mp hb).2

end Job


end Joint

end Lax983985Proofs.Ten.Layers
end

end PartVistaJobCircuits

/- Lax983985Proofs.VistaJobModels -/
section PartVistaJobModels

/- # It suffices to model earlier selected and current chain passages -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open Lax983985Proofs.Ten.Returns
namespace Joint
open Lax983985Proofs.Ten.Phase
variable {t : ℕ} {I : Fin t → Type} {X C L : Type} {S : Phase.System X C}

variable [∀ a, Fintype (I a)] {k : ℝ}
  (N : Returns.Network S L I) (n : ℕ) (B : ∀ a, Job (I a) k) (big : 2 ≤ k)

/-- Closed walks to model for this choice of matchings. Earlier trials
must be present, at least one current trial is used, and no later
trial is used. This formulation does not mention event counts. -/
def Compressed :=
  ∀ (a : Fin t) (G : ∀ a, I a → ℝ), (∀ b, b < a → (B b).good (G b)) →
    ∃ (Y E T : Type) (_ : Fintype Y) (_ : Fintype E) (_ : Fintype T) (m : ℕ)
      (M : I a → ℕ → ℕ → Moves Y (I a) E T),
      (Fintype.card (Option (Letter T)):ℝ)^(m+2) ≤ k ∧
      ∀ x l y, N.Return n x l y →
        (∀ b, b < a → ∀ i ∈ N.used l b, G b i ≠ 0) →
        (∀ b, a < b → N.used l b = ∅) →
        ∀ i ∈ N.used l a,
          (M i (l.length + (N.used l a).card) l.length).Circuit
            (B a).p ((B a).pn big) k m l.length (N.used l a)

variable {N n B}

theorem Compressed.counted (h : Compressed N n B big) : Counted (N.family n) B := by
  intro a G done
  obtain ⟨Y,E,T,fy,fe,ft,m,M,letters,run⟩ := h a G done.1
  refine (B a).load_of_circuits big _ ((N.family n).nonempty G a) M letters ?_
  intro s hs
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  obtain ⟨last,old⟩ := (mem_filter.mp hj).2
  obtain ⟨x,l,y,ret,eq⟩ := j.property
  have uses : (N.family n).uses j = N.used l := eq.symm
  have before (b) (lt : b < a) (i) (hi : i ∈ N.used l b) : G b i ≠ 0 := by
    rw [← uses] at hi
    exact fun zero => old b lt ⟨i,hi,zero⟩
  have after (b) (lt : a < b) : N.used l b = ∅ := by
    rw [← uses]
    exact (N.family n).later j b (by rwa [last])
  rw [uses]
  exact ⟨l.length,run x l y ret before after⟩


end Joint

end Lax983985Proofs.Ten.Layers
end

end PartVistaJobModels

/- Lax983985Proofs.VistaStageEstimate -/
section PartVistaStageEstimate

/- # From weighted return sums to choices safe for every insertion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m)

/-- At each stage count only distinct current sets whose earlier
trials have all been selected. Future matchings need no hypotheses. -/
def Counted (n : ℕ) : Prop :=
  Joint.Counted ((P.network rank).family n) (P.stage rank)

theorem safe_of_estimate (estimate : P.Counted rank (32*k)) :
    ∃ C : P.Choices, C.Safe k := by
  obtain ⟨G,h,safe⟩ := Joint.choose estimate
  obtain ⟨C,eq⟩ := P.decode rank G h
  refine ⟨C,C.safe_of_network rank ?_⟩
  rw [eq]
  exact safe

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaStageEstimate

/- Lax983985Proofs.VistaLocalRates -/
section PartVistaLocalRates

/- # Closing a walk and checking each numerical condition -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Traces ReturnBounds
variable (big : 2 ≤ scale d)

/-- The only local estimates needed from a menu of moves. In
particular a link never pays for a closing step. The menu may be
restricted to a ball depending on the paid trial and the link count. -/
def Priced {E T : Type} [Fintype E] (M : Moves V (P.Test rank z) E T)
    (r : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ 4*C^4 ≤ scale d ∧
    Prices (P.stage rank z).p ((P.stage rank z).pn big) (scale d)
      ((d:ℝ)^(-49/100:ℝ)) (power a d) C (Returns.jump d r) M.step M.kind

def Pieces {E T : Type} (M : Moves V (P.Test rank z) E T)
    (x y : ↥P.positions) (l : List P.Passage) :=
  (∀ a b : ↥P.positions, P.guide.Near a b → Piece M a.val b.val ∅ 1 0 0) ∧
  (∀ e ∈ l, Piece M ((P.network rank).src e).val ((P.network rank).dst e).val
    ((P.network rank).trials e z) (3+2*((P.network rank).trials e z).card) 1 0) ∧
  Piece M y.val x.val ∅ 0 0 1

theorem circuit (room : ReturnBounds.Room d) (chosen : Ranked a rank)
    {E T : Type} [Fintype E] (M : Moves V (P.Test rank z) E T)
    {x y : ↥P.positions} {l : List P.Passage}
    (r : (P.network rank).Return (lengthLimit (qCount (scale d)) a) x l y)
    (nonempty : ((P.network rank).used l z).Nonempty)
    (small : P.Priced rank z big M l.length) (model : P.Pieces rank z M x y l) :
    M.Circuit (P.stage rank z).p ((P.stage rank z).pn big) (scale d) 4
      l.length ((P.network rank).used l z) := by
  obtain ⟨C,one,low,prices⟩ := small
  obtain ⟨w,run,f,g,h⟩ := closed (M := M) (v := Subtype.val) r.route r.sep
    model.1 model.2.1 model.2.2
  refine ⟨w,x.val,run,Returns.Network.two_of_active nonempty,f,g,h,
    d,C,power a d,?_,?_,one,low,prices,P.regime rank z room chosen r⟩
  · linarith [room.1]
  linarith [room.2.1]

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaLocalRates

/- Lax983985Proofs.VistaPieces -/
section PartVistaPieces

/- # From individual realizations to a common dictionary of moves -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Traces ReturnBounds
variable (big : 2 ≤ scale d)

def LocalMoves : Prop :=
  ∀ (z : Fin m) (G : ∀ z, P.Test rank z → ℝ),
    (∀ b, b < z → (P.stage rank b).good (G b)) →
    ∃ (E T : Type) (_ : Fintype E) (_ : Fintype T)
      (M : P.Test rank z → ℕ → Moves V (P.Test rank z) E T),
      (Fintype.card (Option (Letter T)):ℝ)^6 ≤ scale d ∧
      ∀ x l y, (P.network rank).Return (lengthLimit (qCount (scale d)) a) x l y →
        (∀ b, b < z → ∀ i ∈ (P.network rank).used l b, G b i ≠ 0) →
        (∀ b, z < b → (P.network rank).used l b = ∅) →
        ∀ i ∈ (P.network rank).used l z,
          P.Priced rank z big (M i l.length) l.length ∧ P.Pieces rank z (M i l.length) x y l

theorem compressed (room : ReturnBounds.Room d) (chosen : Ranked a rank)
    (loc : P.LocalMoves rank big) :
    Joint.Compressed (P.network rank) (lengthLimit (qCount (scale d)) a) (P.stage rank) big := by
  intro z G good
  obtain ⟨E,T,fe,ft,M,letters,all⟩ := loc z G good
  refine ⟨V,E,T,inferInstance,fe,ft,4,fun i _ r => M i r,letters,?_⟩
  intro x l y r prior future i hi
  obtain ⟨small,pieces⟩ := all x l y r prior future i hi
  exact P.circuit rank z big room chosen (M i l.length) r ⟨i,hi⟩ small pieces

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaPieces

/- Lax983985Proofs.VistaLinkPrices -/
section PartVistaLinkPrices

/- # Adding the actual turns and closing step to individual link moves -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Traces ReturnBounds
variable (big : 2 ≤ scale d)

variable {T : Type} {r : ℕ}

/-- The alphabet here can omit cycle turns and closing moves.
Only the cost of the link moves is required. -/
def LinkPrices (M : Moves V (P.Test rank z) V T) (r : ℕ) : Prop :=
  ∃ C : ℝ, 6 ≤ C ∧ 4*C^4 ≤ scale d ∧
    Prices (P.stage rank z).p ((P.stage rank z).pn big) (scale d)
      ((d:ℝ)^(-49/100:ℝ)) (power a d) C (Returns.jump d r) M.step M.kind

lemma include_prices (dp : 1 ≤ d) (room : Trees.ClosingRoom d) (rp : 1 ≤ r)
    (o : V) (M : Moves V (P.Test rank z) V T)
    (h : P.LinkPrices rank z big M r) :
    P.Priced rank z big (enlarge M P.turning (P.closure o r)) r := by
  obtain ⟨C,six,large,pr⟩ := h
  exact ⟨C,by linarith,large,prices M _ _ pr (P.turning_mass.of_le
    (fun _ _ => le_rfl) six) (P.closure_mass o rp dp room)⟩

def LinkPieces (M : Moves V (P.Test rank z) V T) (l : List P.Passage) : Prop :=
  ∀ e ∈ l, Piece M ((P.network rank).src e).val ((P.network rank).dst e).val
    ((P.network rank).trials e z) (3+2*((P.network rank).trials e z).card) 1 0

lemma include_pieces {l : List P.Passage} {x y : ↥P.positions}
    (M : Moves V (P.Test rank z) V T) (o : V)
    (same : P.guide.label x = P.guide.label y)
    (a : P.InBall o l.length x) (b : P.InBall o l.length y)
    (links : P.LinkPieces rank z M l) :
    P.Pieces rank z (enlarge M P.turning (P.closure o l.length)) x y l := by
  refine ⟨fun u v h => Traces.free M _ _ ⟨u,v,rfl,rfl,h⟩,?_,
    Traces.close M _ _ (P.closure_step same a b)⟩
  exact fun e he => embed M _ _ (links e he)

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaLinkPrices

/- Lax983985Proofs.VistaLinkModel -/
section PartVistaLinkModel

/- # Reducing the entire move model to links and the two ball memberships -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Traces ReturnBounds
variable (big : 2 ≤ scale d)

/-- It remains to exhibit the possible individual link stretches
and show that both ends of the return are in the indicated ball.
The center and all move matrices may depend on the paid trial. -/
def LinkModel : Prop :=
  ∀ (z : Fin m) (G : ∀ z, P.Test rank z → ℝ),
    (∀ b, b < z → (P.stage rank b).good (G b)) →
    ∃ (T : Type) (_ : Fintype T) (center : P.Test rank z → V)
      (M : P.Test rank z → ℕ → Moves V (P.Test rank z) V T),
      (Fintype.card (Option (Letter (T ⊕ Bool))):ℝ)^6 ≤ scale d ∧
      ∀ x l y, (P.network rank).Return (lengthLimit (qCount (scale d)) a) x l y →
        (∀ b, b < z → ∀ i ∈ (P.network rank).used l b, G b i ≠ 0) →
        (∀ b, z < b → (P.network rank).used l b = ∅) →
        ∀ i ∈ (P.network rank).used l z,
          P.InBall (center i) l.length x ∧ P.InBall (center i) l.length y ∧
          P.LinkPrices rank z big (M i l.length) l.length ∧ P.LinkPieces rank z (M i l.length) l

theorem moves_of_links (dp : 1 ≤ d) (room : Trees.ClosingRoom d)
    (h : P.LinkModel rank big) : P.LocalMoves rank big := by
  intro z G good
  obtain ⟨T,ft,center,M,size,real⟩ := h z G good
  refine ⟨V,T ⊕ Bool,inferInstance,inferInstance,
    fun i r => enlarge (M i r) P.turning (P.closure (center i) r),size,?_⟩
  intro x l y r prior future i hi
  obtain ⟨a,b,pr,links⟩ := real x l y r prior future i hi
  exact ⟨P.include_prices rank z big dp room r.route.positive (center i) _ pr,
    P.include_pieces rank z _ (center i) r.same a b links⟩

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaLinkModel

/- Lax983985Proofs.VistaPassModel -/
section PartVistaPassModel

/- # All insertion choices fit the same cost allowance -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Traces ReturnBounds
variable (big : 2 ≤ scale d)

variable {T : Type} {r : ℕ}

def OrdinaryPrices (M : Moves V (P.Test rank z) V T) (r : ℕ) : Prop :=
  ∃ C : ℝ, 72 ≤ C ∧ 4*C^4 ≤ scale d ∧
    Prices (P.stage rank z).p ((P.stage rank z).pn big) (scale d)
      ((d:ℝ)^(-49/100:ℝ)) (power a d) C (Returns.jump d r) M.step M.kind

lemma add_crossing (M : Moves V (P.Test rank z) V T)
    (h : P.OrdinaryPrices rank z big M r) :
    P.LinkPrices rank z big (insertPass M P.crossingMove) r := by
  obtain ⟨C,seventy,c,pr⟩ := h
  exact ⟨C,by linarith,c,pass_cost M _ pr ((P.crossing_mass (by linarith)).of_le
    (fun _ _ => le_rfl) (mul_le_mul_of_nonneg_right seventy (sq_nonneg _)))⟩

def OrdinaryPieces (M : Moves V (P.Test rank z) V T) (l : List P.Passage) : Prop :=
  ∀ e ∈ l, ¬P.variableEnd e.src →
    Piece M ((P.network rank).src e).val ((P.network rank).dst e).val
      ((P.network rank).trials e z) (3+2*((P.network rank).trials e z).card) 1 0

lemma add_passages {l : List P.Passage} (M : Moves V (P.Test rank z) V T)
    (pieces : P.OrdinaryPieces rank z M l) :
    P.LinkPieces rank z (insertPass M P.crossingMove) l := by
  intro e he
  by_cases h : P.variableEnd e.src
  · have empty : (P.network rank).trials e z = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact ((e.choices.reads rank z).mp hi).1 h
    rw [empty]
    exact (Traces.cross M _ (P.variable_move e h)).raise (by omega) le_rfl
  exact embed_pass M _ (pieces e he h)

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaPassModel

/- Lax983985Proofs.VistaOrdinaryModel -/
section PartVistaOrdinaryModel

/- # Reducing a return to ordinary link pieces and endpoint distances -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Traces ReturnBounds
variable (big : 2 ≤ scale d)

/-- The remaining input. The two ball memberships are for the ends
of a whole return. The pieces and prices concern only ordinary links. -/
def OrdinaryModel : Prop :=
  ∀ (z : Fin m) (G : ∀ z, P.Test rank z → ℝ),
    (∀ b, b < z → (P.stage rank b).good (G b)) →
    ∃ (T : Type) (_ : Fintype T) (center : P.Test rank z → V)
      (M : P.Test rank z → ℕ → Moves V (P.Test rank z) V T),
      (Fintype.card (Option (Letter (Option T ⊕ Bool))):ℝ)^6 ≤ scale d ∧
      ∀ x l y, (P.network rank).Return (lengthLimit (qCount (scale d)) a) x l y →
        (∀ b, b < z → ∀ i ∈ (P.network rank).used l b, G b i ≠ 0) →
        (∀ b, z < b → (P.network rank).used l b = ∅) →
        ∀ i ∈ (P.network rank).used l z,
          P.InBall (center i) l.length x ∧ P.InBall (center i) l.length y ∧
          P.OrdinaryPrices rank z big (M i l.length) l.length ∧ P.OrdinaryPieces rank z (M i l.length) l

theorem links_of_ordinary (h : P.OrdinaryModel rank big) : P.LinkModel rank big := by
  intro z G good
  obtain ⟨T,ft,center,M,size,real⟩ := h z G good
  refine ⟨Option T,inferInstance,center,fun i r => insertPass (M i r) P.crossingMove,size,?_⟩
  intro x l y r prior future i hi
  obtain ⟨a,b,pr,links⟩ := real x l y r prior future i hi
  exact ⟨a,b,P.add_crossing rank z big _ pr,P.add_passages rank z _ links⟩

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaOrdinaryModel

/- Lax983985Proofs.VistaStretchModel -/
section PartVistaStretchModel

/- # Single link models suffice for all returns at once -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Traces ReturnBounds
variable (big : 2 ≤ scale d)

/-- Good earlier matchings supply the fixed stretches. The only
walks required here are single ordinary links with no future trials,
whose current trials have both ends in the given region. -/
def StretchModel : Prop :=
  ∀ (z : Fin m) (G : ∀ z, P.Test rank z → ℝ),
    (∀ b, b < z → (P.stage rank b).good (G b)) →
    ∃ (T : Type) (_ : Fintype T)
      (M : V → ℕ → Moves V (P.Test rank z) V T),
      (Fintype.card (Option (Letter (Option T ⊕ Bool))):ℝ)^6 ≤ scale d ∧
      ∀ o (r : ℕ), 1 ≤ r → r ≤ lengthLimit (qCount (scale d)) a →
        P.OrdinaryPrices rank z big (M o r) r ∧
        ∀ e : P.Passage, ¬P.variableEnd e.src →
          (∀ b, b < z → ∀ i ∈ (P.network rank).trials e b, G b i ≠ 0) →
          (∀ b, z < b → (P.network rank).trials e b = ∅) →
          (∀ i ∈ (P.network rank).trials e z, P.origin rank z i ∈ P.region o r ∧
            P.targetOf rank z i ∈ P.region o r) →
          Piece (M o r) ((P.network rank).src e).val ((P.network rank).dst e).val
            ((P.network rank).trials e z) (3+2*((P.network rank).trials e z).card) 1 0

theorem ordinary_of_stretches (large : 250 ≤ scale d)
    (h : P.StretchModel rank big) : P.OrdinaryModel rank big := by
  intro z G good
  obtain ⟨T,ft,M,size,real⟩ := h z G good
  refine ⟨T,ft,P.origin rank z,fun i => M (P.origin rank z i),size,?_⟩
  intro x l y r prior future i hi
  obtain ⟨a,b⟩ := P.in_ball rank z large r hi
  obtain ⟨prices,works⟩ := real (P.origin rank z i) l.length r.route.positive r.bound
  refine ⟨a,b,prices,?_⟩
  intro e he ordinary
  apply works e ordinary
  · exact fun t lt j hj => prior t lt j ((P.network rank).mem_used.mpr ⟨e,he,hj⟩)
  · intro t lt
    exact eq_empty_of_forall_notMem fun j hj => by
      have m : j ∈ (P.network rank).used l t := (P.network rank).mem_used.mpr ⟨e,he,hj⟩
      rw [future t lt] at m
      exact notMem_empty _ m
  exact fun j hj => P.trial_region rank z large r hi he hj

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaStretchModel

/- Lax983985Proofs.ModelRegister -/
section PartModelRegister

/- # The trial dictionary at a sampling stage -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Stretches Traces
open ReturnBounds

def board : Board V (P.Test rank z) where
  src := P.origin rank z
  dst := P.targetOf rank z
  phase i := i.2.elim (fun _ => true) (fun _ => false)
  one := P.edge_one rank z

theorem book (A₀ : P.Choices) (S : Finset V) (e : P.Passage)
    (ordinary : ¬P.variableEnd e.src)
    (past : ∀ b, b < z → ∀ i ∈ (P.network rank).trials e b, A₀.present rank b i ≠ 0)
    (future : ∀ b, z < b → (P.network rank).trials e b = ∅)
    (inside : ∀ i ∈ (P.network rank).trials e z, P.origin rank z i ∈ S ∧
      P.targetOf rank z i ∈ S) :
    Piece ((P.board rank z).dictionary S (A₀.earlier rank z))
      ((P.network rank).src e).val ((P.network rank).dst e).val
        ((P.network rank).trials e z) (3+2*((P.network rank).trials e z).card) 1 0 := by
  refine e.choices.encode e.filling rank z A₀ ordinary past future ?_
  refine (P.board rank z).realizes S _ ?_ inside
  intro i _
  have b := P.within_track i.1.val i.2
  exact ⟨A₀.earlier_thin rank z i.1 b.1,A₀.earlier_thin rank z i.1 b.2⟩

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartModelRegister

/- Lax983985Proofs.ModelIncident -/
section PartModelIncident

/- # A matrix counting incident weights in either direction -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns Lax983985Proofs.Orientation
namespace Stretches
variable {V I J : Type} [Fintype V] {R : Weight V} {S : Finset V} {σ : V → ℝ}
  {a d D Λ t : ℝ} {x y : V} {w : I → ℝ} {L : V → V → Option I}
variable (A : Layer R S σ a d D Λ t)

def incident (x y : V) : ℝ :=
  ∑ i : ↥(arcs R S σ), A.weights.X i *
    ((if i.val.1 = x then if i.val.2 = y then 1 else 0 else 0) +
     (if i.val.2 = x then if i.val.1 = y then 1 else 0 else 0))

lemma contrib (i : ↥(arcs R S σ)) (x y : V) :
    0 ≤ A.weights.X i *
      ((if i.val.1 = x then if i.val.2 = y then 1 else 0 else 0) +
       (if i.val.2 = x then if i.val.1 = y then 1 else 0 else 0)) := by
  apply mul_nonneg (A.weights.positive i).le
  split_ifs <;> norm_num

lemma incident_nonneg (x y : V) : 0 ≤ incident A x y :=
  sum_nonneg fun i _ => contrib A i x y

lemma incident_le (i : ↥(arcs R S σ)) (e : s(i.val.1,i.val.2) = s(x,y)) :
    A.weights.X i ≤ incident A x y := by
  unfold incident
  refine le_trans ?_ (single_le_sum (fun j _ => contrib A j x y) (mem_univ i))
  refine le_mul_of_one_le_right (A.weights.positive i).le ?_
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> split_ifs <;> first | contradiction | norm_num

lemma incident_row (x : V) : ∑ y, incident A x y ≤ 1 := by
  unfold incident
  rw [sum_comm]
  by_cases h : x ∈ S
  · refine le_trans ?_ (A.weights.stochastic ⟨x,h⟩).le
    unfold mass
    apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum,sum_add_distrib]
    by_cases h₁ : i.val.1 = x <;> by_cases h₂ : i.val.2 = x <;>
      simp [ori,Subtype.ext_iff,h₁,h₂]
  have z (i : ↥(arcs R S σ)) : i.val.1 ≠ x ∧ i.val.2 ≠ x :=
    ⟨fun e => h (e ▸ (arc_data i).1.1),fun e => h (e ▸ (arc_data i).1.2)⟩
  simp [show ∀ i, i.val.1 ≠ x from fun i : ↥(arcs R S σ) => (z i).1,
    show ∀ i, i.val.2 ≠ x from fun i : ↥(arcs R S σ) => (z i).2]

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelIncident

/- Lax983985Proofs.ModelBlocks -/
section PartModelBlocks

/- # Disjoint layers available to a single direction of travel -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns Lax983985Proofs.Orientation
namespace Stretches
variable {V I J : Type} [Fintype V] {R : Weight V} {S : Finset V} {σ : V → ℝ}
  {a d D Λ t : ℝ} {x y : V} {w : I → ℝ} {L : V → V → Option I}

structure Blocks (J : Type) {V : Type} [Fintype V] (R : Weight V) (σ : V → ℝ)
    (a d D Λ t : ℝ) where
  part : J → Finset V
  layer : ∀ j, Layer R (part j) σ a d D Λ t
  sep : ∀ j k, j ≠ k → Disjoint (part j) (part k)

namespace Blocks
variable {B : Blocks J R σ a d D Λ t} {s : Finset V} {i : I} {j : J}

def Represents (B : Blocks J R σ a d D Λ t) (s : Finset V)
    (L : V → V → Option I) (w : I → ℝ) : Prop :=
  ∀ x y i, L x y = some i → x ∈ s ∧ y ∈ s ∧ ∃ j,
    ∃ u : ↥(arcs R (B.part j) σ),
      w i = (B.layer j).weights.X u ∧ s(u.val.1,u.val.2) = s(x,y)

lemma endpoints (u : ↥(arcs R (B.part j) σ)) (e : s(u.val.1,u.val.2) = s(x,y)) :
    x ∈ B.part j ∧ y ∈ B.part j := by
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (arc_data u).1
  exact (arc_data u).1.symm

variable [Nonempty J]

def index (B : Blocks J R σ a d D Λ t) (x : V) : J :=
  if h : ∃ j, x ∈ B.part j then h.choose else Classical.choice ‹Nonempty J›

lemma index_of (mem : x ∈ B.part j) : B.index x = j := by
  have h : ∃ k, x ∈ B.part k := ⟨j,mem⟩
  rw [index,dif_pos h]
  exact Classical.byContradiction fun ne => disjoint_left.mp (B.sep _ _ ne) h.choose_spec mem

lemma Represents.off (h : B.Represents s L w) (x y : V) (ne : B.index x ≠ B.index y) :
    L x y = none := by
  cases eq : L x y with
  | none => rfl
  | some i =>
    obtain ⟨_,_,j,u,_,e⟩ := h x y i eq
    obtain ⟨l,r⟩ := endpoints u e
    exact (ne ((index_of l).trans (index_of r).symm)).elim

end Blocks

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelBlocks

/- Lax983985Proofs.ModelNumerics -/
section PartModelNumerics

/- # Room to charge two directions of each trial -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

namespace Stretches
variable {d D Λ t : ℝ}

theorem factor (r : Room d D Λ) (width : 1/Λ ≤ t) :
    8*D/t ≤ d^(1/100:ℝ) := by
  have dp := r.dp'
  have lp := r.lp
  have tp := (show 0 < 1/Λ by positivity).trans_le width
  have dd := r.big
  have pow : 2*D ≤ D^1080 :=
    (show 2*D ≤ D^2 by nlinarith).trans (pow_le_pow_right₀ (by linarith) (by decide))
  have step := r.trial width (by linarith : D ≤ 2*D) pow
  have eq : d^(-49/100:ℝ) = d^(1/100:ℝ)*d^(-1/2:ℝ) := by
    rw [← Real.rpow_add dp]
    norm_num
  rw [eq] at step
  rw [div_le_iff₀ tp]
  apply le_of_mul_le_mul_right _ (show 0 < d^(-1/2:ℝ) by positivity)
  linarith only [step]

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelNumerics

/- Lax983985Proofs.ModelDominated -/
section PartModelDominated

/- # Entrywise comparison with a doubly restricted kernel -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns Lax983985Proofs.Orientation
namespace Stretches
variable {V I J : Type} [Fintype V] {R : Weight V} {S : Finset V} {σ : V → ℝ}
  {a d D Λ t : ℝ} {x y : V} {w : I → ℝ} {L : V → V → Option I}
namespace Blocks
variable {B : Blocks J R σ a d D Λ t} {s : Finset V} {i : I} {j : J}

lemma weighted (r : Room d D Λ) (A : Layer R S σ a d D Λ t)
    (u : ↥(arcs R S σ)) (e : s(u.val.1,u.val.2) = s(x,y)) :
    A.weights.X u ≤ 2*R.w x y/t := by
  have le := A.weights.upper u
  have hi : 1+1/Λ ≤ 2 := by linarith [r.half]
  have rawXY : raw R S σ u = R.w x y := by
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact R.symm _ _
  rw [le_div_iff₀ A.row.tp,mul_comm,← rawXY]
  exact le.trans (mul_le_mul_of_nonneg_right hi (arc_pos u).le)

variable [Nonempty J]

lemma Represents.le (h : B.Represents s L w) (r : Room d D Λ) (x y : V) :
    Returns.entry L w x y ≤ 2*(((kernel R).window (B.part (B.index x))).window s).w x y / t := by
  unfold Returns.entry
  cases eq : L x y with
  | none =>
    have tp := (B.layer (B.index x)).row.tp
    exact div_nonneg (mul_nonneg (by norm_num) (Kernel.nn _ _ _)) tp.le
  | some i =>
    obtain ⟨a,b,j,u,q,e⟩ := h x y i eq
    obtain ⟨l,m⟩ := endpoints u e
    rw [index_of l]
    simpa only [Option.map_some,Option.getD_some,q,Kernel.window,if_pos (And.intro a b),
      if_pos (And.intro l m),kernel] using weighted r (B.layer j) u e

end Blocks

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelDominated

/- Lax983985Proofs.ModelMargins -/
section PartModelMargins

/- # Stochastic bounds survive restriction and reversal -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns Lax983985Proofs.Orientation
namespace Stretches
variable {V I J : Type} [Fintype V] {R : Weight V} {S : Finset V} {σ : V → ℝ}
  {a d D Λ t : ℝ} {x y : V} {w : I → ℝ} {L : V → V → Option I}
namespace Blocks
variable {B : Blocks J R σ a d D Λ t} {s : Finset V} {i : I} {j : J}

variable [Nonempty J]

lemma Represents.upper (h : B.Represents s L w) (x y : V) :
    Returns.entry L w x y ≤ incident (B.layer (B.index x)) x y ∧
    Returns.entry L w x y ≤ incident (B.layer (B.index y)) y x := by
  unfold Returns.entry
  cases eq : L x y with
  | none => exact ⟨incident_nonneg _ _ _,incident_nonneg _ _ _⟩
  | some i =>
    obtain ⟨_,_,j,u,q,e⟩ := h x y i eq
    obtain ⟨l,r⟩ := endpoints u e
    rw [index_of l,index_of r]
    simp only [Option.map_some,Option.getD_some,q]
    exact ⟨incident_le _ u e,incident_le _ u (e.trans (Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)))⟩

lemma Represents.rows (h : B.Represents s L w) (x : V) : ∑ y, Returns.entry L w x y ≤ 1 :=
  (sum_le_sum fun y _ => (h.upper x y).1).trans (incident_row _ _)

lemma Represents.cols (h : B.Represents s L w) (y : V) : ∑ x, Returns.entry L w x y ≤ 1 :=
  (sum_le_sum fun x _ => (h.upper x y).2).trans (incident_row _ _)

end Blocks

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelMargins

/- Lax983985Proofs.TenTrialMatrix -/
section PartTenTrialMatrix

/- # The full trial step estimate from stochastic weights and the layer tests -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Returns

open Action Kernel
variable {V I : Type} [Fintype V] {R S : V → V → Prop} {b c D d : ℝ} {p : I → ℝ}
  {pn : ∀ i, 0 ≤ p i}

variable {W : Kernel V} {J : Type} [Fintype J] {t a : ℝ}

/-- Application to a disjoint union of layer pairs of the same width.
The stochastic matrix is allowed to lose mass in restriction to s. -/
theorem trial_matrix (L : V → V → Option I) (w : I → ℝ) (pn : ∀ i, 0 ≤ D*w i)
    (P : J → Finset V) (s : Finset V) (col row : V → J)
    (tp : 0 < t) (dp : 0 < d) (big : 2 ≤ D)
    (room : 8*D/t ≤ d^(1/100:ℝ)) (small : (s.card:ℝ) < a/d^3)
    (tests : ∀ j, W.LayerTest (P j) a d t D)
    (bound : W.Pointwise (2*d^(-1/2:ℝ)))
    (rows : ∀ x, ∑ y, entry L w x y ≤ 1) (cols : ∀ y, ∑ x, entry L w x y ≤ 1)
    (off : ∀ x y, row x ≠ col y → L x y = none)
    (le : ∀ x y, entry L w x y ≤ 2*((W.window (P (row x))).window s).w x y / t) :
    Trial ((lottery L).matrix (fun i => D*w i) pn) D (d^(-49/100:ℝ)) (D^(-32:ℝ)) := by
  have dn : 0 ≤ D := by linarith
  have cap (x y) : entry L w x y ≤ 4*d^(-1/2:ℝ)/t := by
    refine (le x y).trans (div_le_div_of_nonneg_right ?_ tp.le)
    have v := (window_le (W.window (P (row x))) s x y).trans
      ((window_le W _ x y).trans (bound x y))
    linarith only [v]
  refine trial_of_layers P s col row (fun _ => t) (fun _ => tp) tests big small
    (trial_mass L w pn big rows cols) (trial_cap L w pn dp dn room cap) ?_ ?_
  · intro x y h
    simp [trial_entry,entry,off _ _ h]
  · intro x y
    rw [trial_entry]
    refine (mul_le_mul_of_nonneg_left (le x y) (by positivity : 0 ≤ 2*D)).trans_eq ?_
    ring

end Lax983985Proofs.Ten.Returns
end

end PartTenTrialMatrix

/- Lax983985Proofs.ModelTrialBounds -/
section PartModelTrialBounds

/- # Trial estimates in both size ranges -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns Lax983985Proofs.Orientation
namespace Stretches
variable {V I J : Type} [Fintype V] {R : Weight V} {S : Finset V} {σ : V → ℝ}
  {a d D Λ t : ℝ} {x y : V} {w : I → ℝ} {L : V → V → Option I}
namespace Blocks
variable {B : Blocks J R σ a d D Λ t} {s : Finset V} {i : I} {j : J}

variable [Nonempty J] [Fintype J]

omit [Fintype J] in
lemma Represents.cap (h : B.Represents s L w) (r : Room d D Λ)
    (bound : (kernel R).Pointwise (2*d^(-1/2:ℝ))) (x y : V) :
    Returns.entry L w x y ≤ 4*d^(-1/2:ℝ)/t := by
  refine (h.le r x y).trans (div_le_div_of_nonneg_right ?_ (B.layer (B.index x)).row.tp.le)
  have v := (Kernel.window_le ((kernel R).window (B.part (B.index x))) s x y).trans
    ((Kernel.window_le (kernel R) _ x y).trans (bound x y))
  linarith only [v]

open Layout.ReturnBounds (power)
open Lax983985Proofs.Unified
set_option maxRecDepth 6000

theorem Represents.estimate {a d : ℕ}
    {B : Blocks J R σ a d (scale d) Λ t} (h : B.Represents s L w)
    (r : Layers.Room d (scale d) Λ) (bound : (kernel R).Pointwise (2*(d:ℝ)^(-1/2:ℝ)))
    (small : scale d^3000 < log (a:ℝ) → (s.card:ℝ) < (a:ℝ)/(d:ℝ)^3)
    (pn : ∀ i, 0 ≤ scale d * w i) :
    Returns.Trial ((lottery L).matrix (fun i => scale d*w i) pn) (scale d)
      ((d:ℝ)^(-49/100:ℝ)) (power a d) := by
  have big : 2 ≤ scale d := by linarith [r.big]
  let A := B.layer (Classical.choice ‹Nonempty J›)
  have room := factor r A.width
  unfold power
  split
  · exact trial_one (trial_mass L w pn big h.rows h.cols)
      (trial_cap L w pn r.dp' (by linarith) room (h.cap r bound))
  next many =>
    exact trial_matrix L w pn B.part s B.index B.index A.row.tp r.dp' big room
      (small (lt_of_not_ge many)) (fun j => (B.layer j).op) bound h.rows h.cols h.off (h.le r)

end Blocks

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelTrialBounds

/- Lax983985Proofs.ModelParts -/
section PartModelParts

/- # The mixed vertex sets of a sampling phase -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Stretches Traces
open ReturnBounds

/-- The first flag specifies the position in the chain. The second
specifies which shore supplies the positively oriented endpoint. -/
def part (p : Plan R orig q (ambient d)) (s : Draw (Positions p.parts))
    (L : Design D) (c : Option (Row d)) : Bool → Bool → Finset V
  | true, true => mixed (signs p.A) (L.source p s c) (L.cell p s (middle c))
  | true, false => mixed (signs p.A) (L.cell p s (middle c)) (L.source p s c)
  | false, true => mixed (signs p.A) (L.cell p s (middle c)) (L.target p s c)
  | false, false => mixed (signs p.A) (L.target p s c) (L.cell p s (middle c))

def layer (c : Option (Row d)) (b k : Bool) :
    Layer R (part p s L c b k) (signs p.A) a d (scale d) (ambient d) (scale d^1200*width p) := by
  cases b <;> cases k
  · exact (P.last c).right
  · exact (P.last c).left
  · exact (P.first c).right
  exact (P.first c).left

lemma part_union (c : Option (Row d)) (b k : Bool) :
    part p s L c b k ⊆ L.track p s c := by
  intro x h
  cases b <;> cases k <;> simp only [part,mem_mixed] at h <;>
    simp only [track,sides,mem_union] <;> tauto

lemma apart (c : Option (Row d)) (b : Bool) :
    Disjoint (part p s L c b true) (part p s L c b false) := by
  refine disjoint_left.mpr fun x l r => ?_
  cases b
  · rcases mixed_pair l r rfl with e|e
    · exact disjoint_left.mp (L.last_clear c) e.1 e.2
    exact disjoint_left.mp (L.last_clear c) e.2 e.1
  rcases mixed_pair l r rfl with e|e
  · exact disjoint_left.mp (L.first_clear c) e.1 e.2
  exact disjoint_left.mp (L.first_clear c) e.2 e.1

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartModelParts

/- Lax983985Proofs.ModelAttach -/
section PartModelAttach

/- # Identifying either orientation with the original layer weight -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns Lax983985Proofs.Orientation
namespace Stretches
variable {V I J : Type} [Fintype V] {R : Weight V} {S : Finset V} {σ : V → ℝ}
  {a d D Λ t : ℝ} {x y : V} {w : I → ℝ} {L : V → V → Option I}
namespace Blocks
variable {B : Blocks J R σ a d D Λ t} {s : Finset V} {i : I} {j : J}

def Covers (B : Blocks J R σ a d D Λ t) (A : Board V I) (b : Bool) (w : I → ℝ) : Prop :=
  ∀ i, A.phase i = b → ∃ j, ∃ u : ↥(arcs R (B.part j) σ),
    w i = (B.layer j).weights.X u ∧ s(u.val.1,u.val.2) = s(A.src i,A.dst i)

theorem Covers.restrict {A : Board V I} {b : Bool} (h : B.Covers A b w)
    (s : Finset V) (rev : Bool) : B.Represents s (A.direct s b rev) w := by
  intro x y i eq
  cases rev
  · obtain ⟨p,l,r,m,n⟩ := (A.lookup_eq s b (x := x) (y := y)).mp eq
    obtain ⟨k,u,w,e⟩ := h i p
    rw [l,r] at e
    exact ⟨m,n,k,u,w,e⟩
  obtain ⟨p,l,r,n,m⟩ := (A.lookup_eq s b (x := y) (y := x)).mp eq
  obtain ⟨k,u,w,e⟩ := h i p
  rw [l,r] at e
  exact ⟨m,n,k,u,w,e.trans (Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩))⟩

end Blocks

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelAttach

/- Lax983985Proofs.ModelAssembly -/
section PartModelAssembly

/- # All mixed blocks of one phase are disjoint -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Stretches Traces
open ReturnBounds

def blocks (b : Bool) :
    Stretches.Blocks (Option (Row d) × Bool) R (signs p.A) a d (scale d) (ambient d)
      (scale d^1200*width p) where
  part i := part p s L i.1 b i.2
  layer i := P.layer i.1 b i.2
  sep := by
    rintro ⟨c,k⟩ ⟨u,l⟩ ne
    by_cases e : c = u
    · subst u
      cases k <;> cases l
      · exact (ne rfl).elim
      · exact (apart c b).symm
      · exact apart c b
      exact (ne rfl).elim
    exact (L.tracks _ _ e).mono (part_union c b k) (part_union u b l)

theorem coverage (b : Bool) :
    (P.blocks b).Covers (P.board rank z) b (P.stage rank z).w := by
  rintro ⟨c,(i|i)|(i|i)⟩ p
  · change true = b at p
    subst b
    exact ⟨(c.val,true),i,rfl,rfl⟩
  · change true = b at p
    subst b
    exact ⟨(c.val,false),i,rfl,rfl⟩
  · change false = b at p
    subst b
    exact ⟨(c.val,true),i,rfl,rfl⟩
  change false = b at p
  subst b
  exact ⟨(c.val,false),i,rfl,rfl⟩

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartModelAssembly

/- Lax983985Proofs.ModelRates -/
section PartModelRates

/- # Matrix inequalities sufficient for dictionary prices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Returns
namespace Stretches
open Traces
variable {V I : Type} {H : SimpleGraph V} {x y : V} {U : Finset I}
namespace Board
variable (B : Board V I) (S : Finset V) (b : Bool) {i : I}

variable [Fintype V] {p : I → ℝ} {pn : ∀ i, 0 ≤ p i} {D ε ρ K : ℝ}

def Rates (p : I → ℝ) (pn : ∀ i, 0 ≤ p i) (D ε ρ : ℝ) : Prop :=
  ∀ b rev, Returns.Trial ((lottery (B.direct S b rev)).matrix p pn) D ε ρ

lemma prices (h : B.Rates S p pn D ε ρ) (m : (adj (Stretch H)).Mass 1) :
    Prices p pn D ε ρ 72 K (B.dictionary S H).step (B.dictionary S H).kind := by
  rintro (_|⟨b,rev⟩)
  · change ((Returns.plain I (Stretch H)).matrix p pn).Mass 72
    rw [matrix_plain]
    exact m.of_le (fun _ _ => le_rfl) (by norm_num)
  exact h b rev

end Board

end Stretches

end Lax983985Proofs.Ten.Layers
end

end PartModelRates

/- Lax983985Proofs.ModelCharging -/
section PartModelCharging

/- # Reducing realization and costs to the four trial matrices -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Stretches Traces
open ReturnBounds

variable (big : 2 ≤ scale d)

def Rates : Prop :=
  ∀ (z : Fin m) (o : V) (r : ℕ), 1 ≤ r → r ≤ lengthLimit (qCount (scale d)) a →
    (P.board rank z).Rates (P.region o r) (P.stage rank z).p ((P.stage rank z).pn big)
      (scale d) ((d:ℝ)^(-49/100:ℝ)) (power a d)

def letters : ℝ := (Fintype.card (Option (Letter (Option Board.Code ⊕ Bool))):ℝ)^6

variable [Ten.Layers.Stretches.UseStretches] in
theorem stretches (size : letters ≤ scale d) (cost : 4*72^4 ≤ scale d)
    (rates : P.Rates rank big) : P.StretchModel rank big := by
  intro z G good
  obtain ⟨A₀,earlier⟩ := P.prior rank z G good
  refine ⟨Board.Code,inferInstance,
    fun o r => (P.board rank z).dictionary (P.region o r) (A₀.earlier rank z),size,?_⟩
  intro o r lo hi
  refine ⟨⟨72,le_rfl,cost,(P.board rank z).prices _ (rates z o r lo hi)
    (A₀.earlier_matrix rank z)⟩,?_⟩
  intro e off past future inside
  refine P.book rank z A₀ (P.region o r) e off ?_ future inside
  intro b lt i hi
  rw [earlier b lt]
  exact past b lt i hi

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartModelCharging

/- Lax983985Proofs.ModelEstimate -/
section PartModelEstimate

/- # Prices for every small enough region -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Stretches Traces
open ReturnBounds

variable (big : 2 ≤ scale d)

theorem estimate (S : Finset V)
    (small : scale d^3000 < log (a:ℝ) → (S.card:ℝ) < (a:ℝ)/(d:ℝ)^3) :
    (P.board rank z).Rates S (P.stage rank z).p ((P.stage rank z).pn big)
      (scale d) ((d:ℝ)^(-49/100:ℝ)) (power a d) := by
  intro b rev
  exact ((P.coverage rank z b).restrict S rev).estimate (P.first none).rate.room
    (P.first none).metric.cap small ((P.stage rank z).pn big)

def SmallRegions : Prop :=
  scale d^3000 < log (a:ℝ) →
    ∀ (o : V) (r : ℕ), 1 ≤ r → r ≤ lengthLimit (qCount (scale d)) a →
      ((P.region o r).card:ℝ) < (a:ℝ)/(d:ℝ)^3

variable [Ten.Layers.Stretches.UseStretches] in
theorem local_model (size : letters ≤ scale d) (cost : 4*72^4 ≤ scale d)
    (volume : P.SmallRegions) : P.StretchModel rank big := by
  apply P.stretches rank big size cost
  exact fun z o r lo hi => P.estimate rank z big _ (fun large => volume large o r lo hi)

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartModelEstimate

/- Lax983985Proofs.ModelRegions -/
section PartModelRegions

/- # Bounding the regions used for simultaneous sampling -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
variable {m : ℕ} (rank : Option (Row d) → Fin m) (z : Fin m)
open Stretches Traces
open ReturnBounds

theorem volume (dp : 0 < d) (big : 26000000 ≤ scale d)
    (cheap : log ((d:ℝ)+2) ≤ scale d) : P.SmallRegions := by
  intro many o r _ hr
  have ap : 0 < a := by
    by_contra! h
    have eq : a = 0 := by omega
    rw [eq,Nat.cast_zero,Real.log_zero] at many
    exact (not_lt_of_ge (pow_nonneg (scale_pos d).le 3000)) many
  exact Stretches.graph_ball ap dp P.fixed.degree (long_room big many cheap hr) o

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartModelRegions

/- Lax983985Proofs.VistaAfterFlags -/
section PartVistaAfterFlags

/- # All marking, cutting and alternating choices follow from return exclusion -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
open TableOfBands
variable (A₀ : Assignment J p j s D a) (E : Star p j s (D.idx true))
open FlagBounds
variable (w₀ : Window d (ambient d)) (lg : log (ambient d) ≤ scale d)

variable [UseExits] [UseMarks] in
include cnt pkg prep w₀ lg in
theorem of_safe (C : P.Choices) (ok : C.Safe (horizon q a)) : P.Selection A₀ E := by
  let h := 2*(q*Six.maxOrder a)
  obtain ⟨big,lo,small,order⟩ := enough cnt A₀ E w₀ lg
  obtain ⟨O⟩ := offers pkg cnt prep L
  obtain ⟨Z₀,⟨H⟩⟩ := P.first_fill A₀ E
  have tests : C.Tests H O (horizon q a) :=
    ⟨FlagBounds.prob h,eta (ambient d) (FlagBounds.prob h),mark_rates w₀ big small,
      C.flag_supply pkg cnt prep H O w₀ big lo⟩
  exact C.selection H O A₀ E (depth_big h) order ok tests

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaAfterFlags

/- Lax983985Proofs.VistaRealized -/
section PartVistaRealized

/- # Simultaneous realization of the forests and the phase data -/


noncomputable section
open Finset Real
open scoped Classical
namespace Lax983985Proofs.Ten.Layers

open SimpleGraph Lax983985Proofs.Ten.Shortcuts Lax983985Proofs.Ten.Returns Lax983985Proofs.Unified Filter
open Lax983985Proofs.Orientation
variable {V : Type} {Γ : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {x y : V}
variable [Fintype V] {R : Weight V} {Λ : ℝ} {U : Type} {G : SimpleGraph U}
  {orig : Γ →g G}
open Roles
open Shuffle (Draw)
variable [Fintype U] {q d n : ℕ} {J : SimpleGraph V} {Z : Set U}
variable {p : Plan R orig q (ambient d)} {j : Fin q} {s : Draw (Positions p.parts)}
  {W F : Weight V} {a : ℕ}
variable {S T Y : Finset V} {t w v δ α k' : ℝ} {K N : Finset (Fin q)}
variable (pkg : Packets J d a p j s W F) (cnt : q = qCount (scale d))
open Lax983985Proofs.Nine Lax983985Proofs.Nine.Interface
variable (prep : Seven.Prepared G Γ J orig Z R d n)
open Access Insertion
namespace Layout
variable {D : TableOfBands j d}
namespace Design
variable {L : Design D}
attribute [local irreducible] Layout.count
set_option maxRecDepth 6000
open Mesh Chains
namespace Pipeline
variable (P : Pipeline J p s L a)
open TableOfBands
variable (A₀ : Assignment J p j s D a) (E : Star p j s (D.idx true))

def Realized (A : Assignment J p j s D a) (E : Star p j s (D.idx true)) :=
  Nonempty P.Choices ∧
  (∀ (i : ↥P.positions) b, P.ringGraph.Adj i.val (P.turns.turn b i).val) ∧
  (∀ c, (univ.filter fun x => P.turns.label x = c).card ≤ Six.maxOrder a) ∧
  ∀ (Q : Finset V) (M : MatchedRoots p.A Q), A.Eligible Q → Affordable M R d →
    ∀ N : A.Run (Q ∪ E.pair), ∃ H : P.Filled N.vertices, ∀ C : P.Choices,
      Profile Γ (C.graph H) (p.addr.chosen j s \ N.vertices) P.positions ∧
      (C.graph H).IsAcyclic ∧
      ∀ (B₀ : Cuts Γ (C.graph H) Q), (C.phase H B₀).Neighbors ∧
        ∀ k : ℕ, 8 ≤ k → Six.maxOrder a ≤ 2^k →
          (C.phase H B₀).NoReturns (32*k) → (C.phase H B₀).Hits k →
          Nonempty (RootCover Γ ((p.addr.chosen j s : Set V) \ (N.vertices : Set V)) (Q : Set V))

variable [UseCover] in
theorem realized : P.Realized A₀ E := by
  refine ⟨P.choices,P.rotations_edge,P.small,?_⟩
  intro Q M h cost N
  obtain ⟨H⟩ := P.fill A₀ E Q M h cost N
  exact ⟨H,fun C => ⟨C.profile H,(C.linkForest H).acyclic,fun B₀ =>
    ⟨C.nearby H B₀,fun _ => C.cover H B₀ (subset_union_left.trans N.includes)⟩⟩⟩

end Pipeline

end Design

end Layout

end Lax983985Proofs.Ten.Layers
end

end PartVistaRealized

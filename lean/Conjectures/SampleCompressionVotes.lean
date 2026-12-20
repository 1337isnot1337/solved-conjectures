import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.Sion
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Field

/-! # Sharp fractional Helly order and the number of voters in sample compression

Lean formalization of `results/sample-compression-votes` (PROOF.md).  Write `r = 2 ^ d`.

* `intersection_inequality`: for a finite family of VC dimension at most `d` with any law on
  its members, `p ^ (2 ^ r) ≤ (d + 1) r δ` (`p` = probability that `r` independent draws
  intersect, `δ` = largest point probability).
* `fracHelly_order_sharp`, `fracHellyGen_order_sharp`: `2 ^ d` is a universal fractional Helly
  order (explicit `β`, `frac_helly_explicit`) and no smaller order is; `memb_vcDim_eq` gives the
  exact VC dimension of the sharpness example.
* `voting_upper` (assuming the VC ε-net theorem `EpsNetTheorem`, not in Mathlib) and
  `voting_lower` (unconditional): the sharp worst-case pointwise error of a vote of at most `s`
  first representatives with a probe budget depending only on `d, s` is `min 1 ((2^d - 1)/s)`;
  `majority_upper` / `majority_lower`: strict majority needs exactly `2 ^ (d + 1) - 1` voters.

Finite minimax is derived from Mathlib's Sion theorem (`finite_minimax`).
-/

set_option linter.unusedSectionVars false

namespace SampleCompressionVotes

open Finset

/-! ## Finite product probability -/

section Prob

variable {ι : Type*} [Fintype ι]

/-- Product weight of a tuple of independent draws with law `w`. -/
def pw {α : Type*} [Fintype α] (w : ι → ℝ) (g : α → ι) : ℝ := ∏ a, w (g a)

variable {w : ι → ℝ}

lemma pw_nonneg {α : Type*} [Fintype α] (hw : ∀ i, 0 ≤ w i) (g : α → ι) : 0 ≤ pw w g :=
  Finset.prod_nonneg fun a _ => hw (g a)

lemma sum_pw {α : Type*} [Fintype α] [DecidableEq α] (hw1 : ∑ i, w i = 1) :
    ∑ g : α → ι, pw w g = 1 := by
  unfold pw
  rw [← Fintype.prod_sum (fun (_ : α) (i : ι) => w i)]
  simp [hw1]

lemma jensen_pow {α : Type*} [Fintype α] (μ : α → ℝ) (hμ0 : ∀ a, 0 ≤ μ a)
    (hμ1 : ∑ a, μ a = 1) (Z : α → ℝ) (hZ : ∀ a, 0 ≤ Z a) (n : ℕ) :
    (∑ a, μ a * Z a) ^ n ≤ ∑ a, μ a * Z a ^ n := by
  have := (convexOn_pow (𝕜 := ℝ) n).map_sum_le (t := Finset.univ) (w := μ) (p := Z)
    (fun a _ => hμ0 a) hμ1 (fun a _ => Set.mem_Ici.mpr (hZ a))
  simpa [smul_eq_mul] using this

/-- Splitting off the first draw. -/
lemma sum_fin_succ {β : Type*} [Fintype β] (v : β → ℝ) {k : ℕ}
    (G : (Fin (k + 1) → β) → ℝ) :
    ∑ g : Fin (k + 1) → β, pw v g * G g =
      ∑ b, v b * ∑ g' : Fin k → β, pw v g' * G (Fin.cons b g') := by
  rw [← (Fin.consEquiv (fun _ => β)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g' _ => ?_
  simp only [Fin.consEquiv_apply, pw, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [mul_assoc]
  rfl

lemma prod_fin_succ_bool {k : ℕ} (F : (Fin (k + 1) → Bool) → ℝ) :
    ∏ t : Fin (k + 1) → Bool, F t = ∏ b : Bool, ∏ t' : Fin k → Bool, F (Fin.cons b t') := by
  rw [← (Fin.consEquiv (fun _ => Bool)).prod_comp, Fintype.prod_prod_type]
  rfl

/-- Expectation of `f` over `k` independent draws. -/
def Ex (w : ι → ℝ) (k : ℕ) (f : (Fin k → ι) → ℝ) : ℝ := ∑ x : Fin k → ι, pw w x * f x

/-- Law of a pair of independent draws. -/
def w2 (w : ι → ℝ) (h : Bool → ι) : ℝ := w (h false) * w (h true)

/-- Probability-weighted count of all transversals of `k` pairs succeeding. -/
def box (w : ι → ℝ) (k : ℕ) (f : (Fin k → ι) → ℝ) : ℝ :=
  ∑ g : Fin k → Bool → ι, pw (w2 w) g * ∏ t : Fin k → Bool, f (fun i => g i (t i))

lemma sum_bool_arrow (G : (Bool → ι) → ℝ) :
    ∑ h : Bool → ι, w2 w h * G h = ∑ x, ∑ y, w x * w y * G (fun b => if b then y else x) := by
  rw [← (Equiv.boolArrowEquivProd ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : (Equiv.boolArrowEquivProd ι).symm (x, y) = fun b => if b then y else x := by
    funext b; cases b <;> rfl
  rw [this]
  simp [w2]

lemma w2_nonneg (hw : ∀ i, 0 ≤ w i) (h : Bool → ι) : 0 ≤ w2 w h :=
  mul_nonneg (hw _) (hw _)

lemma sum_w2 (hw1 : ∑ i, w i = 1) : ∑ h : Bool → ι, w2 w h = 1 := by
  have := sum_bool_arrow (w := w) (fun _ => 1)
  simp only [mul_one] at this
  rw [this, ← Finset.sum_mul_sum, hw1, one_mul]

lemma box_nonneg (hw : ∀ i, 0 ≤ w i) {k : ℕ} (f : (Fin k → ι) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ box w k f :=
  Finset.sum_nonneg fun g _ =>
    mul_nonneg (pw_nonneg (w2_nonneg hw) g) (Finset.prod_nonneg fun _ _ => hf _)

lemma E_nonneg (hw : ∀ i, 0 ≤ w i) {k : ℕ} (f : (Fin k → ι) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ Ex w k f :=
  Finset.sum_nonneg fun g _ => mul_nonneg (pw_nonneg hw g) (hf _)

/-- **Doubling lemma.**  For a nonnegative `f`, the transversal count dominates
`(E f) ^ (2 ^ k)`. -/
theorem box_ge (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∀ (k : ℕ) (f : (Fin k → ι) → ℝ), (∀ x, 0 ≤ f x) → Ex w k f ^ (2 ^ k) ≤ box w k f := by
  intro k
  induction k with
  | zero =>
    intro f _
    simp only [Ex, box, pow_zero, pow_one]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have h1 : ∀ t : Fin 0 → Bool,
        (fun i : Fin 0 => (default : Fin 0 → Bool → ι) i (t i)) = default :=
      fun _ => Subsingleton.elim _ _
    simp [h1, pw]
  | succ k ih =>
    intro f hf
    set A : ι → (Fin k → Bool → ι) → ℝ :=
      fun x g' => ∏ t' : Fin k → Bool, f (Fin.cons x (fun i => g' i (t' i))) with hA
    have hA0 : ∀ x g', 0 ≤ A x g' := fun x g' => Finset.prod_nonneg fun _ _ => hf _
    -- rewrite box (k+1)
    have hbox : box w (k + 1) f =
        ∑ g' : Fin k → Bool → ι, pw (w2 w) g' * (∑ x, w x * A x g') ^ 2 := by
      unfold box
      rw [sum_fin_succ (w2 w)]
      have step1 : ∀ (h : Bool → ι) (g' : Fin k → Bool → ι),
          ∏ t : Fin (k + 1) → Bool, f (fun i => (Fin.cons h g' : Fin (k+1) → Bool → ι) i (t i))
            = A (h false) g' * A (h true) g' := by
        intro h g'
        rw [prod_fin_succ_bool, Fintype.prod_bool]
        have e : ∀ b (t' : Fin k → Bool),
            (fun i => (Fin.cons h g' : Fin (k+1) → Bool → ι) i ((Fin.cons b t' : Fin (k+1) → Bool) i))
              = Fin.cons (h b) (fun i => g' i (t' i)) := by
          intro b t'
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        simp only [e, hA]
        ring
      simp_rw [step1]
      rw [sum_bool_arrow (w := w)
        (fun h => ∑ g' : Fin k → Bool → ι, pw (w2 w) g' * (A (h false) g' * A (h true) g'))]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      have hsq : ∀ g' : Fin k → Bool → ι, pw (w2 w) g' * (∑ x, w x * A x g') ^ 2
          = ∑ x, ∑ y, w x * w y * (pw (w2 w) g' * (A x g' * A y g')) := by
        intro g'
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [Finset.sum_congr rfl (fun g' _ => hsq g')]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
    set Z : (Fin k → Bool → ι) → ℝ := fun g' => ∑ x, w x * A x g' with hZ
    have hZ0 : ∀ g', 0 ≤ Z g' := fun g' =>
      Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hA0 x g')
    have hEx : Ex w (k + 1) f = ∑ x, w x * Ex w k (fun y => f (Fin.cons x y)) := by
      unfold Ex; rw [sum_fin_succ]
    have hboxx : ∀ x, box w k (fun y => f (Fin.cons x y)) =
        ∑ g' : Fin k → Bool → ι, pw (w2 w) g' * A x g' := fun x => rfl
    have hsumZ : ∑ g', pw (w2 w) g' * Z g' = ∑ x, w x * box w k (fun y => f (Fin.cons x y)) := by
      simp only [hZ, hboxx, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g' _ => ?_
      ring
    have hEx0 : ∀ x, 0 ≤ Ex w k (fun y => f (Fin.cons x y)) := fun x =>
      E_nonneg hw _ (fun _ => hf _)
    have h1 : Ex w (k + 1) f ^ (2 ^ k) ≤ ∑ g', pw (w2 w) g' * Z g' := by
      rw [hEx, hsumZ]
      calc (∑ x, w x * Ex w k (fun y => f (Fin.cons x y))) ^ (2 ^ k)
          ≤ ∑ x, w x * Ex w k (fun y => f (Fin.cons x y)) ^ (2 ^ k) :=
            jensen_pow w hw hw1 _ hEx0 _
        _ ≤ ∑ x, w x * box w k (fun y => f (Fin.cons x y)) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (ih _ (fun _ => hf _)) (hw x)
    have h2 : (∑ g', pw (w2 w) g' * Z g') ^ 2 ≤ ∑ g', pw (w2 w) g' * Z g' ^ 2 :=
      jensen_pow _ (pw_nonneg (w2_nonneg hw)) (sum_pw (sum_w2 hw1)) Z hZ0 2
    have hE0 : 0 ≤ Ex w (k + 1) f ^ (2 ^ k) := pow_nonneg (E_nonneg hw _ hf) _
    rw [hbox, pow_succ, pow_mul]
    calc (Ex w (k + 1) f ^ 2 ^ k) ^ 2 ≤ (∑ g', pw (w2 w) g' * Z g') ^ 2 :=
          pow_le_pow_left₀ hE0 h1 2
      _ ≤ _ := h2

lemma box_flat {k : ℕ} (f : (Fin k → ι) → ℝ) :
    box w k f = ∑ g : Fin k × Bool → ι, pw w g * ∏ t : Fin k → Bool, f (fun i => g (i, t i)) := by
  unfold box
  rw [← (Equiv.curry (Fin k) Bool ι).sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  simp only [pw, w2, Fintype.prod_prod_type, Fintype.prod_bool, Equiv.curry_apply,
    Function.curry_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-- Independence of one coordinate from a function of the others. -/
lemma indep {α : Type*} [Fintype α] [DecidableEq α] (a0 : α) (A : (α → ι) → ℝ)
    (hA : ∀ g y, A (Function.update g a0 y) = A g) (B : ι → ℝ) (hw1 : ∑ i, w i = 1) :
    ∑ g, pw w g * (A g * B (g a0)) = (∑ g, pw w g * A g) * ∑ y, w y * B y := by
  have key : ∀ (g : α → ι) y, pw w (Function.update g a0 y) * w (g a0) = pw w g * w y := by
    intro g y
    unfold pw
    rw [← Finset.mul_prod_erase univ (fun a => w (Function.update g a0 y a)) (Finset.mem_univ a0),
      ← Finset.mul_prod_erase univ (fun a => w (g a)) (Finset.mem_univ a0)]
    have : ∏ a ∈ univ.erase a0, w (Function.update g a0 y a) = ∏ a ∈ univ.erase a0, w (g a) :=
      Finset.prod_congr rfl fun a ha => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
    rw [this, Function.update_self]
    ring
  let Φ : (α → ι) × ι → (α → ι) × ι := fun p => (Function.update p.1 a0 p.2, p.1 a0)
  have hΦ : Function.Involutive Φ := by
    intro p
    simp [Φ]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp (Function.Involutive.toPerm Φ hΦ)]
  simp only [Function.Involutive.coe_toPerm, Φ, hA]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  dsimp only
  symm
  have : ∀ y, pw w (Function.update g a0 y) * A g * (w (g a0) * B (g a0))
      = pw w g * (A g * B (g a0)) * w y := by
    intro y
    have := key g y
    calc pw w (Function.update g a0 y) * A g * (w (g a0) * B (g a0))
        = (pw w (Function.update g a0 y) * w (g a0)) * (A g * B (g a0)) := by ring
      _ = _ := by rw [this]; ring
  rw [Finset.sum_congr rfl fun y _ => this y, ← Finset.mul_sum, hw1]
  ring

/-- A union-bound incident: a point chosen independently of draw `a0` lies in that draw. -/
lemma prob_mem_le {X : Type*} [Fintype X] [DecidableEq X] {α : Type*} [Fintype α]
    [DecidableEq α] (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (F : ι → Finset X) (a0 : α)
    (φ : (α → ι) → Option X) (hφ : ∀ g y, φ (Function.update g a0 y) = φ g) (δ : ℝ)
    (hδ : ∀ x, ∑ y, w y * (if x ∈ F y then (1 : ℝ) else 0) ≤ δ) (hδ0 : 0 ≤ δ) :
    ∑ g, pw w g * (if ∃ x, φ g = some x ∧ x ∈ F (g a0) then (1 : ℝ) else 0) ≤ δ := by
  have hsplit : ∀ g : α → ι, (if ∃ x, φ g = some x ∧ x ∈ F (g a0) then (1 : ℝ) else 0)
      = ∑ x, (if φ g = some x then (1 : ℝ) else 0) * (if x ∈ F (g a0) then 1 else 0) := by
    intro g
    rcases h : φ g with _ | x0
    · simp
    · simp
  have hle : ∀ g : α → ι, ∑ x : X, (if φ g = some x then (1 : ℝ) else 0) ≤ 1 := by
    intro g
    rcases h : φ g with _ | x0
    · simp
    · simp
  calc ∑ g, pw w g * (if ∃ x, φ g = some x ∧ x ∈ F (g a0) then (1 : ℝ) else 0)
      = ∑ x, ∑ g, pw w g * ((if φ g = some x then (1 : ℝ) else 0) *
          (fun y => if x ∈ F y then (1 : ℝ) else 0) (g a0)) := by
        simp_rw [hsplit, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ x, (∑ g, pw w g * (if φ g = some x then (1 : ℝ) else 0)) *
          ∑ y, w y * (if x ∈ F y then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact indep a0 (fun g => if φ g = some x then (1 : ℝ) else 0)
          (fun g y => by simp only [hφ]) (fun y => if x ∈ F y then (1 : ℝ) else 0) hw1
    _ ≤ ∑ x, (∑ g, pw w g * (if φ g = some x then (1 : ℝ) else 0)) * δ := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hδ x) ?_
        exact Finset.sum_nonneg fun g _ => mul_nonneg (pw_nonneg hw g) (by split_ifs <;> norm_num)
    _ = δ * ∑ g, pw w g * ∑ x : X, (if φ g = some x then (1 : ℝ) else 0) := by
        rw [← Finset.sum_mul, Finset.sum_comm, mul_comm]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
    _ ≤ δ * ∑ g : α → ι, pw w g := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_) hδ0
        calc pw w g * ∑ x : X, (if φ g = some x then (1 : ℝ) else 0) ≤ pw w g * 1 :=
              mul_le_mul_of_nonneg_left (hle g) (pw_nonneg hw g)
          _ = pw w g := mul_one _
    _ = δ := by rw [sum_pw hw1, mul_one]

end Prob

/-! ## The intersection inequality -/

section Intersection

/-- A point of a finite set, chosen as a function of the set alone. -/
noncomputable def pick {X : Type*} (I : Finset X) : Option X :=
  if h : I.Nonempty then some (Classical.choose h) else none

lemma pick_mem {X : Type*} {I : Finset X} {x : X} (h : pick I = some x) : x ∈ I := by
  unfold pick at h
  split_ifs at h with hI
  · cases h; exact Classical.choose_spec hI

lemma pick_some {X : Type*} {I : Finset X} (hI : I.Nonempty) : ∃ x, pick I = some x :=
  ⟨Classical.choose hI, by simp [pick, hI]⟩

/-- The `d + 1` transversals: positions are identified with `Fin d → Bool` through `e`. -/
def transv {d : ℕ} (e : Fin (2 ^ d) ≃ (Fin d → Bool)) (b : Fin (d + 1)) (π : Fin (2 ^ d)) : Bool :=
  Fin.cases true (fun j => !(e π j)) b

lemma transv_surj {d : ℕ} (e : Fin (2 ^ d) ≃ (Fin d → Bool)) (σ : Fin (d + 1) → Bool) :
    ∃ π c, ∀ b, (transv e b π = c ↔ σ b = true) := by
  refine ⟨e.symm (fun j => xor (σ 0) (σ j.succ)), σ 0, fun b => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) b
  · simp only [transv, Fin.cases_zero]
    cases σ 0 <;> simp
  · simp only [transv, Fin.cases_succ, Equiv.apply_symm_apply]
    cases σ 0 <;> cases σ j.succ <;> simp

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]

/-- The intersection selected by bit `b`. -/
def selI (F : ι → Finset X) {d : ℕ} (e : Fin (2 ^ d) ≃ (Fin d → Bool))
    (g : Fin (2 ^ d) × Bool → ι) (b : Fin (d + 1)) : Finset X :=
  Finset.univ.inf fun π => F (g (π, transv e b π))

/-- The incident `(b, π)`: the witness of bit `b` lies in the draw at the other side of `π`. -/
def incident (F : ι → Finset X) {d : ℕ} (e : Fin (2 ^ d) ≃ (Fin d → Bool))
    (g : Fin (2 ^ d) × Bool → ι) (b : Fin (d + 1)) (π : Fin (2 ^ d)) : Prop :=
  ∃ x, pick (selI F e g b) = some x ∧ x ∈ F (g (π, !transv e b π))

lemma no_incident_false (F : ι → Finset X) {d : ℕ} (hd : (Finset.univ.image F).vcDim ≤ d)
    (e : Fin (2 ^ d) ≃ (Fin d → Bool)) (g : Fin (2 ^ d) × Bool → ι)
    (hS : ∀ b, (selI F e g b).Nonempty) (hB : ∀ b π, ¬ incident F e g b π) : False := by
  choose x hx using fun b => pick_some (hS b)
  have hmem : ∀ b π c, x b ∈ F (g (π, c)) ↔ transv e b π = c := by
    intro b π c
    constructor
    · intro hxm
      by_contra hne
      have hc : c = !transv e b π := by
        cases c <;> cases h : transv e b π <;> simp_all
      exact hB b π ⟨x b, hx b, hc ▸ hxm⟩
    · rintro rfl
      exact (Finset.inf_le (f := fun π => F (g (π, transv e b π))) (Finset.mem_univ π))
        (pick_mem (hx b))
  have hinj : Function.Injective x := by
    intro b b' hbb'
    by_contra hne
    obtain ⟨π, c, hσ⟩ := transv_surj e (fun i => decide (i = b))
    have h1 : x b ∈ F (g (π, c)) := (hmem b π c).2 ((hσ b).2 (by simp))
    rw [hbb'] at h1
    have := (hσ b').1 ((hmem b' π c).1 h1)
    simp only [decide_eq_true_eq] at this
    exact hne this.symm
  set W : Finset X := Finset.univ.image x with hW
  have hcard : W.card = d + 1 := by
    rw [hW, Finset.card_image_of_injective _ hinj]; simp
  have hsh : (Finset.univ.image F).Shatters W := by
    intro T hT
    obtain ⟨π, c, hσ⟩ := transv_surj e (fun b => decide (x b ∈ T))
    refine ⟨F (g (π, c)), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    ext z
    simp only [hW, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨b, rfl⟩, hz⟩
      have := (hσ b).1 ((hmem b π c).1 hz)
      simpa using this
    · intro hz
      obtain ⟨b, rfl⟩ : ∃ b, x b = z := by
        have := hT hz
        simpa [hW] using this
      exact ⟨⟨b, rfl⟩, (hmem b π c).2 ((hσ b).2 (by simpa using hz))⟩
  have := hsh.card_le_vcDim
  omega

/-- **Intersection inequality**, with any bound `δ` on the point probabilities. -/
theorem intersection_inequality_of_le (F : ι → Finset X) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (d : ℕ) (hd : (Finset.univ.image F).vcDim ≤ d) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ x, ∑ i, w i * (if x ∈ F i then (1 : ℝ) else 0) ≤ δ) :
    (∑ f : Fin (2 ^ d) → ι, (∏ j, w (f j)) *
        (if (Finset.univ.inf fun j => F (f j)).Nonempty then (1 : ℝ) else 0)) ^ (2 ^ (2 ^ d))
      ≤ (d + 1) * 2 ^ d * δ := by
  classical
  have hcardP : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  let e : Fin (2 ^ d) ≃ (Fin d → Bool) := (Fintype.equivFinOfCardEq hcardP).symm
  set f : (Fin (2 ^ d) → ι) → ℝ :=
    fun x => if (Finset.univ.inf fun j => F (x j)).Nonempty then (1 : ℝ) else 0 with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => by simp only [hf]; split_ifs <;> norm_num
  have hf1 : ∀ x, f x ≤ 1 := fun x => by simp only [hf]; split_ifs <;> norm_num
  have hE : (∑ f' : Fin (2 ^ d) → ι, (∏ j, w (f' j)) *
        (if (Finset.univ.inf fun j => F (f' j)).Nonempty then (1 : ℝ) else 0)) = Ex w (2 ^ d) f := rfl
  rw [hE]
  refine le_trans (box_ge hw0 hw1 (2 ^ d) f hf0) ?_
  rw [box_flat]
  -- pointwise domination by the incidents
  have hpt : ∀ g : Fin (2 ^ d) × Bool → ι,
      ∏ t : Fin (2 ^ d) → Bool, f (fun i => g (i, t i)) ≤
        ∑ b : Fin (d + 1), ∑ π : Fin (2 ^ d),
          (if incident F e g b π then (1 : ℝ) else 0) := by
    intro g
    by_cases hB : ∃ b π, incident F e g b π
    · obtain ⟨b, π, h⟩ := hB
      calc ∏ t : Fin (2 ^ d) → Bool, f (fun i => g (i, t i)) ≤ 1 :=
            Finset.prod_le_one₀ (fun _ _ => hf0 _) (fun _ _ => hf1 _)
        _ = (if incident F e g b π then (1 : ℝ) else 0) := by simp [h]
        _ ≤ ∑ π' : Fin (2 ^ d), (if incident F e g b π' then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun π' => if incident F e g b π' then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ π)
        _ ≤ _ := Finset.single_le_sum
              (f := fun b' => ∑ π' : Fin (2 ^ d), (if incident F e g b' π' then (1 : ℝ) else 0))
              (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
              (Finset.mem_univ b)
    · push Not at hB
      have hzero : ∃ t : Fin (2 ^ d) → Bool, f (fun i => g (i, t i)) = 0 := by
        by_contra hall
        push Not at hall
        refine no_incident_false F hd e g (fun b => ?_) hB
        have := hall (fun π => transv e b π)
        simp only [hf, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
        exact this
      obtain ⟨t, ht⟩ := hzero
      rw [Finset.prod_eq_zero (Finset.mem_univ t) ht]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> norm_num
  calc ∑ g : Fin (2 ^ d) × Bool → ι, pw w g * ∏ t : Fin (2 ^ d) → Bool, f (fun i => g (i, t i))
      ≤ ∑ g : Fin (2 ^ d) × Bool → ι, pw w g * ∑ b : Fin (d + 1), ∑ π : Fin (2 ^ d),
          (if incident F e g b π then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hpt g) (pw_nonneg hw0 g)
    _ = ∑ b : Fin (d + 1), ∑ π : Fin (2 ^ d), ∑ g : Fin (2 ^ d) × Bool → ι,
          pw w g * (if incident F e g b π then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ b : Fin (d + 1), ∑ π : Fin (2 ^ d), δ := by
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun π _ => ?_
        have := prob_mem_le hw0 hw1 F (π, !transv e b π) (fun g => pick (selI F e g b))
          (fun g y => by
            congr 1
            unfold selI
            refine Finset.inf_congr rfl fun π' _ => ?_
            rw [Function.update_of_ne]
            intro h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, h2⟩ := h
            cases h' : transv e b π' <;> simp [h'] at h2) δ hδ hδ0
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun g _ => ?_)) this
        by_cases h : incident F e g b π
        · rw [ite_eq_left h, ite_eq_left (show ∃ x, pick (selI F e g b) = some x ∧
            x ∈ F (g (π, !transv e b π)) from h)]
        · rw [ite_eq_right h, ite_eq_right (show ¬ ∃ x, pick (selI F e g b) = some x ∧
            x ∈ F (g (π, !transv e b π)) from h)]
    _ = (d + 1) * 2 ^ d * δ := by simp; ring

/-- **Intersection inequality** (PROOF.md): for a finite family of VC dimension at most `d`
with any probability law `w` on its members, and `r = 2 ^ d` independent draws,
`p ^ (2 ^ r) ≤ (d + 1) r δ`, where `p` is the probability that the `r` draws intersect and
`δ` the largest point probability (`0` on an empty ground set). -/
theorem intersection_inequality (F : ι → Finset X) (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (d : ℕ) (hd : (Finset.univ.image F).vcDim ≤ d) :
    (∑ f : Fin (2 ^ d) → ι, (∏ j, w (f j)) *
        (if (Finset.univ.inf fun j => F (f j)).Nonempty then (1 : ℝ) else 0)) ^ (2 ^ (2 ^ d))
      ≤ (d + 1) * 2 ^ d * ⨆ x : X, ∑ i, w i * (if x ∈ F i then (1 : ℝ) else 0) := by
  refine intersection_inequality_of_le F w hw0 hw1 d hd _ ?_ ?_
  · apply Real.iSup_nonneg
    intro x
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (by split_ifs <;> norm_num)
  · intro x
    exact le_ciSup (f := fun x : X => ∑ i, w i * (if x ∈ F i then (1 : ℝ) else 0))
      (Set.finite_range _).bddAbove x

end Intersection

/-! ## Fractional Helly order -/

lemma mem_finset_inf {X α : Type*} [Fintype X] [DecidableEq X] (s : Finset α) (A : α → Finset X)
    (x : X) : x ∈ s.inf A ↔ ∀ i ∈ s, x ∈ A i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => simp [Finset.inf_insert, ih]

section Helly

/-- `k` is a universal fractional Helly order for primal VC dimension at most `d`: for each
`α > 0` there is `β > 0` such that whenever at least an `α` fraction of the `k`-subsets of a
family of `n ≥ k` sets (on a finite ground set) intersect, some point lies in at least `β n`
of the sets. -/
def FracHellyOrder (d k : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ β : ℝ, 0 < β ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (n : ℕ) (A : Fin n → Finset X),
      k ≤ n → (Finset.univ.image A).vcDim ≤ d →
      α * (n.choose k : ℝ) ≤
        (((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun S => (S.inf A).Nonempty)).card →
      ∃ x : X, β * n ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => x ∈ A i)).card

lemma pow_le_choose_mul_pow {n k : ℕ} (hk : k ≤ n) : n ^ k ≤ n.choose k * k ^ k := by
  have hterm : ∀ i ∈ Finset.range k, n * (k - i) ≤ (n - i) * k := by
    intro i hi
    have hi : i < k := Finset.mem_range.mp hi
    zify [hi.le, hi.le.trans hk]
    nlinarith
  have h1 : n ^ k * k.factorial ≤ n.descFactorial k * k ^ k := by
    have a : n ^ k * k.factorial = ∏ i ∈ Finset.range k, n * (k - i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    have b : n.descFactorial k * k ^ k = ∏ i ∈ Finset.range k, (n - i) * k := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← Nat.descFactorial_eq_prod_range]
    rw [a, b]
    exact Finset.prod_le_prod hterm
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have hf : 0 < k.factorial := Nat.factorial_pos k
  have : k.factorial * n ^ k ≤ k.factorial * (n.choose k * k ^ k) := by
    calc k.factorial * n ^ k = n ^ k * k.factorial := by ring
      _ ≤ k.factorial * n.choose k * k ^ k := h1
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left this hf

lemma count_good_tuples {X : Type*} [Fintype X] [DecidableEq X] {n r : ℕ} (A : Fin n → Finset X) :
    r.factorial * (((Finset.univ : Finset (Fin n)).powersetCard r).filter
        (fun S => (S.inf A).Nonempty)).card
      ≤ (Finset.univ.filter
          (fun f : Fin r → Fin n => (Finset.univ.inf fun j => A (f j)).Nonempty)).card := by
  set G := ((Finset.univ : Finset (Fin n)).powersetCard r).filter
    (fun S => (S.inf A).Nonempty) with hG
  set Tg := Finset.univ.filter
    (fun f : Fin r → Fin n => (Finset.univ.inf fun j => A (f j)).Nonempty) with hTg
  have hcard : (G ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin r)))).card = G.card * r.factorial := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hc : ∀ p : (G ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin r))) : Finset _),
      p.1.1.card = r := by
    intro p
    have := p.2
    simp only [hG, Finset.mem_product, Finset.mem_filter, Finset.mem_powersetCard] at this
    exact this.1.1.2
  have hne : ∀ p : (G ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin r))) : Finset _),
      (p.1.1.inf A).Nonempty := by
    intro p
    have := p.2
    simp only [hG, Finset.mem_product, Finset.mem_filter] at this
    exact this.1.2
  let φ : (G ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin r))) : Finset _) → (Tg : Finset _) :=
    fun p => ⟨fun j => (p.1.1.orderEmbOfFin (hc p)) (p.1.2 j), by
      simp only [hTg, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨x, hx⟩ := hne p
      refine ⟨x, ?_⟩
      rw [mem_finset_inf] at hx ⊢
      intro j _
      exact hx _ (Finset.orderEmbOfFin_mem _ _ _)⟩
  have hrange : ∀ (S : Finset (Fin n)) (h : S.card = r) (σ : Equiv.Perm (Fin r)) (x : Fin n),
      x ∈ S ↔ ∃ j, S.orderEmbOfFin h (σ j) = x := by
    intro S h σ x
    constructor
    · intro hx
      have : x ∈ Set.range (S.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, hi⟩ := this
      exact ⟨σ.symm i, by simpa using hi⟩
    · rintro ⟨j, rfl⟩
      exact Finset.orderEmbOfFin_mem _ _ _
  have hinj : Function.Injective φ := by
    rintro ⟨⟨S, σ⟩, hp⟩ ⟨⟨S', σ'⟩, hp'⟩ heq
    simp only [φ, Subtype.mk.injEq] at heq
    have hSS : S = S' := by
      ext x
      rw [hrange S (hc ⟨_, hp⟩) σ x, hrange S' (hc ⟨_, hp'⟩) σ' x]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j, (congrFun heq j).symm.trans hj⟩
      · rintro ⟨j, hj⟩; exact ⟨j, (congrFun heq j).trans hj⟩
    subst hSS
    have hσ : σ = σ' := by
      ext j
      have := congrFun heq j
      exact congrArg Fin.val ((S.orderEmbOfFin _).injective this)
    subst hσ
    rfl
  have := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_coe] at this
  rw [mul_comm, ← hcard]
  exact this

/-- **Fractional Helly theorem with order `r = 2 ^ d`** (PROOF.md, "Why the order is sharp"),
with the explicit constant `β = (α r! / r ^ r) ^ (2 ^ r) / ((d + 1) r)`. -/
theorem frac_helly_explicit (d : ℕ) (α : ℝ) (hα : 0 < α) {X : Type*} [Fintype X] [DecidableEq X]
    (n : ℕ) (A : Fin n → Finset X) (hn : 2 ^ d ≤ n) (hd : (Finset.univ.image A).vcDim ≤ d)
    (hfrac : α * (n.choose (2 ^ d) : ℝ) ≤
      (((Finset.univ : Finset (Fin n)).powersetCard (2 ^ d)).filter
        (fun S => (S.inf A).Nonempty)).card) :
    ∃ x : X, ((α * (2 ^ d).factorial / (2 ^ d) ^ (2 ^ d)) ^ (2 ^ (2 ^ d)) / ((d + 1) * 2 ^ d))
        * n ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => x ∈ A i)).card := by
  classical
  set r := 2 ^ d with hr
  have hr1 : 1 ≤ r := Nat.one_le_two_pow
  have hnpos : 0 < n := lt_of_lt_of_le hr1 hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  set G := ((Finset.univ : Finset (Fin n)).powersetCard r).filter
    (fun S => (S.inf A).Nonempty) with hG
  set Tg := Finset.univ.filter
    (fun f : Fin r → Fin n => (Finset.univ.inf fun j => A (f j)).Nonempty) with hTg
  have hchoose : 0 < n.choose r := Nat.choose_pos hn
  -- nonempty ground set
  have hX : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    have hG0 : G.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S _ hS
      obtain ⟨x, _⟩ := hS
      exact hX.false x
    rw [hG0] at hfrac
    have : (0 : ℝ) < α * n.choose r := mul_pos hα (by exact_mod_cast hchoose)
    push_cast at hfrac
    linarith
  set cnt : X → ℝ := fun x => ((Finset.univ : Finset (Fin n)).filter (fun i => x ∈ A i)).card
    with hcnt
  obtain ⟨x0, hx0⟩ := Finite.exists_max cnt
  refine ⟨x0, ?_⟩
  set w : Fin n → ℝ := fun _ => 1 / n with hw
  have hw0 : ∀ i, 0 ≤ w i := fun _ => by positivity
  have hw1 : ∑ i, w i = 1 := by
    simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hpt : ∀ x, ∑ i, w i * (if x ∈ A i then (1 : ℝ) else 0) = cnt x / n := by
    intro x
    simp only [hw, hcnt, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hδ0 : 0 ≤ cnt x0 / n := by positivity
  have hineq := intersection_inequality_of_le A w hw0 hw1 d hd (cnt x0 / n) hδ0
    (fun x => by rw [hpt]; exact div_le_div_of_nonneg_right (hx0 x) hnR.le)
  set p := ∑ f : Fin r → Fin n, (∏ j, w (f j)) *
      (if (Finset.univ.inf fun j => A (f j)).Nonempty then (1 : ℝ) else 0) with hp
  have hpval : p = (1 / n) ^ r * Tg.card := by
    simp only [hp, hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_ite, mul_one,
      mul_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hTg]
    ring
  have hTgG : (r.factorial : ℝ) * G.card ≤ Tg.card := by
    exact_mod_cast count_good_tuples (r := r) A
  have hchooseR : (n : ℝ) ^ r ≤ n.choose r * (r : ℝ) ^ r := by
    exact_mod_cast pow_le_choose_mul_pow hn
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr1
  have hlow : α * r.factorial / (r : ℝ) ^ r ≤ p := by
    rw [hpval]
    have h1 : α * r.factorial * n.choose r ≤ Tg.card := by
      calc α * r.factorial * n.choose r = r.factorial * (α * n.choose r) := by ring
        _ ≤ r.factorial * G.card := by
            exact mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ ≤ Tg.card := hTgG
    rw [div_le_iff₀ (by positivity)]
    have hnr : (0 : ℝ) < (n : ℝ) ^ r := by positivity
    calc α * r.factorial = α * r.factorial * ((n : ℝ) ^ r * (1 / n) ^ r) := by
          rw [← mul_pow, mul_one_div_cancel hnR.ne', one_pow, mul_one]
      _ ≤ α * r.factorial * (n.choose r * (r : ℝ) ^ r * (1 / n) ^ r) := by
          gcongr
      _ = (α * r.factorial * n.choose r) * (1 / n) ^ r * (r : ℝ) ^ r := by ring
      _ ≤ Tg.card * (1 / n) ^ r * (r : ℝ) ^ r := by gcongr
      _ = _ := by ring
  have hpow : (α * r.factorial / (r : ℝ) ^ r) ^ (2 ^ r) ≤ p ^ (2 ^ r) :=
    pow_le_pow_left₀ (by positivity) hlow _
  have hD : (0 : ℝ) < (d + 1) * 2 ^ d := by positivity
  have hrcast : ((2 : ℝ) ^ d) = (r : ℝ) := by rw [hr]; push_cast; ring
  have key : (α * r.factorial / (r : ℝ) ^ r) ^ (2 ^ r) / ((d + 1) * 2 ^ d) ≤ cnt x0 / n := by
    rw [div_le_iff₀ hD]
    calc _ ≤ p ^ (2 ^ r) := hpow
      _ ≤ (d + 1) * 2 ^ d * (cnt x0 / n) := hineq
      _ = _ := by ring
  have : ((α * r.factorial / (r : ℝ) ^ r) ^ (2 ^ r) / ((d + 1) * 2 ^ d)) * n ≤ cnt x0 := by
    have := mul_le_mul_of_nonneg_right key hnR.le
    rwa [div_mul_cancel₀ _ hnR.ne'] at this
  simpa [hrcast, hcnt] using this

/-- Order `2 ^ d` is a universal fractional Helly order for primal VC dimension `≤ d`. -/
theorem fracHellyOrder_two_pow (d : ℕ) : FracHellyOrder d (2 ^ d) := by
  intro α hα
  refine ⟨(α * (2 ^ d).factorial / (2 ^ d) ^ (2 ^ d)) ^ (2 ^ (2 ^ d)) / ((d + 1) * 2 ^ d),
    by positivity, ?_⟩
  intro X _ _ n A hn hd hfrac
  exact frac_helly_explicit d α hα n A hn hd hfrac

/-! ### The membership example -/

/-- The sharpness example: the ground set is all subsets of `Fin N` (only those of size at most
`q` are ever covered), and set `i` consists of the subsets of size at most `q` containing `i`. -/
def memb (N q : ℕ) (i : Fin N) : Finset (Finset (Fin N)) :=
  Finset.univ.filter (fun P => P.card ≤ q ∧ i ∈ P)

/-- Core counting: a shattered set `W` of points forces every point of `W` to contain
`2 ^ (|W| - 1)` indices. -/
lemma memb_shatter_core {N q : ℕ} (W : Finset (Finset (Fin N))) (P : Finset (Fin N))
    (hP : P ∈ W) (h : ∀ T ⊆ W, ∃ i : Fin N, ∀ Q ∈ W, (Q.card ≤ q ∧ i ∈ Q) ↔ Q ∈ T) :
    2 ^ (W.card - 1) ≤ q := by
  classical
  let g : Finset (Finset (Fin N)) → Fin N := fun T =>
    if hT : T ⊆ W then Classical.choose (h T hT) else Classical.choose (h W subset_rfl)
  have hg : ∀ T, T ⊆ W → ∀ Q ∈ W, (Q.card ≤ q ∧ g T ∈ Q) ↔ Q ∈ T := by
    intro T hT
    simp only [g, hT, ↓reduceDIte]
    exact Classical.choose_spec (h T hT)
  have hsub : ∀ U ∈ (W.erase P).powerset, insert P U ⊆ W := by
    intro U hU
    rw [Finset.mem_powerset] at hU
    exact Finset.insert_subset hP (hU.trans (Finset.erase_subset _ _))
  have hmaps : ∀ U ∈ (W.erase P).powerset, g (insert P U) ∈ P := by
    intro U hU
    exact ((hg _ (hsub U hU) P hP).2 (Finset.mem_insert_self _ _)).2
  have hinj : Set.InjOn (fun U => g (insert P U)) ((W.erase P).powerset : Set _) := by
    intro U1 hU1 U2 hU2 heq
    simp only at heq
    have hT : insert P U1 = insert P U2 := by
      ext Q
      constructor
      · intro hQ
        have hQW := hsub U1 hU1 hQ
        rw [← hg _ (hsub U2 hU2) Q hQW, ← heq]
        exact (hg _ (hsub U1 hU1) Q hQW).2 hQ
      · intro hQ
        have hQW := hsub U2 hU2 hQ
        rw [← hg _ (hsub U1 hU1) Q hQW, heq]
        exact (hg _ (hsub U2 hU2) Q hQW).2 hQ
    have hP1 : P ∉ U1 := fun hm => by
      have := Finset.mem_powerset.mp hU1 hm; simp at this
    have hP2 : P ∉ U2 := fun hm => by
      have := Finset.mem_powerset.mp hU2 hm; simp at this
    rw [← Finset.erase_insert hP1, hT, Finset.erase_insert hP2]
  have hc1 := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_powerset, Finset.card_erase_of_mem hP] at hc1
  have hPq : P.card ≤ q :=
    ((hg _ (hsub ∅ (Finset.empty_mem_powerset _)) P hP).2 (Finset.mem_insert_self _ _)).1
  omega

/-- The membership family has primal VC dimension at most `d` when `q = 2 ^ d - 1`. -/
theorem memb_vcDim_le (N d : ℕ) : (Finset.univ.image (memb N (2 ^ d - 1))).vcDim ≤ d := by
  classical
  unfold Finset.vcDim
  refine Finset.sup_le fun W hW => ?_
  rw [Finset.mem_shatterer] at hW
  rcases W.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
  · simp
  have := memb_shatter_core (q := 2 ^ d - 1) W P hP (fun T hT => by
    obtain ⟨u, hu, hWu⟩ := hW hT
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨i, fun Q hQ => ?_⟩
    rw [← hWu, Finset.mem_inter]
    simp [memb, hQ])
  have h2 : 2 ^ (W.card - 1) < 2 ^ d := by
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
  have : 0 < W.card := Finset.card_pos.mpr ⟨P, hP⟩
  omega

/-- For `N ≥ 2 ^ d` the membership family has primal VC dimension exactly `d`. -/
theorem memb_vcDim_eq (N d : ℕ) (hN : 2 ^ d ≤ N) :
    (Finset.univ.image (memb N (2 ^ d - 1))).vcDim = d := by
  classical
  refine le_antisymm (memb_vcDim_le N d) ?_
  have hcard : Fintype.card (Finset (Fin d)) ≤ Fintype.card (Fin N) := by
    simpa [Fintype.card_finset] using hN
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let Pt : Fin d → Finset (Fin N) := fun j =>
    (Finset.univ.filter (fun B : Finset (Fin d) => j ∈ B)).map emb
  have hPtcard : ∀ j, (Pt j).card ≤ 2 ^ d - 1 := by
    intro j
    have : (Finset.univ.filter (fun B : Finset (Fin d) => j ∈ B)).card <
        (Finset.univ : Finset (Finset (Fin d))).card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨∅, Finset.mem_univ _, by simp⟩)
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
    simp only [Pt, Finset.card_map]
    omega
  have hmemPt : ∀ j (B : Finset (Fin d)), emb B ∈ Pt j ↔ j ∈ B := by
    intro j B
    simp [Pt]
  have hPtinj : Function.Injective Pt := by
    intro j j' hjj'
    have := (hmemPt j {j}).2 (Finset.mem_singleton_self j)
    rw [hjj', hmemPt] at this
    exact (Finset.mem_singleton.mp this).symm
  set W := Finset.univ.image Pt with hW
  have hWcard : W.card = d := by
    rw [hW, Finset.card_image_of_injective _ hPtinj, Finset.card_univ, Fintype.card_fin]
  have hsh : (Finset.univ.image (memb N (2 ^ d - 1))).Shatters W := by
    intro T hT
    let J : Finset (Fin d) := Finset.univ.filter (fun j => Pt j ∈ T)
    refine ⟨memb N (2 ^ d - 1) (emb J), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    ext Q
    simp only [hW, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hQ⟩
      simp only [memb, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      have := (hmemPt j J).1 hQ.2
      simpa [J] using this
    · intro hQ
      obtain ⟨j, rfl⟩ : ∃ j, Pt j = Q := by
        have := hT hQ
        simpa [hW] using this
      refine ⟨⟨j, rfl⟩, ?_⟩
      simp only [memb, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hPtcard j, (hmemPt j J).2 (by simpa [J] using hQ)⟩
  have := hsh.card_le_vcDim
  omega

/-- In the membership family every `k ≤ q` of the sets intersect. -/
lemma memb_inter_nonempty (N q : ℕ) (S : Finset (Fin N)) (hS : S.card ≤ q) :
    (S.inf (memb N q)).Nonempty :=
  ⟨S, (mem_finset_inf _ _ _).2 fun i hi => by simp [memb, hS, hi]⟩

/-- In the membership family every point lies in at most `q` of the sets. -/
lemma memb_depth (N q : ℕ) (P : Finset (Fin N)) :
    ((Finset.univ : Finset (Fin N)).filter (fun i => P ∈ memb N q i)).card ≤ q := by
  by_cases hP : P.card ≤ q
  · calc _ ≤ P.card := Finset.card_le_card fun i hi => by
            simp only [memb, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact hi.2
      _ ≤ q := hP
  · have : (Finset.univ : Finset (Fin N)).filter (fun i => P ∈ memb N q i) = ∅ := by
      ext i; simp [memb, hP]
    rw [this]; simp

/-- No order `k < 2 ^ d` is a universal fractional Helly order. -/
theorem not_fracHellyOrder (d k : ℕ) (hk : k < 2 ^ d) : ¬ FracHellyOrder d k := by
  intro H
  obtain ⟨β, hβ, hH⟩ := H 1 one_pos
  set q := 2 ^ d - 1 with hq
  set N := k + ⌈(q : ℝ) / β⌉₊ + 1 with hN
  have hkN : k ≤ N := by omega
  have hfrac : (1 : ℝ) * (N.choose k : ℝ) ≤
      (((Finset.univ : Finset (Fin N)).powersetCard k).filter
        (fun S => (S.inf (memb N q)).Nonempty)).card := by
    rw [Finset.filter_true_of_mem (fun S hS => memb_inter_nonempty N q S (by
      rw [(Finset.mem_powersetCard.mp hS).2]; omega))]
    simp [Finset.card_powersetCard]
  obtain ⟨x, hx⟩ := hH (Finset (Fin N)) N (memb N q) hkN (memb_vcDim_le N d) hfrac
  have h1 : (((Finset.univ : Finset (Fin N)).filter (fun i => x ∈ memb N q i)).card : ℝ) ≤ q := by
    exact_mod_cast memb_depth N q x
  have h2 : (q : ℝ) / β < N := by
    have := Nat.le_ceil ((q : ℝ) / β)
    rw [hN]; push_cast; linarith
  have h3 : (q : ℝ) < β * N := by
    rw [div_lt_iff₀ hβ] at h2; linarith
  linarith

/-- **The sharp fractional Helly order is `2 ^ d`** for primal VC dimension at most `d`. -/
theorem fracHelly_order_sharp (d : ℕ) :
    FracHellyOrder d (2 ^ d) ∧ ∀ k, k < 2 ^ d → ¬ FracHellyOrder d k :=
  ⟨fracHellyOrder_two_pow d, fun k hk => not_fracHellyOrder d k hk⟩

/-! ### Arbitrary ground sets -/

/-- Primal VC dimension at most `d` for an indexed family of sets on an arbitrary type. -/
def SetVCDimLE {X : Type*} {n : ℕ} (A : Fin n → Set X) (d : ℕ) : Prop :=
  ∀ W : Finset X, (∀ T ⊆ W, ∃ i, ∀ x ∈ W, x ∈ A i ↔ x ∈ T) → W.card ≤ d

open Classical in
/-- Universal fractional Helly order `k` for primal VC dimension at most `d`, over families of
`n ≥ k` sets on **arbitrary** ground sets. -/
def FracHellyOrderGen (d k : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ β : ℝ, 0 < β ∧
    ∀ (X : Type) (n : ℕ) (A : Fin n → Set X), k ≤ n → SetVCDimLE A d →
      α * (n.choose k : ℝ) ≤
        (((Finset.univ : Finset (Fin n)).powersetCard k).filter
          (fun S => (⋂ i ∈ S, A i).Nonempty)).card →
      ∃ x : X, β * n ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => x ∈ A i)).card

/-- Reduction to finite ground sets: keep one point of each realized membership pattern. -/
theorem fracHellyOrderGen_of_finite (d k : ℕ) (H : FracHellyOrder d k) :
    FracHellyOrderGen d k := by
  classical
  intro α hα
  obtain ⟨β, hβ, hH⟩ := H α hα
  refine ⟨β, hβ, fun X n A hk hVC hfrac => ?_⟩
  let pat : X → (Fin n → Bool) := fun x i => decide (x ∈ A i)
  let Y := {p : Fin n → Bool // ∃ x, pat x = p}
  let rep : Y → X := fun p => Classical.choose p.2
  have hrep : ∀ p : Y, pat (rep p) = p.1 := fun p => Classical.choose_spec p.2
  have hrep_mem : ∀ (p : Y) i, rep p ∈ A i ↔ p.1 i = true := by
    intro p i
    rw [← hrep p]
    simp [pat]
  let A' : Fin n → Finset Y := fun i => Finset.univ.filter (fun p => p.1 i = true)
  have hA' : ∀ p i, p ∈ A' i ↔ rep p ∈ A i := by
    intro p i; simp [A', hrep_mem]
  have hrep_inj : Function.Injective rep := by
    intro p q h
    apply Subtype.ext
    rw [← hrep p, ← hrep q, h]
  -- VC dimension
  have hvc : (Finset.univ.image A').vcDim ≤ d := by
    unfold Finset.vcDim
    refine Finset.sup_le fun W' hW' => ?_
    rw [Finset.mem_shatterer] at hW'
    rw [← Finset.card_image_of_injective W' hrep_inj]
    refine hVC _ fun T hT => ?_
    obtain ⟨u, hu, hWu⟩ := hW' (show W'.filter (fun p => rep p ∈ T) ⊆ W' from
      Finset.filter_subset _ _)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨i, fun x hx => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have := congrArg (fun Z => p ∈ Z) hWu
    simp only [Finset.mem_inter, Finset.mem_filter, hp, true_and, eq_iff_iff] at this
    rw [← hA']
    exact this
  -- intersections and depths transfer
  have hinter : ∀ S : Finset (Fin n), (⋂ i ∈ S, A i).Nonempty → (S.inf A').Nonempty := by
    rintro S ⟨x, hx⟩
    refine ⟨⟨pat x, x, rfl⟩, (mem_finset_inf _ _ _).2 fun i hi => ?_⟩
    simp only [Set.mem_iInter] at hx
    simp [A', pat, hx i hi]
  have hfrac' : α * (n.choose k : ℝ) ≤
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun S => (S.inf A').Nonempty)).card := by
    refine le_trans hfrac ?_
    exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun S _ h => hinter S h)
  obtain ⟨p, hp⟩ := hH Y n A' hk hvc hfrac'
  refine ⟨rep p, le_trans hp (le_of_eq ?_)⟩
  congr 2
  ext i
  simp [hA']

/-- Conversely, an order valid for arbitrary ground sets is valid for finite ones. -/
theorem fracHellyOrder_of_gen (d k : ℕ) (H : FracHellyOrderGen d k) : FracHellyOrder d k := by
  classical
  intro α hα
  obtain ⟨β, hβ, hH⟩ := H α hα
  refine ⟨β, hβ, fun X _ _ n A hk hvc hfrac => ?_⟩
  have hVC : SetVCDimLE (fun i => (A i : Set X)) d := by
    intro W hW
    refine le_trans (Finset.Shatters.card_le_vcDim fun T hT => ?_) hvc
    obtain ⟨i, hi⟩ := hW T hT
    refine ⟨A i, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxW, hxA⟩; exact (hi x hxW).1 hxA
    · intro hxT; exact ⟨hT hxT, (hi x (hT hxT)).2 hxT⟩
  have hfrac' : α * (n.choose k : ℝ) ≤
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun S => (⋂ i ∈ S, (A i : Set X)).Nonempty)).card := by
    refine le_trans hfrac (le_of_eq ?_)
    congr 2
    ext S
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, x, hx⟩
      exact ⟨h1, x, by simpa using (mem_finset_inf _ _ _).1 hx⟩
    · rintro ⟨h1, x, hx⟩
      refine ⟨h1, x, (mem_finset_inf _ _ _).2 fun i hi => ?_⟩
      simp only [Set.mem_iInter] at hx
      exact hx i hi
  obtain ⟨x, hx⟩ := hH X n (fun i => (A i : Set X)) hk hVC hfrac'
  exact ⟨x, by simpa using hx⟩

/-- **The sharp universal fractional Helly order is `2 ^ d`** (arbitrary ground sets). -/
theorem fracHellyGen_order_sharp (d : ℕ) :
    FracHellyOrderGen d (2 ^ d) ∧ ∀ k, k < 2 ^ d → ¬ FracHellyOrderGen d k :=
  ⟨fracHellyOrderGen_of_finite d _ (fracHellyOrder_two_pow d),
    fun k hk H => not_fracHellyOrder d k hk (fracHellyOrder_of_gen d k H)⟩

end Helly

/-! ## The universal voting problem -/

section Voting

variable {Ω C : Type*}

/-- The binary class `{c i : i ∈ C}` on the domain `Ω` has VC dimension at most `d`: no finite
set of more than `d` inputs is shattered. -/
def VCDimLE (c : C → Ω → Bool) (d : ℕ) : Prop :=
  ∀ W : Finset Ω, (∀ T ⊆ W, ∃ i, ∀ x ∈ W, c i x = true ↔ x ∈ T) → W.card ≤ d

/-- `i` is the first extension, in the strict well-order `lt` of the class, of the labeling
`ℓ` of the probe set `U`. -/
def IsFirstExt (lt : C → C → Prop) (c : C → Ω → Bool) (U : Finset Ω) (ℓ : Ω → Bool) (i : C) :
    Prop :=
  (∀ x ∈ U, c i x = ℓ x) ∧ ∀ j, lt j i → ¬ ∀ x ∈ U, c j x = ℓ x

/-- A voter specified by the probe set `U`: the first extension of some realizable labeling
of `U`. -/
def IsVoter (lt : C → C → Prop) (c : C → Ω → Bool) (U : Finset Ω) (i : C) : Prop :=
  ∃ ℓ : Ω → Bool, IsFirstExt lt c U ℓ i

/-- An admissible vote: at most `s` distinct voters specified by `U`, with nonnegative weights
summing to one. -/
def AdmissibleVote (lt : C → C → Prop) (c : C → Ω → Bool) (U : Finset Ω) (s : ℕ) (V : Finset C)
    (a : C → ℝ) : Prop :=
  V.card ≤ s ∧ (∀ i ∈ V, IsVoter lt c U i) ∧ (∀ i ∈ V, 0 ≤ a i) ∧ ∑ i ∈ V, a i = 1

/-- The error of the vote `(V, a)` at the input `x`: the total weight disagreeing with `y x`. -/
def voteErr (c : C → Ω → Bool) (y : Ω → Bool) (V : Finset C) (a : C → ℝ) (x : Ω) : ℝ :=
  ∑ i ∈ V.filter (fun i => c i x ≠ y x), a i

/-- Averaging: some `k` elements carry at least a `k / |V|` fraction of the total weight. -/
lemma exists_heavy_subset (a : C → ℝ) (k : ℕ) :
    ∀ n (V : Finset C), V.card = n → k ≤ n → (∀ i ∈ V, 0 ≤ a i) →
      ∃ P ⊆ V, P.card = k ∧ (k : ℝ) * ∑ i ∈ V, a i ≤ n * ∑ i ∈ P, a i := by
  classical
  intro n
  induction n with
  | zero =>
    intro V hV hk _
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ n ih =>
    intro V hV hk ha
    by_cases hkn : k = n + 1
    · subst hkn
      exact ⟨V, subset_rfl, hV, le_rfl⟩
    have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image V a hVne
    have hV' : (V.erase i0).card = n := by rw [Finset.card_erase_of_mem hi0, hV]; rfl
    obtain ⟨P, hPV, hPk, hP⟩ := ih (V.erase i0) hV' (by omega)
      (fun i hi => ha i (Finset.mem_of_mem_erase hi))
    refine ⟨P, hPV.trans (Finset.erase_subset _ _), hPk, ?_⟩
    have hsum : ∑ i ∈ V, a i = a i0 + ∑ i ∈ V.erase i0, a i :=
      (Finset.add_sum_erase V a hi0).symm
    have hPmin : (k : ℝ) * a i0 ≤ ∑ i ∈ P, a i := by
      have := Finset.card_nsmul_le_sum P a (a i0)
        (fun i hi => hmin i (Finset.mem_of_mem_erase (hPV hi)))
      rw [nsmul_eq_mul, hPk] at this
      exact this
    have hPnn : 0 ≤ ∑ i ∈ P, a i :=
      Finset.sum_nonneg fun i hi => ha i (Finset.mem_of_mem_erase (hPV hi))
    rw [hsum]
    push_cast
    nlinarith

/-! ### Lower bound -/

/-- The membership class: concept `i` labels a point `P ⊆ Fin N` positive iff
`|P| ≤ 2 ^ d - 1` and `i ∈ P`. -/
def membClass (N d : ℕ) (i : Fin N) (P : Finset (Fin N)) : Bool :=
  decide (P.card ≤ 2 ^ d - 1 ∧ i ∈ P)

theorem membClass_vcDimLE (N d : ℕ) : VCDimLE (membClass N d) d := by
  intro W hW
  rcases W.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
  · simp
  have := memb_shatter_core (q := 2 ^ d - 1) W P hP (fun T hT => by
    obtain ⟨i, hi⟩ := hW T hT
    refine ⟨i, fun Q hQ => ?_⟩
    rw [← hi Q hQ]
    simp [membClass])
  have h2 : 2 ^ (W.card - 1) < 2 ^ d := by
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
  have : 0 < W.card := Finset.card_pos.mpr ⟨P, hP⟩
  omega

theorem membClass_injective (N d : ℕ) (hd : 1 ≤ d) : Function.Injective (membClass N d) := by
  intro i i' h
  have h1 := congrFun h {i}
  have hq : 1 ≤ 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  simp [membClass, hq] at h1
  exact h1.symm

/-- **Voting lower bound** (PROOF.md, "Lower bound").  For every `d ≥ 1`, vote size `s ≥ 1` and
proposed probe budget `M`, there is a class of VC dimension at most `d` (the membership class,
with distinct concepts) such that for **every** well-order of it there is a finite realizable
sample on which every admissible vote with at most `M` probes has error at least
`min 1 ((2 ^ d - 1) / s)` at some sample point. -/
theorem voting_lower (d s M : ℕ) (hd : 1 ≤ d) (hs : 1 ≤ s) :
    ∃ N : ℕ, 2 ^ d ≤ N ∧ VCDimLE (membClass N d) d ∧ Function.Injective (membClass N d) ∧
      ∀ (lt : Fin N → Fin N → Prop) [IsWellOrder (Fin N) lt],
        ∃ (S : Finset (Finset (Fin N))) (y : Finset (Fin N) → Bool),
          (∃ i, ∀ x ∈ S, membClass N d i x = y x) ∧
          ∀ U ⊆ S, U.card ≤ M → ∀ (V : Finset (Fin N)) (a : Fin N → ℝ),
            AdmissibleVote lt (membClass N d) U s V a →
            ∃ x ∈ S, min 1 (((2 : ℝ) ^ d - 1) / s) ≤ voteErr (membClass N d) y V a x := by
  classical
  set q := 2 ^ d - 1 with hq
  obtain ⟨N, hN⟩ : ∃ N, N = M * q + 2 + 2 ^ d := ⟨_, rfl⟩
  have h2d : 2 ^ d ≤ N := by rw [hN]; exact Nat.le_add_left _ _
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine ⟨N, h2d, membClass_vcDimLE _ d, membClass_injective _ d hd, ?_⟩
  intro lt _
  -- the last element of the order
  have : IsTrans (Fin N) (flip lt) := ⟨fun a b c h1 h2 => _root_.trans_of lt h2 h1⟩
  have : Std.Irrefl (flip lt) := ⟨fun a => irrefl_of lt a⟩
  have hwf := Finite.wellFounded_of_trans_of_irrefl (flip lt)
  have hNe : (Set.univ : Set (Fin N)).Nonempty := ⟨⟨0, by omega⟩, trivial⟩
  set jmax := hwf.min Set.univ hNe with hjmax
  have hmax : ∀ i, i ≠ jmax → lt i jmax := by
    intro i hi
    rcases trichotomous_of lt i jmax with h | h | h
    · exact h
    · exact absurd h hi
    · exact absurd h (hwf.not_lt_min Set.univ (Set.mem_univ i))
  refine ⟨Finset.univ.filter (fun P : Finset (Fin N) => P.card ≤ q ∧ jmax ∉ P), fun _ => false,
    ⟨jmax, fun x hx => ?_⟩, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [membClass, hx.2]
  intro U hU hUM V a hadm
  obtain ⟨hVs, hVvot, ha0, ha1⟩ := hadm
  -- the last concept is not a voter
  have hjV : jmax ∉ V := by
    intro hj
    obtain ⟨ℓ, hagree, hfirst⟩ := hVvot jmax hj
    have hcov : (U.biUnion id).card ≤ M * q := by
      calc (U.biUnion id).card ≤ ∑ P ∈ U, (id P).card := Finset.card_biUnion_le
        _ ≤ ∑ P ∈ U, q := Finset.sum_le_sum fun P hP => by
            have := hU hP
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact this.1
        _ = U.card * q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ M * q := Nat.mul_le_mul_right _ hUM
    have hex : ∃ i0, i0 ∉ insert jmax (U.biUnion id) := by
      by_contra hall
      push Not at hall
      have : (Finset.univ : Finset (Fin N)) ⊆ insert jmax (U.biUnion id) := fun i _ => hall i
      have := Finset.card_le_card this
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := Finset.card_insert_le jmax (U.biUnion id)
      omega
    obtain ⟨i0, hi0⟩ := hex
    rw [Finset.mem_insert, not_or] at hi0
    refine hfirst i0 (hmax i0 hi0.1) fun x hx => ?_
    rw [← hagree x hx]
    have hxS := hU hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxS
    have : i0 ∉ x := fun h => hi0.2 (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
    simp [membClass, hxS.2, this]
  -- a heavy point
  set k := min V.card q with hk
  obtain ⟨P, hPV, hPk, hPw⟩ := exists_heavy_subset a k V.card V rfl (min_le_left _ _) ha0
  have hPS : P ∈ Finset.univ.filter (fun P : Finset (Fin N) => P.card ≤ q ∧ jmax ∉ P) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hPk ▸ min_le_right _ _, fun h => hjV (hPV h)⟩
  refine ⟨P, hPS, ?_⟩
  have herr : voteErr (membClass N d) (fun _ => false) V a P = ∑ i ∈ P, a i := by
    unfold voteErr
    congr 1
    ext i
    simp only [Finset.mem_filter, membClass, ne_eq, decide_eq_false_iff_not, not_not]
    have hPq : P.card ≤ q := hPk ▸ min_le_right _ _
    constructor
    · rintro ⟨_, _, h⟩; exact h
    · intro h; exact ⟨hPV h, hPq, h⟩
  rw [herr]
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hqR : ((2 : ℝ) ^ d - 1) = (q : ℝ) := by
    rw [hq]; push_cast [Nat.one_le_two_pow]; ring
  rw [hqR]
  rw [ha1, mul_one] at hPw
  by_cases hVq : V.card ≤ q
  · have hkV : k = V.card := min_eq_left hVq
    have hPeq : P = V := Finset.eq_of_subset_of_card_le hPV (by omega)
    rw [hPeq, ha1]
    exact min_le_left _ _
  · have hkq : k = q := min_eq_right (by omega)
    rw [hkq] at hPw
    have hVpos : (0 : ℝ) < V.card := by exact_mod_cast (show 0 < V.card by omega)
    have hVsR : (V.card : ℝ) ≤ s := by exact_mod_cast hVs
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_iff₀ hsR]
    have hP0 : 0 ≤ ∑ i ∈ P, a i := Finset.sum_nonneg fun i hi => ha0 i (hPV hi)
    nlinarith

end Voting

/-! ## Finite minimax (from Mathlib's Sion theorem) -/

section Minimax

variable {R X : Type*} [Fintype R] [Fintype X]

/-- The bilinear payoff of mixed strategies. -/
def payoff (L : R → X → ℝ) (ν : R → ℝ) (μ : X → ℝ) : ℝ := ∑ ρ, ∑ x, ν ρ * μ x * L ρ x

lemma payoff_left (L : R → X → ℝ) (u v : R → ℝ) (μ : X → ℝ) (a b : ℝ) :
    payoff L (a • u + b • v) μ = a * payoff L u μ + b * payoff L v μ := by
  unfold payoff
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma payoff_right (L : R → X → ℝ) (ν : R → ℝ) (u v : X → ℝ) (a b : ℝ) :
    payoff L ν (a • u + b • v) = a * payoff L ν u + b * payoff L ν v := by
  unfold payoff
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma payoff_single_left [DecidableEq R] (L : R → X → ℝ) (ρ : R) (μ : X → ℝ) :
    payoff L (Pi.single ρ 1) μ = ∑ x, μ x * L ρ x := by
  unfold payoff
  rw [Finset.sum_eq_single ρ]
  · simp
  · intro ρ' _ h; simp [h]
  · simp

lemma payoff_single_right [DecidableEq X] (L : R → X → ℝ) (ν : R → ℝ) (x : X) :
    payoff L ν (Pi.single x 1) = ∑ ρ, ν ρ * L ρ x := by
  unfold payoff
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ h; simp [h]
  · simp

/-- Probability vectors on a finite type. -/
def simplex (I : Type*) [Fintype I] : Set (I → ℝ) := {ν | (∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1}

lemma simplex_convex (I : Type*) [Fintype I] : Convex ℝ (simplex I) := by
  rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu0 i)) (mul_nonneg hb (hv0 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu1, hv1]
    linarith

lemma simplex_compact (I : Type*) [Fintype I] : IsCompact (simplex I) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : I => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {ν : I → ℝ | ∀ i, 0 ≤ ν i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {ν : I → ℝ | ∑ i, ν i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  · rintro ν ⟨h0, h1⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro i
    refine ⟨h0 i, ?_⟩
    rw [← h1]
    exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)

lemma single_mem_simplex {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    (Pi.single i 1 : I → ℝ) ∈ simplex I := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp
    · simp [h]
  · simp

/-- **Finite minimax**: if every mixed column strategy admits a row with expected loss at most
`η`, then some mixed row strategy has loss at most `η` against every column. -/
theorem finite_minimax [Nonempty R] [Nonempty X] (L : R → X → ℝ) (η : ℝ)
    (h : ∀ μ ∈ simplex X, ∃ ρ, ∑ x, μ x * L ρ x ≤ η) :
    ∃ ν ∈ simplex R, ∀ x, ∑ ρ, ν ρ * L ρ x ≤ η := by
  classical
  have hcont1 : ∀ μ : X → ℝ, Continuous fun ν : R → ℝ => payoff L ν μ := by
    intro μ; unfold payoff; fun_prop
  have hcont2 : ∀ ν : R → ℝ, Continuous fun μ : X → ℝ => payoff L ν μ := by
    intro ν; unfold payoff; fun_prop
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (f := payoff L)
    (ne_X := ⟨_, single_mem_simplex (Classical.arbitrary R)⟩)
    (cX := simplex_convex R) (kX := simplex_compact R)
    (hfy := fun μ _ => (hcont1 μ).lowerSemicontinuous.lowerSemicontinuousOn _)
    (hfy' := fun μ _ => ConvexOn.quasiconvexOn ⟨simplex_convex R,
      fun u _ v _ a b _ _ _ => le_of_eq (by beta_reduce; rw [payoff_left]; simp [smul_eq_mul])⟩)
    (cY := simplex_convex X)
    (ne_Y := ⟨_, single_mem_simplex (Classical.arbitrary X)⟩)
    (kY := simplex_compact X)
    (hfx := fun ν _ => (hcont2 ν).upperSemicontinuous.upperSemicontinuousOn _)
    (hfx' := fun ν _ => ConcaveOn.quasiconcaveOn ⟨simplex_convex X,
      fun u _ v _ a b _ _ _ => le_of_eq (by beta_reduce; rw [payoff_right]; simp [smul_eq_mul])⟩)
  refine ⟨a, ha, fun x => ?_⟩
  obtain ⟨ρ, hρ⟩ := h b hb
  have := hab (Pi.single ρ 1) (single_mem_simplex ρ) (Pi.single x 1) (single_mem_simplex x)
  rw [payoff_single_left, payoff_single_right] at this
  linarith

end Minimax

/-! ## Marginals of product laws -/

section Marginal

variable {ι : Type*} [Fintype ι]

/-- The law of the draws at the positions `e` of an i.i.d. tuple is again i.i.d. -/
theorem marginal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (w : ι → ℝ)
    (hw1 : ∑ i, w i = 1) (e : β ↪ α) (G : (β → ι) → ℝ) :
    ∑ g : α → ι, pw w g * G (g ∘ e) = ∑ f : β → ι, pw w f * G f := by
  classical
  let p : α → Prop := fun a => a ∈ Set.range e
  let E := Equiv.piEquivPiSubtypeProd p (fun _ => ι)
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  have hsplit : ∀ (g1 : {a // p a} → ι) (g2 : {a // ¬ p a} → ι),
      pw w (E.symm (g1, g2)) = (∏ a, w (g1 a)) * ∏ a, w (g2 a) := by
    intro g1 g2
    unfold pw
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · refine Finset.prod_congr (by congr; exact Subsingleton.elim _ _) fun a _ => ?_
      simp [E, Equiv.piEquivPiSubtypeProd_symm_apply, a.2]
    · refine Finset.prod_congr (by congr) fun a _ => ?_
      simp [E, Equiv.piEquivPiSubtypeProd_symm_apply, a.2]
  have hG : ∀ (g1 : {a // p a} → ι) (g2 : {a // ¬ p a} → ι),
      (E.symm (g1, g2)) ∘ e = fun b => g1 ⟨e b, Set.mem_range_self b⟩ := by
    intro g1 g2
    funext b
    simp [E, Equiv.piEquivPiSubtypeProd_symm_apply, p]
  simp only [hsplit, hG]
  have h2 : ∀ g1 : {a // p a} → ι,
      ∑ g2 : {a // ¬ p a} → ι, (∏ a, w (g1 a)) * (∏ a, w (g2 a)) *
          G (fun b => g1 ⟨e b, Set.mem_range_self b⟩)
        = (∏ a, w (g1 a)) * G (fun b => g1 ⟨e b, Set.mem_range_self b⟩) := by
    intro g1
    have := sum_pw (w := w) (α := {a // ¬ p a}) hw1
    unfold pw at this
    calc _ = (∏ a, w (g1 a)) * G (fun b => g1 ⟨e b, Set.mem_range_self b⟩) *
          ∑ g2 : {a // ¬ p a} → ι, ∏ a, w (g2 a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g2 _ => ?_
            ring
      _ = _ := by rw [this, mul_one]
  simp only [h2]
  let e' : β ≃ {a // p a} := Equiv.ofInjective e e.injective
  rw [← (Equiv.arrowCongr e' (Equiv.refl ι)).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  unfold pw
  congr 1
  · exact Fintype.prod_equiv e'.symm _ _ (fun a => rfl)
  · congr 1
    funext b
    have : e'.symm ⟨e b, Set.mem_range_self b⟩ = b := by
      rw [Equiv.symm_apply_eq]; rfl
    rw [this]

end Marginal

/-! ## Voting upper bound -/

section Upper

universe u v

/-- **The VC ε-net theorem** (Haussler–Welzl 1987, the source's cited
[epsilon-net theorem](https://doi.org/10.1007/BF02187876)), in the weak form the proof uses:
for each `d` and `η > 0` there is a size `m` such that every finite set system of VC dimension
at most `d` and every probability law `μ` on its ground set admit a set of at most `m` points
meeting every member of mass at least `η`.  It is not in Mathlib and enters the upper bound
only as an explicit hypothesis. -/
def EpsNetTheorem : Prop :=
  ∀ (d : ℕ) (η : ℝ), 0 < η → ∃ m : ℕ, ∀ (X : Type u) [Fintype X] [DecidableEq X]
    (𝓡 : Finset (Finset X)), 𝓡.vcDim ≤ d → ∀ μ : X → ℝ, (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
    ∃ T : Finset X, T.card ≤ m ∧ ∀ R ∈ 𝓡, η ≤ ∑ x ∈ R, μ x → (T ∩ R).Nonempty

variable {Ω : Type u} {C : Type v}

open Classical in
/-- The family of error sets on the sample has VC dimension at most that of the class. -/
lemma errFamily_vcDim [DecidableEq Ω] (c : C → Ω → Bool) (d : ℕ) (hVC : VCDimLE c d)
    (S : Finset Ω) (y : Ω → Bool) :
    (Finset.univ.filter (fun E : Finset S =>
      ∃ i, E = Finset.univ.filter (fun x : S => c i x ≠ y x))).vcDim ≤ d := by
  classical
  unfold Finset.vcDim
  refine Finset.sup_le fun W hW => ?_
  rw [Finset.mem_shatterer] at hW
  have hcard : (W.map (Function.Embedding.subtype _)).card = W.card := Finset.card_map _
  rw [← hcard]
  refine hVC _ fun T hT => ?_
  set T'' : Finset S := W.filter (fun z => decide (z.1 ∈ T) ≠ y z.1) with hT''
  obtain ⟨u, hu, hWu⟩ := hW (show T'' ⊆ W from Finset.filter_subset _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  refine ⟨i, fun x hx => ?_⟩
  obtain ⟨z, hzW, rfl⟩ := Finset.mem_map.mp hx
  have h1 : z ∈ W ∩ Finset.univ.filter (fun x : S => c i x ≠ y x) ↔ z ∈ T'' := by rw [hWu]
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, hT'', hzW] at h1
  simp only [Function.Embedding.subtype_apply]
  cases hc : c i z <;> cases hy : y z <;> by_cases hzT : (z : Ω) ∈ T <;> simp_all

/-- **Voting upper bound** (PROOF.md, "Upper bound"), assuming the ε-net theorem.  For every
`d` and vote size `s ≥ 1` there is a probe budget `M`, depending only on `d` and `s`, such that
for every class of VC dimension at most `d` on any domain, every well-order of the class and
every finite realizable sample, some probe set `U` of at most `M` sample inputs specifies at
most `s` voters (first extensions of labelings of `U`) and weights whose pointwise error on the
sample is at most `min 1 ((2 ^ d - 1) / s)`. -/
theorem voting_upper (hnet : EpsNetTheorem.{u}) (d s : ℕ) (hs : 1 ≤ s) :
    ∃ M : ℕ, ∀ (Ω : Type u) (C : Type v) (lt : C → C → Prop) [IsWellOrder C lt]
      (c : C → Ω → Bool), VCDimLE c d → ∀ (S : Finset Ω) (y : Ω → Bool),
      (∃ i, ∀ x ∈ S, c i x = y x) →
      ∃ U ⊆ S, U.card ≤ M ∧ ∃ (V : Finset C) (a : C → ℝ), AdmissibleVote lt c U s V a ∧
        ∀ x ∈ S, voteErr c y V a x ≤ min 1 (((2 : ℝ) ^ d - 1) / s) := by
  classical
  set r := 2 ^ d with hr
  have hr1 : 1 ≤ r := Nat.one_le_two_pow
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  set η : ℝ := 1 / (2 * (d + 1) * r * ((s : ℝ) ^ r) ^ (2 ^ r)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨m, hm⟩ := hnet d η hη0
  refine ⟨s * m, ?_⟩
  intro Ω C lt _ c hVC S y hreal
  obtain ⟨ir, hir⟩ := hreal
  have wf : WellFounded lt := IsWellOrder.wf
  have hqR : ((2 : ℝ) ^ d - 1) = ((2 ^ d - 1 : ℕ) : ℝ) := by
    push_cast [Nat.one_le_two_pow]; ring
  by_cases htriv : S = ∅ ∨ s ≤ 2 ^ d - 1
  · -- one voter suffices
    set i0 := wf.min Set.univ ⟨ir, trivial⟩ with hi0
    refine ⟨∅, Finset.empty_subset _, by simp, {i0}, fun _ => 1, ⟨by simpa using hs, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      exact ⟨c i0, fun x hx => absurd hx (Finset.notMem_empty x),
        fun j hj _ => wf.not_lt_min Set.univ (Set.mem_univ j) hj⟩
    · intro i _; norm_num
    · simp
    · intro x hx
      rcases htriv with hS | hsq
      · rw [hS] at hx; exact absurd hx (Finset.notMem_empty x)
      · have h1 : voteErr c y {i0} (fun _ => 1) x ≤ 1 := by
          unfold voteErr
          calc ∑ i ∈ ({i0} : Finset C).filter (fun i => c i x ≠ y x), (1 : ℝ)
              ≤ ∑ i ∈ ({i0} : Finset C), (1 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => zero_le_one)
            _ = 1 := by simp
        have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ d - 1) / s := by
          rw [hqR, le_div_iff₀ hsR, one_mul]; exact_mod_cast hsq
        rw [min_eq_left h2]
        exact h1
  push Not at htriv
  obtain ⟨hSne, hsq⟩ := htriv
  have hrs : r ≤ s := by omega
  -- first extensions of the true labels
  let hT : Finset Ω → C := fun T =>
    wf.min {i | ∀ x ∈ T, x ∈ S → c i x = y x} ⟨ir, fun x _ hx => hir x hx⟩
  have h_agree : ∀ T ⊆ S, ∀ x ∈ T, c (hT T) x = y x := by
    intro T hTS x hx
    exact wf.min_mem {i | ∀ x ∈ T, x ∈ S → c i x = y x} ⟨ir, fun x _ hx => hir x hx⟩ x hx
      (hTS hx)
  have h_first : ∀ T ⊆ S, ∀ j, lt j (hT T) → ∃ x ∈ T, c j x ≠ y x := by
    intro T hTS j hj
    by_contra hall
    push Not at hall
    exact wf.not_lt_min {i | ∀ x ∈ T, x ∈ S → c i x = y x} (fun x hx _ => hall x hx) hj
  -- rows and the loss matrix
  set Rw : Finset (Finset Ω) := S.powerset.filter (fun T => T.card ≤ m) with hRw
  have hRwS : ∀ ρ : Rw, ρ.1 ⊆ S := fun ρ => by
    have := Finset.mem_filter.mp ρ.2; exact Finset.mem_powerset.mp this.1
  have hRwm : ∀ ρ : Rw, ρ.1.card ≤ m := fun ρ => by
    have := Finset.mem_filter.mp ρ.2; exact this.2
  have : Nonempty Rw := ⟨⟨∅, by simp [hRw]⟩⟩
  have : Nonempty S := ⟨⟨_, hSne.choose_spec⟩⟩
  let F : Rw → Finset S := fun ρ => Finset.univ.filter (fun x : S => c (hT ρ.1) x ≠ y x)
  let L : Rw → S → ℝ := fun ρ x => if x ∈ F ρ then 1 else 0
  set Fam : Finset (Finset S) := Finset.univ.filter (fun E : Finset S =>
      ∃ i, E = Finset.univ.filter (fun x : S => c i x ≠ y x)) with hFam
  have hFamvc : Fam.vcDim ≤ d := errFamily_vcDim c d hVC S y
  -- weak learner
  have hweak : ∀ μ ∈ simplex S, ∃ ρ, ∑ x, μ x * L ρ x ≤ η := by
    rintro μ ⟨hμ0, hμ1⟩
    obtain ⟨T', hT'card, hT'hit⟩ := hm S Fam hFamvc μ hμ0 hμ1
    set T := T'.map (Function.Embedding.subtype _) with hTdef
    have hTS : T ⊆ S := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
      exact z.2
    have hTm : T.card ≤ m := by rw [hTdef, Finset.card_map]; exact hT'card
    let ρ : Rw := ⟨T, by rw [hRw, Finset.mem_filter, Finset.mem_powerset]; exact ⟨hTS, hTm⟩⟩
    refine ⟨ρ, ?_⟩
    by_contra hlt
    push Not at hlt
    have hmass : ∑ x, μ x * L ρ x = ∑ x ∈ F ρ, μ x := by
      simp only [L, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      congr 1
      ext x; simp
    have hEFam : F ρ ∈ Fam := by
      rw [hFam, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hT ρ.1, rfl⟩
    obtain ⟨z, hz⟩ := hT'hit (F ρ) hEFam (by rw [← hmass]; exact hlt.le)
    rw [Finset.mem_inter] at hz
    have hzF := hz.2
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hzF
    exact hzF (h_agree T hTS z (Finset.mem_map_of_mem _ hz.1))
  obtain ⟨ν, ⟨hν0, hν1⟩, hνx⟩ := finite_minimax L η hweak
  -- the intersection inequality for the law of error sets
  have hFvc : (Finset.univ.image F).vcDim ≤ d := by
    refine le_trans (Finset.vcDim_mono ?_) hFamvc
    intro E hE
    obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hE
    rw [hFam, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hT ρ.1, rfl⟩
  have hint := intersection_inequality_of_le F ν hν0 hν1 d hFvc η hη0.le
    (fun x => by simpa [L] using hνx x)
  set G : (Fin r → Rw) → ℝ := fun f =>
    if (Finset.univ.inf fun j => F (f j)).Nonempty then (1 : ℝ) else 0 with hG
  set p := ∑ f : Fin r → Rw, pw ν f * G f with hp
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun f _ =>
    mul_nonneg (pw_nonneg hν0 f) (by simp only [hG]; split_ifs <;> norm_num)
  have hsr : (0 : ℝ) < (s : ℝ) ^ r := by positivity
  have hplt : (s : ℝ) ^ r * p < 1 := by
    have h1 : p ^ (2 ^ r) < (1 / (s : ℝ) ^ r) ^ (2 ^ r) := by
      calc p ^ (2 ^ r) ≤ (d + 1) * 2 ^ d * η := hint
        _ = 1 / (2 * ((s : ℝ) ^ r) ^ (2 ^ r)) := by
            rw [hη]; push_cast [hr]; field_simp
        _ < 1 / (((s : ℝ) ^ r) ^ (2 ^ r)) := by
            apply one_div_lt_one_div_of_lt (by positivity); linarith [pow_pos hsr (2 ^ r)]
        _ = (1 / (s : ℝ) ^ r) ^ (2 ^ r) := by rw [one_div_pow]
    have h2 := lt_of_pow_lt_pow_left₀ _ (by positivity) h1
    rw [lt_div_iff₀ hsr] at h2
    linarith
  -- a list on which no `r` positions share an error
  have hgood : ∃ g : Fin s → Rw, ∀ e : Fin r ↪ Fin s,
      ¬ (Finset.univ.inf fun j => F (g (e j))).Nonempty := by
    by_contra hall
    push Not at hall
    have hle : ∀ g : Fin s → Rw, (1 : ℝ) ≤ ∑ e : Fin r ↪ Fin s, G (g ∘ e) := by
      intro g
      obtain ⟨e, he⟩ := hall g
      calc (1 : ℝ) = G (g ∘ e) := by simp only [hG, Function.comp_apply, he, ite_true]
        _ ≤ _ := Finset.single_le_sum (f := fun e : Fin r ↪ Fin s => G (g ∘ e))
            (fun _ _ => by simp only [hG]; split_ifs <;> norm_num) (Finset.mem_univ e)
    have hsum : ∑ g : Fin s → Rw, pw ν g * ∑ e : Fin r ↪ Fin s, G (g ∘ e)
        = (Fintype.card (Fin r ↪ Fin s) : ℝ) * p := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [marginal ν hν1 _ G]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Fin r ↪ Fin s) : ℝ) ≤ (s : ℝ) ^ r := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast Nat.descFactorial_le_pow s r
    have : (1 : ℝ) ≤ (s : ℝ) ^ r * p := by
      calc (1 : ℝ) = ∑ g : Fin s → Rw, pw ν g := (sum_pw hν1).symm
        _ ≤ ∑ g : Fin s → Rw, pw ν g * ∑ e : Fin r ↪ Fin s, G (g ∘ e) :=
            Finset.sum_le_sum fun g _ => by
              have := mul_le_mul_of_nonneg_left (hle g) (pw_nonneg hν0 g)
              linarith
        _ = _ := hsum
        _ ≤ (s : ℝ) ^ r * p := mul_le_mul_of_nonneg_right hcard hp0
    linarith
  obtain ⟨g, hg⟩ := hgood
  have hcount : ∀ x : S,
      ((Finset.univ : Finset (Fin s)).filter (fun j => x ∈ F (g j))).card ≤ 2 ^ d - 1 := by
    intro x
    by_contra hbig
    push Not at hbig
    obtain ⟨J, hJ, hJcard⟩ := Finset.exists_subset_card_eq (s :=
      (Finset.univ : Finset (Fin s)).filter (fun j => x ∈ F (g j))) (n := r) (by omega)
    let e : Fin r ↪ Fin s := (J.orderEmbOfFin hJcard).toEmbedding
    refine hg e ⟨x, (mem_finset_inf _ _ _).2 fun j _ => ?_⟩
    have := hJ (J.orderEmbOfFin_mem hJcard j)
    rw [Finset.mem_filter] at this
    exact this.2
  -- the vote
  set U : Finset Ω := (Finset.univ : Finset (Fin s)).biUnion (fun j => (g j).1) with hU
  have hUS : U ⊆ S := by
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
    exact hRwS (g j) hj
  have hUcard : U.card ≤ s * m := by
    calc U.card ≤ ∑ j : Fin s, (g j).1.card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin s, m := Finset.sum_le_sum fun j _ => hRwm (g j)
      _ = s * m := by simp
  set φ : Fin s → C := fun j => hT (g j).1 with hφ
  set V : Finset C := Finset.univ.image φ with hV
  set a : C → ℝ := fun i => ((Finset.univ.filter (fun j => φ j = i)).card : ℝ) / s with ha
  refine ⟨U, hUS, hUcard, V, a, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · calc V.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_image_le
      _ = s := by simp
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨c (φ j), fun x _ => rfl, fun j' hj' hall => ?_⟩
    obtain ⟨x, hx, hne⟩ := h_first (g j).1 (hRwS (g j)) j' hj'
    have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩
    rw [hall x hxU] at hne
    exact hne (h_agree (g j).1 (hRwS (g j)) x hx)
  · intro i _; positivity
  · have := Finset.card_eq_sum_card_image φ (Finset.univ : Finset (Fin s))
    rw [Finset.card_univ, Fintype.card_fin] at this
    simp only [ha, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hsR.ne']
    exact_mod_cast this.symm
  · intro x hx
    set xs : S := ⟨x, hx⟩
    have hfib : ∀ P : C → Prop, [DecidablePred P] →
        ∑ i ∈ V.filter P, ((Finset.univ.filter (fun j => φ j = i)).card : ℕ)
          = ((Finset.univ : Finset (Fin s)).filter (fun j => P (φ j))).card := by
      intro P _
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq]
      simp [hV]
    have herr : voteErr c y V a x =
        (((Finset.univ : Finset (Fin s)).filter (fun j => xs ∈ F (g j))).card : ℝ) / s := by
      unfold voteErr
      simp only [ha, ← Finset.sum_div]
      congr 1
      have := hfib (fun i => c i x ≠ y x)
      have h2 : ((Finset.univ : Finset (Fin s)).filter (fun j => c (φ j) x ≠ y x))
          = (Finset.univ : Finset (Fin s)).filter (fun j => xs ∈ F (g j)) := by
        ext j; simp [F, φ, xs]
      rw [← h2, ← this]
      push_cast
      rfl
    rw [herr]
    have hq_lt : ((2 ^ d - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hsq.le
    rw [hqR, min_eq_right (by rw [div_le_one hsR]; exact hq_lt)]
    apply div_le_div_of_nonneg_right _ hsR.le
    exact_mod_cast hcount xs

/-- **Strict majority with `2 ^ (d + 1) - 1` voters** (assuming the ε-net theorem). -/
theorem majority_upper (hnet : EpsNetTheorem.{u}) (d : ℕ) :
    ∃ M : ℕ, ∀ (Ω : Type u) (C : Type v) (lt : C → C → Prop) [IsWellOrder C lt]
      (c : C → Ω → Bool), VCDimLE c d → ∀ (S : Finset Ω) (y : Ω → Bool),
      (∃ i, ∀ x ∈ S, c i x = y x) →
      ∃ U ⊆ S, U.card ≤ M ∧ ∃ (V : Finset C) (a : C → ℝ),
        AdmissibleVote lt c U (2 ^ (d + 1) - 1) V a ∧ ∀ x ∈ S, voteErr c y V a x < 1 / 2 := by
  have h1 : 1 ≤ 2 ^ (d + 1) - 1 := by
    have : 2 ≤ 2 ^ (d + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨M, hM⟩ := voting_upper hnet d (2 ^ (d + 1) - 1) h1
  refine ⟨M, fun Ω C lt _ c hVC S y hreal => ?_⟩
  obtain ⟨U, hUS, hUM, V, a, hadm, herr⟩ := hM Ω C lt c hVC S y hreal
  refine ⟨U, hUS, hUM, V, a, hadm, fun x hx => lt_of_le_of_lt (herr x hx) ?_⟩
  have hcast : ((2 ^ (d + 1) - 1 : ℕ) : ℝ) = 2 * 2 ^ d - 1 := by
    have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
    push_cast [this]; ring
  rw [hcast]
  have hpos : (0 : ℝ) < 2 * 2 ^ d - 1 := by
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    linarith
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  rw [div_lt_iff₀ hpos]
  linarith

end Upper

/-- **No strict majority with at most `2 ^ (d + 1) - 2` voters**: for `d ≥ 1`, every vote size
`1 ≤ s ≤ 2 ^ (d + 1) - 2` and every probe budget `M`, the membership class (for every
well-order of it) has a realizable sample on which every admissible vote errs with weight at
least `1 / 2` at some sample point. -/
theorem majority_lower (d s M : ℕ) (hd : 1 ≤ d) (hs : 1 ≤ s) (hs2 : s ≤ 2 ^ (d + 1) - 2) :
    ∃ N : ℕ, 2 ^ d ≤ N ∧ VCDimLE (membClass N d) d ∧ Function.Injective (membClass N d) ∧
      ∀ (lt : Fin N → Fin N → Prop) [IsWellOrder (Fin N) lt],
        ∃ (S : Finset (Finset (Fin N))) (y : Finset (Fin N) → Bool),
          (∃ i, ∀ x ∈ S, membClass N d i x = y x) ∧
          ∀ U ⊆ S, U.card ≤ M → ∀ (V : Finset (Fin N)) (a : Fin N → ℝ),
            AdmissibleVote lt (membClass N d) U s V a →
            ∃ x ∈ S, 1 / 2 ≤ voteErr (membClass N d) y V a x := by
  obtain ⟨N, h1, h2, h3, h4⟩ := voting_lower d s M hd hs
  refine ⟨N, h1, h2, h3, fun lt _ => ?_⟩
  obtain ⟨S, y, hreal, hbad⟩ := h4 lt
  refine ⟨S, y, hreal, fun U hU hUM V a hadm => ?_⟩
  obtain ⟨x, hx, hle⟩ := hbad U hU hUM V a hadm
  refine ⟨x, hx, le_trans ?_ hle⟩
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hs2R : (s : ℝ) ≤ 2 * 2 ^ d - 2 := by
    have : 2 ≤ 2 ^ (d + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h' : ((2 ^ (d + 1) - 2 : ℕ) : ℝ) = 2 * 2 ^ d - 2 := by
      push_cast [this]; ring
    rw [← h']; exact_mod_cast hs2
  refine le_min (by norm_num) ?_
  rw [le_div_iff₀ hsR]
  linarith

end SampleCompressionVotes


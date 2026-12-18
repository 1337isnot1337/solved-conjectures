import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Plateaued Fourier rank: basic spectral framework

We work on the *spectral side*.  `G` is a finite vector space over `ZMod 2` (the frequencies)
and a coefficient function `a : G → ℤ` is a (scaled) *Boolean sign* of scale `Q` if, for every
linear functional `φ : G → ZMod 2`, the sum `∑ x, a x * (-1)^(φ x)` equals `Q` or `-Q`.
For a Boolean sign `f` on `V = Dual G` this is exactly the statement that `Q • f̂ = a`.
-/


open Module Finset Pointwise

noncomputable section

namespace PlateauedFourierRank

/-- The sign character `(-1)^c` of `c : ZMod 2`. -/
def sgn (c : ZMod 2) : ℤ := if c = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := rfl
@[simp] theorem sgn_one : sgn 1 = -1 := rfl

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl

theorem sgn_add (c d : ZMod 2) : sgn (c + d) = sgn c * sgn d := by
  fin_cases c <;> fin_cases d <;> rfl

theorem sgn_mul_self (c : ZMod 2) : sgn c * sgn c = 1 := by
  fin_cases c <;> rfl

theorem sgn_pm (c : ZMod 2) : sgn c = 1 ∨ sgn c = -1 := by
  rcases zmod2_cases c with rfl | rfl <;> simp

theorem sgn_ne_zero (c : ZMod 2) : sgn c ≠ 0 := by
  rcases zmod2_cases c with rfl | rfl <;> simp

theorem sgn_natAbs (c : ZMod 2) : (sgn c).natAbs = 1 := by
  fin_cases c <;> rfl

theorem sgn_eq_one_iff (c : ZMod 2) : sgn c = 1 ↔ c = 0 := by
  rcases zmod2_cases c with rfl | rfl <;> simp

theorem sgn_eq_neg_one_iff (c : ZMod 2) : sgn c = -1 ↔ c = 1 := by
  rcases zmod2_cases c with rfl | rfl <;> simp

theorem zmod2_eq_one_of_ne_zero {c : ZMod 2} (h : c ≠ 0) : c = 1 := by
  rcases zmod2_cases c with h' | h' <;> simp_all

theorem zmod2_add_self (c : ZMod 2) : c + c = 0 := by fin_cases c <;> rfl

open Classical

section General

variable {X : Type} [AddCommGroup X] [Module (ZMod 2) X]

theorem add_self' (x : X) : x + x = 0 := ZModModule.add_self x

theorem add_add_cancel_right' (x y : X) : x + y + y = x := by
  rw [add_assoc, add_self', add_zero]

theorem add_add_cancel_left' (x y : X) : x + (x + y) = y := by
  rw [← add_assoc, add_self', zero_add]

theorem eq_of_add_eq_zero' {x y : X} (h : x + y = 0) : x = y := by
  have : x = -y := eq_neg_of_add_eq_zero_left h
  rw [this, ZModModule.neg_eq_self]

theorem sub_eq_add' (x y : X) : x - y = x + y := by
  rw [sub_eq_add_neg, ZModModule.neg_eq_self]

theorem smul_cases (c : ZMod 2) (x : X) : c • x = 0 ∨ c • x = x := by
  rcases zmod2_cases c with rfl | rfl <;> simp

/-- The finset of elements of a submodule. -/
def fs [Fintype X] (W : Submodule (ZMod 2) X) : Finset X := univ.filter (· ∈ W)

@[simp] theorem mem_fs [Fintype X] {W : Submodule (ZMod 2) X} {x : X} : x ∈ fs W ↔ x ∈ W := by
  simp [fs]

theorem fs_card_pos [Fintype X] (W : Submodule (ZMod 2) X) : 0 < (fs W).card :=
  Finset.card_pos.mpr ⟨0, by simp⟩

/-- Character sum over a subgroup: a `±1`-valued character sums to `|W|` or `0`. -/
theorem sum_char [Fintype X] (W : Submodule (ZMod 2) X) (χ : X → ℤ)
    (hmul : ∀ x ∈ W, ∀ y ∈ W, χ (x + y) = χ x * χ y)
    (hpm : ∀ x ∈ W, χ x = 1 ∨ χ x = -1) :
    ∑ x ∈ fs W, χ x = if ∀ x ∈ W, χ x = 1 then ((fs W).card : ℤ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun x hx => h x (mem_fs.mp hx))]
    simp
  · push Not at h
    obtain ⟨x0, hx0, hne⟩ := h
    have hx0' : χ x0 = -1 := (hpm x0 hx0).resolve_left hne
    have key : ∑ x ∈ fs W, χ x = ∑ x ∈ fs W, χ (x + x0) := by
      refine Finset.sum_nbij' (fun x => x + x0) (fun x => x + x0) ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp only [mem_fs] at hx ⊢; exact W.add_mem hx hx0
      · intro x hx; simp only [mem_fs] at hx ⊢; exact W.add_mem hx hx0
      · intro x _; exact add_add_cancel_right' x x0
      · intro x _; exact add_add_cancel_right' x x0
      · intro x _; rw [add_add_cancel_right']
    have key2 : ∑ x ∈ fs W, χ (x + x0) = - ∑ x ∈ fs W, χ x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hmul x (mem_fs.mp hx) x0 hx0, hx0']; ring
    linarith

/-- Sum of `(-1)^{ℓ x}` over a subgroup for a linear functional `ℓ`. -/
theorem sum_sgn_linear [Fintype X] (W : Submodule (ZMod 2) X) (ℓ : X →ₗ[ZMod 2] ZMod 2) :
    ∑ x ∈ fs W, sgn (ℓ x) = if ∀ x ∈ W, ℓ x = 0 then ((fs W).card : ℤ) else 0 := by
  rw [sum_char W (fun x => sgn (ℓ x)) (fun x _ y _ => by simp [map_add, sgn_add])
    (fun x _ => sgn_pm _)]
  simp only [sgn_eq_one_iff]

theorem fs_top [Fintype X] : fs (⊤ : Submodule (ZMod 2) X) = univ := by
  ext; simp

theorem sum_sgn_linear_univ [Fintype X] (ℓ : X →ₗ[ZMod 2] ZMod 2) :
    ∑ x, sgn (ℓ x) = if ℓ = 0 then (Fintype.card X : ℤ) else 0 := by
  have := sum_sgn_linear (⊤ : Submodule (ZMod 2) X) ℓ
  rw [fs_top] at this
  rw [this]
  have hiff : (∀ x ∈ (⊤ : Submodule (ZMod 2) X), ℓ x = 0) ↔ ℓ = 0 := by
    constructor
    · intro h; ext x; exact h x trivial
    · intro h x _; simp [h]
  simp only [hiff, Finset.card_univ]

end General

section Spectral

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

/-- The input space `V = Dual G` is finite. -/
noncomputable scoped instance instFintypeDual : Fintype (Dual (ZMod 2) G) :=
  @Fintype.ofFinite _ (Module.finite_of_finite (ZMod 2))

/-- The (scaled) function with spectral coefficients `a`, evaluated at `φ`. -/
def spec (a : G → ℤ) (φ : Dual (ZMod 2) G) : ℤ := ∑ x, a x * sgn (φ x)

/-- `a` is the scaled spectrum of a Boolean sign with scale `Q`. -/
def IsSign (Q : ℕ) (a : G → ℤ) : Prop := ∀ φ : Dual (ZMod 2) G, spec a φ = Q ∨ spec a φ = -(Q : ℤ)

/-- Support of the coefficient function. -/
def supp (a : G → ℤ) : Finset G := univ.filter (fun x => a x ≠ 0)

omit [AddCommGroup G] [Module (ZMod 2) G] in
@[simp] theorem mem_supp {a : G → ℤ} {x : G} : x ∈ supp a ↔ a x ≠ 0 := by simp [supp]

/-- Affine rank (dimension of the affine span) of the support. -/
def affdim (a : G → ℤ) : ℕ := finrank (ZMod 2) (vectorSpan (ZMod 2) (supp a : Set G))

theorem IsSign.sq {Q : ℕ} {a : G → ℤ} (h : IsSign Q a) (φ : Dual (ZMod 2) G) :
    spec a φ * spec a φ = (Q : ℤ) * Q := by
  rcases h φ with h | h <;> rw [h]; ring

/-- Evaluation at `g` as a functional on `V`. -/
def ev (g : G) : Dual (ZMod 2) G →ₗ[ZMod 2] ZMod 2 := Module.Dual.eval (ZMod 2) G g

omit [Fintype G] in
@[simp] theorem ev_apply (g : G) (φ : Dual (ZMod 2) G) : ev g φ = φ g := rfl

omit [Fintype G] in
theorem ev_eq_zero_iff (g : G) : ev g = 0 ↔ g = 0 := by
  constructor
  · intro h
    have : ∀ φ : Dual (ZMod 2) G, φ g = 0 := fun φ => by
      have := LinearMap.congr_fun h φ; simpa using this
    exact (Module.forall_dual_apply_eq_zero_iff (ZMod 2) g).mp this
  · rintro rfl; ext φ; simp

theorem exists_dual_eq_one {g : G} (hg : g ≠ 0) : ∃ φ : Dual (ZMod 2) G, φ g = 1 := by
  by_contra h
  push Not at h
  apply hg
  refine (Module.forall_dual_apply_eq_zero_iff (ZMod 2) g).mp (fun φ => ?_)
  rcases zmod2_cases (φ g) with h' | h'
  · exact h'
  · exact absurd h' (h φ)

/-- Orthogonality of characters on `V`. -/
theorem sum_dual_sgn (g : G) :
    ∑ φ : Dual (ZMod 2) G, sgn (φ g) = if g = 0 then (Fintype.card (Dual (ZMod 2) G) : ℤ) else 0 := by
  have := sum_sgn_linear_univ (ev g)
  simp only [ev_apply] at this
  rw [this]
  by_cases hg : g = 0
  · subst hg; rw [ite_eq_left ((ev_eq_zero_iff _).mpr rfl), ite_eq_left rfl]
  · rw [ite_eq_right (mt (ev_eq_zero_iff g).mp hg), ite_eq_right hg]

theorem card_dual_pos : 0 < Fintype.card (Dual (ZMod 2) G) := Fintype.card_pos

/-- Inversion at zero: the mean of the function is the constant coefficient. -/
theorem sum_spec (a : G → ℤ) :
    ∑ φ : Dual (ZMod 2) G, spec a φ = Fintype.card (Dual (ZMod 2) G) * a 0 := by
  unfold spec
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_dual_sgn]
  simp [mul_comm]

/-- Parseval. -/
theorem sum_sq_spec (a : G → ℤ) :
    ∑ φ : Dual (ZMod 2) G, spec a φ * spec a φ =
      Fintype.card (Dual (ZMod 2) G) * ∑ x, a x * a x := by
  unfold spec
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have : ∀ x y : G, ∑ φ : Dual (ZMod 2) G, a x * sgn (φ x) * (a y * sgn (φ y)) =
      a x * a y * (if x + y = 0 then (Fintype.card (Dual (ZMod 2) G) : ℤ) else 0) := by
    intro x y
    rw [← sum_dual_sgn, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun φ _ => ?_)
    rw [map_add, sgn_add]; ring
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Dual (ZMod 2) G))), this]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single x]
  · rw [ite_eq_left (add_self' x)]; ring
  · intro y _ hy
    rw [ite_eq_right]; · ring
    intro h; exact hy (eq_of_add_eq_zero' h).symm
  · simp

theorem IsSign.parseval {Q : ℕ} {a : G → ℤ} (h : IsSign Q a) :
    ∑ x, a x * a x = (Q : ℤ) * Q := by
  have h1 := sum_sq_spec a
  rw [Finset.sum_congr rfl (fun φ _ => h.sq φ)] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hpos : (0 : ℤ) < Fintype.card (Dual (ZMod 2) G) := by exact_mod_cast card_dual_pos
  exact (mul_left_cancel₀ hpos.ne' h1).symm

theorem IsSign.natAbs_le {Q : ℕ} {a : G → ℤ} (h : IsSign Q a) (x : G) : (a x).natAbs ≤ Q := by
  have hp := h.parseval
  have : a x * a x ≤ ∑ y, a y * a y :=
    Finset.single_le_sum (f := fun y => a y * a y) (fun y _ => mul_self_nonneg _) (mem_univ x)
  rw [hp] at this
  have h2 : ((a x).natAbs : ℤ) * (a x).natAbs ≤ (Q : ℤ) * Q := by
    rw [Int.natAbs_mul_self' ]; exact this
  have h3 : (a x).natAbs * (a x).natAbs ≤ Q * Q := by exact_mod_cast h2
  exact Nat.mul_self_le_mul_self_iff.mp h3

theorem IsSign.supp_nonempty {Q : ℕ} (hQ : 0 < Q) {a : G → ℤ} (h : IsSign Q a) :
    (supp a).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hp := h.parseval
  have : ∀ x, a x = 0 := fun x => by
    by_contra hx
    have : x ∈ supp a := mem_supp.mpr hx
    rw [hne] at this; simp at this
  simp only [this, mul_zero, Finset.sum_const_zero] at hp
  have : (0 : ℤ) < Q * Q := by positivity
  linarith

/-! ### Operations preserving signs -/

theorem spec_neg (a : G → ℤ) (φ) : spec (fun x => -a x) φ = - spec a φ := by
  simp [spec, Finset.sum_neg_distrib]

theorem IsSign.neg {Q : ℕ} {a : G → ℤ} (h : IsSign Q a) : IsSign Q (fun x => -a x) := by
  intro φ; rw [spec_neg]; rcases h φ with h | h <;> [right; left] <;> rw [h]; ring

theorem spec_translate (a : G → ℤ) (x0 : G) (φ) :
    spec (fun y => a (y + x0)) φ = sgn (φ x0) * spec a φ := by
  unfold spec
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun y => y + x0) (fun y => y + x0) (by simp) (by simp)
    (fun y _ => add_add_cancel_right' y x0) (fun y _ => add_add_cancel_right' y x0) ?_
  intro y _
  have : φ y = φ (y + x0) + φ x0 := by rw [map_add, add_assoc, zmod2_add_self, add_zero]
  rw [this, sgn_add]; ring

theorem IsSign.translate {Q : ℕ} {a : G → ℤ} (h : IsSign Q a) (x0 : G) :
    IsSign Q (fun y => a (y + x0)) := by
  intro φ
  rw [spec_translate]
  rcases sgn_pm (φ x0) with hs | hs <;> rcases h φ with h | h <;> rw [hs, h] <;> simp

theorem IsSign.smul_sign {Q : ℕ} {a : G → ℤ} (h : IsSign Q a) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    IsSign Q (fun y => s * a y) := by
  rcases hs with rfl | rfl
  · simpa using h
  · have := h.neg; simpa using this

/-- Twisting by a functional. -/
theorem spec_twist (a : G → ℤ) (φ0 φ : Dual (ZMod 2) G) :
    spec (fun y => a y * sgn (φ0 y)) φ = spec a (φ + φ0) := by
  unfold spec
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [LinearMap.add_apply, sgn_add]; ring

theorem IsSign.twist {Q : ℕ} {a : G → ℤ} (h : IsSign Q a) (φ0 : Dual (ZMod 2) G) :
    IsSign Q (fun y => a y * sgn (φ0 y)) := by
  intro φ; rw [spec_twist]; exact h _

/-- Pushforward along a linear map. -/
def push {H : Type} [AddCommGroup H] [Module (ZMod 2) H] [Fintype H]
    (π : G →ₗ[ZMod 2] H) (a : G → ℤ) (z : H) : ℤ :=
  ∑ y ∈ univ.filter (fun y => π y = z), a y

theorem spec_push {H : Type} [AddCommGroup H] [Module (ZMod 2) H] [Fintype H]
    (π : G →ₗ[ZMod 2] H) (a : G → ℤ) (ψ : Dual (ZMod 2) H) :
    spec (push π a) ψ = spec a (ψ ∘ₗ π) := by
  unfold spec push
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise (s := (univ : Finset G)) (g := π)]
  refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun y hy => ?_))
  simp only [Finset.mem_filter] at hy
  simp [hy.2]

theorem IsSign.push {H : Type} [AddCommGroup H] [Module (ZMod 2) H] [Fintype H]
    {Q : ℕ} {a : G → ℤ} (h : IsSign Q a) (π : G →ₗ[ZMod 2] H) : IsSign Q (push π a) := by
  intro ψ; rw [spec_push]; exact h _

/-- Restriction of the coefficient function to a submodule containing its support. -/
def restr (W : Submodule (ZMod 2) G) (a : G → ℤ) (w : W) : ℤ := a w

theorem IsSign.restr {Q : ℕ} {a : G → ℤ} (h : IsSign Q a) (W : Submodule (ZMod 2) G)
    (hW : ∀ x, a x ≠ 0 → x ∈ W) : IsSign Q (PlateauedFourierRank.restr W a) := by
  intro ψ
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ψ
  have key : spec (PlateauedFourierRank.restr W a) ψ = spec a φ := by
    unfold spec PlateauedFourierRank.restr
    rw [← Finset.sum_subset (Finset.subset_univ (univ.filter (· ∈ W)))]
    · rw [Finset.sum_subtype (univ.filter (· ∈ W)) (p := (· ∈ W)) (by simp)]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [← hφ]; rfl
    · intro x _ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have : a x = 0 := by by_contra h'; exact hx (hW x h')
      simp [this]
  rw [key]; exact h φ

/-! ### Rank lemmas -/

omit [Fintype G] in
theorem vectorSpan_eq_span_of_zero_mem {s : Set G} (h0 : (0 : G) ∈ s) :
    vectorSpan (ZMod 2) s = Submodule.span (ZMod 2) s := by
  rw [vectorSpan_eq_span_vsub_set_right (ZMod 2) h0]
  congr 1
  ext x; simp

theorem finrank_span_le_affdim_add_one (s : Set G) (hs : s.Nonempty) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) s) ≤ finrank (ZMod 2) (vectorSpan (ZMod 2) s) + 1 := by
  obtain ⟨p, hp⟩ := hs
  have hle : Submodule.span (ZMod 2) s ≤ vectorSpan (ZMod 2) s ⊔ Submodule.span (ZMod 2) {p} := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_sup]
    refine ⟨x - p, vsub_mem_vectorSpan (ZMod 2) hx hp, p, Submodule.mem_span_singleton_self p, by abel⟩
  calc finrank (ZMod 2) (Submodule.span (ZMod 2) s)
      ≤ finrank (ZMod 2) ↥(vectorSpan (ZMod 2) s ⊔ Submodule.span (ZMod 2) {p}) :=
        Submodule.finrank_mono hle
    _ ≤ finrank (ZMod 2) (vectorSpan (ZMod 2) s) + finrank (ZMod 2) (Submodule.span (ZMod 2) ({p} : Set G)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := by
        have := finrank_span_le_card (R := ZMod 2) ({p} : Set G)
        simp at this
        omega

theorem affdim_translate (a : G → ℤ) (x0 : G) :
    affdim (fun y => a (y + x0)) = affdim a := by
  unfold affdim
  have : (supp (fun y => a (y + x0)) : Set G) = (-x0) +ᵥ (supp a : Set G) := by
    ext y
    simp only [mem_supp, Finset.mem_coe, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · intro h; exact ⟨y + x0, h, by abel⟩
    · rintro ⟨z, hz, rfl⟩; simpa using hz
  rw [this, vectorSpan_vadd]

theorem affdim_smul_sign (a : G → ℤ) (s : ℤ) (hs : s ≠ 0) :
    affdim (fun y => s * a y) = affdim a := by
  have : supp (fun y => s * a y) = supp a := by ext y; simp [hs]
  unfold affdim; rw [this]

end Spectral

end PlateauedFourierRank

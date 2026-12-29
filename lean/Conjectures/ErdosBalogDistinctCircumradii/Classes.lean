import Conjectures.ErdosBalogDistinctCircumradii.Polygon
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Rat
import Mathlib.NumberTheory.Real.Irrational

/-!
# Rational classes of arguments

Two arguments are in the same class if their difference is rational in turns. A homomorphism
`ψ` from `ℝ / ℤ` to `ℝ` whose kernel consists of the rational arguments orders the classes.
-/

namespace ErdosBalogDistinctCircumradii

open Finset
open scoped Pointwise

noncomputable section

/-- An argument is rational in turns if some positive multiple of it vanishes. -/
def IsRationalTurn (a : Turn) : Prop := ∃ N : ℕ, 0 < N ∧ N • a = 0

/-- The property that the kernel of `ψ` consists of the rational arguments. -/
def KernelRational (ψ : Turn →+ ℝ) : Prop := ∀ a, ψ a = 0 ↔ IsRationalTurn a

theorem exists_kernelRational : ∃ ψ : Turn →+ ℝ, KernelRational ψ := by
  let W : Submodule ℚ ℝ := Submodule.span ℚ {1}
  obtain ⟨g, hg⟩ := W.mkQ.exists_rightInverse_of_surjective W.range_mkQ
  have hginj : Function.Injective g := by
    intro x y hxy
    have := congrArg W.mkQ hxy
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hg] at this
  let f : ℝ →ₗ[ℚ] ℝ := g.comp W.mkQ
  have hf : ∀ x, f x = 0 ↔ ∃ q : ℚ, (q : ℝ) = x := by
    intro x
    rw [show f x = g (W.mkQ x) from rfl, map_eq_zero_iff g hginj, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    simp only [Rat.smul_def, mul_one]
  have hker : AddSubgroup.zmultiples (1 : ℝ) ≤ f.toAddMonoidHom.ker := by
    rw [AddSubgroup.zmultiples_le]
    exact (hf 1).mpr ⟨1, by norm_num⟩
  refine ⟨QuotientAddGroup.lift _ f.toAddMonoidHom hker, fun a => ?_⟩
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    change f x = 0 ↔ ∃ N : ℕ, 0 < N ∧ N • ((x : ℝ) : Turn) = 0
    rw [hf]
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨q.den, q.den_pos, ?_⟩
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨q.num, ?_⟩
      rw [zsmul_eq_mul, mul_one, nsmul_eq_mul]
      exact_mod_cast (Rat.den_mul_eq_num q).symm
    · rintro ⟨N, hN, h⟩
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
      obtain ⟨n, hn⟩ := h
      rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hn
      refine ⟨n / N, ?_⟩
      have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      push_cast; rw [hn]; field_simp

/-- Irrational arguments exist. -/
theorem exists_irrationalTurn : ∃ α : Turn, ¬ IsRationalTurn α := by
  refine ⟨((√2 : ℝ) : Turn), ?_⟩
  rintro ⟨N, hN, h⟩
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hn
  refine irrational_sqrt_two ⟨n / N, ?_⟩
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast; rw [hn]; field_simp

theorem third_rational : IsRationalTurn third :=
  ⟨3, by norm_num, (mem_mu (by norm_num)).mp ((third_mem_mu (by norm_num)).mpr dvd_rfl)⟩

/-! ### Differences of a finite set of real numbers -/

section Reals

variable {V : Finset ℝ}

/-- The differences with the least element and their negatives. -/
theorem least_differences (hV : V.Nonempty) :
    Disjoint (V.image (· - V.min' hV)) ((V.erase (V.min' hV)).image (V.min' hV - ·)) ∧
      V.image (· - V.min' hV) ∪ (V.erase (V.min' hV)).image (V.min' hV - ·) ⊆ V - V ∧
      (V.image (· - V.min' hV) ∪ (V.erase (V.min' hV)).image (V.min' hV - ·)).card + 1 =
        2 * V.card := by
  have hd : Disjoint (V.image (· - V.min' hV))
      ((V.erase (V.min' hV)).image (V.min' hV - ·)) := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h1
    obtain ⟨v, hv, h⟩ := mem_image.mp h2
    obtain ⟨hv0, hv⟩ := mem_erase.mp hv
    have g1 := V.min'_le u hu
    have g2 := lt_of_le_of_ne (V.min'_le v hv) (Ne.symm hv0)
    linarith
  refine ⟨hd, ?_, ?_⟩
  · refine union_subset ?_ ?_ <;> intro x hx <;> obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    · exact sub_mem_sub hu (V.min'_mem hV)
    · exact sub_mem_sub (V.min'_mem hV) (mem_erase.mp hu).2
  · rw [card_union_of_disjoint hd, card_image_of_injective _ sub_left_injective,
      card_image_of_injective _ sub_right_injective, card_erase_of_mem (V.min'_mem hV)]
    have := card_pos.mpr hV
    omega

theorem card_differences (hV : V.Nonempty) : 2 * V.card ≤ (V - V).card + 1 := by
  obtain ⟨-, h1, h2⟩ := least_differences hV
  have := card_le_card h1
  omega

/-- A set of `k` real numbers with `2 k - 1` differences is an arithmetic progression. -/
theorem progression_of_card (hV : 2 ≤ V.card) (h : (V - V).card + 1 ≤ 2 * V.card) :
    ∃ v₀ δ : ℝ, 0 < δ ∧ ∀ x, x ∈ V ↔ ∃ j < V.card, x = v₀ + j * δ := by
  have hne : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨-, h1, h2⟩ := least_differences hne
  have heq := eq_of_subset_of_card_le h1 (by omega)
  set v₀ := V.min' hne with hv₀
  have hv0 : v₀ ∈ V := V.min'_mem hne
  -- a nonnegative difference is a difference with the least element
  have key : ∀ u ∈ V, ∀ v ∈ V, u ≤ v → v₀ + (v - u) ∈ V := by
    intro u hu v hv huv
    have hm : v - u ∈ V - V := sub_mem_sub hv hu
    rw [← heq] at hm
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨w, hw, hwe⟩ := mem_image.mp hm
      rwa [← hwe, add_sub_cancel]
    · obtain ⟨w, hw, hwe⟩ := mem_image.mp hm
      obtain ⟨hw0, hw⟩ := mem_erase.mp hw
      have := lt_of_le_of_ne (V.min'_le w hw) (Ne.symm hw0)
      linarith
  have hne' : (V.erase v₀).Nonempty := card_pos.mp (by rw [card_erase_of_mem hv0]; omega)
  set v₁ := (V.erase v₀).min' hne' with hv₁
  obtain ⟨h10, hv1⟩ := mem_erase.mp ((V.erase v₀).min'_mem hne')
  have h01 : v₀ < v₁ := lt_of_le_of_ne (V.min'_le _ hv1) (Ne.symm h10)
  set δ := v₁ - v₀ with hδ
  have hδ0 : 0 < δ := sub_pos.mpr h01
  have step : ∀ v ∈ V, v ≠ v₀ → v - δ ∈ V ∧ v₀ ≤ v - δ := by
    intro v hv hvv
    have h3 : v₁ ≤ v := (V.erase v₀).min'_le v (mem_erase.mpr ⟨hvv, hv⟩)
    have h4 := key v₁ hv1 v hv h3
    refine ⟨by rwa [show v - δ = v₀ + (v - v₁) by rw [hδ]; ring], by rw [hδ]; linarith⟩
  have all : ∀ n : ℕ, ∀ v ∈ V, v < v₀ + n * δ → ∃ j : ℕ, v = v₀ + j * δ := by
    intro n
    induction n with
    | zero =>
      intro v hv h
      have := V.min'_le v hv
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      linarith
    | succ n ih =>
      intro v hv h
      by_cases hvv : v = v₀
      · exact ⟨0, by simp [hvv]⟩
      · obtain ⟨j, hj⟩ := ih _ (step v hv hvv).1 (by push_cast at h; linarith)
        exact ⟨j + 1, by push_cast; linarith⟩
  have down : ∀ j : ℕ, v₀ + j * δ ∈ V → ∀ i ≤ j, v₀ + i * δ ∈ V := by
    intro j
    induction j with
    | zero => intro h i hi; rwa [Nat.le_zero.mp hi]
    | succ j ih =>
      intro h i hi
      rcases Nat.lt_or_ge j i with h' | h'
      · rwa [show i = j + 1 by omega]
      · refine ih ?_ i h'
        have h3 := (step _ h (by push_cast; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])).1
        rwa [show v₀ + ((j + 1 : ℕ) : ℝ) * δ - δ = v₀ + j * δ by push_cast; ring] at h3
  have hinj : Function.Injective fun j : ℕ => v₀ + (j : ℝ) * δ := fun a b hab => by
    exact_mod_cast mul_right_cancel₀ hδ0.ne' (add_left_cancel hab)
  have hsub : V ⊆ (range V.card).image fun j : ℕ => v₀ + (j : ℝ) * δ := by
    intro v hv
    obtain ⟨n, hn⟩ := exists_nat_gt ((v - v₀) / δ)
    obtain ⟨j, rfl⟩ := all n v hv (by rw [div_lt_iff₀ hδ0] at hn; linarith)
    refine mem_image.mpr ⟨j, mem_range.mpr ?_, rfl⟩
    have h3 : ((range (j + 1)).image fun j : ℕ => v₀ + (j : ℝ) * δ) ⊆ V := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact down j hv i (Nat.lt_succ_iff.mp (mem_range.mp hi))
    have h4 := card_le_card h3
    rw [card_image_of_injective _ hinj, card_range] at h4
    exact h4
  have hfin := eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ hinj, card_range])
  refine ⟨v₀, δ, hδ0, fun x => ?_⟩
  conv_lhs => rw [hfin]
  simp only [mem_image, mem_range, eq_comm]

end Reals

/-! ### The class count -/

section Count

variable {ψ : Turn →+ ℝ} {A : Finset Turn}

theorem image_differences (ψ : Turn →+ ℝ) (A : Finset Turn) :
    (A - A).image ψ = A.image ψ - A.image ψ := by
  ext w
  simp only [mem_image, mem_sub]
  constructor
  · rintro ⟨-, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (map_sub ψ a b).symm⟩
  · rintro ⟨-, ⟨a, ha, rfl⟩, -, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, b, hb, rfl⟩, map_sub ψ a b⟩

/-- The arguments of `A` in a class. -/
def fiber (ψ : Turn →+ ℝ) (A : Finset Turn) (v : ℝ) : Finset Turn := A.filter fun a => ψ a = v

theorem mem_fiber {v : ℝ} {a : Turn} : a ∈ fiber ψ A v ↔ a ∈ A ∧ ψ a = v := mem_filter

theorem fiber_sub_subset (v w : ℝ) :
    fiber ψ A v - fiber ψ A w ⊆ fiber ψ (A - A) (v - w) := by
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
  obtain ⟨ha, ha'⟩ := mem_fiber.mp ha
  obtain ⟨hb, hb'⟩ := mem_fiber.mp hb
  exact mem_fiber.mpr ⟨sub_mem_sub ha hb, by rw [map_sub, ha', hb']⟩

theorem fiber_nonempty {v : ℝ} (hv : v ∈ A.image ψ) : (fiber ψ A v).Nonempty := by
  obtain ⟨a, ha, h⟩ := mem_image.mp hv
  exact ⟨a, mem_fiber.mpr ⟨ha, h⟩⟩

theorem card_fiber_le {v w : ℝ} (hv : v ∈ A.image ψ) (hw : w ∈ A.image ψ) :
    max (fiber ψ A v).card (fiber ψ A w).card ≤ (fiber ψ (A - A) (v - w)).card := by
  obtain ⟨a, ha⟩ := fiber_nonempty hv
  obtain ⟨b, hb⟩ := fiber_nonempty hw
  refine max_le ?_ ?_
  · rw [← card_image_of_injective (fiber ψ A v) (sub_left_injective (b := b))]
    refine card_le_card fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact fiber_sub_subset v w (sub_mem_sub hy hb)
  · rw [← card_image_of_injective (fiber ψ A w) (sub_right_injective (b := a))]
    refine card_le_card fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact fiber_sub_subset v w (sub_mem_sub ha hy)

theorem card_eq_sum_fiber (ψ : Turn →+ ℝ) (A : Finset Turn) :
    A.card = ∑ v ∈ A.image ψ, (fiber ψ A v).card := card_eq_sum_card_image ψ A

/-- The first inequality in (3) of the source. The class with the least image is `A₁`. -/
theorem class_count (hA : (A.image ψ).Nonempty) :
    (fiber ψ (A - A) 0).card + 2 * ∑ v ∈ (A.image ψ).erase ((A.image ψ).min' hA),
      max (fiber ψ A v).card (fiber ψ A ((A.image ψ).min' hA)).card ≤ (A - A).card := by
  set V := A.image ψ with hV
  set v₀ := V.min' hA with hv₀
  have hv0 : v₀ ∈ V := V.min'_mem hA
  obtain ⟨hd, hsub, -⟩ := least_differences hA
  have himg : (A - A).image ψ = V - V := by rw [hV, image_differences]
  rw [card_eq_sum_fiber ψ (A - A), himg]
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  rw [sum_union hd, sum_image (fun _ _ _ _ h => sub_left_injective h),
    sum_image (fun _ _ _ _ h => sub_right_injective h), ← add_sum_erase V _ hv0]
  simp only [← hv₀, sub_self]
  have h1 := sum_le_sum (s := V.erase v₀) fun v hv =>
    card_fiber_le (ψ := ψ) (A := A) (mem_erase.mp hv).2 hv0
  have h2 := sum_le_sum (s := V.erase v₀) fun v hv =>
    card_fiber_le (ψ := ψ) (A := A) hv0 (mem_erase.mp hv).2
  simp only [max_comm (fiber ψ A v₀).card] at h2
  rw [← hV]
  omega

/-- The rational differences are at least as many as the elements of any class. -/
theorem card_fiber_le_zero {v : ℝ} (hv : v ∈ A.image ψ) :
    (fiber ψ A v).card ≤ (fiber ψ (A - A) 0).card := by
  have := card_fiber_le (ψ := ψ) hv hv
  rwa [max_self, sub_self] at this

/-- The second inequality in (3), multiplied by the number `k` of classes. -/
theorem class_count_mul (hA : (A.image ψ).Nonempty) :
    (A.image ψ).card * (fiber ψ (A - A) 0).card + 2 * (A.image ψ).card * A.card ≤
      (A.image ψ).card * (A - A).card + 2 * A.card := by
  have h1 := class_count (ψ := ψ) hA
  set V := A.image ψ with hV
  set v₀ := V.min' hA with hv₀
  have hv0 : v₀ ∈ V := V.min'_mem hA
  set M := ∑ v ∈ V.erase v₀, max (fiber ψ A v).card (fiber ψ A v₀).card with hM
  have h2 : (V.card - 1) * (fiber ψ A v₀).card ≤ M := by
    rw [← card_erase_of_mem hv0, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v _ => le_max_right _ _
  have h3 : A.card ≤ M + (fiber ψ A v₀).card := by
    rw [card_eq_sum_fiber ψ A, ← hV, ← sum_erase_add V _ hv0]
    exact Nat.add_le_add_right (sum_le_sum fun v _ => le_max_left _ _) _
  obtain ⟨k, hk⟩ : ∃ k, V.card = k + 1 := ⟨V.card - 1, by have := card_pos.mpr hA; omega⟩
  rw [hk] at h2 ⊢
  rw [Nat.add_sub_cancel] at h2
  nlinarith [Nat.mul_le_mul_left (k + 1) h1, Nat.mul_le_mul_left k h3]

theorem card_le_mul_zero : A.card ≤ (A.image ψ).card * (fiber ψ (A - A) 0).card := by
  rw [card_eq_sum_fiber ψ A, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun v hv => card_fiber_le_zero hv

/-- **Estimate (3) of the source.** With `k` classes, `|A - A| ≥ (2 - 1 / k) |A|`. -/
theorem class_estimate (hA : (A.image ψ).Nonempty) :
    2 * (A.image ψ).card * A.card ≤ (A.image ψ).card * (A - A).card + A.card := by
  have h1 := class_count_mul (ψ := ψ) hA
  have h2 := card_le_mul_zero (ψ := ψ) (A := A)
  omega

end Count

/-! ### Full classes -/

section Full

variable {ψ : Turn →+ ℝ} {A : Finset Turn} {h : ℕ}

/-- The difference set is a union of cosets of the subgroup of order `h`, one for each value
of `ψ`. -/
def IsFull (ψ : Turn →+ ℝ) (A : Finset Turn) (h : ℕ) : Prop :=
  (∀ d ∈ A - A, ∀ e, h • e = h • d → e ∈ A - A) ∧
    ∀ d ∈ A - A, ∀ e ∈ A - A, ψ d = ψ e → h • d = h • e

theorem card_coset (hh : 0 < h) (d : Turn) : ((mu h).image (· + d)).card = h := by
  rw [card_image_of_injective _ (add_left_injective d), card_mu hh]

theorem mem_coset (hh : 0 < h) {d e : Turn} : e ∈ (mu h).image (· + d) ↔ h • e = h • d := by
  simp only [mem_image, mem_mu hh]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [smul_add, hx, zero_add]
  · intro he; exact ⟨e - d, by rw [smul_sub, he, sub_self], sub_add_cancel e d⟩

theorem eq_of_smul_eq (ψ : Turn →+ ℝ) (hh : 0 < h) {d e : Turn} (hde : h • d = h • e) :
    ψ d = ψ e := by
  have := congrArg ψ hde
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hh.ne') this

theorem IsFull.card (hf : IsFull ψ A h) (hh : 0 < h) :
    (A - A).card = (A.image ψ - A.image ψ).card * h := by
  rw [← image_differences]
  refine (card_eq_sum_card_image ψ (A - A)).trans (sum_const_nat fun w hw => ?_)
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hw
  refine Eq.trans ?_ (card_coset hh d)
  congr 1
  ext e
  rw [mem_filter, mem_coset hh]
  constructor
  · exact fun he => hf.2 e he.1 d hd he.2
  · exact fun he => ⟨hf.1 d hd e he, eq_of_smul_eq ψ hh he⟩

theorem IsFull.third_mem (hψ : KernelRational ψ) (hf : IsFull ψ A h) (hh : 0 < h)
    (hA : A.Nonempty) : third ∈ A - A ↔ 3 ∣ h := by
  obtain ⟨a, ha⟩ := hA
  have h0 : (0 : Turn) ∈ A - A := by rw [← sub_self a]; exact sub_mem_sub ha ha
  rw [← third_mem_mu hh, mem_mu hh]
  constructor
  · intro h3
    rw [hf.2 _ h3 0 h0 (by rw [(hψ _).mpr third_rational, map_zero]), smul_zero]
  · intro h3; exact hf.1 0 h0 _ (by rw [h3, smul_zero])

/-- The subgroups of orders `a ≠ b` have at least `2 min a b` elements together. -/
theorem card_mu_union {a b : ℕ} (ha : 0 < a) (hab : a < b) : 2 * a ≤ (mu a ∪ mu b).card := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  have h1 := card_union_add_card_inter (mu a) (mu b)
  have h2 : (mu a ∩ mu b).card ≤ Nat.gcd a b := by
    rw [← card_mu hg]
    refine card_le_card fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    rw [mem_mu ha, ← addOrderOf_dvd_iff_nsmul_eq_zero] at hx1
    rw [mem_mu (by omega), ← addOrderOf_dvd_iff_nsmul_eq_zero] at hx2
    rw [mem_mu hg, ← addOrderOf_dvd_iff_nsmul_eq_zero]
    exact Nat.dvd_gcd hx1 hx2
  have h3 : Nat.gcd a b ≤ b - a :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b))
  rw [card_mu ha, card_mu (by omega)] at h1
  omega

/-- **Structure for a fixed number of classes.** If `|A| = m` is large, `A` has `k` classes and
`|A - A| ≤ (2 - 1 / k) m + C`, then `A - A` consists of `2 k - 1` cosets of a subgroup of
order `h ≥ m / k`. -/
theorem class_structure {k C : ℕ} (hk : (A.image ψ).card = k) (hk1 : 1 ≤ k) (hC : 1 ≤ C)
    (hm : 3 * k ^ 2 * C ≤ A.card)
    (hD : k * (A - A).card + A.card ≤ 2 * k * A.card + k * C) :
    ∃ h, 0 < h ∧ A.card ≤ k * h ∧ IsFull ψ A h ∧
      (A.image ψ - A.image ψ).card + 1 = 2 * k := by
  have hne : (A.image ψ).Nonempty := card_pos.mp (by omega)
  set V := A.image ψ with hV
  set D₀ := (fiber ψ (A - A) 0).card with hD₀
  have e1 : k * D₀ + 2 * k * A.card ≤ k * (A - A).card + 2 * A.card := by
    have := class_count_mul (ψ := ψ) hne; rwa [← hV, hk] at this
  have e2 : k * D₀ ≤ A.card + k * C := by omega
  have e3 : ∀ v ∈ V, 2 * D₀ < 3 * (fiber ψ A v).card := by
    intro v hv
    have h1 : A.card ≤ (fiber ψ A v).card + (k - 1) * D₀ := by
      rw [card_eq_sum_fiber ψ A, ← hV, ← add_sum_erase V _ hv, ← hk, ← card_erase_of_mem hv,
        ← smul_eq_mul, ← sum_const]
      exact Nat.add_le_add_left (sum_le_sum fun w hw => card_fiber_le_zero (mem_erase.mp hw).2) _
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h1
    by_contra hc
    push Not at hc
    have h2 := Nat.mul_le_mul_left (l + 1) h1
    have h3 := Nat.mul_le_mul_left (l + 1) hc
    have h4 := Nat.mul_le_mul_left l e2
    nlinarith [Nat.zero_le (l * C)]
  have e4 : ∀ v ∈ V, (fiber ψ A v - fiber ψ A v).card ≤ D₀ := fun v _ =>
    card_le_card (by have := fiber_sub_subset (ψ := ψ) (A := A) v v; rwa [sub_self] at this)
  have e5 : ∀ v ∈ V, (fiber ψ A v).card ≤ (fiber ψ A v - fiber ψ A v).card := by
    intro v hv
    obtain ⟨b, hb⟩ := fiber_nonempty hv
    rw [← card_image_of_injective (fiber ψ A v) (sub_left_injective (b := b))]
    refine card_le_card fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact sub_mem_sub hy hb
  have e6 : ∀ v ∈ V, fiber ψ A v - fiber ψ A v = mu (fiber ψ A v - fiber ψ A v).card :=
    fun v hv => small_diff (by have := e3 v hv; have := e4 v hv; omega)
  have hlt : ∀ v ∈ V, ∀ w ∈ V,
      ¬ (fiber ψ A v - fiber ψ A v).card < (fiber ψ A w - fiber ψ A w).card := by
    intro v hv w hw hvw
    have h1 := card_mu_union (by have := card_pos.mpr (fiber_nonempty hv); have := e5 v hv; omega)
      hvw
    rw [← e6 v hv, ← e6 w hw] at h1
    have h2 : (fiber ψ A v - fiber ψ A v) ∪ (fiber ψ A w - fiber ψ A w) ⊆ fiber ψ (A - A) 0 := by
      have g1 := fiber_sub_subset (ψ := ψ) (A := A) v v
      have g2 := fiber_sub_subset (ψ := ψ) (A := A) w w
      rw [sub_self] at g1 g2
      exact union_subset g1 g2
    have h3 := card_le_card h2
    have := e3 v hv
    have := e5 v hv
    omega
  obtain ⟨v₁, hv₁⟩ := hne
  set h := (fiber ψ A v₁ - fiber ψ A v₁).card with hh
  have hcom : ∀ v ∈ V, (fiber ψ A v - fiber ψ A v).card = h := fun v hv => by
    have := hlt v hv v₁ hv₁; have := hlt v₁ hv₁ v hv; omega
  have hh0 : 0 < h := (card_pos.mpr (fiber_nonempty hv₁)).trans_le (e5 v₁ hv₁)
  have hmh : A.card ≤ k * h := by
    rw [card_eq_sum_fiber ψ A, ← hV, ← hk, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => (e5 v hv).trans_eq (hcom v hv)
  have hbig : ∀ v ∈ V, h < 2 * (fiber ψ A v).card := by
    intro v hv
    have := e3 v hv; have := e4 v₁ hv₁; omega
  have hcos : ∀ v ∈ V, ∀ a ∈ fiber ψ A v, ∀ b ∈ fiber ψ A v, a - b ∈ mu h := by
    intro v hv a ha b hb
    rw [← hcom v hv, ← e6 v hv]; exact sub_mem_sub ha hb
  have hf1 : ∀ d ∈ A - A, ∀ e, h • e = h • d → e ∈ A - A := by
    intro d hd e he
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
    have hva := mem_image_of_mem ψ ha
    have hvb := mem_image_of_mem ψ hb
    have := diff_full hh0 (A := fiber ψ A (ψ a)) (B := fiber ψ A (ψ b)) (a := a) (b := b) (d := e)
      (fun x hx => hcos _ hva x hx a (mem_fiber.mpr ⟨ha, rfl⟩))
      (fun x hx => hcos _ hvb x hx b (mem_fiber.mpr ⟨hb, rfl⟩))
      (by have := hbig _ hva; have := hbig _ hvb; omega)
      (by rw [mem_mu hh0, smul_sub, he, sub_self])
    exact sub_subset_sub (filter_subset _ _) (filter_subset _ _) this
  -- count the cosets
  set E := (A - A).image fun d => h • d with hE
  have c1 : (A - A).card = E.card * h := by
    refine (card_eq_sum_card_image (fun d => h • d) (A - A)).trans (sum_const_nat fun w hw => ?_)
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hw
    refine Eq.trans ?_ (card_coset hh0 d)
    congr 1
    ext e
    rw [mem_filter, mem_coset hh0]
    exact ⟨fun he => he.2, fun he => ⟨hf1 d hd e he, he⟩⟩
  have c2 : E.card ≤ 2 * k - 1 := by
    by_contra hc
    have h1 : 2 * k * h ≤ (A - A).card := by
      rw [c1]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 := Nat.mul_le_mul_left k h1
    have h3 := Nat.mul_le_mul_left (2 * k - 1) hmh
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (l + 1) - 1 = 2 * l + 1 by omega] at h3
    have h4 : (l + 1) * h ≤ (l + 1) * C := by nlinarith
    have h5 : h ≤ C := Nat.le_of_mul_le_mul_left h4 (by omega)
    have h6 := Nat.mul_le_mul_left (l + 1) h5
    nlinarith [Nat.zero_le (l * C), Nat.zero_le (l * l * C)]
  have c3 : E.image (fun w => ψ w / h) = V - V := by
    rw [hE, image_image, hV, ← image_differences]
    refine image_congr fun d _ => ?_
    simp only [Function.comp_apply, map_nsmul, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hh0.ne')
  have c4 := card_differences (V := V) ⟨v₁, hv₁⟩
  have c5 : (V - V).card ≤ E.card := c3 ▸ card_image_le
  refine ⟨h, hh0, hmh, ⟨hf1, fun d hd e he hde => ?_⟩, by omega⟩
  have hinj : Set.InjOn (fun w => ψ w / h) (E : Set Turn) :=
    card_image_iff.mp (by rw [c3]; omega)
  refine hinj (mem_image_of_mem _ hd) (mem_image_of_mem _ he) ?_
  simp only [map_nsmul, nsmul_eq_mul, hde]

end Full

/-! ### Rotated polygons -/

/-- The arguments of `A` lie in the `k` cosets `g + j α + H` for `0 ≤ j < k`, where `H` is the
subgroup of order `h` and `α` is irrational in turns. -/
def IsRotatedArgs (A : Finset Turn) (k h : ℕ) : Prop :=
  ∃ g α : Turn, ¬ IsRationalTurn α ∧ ∀ a ∈ A, ∃ j < k, h • a = h • (g + j • α)

section Rotated

variable {ψ : Turn →+ ℝ} {A : Finset Turn} {h k : ℕ}

/-- The class images form an arithmetic progression, and the classes are consecutive rotations of
one polygon by a single angle. -/
theorem IsFull.isRotatedArgs (hψ : KernelRational ψ) (hf : IsFull ψ A h)
    (hk : (A.image ψ).card = k) (hk2 : 2 ≤ k)
    (hV : (A.image ψ - A.image ψ).card + 1 = 2 * k) : IsRotatedArgs A k h := by
  obtain ⟨v₀, δ, hδ, hprog⟩ := progression_of_card (V := A.image ψ) (by omega) (by omega)
  rw [hk] at hprog
  obtain ⟨g, hg, hg'⟩ := mem_image.mp ((hprog v₀).mpr ⟨0, by omega, by simp⟩)
  obtain ⟨g₁, hg₁, hg₁'⟩ := mem_image.mp ((hprog (v₀ + δ)).mpr ⟨1, by omega, by simp⟩)
  have hα : ψ (g₁ - g) = δ := by rw [map_sub, hg', hg₁']; ring
  refine ⟨g, g₁ - g, fun hr => hδ.ne' (hα ▸ (hψ _).mpr hr), ?_⟩
  have key : ∀ j : ℕ, j < k → ∀ a ∈ A, ψ a = v₀ + j * δ → h • a = h • (g + j • (g₁ - g)) := by
    intro j
    induction j with
    | zero =>
      intro _ a ha hav
      have h1 := hf.2 (a - g) (sub_mem_sub ha hg) (g - g) (sub_mem_sub hg hg)
        (by rw [map_sub, hav, hg']; simp)
      rw [sub_self, smul_zero, smul_sub, sub_eq_zero] at h1
      rw [h1, zero_smul, add_zero]
    | succ j ih =>
      intro hj a ha hav
      obtain ⟨b, hb, hb'⟩ := mem_image.mp ((hprog (v₀ + j * δ)).mpr ⟨j, by omega, rfl⟩)
      have h1 := hf.2 (a - b) (sub_mem_sub ha hb) (g₁ - g) (sub_mem_sub hg₁ hg)
        (by rw [map_sub, hav, hb', hα]; push_cast; ring)
      rw [smul_sub, sub_eq_iff_eq_add, ih (by omega) b hb hb', ← smul_add] at h1
      rw [h1, succ_nsmul]
      congr 1; abel
  intro a ha
  obtain ⟨j, hj, hja⟩ := (hprog (ψ a)).mp (mem_image_of_mem ψ ha)
  exact ⟨j, hj, key j hj a ha hja⟩

/-- The converse. If fewer than half the vertices of one polygon are missing, then every coset of
differences is full and there are exactly `k` classes. -/
theorem IsRotatedArgs.isFull (hψ : KernelRational ψ) (hr : IsRotatedArgs A k h) (hh : 0 < h)
    (hk : 1 ≤ k) (hA : 2 * (k * h) < 2 * A.card + h) :
    IsFull ψ A h ∧ (A.image ψ).card = k ∧ (A.image ψ - A.image ψ).card + 1 = 2 * k := by
  classical
  obtain ⟨g, α, hα, hcos⟩ := hr
  have hα0 : ψ α ≠ 0 := fun h => hα ((hψ α).mp h)
  let F : ℕ → Finset Turn := fun j => A.filter fun a => h • a = h • (g + j • α)
  have hFψ : ∀ j, ∀ a ∈ F j, ψ a = ψ g + j * ψ α := by
    intro j a ha
    rw [eq_of_smul_eq ψ hh (mem_filter.mp ha).2, map_add, map_nsmul, nsmul_eq_mul]
  have hFle : ∀ j, (F j).card ≤ h := by
    intro j
    rw [← card_coset hh (g + j • α)]
    exact card_le_card fun a ha => (mem_coset hh).mpr (mem_filter.mp ha).2
  have hFbig : ∀ j < k, h < 2 * (F j).card := by
    intro j hj
    have h1 : A ⊆ (range k).biUnion F := by
      intro a ha
      obtain ⟨i, hi, hia⟩ := hcos a ha
      exact mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨ha, hia⟩⟩
    have h2 := (card_le_card h1).trans card_biUnion_le
    rw [← add_sum_erase _ _ (mem_range.mpr hj)] at h2
    have h3 : ∑ i ∈ (range k).erase j, (F i).card ≤ (k - 1) * h := by
      refine (sum_le_card_nsmul _ _ h fun i _ => hFle i).trans_eq ?_
      rw [card_erase_of_mem (mem_range.mpr hj), card_range, smul_eq_mul]
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h3
    rw [add_mul, one_mul] at hA
    omega
  have hinj : Function.Injective fun j : ℕ => ψ g + j * ψ α := fun a b hab => by
    exact_mod_cast mul_right_cancel₀ hα0 (add_left_cancel hab)
  have hV : A.image ψ = (range k).image fun j : ℕ => ψ g + j * ψ α := by
    ext v
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨j, hj, hja⟩ := hcos a ha
      exact ⟨j, hj, (hFψ j a (mem_filter.mpr ⟨ha, hja⟩)).symm⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (F j).card by have := hFbig j hj; omega)
      exact ⟨a, (mem_filter.mp ha).1, hFψ j a ha⟩
  have hVc : (A.image ψ).card = k := by rw [hV, card_image_of_injective _ hinj, card_range]
  refine ⟨⟨?_, ?_⟩, hVc, ?_⟩
  · intro d hd e he
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
    obtain ⟨i, hi, hia⟩ := hcos a ha
    obtain ⟨j, hj, hjb⟩ := hcos b hb
    have := diff_full hh (A := F i) (B := F j) (a := a) (b := b) (d := e)
      (fun x hx => by rw [mem_mu hh, smul_sub, (mem_filter.mp hx).2, hia, sub_self])
      (fun x hx => by rw [mem_mu hh, smul_sub, (mem_filter.mp hx).2, hjb, sub_self])
      (by have := hFbig i hi; have := hFbig j hj; omega)
      (by rw [mem_mu hh, smul_sub, he, sub_self])
    exact sub_subset_sub (filter_subset _ _) (filter_subset _ _) this
  · intro d hd e he hde
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
    obtain ⟨a', ha', b', hb', rfl⟩ := mem_sub.mp he
    obtain ⟨i, hi, hia⟩ := hcos a ha
    obtain ⟨j, hj, hjb⟩ := hcos b hb
    obtain ⟨i', hi', hia'⟩ := hcos a' ha'
    obtain ⟨j', hj', hjb'⟩ := hcos b' hb'
    rw [map_sub, map_sub, hFψ i a (mem_filter.mpr ⟨ha, hia⟩), hFψ j b (mem_filter.mpr ⟨hb, hjb⟩),
      hFψ i' a' (mem_filter.mpr ⟨ha', hia'⟩), hFψ j' b' (mem_filter.mpr ⟨hb', hjb'⟩)] at hde
    have h1 : i + j' = i' + j := by
      have : ((i + j' : ℕ) : ℝ) * ψ α = ((i' + j : ℕ) : ℝ) * ψ α := by push_cast; linarith
      exact_mod_cast mul_right_cancel₀ hα0 this
    have h2 : i • α + j' • α = i' • α + j • α := by rw [← add_smul, ← add_smul, h1]
    rw [smul_sub, smul_sub, hia, hjb, hia', hjb', ← smul_sub, ← smul_sub]
    congr 1
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, sub_eq_sub_iff_add_eq_add, h2]
  · have h1 := card_differences (V := A.image ψ) (card_pos.mp (by omega))
    have h2 : A.image ψ - A.image ψ ⊆
        (Ioo (-(k : ℤ)) k).image fun j : ℤ => (j : ℝ) * ψ α := by
      intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hx
      rw [hV] at hu hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      rw [mem_range] at hi hj
      exact mem_image.mpr ⟨(i : ℤ) - j, mem_Ioo.mpr ⟨by omega, by omega⟩, by push_cast; ring⟩
    have h3 := (card_le_card h2).trans card_image_le
    rw [Int.card_Ioo] at h3
    omega

/-- Existence of the rotated configurations. -/
theorem exists_rotatedArgs {k h m : ℕ} (hh : 0 < h) (hm : m ≤ k * h) :
    ∃ A : Finset Turn, A.card = m ∧ IsRotatedArgs A k h := by
  classical
  obtain ⟨α, hα⟩ := exists_irrationalTurn
  let B := (range k).biUnion fun j => (mu h).image (· + j • α)
  have hB : B.card = k * h := by
    rw [card_biUnion]
    · simp only [card_coset hh, sum_const, card_range, smul_eq_mul]
    · intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro x hx hy
      have h1 := ((mem_coset hh).mp hx).symm.trans ((mem_coset hh).mp hy)
      obtain ⟨ψ, hψ⟩ := exists_kernelRational
      have h2 := eq_of_smul_eq ψ hh h1
      rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h2
      exact hij (by exact_mod_cast mul_right_cancel₀ (fun h => hα ((hψ α).mp h)) h2)
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := B) (n := m) (by omega)
  refine ⟨A, hc, 0, α, hα, fun a ha => ?_⟩
  obtain ⟨j, hj, hja⟩ := mem_biUnion.mp (hA ha)
  exact ⟨j, mem_range.mp hj, by rw [zero_add]; exact (mem_coset hh).mp hja⟩

end Rotated

end

end ErdosBalogDistinctCircumradii

import Conjectures.ErdosBalogDistinctCircumradii.Classes
import Conjectures.ErdosBalogDistinctCircumradii.Minimum
import Mathlib.GroupTheory.Torsion

/-!
# The first minimum outside the centered regular polygons
-/

namespace ErdosBalogDistinctCircumradii

open Finset
open scoped Pointwise

noncomputable section

/-- `P` consists of a point `c` and of points on `k` regular `h`-gons with center `c` and one
common radius. The polygons are the solutions of `(z - c) ^ h = a * u ^ j` for `0 ≤ j < k`. Since
`u` is not a root of unity, consecutive polygons differ by a rotation through an angle that is
irrational in turns. -/
def IsRotatedSelection (P : Finset ℂ) (k h : ℕ) : Prop :=
  1 ≤ h ∧ ∃ c ∈ P, ∃ a u : ℂ, a ≠ 0 ∧ ‖u‖ = 1 ∧ (∀ n : ℕ, 0 < n → u ^ n ≠ 1) ∧
    ∀ z ∈ P, z ≠ c → ∃ j < k, (z - c) ^ h = a * u ^ j

/-- The number of classes of `A` modulo rational turns. -/
def classCount (A : Finset Turn) : ℕ := by
  classical
  exact (A.image (QuotientAddGroup.mk (s := AddCommGroup.torsion Turn))).card

/-- `P` consists of a point and points on a circle around it whose arguments form `k` classes
modulo rational turns. -/
def HasClasses (P : Finset ℂ) (k : ℕ) : Prop :=
  ∃ (c : ℂ) (ρ : ℝ) (A : Finset Turn), 0 < ρ ∧ P = centered c ρ A ∧ classCount A = k

/-- The value `b_k(h) = ⌈(2 k - 1) h / 2⌉ - 1_{3 ∣ h}` of the source. -/
def classValue (k h : ℕ) : ℕ := ((2 * k - 1) * h + 1) / 2 - if 3 ∣ h then 1 else 0

/-! ### Arithmetic -/

theorem classValue_minimum {k h₀ h : ℕ} (hk : 2 ≤ k) (h0 : 1 ≤ h₀) (hh : h₀ ≤ h) :
    classValue k h₀ ≤ classValue k h ∧
      (classValue k h = classValue k h₀ ↔ h = h₀ ∨ (k = 2 ∧ h = h₀ + 1 ∧ h₀ % 6 = 5)) := by
  unfold classValue
  simp only [Nat.dvd_iff_mod_eq_zero]
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · obtain rfl : k = 2 := by omega
    have h4 : h = h₀ ∨ h = h₀ + 1 ∨ h₀ + 2 ≤ h := by omega
    rcases h4 with rfl | rfl | h4
    · simp
    · split_ifs <;> omega
    · split_ifs <;> omega
  · rcases hh.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨d, rfl⟩ : ∃ d, h = h₀ + d := ⟨h - h₀, by omega⟩
      have h1 : 5 * d ≤ (2 * k - 1) * d := Nat.mul_le_mul_right _ (by omega)
      rw [mul_add]
      have h2 : 5 * h₀ ≤ (2 * k - 1) * h₀ := Nat.mul_le_mul_right _ (by omega)
      split_ifs <;> omega

/-- The least order `⌈m / k⌉`. -/
def leastOrder (m k : ℕ) : ℕ := (m + k - 1) / k

theorem leastOrder_spec {m k : ℕ} (hk : 1 ≤ k) :
    m ≤ k * leastOrder m k ∧ k * leastOrder m k ≤ m + k - 1 ∧
      ∀ h, m ≤ k * h → leastOrder m k ≤ h := by
  unfold leastOrder
  have h1 := Nat.div_add_mod (m + k - 1) k
  have h2 := Nat.mod_lt (m + k - 1) (show 0 < k by omega)
  refine ⟨by omega, by omega, fun h hh => ?_⟩
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, mul_comm h k]
  omega

/-! ### Classes and rotated polygons -/

theorem card_image_le_of_rel {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ a ∈ s, ∀ b ∈ s, g a = g b → f a = f b) :
    (s.image f).card ≤ (s.image g).card := by
  have hex : ∀ x ∈ s.image f, ∃ a, a ∈ s ∧ f a = x := fun x hx => by simpa using hx
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  have : Nonempty α := ⟨a₀⟩
  choose! r hr using hex
  refine card_le_card_of_injOn (fun x => g (r x)) (fun x hx => ?_) fun x hx y hy hxy => ?_
  · exact mem_image_of_mem g (hr x hx).1
  · rw [← (hr x hx).2, ← (hr y hy).2]
    exact h _ (hr x hx).1 _ (hr y hy).1 hxy

theorem classCount_eq {ψ : Turn →+ ℝ} (hψ : KernelRational ψ) (A : Finset Turn) :
    (A.image ψ).card = classCount A := by
  classical
  have key : ∀ a b : Turn, ψ a = ψ b ↔
      (a : Turn ⧸ AddCommGroup.torsion Turn) = (b : Turn ⧸ AddCommGroup.torsion Turn) := by
    intro a b
    rw [← sub_eq_zero, ← map_sub, hψ, QuotientAddGroup.eq_iff_sub_mem]
    exact (isOfFinAddOrder_iff_nsmul_eq_zero (x := a - b)).symm
  unfold classCount
  exact le_antisymm (card_image_le_of_rel A _ _ fun a _ b _ h => (key a b).mpr h)
    (card_image_le_of_rel A _ _ fun a _ b _ h => (key a b).mp h)

theorem classCount_pos {A : Finset Turn} (hA : A.Nonempty) : 1 ≤ classCount A := by
  classical
  exact card_pos.mpr (hA.image _)

/-- **Estimate (3) of the source**, uniformly in the number `k` of classes, multiplied by `k`. -/
theorem class_difference_bound {A : Finset Turn} (hA : A.Nonempty) :
    2 * classCount A * A.card ≤ classCount A * (A - A).card + A.card := by
  obtain ⟨ψ, hψ⟩ := exists_kernelRational
  rw [← classCount_eq hψ]
  exact class_estimate (hA.image _)

/-- Three or more classes give at least `5 m / 6 - 1` radii. -/
theorem many_classes_bound (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {A : Finset Turn} (hA : 3 ≤ A.card)
    (hk : 3 ≤ classCount A) : 5 * A.card ≤ 6 * radiusCount (centered c ρ A) + 6 := by
  have h1 := class_difference_bound (A := A) (card_pos.mp (by omega))
  have h2 := (card_diff_le c hρ hA).1
  have h3 : 5 * A.card ≤ 3 * (A - A).card := by
    by_contra hc
    push Not at hc
    obtain ⟨l, hl⟩ : ∃ l, classCount A = l + 3 := ⟨classCount A - 3, by omega⟩
    rw [hl] at h1
    nlinarith [Nat.mul_le_mul_left l hc.le]
  omega

/-- One class means that the points lie on one regular polygon. -/
theorem centeredSelection_of_one_class (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {A : Finset Turn}
    (h : classCount A = 1) : ∃ N, IsCenteredSelection (centered c ρ A) N := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_kernelRational
  rw [← classCount_eq hψ, card_eq_one] at h
  obtain ⟨v, hv⟩ := h
  have hrat : ∀ d ∈ A - A, IsRationalTurn d := by
    intro d hd
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
    have h1 := mem_singleton.mp (hv ▸ mem_image_of_mem ψ ha)
    have h2 := mem_singleton.mp (hv ▸ mem_image_of_mem ψ hb)
    rw [← hψ, map_sub, h1, h2, sub_self]
  choose! n hn hn' using hrat
  refine ⟨3 * ∏ d ∈ A - A, n d, isCenteredSelection_centered c hρ ?_ fun x hx y hy => ?_⟩
  · have := prod_pos hn; omega
  · obtain ⟨q, hq⟩ := (dvd_prod_of_mem n (sub_mem_sub hx hy)).mul_left 3
    rw [hq, mul_comm, mul_smul, hn' _ (sub_mem_sub hx hy), smul_zero]

theorem IsRotatedArgs.isRotatedSelection (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {A : Finset Turn}
    {k h : ℕ} (hh : 1 ≤ h) (hr : IsRotatedArgs A k h) : IsRotatedSelection (centered c ρ A) k h := by
  obtain ⟨g, α, hα, hA⟩ := hr
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hpt : pt g ≠ 0 := norm_ne_zero_iff.mp (by rw [pt_norm]; exact one_ne_zero)
  refine ⟨hh, c, mem_centered.mpr (Or.inl rfl), (ρ * pt g) ^ h, pt (h • α),
    pow_ne_zero _ (mul_ne_zero hρ' hpt), pt_norm _, fun n hn h1 => ?_, fun z hz hzc => ?_⟩
  · rw [← pt_nsmul, ← pt_zero] at h1
    exact hα ⟨n * h, by positivity, by rw [mul_smul]; exact pt_injective h1⟩
  · rcases mem_centered.mp hz with h | ⟨a, ha, rfl⟩
    · exact absurd h hzc
    · obtain ⟨j, hj, hja⟩ := hA a ha
      refine ⟨j, hj, ?_⟩
      rw [add_sub_cancel_left, mul_pow, mul_pow, ← pt_nsmul, ← pt_nsmul, ← pt_nsmul, hja, smul_add,
        pt_add, smul_comm h j α, mul_assoc]

theorem exists_nsmul_eq {h : ℕ} (hh : 1 ≤ h) (β : Turn) : ∃ α : Turn, h • α = β := by
  induction β using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨((x / h : ℝ) : Turn), ?_⟩
    have : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ this]

theorem IsRotatedSelection.exists_param {P : Finset ℂ} {k h : ℕ} (hr : IsRotatedSelection P k h) :
    ∃ (c : ℂ) (ρ : ℝ) (A : Finset Turn), 0 < ρ ∧ P = centered c ρ A ∧ A.card + 1 = P.card ∧
      IsRotatedArgs A k h := by
  obtain ⟨hh, c, hc, a, u, ha, hu, hun, hP⟩ := hr
  have hh0 : h ≠ 0 := by omega
  have hnorm : ∀ z ∈ P, z ≠ c → dist z c ^ h = ‖a‖ := by
    intro z hz hzc
    obtain ⟨j, -, hj⟩ := hP z hz hzc
    have := congrArg norm hj
    rwa [norm_pow, norm_mul, norm_pow, hu, one_pow, mul_one, ← Complex.dist_eq] at this
  obtain ⟨ρ, hρ, hρa⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ h = ‖a‖ := by
    refine ⟨‖a‖ ^ ((h : ℝ)⁻¹), Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _, ?_⟩
    exact Real.rpow_inv_natCast_pow (norm_nonneg a) hh0
  have hdist : ∀ z ∈ P, z ≠ c → dist z c = ρ := fun z hz hzc =>
    (pow_left_inj₀ dist_nonneg hρ.le hh0).mp ((hnorm z hz hzc).trans hρa.symm)
  obtain ⟨A, rfl, hA⟩ := ErdosBalogDistinctCircumradii.exists_param hc hρ hdist
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  obtain ⟨β, hβ⟩ := pt_surj hu
  obtain ⟨α, hα⟩ := exists_nsmul_eq hh β
  obtain ⟨γ, hγ⟩ := pt_surj (w := a / (ρ : ℂ) ^ h) (by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le, hρa,
      div_self (norm_ne_zero_iff.mpr ha)])
  obtain ⟨g, hg⟩ := exists_nsmul_eq hh γ
  refine ⟨c, ρ, A, hρ, rfl, hA, g, α, ?_, fun x hx => ?_⟩
  · rintro ⟨N, hN, h1⟩
    refine hun N hN ?_
    rw [← hβ, ← pt_nsmul, ← hα, smul_comm, h1, smul_zero, pt_zero]
  · obtain ⟨j, hj, hj'⟩ := hP _ (mem_centered.mpr (Or.inr ⟨x, hx, rfl⟩)) (circle_point_ne c hρ x)
    refine ⟨j, hj, pt_injective ?_⟩
    rw [add_sub_cancel_left, mul_pow, ← pt_nsmul] at hj'
    rw [smul_add, smul_comm h j α, hα, hg, pt_add, pt_nsmul j, hβ, hγ]
    apply mul_left_cancel₀ (pow_ne_zero h hρ')
    rw [hj']; field_simp

/-- The number of radii when fewer than half the vertices of one polygon are missing. -/
theorem IsRotatedSelection.radiusCount_eq {P : Finset ℂ} {k h : ℕ}
    (hr : IsRotatedSelection P k h) (hk : 1 ≤ k) (hP : 4 ≤ P.card)
    (hh : 2 * (k * h) < 2 * (P.card - 1) + h) :
    radiusCount P = classValue k h ∧ HasClasses P k := by
  classical
  have hh1 : 0 < h := hr.1
  obtain ⟨c, ρ, A, hρ, rfl, hA, hrot⟩ := hr.exists_param
  obtain ⟨ψ, hψ⟩ := exists_kernelRational
  obtain ⟨h1, h2, h3⟩ := hrot.isFull hψ hh1 hk (by omega)
  refine ⟨?_, c, ρ, A, hρ, rfl, by rw [← classCount_eq hψ, h2]⟩
  rw [radiusCount_centered c hρ (by omega), h1.card hh1,
    show (A.image ψ - A.image ψ).card = 2 * k - 1 by omega]
  simp only [h1.third_mem hψ hh1 (card_pos.mp (by omega)), classValue]

/-- With at least two occupied polygons, no regular polygon of any order supports the set. -/
theorem IsRotatedSelection.not_centeredSelection {P : Finset ℂ} {k h : ℕ}
    (hr : IsRotatedSelection P k h) (hk : 2 ≤ k) (hP : 5 ≤ P.card)
    (hh : 2 * (k * h) < 2 * (P.card - 1) + h) : ¬ ∃ N, IsCenteredSelection P N := by
  classical
  rintro ⟨N, hN⟩
  have hh1 : 0 < h := hr.1
  obtain ⟨c, ρ, A, hρ, rfl, hA, hrot⟩ := hr.exists_param
  obtain ⟨ψ, hψ⟩ := exists_kernelRational
  obtain ⟨-, h2, -⟩ := hrot.isFull hψ hh1 (by omega) (by omega)
  obtain ⟨h3, h4⟩ := (isCenteredSelection_iff hρ (by omega)).mp hN
  have : (A.image ψ).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    rw [← sub_eq_zero, ← map_sub, hψ]
    exact ⟨N, by omega, h4 a ha b hb⟩
  omega

/-- For `m ≤ k h`, any `m` points can be kept. -/
theorem exists_rotatedSelection {k h m : ℕ} (hh : 1 ≤ h) (hm3 : 3 ≤ m) (hm : m ≤ k * h) :
    ∃ P : Finset ℂ, Admissible P ∧ P.card = m + 1 ∧ IsRotatedSelection P k h := by
  obtain ⟨A, hA, hr⟩ := exists_rotatedArgs hh hm
  exact ⟨centered 0 1 A, admissible_centered 0 one_pos (by omega), by
    rw [card_centered 0 one_pos, hA], hr.isRotatedSelection 0 one_pos hh⟩

/-! ### A fixed number of classes -/

/-- The orders that attain the minimum with `k` classes. -/
def IsOptimalClassOrder (m k h : ℕ) : Prop :=
  h = leastOrder m k ∨ (k = 2 ∧ h = leastOrder m k + 1 ∧ leastOrder m k % 6 = 5)

theorem leastOrder_large {m k : ℕ} (hk : 1 ≤ k) (hm : 3 * k ^ 2 ≤ m) : 2 * k ≤ leastOrder m k := by
  have h1 := (leastOrder_spec (m := m) hk).1
  refine Nat.le_of_mul_le_mul_left (?_ : k * (2 * k) ≤ _) (by omega : 0 < k)
  nlinarith

theorem IsOptimalClassOrder.bounds {m k h : ℕ} (hk : 2 ≤ k) (hm : 3 * k ^ 2 ≤ m)
    (hh : IsOptimalClassOrder m k h) :
    1 ≤ h ∧ m ≤ k * h ∧ 2 * (k * h) < 2 * m + h ∧ classValue k h = classValue k (leastOrder m k) := by
  have h1 := leastOrder_spec (m := m) (k := k) (by omega)
  have h2 := leastOrder_large (by omega) hm
  have h3 : leastOrder m k ≤ h := by unfold IsOptimalClassOrder at hh; omega
  refine ⟨by omega, h1.1.trans (Nat.mul_le_mul_left k h3), ?_,
    (classValue_minimum hk (by omega) h3).2.mpr hh⟩
  rcases hh with rfl | ⟨rfl, rfl, h5⟩
  · omega
  · omega

/-- Every listed choice attains the listed value. -/
theorem class_minimum_attained_of_optimal {P : Finset ℂ} {m k h : ℕ} (hk : 2 ≤ k)
    (hm : 3 * k ^ 2 ≤ m) (hP : P.card = m + 1) (hh : IsOptimalClassOrder m k h)
    (hr : IsRotatedSelection P k h) :
    radiusCount P = classValue k (leastOrder m k) ∧ HasClasses P k ∧
      ¬ ∃ N, IsCenteredSelection P N := by
  obtain ⟨-, -, h3, h4⟩ := hh.bounds hk hm
  have h8 : 8 ≤ m := le_trans (by nlinarith) hm
  have h5 := hr.radiusCount_eq (by omega) (by omega) (by omega)
  exact ⟨h5.1.trans h4, h5.2, hr.not_centeredSelection hk (by omega) (by omega)⟩

/-- **Minimum and equality for `k` classes.** Fix `k ≥ 2`. For large `m`, every set of a center and
`m` circle points in exactly `k` classes has at least `b_k(⌈m / k⌉)` radii. Equality holds exactly
for `m` vertices of `k` consecutive rotations of a regular `h`-gon through one irrational angle,
where `h = ⌈m / k⌉`, or `k = 2`, `⌈m / 2⌉ ≡ 5 (mod 6)` and `h = ⌈m / 2⌉ + 1`. -/
theorem fixed_class_minimum {k : ℕ} (hk : 2 ≤ k) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ P : Finset ℂ,
    P.card = m + 1 → HasClasses P k →
      classValue k (leastOrder m k) ≤ radiusCount P ∧
        (radiusCount P = classValue k (leastOrder m k) ↔
          ∃ h, IsOptimalClassOrder m k h ∧ IsRotatedSelection P k h) := by
  classical
  refine ⟨3 * k ^ 2 * (2 * k + 3), fun m hm P hP hcl => ?_⟩
  have hm2 : 3 * k ^ 2 ≤ m := le_trans (by nlinarith [Nat.zero_le (k ^ 2 * k)]) hm
  have h8 : 8 ≤ m := le_trans (by nlinarith) hm2
  have key : radiusCount P ≤ classValue k (leastOrder m k) →
      radiusCount P = classValue k (leastOrder m k) ∧
        ∃ h, IsOptimalClassOrder m k h ∧ IsRotatedSelection P k h := by
    intro hle
    obtain ⟨c, ρ, A, hρ, rfl, hkA⟩ := hcl
    rw [card_centered c hρ, Nat.add_right_cancel_iff] at hP
    subst hP
    obtain ⟨ψ, hψ⟩ := exists_kernelRational
    rw [← classCount_eq hψ] at hkA
    obtain ⟨l1, l2, l3⟩ := leastOrder_spec (m := A.card) (k := k) (by omega)
    have hD := (card_diff_le c hρ (show 3 ≤ A.card by omega)).1
    have hv : 2 * classValue k (leastOrder A.card k) ≤ (2 * k - 1) * leastOrder A.card k + 1 := by
      unfold classValue; split_ifs <;> omega
    have hD' : k * (A - A).card + A.card ≤ 2 * k * A.card + k * (2 * k + 3) := by
      obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      rw [show 2 * (l + 1) - 1 = 2 * l + 1 by omega] at hv
      have g1 : (A - A).card ≤ (2 * l + 1) * leastOrder A.card (l + 1) + 3 := by omega
      have g2 := Nat.mul_le_mul_left (l + 1) g1
      have g3 := Nat.mul_le_mul_left (2 * l + 1) (show (l + 1) * leastOrder A.card (l + 1) ≤
        A.card + l by omega)
      nlinarith
    obtain ⟨h, hh, hmh, hf, hV⟩ := class_structure hkA (by omega) (by omega) hm hD'
    have hR : radiusCount (centered c ρ A) = classValue k h := by
      rw [radiusCount_centered c hρ (by omega), hf.card hh,
        show (A.image ψ - A.image ψ).card = 2 * k - 1 by omega]
      simp only [hf.third_mem hψ hh (card_pos.mp (by omega)), classValue]
    have hmin := classValue_minimum hk (by have := leastOrder_large (by omega) hm2; omega) (l3 h hmh)
    have heq : classValue k h = classValue k (leastOrder A.card k) := by omega
    exact ⟨hR.trans heq, h, hmin.2.mp heq,
      (hf.isRotatedArgs hψ hkA hk hV).isRotatedSelection c hρ hh⟩
  refine ⟨?_, fun h => (key h.le).2, ?_⟩
  · by_contra h
    push Not at h
    have := (key h.le).1
    omega
  · rintro ⟨h, hh, hr⟩
    exact (class_minimum_attained_of_optimal hk hm2 hP hh hr).1

/-- The value `b_k(⌈m / k⌉)` is attained whenever `m ≥ 3 k ^ 2`. -/
theorem fixed_class_attained {k m : ℕ} (hk : 2 ≤ k) (hm : 3 * k ^ 2 ≤ m) :
    ∃ P : Finset ℂ, Admissible P ∧ P.card = m + 1 ∧ HasClasses P k ∧
      (¬ ∃ N, IsCenteredSelection P N) ∧ radiusCount P = classValue k (leastOrder m k) := by
  have hh : IsOptimalClassOrder m k (leastOrder m k) := Or.inl rfl
  obtain ⟨h1, h2, -, -⟩ := hh.bounds hk hm
  have h8 : 8 ≤ m := le_trans (by nlinarith) hm
  obtain ⟨P, p1, p2, p3⟩ := exists_rotatedSelection h1 (by omega) h2
  obtain ⟨q1, q2, q3⟩ := class_minimum_attained_of_optimal hk hm p2 hh p3
  exact ⟨P, p1, p2, q2, q3, q1⟩

/-! ### The minimum outside all centered regular polygons -/

/-- **Section 7, formula (2).** For large `m`, let `P` be an admissible set of `m + 1` points that
is not a center with vertices of one regular polygon, of any order. With `h₀ = ⌈m / 2⌉`, it has at
least `⌈3 h₀ / 2⌉ - 1_{3 ∣ h₀}` radii. Equality holds exactly for `m` vertices of two regular
`h`-gons on one circle with an irrational relative rotation, together with the center, where
`h = h₀`, or `h₀ ≡ 5 (mod 6)` and `h = h₀ + 1`. -/
theorem minimum_outside_polygons (hU : UnitCircleBound) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ P : Finset ℂ, P.card = m + 1 → Admissible P → (¬ ∃ N, IsCenteredSelection P N) →
      classValue 2 (leastOrder m 2) ≤ radiusCount P ∧
        (radiusCount P = classValue 2 (leastOrder m 2) ↔
          ∃ h, IsOptimalClassOrder m 2 h ∧ IsRotatedSelection P 2 h) := by
  obtain ⟨N₀, hN₀⟩ := centered_of_few hU
  obtain ⟨M, hM⟩ := fixed_class_minimum (k := 2) le_rfl
  refine ⟨max (max N₀ M) 100, fun m hm P hP hadm hno => ?_⟩
  have m1 : N₀ ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have m2 : M ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have m3 : 100 ≤ m := (le_max_right _ _).trans hm
  have hval : 4 * classValue 2 (leastOrder m 2) ≤ 3 * m + 5 := by
    unfold classValue leastOrder; split_ifs <;> omega
  have strict : classValue 2 (leastOrder m 2) < radiusCount P →
      classValue 2 (leastOrder m 2) ≤ radiusCount P ∧
        (radiusCount P = classValue 2 (leastOrder m 2) ↔
          ∃ h, IsOptimalClassOrder m 2 h ∧ IsRotatedSelection P 2 h) := by
    refine fun hlt => ⟨hlt.le, fun h => by omega, ?_⟩
    rintro ⟨h, hh, hr⟩
    exact (class_minimum_attained_of_optimal le_rfl (by omega) hP hh hr).1
  by_cases hR : radiusCount P + 6 ≤ P.card
  · obtain ⟨c, ρ, A, hρ, hPA, hA⟩ := hN₀ P (by omega) hadm hR
    have c1 := classCount_pos (A := A) (card_pos.mp (by omega))
    have c2 : classCount A ≠ 1 := fun h =>
      hno (hPA ▸ centeredSelection_of_one_class c hρ h)
    rcases Nat.lt_or_ge (classCount A) 3 with c3 | c3
    · exact hM m m2 P hP ⟨c, ρ, A, hρ, hPA, by omega⟩
    · have := many_classes_bound c hρ (by omega) c3
      rw [← hPA] at this
      exact strict (by omega)
  · exact strict (by omega)

/-- Formula (2) as a minimum over sets. -/
theorem minimum_outside_polygons_isLeast (hU : UnitCircleBound) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    IsLeast {r | ∃ P : Finset ℂ, Admissible P ∧ P.card = m + 1 ∧
      (¬ ∃ N, IsCenteredSelection P N) ∧ radiusCount P = r} (classValue 2 (leastOrder m 2)) := by
  obtain ⟨M, hM⟩ := minimum_outside_polygons hU
  refine ⟨max M 12, fun m hm => ⟨?_, ?_⟩⟩
  · obtain ⟨P, h1, h2, -, h4, h5⟩ := fixed_class_attained (k := 2) (m := m) le_rfl
      (by have := (le_max_right _ _).trans hm; omega)
    exact ⟨P, h1, h2, h4, h5⟩
  · rintro r ⟨P, h1, h2, h3, rfl⟩
    exact (hM m ((le_max_left _ _).trans hm) P h2 h1 h3).1

/-- **Sharpness of the stability threshold.** If `12 ∣ m`, then two full regular polygons of order
`m / 2` and their center give exactly `3 m / 4 - 1` radii, and no regular polygon supports them. -/
theorem stability_sharp {m : ℕ} (hm : 0 < m) (h12 : 12 ∣ m) :
    ∃ P : Finset ℂ, Admissible P ∧ P.card = m + 1 ∧ IsRotatedSelection P 2 (m / 2) ∧
      (radiusCount P : ℝ) = 3 * m / 4 - 1 ∧ ¬ ∃ N, IsCenteredSelection P N := by
  obtain ⟨q, rfl⟩ := h12
  have hh : IsOptimalClassOrder (12 * q) 2 (12 * q / 2) := Or.inl (by unfold leastOrder; omega)
  obtain ⟨h1, h2, -, -⟩ := hh.bounds le_rfl (by omega)
  obtain ⟨P, p1, p2, p3⟩ := exists_rotatedSelection h1 (by omega) h2
  obtain ⟨q1, -, q3⟩ := class_minimum_attained_of_optimal le_rfl (by omega) p2 hh p3
  refine ⟨P, p1, p2, p3, ?_, q3⟩
  have h9 : radiusCount P + 1 = 9 * q := by
    rw [q1]; unfold classValue leastOrder; split_ifs <;> omega
  have h9' : (radiusCount P : ℝ) + 1 = 9 * q := by exact_mod_cast h9
  push_cast; linarith

end

end ErdosBalogDistinctCircumradii

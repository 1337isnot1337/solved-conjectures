import Conjectures.CodegreeRigidity.Examples
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Limits for the constants

Explicit dense graphs, in place of the random graphs of the written text, show that the constant in
Theorem 2 is at most `27 / 32`, and that Theorem 1 needs `n ≥ 2.6 d` for large `d`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace CodegreeRigidity

/-! ## Graphs with prescribed density -/

/-- The graph on `𝔽_q × 𝔽_q × {1, …, t}` in which two vertices are adjacent if the line through
their points of the plane has a slope in `{0, …, s - 1}`. -/
def slopeGraph (q s t : ℕ) : SimpleGraph ((ZMod q × ZMod q) × Fin t) where
  Adj x y := x.1.1 ≠ y.1.1 ∧ ∃ a : ZMod q, a.val < s ∧ y.1.2 - x.1.2 = a * (y.1.1 - x.1.1)
  symm := ⟨fun x y ⟨h, a, ha, e⟩ => ⟨h.symm, a, ha, by linear_combination -e⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The slopes. -/
def slopes (q s : ℕ) [NeZero q] : Finset (ZMod q) := Finset.univ.filter fun a => a.val < s

theorem card_slopes {q s : ℕ} [NeZero q] (h : s ≤ q) : (slopes q s).card = s := by
  have h1 : (slopes q s).image ZMod.val = Finset.range s := by
    ext i
    simp only [slopes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hi
      have : (i : ZMod q).val = i := ZMod.val_cast_of_lt (hi.trans_le h)
      exact ⟨i, by rw [this]; exact hi, this⟩
  rw [← Finset.card_image_of_injective _ (ZMod.val_injective q), h1, Finset.card_range]

theorem slopeGraph_degree {q s t : ℕ} [NeZero q] (h : s ≤ q) (x : (ZMod q × ZMod q) × Fin t) :
    (nbh (slopeGraph q s t) x).card ≤ s * q * t := by
  have h1 : nbh (slopeGraph q s t) x ⊆
      ((slopes q s ×ˢ (Finset.univ : Finset (ZMod q))) ×ˢ (Finset.univ : Finset (Fin t))).image
        fun y => ((y.1.2, x.1.2 + y.1.1 * (y.1.2 - x.1.1)), y.2) := by
    intro y hy
    obtain ⟨-, a, ha, e⟩ := mem_nbh.1 hy
    refine Finset.mem_image.2 ⟨((a, y.1.1), y.2), ?_, ?_⟩
    · simp [slopes, ha]
    · refine Prod.ext (Prod.ext rfl ?_) rfl
      simp only
      linear_combination -e
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans_eq ?_)
  rw [Finset.card_product, Finset.card_product, card_slopes h, Finset.card_univ, ZMod.card,
    Finset.card_univ, Fintype.card_fin]

theorem slopeGraph_codegree {q s t : ℕ} [Fact q.Prime] (h : s ≤ q) (hs : 2 ≤ s) :
    MinCodegree (slopeGraph q s t) ((s - 1) * (s - 2) * t) := by
  intro x y _
  rw [ncard_commonNeighbors]
  have hpred : s - 1 ≤ q - 1 := by omega
  by_cases hxy : x.1 = y.1
  · -- both vertices have the same neighbours
    let f : (ZMod q × ZMod q) × Fin t → (ZMod q × ZMod q) × Fin t :=
      fun w => ((x.1.1 + w.1.2, x.1.2 + w.1.1 * w.1.2), w.2)
    let T := (slopes q s ×ˢ (Finset.univ : Finset (ZMod q)).erase 0) ×ˢ
      (Finset.univ : Finset (Fin t))
    have hT : T.card = s * (q - 1) * t := by
      simp only [T, Finset.card_product, card_slopes h, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ _), ZMod.card]
    have hf : Set.InjOn f T := by
      rintro ⟨⟨a, r⟩, i⟩ h1 ⟨⟨a', r'⟩, i'⟩ - h2
      simp only [f, Prod.mk.injEq, add_right_inj] at h2
      obtain ⟨⟨rfl, h3⟩, rfl⟩ := h2
      have hr : r ≠ 0 := by simpa [T] using (Finset.mem_product.1
        (Finset.mem_product.1 (Finset.mem_coe.1 h1)).1).2
      rw [mul_right_cancel₀ hr h3]
    calc (s - 1) * (s - 2) * t ≤ s * (q - 1) * t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le _ _) (by omega))
      _ = (T.image f).card := by rw [Finset.card_image_of_injOn hf, hT]
      _ ≤ _ := by
        refine Finset.card_le_card fun z hz => ?_
        obtain ⟨⟨⟨a, r⟩, i⟩, hw, rfl⟩ := Finset.mem_image.1 hz
        simp only [T, Finset.mem_product, Finset.mem_erase, slopes, Finset.mem_filter,
          Finset.mem_univ, true_and, and_true] at hw
        rw [Finset.mem_inter, mem_nbh, mem_nbh]
        refine ⟨⟨?_, a, hw.1, ?_⟩, ⟨?_, a, hw.1, ?_⟩⟩
        · simpa [f, eq_comm] using hw.2
        · simp [f]
        · simpa [f, eq_comm, ← hxy] using hw.2
        · simp [f, ← hxy]
  · set X := y.1.1 - x.1.1 with hX
    set Y := y.1.2 - x.1.2 with hY
    let S := (slopes q s).filter fun a => Y ≠ a * X
    have hS : s - 1 ≤ S.card := by
      by_cases h1 : X = 0
      · have : S = slopes q s := by
          refine Finset.filter_true_of_mem fun a _ e => hxy ?_
          rw [h1, mul_zero] at e
          exact Prod.ext (sub_eq_zero.1 h1).symm (sub_eq_zero.1 e).symm
        rw [this, card_slopes h]; omega
      · have h2 : (slopes q s).erase (Y / X) ⊆ S := by
          intro a ha
          rw [Finset.mem_erase] at ha
          refine Finset.mem_filter.2 ⟨ha.2, fun e => ha.1 ?_⟩
          rw [e, mul_div_cancel_right₀ _ h1]
        have h3 := Finset.pred_card_le_card_erase (s := slopes q s) (a := Y / X)
        rw [card_slopes h] at h3
        exact h3.trans (Finset.card_le_card h2)
    let α : ZMod q → ZMod q → ZMod q := fun a b => (Y - b * X) / (a - b)
    have hα : ∀ a b, a ≠ b → α a b * (a - b) = Y - b * X := fun a b hab =>
      div_mul_cancel₀ _ (sub_ne_zero.2 hab)
    let f : (ZMod q × ZMod q) × Fin t → (ZMod q × ZMod q) × Fin t :=
      fun w => ((x.1.1 + α w.1.1 w.1.2, x.1.2 + w.1.1 * α w.1.1 w.1.2), w.2)
    let T := S.offDiag ×ˢ (Finset.univ : Finset (Fin t))
    have hT : (s - 1) * (s - 2) * t ≤ T.card := by
      rw [Finset.card_product, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      refine Nat.mul_le_mul_right _ ?_
      rw [show S.card * S.card - S.card = S.card * (S.card - 1) by rw [Nat.mul_sub_one]]
      exact Nat.mul_le_mul hS (by omega)
    have hne : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → α a b ≠ 0 ∧ α a b - X ≠ 0 := by
      intro a ha b hb hab
      constructor
      · intro h0
        have := hα a b hab
        rw [h0, zero_mul] at this
        exact (Finset.mem_filter.1 hb).2 (sub_eq_zero.1 this.symm)
      · intro h0
        have h1 := hα a b hab
        rw [sub_eq_zero.1 h0] at h1
        exact (Finset.mem_filter.1 ha).2 (by linear_combination -h1)
    have hf : Set.InjOn f T := by
      rintro ⟨⟨a, b⟩, i⟩ h1 ⟨⟨a', b'⟩, i'⟩ h1' h2
      simp only [T, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_offDiag] at h1 h1'
      obtain ⟨⟨ha, hb, hab⟩, -⟩ := h1
      obtain ⟨⟨ha', hb', hab'⟩, -⟩ := h1'
      simp only [f, Prod.mk.injEq, add_right_inj] at h2
      obtain ⟨⟨h3, h4⟩, rfl⟩ := h2
      have n1 := hne a ha b hb hab
      have e1 := hα a b hab
      have e2 := hα a' b' hab'
      rw [← h3] at h4 e2
      have haa : a = a' := mul_right_cancel₀ n1.1 h4
      subst haa
      have hbb : b = b' := mul_right_cancel₀ n1.2 (by linear_combination e2 - e1)
      rw [hbb]
    refine hT.trans ((Finset.card_image_of_injOn hf).symm.le.trans
      (Finset.card_le_card fun z hz => ?_))
    obtain ⟨⟨⟨a, b⟩, i⟩, hw, rfl⟩ := Finset.mem_image.1 hz
    simp only [T, Finset.mem_product, Finset.mem_offDiag, Finset.mem_univ, and_true] at hw
    obtain ⟨ha, hb, hab⟩ := hw
    have n1 := hne a ha b hb hab
    have hv : ∀ a ∈ S, a.val < s := fun a ha =>
      (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2
    rw [Finset.mem_inter, mem_nbh, mem_nbh]
    refine ⟨⟨?_, a, hv a ha, ?_⟩, ⟨?_, b, hv b hb, ?_⟩⟩
    · simpa [f, eq_comm] using n1.1
    · simp [f]
    · intro e
      apply n1.2
      simp only [f] at e
      rw [hX]; linear_combination -e
    · simp only [f]
      linear_combination hα a b hab

theorem card_slopeGraph (q t : ℕ) [NeZero q] :
    Fintype.card ((ZMod q × ZMod q) × Fin t) = q * q * t := by
  simp [Fintype.card_prod, ZMod.card]

theorem slopeGraph_count {q s t d : ℕ} [NeZero q] (h : s ≤ q)
    (hr : IsRigid d (slopeGraph q s t)) : 2 * R d (q * q * t) ≤ q * q * t * (s * q * t) := by
  have := hr.count (slopeGraph_degree h)
  rwa [card_slopeGraph] at this

theorem R_mono_dim {d e : ℕ} (h : d ≤ e) (n : ℕ) : R d n ≤ R e n :=
  Finset.sum_le_sum fun _ _ => min_le_min_left _ h

theorem const_num {ε n q k e : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10) (hn0 : 0 < n)
    (h : 2 * e * n ≤ 8 / 9 * n ^ 2 + e * (e + 1)) (hq : 100 ≤ q) (hqn : 100 * q ≤ ε * n)
    (hk : 64 / 81 * n - 40 / 9 * q ≤ k) (he : (27 / 32 + ε) * k < e + 1) (hen : e ≤ n) :
    False := by
  have h0 : (27 / 32 + ε) * (64 / 81 * n - 40 / 9 * q) ≤ (27 / 32 + ε) * k :=
    mul_le_mul_of_nonneg_left hk (by linarith)
  have hεq : ε * q ≤ 1 / 10 * q := mul_le_mul_of_nonneg_right hε1 (by linarith)
  have he3 : (2 / 3 + ε / 2) * n ≤ e := by linarith
  have h6 : (n - e) ^ 2 ≤ ((1 / 3 - ε / 2) * n) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hεn : 0 < ε * n ^ 2 := by positivity
  have h7 : e ≤ ε * n ^ 2 / 100 := by
    have : 100 * n ≤ ε * n * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
    linarith
  have h8 : ε ^ 2 * n ^ 2 ≤ 1 / 10 * (ε * n ^ 2) := by
    rw [sq ε, mul_assoc]; exact mul_le_mul_of_nonneg_right hε1 hεn.le
  linarith

/-- **The constant in Theorem 2 is at most `27 / 32`.** -/
theorem const_le {c : ℝ} (hc : ∀ k : ℕ, 1 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    MinCodegree G k → IsRigid ⌊c * k⌋₊ G) : c ≤ 27 / 32 := by
  by_contra hlt
  push Not at hlt
  -- a constant slightly larger than `27 / 32`
  obtain ⟨ε, hε0, hε1, hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 10 ∧ 27 / 32 + ε ≤ c :=
    ⟨min (1 / 10) (c - 27 / 32), lt_min (by norm_num) (by linarith), min_le_left _ _, by
      linarith [min_le_right (1 / 10 : ℝ) (c - 27 / 32)]⟩
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (⌈100 / ε⌉₊ + 100)
  have : Fact q.Prime := ⟨hqp⟩
  have hq1 : 100 / ε ≤ q := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ q))
  have hq2 : (100 : ℝ) ≤ ε * q := by rwa [div_le_iff₀' hε0] at hq1
  have hq3 : 100 ≤ q := by omega
  have hq3' : (100 : ℝ) ≤ q := by exact_mod_cast hq3
  set s := 8 * q / 9 with hs
  have hsq : s ≤ q := by omega
  have hs2 : 9 * s ≤ 8 * q := by omega
  have hs3 : 8 * q ≤ 9 * s + 8 := by omega
  have hs2' : (9 : ℝ) * s ≤ 8 * q := by exact_mod_cast hs2
  have hs3' : (8 : ℝ) * q ≤ 9 * s + 8 := by exact_mod_cast hs3
  set k := (s - 1) * (s - 2) * 1 with hk
  have hk' : (k : ℝ) = (s - 1) * (s - 2) := by
    rw [hk]; push_cast [Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_sub (show 2 ≤ s by omega)]
    ring
  have hk1 : 1 ≤ k := by
    rw [hk, mul_one]; exact Nat.mul_pos (by omega) (by omega)
  have hrig := hc k hk1 _ (slopeGraph q s 1) (slopeGraph_codegree hsq (by omega))
  have h1 := slopeGraph_count hsq hrig
  rw [mul_one, mul_one] at h1
  -- the dimension that belongs to the smaller constant
  set e := ⌊(27 / 32 + ε) * k⌋₊ with he
  have hed : e ≤ ⌊c * k⌋₊ := Nat.floor_le_floor (by gcongr)
  have h2 := (Nat.mul_le_mul_left 2 (R_mono_dim hed (q * q))).trans h1
  have he1 : (27 / 32 + ε) * k < e + 1 := Nat.lt_floor_add_one _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he2 : (e : ℝ) ≤ (27 / 32 + ε) * k := Nat.floor_le (by positivity)
  have hkq : (k : ℝ) ≤ q * q := by rw [hk']; nlinarith
  have hen : e ≤ q * q := by
    have : (e : ℝ) ≤ q * q := he2.trans (by nlinarith)
    exact_mod_cast this
  have h3 := R_large hen
  have h4 : (2 : ℝ) * e * (q * q) ≤ q * q * (s * q) + e * (e + 1) := by
    have : 2 * e * (q * q) ≤ q * q * (s * q) + e * (e + 1) := by omega
    exact_mod_cast this
  -- the numbers
  set n : ℝ := q * q with hn
  have hn0 : 0 < n := by positivity
  have h5 : n * (s * q) ≤ 8 / 9 * n ^ 2 := by
    have : (s * q : ℝ) ≤ 8 / 9 * n := by rw [hn]; nlinarith
    nlinarith
  have hklow : 64 / 81 * n - 40 / 9 * q ≤ k := by
    rw [hk', hn]; nlinarith
  have hqn : 100 * q ≤ ε * n := by
    rw [hn, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hq2 (by positivity)
  exact const_num hε0 hε1 hn0 (by linarith) hq3' hqn hklow he1 (by rw [hn]; exact_mod_cast hen)

/-- The function that gives the bound for other densities is smallest at `1 / 3`. -/
theorem density_optimal {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    1 / ((1 - 1 / 3) * (1 + 1 / 3) ^ 2) = (27 / 32 : ℝ) ∧
      27 / 32 ≤ 1 / ((1 - s) * (1 + s) ^ 2) := by
  refine ⟨by norm_num, ?_⟩
  have h2 : 0 < (1 - s) * (1 + s) ^ 2 := mul_pos (by linarith) (by positivity)
  rw [div_le_div_iff₀ (by norm_num) h2]
  nlinarith [mul_nonneg (by linarith : 0 ≤ s + 5 / 3) (sq_nonneg (s - 1 / 3))]

instance : Fact (Nat.Prime 2003) := ⟨by norm_num⟩

theorem large_num {d t : ℝ} (ht : 10 ^ 6 ≤ t) (h1 : d ≤ 1541322 * t)
    (h2 : 1541322 * t ≤ d + 1541322)
    (h : 2 * d * (2003 * 2003 * t) ≤ 2003 * 2003 * t * (1243 * 2003 * t) + d * (d + 1)) :
    False := by
  have h7 : (4012009 * t - d) ^ 2 ≤ (2470687 * t + 1541322) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h8 : 10 ^ 6 * t ≤ t ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right ht (by linarith)
  linarith

/-- **Theorem 1 needs `n ≥ 2.6 d` for large `d`.**  For every large `d` there is a graph on at least
`2.6 d` vertices whose minimum codegree is at least `d` and which is not `d`-rigid. -/
theorem exists_large_not_isRigid : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ (V : Type) (_ : Fintype V)
    (G : SimpleGraph V), (2.6 : ℝ) * d ≤ Fintype.card V ∧ MinCodegree G d ∧ ¬ IsRigid d G := by
  refine ⟨10 ^ 13, fun d hd => ?_⟩
  obtain ⟨t, ht, h1, h2⟩ : ∃ t, 10 ^ 6 ≤ t ∧ d ≤ 1541322 * t ∧ 1541322 * t ≤ d + 1541322 :=
    ⟨d / 1541322 + 1, by omega, by omega, by omega⟩
  refine ⟨_, inferInstance, slopeGraph 2003 1243 t, ?_, ?_, fun hr => ?_⟩
  · rw [card_slopeGraph]
    have h3 : 13 * d ≤ 5 * (2003 * 2003 * t) := by omega
    have h4 : (13 : ℝ) * d ≤ 5 * ((2003 * 2003 * t : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  · intro x y hxy
    refine le_trans ?_ (slopeGraph_codegree (q := 2003) (s := 1243) (t := t) (by norm_num)
      (by norm_num) x y hxy)
    norm_num
    exact h1
  · have h3 := slopeGraph_count (by norm_num) hr
    have h5 := R_large (d := d) (n := 2003 * 2003 * t) (by omega)
    have h6 : 2 * d * (2003 * 2003 * t) ≤
        2003 * 2003 * t * (1243 * 2003 * t) + d * (d + 1) := by
      rw [← h5]; exact Nat.add_le_add_right h3 _
    exact large_num (d := d) (t := t) (by exact_mod_cast ht) (by exact_mod_cast h1) (by exact_mod_cast h2)
      (by exact_mod_cast h6)

end CodegreeRigidity

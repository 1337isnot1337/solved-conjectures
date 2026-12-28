import Conjectures.RamaniPortCost.Switching
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Logic.Equiv.Fintype

/-!
# Exact degrees between one pair of classes
-/

namespace RamaniPortCost

open Finset

/-- The fiber sizes of a target column with `m` symbols: each is `⌊N/m⌋` or `⌊N/m⌋ + 1`, and they
sum to `N`. -/
def IsTarget (N m : ℕ) (δ : Fin m → ℕ) : Prop :=
  (∀ x, N / m ≤ δ x ∧ δ x ≤ N / m + 1) ∧ ∑ x, δ x = N

theorem sum_fiberCard {N m : ℕ} (c : Fin N → Fin m) : ∑ x, fiberCard c x = N := by
  have := card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) (by simp)
  simpa [fiberCard] using this.symm

theorem isTarget_of_near {N m : ℕ} {δ : Fin m → ℕ} (h : ∀ x y, δ x ≤ δ y + 1)
    (hs : ∑ x, δ x = N) : IsTarget N m δ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun x => x.elim0, hs⟩
  obtain ⟨z, -, hz⟩ := exists_min_image univ δ ⟨⟨0, hm⟩, mem_univ _⟩
  have h1 : m * δ z ≤ N := by
    rw [← hs]
    simpa using card_nsmul_le_sum univ δ (δ z) fun x hx => hz x hx
  have h2 : N < m * (δ z + 1) := by
    rw [← hs]
    have : ∑ x, δ x < ∑ _x : Fin m, (δ z + 1) :=
      sum_lt_sum (fun x _ => h x z) ⟨z, mem_univ z, Nat.lt_succ_self _⟩
    simpa using this
  have h3 : N / m = δ z := by
    rw [Nat.div_eq_iff hm]
    constructor
    · rw [mul_comm]; exact h1
    · rw [mul_comm] at h2; rw [Nat.succ_mul] at h2; omega
  exact ⟨fun x => ⟨h3 ▸ hz x (mem_univ x), h3 ▸ h x z⟩, hs⟩

theorem EquitableColumn.isTarget {N m : ℕ} {c : Fin N → Fin m} (h : EquitableColumn c) :
    IsTarget N m (fiberCard c) := isTarget_of_near h (sum_fiberCard c)

/-- Two target vectors differ by a permutation of the symbols. -/
theorem IsTarget.exists_perm {N m : ℕ} {δ δ' : Fin m → ℕ} (h : IsTarget N m δ)
    (h' : IsTarget N m δ') : ∃ σ : Equiv.Perm (Fin m), ∀ x, δ' (σ x) = δ x := by
  classical
  have key : ∀ {δ : Fin m → ℕ}, IsTarget N m δ →
      Fintype.card {x // δ x = N / m + 1} = N - m * (N / m) := by
    intro δ h
    rw [Fintype.card_subtype, card_filter]
    have h1 : ∑ x, δ x = ∑ x, (N / m + if δ x = N / m + 1 then 1 else 0) :=
      sum_congr rfl fun x _ => by have := h.1 x; split_ifs <;> omega
    rw [h.2, sum_add_distrib] at h1
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega
  let e : {x // δ x = N / m + 1} ≃ {x // δ' x = N / m + 1} :=
    Fintype.equivOfCardEq ((key h).trans (key h').symm)
  refine ⟨e.extendSubtype, fun x => ?_⟩
  by_cases hx : δ x = N / m + 1
  · rw [e.extendSubtype_mem x hx, hx]
  · have h1 := e.extendSubtype_not_mem x hx
    have := h.1 x; have := h'.1 (e.extendSubtype x)
    omega

/-- A relation with exactly prescribed target degrees, when `N ≤ a b`. -/
theorem exists_exact {N a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hN : N ≤ a * b) {δ : Fin a → ℕ}
    {δ' : Fin b → ℕ} (h : IsTarget N a δ) (h' : IsTarget N b δ') :
    ∃ E : Fin a → Fin b → Prop, (∀ x, degL E x = δ x) ∧ ∀ y, degR E y = δ' y := by
  classical
  obtain ⟨σ, hσ⟩ := h.exists_perm (intervalCol_equitable (N := N) a ha).isTarget
  obtain ⟨τ, hτ⟩ := h'.exists_perm (residueCol_equitable N b hb).isTarget
  have inj := interval_residue_injective ha hb hN
  refine ⟨fun x y => ∃ r, intervalCol N a ha r = σ x ∧ residueCol N b hb r = τ y,
    fun x => ?_, fun y => ?_⟩
  · rw [← hσ x, fiberCard, degL_eq]
    symm
    refine card_bij (fun r _ => τ.symm (residueCol N b hb r)) (fun r hr => ?_)
      (fun r hr s hs e => ?_) fun y hy => ?_
    · exact mem_filter.2 ⟨mem_univ _, r, (mem_filter.1 hr).2, by simp⟩
    · exact inj (Prod.ext ((mem_filter.1 hr).2.trans (mem_filter.1 hs).2.symm)
        (τ.symm.injective e))
    · obtain ⟨r, h1, h2⟩ := (mem_filter.1 hy).2
      exact ⟨r, mem_filter.2 ⟨mem_univ _, h1⟩, by simp [h2]⟩
  · rw [← hτ y, fiberCard, degR_eq]
    symm
    refine card_bij (fun r _ => σ.symm (intervalCol N a ha r)) (fun r hr => ?_)
      (fun r hr s hs e => ?_) fun y hy => ?_
    · exact mem_filter.2 ⟨mem_univ _, r, by simp, (mem_filter.1 hr).2⟩
    · exact inj (Prod.ext (σ.symm.injective e)
        ((mem_filter.1 hr).2.trans (mem_filter.1 hs).2.symm))
    · obtain ⟨r, h1, h2⟩ := (mem_filter.1 hy).2
      exact ⟨r, mem_filter.2 ⟨mem_univ _, h2⟩, by simp [h1]⟩

theorem IsTarget.near {N m : ℕ} (hm : 1 ≤ m) {δ : Fin m → ℕ} (h : IsTarget N m δ) (x : Fin m) :
    (N : ℝ) / m - 1 ≤ δ x ∧ (δ x : ℝ) ≤ N / m + 1 := by
  have h1 := h.1 x
  have h2 : ((N / m : ℕ) : ℝ) ≤ N / m := Nat.cast_div_le
  have h3 : (N : ℝ) / m < (N / m : ℕ) + 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hm)]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self (N / m))
  have h4 : ((N / m : ℕ) : ℝ) ≤ δ x := by exact_mod_cast h1.1
  have h5 : (δ x : ℝ) ≤ (N / m : ℕ) + 1 := by exact_mod_cast h1.2
  constructor <;> linarith

section Changes

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype X] in
theorem chL_le_compl (E E' : X → Y → Prop) (x : X) :
    chL E E' x + degL E x + degL E' x ≤ 2 * Fintype.card Y := by
  classical
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset Y)) (fun y => E x y)
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset Y)) (fun y => E' x y)
  have h3 : chL E E' x ≤ (univ.filter fun y => ¬E x y).card +
      (univ.filter fun y => ¬E' x y).card := by
    refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
    simp only [mem_union, mem_filter, mem_univ, true_and] at hy ⊢
    tauto
  rw [card_univ] at h1 h2
  rw [degL_eq E x, degL_eq E' x]
  omega

omit [Fintype Y] in
theorem chR_le_compl (E E' : X → Y → Prop) (y : Y) :
    chR E E' y + degR E y + degR E' y ≤ 2 * Fintype.card X := by
  have := chL_le_compl (fun y x => E x y) (fun y x => E' x y) y
  exact this

omit [Fintype X] in
theorem chL_trans (E E' E'' : X → Y → Prop) (x : X) :
    chL E E'' x ≤ chL E E' x + chL E' E'' x := by
  classical
  refine (card_le_card fun y hy => ?_).trans (card_union_le _ _)
  simp only [mem_union, mem_filter, mem_univ, true_and] at hy ⊢
  tauto

omit [Fintype Y] in
theorem chR_trans (E E' E'' : X → Y → Prop) (y : Y) :
    chR E E'' y ≤ chR E E' y + chR E' E'' y :=
  chL_trans (fun y x => E x y) (fun y x => E' x y) (fun y x => E'' x y) y

omit [Fintype Y] in
/-- Availability of switches after a bounded number of changes. -/
theorem switch_available (E E' : X → Y → Prop) (u v : Y) :
    degR E u ≤ degR (fun x (_ : Unit) => E' x u ∧ ¬E' x v) () +
      degR (fun x (_ : Unit) => E x u ∧ E x v) () + chR E E' u + chR E E' v := by
  classical
  rw [degR_eq E, degR_eq (fun x (_ : Unit) => E' x u ∧ ¬E' x v),
    degR_eq (fun x (_ : Unit) => E x u ∧ E x v)]
  unfold chR
  refine (card_le_card (t := (((univ.filter fun x => E' x u ∧ ¬E' x v) ∪
    (univ.filter fun x => E x u ∧ E x v)) ∪ (univ.filter fun x => ¬(E x u ↔ E' x u))) ∪
    (univ.filter fun x => ¬(E x v ↔ E' x v))) fun x hx => ?_).trans ?_
  · simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
    tauto
  · refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

end Changes

/-- A pseudorandom relation becomes one with exact degrees after at most `κ n` changes at each
vertex. -/
theorem pair_correct {d κ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hκ : 0 < κ) :
    ∃ ε > 0, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a b N : ℕ, d * n ≤ a → a ≤ n → d * n ≤ b → b ≤ n →
      d * (a * b) ≤ N → N ≤ a * b → ∀ (δ : Fin a → ℕ) (δ' : Fin b → ℕ),
      IsTarget N a δ → IsTarget N b δ' → ∀ E : Fin a → Fin b → Prop,
      (∀ x, |(degL E x : ℝ) - N / a| ≤ ε * n) → (∀ y, |(degR E y : ℝ) - N / b| ≤ ε * n) →
      (∀ u v, u ≠ v → |(degR (fun x (_ : Unit) => E x u ∧ E x v) () : ℝ) -
        (N / (a * b)) ^ 2 * a| ≤ ε * n) →
      ∃ E' : Fin a → Fin b → Prop, (∀ x, degL E' x = δ x) ∧ (∀ y, degR E' y = δ' y) ∧
        (∀ x, (chL E E' x : ℝ) ≤ κ * n) ∧ ∀ y, (chR E E' y : ℝ) ≤ κ * n := by
  wlog hκ1 : κ ≤ 1 generalizing κ
  · obtain ⟨ε, hε, n₀, h⟩ := this one_pos le_rfl
    refine ⟨ε, hε, n₀, fun n hn a b N h1 h2 h3 h4 h5 h6 δ δ' h7 h8 E h9 h10 h11 => ?_⟩
    obtain ⟨E', e1, e2, e3, e4⟩ := h n hn a b N h1 h2 h3 h4 h5 h6 δ δ' h7 h8 E h9 h10 h11
    have hle : (1 : ℝ) * n ≤ κ * n :=
      mul_le_mul_of_nonneg_right (not_le.1 hκ1).le (Nat.cast_nonneg _)
    exact ⟨E', e1, e2, fun x => (e3 x).trans hle, fun y => (e4 y).trans hle⟩
  set θ := κ / 8 with hθ
  set α := θ * d ^ 2 with hα
  set κ₁ := κ * α / 32 with hκ₁
  set ε := κ₁ * α / 40 with hε
  have hθ0 : 0 < θ := by positivity
  have hα0 : 0 < α := by positivity
  have hκ₁0 : 0 < κ₁ := by positivity
  have hε0 : 0 < ε := by positivity
  have hd2 : d ^ 2 ≤ 1 := pow_le_one₀ hd.le hd1
  have hαθ : α ≤ θ := by rw [hα]; exact mul_le_of_le_one_right hθ0.le hd2
  have hα1 : α ≤ 1 / 8 := hαθ.trans (by rw [hθ]; linarith)
  have hκ₁α : κ₁ ≤ α / 32 := by
    rw [hκ₁]; have := mul_le_mul_of_nonneg_right hκ1 hα0.le; linarith
  have hκ₁κ : κ₁ ≤ κ / 32 := by
    rw [hκ₁]; have := mul_le_mul_of_nonneg_left (hα1.trans (by norm_num : (1 : ℝ) / 8 ≤ 1)) hκ.le
    linarith
  have hεκ₁ : ε ≤ κ₁ / 40 := by
    rw [hε]; have := mul_le_mul_of_nonneg_left (hα1.trans (by norm_num : (1 : ℝ) / 8 ≤ 1)) hκ₁0.le
    linarith
  refine ⟨ε, hε0, ⌈1 / ε⌉₊, ?_⟩
  intro n hn a b N ha1 ha2 hb1 hb2 hN1 hN2 δ δ' hδ hδ' E hL hR hC
  have hnε : 1 ≤ ε * n := by
    have := (Nat.le_ceil (1 / ε)).trans (Nat.cast_le.2 hn)
    rwa [div_le_iff₀ hε0, mul_comm] at this
  have hn0 : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · norm_num at hnε
    · exact_mod_cast h
  have ha0 : (0 : ℝ) < a := (mul_pos hd hn0).trans_le ha1
  have hb0 : (0 : ℝ) < b := (mul_pos hd hn0).trans_le hb1
  have ha : 1 ≤ a := by exact_mod_cast ha0
  have hb : 1 ≤ b := by exact_mod_cast hb0
  have ha2' : (a : ℝ) ≤ n := by exact_mod_cast ha2
  have hb2' : (b : ℝ) ≤ n := by exact_mod_cast hb2
  set p : ℝ := N / (a * b) with hp
  have hpd : d ≤ p := by rw [hp, le_div_iff₀ (mul_pos ha0 hb0)]; exact hN1
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (mul_pos ha0 hb0)]; exact_mod_cast hN2
  have hNa : (N : ℝ) / a = p * b := by rw [hp]; field_simp
  have hNb : (N : ℝ) / b = p * a := by rw [hp]; field_simp
  have hεκ : ε * n ≤ κ * n / 40 := by
    have := mul_le_mul_of_nonneg_right (hεκ₁.trans (by linarith : κ₁ / 40 ≤ κ / 40)) hn0.le
    linarith
  have hδn := fun x => hδ.near ha x
  have hδn' := fun x => hδ'.near hb x
  rw [hNa] at hL hδn
  rw [hNb] at hR hδn'
  simp only [abs_le] at hL hR hC
  by_cases hbig : 1 - θ ≤ p
  · -- nearly complete pairs are replaced
    obtain ⟨E', e1, e2⟩ := exists_exact ha hb hN2 hδ hδ'
    refine ⟨E', e1, e2, fun x => ?_, fun y => ?_⟩
    · have h1 : (chL E E' x : ℝ) + degL E x + degL E' x ≤ 2 * b := by
        exact_mod_cast (Fintype.card_fin b ▸ chL_le_compl E E' x)
      rw [e1] at h1
      have h2 := (hL x).1
      have h3 := (hδn x).1
      have h4 : (1 - p) * b ≤ θ * n :=
        mul_le_mul (by linarith) hb2' hb0.le hθ0.le
      have h5 : θ * n = κ * n / 8 := by rw [hθ]; ring
      linarith
    · have h1 : (chR E E' y : ℝ) + degR E y + degR E' y ≤ 2 * a := by
        exact_mod_cast (Fintype.card_fin a ▸ chR_le_compl E E' y)
      rw [e2] at h1
      have h2 := (hR y).1
      have h3 := (hδn' y).1
      have h4 : (1 - p) * a ≤ θ * n :=
        mul_le_mul (by linarith) ha2' ha0.le hθ0.le
      have h5 : θ * n = κ * n / 8 := by rw [hθ]; ring
      linarith
  -- otherwise use the two phases
  have hbig : θ ≤ 1 - p := by linarith [not_le.1 hbig]
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  set r := ⌈ε * n⌉₊ + 1 with hr
  set c₁ := ⌈κ₁ * n⌉₊ with hc₁
  set c₂ := ⌈κ / 4 * n⌉₊ with hc₂
  have hr1 : (r : ℝ) ≤ 3 * (ε * n) := by
    rw [hr]; push_cast
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hnε)]
  have hr2 : ε * n + 1 ≤ r := by
    rw [hr]; push_cast
    linarith [Nat.le_ceil (ε * n)]
  have hc₁1 : (c₁ : ℝ) ≤ κ₁ * n + ε * n :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hc₁2 : κ₁ * n ≤ c₁ := Nat.le_ceil _
  have hc₂1 : (c₂ : ℝ) ≤ κ / 4 * n + ε * n :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hc₂2 : κ / 4 * n ≤ c₂ := Nat.le_ceil _
  have hκ₁n : 40 * (ε * n) ≤ κ₁ * n := by
    have := mul_le_mul_of_nonneg_right hεκ₁ hn0.le; linarith
  have hαn : 32 * (κ₁ * n) ≤ α * n := by
    have := mul_le_mul_of_nonneg_right hκ₁α hn0.le; linarith
  have hnat : ∀ {u v : ℕ}, (u : ℝ) ≤ v + ε * n + 1 → u ≤ v + r := fun {u v} h => by
    have : (u : ℝ) ≤ v + r := by linarith
    exact_mod_cast this
  -- first phase
  set A₁ := ⌊α * n - ε * n⌋₊ with hA₁
  have hA₁l : α * n - 2 * (ε * n) ≤ A₁ := by
    linarith [Nat.lt_floor_add_one (α * n - ε * n)]
  have hA₁u : (A₁ : ℝ) ≤ α * n - ε * n := Nat.floor_le (by linarith)
  have hαb : α * n ≤ p * b := by
    have h1 : d * (d * n) ≤ p * b := mul_le_mul hpd hb1 (by positivity) (hd.le.trans hpd)
    have h2 : α * n ≤ d ^ 2 * n := by
      rw [hα]; exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) (by rw [hθ]; linarith)) hn0.le
    linarith
  have hαb' : α * n ≤ (1 - p) * b := by
    have h1 : θ * (d * n) ≤ (1 - p) * b := mul_le_mul hbig hb1 (by positivity) (by linarith)
    have h2 : α * n ≤ θ * d * n := by
      rw [hα]; refine mul_le_mul_of_nonneg_right ?_ hn0.le
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd.le hd1) hθ0.le
    linarith
  have hαa : α * n ≤ p * (1 - p) * a := by
    have h1 : d * θ ≤ p * (1 - p) := mul_le_mul hpd hbig hθ0.le (hd.le.trans hpd)
    have h2 : d * θ * (d * n) ≤ p * (1 - p) * a :=
      mul_le_mul h1 ha1 (by positivity) (le_trans (by positivity) h1)
    have h3 : d * θ * (d * n) = α * n := by rw [hα]; ring
    linarith
  obtain ⟨E₁, f1, f2, f3⟩ := fix_left E δ (r := r) (A := A₁) (cap := c₁)
    (fun x => hnat (by linarith [(hL x).2, (hδn x).1]))
    (fun x => hnat (by linarith [(hL x).1, (hδn x).2]))
    (fun x => by
      have : (A₁ : ℝ) ≤ degL E x := by linarith [(hL x).1]
      exact_mod_cast this)
    (fun x => by
      classical
      have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin b))) (fun y => E x y)
      rw [card_univ, Fintype.card_fin, ← degL_eq E x, ← degL_eq (fun x y => ¬E x y) x] at h1
      have h1' : (degL E x : ℝ) + degL (fun x y => ¬E x y) x = b := by exact_mod_cast h1
      have : (A₁ : ℝ) ≤ degL (fun x y => ¬E x y) x := by linarith [(hL x).2]
      exact_mod_cast this)
    (by
      have hrA : r ≤ A₁ := by
        have : (r : ℝ) ≤ A₁ := by linarith
        exact_mod_cast this
      have : ((Fintype.card (Fin a) * r : ℕ) : ℝ) < ((c₁ * (A₁ - r) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrA, Fintype.card_fin]
        have h1 : (a : ℝ) * r ≤ n * (3 * (ε * n)) := mul_le_mul ha2' hr1 (by positivity) hn0.le
        have h2 : κ₁ * n * (α * n / 2) ≤ c₁ * ((A₁ : ℝ) - r) :=
          mul_le_mul hc₁2 (by linarith) (by positivity) (by positivity)
        have h3 : n * (3 * (ε * n)) < κ₁ * n * (α * n / 2) := by
          have : n * (3 * (ε * n)) = κ₁ * n * (α * n) * (3 / 40) := by rw [hε]; ring
          have h4 : 0 < κ₁ * n * (α * n) := by positivity
          linarith
        linarith
      exact_mod_cast this)
  -- second phase
  have hsum : ∑ y, degR E₁ y = ∑ y, δ' y := by
    rw [← sum_degL_eq, sum_congr rfl fun x _ => f1 x, hδ.2, hδ'.2]
  have hch : ∀ y, (degR E₁ y ≤ degR E y + chR E E₁ y) ∧ (degR E y ≤ degR E₁ y + chR E E₁ y) := by
    intro y
    classical
    constructor
    · refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
      tauto
    · refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      simp only [mem_union, mem_filter, mem_univ, true_and] at hx ⊢
      tauto
  set A₂ := ⌊α * n - 2 * (ε * n) - 2 * c₁⌋₊ with hA₂
  have hA₂l : α * n - 3 * (ε * n) - 2 * c₁ ≤ A₂ := by
    linarith [Nat.lt_floor_add_one (α * n - 2 * (ε * n) - 2 * c₁)]
  have hA₂u : (A₂ : ℝ) ≤ α * n - 2 * (ε * n) - 2 * c₁ := Nat.floor_le (by linarith)
  obtain ⟨E₂, g1, g2, g3, g4⟩ := fix_right E₁ δ' (r := r + c₁) (A := A₂) (cap := c₂) hsum
    (fun y => by
      have h1 : degR E y ≤ δ' y + r := hnat (by linarith [(hR y).2, (hδn' y).1])
      have := (hch y).1; have := f3 y; omega)
    (fun y => by
      have h1 : δ' y ≤ degR E y + r := hnat (by linarith [(hR y).1, (hδn' y).2])
      have := (hch y).2; have := f3 y; omega)
    (fun u v huv => by
      have h1 := switch_available E E₁ u v
      have h2 := f3 u; have h3 := f3 v
      have h4 : (degR E u : ℝ) ≤ degR (fun x (_ : Unit) => E₁ x u ∧ ¬E₁ x v) () +
          degR (fun x (_ : Unit) => E x u ∧ E x v) () + c₁ + c₁ := by
        exact_mod_cast (h1.trans (by omega))
      have h5 := (hR u).1
      have h6 := (hC u v huv).2
      have h7 : p * (1 - p) * a = p * a - p ^ 2 * a := by ring
      have : (A₂ : ℝ) ≤ degR (fun x (_ : Unit) => E₁ x u ∧ ¬E₁ x v) () := by linarith
      exact_mod_cast this)
    (by
      have hrA : 2 * (r + c₁) ≤ A₂ := by
        have : ((2 * (r + c₁) : ℕ) : ℝ) ≤ A₂ := by push_cast; linarith
        exact_mod_cast this
      have : ((Fintype.card (Fin b) * (r + c₁) : ℕ) : ℝ) < ((c₂ * (A₂ - 2 * (r + c₁)) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrA, Fintype.card_fin]
        push_cast
        have h1 : (b : ℝ) * (r + c₁) ≤ n * (2 * (κ₁ * n)) :=
          mul_le_mul hb2' (by linarith) (by positivity) hn0.le
        have h2 : κ / 4 * n * (α * n / 2) ≤ c₂ * ((A₂ : ℝ) - 2 * (r + c₁)) :=
          mul_le_mul hc₂2 (by linarith) (by positivity) (by positivity)
        have h3 : n * (2 * (κ₁ * n)) < κ / 4 * n * (α * n / 2) := by
          have : n * (2 * (κ₁ * n)) = κ * n * (α * n) / 16 := by rw [hκ₁]; ring
          have h4 : 0 < κ * n * (α * n) := by positivity
          linarith
        linarith
      exact_mod_cast this)
  have hκn : 32 * (κ₁ * n) ≤ κ * n := by
    have := mul_le_mul_of_nonneg_right hκ₁κ hn0.le; linarith
  refine ⟨E₂, fun x => (g1 x).trans (f1 x), g2, fun x => ?_, fun y => ?_⟩
  · have h1 : (chL E E₂ x : ℝ) ≤ r + 2 * c₂ := by
      exact_mod_cast (chL_trans E E₁ E₂ x).trans (Nat.add_le_add (f2 x) (g3 x))
    linarith
  · have h1 : (chR E E₂ y : ℝ) ≤ c₁ + (r + c₁) := by
      exact_mod_cast (chR_trans E E₁ E₂ y).trans (Nat.add_le_add (f3 y) (g4 y))
    linarith

end RamaniPortCost

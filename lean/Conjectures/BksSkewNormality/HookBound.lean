import Conjectures.BksSkewNormality.Count
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The hook lower bound for skew diagrams

For a skew diagram `E` the number of standard tableaux is at least `|E|! / ∏ h`, where `h` is the
hook length inside `E`.  The proof is the hook walk of Greene, Nijenhuis and Wilf.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

/-- The cells strictly to the right in the row or strictly below in the column. -/
noncomputable def hset (E : Diagram) (x : ℕ × ℕ) : Diagram :=
  E.filter fun y => (y.1 = x.1 ∧ x.2 < y.2) ∨ (y.2 = x.2 ∧ x.1 < y.1)

/-- The hook length minus one. -/
noncomputable def hd (E : Diagram) (x : ℕ × ℕ) : ℕ := (hset E x).card

/-- The maximal cells. -/
noncomputable def maxs (s : Diagram) : Finset (ℕ × ℕ) := s.filter fun c => ∀ d ∈ s, c ≤ d → d = c

theorem mem_maxs {s : Diagram} {c : ℕ × ℕ} : c ∈ maxs s ↔ c ∈ s ∧ ∀ d ∈ s, c ≤ d → d = c := by
  rw [maxs, mem_filter]

theorem nx_last (s : Diagram) : ∑ c ∈ maxs s, nx (s.erase c) ≤ nx s := by
  simp only [nx_eq]
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun x => x.2 ++ [x.1]) ?_ ?_
  · rintro ⟨c, L⟩ hx
    simp only [mem_coe, mem_sigma, mem_maxs, mem_LX] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    refine ⟨by rw [List.toFinset_append, h3]; simp [insert_erase h1], ?_⟩
    refine List.pairwise_append.2 ⟨h4, List.pairwise_singleton _ _, fun a ha b hb hba => ?_⟩
    rw [List.mem_singleton.1 hb] at hba
    have : a ∈ s.erase c := by rw [← h3]; exact List.mem_toFinset.2 ha
    exact (mem_erase.1 this).1 (h2 a (mem_erase.1 this).2 hba)
  · rintro ⟨c, L⟩ _ ⟨c', L'⟩ _ e
    obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
    simpa using e2

/-! ## One coordinate -/

/-- The weight of the walk in one coordinate. -/
noncomputable def Xw (δ : ℕ → ℝ) (p a : ℕ) : ℝ :=
  if a = p then 1 else 1 / δ a * ∏ i ∈ Ico (a + 1) p, (1 + 1 / δ i)

theorem sum_Xw (δ : ℕ → ℝ) (p a : ℕ) (ha : a ≤ p) :
    ∑ i ∈ Icc a p, Xw δ p i = ∏ i ∈ Ico a p, (1 + 1 / δ i) := by
  induction hn : p - a generalizing a with
  | zero =>
    obtain rfl : a = p := by omega
    simp [Xw]
  | succ n ih =>
    have h1 : a < p := by omega
    rw [← Finset.insert_Icc_add_one_left_eq_Icc ha, sum_insert (by simp), ih (a + 1) h1 (by omega),
      ← Finset.insert_Ico_add_one_left_eq_Ico h1, prod_insert (by simp), Xw, ite_eq_right h1.ne]
    ring

theorem Xw_nonneg {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (p a : ℕ) : 0 ≤ Xw δ p a := by
  unfold Xw; split_ifs
  · exact zero_le_one
  · exact mul_nonneg (one_div_nonneg.2 (hδ a))
      (prod_nonneg fun i _ => add_nonneg zero_le_one (one_div_nonneg.2 (hδ i)))

/-! ## The walk -/

section
variable {E : Diagram} (hE : skew E)
include hE

/-- The hook of a cell north-west of a corner splits. -/
theorem hd_split {a b p q : ℕ} (hx : (a, b) ∈ E) (hc : (p, q) ∈ maxs E) (ha : a ≤ p) (hb : b ≤ q) :
    hd E (a, b) = hd E (a, q) + hd E (p, b) := by
  obtain ⟨hc, hm⟩ := mem_maxs.1 hc
  have mem : ∀ i j, a ≤ i → b ≤ j → i ≤ p → j ≤ q → (i, j) ∈ E := fun i j h1 h2 h3 h4 =>
    hE _ hx _ hc _ (Prod.mk_le_mk.2 ⟨h1, h2⟩) (Prod.mk_le_mk.2 ⟨h3, h4⟩)
  have m1 : ∀ j, (p, j) ∈ E → j ≤ q := fun j hj => by
    by_contra h
    have := hm _ hj (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
    simp at this; omega
  have m2 : ∀ i, (i, q) ∈ E → i ≤ p := fun i hi => by
    by_contra h
    have := hm _ hi (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)
    simp at this; omega
  let R := E.filter fun y => y.1 = a ∧ q < y.2
  let D := E.filter fun y => y.2 = b ∧ p < y.1
  have e1 : hset E (a, b) = ((Ioc b q).image fun j => (a, j)) ∪ R ∪
      (((Ioc a p).image fun i => (i, b)) ∪ D) := by
    ext ⟨i, j⟩
    simp only [hset, R, D, mem_filter, mem_union, mem_image, mem_Ioc, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
      · left; by_cases h : j ≤ q
        · left; exact ⟨j, ⟨h2, h⟩, rfl, rfl⟩
        · right; exact ⟨h1, rfl, by omega⟩
      · right; by_cases h : i ≤ p
        · left; exact ⟨i, ⟨h2, h⟩, rfl, rfl⟩
        · right; exact ⟨h1, rfl, by omega⟩
    · rintro ((⟨_, h, rfl, rfl⟩ | ⟨h1, rfl, h2⟩) | (⟨_, h, rfl, rfl⟩ | ⟨h1, rfl, h2⟩))
      · exact ⟨mem _ _ le_rfl h.1.le ha h.2, Or.inl ⟨rfl, h.1⟩⟩
      · exact ⟨h1, Or.inl ⟨rfl, by omega⟩⟩
      · exact ⟨mem _ _ h.1.le le_rfl h.2 hb, Or.inr ⟨rfl, h.1⟩⟩
      · exact ⟨h1, Or.inr ⟨rfl, by omega⟩⟩
  have e2 : hset E (a, q) = R ∪ (Ioc a p).image fun i => (i, q) := by
    ext ⟨i, j⟩
    simp only [hset, R, mem_filter, mem_union, mem_image, mem_Ioc, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
      · left; exact ⟨h1, rfl, h2⟩
      · right; exact ⟨i, ⟨h2, m2 i h1⟩, rfl, rfl⟩
    · rintro (⟨h1, rfl, h2⟩ | ⟨_, h, rfl, rfl⟩)
      · exact ⟨h1, Or.inl ⟨rfl, h2⟩⟩
      · exact ⟨mem _ _ h.1.le hb h.2 le_rfl, Or.inr ⟨rfl, h.1⟩⟩
  have e3 : hset E (p, b) = ((Ioc b q).image fun j => (p, j)) ∪ D := by
    ext ⟨i, j⟩
    simp only [hset, D, mem_filter, mem_union, mem_image, mem_Ioc, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
      · left; exact ⟨j, ⟨h2, m1 j h1⟩, rfl, rfl⟩
      · right; exact ⟨h1, rfl, h2⟩
    · rintro (⟨_, h, rfl, rfl⟩ | ⟨h1, rfl, h2⟩)
      · exact ⟨mem _ _ ha h.1.le le_rfl h.2, Or.inl ⟨rfl, h.1⟩⟩
      · exact ⟨h1, Or.inr ⟨rfl, h2⟩⟩
  have i1 : ∀ (i : ℕ) (S : Finset ℕ), (S.image fun j => (i, j)).card = S.card := fun i S =>
    card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  have i2 : ∀ (j : ℕ) (S : Finset ℕ), (S.image fun i => (i, j)).card = S.card := fun i S =>
    card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  rw [hd, hd, hd, e1, e2, e3, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
    card_union_of_disjoint, card_union_of_disjoint, i1, i2, i2, i1]
  · omega
  all_goals
    rw [disjoint_left]; rintro ⟨i, j⟩
    simp only [R, D, mem_filter, mem_union, mem_image, mem_Ioc, Prod.mk.injEq]
  · rintro ⟨_, h, rfl, rfl⟩ ⟨_, h2, h3⟩; omega
  · rintro ⟨_, rfl, h⟩ ⟨_, h2, h3, h4⟩; omega
  · rintro ⟨_, h, rfl, rfl⟩ ⟨_, h2, h3⟩; omega
  · rintro ⟨_, h, rfl, rfl⟩ ⟨_, h2, h3⟩; omega
  · rintro (⟨_, h, rfl, rfl⟩ | ⟨_, rfl, h⟩) (⟨_, h2, h3, h4⟩ | ⟨_, h2, h3⟩) <;> omega

/-- The weight of the walk from `x` to the corner `c`. -/
noncomputable def Ph2 (E : Diagram) (c x : ℕ × ℕ) : ℝ :=
  if x ≤ c then Xw (fun i => hd E (i, c.2)) c.1 x.1 * Xw (fun j => hd E (c.1, j)) c.2 x.2 else 0

omit hE in
theorem hd_ne_zero {x y : ℕ × ℕ} (hy : y ∈ hset E x) : (hd E x : ℝ) ≠ 0 := by
  have : 0 < hd E x := card_pos.2 ⟨y, hy⟩
  positivity

omit hE in
theorem Xw_mul {δ : ℕ → ℝ} {p a : ℕ} (ha : a < p) (hδ : δ a ≠ 0) :
    δ a * Xw δ p a = ∑ i ∈ Ioc a p, Xw δ p i := by
  have : Ioc a p = Icc (a + 1) p := by ext; simp
  rw [this, sum_Xw _ _ _ ha, Xw, ite_eq_right ha.ne]; field_simp

theorem Ph2_step {c x : ℕ × ℕ} (hc : c ∈ maxs E) (hx : x ∈ E) (hne : x ≠ c) :
    hd E x * Ph2 E c x = ∑ y ∈ hset E x, Ph2 E c y := by
  obtain ⟨p, q⟩ := c
  obtain ⟨a, b⟩ := x
  by_cases hle : (a, b) ≤ (p, q)
  swap
  · rw [Ph2, ite_eq_right hle, mul_zero]
    refine (sum_eq_zero fun y hy => ?_).symm
    rw [Ph2, ite_eq_right]
    intro h
    refine hle (le_trans ?_ h)
    rcases (mem_filter.1 hy).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.mk_le_mk.2 ⟨h1.ge, h2.le⟩
    · exact Prod.mk_le_mk.2 ⟨h2.le, h1.ge⟩
  obtain ⟨ha, hb⟩ := Prod.mk_le_mk.1 hle
  have hcE := (mem_maxs.1 hc).1
  have mem : ∀ i j, a ≤ i → b ≤ j → i ≤ p → j ≤ q → (i, j) ∈ E := fun i j h1 h2 h3 h4 =>
    hE _ hx _ hcE _ (Prod.mk_le_mk.2 ⟨h1, h2⟩) (Prod.mk_le_mk.2 ⟨h3, h4⟩)
  have h1 : (hset E (a, b)).filter (fun y => y ≤ (p, q)) =
      ((Ioc b q).image fun j => (a, j)) ∪ (Ioc a p).image fun i => (i, b) := by
    ext ⟨i, j⟩
    simp only [hset, mem_filter, mem_union, mem_image, mem_Ioc, Prod.mk.injEq, Prod.mk_le_mk]
    constructor
    · rintro ⟨⟨h1, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩, h3, h4⟩
      · left; exact ⟨j, ⟨h2, h4⟩, rfl, rfl⟩
      · right; exact ⟨i, ⟨h2, h3⟩, rfl, rfl⟩
    · rintro (⟨_, h, rfl, rfl⟩ | ⟨_, h, rfl, rfl⟩)
      · exact ⟨⟨mem _ _ le_rfl h.1.le ha h.2, Or.inl ⟨rfl, h.1⟩⟩, ha, h.2⟩
      · exact ⟨⟨mem _ _ h.1.le le_rfl h.2 hb, Or.inr ⟨rfl, h.1⟩⟩, h.2, hb⟩
  have h2 : ∑ y ∈ hset E (a, b), Ph2 E (p, q) y =
      ∑ j ∈ Ioc b q, Ph2 E (p, q) (a, j) + ∑ i ∈ Ioc a p, Ph2 E (p, q) (i, b) := by
    rw [← sum_filter_add_sum_filter_not _ fun y => y ≤ (p, q), h1, sum_union, sum_image, sum_image,
      add_eq_left]
    · exact sum_eq_zero fun y hy => ite_eq_right (mem_filter.1 hy).2
    · intro _ _ _ _ h; exact (Prod.mk.inj h).1
    · intro _ _ _ _ h; exact (Prod.mk.inj h).2
    · rw [disjoint_left]; rintro ⟨i, j⟩
      simp only [mem_image, mem_Ioc, Prod.mk.injEq]
      rintro ⟨_, h, rfl, rfl⟩ ⟨_, h2, h3, h4⟩; omega
  rw [h2]
  have h3 : ∑ j ∈ Ioc b q, Ph2 E (p, q) (a, j) = Xw (fun i => hd E (i, q)) p a *
      (hd E (p, b) * Xw (fun j => hd E (p, j)) q b) := by
    have e : ∀ j ∈ Ioc b q, Ph2 E (p, q) (a, j) =
        Xw (fun i => hd E (i, q)) p a * Xw (fun j => hd E (p, j)) q j := fun j hj => by
      rw [Ph2, ite_eq_left (Prod.mk_le_mk.2 ⟨ha, (mem_Ioc.1 hj).2⟩)]
    rw [sum_congr rfl e, ← mul_sum]
    rcases hb.lt_or_eq with h | rfl
    · congr 1
      refine (Xw_mul (δ := fun j => (hd E (p, j) : ℝ)) h ?_).symm
      exact hd_ne_zero (y := (p, q)) (mem_filter.2 ⟨hcE, Or.inl ⟨rfl, h⟩⟩)
    · have : hd E (p, b) = 0 := by
        have := hd_split hE (mem_maxs.1 hc).1 hc le_rfl le_rfl; omega
      simp [this]
  have h4 : ∑ i ∈ Ioc a p, Ph2 E (p, q) (i, b) = (hd E (a, q) * Xw (fun i => hd E (i, q)) p a) *
      Xw (fun j => hd E (p, j)) q b := by
    have e : ∀ i ∈ Ioc a p, Ph2 E (p, q) (i, b) =
        Xw (fun i => hd E (i, q)) p i * Xw (fun j => hd E (p, j)) q b := fun i hi => by
      rw [Ph2, ite_eq_left (Prod.mk_le_mk.2 ⟨(mem_Ioc.1 hi).2, hb⟩)]
    rw [sum_congr rfl e, ← sum_mul]
    rcases ha.lt_or_eq with h | rfl
    · congr 1
      refine (Xw_mul (δ := fun i => (hd E (i, q) : ℝ)) h ?_).symm
      exact hd_ne_zero (y := (p, q)) (mem_filter.2 ⟨hcE, Or.inr ⟨rfl, h⟩⟩)
    · have : hd E (a, q) = 0 := by
        have := hd_split hE (mem_maxs.1 hc).1 hc le_rfl le_rfl; omega
      simp [this]
  rw [h3, h4, hd_split hE hx hc ha hb, Ph2, ite_eq_left hle]
  push_cast; ring

/-- The walk ends in some corner. -/
theorem sum_Ph2 {x : ℕ × ℕ} (hx : x ∈ E) : ∑ c ∈ maxs E, Ph2 E c x = 1 := by
  let N := E.sup fun p => p.1 + p.2
  have hN : ∀ y ∈ E, y.1 + y.2 ≤ N := fun y hy => le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hy
  induction hn : N - (x.1 + x.2) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hm : x ∈ maxs E
  · rw [sum_eq_single x]
    · simp [Ph2, Xw]
    · intro c hc hcx
      rw [Ph2, ite_eq_right fun h => hcx ((mem_maxs.1 hm).2 c (mem_maxs.1 hc).1 h)]
    · exact fun h => absurd hm h
  · have h1 : ∃ y, y ∈ hset E x := by
      rw [mem_maxs] at hm
      push Not at hm
      obtain ⟨y, hy, hxy, hne⟩ := hm hx
      obtain ⟨h1, h2⟩ := Prod.le_def.1 hxy
      by_cases h : x.2 < y.2
      · exact ⟨(x.1, y.2), mem_filter.2 ⟨hE x hx y hy _ (Prod.le_def.2 ⟨le_rfl, h.le⟩)
          (Prod.le_def.2 ⟨h1, le_rfl⟩), Or.inl ⟨rfl, h⟩⟩⟩
      · have h3 : x.2 = y.2 := by omega
        have h4 : x.1 < y.1 := lt_of_le_of_ne h1 fun h4 => hne (Prod.ext h4.symm h3.symm)
        exact ⟨y, mem_filter.2 ⟨hy, Or.inr ⟨h3.symm, h4⟩⟩⟩
    obtain ⟨y₀, hy₀⟩ := h1
    refine mul_left_cancel₀ (hd_ne_zero hy₀) ?_
    rw [mul_sum, sum_congr rfl fun c hc => Ph2_step hE hc hx fun h => hm (h ▸ hc), sum_comm,
      sum_congr rfl fun y hy => ?_, sum_const, hd, nsmul_eq_mul]
    obtain ⟨hyE, hy2⟩ := mem_filter.1 hy
    have := hN y hyE; have := hN x hx
    exact ih (N - (y.1 + y.2)) (by rcases hy2 with h | h <;> omega) hyE rfl

/-- The product of the hook quotients at a corner bounds the total weight. -/
theorem weight_le {c : ℕ × ℕ} (hc : c ∈ maxs E) : ∑ x ∈ E, Ph2 E c x ≤
    ∏ x ∈ E.filter (fun x => c ∈ hset E x), (1 + 1 / (hd E x : ℝ)) := by
  obtain ⟨p, q⟩ := c
  have hcE := (mem_maxs.1 hc).1
  have ex1 : ∃ a, (a, q) ∈ E := ⟨p, hcE⟩
  have ex2 : ∃ b, (p, b) ∈ E := ⟨q, hcE⟩
  set a₀ := Nat.find ex1 with ha₀
  set b₀ := Nat.find ex2 with hb₀
  have ha : a₀ ≤ p := Nat.find_min' ex1 hcE
  have hb : b₀ ≤ q := Nat.find_min' ex2 hcE
  have mA : ∀ i, a₀ ≤ i → i ≤ p → (i, q) ∈ E := fun i h1 h2 =>
    hE _ (Nat.find_spec ex1) _ hcE _ (Prod.mk_le_mk.2 ⟨h1, le_rfl⟩) (Prod.mk_le_mk.2 ⟨h2, le_rfl⟩)
  have mB : ∀ j, b₀ ≤ j → j ≤ q → (p, j) ∈ E := fun j h1 h2 =>
    hE _ (Nat.find_spec ex2) _ hcE _ (Prod.mk_le_mk.2 ⟨le_rfl, h1⟩) (Prod.mk_le_mk.2 ⟨le_rfl, h2⟩)
  have h1 : E.filter (fun x => (p, q) ∈ hset E x) =
      ((Ico a₀ p).image fun i => (i, q)) ∪ (Ico b₀ q).image fun j => (p, j) := by
    ext ⟨i, j⟩
    simp only [hset, mem_filter, mem_union, mem_image, mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, _, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
      · right; exact ⟨j, ⟨Nat.find_min' ex2 h1, h2⟩, rfl, rfl⟩
      · left; exact ⟨i, ⟨Nat.find_min' ex1 h1, h2⟩, rfl, rfl⟩
    · rintro (⟨_, h, rfl, rfl⟩ | ⟨_, h, rfl, rfl⟩)
      · exact ⟨mA _ h.1 h.2.le, hcE, Or.inr ⟨rfl, h.2⟩⟩
      · exact ⟨mB _ h.1 h.2.le, hcE, Or.inl ⟨rfl, h.2⟩⟩
  rw [h1, prod_union, prod_image, prod_image, ← sum_Xw (fun i => (hd E (i, q) : ℝ)) p a₀ ha,
    ← sum_Xw (fun j => (hd E (p, j) : ℝ)) q b₀ hb, sum_mul_sum, ← sum_product']
  · simp only [Ph2]
    rw [← sum_filter]
    have hn1 := Xw_nonneg (δ := fun i => (hd E (i, q) : ℝ)) (fun i => Nat.cast_nonneg _) p
    have hn2 := Xw_nonneg (δ := fun j => (hd E (p, j) : ℝ)) (fun i => Nat.cast_nonneg _) q
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => mul_nonneg (hn1 _) (hn2 _)
    obtain ⟨hx, hle⟩ := mem_filter.1 hx
    obtain ⟨h2, h3⟩ := Prod.le_def.1 hle
    refine mem_product.2 ⟨mem_Icc.2 ⟨Nat.find_min' ex1 ?_, h2⟩, mem_Icc.2 ⟨Nat.find_min' ex2 ?_, h3⟩⟩
    · exact hE x hx _ hcE _ (Prod.le_def.2 ⟨le_rfl, h3⟩) (Prod.le_def.2 ⟨h2, le_rfl⟩)
    · exact hE x hx _ hcE _ (Prod.le_def.2 ⟨h2, le_rfl⟩) (Prod.le_def.2 ⟨le_rfl, h3⟩)
  · intro _ _ _ _ h; exact (Prod.mk.inj h).2
  · intro _ _ _ _ h; exact (Prod.mk.inj h).1
  · rw [disjoint_left]; rintro ⟨i, j⟩
    simp only [mem_image, mem_Ico, Prod.mk.injEq]
    rintro ⟨_, h, rfl, rfl⟩ ⟨_, h2, h3, h4⟩; omega
end

theorem skew.erase_max {E : Diagram} (hE : skew E) {c : ℕ × ℕ} (hc : c ∈ maxs E) :
    skew (E.erase c) := by
  intro p hp r hr q hpq hqr
  refine mem_erase.2 ⟨?_, hE p (mem_erase.1 hp).2 r (mem_erase.1 hr).2 q hpq hqr⟩
  rintro rfl
  exact (mem_erase.1 hr).1 ((mem_maxs.1 hc).2 r (mem_erase.1 hr).2 hqr)

/-- The hook lower bound for the number of standard tableaux of a skew diagram. -/
theorem hook_bound {E : Diagram} (hE : skew E) :
    (E.card.factorial : ℝ) ≤ nx E * ∏ x ∈ E, ((hd E x : ℝ) + 1) := by
  induction hn : E.card generalizing E with
  | zero =>
    obtain rfl := card_eq_zero.1 hn
    simp [nx_empty]
  | succ n ih =>
    have h1 : ∀ c ∈ maxs E, (n.factorial : ℝ) * ∑ x ∈ E, Ph2 E c x ≤
        nx (E.erase c) * ∏ x ∈ E, ((hd E x : ℝ) + 1) := by
      intro c hc
      have hcE := (mem_maxs.1 hc).1
      have h2 := ih (hE.erase_max hc) (by rw [card_erase_of_mem hcE]; omega)
      have h3 : ∀ x ∈ E.erase c, ((hd (E.erase c) x : ℝ) + 1) *
          (if c ∈ hset E x then 1 + 1 / (hd E x : ℝ) else 1) = hd E x + 1 := by
        intro x _
        have e : hset (E.erase c) x = (hset E x).erase c := by
          ext y; simp only [hset, mem_filter, mem_erase]; tauto
        split_ifs with h
        · have h0 : 0 < hd E x := card_pos.2 ⟨c, h⟩
          have e2 : hd (E.erase c) x + 1 = hd E x := by
            rw [hd, e, card_erase_of_mem h]; unfold hd at h0 ⊢; omega
          have e3 : (hd (E.erase c) x : ℝ) + 1 = hd E x := by exact_mod_cast e2
          have h0' : (hd E x : ℝ) ≠ 0 := by positivity
          rw [e3]; field_simp
        · rw [hd, e, erase_eq_of_notMem h, mul_one]; rfl
      have h4 : ∏ x ∈ E, ((hd E x : ℝ) + 1) = (∏ x ∈ E.erase c, ((hd (E.erase c) x : ℝ) + 1)) *
          ∏ x ∈ E.filter (fun x => c ∈ hset E x), (1 + 1 / (hd E x : ℝ)) := by
        have h5 : hset E c = ∅ := by
          rw [hset, filter_eq_empty_iff]
          rintro y hy (⟨h, h'⟩ | ⟨h, h'⟩)
          · rw [(mem_maxs.1 hc).2 y hy (Prod.le_def.2 ⟨h.ge, h'.le⟩)] at h'; omega
          · rw [(mem_maxs.1 hc).2 y hy (Prod.le_def.2 ⟨h'.le, h.ge⟩)] at h'; omega
        rw [← mul_prod_erase E _ hcE, prod_filter, ← mul_prod_erase E (fun x => ite _ _ _) hcE, hd,
          h5, ← prod_congr rfl h3, prod_mul_distrib]
        simp
      rw [h4]
      have h5 := weight_le hE hc
      have h6 : 0 ≤ ∑ x ∈ E, Ph2 E c x := sum_nonneg fun x _ => by
        unfold Ph2; split_ifs
        · exact mul_nonneg (Xw_nonneg (fun _ => Nat.cast_nonneg _) _ _)
            (Xw_nonneg (fun _ => Nat.cast_nonneg _) _ _)
        · exact le_rfl
      calc _ ≤ ((nx (E.erase c) : ℝ) * ∏ x ∈ E.erase c, ((hd (E.erase c) x : ℝ) + 1)) *
            ∏ x ∈ E.filter (fun x => c ∈ hset E x), (1 + 1 / (hd E x : ℝ)) :=
          mul_le_mul h2 h5 h6 ((Nat.cast_nonneg _).trans h2)
        _ = _ := by ring
    have h2 := sum_le_sum h1
    rw [← mul_sum, sum_comm, sum_congr rfl fun x hx => sum_Ph2 hE hx, ← sum_mul, sum_const, hn] at h2
    have h3 : (∑ c ∈ maxs E, (nx (E.erase c) : ℝ)) ≤ nx E := by exact_mod_cast nx_last E
    calc ((n + 1).factorial : ℝ) = n.factorial * ((n + 1) • 1) := by
          rw [Nat.factorial_succ]; push_cast; simp; ring
      _ ≤ _ := h2
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (prod_nonneg fun x _ => by positivity)

end BksSkewNormality

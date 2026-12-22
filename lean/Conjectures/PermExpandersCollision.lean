import Conjectures.PermExpandersGroupTools
import Conjectures.PermExpandersSpectral
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noncommuting Collision Avoidance for Translated-Block Walks

Unconditional Lean 4 formalization of `results/permutation-group-expanders/accuracy.md`
§"A collision rule for noncommuting labels":
1. Generic single-level greedy assignment avoiding pairwise two-sided linear equations
   `c₁ i * f (b₁ i) * c₂ i ≠ c₃ i * f (b₂ i) * c₄ i` when `|ι| < |G|`
   (`exists_assignment_avoiding_pairwise`), and its odd-order strengthening simultaneously
   avoiding quadratic same-sign equations `f (d₁ j) * r₁ j * f (d₂ j) * r₂ j ≠ 1` via
   `odd_card_eq_of_mul_mul_eq` (`exists_assignment_avoiding_pairwise_and_prod`).
2. Multi-layer ordered-product walk specification `WalkRecordSpec` (unique record
   `(y₀, B₀, ..., Bₜ)` + single labeled edge between consecutive blocks).
3. `noncommuting_collision_free`: for any `A : Finset G` of size `L ≥ 1` and `M = |W|` words,
   if `|G| > (M * L)^2`, there exist multipliers `(b, u)` making all `M * L` products
   `z_w * a` pairwise distinct.
4. `odd_order_collision_and_inv_free`: for odd `|G| > 4 * M^2`, there exist multipliers `(b, u)`
   making all `M` words `z_w` pairwise distinct AND avoiding `z_w * z_{w'} = 1` for all `w, w'`,
   so `{z_w} ∪ {z_w⁻¹}` is a genuine inverse-closed set of exact size `2 * M` preserving any
   walk bias bound `η`!
-/

namespace PermExpanders

section GreedySingleLevelAssignment

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Single-level greedy assignment avoiding `|ι|` pairwise two-sided linear constraints
whenever `|ι| < |G|` (`accuracy.md` §2). -/
theorem exists_assignment_avoiding_pairwise {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι]
    (b₁ b₂ : ι → β) (hne : ∀ i, b₁ i ≠ b₂ i)
    (c₁ c₂ c₃ c₄ : ι → G)
    (hcard : Fintype.card ι < Fintype.card G) :
    ∃ f : β → G, ∀ i : ι, c₁ i * f (b₁ i) * c₂ i ≠ c₃ i * f (b₂ i) * c₄ i := by
  classical
  let n := Fintype.card β
  let e : Fin n ≃ β := (Fintype.equivFin β).symm
  -- Inductively assign `g : Fin k → G` for `k ≤ n`, satisfying every constraint whose both
  -- endpoints have index `< k`.
  suffices h : ∀ (k : ℕ) (_hk : k ≤ n),
      ∃ g : Fin k → G,
        ∀ (i : ι) (h1 : (e.symm (b₁ i)).1 < k) (h2 : (e.symm (b₂ i)).1 < k),
          c₁ i * g ⟨(e.symm (b₁ i)).1, h1⟩ * c₂ i ≠
            c₃ i * g ⟨(e.symm (b₂ i)).1, h2⟩ * c₄ i by
    obtain ⟨g, hg⟩ := h n le_rfl
    refine ⟨fun b => g (e.symm b), fun i => ?_⟩
    exact hg i (e.symm (b₁ i)).isLt (e.symm (b₂ i)).isLt
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun j => Fin.elim0 j, fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hkn
    obtain ⟨g, hg⟩ := ih (by omega)
    -- Each constraint `i` with one endpoint equal to `k` and the other `< k` forbids at most 1 value.
    let badVal : ι → G := fun i =>
      if h1 : (e.symm (b₁ i)).1 = k ∧ (e.symm (b₂ i)).1 < k then
        (c₁ i)⁻¹ * (c₃ i * g ⟨(e.symm (b₂ i)).1, h1.2⟩ * c₄ i) * (c₂ i)⁻¹
      else if h2 : (e.symm (b₂ i)).1 = k ∧ (e.symm (b₁ i)).1 < k then
        (c₃ i)⁻¹ * (c₁ i * g ⟨(e.symm (b₁ i)).1, h2.2⟩ * c₂ i) * (c₄ i)⁻¹
      else 1
    let forb : Finset G := Finset.univ.image badVal
    have hforb_lt : forb.card < Fintype.card G :=
      lt_of_le_of_lt Finset.card_image_le (by simpa using hcard)
    have hex : ∃ x : G, x ∉ forb := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset G) ⊆ forb := fun x _ => hall x
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨x, hx⟩ := hex
    let g' : Fin (k + 1) → G := fun j => if hj : j.1 < k then g ⟨j.1, hj⟩ else x
    refine ⟨g', fun i h1 h2 => ?_⟩
    have hne_idx : (e.symm (b₁ i)).1 ≠ (e.symm (b₂ i)).1 := fun heq =>
      hne i (e.symm.injective (Fin.ext heq))
    by_cases h1k : (e.symm (b₁ i)).1 < k <;> by_cases h2k : (e.symm (b₂ i)).1 < k
    · simpa [g', h1k, h2k] using hg i h1k h2k
    · have h2eq : (e.symm (b₂ i)).1 = k := by omega
      have hcond2 : (e.symm (b₂ i)).1 = k ∧ (e.symm (b₁ i)).1 < k := ⟨h2eq, h1k⟩
      have hcond1 : ¬ ((e.symm (b₁ i)).1 = k ∧ (e.symm (b₂ i)).1 < k) := by omega
      simp only [g', h1k, h2k, ↓reduceDIte]
      intro heq
      apply hx
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      dsimp only [badVal]
      rw [dite_eq_right hcond1, dite_eq_left hcond2]
      calc
        (c₃ i)⁻¹ * (c₁ i * g ⟨(e.symm (b₁ i)).1, h1k⟩ * c₂ i) * (c₄ i)⁻¹
            = (c₃ i)⁻¹ * (c₃ i * x * c₄ i) * (c₄ i)⁻¹ := by rw [heq]
        _ = x := by group
    · have h1eq : (e.symm (b₁ i)).1 = k := by omega
      have hcond1 : (e.symm (b₁ i)).1 = k ∧ (e.symm (b₂ i)).1 < k := ⟨h1eq, h2k⟩
      simp only [g', h1k, h2k, ↓reduceDIte]
      intro heq
      apply hx
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      dsimp only [badVal]
      rw [dite_eq_left hcond1]
      calc
        (c₁ i)⁻¹ * (c₃ i * g ⟨(e.symm (b₂ i)).1, h2k⟩ * c₄ i) * (c₂ i)⁻¹
            = (c₁ i)⁻¹ * (c₁ i * x * c₂ i) * (c₂ i)⁻¹ := by rw [heq]
        _ = x := by group
    · omega

/-- Single-level greedy assignment in an odd-order group simultaneously avoiding `|ι₁|` pairwise
linear constraints and `|ι₂|` product-to-identity constraints `f(d₁ j) * r₁ j * f(d₂ j) * r₂ j ≠ 1`
whenever `|ι₁| + |ι₂| < |G|` (`accuracy.md` §2). -/
theorem exists_assignment_avoiding_pairwise_and_prod
    {β ι₁ ι₂ : Type*} [Fintype β] [DecidableEq β] [Fintype ι₁] [Fintype ι₂]
    (hodd : Odd (Fintype.card G))
    (b₁ b₂ : ι₁ → β) (hne : ∀ i, b₁ i ≠ b₂ i)
    (c₁ c₂ c₃ c₄ : ι₁ → G)
    (d₁ d₂ : ι₂ → β) (r₁ r₂ : ι₂ → G)
    (hcard : Fintype.card ι₁ + Fintype.card ι₂ < Fintype.card G) :
    ∃ f : β → G,
      (∀ i : ι₁, c₁ i * f (b₁ i) * c₂ i ≠ c₃ i * f (b₂ i) * c₄ i) ∧
      (∀ j : ι₂, f (d₁ j) * r₁ j * f (d₂ j) * r₂ j ≠ 1) := by
  classical
  let n := Fintype.card β
  let e : Fin n ≃ β := (Fintype.equivFin β).symm
  suffices h : ∀ (k : ℕ) (_hk : k ≤ n),
      ∃ g : Fin k → G,
        (∀ (i : ι₁) (h1 : (e.symm (b₁ i)).1 < k) (h2 : (e.symm (b₂ i)).1 < k),
          c₁ i * g ⟨(e.symm (b₁ i)).1, h1⟩ * c₂ i ≠
            c₃ i * g ⟨(e.symm (b₂ i)).1, h2⟩ * c₄ i) ∧
        (∀ (j : ι₂) (h1 : (e.symm (d₁ j)).1 < k) (h2 : (e.symm (d₂ j)).1 < k),
          g ⟨(e.symm (d₁ j)).1, h1⟩ * r₁ j * g ⟨(e.symm (d₂ j)).1, h2⟩ * r₂ j ≠ 1) by
    obtain ⟨g, hg1, hg2⟩ := h n le_rfl
    refine ⟨fun b => g (e.symm b), fun i => hg1 i (e.symm (b₁ i)).isLt (e.symm (b₂ i)).isLt,
      fun j => hg2 j (e.symm (d₁ j)).isLt (e.symm (d₂ j)).isLt⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun j => Fin.elim0 j,
      fun _ h1 => absurd h1 (Nat.not_lt_zero _),
      fun _ h1 => absurd h1 (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hkn
    obtain ⟨g, hg1, hg2⟩ := ih (by omega)
    let bad1 : ι₁ → G := fun i =>
      if h1 : (e.symm (b₁ i)).1 = k ∧ (e.symm (b₂ i)).1 < k then
        (c₁ i)⁻¹ * (c₃ i * g ⟨(e.symm (b₂ i)).1, h1.2⟩ * c₄ i) * (c₂ i)⁻¹
      else if h2 : (e.symm (b₂ i)).1 = k ∧ (e.symm (b₁ i)).1 < k then
        (c₃ i)⁻¹ * (c₁ i * g ⟨(e.symm (b₁ i)).1, h2.2⟩ * c₂ i) * (c₄ i)⁻¹
      else 1
    -- For `ι₂`: when both endpoints equal `k`, `x * r₁ j * x * r₂ j = 1` has AT MOST ONE solution
    -- in an odd-order group by `odd_card_eq_of_mul_mul_eq`!
    let bad2 : ι₂ → G := fun j =>
      if h1 : (e.symm (d₁ j)).1 = k ∧ (e.symm (d₂ j)).1 < k then
        (r₁ j * g ⟨(e.symm (d₂ j)).1, h1.2⟩ * r₂ j)⁻¹
      else if h2 : (e.symm (d₂ j)).1 = k ∧ (e.symm (d₁ j)).1 < k then
        (g ⟨(e.symm (d₁ j)).1, h2.2⟩ * r₁ j)⁻¹ * (r₂ j)⁻¹
      else if hex : ∃ y : G, y * r₁ j * y * r₂ j = 1 then
        Classical.choose hex
      else 1
    let forb : Finset G := (Finset.univ.image bad1) ∪ (Finset.univ.image bad2)
    have hforb_lt : forb.card < Fintype.card G := by
      have h1 : forb.card ≤ (Finset.univ.image bad1).card + (Finset.univ.image bad2).card :=
        Finset.card_union_le _ _
      have h2 : (Finset.univ.image bad1).card ≤ Fintype.card ι₁ := by
        simpa using Finset.card_image_le (s := (Finset.univ : Finset ι₁)) (f := bad1)
      have h3 : (Finset.univ.image bad2).card ≤ Fintype.card ι₂ := by
        simpa using Finset.card_image_le (s := (Finset.univ : Finset ι₂)) (f := bad2)
      omega
    have hex : ∃ x : G, x ∉ forb := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset G) ⊆ forb := fun x _ => hall x
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨x, hx⟩ := hex
    have hx1 : x ∉ Finset.univ.image bad1 := fun h => hx (Finset.mem_union_left _ h)
    have hx2 : x ∉ Finset.univ.image bad2 := fun h => hx (Finset.mem_union_right _ h)
    let g' : Fin (k + 1) → G := fun j => if hj : j.1 < k then g ⟨j.1, hj⟩ else x
    refine ⟨g', fun i h1 h2 => ?_, fun j h1 h2 => ?_⟩
    · have hne_idx : (e.symm (b₁ i)).1 ≠ (e.symm (b₂ i)).1 := fun heq =>
        hne i (e.symm.injective (Fin.ext heq))
      by_cases h1k : (e.symm (b₁ i)).1 < k <;> by_cases h2k : (e.symm (b₂ i)).1 < k
      · simpa [g', h1k, h2k] using hg1 i h1k h2k
      · have h2eq : (e.symm (b₂ i)).1 = k := by omega
        have hcond2 : (e.symm (b₂ i)).1 = k ∧ (e.symm (b₁ i)).1 < k := ⟨h2eq, h1k⟩
        have hcond1 : ¬ ((e.symm (b₁ i)).1 = k ∧ (e.symm (b₂ i)).1 < k) := by omega
        simp only [g', h1k, h2k, ↓reduceDIte]
        intro heq
        apply hx1
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        dsimp only [bad1]
        rw [dite_eq_right hcond1, dite_eq_left hcond2]
        calc
          (c₃ i)⁻¹ * (c₁ i * g ⟨(e.symm (b₁ i)).1, h1k⟩ * c₂ i) * (c₄ i)⁻¹
              = (c₃ i)⁻¹ * (c₃ i * x * c₄ i) * (c₄ i)⁻¹ := by rw [heq]
          _ = x := by group
      · have h1eq : (e.symm (b₁ i)).1 = k := by omega
        have hcond1 : (e.symm (b₁ i)).1 = k ∧ (e.symm (b₂ i)).1 < k := ⟨h1eq, h2k⟩
        simp only [g', h1k, h2k, ↓reduceDIte]
        intro heq
        apply hx1
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        dsimp only [bad1]
        rw [dite_eq_left hcond1]
        calc
          (c₁ i)⁻¹ * (c₃ i * g ⟨(e.symm (b₂ i)).1, h2k⟩ * c₄ i) * (c₂ i)⁻¹
              = (c₁ i)⁻¹ * (c₁ i * x * c₂ i) * (c₂ i)⁻¹ := by rw [heq]
          _ = x := by group
      · omega
    · by_cases h1k : (e.symm (d₁ j)).1 < k <;> by_cases h2k : (e.symm (d₂ j)).1 < k
      · simpa [g', h1k, h2k] using hg2 j h1k h2k
      · have h2eq : (e.symm (d₂ j)).1 = k := by omega
        have hcond2 : (e.symm (d₂ j)).1 = k ∧ (e.symm (d₁ j)).1 < k := ⟨h2eq, h1k⟩
        have hcond1 : ¬ ((e.symm (d₁ j)).1 = k ∧ (e.symm (d₂ j)).1 < k) := by omega
        simp only [g', h1k, h2k, ↓reduceDIte]
        intro heq
        apply hx2
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
        dsimp only [bad2]
        rw [dite_eq_right hcond1, dite_eq_left hcond2]
        calc
          (g ⟨(e.symm (d₁ j)).1, h1k⟩ * r₁ j)⁻¹ * (r₂ j)⁻¹
              = (g ⟨(e.symm (d₁ j)).1, h1k⟩ * r₁ j)⁻¹ *
                  (g ⟨(e.symm (d₁ j)).1, h1k⟩ * r₁ j * x * r₂ j) * (r₂ j)⁻¹ := by
                rw [heq, mul_one]
          _ = x := by group
      · have h1eq : (e.symm (d₁ j)).1 = k := by omega
        have hcond1 : (e.symm (d₁ j)).1 = k ∧ (e.symm (d₂ j)).1 < k := ⟨h1eq, h2k⟩
        simp only [g', h1k, h2k, ↓reduceDIte]
        intro heq
        apply hx2
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
        dsimp only [bad2]
        rw [dite_eq_left hcond1]
        calc
          (r₁ j * g ⟨(e.symm (d₂ j)).1, h2k⟩ * r₂ j)⁻¹
              = (x * r₁ j * g ⟨(e.symm (d₂ j)).1, h2k⟩ * r₂ j) *
                  (r₁ j * g ⟨(e.symm (d₂ j)).1, h2k⟩ * r₂ j)⁻¹ := by rw [heq, one_mul]
          _ = x := by group
      · have h1eq : (e.symm (d₁ j)).1 = k := by omega
        have h2eq : (e.symm (d₂ j)).1 = k := by omega
        have hcond1 : ¬ ((e.symm (d₁ j)).1 = k ∧ (e.symm (d₂ j)).1 < k) := by omega
        have hcond2 : ¬ ((e.symm (d₂ j)).1 = k ∧ (e.symm (d₁ j)).1 < k) := by omega
        simp only [g', h1k, h2k, ↓reduceDIte]
        intro heq
        have hex_y : ∃ y : G, y * r₁ j * y * r₂ j = 1 := ⟨x, heq⟩
        have hy_spec : Classical.choose hex_y * r₁ j * Classical.choose hex_y * r₂ j = 1 :=
          Classical.choose_spec hex_y
        have hsame : Classical.choose hex_y * r₁ j * Classical.choose hex_y = x * r₁ j * x := by
          exact mul_right_cancel (hy_spec.trans heq.symm)
        have hxeq : Classical.choose hex_y = x :=
          odd_card_eq_of_mul_mul_eq hodd (r₁ j) (x * r₁ j * x) (Classical.choose hex_y) x hsame rfl
        apply hx2
        refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
        dsimp only [bad2]
        rw [dite_eq_right hcond1, dite_eq_right hcond2, dite_eq_left hex_y]
        exact hxeq

end GreedySingleLevelAssignment

section NoncommutingWalkCollision

/-- Combinatorial record of a `t`-step translated-block walk (`accuracy.md` §2):
each word `w : W` carries an initial register state `y0 w : Y`, block labels `blk j w : B j`,
and fixed inner group labels `lbl j w : G` (`j : Fin (t + 1)`), satisfying:
1. The record `(y0 w, blk 0 w, ..., blk t w)` uniquely identifies `w`.
2. Consecutive blocks `(blk j w, blk (j+1) w)` uniquely determine the edge endpoints, hence
   both `lbl j w` and `lbl (j+1) w`. -/
structure WalkRecordSpec (G : Type*) [Group G] (t : ℕ) where
  ht : 1 ≤ t
  W : Type
  Y : Type
  B : Fin (t + 1) → Type
  instFW : Fintype W
  instDW : DecidableEq W
  instFY : Fintype Y
  instDY : DecidableEq Y
  instFB : ∀ j, Fintype (B j)
  instDB : ∀ j, DecidableEq (B j)
  y0 : W → Y
  blk : ∀ j : Fin (t + 1), W → B j
  lbl : Fin (t + 1) → W → G
  hrec_inj : ∀ w₁ w₂ : W, y0 w₁ = y0 w₂ → (∀ j, blk j w₁ = blk j w₂) → w₁ = w₂
  hedge_lbl : ∀ (j : Fin (t + 1)) (hj : j.1 + 1 < t + 1) (w₁ w₂ : W),
    blk j w₁ = blk j w₂ → blk ⟨j.1 + 1, hj⟩ w₁ = blk ⟨j.1 + 1, hj⟩ w₂ →
    lbl j w₁ = lbl j w₂ ∧ lbl ⟨j.1 + 1, hj⟩ w₁ = lbl ⟨j.1 + 1, hj⟩ w₂

attribute [instance] WalkRecordSpec.instFW WalkRecordSpec.instDW WalkRecordSpec.instFY
  WalkRecordSpec.instDY WalkRecordSpec.instFB WalkRecordSpec.instDB

variable {G : Type*} [Group G] {t : ℕ}

/-- Partial ordered word product through layer `k` (`0 ≤ k ≤ t + 1`):
`wordPrefix 0 = b (y0 w)`, `wordPrefix (j + 1) = u j (blk j w) * lbl j w * wordPrefix j`. -/
def WalkRecordSpec.wordPrefix (spec : WalkRecordSpec G t)
    (b : spec.Y → G) (u : ∀ j : Fin (t + 1), spec.B j → G) :
    ∀ k : ℕ, k ≤ t + 1 → spec.W → G
  | 0, _, w => b (spec.y0 w)
  | k + 1, hk, w =>
      u ⟨k, by omega⟩ (spec.blk ⟨k, by omega⟩ w) * spec.lbl ⟨k, by omega⟩ w *
        WalkRecordSpec.wordPrefix spec b u k (by omega) w

/-- Full ordered word output `z_w = f_t(x_t) ⋯ f_0(x_0) b(y_0)` (`accuracy.md` §1). -/
def WalkRecordSpec.wordVal (spec : WalkRecordSpec G t)
    (b : spec.Y → G) (u : ∀ j : Fin (t + 1), spec.B j → G) (w : spec.W) : G :=
  spec.wordPrefix b u (t + 1) le_rfl w

/-- Prefix factors agree across layers `[k, t]` when all blocks match on `[k - 1, t]`
(or on `[0, t]` when `k = 0`). -/
lemma WalkRecordSpec.wordPrefix_congr_top (spec : WalkRecordSpec G t) (b : spec.Y → G)
    (u : ∀ j : Fin (t + 1), spec.B j → G) (w₁ w₂ : spec.W)
    {k : ℕ} (hk : k ≤ t + 1)
    (hblk : ∀ j : Fin (t + 1), k ≤ j.1 → spec.blk j w₁ = spec.blk j w₂)
    (hlbl : ∀ j : Fin (t + 1), k ≤ j.1 → spec.lbl j w₁ = spec.lbl j w₂) :
    ∃ P : G,
      spec.wordVal b u w₁ = P * spec.wordPrefix b u k hk w₁ ∧
      spec.wordVal b u w₂ = P * spec.wordPrefix b u k hk w₂ := by
  suffices h : ∀ (m : ℕ) (hm : m ≤ t + 1), k ≤ m →
      ∃ P : G,
        spec.wordPrefix b u m hm w₁ = P * spec.wordPrefix b u k hk w₁ ∧
        spec.wordPrefix b u m hm w₂ = P * spec.wordPrefix b u k hk w₂ from
    h (t + 1) le_rfl hk
  intro m
  induction m with
  | zero =>
    intro _ hkm
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨1, by simp, by simp⟩
  | succ m ih =>
    intro hm hkm
    by_cases hkeq : k = m + 1
    · subst hkeq; exact ⟨1, by simp, by simp⟩
    · obtain ⟨P, hP1, hP2⟩ := ih (by omega) (by omega)
      have hb := hblk ⟨m, by omega⟩ (by dsimp; omega)
      have hl := hlbl ⟨m, by omega⟩ (by dsimp; omega)
      refine ⟨u ⟨m, by omega⟩ (spec.blk ⟨m, by omega⟩ w₁) * spec.lbl ⟨m, by omega⟩ w₁ * P, ?_, ?_⟩
      · simp only [WalkRecordSpec.wordPrefix, hP1, mul_assoc]
      · simp only [WalkRecordSpec.wordPrefix, hb, hl, hP2, mul_assoc]

/-- **Noncommuting Collision Rule (`accuracy.md` §2):**
Given ANY `WalkRecordSpec G t` with `M = |W|` words and ANY finite subset `A : Finset G` of size
`L = A.card`, if `|G| > (M * L)^2`, there exist multipliers `(b, u)` such that all `M * L`
products `z_w * a` (`w : W, a ∈ A`) are pairwise distinct! -/
theorem noncommuting_collision_free [Fintype G] [DecidableEq G]
    (spec : WalkRecordSpec G t) (A : Finset G)
    (hcard : (Fintype.card spec.W * A.card) ^ 2 < Fintype.card G) :
    ∃ (b : spec.Y → G) (u : ∀ j : Fin (t + 1), spec.B j → G),
      ∀ (w₁ w₂ : spec.W) (a₁ a₂ : A),
        spec.wordVal b u w₁ * a₁.1 = spec.wordVal b u w₂ * a₂.1 → w₁ = w₂ ∧ a₁ = a₂ := by
  classical
  -- Step 0: Assign `b : Y → G` avoiding all level-`-1` pairs (where ALL blocks coincide and `y0 w₁ ≠ y0 w₂`).
  let Pneg := {p : (spec.W × A) × (spec.W × A) //
    spec.y0 p.1.1 ≠ spec.y0 p.2.1 ∧ ∀ j : Fin (t + 1), spec.blk j p.1.1 = spec.blk j p.2.1}
  have hPneg_card : Fintype.card Pneg < Fintype.card G := by
    have h1 : Fintype.card Pneg ≤ Fintype.card ((spec.W × A) × (spec.W × A)) :=
      Fintype.card_subtype_le _
    have h2 : Fintype.card ((spec.W × A) × (spec.W × A)) = (Fintype.card spec.W * A.card) ^ 2 := by
      simp [sq, Fintype.card_coe]
    omega
  obtain ⟨b, hb⟩ := exists_assignment_avoiding_pairwise
    (G := G) (β := spec.Y) (ι := Pneg)
    (fun p => spec.y0 p.1.1.1) (fun p => spec.y0 p.1.2.1)
    (fun p => p.2.1)
    (fun _ => 1) (fun p => p.1.1.2.1) (fun _ => 1) (fun p => p.1.2.2.1)
    hPneg_card
  -- Helper: assign layers `0, 1, ..., k - 1` (`k ≤ t + 1`) sequentially!
  -- At layer `j`, enforce that for all pairs `(w₁, a₁), (w₂, a₂)` with `blk j w₁ ≠ blk j w₂` and
  -- `∀ i > j, blk i w₁ = blk i w₂`:
  --   * if `j < t`: `lbl (j+1) w₁ * wordPrefix (j+1) w₁ * a₁ ≠ lbl (j+1) w₂ * wordPrefix (j+1) w₂ * a₂`
  --   * if `j = t`: `wordPrefix (t+1) w₁ * a₁ ≠ wordPrefix (t+1) w₂ * a₂`!
  suffices hlayers : ∀ (k : ℕ) (_hk : k ≤ t + 1),
      ∃ u : ∀ j : Fin (t + 1), spec.B j → G,
        ∀ (j : Fin (t + 1)), j.1 < k →
          ∀ (w₁ w₂ : spec.W) (a₁ a₂ : A),
            spec.blk j w₁ ≠ spec.blk j w₂ →
            (∀ i : Fin (t + 1), j.1 < i.1 → spec.blk i w₁ = spec.blk i w₂) →
            (if hj1 : j.1 + 1 < t + 1 then
              spec.lbl ⟨j.1 + 1, hj1⟩ w₁ * spec.wordPrefix b u (j.1 + 1) (by omega) w₁ * a₁.1 ≠
              spec.lbl ⟨j.1 + 1, hj1⟩ w₂ * spec.wordPrefix b u (j.1 + 1) (by omega) w₂ * a₂.1
            else
              spec.wordPrefix b u (t + 1) le_rfl w₁ * a₁.1 ≠
              spec.wordPrefix b u (t + 1) le_rfl w₂ * a₂.1) by
    obtain ⟨u, hu⟩ := hlayers (t + 1) le_rfl
    refine ⟨b, u, fun w₁ w₂ a₁ a₂ heq => ?_⟩
    by_cases hall : ∀ j : Fin (t + 1), spec.blk j w₁ = spec.blk j w₂
    · -- All blocks match → all labels match (since `t ≥ 1`) → prefix cancels!
      have hlbl_all : ∀ j : Fin (t + 1), spec.lbl j w₁ = spec.lbl j w₂ := by
        intro j
        by_cases hj : j.1 + 1 < t + 1
        · exact (spec.hedge_lbl j hj w₁ w₂ (hall j) (hall ⟨j.1 + 1, hj⟩)).1
        · have hjpos : 0 < j.1 := by have := spec.ht; omega
          have hprev : (j.1 - 1) + 1 < t + 1 := by omega
          have h := (spec.hedge_lbl ⟨j.1 - 1, by omega⟩ hprev w₁ w₂
            (hall ⟨j.1 - 1, by omega⟩) (hall ⟨(j.1 - 1) + 1, hprev⟩)).2
          have hjeq : (⟨(j.1 - 1) + 1, hprev⟩ : Fin (t + 1)) = j := Fin.ext (by dsimp; omega)
          rwa [hjeq] at h
      obtain ⟨P, hP1, hP2⟩ := spec.wordPrefix_congr_top b u w₁ w₂ (k := 0) (Nat.zero_le _)
        (fun j _ => hall j) (fun j _ => hlbl_all j)
      rw [hP1, hP2, mul_assoc, mul_assoc] at heq
      have hba : b (spec.y0 w₁) * a₁.1 = b (spec.y0 w₂) * a₂.1 := mul_left_cancel heq
      have hy : spec.y0 w₁ = spec.y0 w₂ := by
        by_contra hne
        have hbad := hb ⟨((w₁, a₁), (w₂, a₂)), hne, hall⟩
        simp only [one_mul] at hbad
        exact hbad hba
      have hw : w₁ = w₂ := spec.hrec_inj w₁ w₂ hy hall
      subst hw
      exact ⟨rfl, Subtype.ext (mul_left_cancel hba)⟩
    · -- Some block differs: pick the LARGEST `j_max` where `blk j w₁ ≠ blk j w₂`!
      exfalso
      let diffSet : Finset (Fin (t + 1)) := Finset.univ.filter fun j => spec.blk j w₁ ≠ spec.blk j w₂
      have hne : diffSet.Nonempty := by
        push Not at hall
        rcases hall with ⟨j, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      obtain ⟨jmax, hjmax_mem, hjmax_max⟩ :=
        Finset.exists_max_image diffSet Fin.val hne
      have hjmax_diff : spec.blk jmax w₁ ≠ spec.blk jmax w₂ := (Finset.mem_filter.mp hjmax_mem).2
      have habove : ∀ i : Fin (t + 1), jmax.1 < i.1 → spec.blk i w₁ = spec.blk i w₂ := by
        intro i hi
        by_contra hne_i
        have hle := hjmax_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩)
        omega
      have hspec := hu jmax jmax.isLt w₁ w₂ a₁ a₂ hjmax_diff habove
      by_cases hj1 : jmax.1 + 1 < t + 1
      · simp only [hj1, ↓reduceDIte] at hspec
        -- For all `i ≥ jmax + 2`, both `blk i` AND `lbl i` match!
        have hlbl_hi : ∀ i : Fin (t + 1), jmax.1 + 2 ≤ i.1 → spec.lbl i w₁ = spec.lbl i w₂ := by
          intro i hi
          have hprev : (i.1 - 1) + 1 < t + 1 := by omega
          have h := (spec.hedge_lbl ⟨i.1 - 1, by omega⟩ hprev w₁ w₂
            (habove ⟨i.1 - 1, by omega⟩ (by dsimp; omega))
            (habove ⟨(i.1 - 1) + 1, hprev⟩ (by dsimp; omega))).2
          have hieq : (⟨(i.1 - 1) + 1, hprev⟩ : Fin (t + 1)) = i := Fin.ext (by dsimp; omega)
          rwa [hieq] at h
        obtain ⟨P, hP1, hP2⟩ := spec.wordPrefix_congr_top b u w₁ w₂ (k := jmax.1 + 2) (by omega)
          (fun i hi => habove i (by omega)) hlbl_hi
        rw [hP1, hP2, mul_assoc, mul_assoc] at heq
        have heq1 := mul_left_cancel heq
        have hblk1 : spec.blk ⟨jmax.1 + 1, hj1⟩ w₁ = spec.blk ⟨jmax.1 + 1, hj1⟩ w₂ :=
          habove ⟨jmax.1 + 1, hj1⟩ (by dsimp; omega)
        change u ⟨jmax.1 + 1, hj1⟩ (spec.blk ⟨jmax.1 + 1, hj1⟩ w₁) *
            spec.lbl ⟨jmax.1 + 1, hj1⟩ w₁ * spec.wordPrefix b u (jmax.1 + 1) (by omega) w₁ * a₁.1 =
          u ⟨jmax.1 + 1, hj1⟩ (spec.blk ⟨jmax.1 + 1, hj1⟩ w₂) *
            spec.lbl ⟨jmax.1 + 1, hj1⟩ w₂ * spec.wordPrefix b u (jmax.1 + 1) (by omega) w₂ * a₂.1 at heq1
        rw [hblk1] at heq1
        simp only [mul_assoc] at heq1
        have heq2 := mul_left_cancel heq1
        exact hspec (by simpa [mul_assoc] using heq2)
      · simp only [hj1, ↓reduceDIte] at hspec
        exact hspec heq
  -- Prove `hlayers` by induction on `k`!
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ _ => 1, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hkt
    obtain ⟨u_prev, hu_prev⟩ := ih (by omega)
    let j₀ : Fin (t + 1) := ⟨k, hkt⟩
    -- Notice `wordPrefix b u m` ONLY depends on `u i` for `i.1 < m`!
    have hprefix_indep : ∀ (u₁ u₂ : ∀ j : Fin (t + 1), spec.B j → G) (m : ℕ) (hm : m ≤ t + 1),
        (∀ j : Fin (t + 1), j.1 < m → u₁ j = u₂ j) →
        ∀ w, spec.wordPrefix b u₁ m hm w = spec.wordPrefix b u₂ m hm w := by
      intro u₁ u₂ m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
        intro hm heq w
        simp only [WalkRecordSpec.wordPrefix, heq ⟨m, by omega⟩ (by dsimp; omega),
          ihm (by omega) (fun j hj => heq j (by omega)) w]
    -- Build the set of pairs active at layer `k`.
    let Pk := {p : (spec.W × A) × (spec.W × A) //
      spec.blk j₀ p.1.1 ≠ spec.blk j₀ p.2.1 ∧
      ∀ i : Fin (t + 1), k < i.1 → spec.blk i p.1.1 = spec.blk i p.2.1}
    have hPk_card : Fintype.card Pk < Fintype.card G := by
      have h1 : Fintype.card Pk ≤ Fintype.card ((spec.W × A) × (spec.W × A)) :=
        Fintype.card_subtype_le _
      have h2 : Fintype.card ((spec.W × A) × (spec.W × A)) = (Fintype.card spec.W * A.card) ^ 2 := by
        simp [sq, Fintype.card_coe]
      omega
    let leftFac : spec.W → G := fun w =>
      if hk1 : k + 1 < t + 1 then spec.lbl ⟨k + 1, hk1⟩ w else 1
    let rightFac : spec.W × A → G := fun wa =>
      spec.lbl j₀ wa.1 * spec.wordPrefix b u_prev k (by omega) wa.1 * wa.2.1
    obtain ⟨fk, hfk⟩ := exists_assignment_avoiding_pairwise
      (G := G) (β := spec.B j₀) (ι := Pk)
      (fun p => spec.blk j₀ p.1.1.1) (fun p => spec.blk j₀ p.1.2.1)
      (fun p => p.2.1)
      (fun p => leftFac p.1.1.1) (fun p => rightFac p.1.1)
      (fun p => leftFac p.1.2.1) (fun p => rightFac p.1.2)
      hPk_card
    let u_new : ∀ j : Fin (t + 1), spec.B j → G := fun j =>
      if hjeq : j = j₀ then hjeq ▸ fk else u_prev j
    have hu_lt : ∀ j : Fin (t + 1), j.1 < k → u_new j = u_prev j := fun j hj => by
      have hne : j ≠ j₀ := fun h => by have := congrArg Fin.val h; dsimp [j₀] at this; omega
      simp [u_new, hne]
    have hu_eq : u_new ⟨k, hkt⟩ = fk := by simp [u_new, j₀]
    refine ⟨u_new, fun j hj w₁ w₂ a₁ a₂ hdiff habove => ?_⟩
    by_cases hjk : j.1 < k
    · have hprev := hu_prev j hjk w₁ w₂ a₁ a₂ hdiff habove
      have hpre1 := hprefix_indep u_new u_prev (j.1 + 1) (by omega) (fun i hi => hu_lt i (by omega))
      by_cases hj1 : j.1 + 1 < t + 1
      · simp only [hj1, ↓reduceDIte] at hprev ⊢
        rw [hpre1 w₁, hpre1 w₂]
        exact hprev
      · omega
    · have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
      subst hjeq
      have hpre := hprefix_indep u_new u_prev k (by omega) hu_lt
      have hbad := hfk ⟨((w₁, a₁), (w₂, a₂)), hdiff, habove⟩
      by_cases hk1 : k + 1 < t + 1
      · simp only [j₀, hk1, ↓reduceDIte]
        simp only [leftFac, rightFac, hk1, ↓reduceDIte] at hbad
        simp only [WalkRecordSpec.wordPrefix, hu_eq, hpre w₁, hpre w₂, mul_assoc]
        simpa [j₀, mul_assoc] using hbad
      · have hkt_eq : t + 1 = k + 1 := by omega
        have hpref_eq : ∀ (m₁ m₂ : ℕ) (h1 : m₁ ≤ t + 1) (h2 : m₂ ≤ t + 1), m₁ = m₂ →
            ∀ w, spec.wordPrefix b u_new m₁ h1 w = spec.wordPrefix b u_new m₂ h2 w := by
          rintro _ _ _ _ rfl _; rfl
        simp only [j₀, hk1, ↓reduceDIte]
        simp only [leftFac, rightFac, hk1, ↓reduceDIte, one_mul] at hbad
        have hw1 : spec.wordPrefix b u_new (t + 1) le_rfl w₁ =
            fk (spec.blk j₀ w₁) * spec.lbl j₀ w₁ * spec.wordPrefix b u_prev k (by omega) w₁ := by
          rw [hpref_eq (t + 1) (k + 1) le_rfl (by omega) hkt_eq w₁]
          dsimp only [j₀]
          simp only [WalkRecordSpec.wordPrefix, hu_eq, hpre w₁]
        have hw2 : spec.wordPrefix b u_new (t + 1) le_rfl w₂ =
            fk (spec.blk j₀ w₂) * spec.lbl j₀ w₂ * spec.wordPrefix b u_prev k (by omega) w₂ := by
          rw [hpref_eq (t + 1) (k + 1) le_rfl (by omega) hkt_eq w₂]
          dsimp only [j₀]
          simp only [WalkRecordSpec.wordPrefix, hu_eq, hpre w₂]
        rw [hw1, hw2]
        simpa [mul_assoc] using hbad

/-- **Odd-Order Collision + Inverse Avoidance (`accuracy.md` §2):**
When `|G|` is odd and `|G| > 4 * M^2` (`M = |W|`), there exist multipliers `(b, u)` such that
all `M` words `z_w` are pairwise distinct AND `z_w * z_{w'} ≠ 1` for all `w, w' : W`.
Consequently, `S = {z_w} ∪ {z_w⁻¹}` is an inverse-closed set of exact cardinality `2 * M`
whose spectral bias is bounded by the walk's bias! -/
theorem odd_order_collision_and_inv_free [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G))
    (spec : WalkRecordSpec G t)
    (hcard : 4 * (Fintype.card spec.W) ^ 2 < Fintype.card G) :
    ∃ (b : spec.Y → G) (u : ∀ j : Fin (t + 1), spec.B j → G),
      Function.Injective (spec.wordVal b u) ∧
      ∀ w₁ w₂ : spec.W, spec.wordVal b u w₁ * spec.wordVal b u w₂ ≠ 1 := by
  classical
  -- Step 1: Choose `b` and `u_0, ..., u_{t-1}` using `noncommuting_collision_free` on `A = {1}`
  -- to handle all collisions whose latest differing level is `< t`!
  have hcard1 : (Fintype.card spec.W * ({(1 : G)} : Finset G).card) ^ 2 < Fintype.card G := by
    simp only [Finset.card_singleton, mul_one]
    nlinarith
  obtain ⟨b, u₀, hu₀⟩ := noncommuting_collision_free spec {1} hcard1
  -- Now re-choose ONLY the top layer `u_t : B t → G` using `exists_assignment_avoiding_pairwise_and_prod`,
  -- keeping `b` and `u_0, ..., u_{t-1}` fixed!
  let jt : Fin (t + 1) := ⟨t, Nat.lt_succ_self t⟩
  let Ptop := {p : spec.W × spec.W // spec.blk jt p.1 ≠ spec.blk jt p.2}
  have htop_card : Fintype.card Ptop + Fintype.card (spec.W × spec.W) < Fintype.card G := by
    have h1 : Fintype.card Ptop ≤ Fintype.card (spec.W × spec.W) := Fintype.card_subtype_le _
    have h2 : Fintype.card (spec.W × spec.W) = (Fintype.card spec.W) ^ 2 := by simp [sq]
    omega
  let R : spec.W → G := fun w => spec.lbl jt w * spec.wordPrefix b u₀ t (by omega) w
  obtain ⟨ft, hft_ne, hft_inv⟩ := exists_assignment_avoiding_pairwise_and_prod
    (G := G) (β := spec.B jt) (ι₁ := Ptop) (ι₂ := spec.W × spec.W)
    hodd
    (fun p => spec.blk jt p.1.1) (fun p => spec.blk jt p.1.2)
    (fun p => p.2)
    (fun _ => 1) (fun p => R p.1.1) (fun _ => 1) (fun p => R p.1.2)
    (fun p => spec.blk jt p.1) (fun p => spec.blk jt p.2)
    (fun p => R p.1) (fun p => R p.2)
    htop_card
  let u : ∀ j : Fin (t + 1), spec.B j → G := fun j =>
    if hjeq : j = jt then hjeq ▸ ft else u₀ j
  have hprefix_eq : ∀ w : spec.W,
      spec.wordPrefix b u t (by omega) w = spec.wordPrefix b u₀ t (by omega) w := by
    suffices h : ∀ (m : ℕ) (hm : m ≤ t), ∀ w,
        spec.wordPrefix b u m (by omega) w = spec.wordPrefix b u₀ m (by omega) w from h t le_rfl
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro hm w
      have hne : (⟨m, by omega⟩ : Fin (t + 1)) ≠ jt := by
        intro h; have := congrArg Fin.val h; dsimp [jt] at this; omega
      have hu_ne : u ⟨m, by omega⟩ = u₀ ⟨m, by omega⟩ := by simp [u, hne]
      simp only [WalkRecordSpec.wordPrefix, hu_ne, ihm (by omega) w]
  have hujt : u jt = ft := by simp [u]
  have hval_eq : ∀ w : spec.W, spec.wordVal b u w = ft (spec.blk jt w) * R w := by
    intro w
    change u jt (spec.blk jt w) * spec.lbl jt w * spec.wordPrefix b u t (by omega) w = _
    rw [hujt, hprefix_eq w]
    simp only [R, mul_assoc]
  have hval0_eq : ∀ w : spec.W, spec.wordVal b u₀ w = u₀ jt (spec.blk jt w) * R w := by
    intro w
    change u₀ jt (spec.blk jt w) * spec.lbl jt w * spec.wordPrefix b u₀ t (by omega) w = _
    simp only [R, mul_assoc]
  refine ⟨b, u, ?_, fun w₁ w₂ => ?_⟩
  · intro w₁ w₂ heq
    by_cases htop : spec.blk jt w₁ = spec.blk jt w₂
    · -- Top block matches → cancel `ft (blk jt w₁)`, so `R w₁ = R w₂`, hence `wordVal b u₀ w₁ = wordVal b u₀ w₂`!
      rw [hval_eq w₁, hval_eq w₂, htop] at heq
      have hR : R w₁ = R w₂ := mul_left_cancel heq
      have heq0 : spec.wordVal b u₀ w₁ * (1 : G) = spec.wordVal b u₀ w₂ * (1 : G) := by
        rw [hval0_eq w₁, hval0_eq w₂, htop, hR]
      exact (hu₀ w₁ w₂ ⟨1, Finset.mem_singleton_self 1⟩ ⟨1, Finset.mem_singleton_self 1⟩ heq0).1
    · exfalso
      have hbad := hft_ne ⟨(w₁, w₂), htop⟩
      simp only [one_mul] at hbad
      rw [hval_eq w₁, hval_eq w₂] at heq
      exact hbad heq
  · rw [hval_eq w₁, hval_eq w₂]
    have hbad := hft_inv (w₁, w₂)
    simpa [mul_assoc] using hbad

/-- Combining walk bias `η` with `odd_order_collision_and_inv_free`:
the symmetric set `S = {z_w} ∪ {z_w⁻¹}` has exact cardinality `2 * M` and `FinsetHasBias S η`! -/
theorem odd_order_walk_to_symmetric_finset [Fintype G] [DecidableEq G]
    {m : ℕ} (z : Fin m → G) {η : ℝ}
    (hbias : HasBias z η)
    (hinj : Function.Injective z)
    (hnoinv : ∀ i j : Fin m, z i * z j ≠ 1) :
    let S : Finset G := Finset.univ.image z ∪ Finset.univ.image (fun i => (z i)⁻¹)
    S.Nonempty ∧ (∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) ∧ S.card = 2 * m ∧ FinsetHasBias S η := by
  classical
  intro S
  let T₁ : Finset G := Finset.univ.image z
  let T₂ : Finset G := Finset.univ.image (fun i => (z i)⁻¹)
  have hT₁_card : T₁.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hT₂_card : T₂.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => hinj (inv_inj.mp h)),
      Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_image.mp hg1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hg2 with ⟨j, _, heq⟩
    exact hnoinv i j (by rw [← heq, inv_mul_cancel])
  have hScard : S.card = 2 * m := by
    change (T₁ ∪ T₂).card = 2 * m
    rw [Finset.card_union_of_disjoint hdisj, hT₁_card, hT₂_card]
    ring
  have hm : 0 < m := hbias.1
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSinv : ∀ x : G, x ∈ S ↔ x⁻¹ ∈ S := by
    intro x
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl ⟨i, (inv_inv (z i)).symm⟩
    · rintro (⟨i, heq⟩ | ⟨i, heq⟩)
      · exact Or.inr ⟨i, by simpa using congrArg Inv.inv heq⟩
      · exact Or.inl ⟨i, by simpa using congrArg Inv.inv heq⟩
  refine ⟨hSne, hSinv, hScard, hSne, hbias.2.1, fun f hf => ?_⟩
  have hsym := hasBias_append_inv hbias
  let zsym : Fin (m + m) → G := fun i =>
    if h : i.1 < m then z ⟨i.1, h⟩ else (z ⟨i.1 - m, by omega⟩)⁻¹
  have havg_eq : cayleyAvgFinset S f = cayleyAvg zsym f := by
    ext x
    unfold cayleyAvgFinset cayleyAvg
    have hcard_eq : (S.card : ℝ) = ((m + m : ℕ) : ℝ) := by exact_mod_cast (by omega : S.card = m + m)
    rw [hcard_eq]
    congr 1
    change ∑ s ∈ T₁ ∪ T₂, regAction s f x = _
    rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hinj h),
      Finset.sum_image (fun a _ b _ h => hinj (inv_inj.mp h))]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hEq : zsym (Fin.castAdd m i) = z i := by
        dsimp only [zsym]
        rw [dite_eq_left (show (Fin.castAdd m i).1 < m by simp)]
        congr 1
      rw [hEq]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hEq : zsym (Fin.natAdd m i) = (z i)⁻¹ := by
        dsimp only [zsym]
        rw [dite_eq_right (show ¬ (Fin.natAdd m i).1 < m by simp)]
        congr 2; exact Fin.ext (by simp)
      rw [hEq]
  rw [havg_eq]
  exact hsym.2.2 f hf

end NoncommutingWalkCollision

end PermExpanders

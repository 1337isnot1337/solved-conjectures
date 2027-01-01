/-
Recolouring through independent fibres, after
`results/cereceda-weighted-recoloring-fibers/PROOF.md`: a balanced distribution on sections
makes the weighted distance of the quotient exact, a dominated representative in each fibre
normalizes every colouring, and merging dominated blocks costs the price of the losing block.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace RecoloringFibers

open Finset Function SimpleGraph

variable {V W C M : Type} [DecidableEq V] [DecidableEq W] [DecidableEq C]

/-- A proper colouring. -/
def Proper (G : SimpleGraph V) (σ : V → C) : Prop := ∀ x y, G.Adj x y → σ x ≠ σ y

set_option inductive.autoPromoteIndices false in
/-- `Path G price σ τ d`: a sequence of single-vertex recolourings from `σ` to `τ` through
proper colourings, in which the prices of the recoloured vertices add up to `d`. A move may
assign the current colour and still incurs its price. With nonnegative prices, deleting such
moves preserves an upper bound on the cost but can change the exact cost. -/
inductive Path [AddCommMonoid M] (G : SimpleGraph V) (price : V → M) :
    (V → C) → (V → C) → M → Prop
  | refl (σ : V → C) (h : Proper G σ) : Path G price σ σ 0
  | step {σ τ : V → C} {d : M} (h : Path G price σ τ d) (x : V) (a : C)
      (hp : Proper G (update τ x a)) : Path G price σ (update τ x a) (d + price x)

namespace Path

variable [AddCommMonoid M] {G : SimpleGraph V} {price : V → M} {σ τ υ : V → C} {d e : M}

omit [DecidableEq C] in
theorem proper_left (h : Path G price σ τ d) : Proper G σ := by
  induction h with
  | refl σ h => exact h
  | step _ _ _ _ ih => exact ih

omit [DecidableEq C] in
theorem proper_right (h : Path G price σ τ d) : Proper G τ := by
  induction h with
  | refl σ h => exact h
  | step _ _ _ hp _ => exact hp

omit [DecidableEq C] in
theorem trans (h : Path G price σ τ d) (h' : Path G price τ υ e) : Path G price σ υ (d + e) := by
  induction h' with
  | refl _ _ => rwa [add_zero]
  | step _ x a hp ih => rw [← add_assoc]; exact (ih h).step x a hp

omit [DecidableEq C] in
/-- A single move. -/
theorem single (h : Proper G σ) (x : V) (a : C) (hp : Proper G (update σ x a)) :
    Path G price σ (update σ x a) (price x) := by
  have := (Path.refl (price := price) σ h).step x a hp
  rwa [zero_add] at this

omit [DecidableEq C] in
/-- Moves can be undone. -/
theorem symm (h : Path G price σ τ d) : Path G price τ σ d := by
  induction h with
  | refl σ h => exact .refl σ h
  | step h x a hp ih =>
    rename_i τ d
    have hback : update (update τ x a) x (τ x) = τ := by
      rw [update_idem, update_eq_self]
    have first : Path G price (update τ x a) τ (price x) := by
      have := single (price := price) hp x (τ x) (by rw [hback]; exact h.proper_right)
      rwa [hback] at this
    rw [add_comm]
    exact first.trans ih

end Path

/-! ### Recolouring one independent set at once -/

section Block

variable [AddCommMonoid M] {G : SimpleGraph V} {price : V → M}

omit [DecidableEq C] in
/-- An independent set of vertices can be moved to a colour absent from the rest of their
neighbourhoods, one vertex at a time, at the cost of its total price. -/
theorem recolor_set {σ : V → C} (hσ : Proper G σ) (a : C) (s : Finset V)
    (hind : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) (hfree : ∀ x ∈ s, ∀ y, G.Adj x y → y ∉ s → σ y ≠ a) :
    Path G price σ (fun x => if x ∈ s then a else σ x) (∑ x ∈ s, price x) := by
  have main : ∀ t ⊆ s, Path G price σ (fun x => if x ∈ t then a else σ x) (∑ x ∈ t, price x) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro _
      simpa using Path.refl (price := price) σ hσ
    | insert v t hv ih =>
      intro ht
      have hts : t ⊆ s := (subset_insert _ _).trans ht
      have e : (fun x => if x ∈ insert v t then a else σ x) =
          update (fun x => if x ∈ t then a else σ x) v a := by
        funext x
        by_cases h : x = v
        · subst h; simp
        · simp [h]
      rw [e, sum_insert hv, add_comm]
      refine (ih hts).step v a ?_
      rw [← e]
      intro x y hxy
      have key : ∀ x y, G.Adj x y → x ∈ insert v t → y ∉ insert v t → a ≠ σ y := by
        intro x y hxy hx hy
        have hxs : x ∈ s := ht hx
        by_cases hys : y ∈ s
        · exact absurd hxy (hind x hxs y hys)
        · exact (hfree x hxs y hxy hys).symm
      by_cases hx : x ∈ insert v t <;> by_cases hy : y ∈ insert v t
      · exact absurd hxy (hind x (ht hx) y (ht hy))
      · simp only [ite_eq_left hx, ite_eq_right hy]
        exact key x y hxy hx hy
      · simp only [ite_eq_right hx, ite_eq_left hy]
        exact (key y x hxy.symm hy hx).symm
      · simp only [ite_eq_right hx, ite_eq_right hy]
        exact hσ x y hxy
  exact main s subset_rfl

end Block

/-! ### Fibres over a quotient -/

variable [Fintype V] [Fintype W]

/-- `π` presents `G` as independent fibres over the template `Q`: every vertex of `Q` has a
nonempty fibre, and edges of `G` cross only along edges of `Q`. -/
structure Fibered (G : SimpleGraph V) (Q : SimpleGraph W) (π : V → W) : Prop where
  surj : Surjective π
  adj : ∀ x y, G.Adj x y → Q.Adj (π x) (π y)

/-- The total price of the fibre over `i`. -/
def fibre (π : V → W) (i : W) : Finset V := univ.filter fun x => π x = i

omit [DecidableEq V] [Fintype W] in
theorem mem_fibre {π : V → W} {i : W} {x : V} : x ∈ fibre π i ↔ π x = i := by simp [fibre]

def weight [AddCommMonoid M] (π : V → W) (price : V → M) (i : W) : M := ∑ x ∈ fibre π i, price x

variable {G : SimpleGraph V} {Q : SimpleGraph W} {π : V → W}

omit [DecidableEq V] [DecidableEq W] [DecidableEq C] [Fintype V] [Fintype W] in
/-- A lifted colouring is proper. -/
theorem Fibered.proper_comp (F : Fibered G Q π) {α : W → C} (h : Proper Q α) :
    Proper G (α ∘ π) := fun x y hxy => h _ _ (F.adj x y hxy)

omit [DecidableEq C] [Fintype W] in
/-- The upper bound: every path in the template lifts with the same weighted cost. -/
theorem Fibered.lift [AddCommMonoid M] (F : Fibered G Q π) {price : V → M} {α β : W → C} {d : M}
    (h : Path Q (weight π price) α β d) : Path G price (α ∘ π) (β ∘ π) d := by
  induction h with
  | refl σ h => exact .refl _ (F.proper_comp h)
  | step h i a hp ih =>
    rename_i τ d
    refine ih.trans ?_
    have e : update τ i a ∘ π = fun x => if x ∈ fibre π i then a else (τ ∘ π) x := by
      funext x
      by_cases hx : π x = i
      · simp [hx, mem_fibre]
      · simp [hx, mem_fibre]
    rw [e]
    refine recolor_set (F.proper_comp h.proper_right) a (fibre π i) ?_ ?_
    · intro x hx y hy hxy
      rw [mem_fibre] at hx hy
      exact (F.adj x y hxy).ne (hx.trans hy.symm)
    · intro x hx y hxy hy
      rw [mem_fibre] at hx hy
      have := hp (π y) i (by rw [← hx]; exact (F.adj x y hxy).symm)
      rwa [update_of_ne hy, update_self] at this

/-! ### Balanced sections and exact distance -/

/-- A choice of one vertex in every fibre which carries every edge of the template. -/
def Section (G : SimpleGraph V) (Q : SimpleGraph W) (π : V → W) (s : W → V) : Prop :=
  (∀ i, π (s i) = i) ∧ ∀ i j, Q.Adj i j → G.Adj (s i) (s j)

/-- A distribution on sections which chooses each vertex with probability proportional to
its price within its fibre. -/
structure Balanced (G : SimpleGraph V) (Q : SimpleGraph W) (π : V → W) (price : V → ℝ)
    (p : (W → V) → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ p s
  total : ∑ s, p s = 1
  support : ∀ s, p s ≠ 0 → Section G Q π s
  marginal : ∀ x, (∑ s ∈ univ.filter fun s => s (π x) = x, p s) * weight π price (π x) = price x

omit [DecidableEq C] in
/-- Restricting a path of `G` to a balanced section gives, on average, the same cost. -/
theorem Fibered.project (_F : Fibered G Q π) {price : V → ℝ} {p : (W → V) → ℝ}
    (B : Balanced G Q π price p) {σ τ : V → C} {d : ℝ} (h : Path G price σ τ d) :
    ∃ f : (W → V) → ℝ, (∀ s, Section G Q π s → Path Q (weight π price) (σ ∘ s) (τ ∘ s) (f s)) ∧
      ∑ s, p s * f s = d := by
  have restrict : ∀ {ρ : V → C} {s}, Section G Q π s → Proper G ρ → Proper Q (ρ ∘ s) :=
    fun hs hρ i j hij => hρ _ _ (hs.2 i j hij)
  induction h with
  | refl σ h => exact ⟨0, fun s hs => .refl _ (restrict hs h), by simp⟩
  | step h x a hp ih =>
    rename_i τ d
    obtain ⟨f, hf, hsum⟩ := ih
    refine ⟨fun s => f s + if s (π x) = x then weight π price (π x) else 0, fun s hs => ?_, ?_⟩
    · by_cases hx : s (π x) = x
      · have e : update τ x a ∘ s = update (τ ∘ s) (π x) a := by
          funext i
          by_cases hi : i = π x
          · subst hi; simp [hx]
          · have : s i ≠ x := fun h => hi (by rw [← hs.1 i, h])
            simp [hi, this]
        simp only [ite_eq_left hx]
        rw [e]
        refine (hf s hs).step (π x) a ?_
        rw [← e]
        exact restrict hs hp
      · have e : update τ x a ∘ s = τ ∘ s := by
          funext i
          have : s i ≠ x := fun h => hx (by rw [← h, hs.1 i])
          simp [this]
        simp only [ite_eq_right hx, add_zero]
        rw [e]
        exact hf s hs
    · simp only [mul_add, sum_add_distrib, hsum, mul_ite, mul_zero]
      rw [← sum_filter, ← sum_mul, B.marginal]

omit [DecidableEq C] in
/-- The lower bound: a path of `G` between lifted colourings costs at least as much as some
path of the template. -/
theorem Fibered.exists_le (F : Fibered G Q π) {price : V → ℝ} {p : (W → V) → ℝ}
    (B : Balanced G Q π price p) {α β : W → C} {d : ℝ} (h : Path G price (α ∘ π) (β ∘ π) d) :
    ∃ e ≤ d, Path Q (weight π price) α β e := by
  obtain ⟨f, hf, hsum⟩ := F.project B h
  have : ∃ s, p s ≠ 0 ∧ f s ≤ d := by
    by_contra hcon
    push Not at hcon
    have hpos : ∃ s, 0 < p s := by
      by_contra h0
      push Not at h0
      have : ∑ s, p s ≤ 0 := sum_nonpos fun s _ => h0 s
      rw [B.total] at this
      exact absurd this (by norm_num)
    obtain ⟨s₀, hs₀⟩ := hpos
    have : ∑ s, p s * d < ∑ s, p s * f s := by
      refine sum_lt_sum (fun s _ => ?_) ⟨s₀, mem_univ _, ?_⟩
      · rcases (B.nonneg s).lt_or_eq with h | h
        · exact mul_le_mul_of_nonneg_left (hcon s h.ne').le h.le
        · simp [← h]
      · exact mul_lt_mul_of_pos_left (hcon s₀ hs₀.ne') hs₀
    rw [← sum_mul, B.total, one_mul, hsum] at this
    exact lt_irrefl _ this
  obtain ⟨s, hs, hle⟩ := this
  have hsec := B.support s hs
  have id : ∀ γ : W → C, (γ ∘ π) ∘ s = γ := fun γ => funext fun i => by simp [hsec.1 i]
  have := hf s hsec
  rw [id, id] at this
  exact ⟨f s, hle, this⟩

omit [DecidableEq C] in
/-- The exact distance theorem: with balanced sections, lifted colourings are within cost
`d` in `G` exactly when the colourings are within cost `d` in the weighted template. -/
theorem Fibered.distance_eq (F : Fibered G Q π) {price : V → ℝ}
    {p : (W → V) → ℝ} (B : Balanced G Q π price p) (α β : W → C) (d : ℝ) :
    (∃ e ≤ d, Path G price (α ∘ π) (β ∘ π) e) ↔ ∃ e ≤ d, Path Q (weight π price) α β e := by
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨e', he', h'⟩ := F.exists_le B h
    exact ⟨e', he'.trans he, h'⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, F.lift h⟩

/-- When every edge of the template carries the complete join of its two fibres, choosing
the representatives independently is balanced. -/
theorem Fibered.balanced_of_complete (F : Fibered G Q π)
    (complete : ∀ x y, Q.Adj (π x) (π y) → G.Adj x y) {price : V → ℝ} (hprice : ∀ x, 0 < price x) :
    ∃ p, Balanced G Q π price p := by
  have hw : ∀ i, 0 < weight π price i := by
    intro i
    obtain ⟨x, hx⟩ := F.surj i
    exact sum_pos (fun y _ => hprice y) ⟨x, mem_fibre.2 hx⟩
  let q : W → V → ℝ := fun i x => if π x = i then price x / weight π price i else 0
  have one : ∀ i, ∑ x, q i x = 1 := by
    intro i
    simp only [q]
    rw [← sum_filter, ← sum_div]
    exact div_self (hw i).ne'
  refine ⟨fun s => ∏ i, q i (s i), fun s => ?_, ?_, fun s hs => ?_, fun x => ?_⟩
  · refine prod_nonneg fun i _ => ?_
    simp only [q]
    split_ifs
    · exact (div_pos (hprice _) (hw i)).le
    · exact le_rfl
  · rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => one i
  · have h : ∀ i, π (s i) = i := by
      intro i
      have := prod_ne_zero_iff.1 hs i (mem_univ _)
      simp only [q] at this
      by_contra hc
      exact this (ite_eq_right hc)
    exact ⟨h, fun i j hij => complete _ _ (by rwa [h i, h j])⟩
  · -- the marginal at `x`
    let q' : W → V → ℝ := fun i y => if i = π x then (if y = x then q i y else 0) else q i y
    have e : (∑ s ∈ univ.filter fun s : W → V => s (π x) = x, ∏ i, q i (s i)) = ∑ s : W → V, ∏ i, q' i (s i) := by
      rw [sum_filter]
      refine sum_congr rfl fun s _ => ?_
      split_ifs with h
      · refine prod_congr rfl fun i _ => ?_
        by_cases hi : i = π x
        · subst hi; simp [q', h]
        · simp [q', hi]
      · symm
        exact prod_eq_zero (mem_univ (π x)) (by simp [q', h])
    have val : ∑ s : W → V, ∏ i, q' i (s i) = price x / weight π price (π x) := by
      rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ (π x))]
      have h1 : ∑ y, q' (π x) y = price x / weight π price (π x) := by
        simp [q', q]
      have h2 : ∏ i ∈ univ.erase (π x), ∑ y, q' i y = 1 := by
        refine prod_eq_one fun i hi => ?_
        have hi := (mem_erase.1 hi).1
        simp only [q', ite_eq_right hi]
        exact one i
      rw [h1, h2, mul_one]
    rw [e, val, div_mul_cancel₀ _ (hw _).ne']

/-! ### Dominated representatives -/

omit [DecidableEq W] [DecidableEq C] [Fintype W] in
/-- Normalizing a colouring to the colours of the representatives: if the representative
of each fibre dominates the fibre, the other vertices can be recoloured once each. -/
theorem Fibered.normalize [AddCommMonoid M] (_F : Fibered G Q π) (price : V → M) (r : W → V)
    (hr : ∀ i, π (r i) = i) (dom : ∀ x y, G.Adj x y → G.Adj (r (π x)) y) {σ : V → C}
    (hσ : Proper G σ) :
    Path G price σ (σ ∘ r ∘ π) (∑ x ∈ univ.filter fun x => x ≠ r (π x), price x) := by
  have main : ∀ t : Finset V, (∀ x ∈ t, x ≠ r (π x)) →
      Path G price σ (fun x => if x ∈ t then σ (r (π x)) else σ x) (∑ x ∈ t, price x) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro _
      simpa using Path.refl (price := price) σ hσ
    | insert v t hv ih =>
      intro ht
      have ht' : ∀ x ∈ t, x ≠ r (π x) := fun x hx => ht x (mem_insert_of_mem hx)
      have prev := ih ht'
      have e : (fun x => if x ∈ insert v t then σ (r (π x)) else σ x) =
          update (fun x => if x ∈ t then σ (r (π x)) else σ x) v (σ (r (π v))) := by
        funext x
        by_cases h : x = v
        · subst h; simp
        · simp [h]
      rw [e, sum_insert hv, add_comm]
      refine prev.step v _ ?_
      rw [← e]
      have rep_fixed : ∀ i, r i ∉ insert v t := fun i hi =>
        ht _ hi (by rw [hr])
      have key : ∀ x y, G.Adj x y → x ∈ insert v t → y ∉ insert v t → σ (r (π x)) ≠ σ y :=
        fun x y hxy _ _ => hσ _ _ (dom x y hxy)
      intro x y hxy
      by_cases hx : x ∈ insert v t <;> by_cases hy : y ∈ insert v t
      · simp only [ite_eq_left hx, ite_eq_left hy]
        exact hσ _ _ (dom y _ (dom x y hxy).symm).symm
      · simp only [ite_eq_left hx, ite_eq_right hy]
        exact key x y hxy hx hy
      · simp only [ite_eq_right hx, ite_eq_left hy]
        exact (key y x hxy.symm hy hx).symm
      · simp only [ite_eq_right hx, ite_eq_right hy]
        exact hσ x y hxy
  have e : (fun x => if x ∈ univ.filter (fun x => x ≠ r (π x)) then σ (r (π x)) else σ x) =
      σ ∘ r ∘ π := by
    funext x
    by_cases h : x = r (π x)
    · simp only [mem_filter, mem_univ, true_and, not_not.2 h, ite_false, comp_apply]
      exact congrArg σ h
    · simp [h]
  rw [← e]
  exact main _ fun x hx => (mem_filter.1 hx).2

omit [DecidableEq C] [Fintype W] in
/-- With dominated representatives, a path of the template between the colours of the
representatives gives a path of `G`, at the extra cost of two normalization passes. -/
theorem Fibered.dominated_path [AddCommMonoid M] (F : Fibered G Q π) (price : V → M) (r : W → V)
    (hr : ∀ i, π (r i) = i) (dom : ∀ x y, G.Adj x y → G.Adj (r (π x)) y) {σ τ : V → C}
    (hσ : Proper G σ) (hτ : Proper G τ) {d : M}
    (h : Path Q (weight π price) (σ ∘ r) (τ ∘ r) d) :
    Path G price σ τ ((∑ x ∈ univ.filter fun x => x ≠ r (π x), price x) + d +
      ∑ x ∈ univ.filter fun x => x ≠ r (π x), price x) :=
  ((F.normalize price r hr dom hσ).trans (F.lift h)).trans
    (F.normalize price r hr dom hτ).symm

omit [DecidableEq V] [DecidableEq W] [DecidableEq C] [Fintype V] [Fintype W] in
/-- The colours of dominated representatives form a proper colouring of the quotient. -/
theorem proper_representatives (r : W → V)
    (dom : ∀ x y, G.Adj x y → G.Adj (r (π x)) y)
    (hQ : ∀ i j, Q.Adj i j → ∃ x y, π x = i ∧ π y = j ∧ G.Adj x y) {σ : V → C}
    (hσ : Proper G σ) : Proper Q (σ ∘ r) := by
  intro i j hij
  obtain ⟨x, y, rfl, rfl, hxy⟩ := hQ i j hij
  exact hσ _ _ (dom y _ (dom x y hxy).symm).symm

omit [DecidableEq C] in
/-- A path which counts how often each vertex is recoloured can be priced afterwards. -/
theorem Path.price_counts {α β : V → C} {k : V → ℕ} {H : SimpleGraph V}
    (h : Path H (fun i => Pi.single i 1) α β k) (w : V → ℕ) : Path H w α β (∑ i, k i * w i) := by
  induction h with
  | refl σ h => simpa using Path.refl (price := w) σ h
  | step h x a hp ih =>
    rename_i τ d
    have e : ∑ i, (d + Pi.single x 1 : V → ℕ) i * w i = (∑ i, d i * w i) + w x := by
      simp [add_mul, sum_add_distrib, Pi.single_apply]
    rw [e]
    exact ih.step x a hp

omit [DecidableEq C] in
/-- Each representative dominates its fibre, and every template edge is realized in `G`.
Assume any two proper template colourings can be joined with at most `L` moves per vertex.
The published bound for chordal and chordal bipartite templates with enough colours remains
a hypothesis here. -/
theorem Fibered.dominated_bound (F : Fibered G Q π) (r : W → V)
    (hr : ∀ i, π (r i) = i) (dom : ∀ x y, G.Adj x y → G.Adj (r (π x)) y)
    (hQ : ∀ i j, Q.Adj i j → ∃ x y, π x = i ∧ π y = j ∧ G.Adj x y) (L : ℕ)
    (template : ∀ α β : W → C, Proper Q α → Proper Q β →
      ∃ k : W → ℕ, (∀ i, k i ≤ L) ∧ Path Q (fun i => Pi.single i 1) α β k)
    {σ τ : V → C} (hσ : Proper G σ) (hτ : Proper G τ) :
    ∃ d ≤ Fintype.card V * L + 2 * (Fintype.card V - Fintype.card W),
      Path G (fun _ => 1) σ τ d := by
  obtain ⟨k, hk, h⟩ := template _ _ (proper_representatives r dom hQ hσ)
    (proper_representatives r dom hQ hτ)
  have h' := h.price_counts (weight π fun _ => 1)
  refine ⟨_, ?_, F.dominated_path (fun _ => 1) r hr dom hσ hτ h'⟩
  have total : ∑ i, weight π (fun _ => 1) i = Fintype.card V := by
    simp only [weight, fibre]
    rw [sum_fiberwise univ π fun _ => 1]
    simp
  have cost : ∑ i, k i * weight π (fun _ => 1) i ≤ Fintype.card V * L := by
    calc ∑ i, k i * weight π (fun _ => 1) i
        ≤ ∑ i, L * weight π (fun _ => 1) i := sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hk i)
      _ = Fintype.card V * L := by rw [← mul_sum, total, mul_comm]
  have others : (∑ x ∈ univ.filter fun x => x ≠ r (π x), 1) = Fintype.card V - Fintype.card W := by
    have reps : (univ.filter fun x => x = r (π x)) = univ.image r := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h => ⟨π x, h.symm⟩, fun ⟨i, hi⟩ => by rw [← hi, hr]⟩
    have inj : Injective r := fun i j h => by rw [← hr i, ← hr j, h]
    have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => x = r (π x))
    rw [reps, card_image_of_injective _ inj, card_univ, card_univ] at this
    rw [← card_eq_sum_ones]
    exact (Nat.sub_eq_of_eq_add' this.symm).symm
  rw [others]
  omega

/-! ### Iterated identification of dominated blocks -/

/-- Two blocks of the labelling `b` are joined by an edge of `G`. -/
def BlockAdj (G : SimpleGraph V) (b : V → V) (u v : V) : Prop :=
  ∃ x y, b x = u ∧ b y = v ∧ G.Adj x y

/-- `Merges G price b A`: starting from singletons, blocks have been merged, each time into a
nonadjacent block whose neighbourhood contains that of the losing block. `b` labels the
current blocks and `A` adds up the prices of the losing blocks. -/
inductive Merges [AddCommMonoid M] (G : SimpleGraph V) (price : V → M) : (V → V) → M → Prop
  | base : Merges G price id 0
  | step {b : V → V} {A : M} (h : Merges G price b A) (u v : V) (hu : ∃ x, b x = u)
      (hv : ∃ x, b x = v) (huv : u ≠ v) (nonadj : ¬ BlockAdj G b u v)
      (dom : ∀ z, BlockAdj G b u z → BlockAdj G b v z) :
      Merges G price (fun x => if b x = u then v else b x) (A + ∑ x ∈ fibre b u, price x)

variable [AddCommMonoid M] {price : V → M} {b : V → V} {A : M}

/-- The blocks stay independent. -/
theorem Merges.independent (h : Merges G price b A) : ∀ x y, G.Adj x y → b x ≠ b y := by
  induction h with
  | base => exact fun x y hxy => hxy.ne
  | step h u v hu hv huv nonadj dom ih =>
    rename_i b A
    intro x y hxy e
    by_cases hx : b x = u <;> by_cases hy : b y = u
    · exact ih x y hxy (hx.trans hy.symm)
    · simp only [ite_eq_left hx, ite_eq_right hy] at e
      exact nonadj ⟨x, y, hx, e.symm, hxy⟩
    · simp only [ite_eq_right hx, ite_eq_left hy] at e
      exact nonadj ⟨y, x, hy, e, hxy.symm⟩
    · simp only [ite_eq_right hx, ite_eq_right hy] at e
      exact ih x y hxy e

omit [DecidableEq C] in
/-- Every proper colouring can be made constant on the blocks at cost `A`. -/
theorem Merges.normalize (h : Merges G price b A) {σ : V → C} (hσ : Proper G σ) :
    ∃ γ : V → C, Path G price σ (γ ∘ b) A := by
  induction h with
  | base => exact ⟨σ, .refl σ hσ⟩
  | step h u v hu hv huv nonadj dom ih =>
    rename_i b A
    obtain ⟨γ, path⟩ := ih
    refine ⟨γ, path.trans ?_⟩
    have e : (γ ∘ fun x => if b x = u then v else b x) =
        fun x => if x ∈ fibre b u then γ v else (γ ∘ b) x := by
      funext x
      by_cases hx : b x = u <;> simp [hx, mem_fibre]
    rw [e]
    refine recolor_set path.proper_right (γ v) (fibre b u) (fun x hx y hy hxy => ?_)
      (fun x hx y hxy hy => ?_)
    · rw [mem_fibre] at hx hy
      exact h.independent x y hxy (hx.trans hy.symm)
    · rw [mem_fibre] at hx
      obtain ⟨x', y', hx', hy', hxy'⟩ := dom (b y) ⟨x, y, hx, rfl, hxy⟩
      have := path.proper_right x' y' hxy'
      simp only [comp_apply, hx', hy'] at this
      exact this.symm

/-- The quotient graph on the final blocks. -/
def blockGraph (G : SimpleGraph V) (b : V → V) (h : ∀ x y, G.Adj x y → b x ≠ b y) :
    SimpleGraph (Set.range b) where
  Adj u v := BlockAdj G b u v
  symm := ⟨fun _ _ ⟨x, y, hx, hy, hxy⟩ => ⟨y, x, hy, hx, hxy.symm⟩⟩
  loopless := ⟨fun _ ⟨x, y, hx, hy, hxy⟩ => h x y hxy (hx.trans hy.symm)⟩

omit [DecidableEq C] in
/-- Normalize the two endpoints once. The quotient path between them may have any cost. -/
private theorem Merges.endpoints (h : Merges G price b A) [DecidablePred (· ∈ Set.range b)]
    {σ τ : V → C} (hσ : Proper G σ) (hτ : Proper G τ) :
    ∃ α β : Set.range b → C, Proper (blockGraph G b h.independent) α ∧
      Proper (blockGraph G b h.independent) β ∧
      ∀ e : M, Path (blockGraph G b h.independent) (weight (Set.rangeFactorization b) price) α β e →
        Path G price σ τ (A + e + A) := by
  have F : Fibered G (blockGraph G b h.independent) (Set.rangeFactorization b) :=
    ⟨fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩, fun x y hxy => ⟨x, y, rfl, rfl, hxy⟩⟩
  obtain ⟨γ, pσ⟩ := h.normalize hσ
  obtain ⟨δ, pτ⟩ := h.normalize hτ
  have proper : ∀ ε : V → C, Proper G (ε ∘ b) →
      Proper (blockGraph G b h.independent) (ε ∘ Subtype.val) := by
    rintro ε hε u v ⟨x, y, hx, hy, hxy⟩
    have := hε x y hxy
    simpa only [comp_apply, hx, hy] using this
  refine ⟨γ ∘ Subtype.val, δ ∘ Subtype.val, proper γ pσ.proper_right,
    proper δ pτ.proper_right, ?_⟩
  intro e path
  exact (pσ.trans (F.lift path)).trans pτ.symm

omit [DecidableEq C] in
/-- If every pair of proper quotient colourings admits a path of exact cost `d`, every pair
of proper colourings of `G` admits a path of exact cost `A + d + A`. -/
theorem Merges.bound (h : Merges G price b A) [DecidablePred (· ∈ Set.range b)] {d : M}
    (quotient : ∀ α β : Set.range b → C, Proper (blockGraph G b h.independent) α →
      Proper (blockGraph G b h.independent) β →
      Path (blockGraph G b h.independent) (weight (Set.rangeFactorization b) price) α β d)
    {σ τ : V → C} (hσ : Proper G σ) (hτ : Proper G τ) : Path G price σ τ (A + d + A) := by
  obtain ⟨α, β, hα, hβ, lift⟩ := h.endpoints hσ hτ
  exact lift d (quotient α β hα hβ)

omit [DecidableEq C] in
/-- A quotient path of cost at most `d` for every pair suffices for the diameter bound.
Its actual cost can depend on the two normalized colourings. -/
theorem Merges.bound_le [Preorder M] [IsOrderedAddMonoid M] (h : Merges G price b A)
    [DecidablePred (· ∈ Set.range b)] {d : M}
    (quotient : ∀ α β : Set.range b → C, Proper (blockGraph G b h.independent) α →
      Proper (blockGraph G b h.independent) β →
      ∃ e ≤ d, Path (blockGraph G b h.independent) (weight (Set.rangeFactorization b) price) α β e)
    {σ τ : V → C} (hσ : Proper G σ) (hτ : Proper G τ) :
    ∃ f ≤ A + d + A, Path G price σ τ f := by
  obtain ⟨α, β, hα, hβ, lift⟩ := h.endpoints hσ hτ
  obtain ⟨e, he, path⟩ := quotient α β hα hβ
  exact ⟨A + e + A, add_le_add (add_le_add le_rfl he) le_rfl, lift e path⟩

/-- For unit prices the total cost of merging is at most `k (k + 1) / 2`, where `k` is the
number of vertices lost in passing to blocks. -/
theorem Merges.unit_cost {b : V → V} {A : ℕ} (h : Merges G (fun _ => 1) b A) :
    2 * A ≤ (Fintype.card V - (univ.image b).card) *
      (Fintype.card V - (univ.image b).card + 1) := by
  induction h with
  | base => simp
  | step h u v hu hv huv nonadj dom ih =>
    rename_i b A
    have img : univ.image (fun x => if b x = u then v else b x) = (univ.image b).erase u := by
      ext z
      simp only [mem_image, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨x, rfl⟩
        split_ifs with hx
        · exact ⟨huv.symm, hv⟩
        · exact ⟨hx, x, rfl⟩
      · rintro ⟨hz, x, rfl⟩
        exact ⟨x, ite_eq_right hz⟩
    have mu : u ∈ univ.image b := by simpa using hu
    have split : (fibre b u).card + ∑ z ∈ (univ.image b).erase u, (fibre b z).card
        = Fintype.card V := by
      rw [add_sum_erase _ (fun z => (fibre b z).card) mu, ← card_univ]
      exact (card_eq_sum_card_image b univ).symm
    have others : ((univ.image b).erase u).card ≤ ∑ z ∈ (univ.image b).erase u, (fibre b z).card := by
      rw [card_eq_sum_ones]
      refine sum_le_sum fun z hz => card_pos.2 ?_
      obtain ⟨x, _, hx⟩ := mem_image.1 (mem_erase.1 hz).2
      exact ⟨x, mem_fibre.2 hx⟩
    have e1 := card_erase_add_one mu
    have e2 : (univ.image b).card ≤ Fintype.card V := card_image_le
    rw [img, ← card_eq_sum_ones]
    have k1 : Fintype.card V - ((univ.image b).erase u).card
        = Fintype.card V - (univ.image b).card + 1 := by omega
    have k2 : (fibre b u).card ≤ Fintype.card V - (univ.image b).card + 1 := by omega
    rw [k1]
    nlinarith

end RecoloringFibers

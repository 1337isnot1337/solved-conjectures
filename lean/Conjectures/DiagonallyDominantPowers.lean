import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

/-!
# Powers of diagonally dominant nonnegative matrices

Let `A` be an entrywise nonnegative matrix of order `n ≥ 2` which a positive diagonal similarity
makes row diagonally dominant. `dominant_power_resolvent_nonneg` proves that for every `u > 0`
every entry of `A ^ (2 * n - 3) * (A + u • 1)⁻¹` is nonnegative.

The entry is expanded over walks. A walk is split into a simple path up to its greatest vertex,
a simple path after it, and closed walks hung on the vertices of these paths. For each fixed reduced walk with
exactly `2 n - 3` arrows, the total contribution is its nonnegative weight times a product
of positive closed-walk factors. All other long walks
are dominated by the positive terms of the short walks.
-/

namespace DiagonallyDominantPowers

open Finset

noncomputable section

variable {V : Type*}

/-! ## Weights of walks -/

/-- The product of `f` over the consecutive pairs of a vertex list. -/
def wp (f : V → V → ℝ) : List V → ℝ
  | [] => 1
  | [_] => 1
  | a :: b :: l => f a b * wp f (b :: l)

@[simp] lemma wp_nil (f : V → V → ℝ) : wp f [] = 1 := rfl

@[simp] lemma wp_single (f : V → V → ℝ) (a : V) : wp f [a] = 1 := rfl

@[simp] lemma wp_cons (f : V → V → ℝ) (a b : V) (l : List V) :
    wp f (a :: b :: l) = f a b * wp f (b :: l) := rfl

lemma wp_nonneg {f : V → V → ℝ} (hf : ∀ a b, 0 ≤ f a b) : ∀ l, 0 ≤ wp f l
  | [] => zero_le_one
  | [_] => zero_le_one
  | a :: b :: l => mul_nonneg (hf a b) (wp_nonneg hf (b :: l))

lemma wp_neg (f : V → V → ℝ) (a : V) : ∀ l : List V,
    wp (fun x y => -f x y) (a :: l) = (-1) ^ l.length * wp f (a :: l) := by
  intro l
  induction l generalizing a with
  | nil => simp
  | cons b l ih => rw [wp_cons, wp_cons, ih b, List.length_cons, pow_succ]; ring

/-- A walk through a vertex factors there. -/
lemma wp_append (f : V → V → ℝ) (u : V) (r : List V) : ∀ l : List V,
    wp f (l ++ u :: r) = wp f (l ++ [u]) * wp f (u :: r) := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.cons_append] at ih ⊢
      rw [wp_cons, wp_cons, ih, mul_assoc]

/-! ## Substochastic bounds -/

section Sub

variable [Fintype V] [DecidableEq V] {P : V → V → ℝ}

/-- A prefix-free family of walks from a vertex has total weight at most one. -/
lemma sum_prefix_free (hP : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b, P a b ≤ 1) :
    ∀ (N : ℕ) (a : V) (E : Finset (List V)), (∀ s ∈ E, s.length ≤ N) →
      (∀ s ∈ E, ∀ t, s ++ t ∈ E → t = []) → ∑ s ∈ E, wp P (a :: s) ≤ 1 := by
  intro N
  induction N with
  | zero =>
    intro a E hN _
    have : E ⊆ {[]} := fun s hs => by
      simpa using List.length_eq_zero_iff.mp (Nat.le_zero.mp (hN s hs))
    exact (sum_le_sum_of_subset_of_nonneg this fun _ _ _ => wp_nonneg hP _).trans (by simp)
  | succ N ih =>
    intro a E hN hfree
    by_cases hnil : [] ∈ E
    · have : E = {[]} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hnil, fun s hs => ?_⟩
        exact hfree [] hnil s (by simpa using hs)
      simp [this]
    set T : V → Finset (List V) := fun b => (E.filter fun s => s.head? = some b).image List.tail
      with hT
    have hmemT : ∀ b t, t ∈ T b ↔ b :: t ∈ E := by
      intro b t
      simp only [hT, mem_image, mem_filter]
      constructor
      · rintro ⟨s, ⟨hs, hh⟩, rfl⟩
        cases s with
        | nil => simp at hh
        | cons c s =>
          obtain rfl : c = b := by simpa using hh
          exact hs
      · exact fun h => ⟨b :: t, ⟨h, rfl⟩, rfl⟩
    have hsum : ∑ s ∈ E, wp P (a :: s) = ∑ b, P a b * ∑ t ∈ T b, wp P (b :: t) := by
      have hsplit : E = univ.biUnion fun b => (T b).image (List.cons b) := by
        ext s
        simp only [mem_biUnion, mem_univ, true_and, mem_image]
        constructor
        · intro hs
          cases s with
          | nil => exact absurd hs hnil
          | cons b s => exact ⟨b, s, (hmemT b s).mpr hs, rfl⟩
        · rintro ⟨b, t, ht, rfl⟩
          exact (hmemT b t).mp ht
      conv_lhs => rw [hsplit]
      rw [sum_biUnion]
      · refine sum_congr rfl fun b _ => ?_
        rw [sum_image (fun x _ y _ h => (List.cons.inj h).2), mul_sum]
        rfl
      · intro b _ c _ hbc
        refine disjoint_left.mpr fun s h1 h2 => hbc ?_
        obtain ⟨t, -, rfl⟩ := mem_image.mp h1
        obtain ⟨t', -, h⟩ := mem_image.mp h2
        exact (List.cons.inj h).1.symm
    rw [hsum]
    refine (sum_le_sum fun b _ => ?_).trans (hrow a)
    refine mul_le_of_le_one_right (hP a b) (ih b (T b) (fun t ht => ?_) fun s hs t ht => ?_)
    · have := hN _ ((hmemT b t).mp ht)
      simpa using this
    · exact hfree _ ((hmemT b s).mp hs) t (by simpa using (hmemT b _).mp ht)

/-- The walks with a given number of arrows have total weight at most one. -/
lemma sum_length (hP : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b, P a b ≤ 1) (a : V) (k : ℕ)
    (E : Finset (List V)) (hE : ∀ s ∈ E, s.length = k) : ∑ s ∈ E, wp P (a :: s) ≤ 1 := by
  refine sum_prefix_free hP hrow k a E (fun s hs => (hE s hs).le) fun s hs t ht => ?_
  have h1 := hE s hs
  have h2 := hE _ ht
  rw [List.length_append] at h2
  exact List.length_eq_zero_iff.mp (by lia)

lemma summable_length (hP : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b, P a b ≤ 1) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) (a : V) :
    Summable fun s : List V => ρ ^ s.length * wp P (a :: s) := by
  refine summable_of_sum_le (c := ∑' k, ρ ^ k)
    (fun s => mul_nonneg (pow_nonneg h0 _) (wp_nonneg hP _)) fun E => ?_
  rw [← sum_fiberwise_of_maps_to (g := List.length) (t := E.image List.length)
    (fun s hs => mem_image_of_mem _ hs)]
  refine le_trans (sum_le_sum fun k _ => ?_)
    ((summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun _ _ => pow_nonneg h0 _)
  have : ∑ s ∈ E.filter (fun s => s.length = k), ρ ^ s.length * wp P (a :: s) =
      ρ ^ k * ∑ s ∈ E.filter (fun s => s.length = k), wp P (a :: s) := by
    rw [mul_sum]
    exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]
  rw [this]
  exact mul_le_of_le_one_right (pow_nonneg h0 _)
    (sum_length hP hrow a k _ fun s hs => (mem_filter.mp hs).2)

end Sub

/-! ## The coefficients of short walks -/

/-- The complete homogeneous polynomial of degree `r`. -/
def hom : List ℝ → ℕ → ℝ
  | [], r => if r = 0 then 1 else 0
  | x :: l, r => ∑ s ∈ range (r + 1), x ^ s * hom l (r - s)

/-- The product of `1 + x`. -/
def shift (l : List ℝ) : ℝ := (l.map fun x => 1 + x).prod

/-- The coefficient of a walk with fewer than `m` arrows, where `r` counts the missing ones. -/
def beta (l : List ℝ) (r : ℕ) : ℝ :=
  shift l * ∑ s ∈ range r, (-1) ^ (r - 1 - s) * hom l s + (-1) ^ r

lemma beta_zero (l : List ℝ) : beta l 0 = 1 := by simp [beta]

lemma beta_succ (l : List ℝ) (r : ℕ) : beta l (r + 1) = shift l * hom l r - beta l r := by
  have : ∑ s ∈ range r, (-1 : ℝ) ^ (r - s) * hom l s =
      -∑ s ∈ range r, (-1) ^ (r - 1 - s) * hom l s := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    have : r - s = r - 1 - s + 1 := by
      have := mem_range.mp hs
      lia
    rw [this, pow_succ]
    ring
  simp only [beta, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, this]
  ring

lemma hasSum_prod_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hg : HasSum g b) (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ y, 0 ≤ g y) :
    HasSum (fun p : α × β => f p.1 * g p.2) (a * b) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable f0 g0)

lemma hasSum_choose_pow (x : ℝ) (h0 : 0 ≤ x) (s : ℕ) :
    HasSum (fun a => (a.choose s : ℝ) * (x / (1 + x)) ^ a) (x ^ s * (1 + x)) := by
  set y := x / (1 + x) with hy
  have hx : (0 : ℝ) < 1 + x := by linarith
  have hy0 : 0 ≤ y := div_nonneg h0 hx.le
  have hy1 : y < 1 := (div_lt_one hx).mpr (by linarith)
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one s
    (show ‖y‖ < 1 by rwa [Real.norm_of_nonneg hy0])).mul_left (y ^ s)
  have hval : y ^ s * (1 / (1 - y) ^ (s + 1)) = x ^ s * (1 + x) := by
    have h1 : 1 - y = (1 + x)⁻¹ := by
      rw [hy]; field_simp; ring
    rw [h1, hy, div_pow, inv_pow, one_div, inv_inv, pow_succ]
    field_simp
  rw [hval] at h
  refine (hasSum_nat_add_iff' s).mp ?_
  have hz : ∑ i ∈ range s, (i.choose s : ℝ) * y ^ i = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]; simp
  rw [hz, sub_zero]
  refine h.congr_fun fun a => ?_
  rw [pow_add]
  ring

/-- The product of the powers of `x / (1 + x)`. -/
def mono {n : ℕ} (x : Fin n → ℝ) (α : Fin n → ℕ) : ℝ := ∏ i, (x i / (1 + x i)) ^ α i

lemma mono_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (α : Fin n → ℕ) : 0 ≤ mono x α :=
  prod_nonneg fun i _ => pow_nonneg (div_nonneg (hx i) (by have := hx i; linarith)) _

lemma hasSum_mono : ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, 0 ≤ x i) → ∀ r,
    HasSum (fun α : Fin n → ℕ => ((∑ i, α i).choose r : ℝ) * mono x α)
      (shift (List.ofFn x) * hom (List.ofFn x) r) := by
  intro n
  induction n with
  | zero =>
    intro x _ r
    have h := hasSum_unique fun α : Fin 0 → ℕ => ((∑ i, α i).choose r : ℝ) * mono x α
    have : ((∑ i, (default : Fin 0 → ℕ) i).choose r : ℝ) * mono x default =
        shift (List.ofFn x) * hom (List.ofFn x) r := by
      cases r <;> simp [mono, shift, hom]
    rw [← this]
    exact h
  | succ n ih =>
    intro x hx r
    set x' : Fin n → ℝ := fun i => x i.succ with hx'
    have hx'0 : ∀ i, 0 ≤ x' i := fun i => hx _
    have hy : ∀ i, 0 ≤ x i / (1 + x i) := fun i =>
      div_nonneg (hx i) (by have := hx i; linarith)
    have term : ∀ s ∈ range (r + 1), HasSum (fun p : ℕ × (Fin n → ℕ) =>
        ((p.1.choose s : ℝ) * (x 0 / (1 + x 0)) ^ p.1) *
          (((∑ i, p.2 i).choose (r - s) : ℝ) * mono x' p.2))
        ((x 0 ^ s * (1 + x 0)) *
          (shift (List.ofFn x') * hom (List.ofFn x') (r - s))) := by
      intro s _
      have h1 := hasSum_choose_pow (x 0) (hx 0) s
      have h2 := ih x' hx'0 (r - s)
      have p1 : ∀ a : ℕ, 0 ≤ (a.choose s : ℝ) * (x 0 / (1 + x 0)) ^ a := fun a =>
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hy 0) _)
      have p2 : ∀ α : Fin n → ℕ, 0 ≤ ((∑ i, α i).choose (r - s) : ℝ) * mono x' α := fun α =>
        mul_nonneg (Nat.cast_nonneg _) (mono_nonneg hx'0 _)
      have h := hasSum_prod_mul h1 h2 p1 p2
      exact h
    have key := hasSum_sum term
    have hval : (∑ s ∈ range (r + 1), (x 0 ^ s * (1 + x 0)) *
        (shift (List.ofFn x') * hom (List.ofFn x') (r - s))) =
        shift (List.ofFn x) * hom (List.ofFn x) r := by
      rw [List.ofFn_succ]
      simp only [shift, List.map_cons, List.prod_cons, hom, mul_sum]
      exact sum_congr rfl fun s _ => by ring
    rw [hval] at key
    refine (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).hasSum_iff.mp (key.congr_fun fun p => ?_)
    have h1 : (∑ i, (Fin.cons p.1 p.2 : Fin (n + 1) → ℕ) i) = p.1 + ∑ i, p.2 i := by
      simp [Fin.sum_univ_succ]
    have h2 : mono x (Fin.cons p.1 p.2) = (x 0 / (1 + x 0)) ^ p.1 * mono x' p.2 := by
      simp [mono, Fin.prod_univ_succ, hx']
    change ((∑ i, (Fin.cons p.1 p.2 : Fin (n + 1) → ℕ) i).choose r : ℝ) *
      mono x (Fin.cons p.1 p.2) = _
    rw [h1, h2, Nat.add_choose_eq, Nat.cast_sum,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
    exact sum_congr rfl fun s _ => by push_cast; ring

/-- The number of compositions counted by the coefficient of a walk. -/
def count (t r : ℕ) : ℕ :=
  if r = 0 then (if t = 0 then 1 else 0) else (if t = 0 then 0 else (t - 1).choose (r - 1))

lemma count_add (t r : ℕ) : count t r + count t (r + 1) = t.choose r := by
  unfold count
  rcases t with - | t <;> rcases r with - | r <;> simp [Nat.choose_succ_succ]

lemma hasSum_count {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (r : ℕ) :
    HasSum (fun α : Fin n → ℕ => (count (∑ i, α i) r : ℝ) * mono x α) (beta (List.ofFn x) r) := by
  induction r with
  | zero =>
    rw [beta_zero]
    have h := hasSum_single (f := fun α : Fin n → ℕ => (count (∑ i, α i) 0 : ℝ) * mono x α)
      (0 : Fin n → ℕ) fun α hα => by
        have : ∑ i, α i ≠ 0 := fun h => hα (funext fun i =>
          (sum_eq_zero_iff.mp h) i (mem_univ i))
        simp [count, this]
    simpa [count, mono] using h
  | succ r ih =>
    rw [beta_succ]
    refine ((hasSum_mono n x hx r).sub ih).congr_fun fun α => ?_
    rw [← count_add (∑ i, α i) r]
    push_cast
    ring

/-- The coefficient of a short walk dominates every family of large enough exponents. -/
lemma sum_mono_le_beta {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (r : ℕ) (hr : 1 ≤ r)
    (F : Finset (Fin n → ℕ)) (hF : ∀ α ∈ F, r ≤ ∑ i, α i) :
    ∑ α ∈ F, mono x α ≤ beta (List.ofFn x) r := by
  have h := hasSum_count x hx r
  refine le_trans (sum_le_sum fun α hα => ?_)
    (sum_le_hasSum F (fun α _ => mul_nonneg (Nat.cast_nonneg _) (mono_nonneg hx _)) h)
  have h1 := hF α hα
  have : 1 ≤ count (∑ i, α i) r := by
    unfold count
    rw [ite_eq_right (by lia), ite_eq_right (by lia)]
    exact Nat.choose_pos (by lia)
  exact le_mul_of_one_le_left (mono_nonneg hx _) (by exact_mod_cast this)


/-! ## Splitting a walk -/

/-- The walk through the blocks: each vertex of a path followed by the walk hung on it. -/
def full (B : List (V × List V)) : List V := B.flatMap fun p => p.1 :: p.2

@[simp] lemma full_nil : full ([] : List (V × List V)) = [] := rfl

@[simp] lemma full_cons (p : V × List V) (B : List (V × List V)) :
    full (p :: B) = p.1 :: (p.2 ++ full B) := by simp [full]

@[simp] lemma full_append (B C : List (V × List V)) : full (B ++ C) = full B ++ full C := by
  simp [full]

lemma mem_full {B : List (V × List V)} {x : V} :
    x ∈ full B ↔ ∃ p ∈ B, x = p.1 ∨ x ∈ p.2 := by
  simp [full]

lemma length_full (B : List (V × List V)) :
    (full B).length = B.length + (B.map fun p => p.2.length).sum := by
  induction B with
  | nil => simp
  | cons p B ih => simp [ih]; lia

/-- `s` is a closed walk at `y`, listed without its first vertex. -/
def Closed (y : V) (s : List V) : Prop := (y :: s).getLast? = some y

lemma closed_nil (y : V) : Closed y [] := rfl

lemma closed_iff {y : V} {s : List V} : Closed y s ↔ s = [] ∨ s.getLast? = some y := by
  rcases s with - | ⟨a, s⟩
  · simp [Closed]
  · simp [Closed, List.getLast?_cons_cons]

lemma Closed.split {y : V} {s : List V} (h : Closed y s) : ∃ l, y :: s = l ++ [y] :=
  List.getLast?_eq_some_iff.mp h

lemma Closed.perm {y : V} {s : List V} (h : Closed y s) : (y :: s).dropLast.Perm s := by
  obtain ⟨l, hl⟩ := h.split
  rw [hl, List.dropLast_concat]
  refine (List.perm_cons y).mp ?_
  rw [hl]
  exact (List.perm_append_singleton y l).symm

/-- A closed walk which extends another with the same number of visits is equal to it. -/
lemma Closed.eq_nil_of_count [DecidableEq V] {y : V} {s r : List V} (h : Closed y (s ++ r))
    (hc : (s ++ r).count y = s.count y) : r = [] := by
  by_contra hr
  have : y ∈ r := by
    rcases closed_iff.mp h with h | h
    · exact absurd (List.append_eq_nil_iff.mp h).2 hr
    · rw [List.getLast?_append_of_ne_nil _ hr] at h
      exact List.mem_of_getLast? h
  have := List.count_pos_iff.mpr this
  rw [List.count_append] at hc
  lia

lemma getLast_full {B : List (V × List V)} (h : ∀ p ∈ B, Closed p.1 p.2) :
    (full B).getLast? = (B.map Prod.fst).getLast? := by
  induction B using List.reverseRecOn with
  | nil => rfl
  | append_singleton B p _ =>
    have := h p (by simp)
    rw [full_append, List.map_append]
    simp only [full_cons, full_nil, List.append_nil, List.map_cons, List.map_nil,
      List.getLast?_concat]
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact this

lemma head_full (B : List (V × List V)) : (full B).head? = (B.map Prod.fst).head? := by
  cases B <;> simp

/-- The weight of a walk factors over its blocks. -/
lemma wp_full (f : V → V → ℝ) : ∀ B : List (V × List V), (∀ p ∈ B, Closed p.1 p.2) →
    wp f (full B) = wp f (B.map Prod.fst) * (B.map fun p => wp f (p.1 :: p.2)).prod
  | [], _ => by simp
  | [p], _ => by simp
  | p :: r :: B, h => by
    have ih := wp_full f (r :: B) fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨l, hl⟩ := (h p (by simp)).split
    have h1 : full (p :: r :: B) = l ++ p.1 :: full (r :: B) := by
      rw [full_cons, ← List.cons_append, hl]
      simp
    have h2 : full (r :: B) = r.1 :: (r.2 ++ full B) := full_cons _ _
    rw [h1, wp_append, ← hl, h2, wp_cons, ← h2, ih]
    simp only [List.map_cons, wp_cons, List.prod_cons]
    ring

lemma split_first {a : V} : ∀ {l1 l2 r1 r2 : List V}, a ∉ l1 → a ∉ l2 →
    l1 ++ a :: r1 = l2 ++ a :: r2 → l1 = l2 ∧ r1 = r2
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], b :: l2, _, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h2
  | b :: l1, [], _, _, h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h1
  | b :: l1, c :: l2, _, _, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨ha, hb⟩ := split_first (fun h => h1 (List.mem_cons_of_mem _ h))
      (fun h => h2 (List.mem_cons_of_mem _ h)) h.2
    exact ⟨by rw [h.1, ha], hb⟩

lemma split_last {y : V} {s s' r r' : List V} (hs : Closed y s) (hs' : Closed y s')
    (hr : y ∉ r) (hr' : y ∉ r') (h : s ++ r = s' ++ r') : s = s' ∧ r = r' := by
  have aux : ∀ {s s' m r r' : List V}, Closed y s' → y ∉ r → s' = s ++ m → r = m ++ r' →
      m = [] := by
    intro s s' m r r' hs' hr h1 h2
    by_contra hm
    refine hr (h2 ▸ List.mem_append_left _ ?_)
    rcases closed_iff.mp hs' with h | h
    · rw [h1] at h
      exact absurd (List.append_eq_nil_iff.mp h).2 hm
    · rw [h1, List.getLast?_append_of_ne_nil _ hm] at h
      exact List.mem_of_getLast? h
  rcases List.append_eq_append_iff.mp h with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
  · have := aux hs' hr h1 h2
    subst this
    exact ⟨by simpa using h1.symm, by simpa using h2⟩
  · have := aux hs hr' h1 h2
    subst this
    exact ⟨by simpa using h1, by simpa using h2.symm⟩

lemma exists_split [DecidableEq V] (y : V) : ∀ t : List V, ∃ s r, t = s ++ r ∧ Closed y s ∧ y ∉ r
  | [] => ⟨[], [], rfl, closed_nil y, List.not_mem_nil⟩
  | a :: t => by
    obtain ⟨s, r, rfl, hs, hr⟩ := exists_split y t
    rcases s with - | ⟨b, s⟩
    · by_cases ha : a = y
      · exact ⟨[a], r, rfl, by simp [Closed, ha], hr⟩
      · refine ⟨[], a :: r, rfl, closed_nil y, ?_⟩
        simp [Ne.symm ha, hr]
    · refine ⟨a :: b :: s, r, rfl, ?_, hr⟩
      simpa [Closed, List.getLast?_cons_cons] using hs

/-- Peeling a walk from its start. -/
lemma exists_blocks_first [DecidableEq V] : ∀ L : List V, ∃ B : List (V × List V), full B = L ∧
    (∀ p ∈ B, Closed p.1 p.2) ∧ B.Pairwise fun p r => p.1 ∉ r.1 :: r.2
  | [] => ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | y :: t => by
    obtain ⟨s, r, h, hs, hr⟩ := exists_split y t
    have : r.length < (y :: t).length := by
      rw [h, List.length_cons, List.length_append]
      lia
    obtain ⟨B, hB, hc, hp⟩ := exists_blocks_first r
    refine ⟨(y, s) :: B, by simp [hB, h], ?_, List.pairwise_cons.mpr ⟨fun p hp' h' => ?_, hp⟩⟩
    · simpa using ⟨hs, fun a b hab => hc (a, b) hab⟩
    · refine hr (hB ▸ mem_full.mpr ⟨p, hp', ?_⟩)
      simpa using h'
  termination_by L => L.length

/-- Peeling a walk from its end. -/
lemma exists_blocks_last [DecidableEq V] (L : List V) : ∃ B : List (V × List V), full B = L ∧
    (∀ p ∈ B, Closed p.1 p.2) ∧ B.Pairwise fun p r => r.1 ∉ p.1 :: p.2 := by
  induction h : L.length using Nat.strong_induction_on generalizing L with
  | h n ih =>
    rcases eq_or_ne L [] with rfl | hL
    · exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
    set y := L.getLast hL with hy
    obtain ⟨r, s, hrs, hr⟩ := List.eq_append_cons_of_mem (List.getLast_mem hL)
    rw [← hy] at hrs hr
    have hs : Closed y s := by
      have h1 : L.getLast? = some y := List.getLast?_eq_some_getLast hL
      rw [hrs, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h1
      exact h1
    have : r.length < n := by
      rw [← h, hrs, List.length_append, List.length_cons]
      lia
    obtain ⟨B, hB, hc, hp⟩ := ih _ this r rfl
    refine ⟨B ++ [(y, s)], by simp [hB, hrs], ?_, ?_⟩
    · intro p hp'
      rcases List.mem_append.mp hp' with hp' | hp'
      · exact hc p hp'
      · rw [List.mem_singleton.mp hp']
        exact hs
    refine List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, fun p hp' q hq h' => ?_⟩
    rw [List.mem_singleton.mp hq] at h'
    refine hr (hB ▸ mem_full.mpr ⟨p, hp', ?_⟩)
    simpa using h'

lemma not_mem_full {B : List (V × List V)} {y : V} (h : ∀ p ∈ B, y ∉ p.1 :: p.2) :
    y ∉ full B := by
  intro hy
  obtain ⟨p, hp, h'⟩ := mem_full.mp hy
  exact h p hp (by simpa using h')

lemma blocks_first_unique : ∀ {B C : List (V × List V)}, (∀ p ∈ B, Closed p.1 p.2) →
    (∀ p ∈ C, Closed p.1 p.2) → (B.Pairwise fun p r => p.1 ∉ r.1 :: r.2) →
    (C.Pairwise fun p r => p.1 ∉ r.1 :: r.2) → full B = full C → B = C
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | p :: B, q :: C, hB, hC, pB, pC, h => by
    rw [full_cons, full_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [List.pairwise_cons] at pB pC
    have := split_last (y := p.1) (hB p (by simp)) (h1 ▸ hC q (by simp))
      (not_mem_full pB.1) (h1 ▸ not_mem_full pC.1) h2
    have ih := blocks_first_unique (fun a ha => hB a (List.mem_cons_of_mem _ ha))
      (fun a ha => hC a (List.mem_cons_of_mem _ ha)) pB.2 pC.2 this.2
    rw [ih, Prod.ext h1 this.1]

lemma blocks_last_unique {B C : List (V × List V)} (hB : ∀ p ∈ B, Closed p.1 p.2)
    (hC : ∀ p ∈ C, Closed p.1 p.2) (pB : B.Pairwise fun p r => r.1 ∉ p.1 :: p.2)
    (pC : C.Pairwise fun p r => r.1 ∉ p.1 :: p.2) (h : full B = full C) : B = C := by
  induction B using List.reverseRecOn generalizing C with
  | nil =>
    cases C with
    | nil => rfl
    | cons q C => simp at h
  | append_singleton B p ih =>
    rcases List.eq_nil_or_concat' C with rfl | ⟨C, q, rfl⟩
    · simp at h
    have h1 : p.1 = q.1 := by
      have a := getLast_full hB
      have b := getLast_full hC
      rw [h, b] at a
      simpa using a.symm
    rw [List.pairwise_append] at pB pC
    have e : full B ++ p.1 :: p.2 = full C ++ p.1 :: q.2 := by
      rw [h1]
      simpa [h1] using h
    have := split_first (a := p.1) (not_mem_full fun a ha => pB.2.2 a ha p (by simp))
      (not_mem_full fun a ha => h1 ▸ pC.2.2 a ha q (by simp)) e
    have ih' := ih (fun a ha => hB a (List.mem_append_left _ ha))
      (fun a ha => hC a (List.mem_append_left _ ha)) pB.1 pC.1 this.1
    rw [ih', Prod.ext h1 this.2]

/-- The splitting of a walk at its greatest vertex `v`: blocks `B` up to the first visit, a closed
walk `t` at `v` and blocks `C` after the last visit. -/
structure Split [LinearOrder V] (v : V) (B : List (V × List V)) (t : List V)
    (C : List (V × List V)) : Prop where
  lt1 : ∀ x ∈ full B, x < v
  lt2 : ∀ x ∈ full C, x < v
  le : ∀ x ∈ t, x ≤ v
  closed : Closed v t
  closed1 : ∀ p ∈ B, Closed p.1 p.2
  closed2 : ∀ p ∈ C, Closed p.1 p.2
  good1 : B.Pairwise fun p r => p.1 ∉ r.1 :: r.2
  good2 : C.Pairwise fun p r => r.1 ∉ p.1 :: p.2

lemma exists_Split [LinearOrder V] (W : List V) (hW : W ≠ []) :
    ∃ v B t C, Split v B t C ∧ W = full (B ++ (v, t) :: C) := by
  have hne : W.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil W hW
    exact ⟨a, List.mem_toFinset.mpr ha⟩
  set v := W.toFinset.max' hne with hv
  have hmax : ∀ x ∈ W, x ≤ v := fun x hx => le_max' _ _ (List.mem_toFinset.mpr hx)
  obtain ⟨L1, R, h1, h2⟩ := List.eq_append_cons_of_mem
    (List.mem_toFinset.mp (max'_mem _ hne))
  rw [← hv] at h1 h2
  obtain ⟨t, L2, h3, h4, h5⟩ := exists_split v R
  obtain ⟨B, hB, hBc, hBp⟩ := exists_blocks_first L1
  obtain ⟨C, hC, hCc, hCp⟩ := exists_blocks_last L2
  have hW' : W = full (B ++ (v, t) :: C) := by
    simp [hB, hC, h1, h3]
  refine ⟨v, B, t, C, ⟨?_, ?_, ?_, h4, hBc, hCc, hBp, hCp⟩, hW'⟩
  · intro x hx
    rw [hB] at hx
    exact lt_of_le_of_ne (hmax x (h1 ▸ List.mem_append_left _ hx)) fun h => h2 (h ▸ hx)
  · intro x hx
    rw [hC] at hx
    refine lt_of_le_of_ne (hmax x ?_) fun h => h5 (h ▸ hx)
    rw [h1, h3]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  · intro x hx
    refine hmax x ?_
    rw [h1, h3]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))

lemma Split.unique [LinearOrder V] {v v' : V} {B B' C C' : List (V × List V)} {t t' : List V}
    (h : Split v B t C) (h' : Split v' B' t' C')
    (e : full (B ++ (v, t) :: C) = full (B' ++ (v', t') :: C')) :
    v = v' ∧ B = B' ∧ t = t' ∧ C = C' := by
  have le : ∀ {v : V} {B C : List (V × List V)} {t : List V}, Split v B t C →
      ∀ x ∈ full (B ++ (v, t) :: C), x ≤ v := by
    intro v B C t h x hx
    simp only [full_append, full_cons, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx | hx
    exacts [(h.lt1 x hx).le, le_rfl, h.le x hx, (h.lt2 x hx).le]
  obtain rfl : v = v' := by
    refine le_antisymm (le h' v ?_) (le h v' ?_)
    · rw [← e]; simp
    · rw [e]; simp
  simp only [full_append, full_cons] at e
  have h1 := split_first (a := v) (fun hx => (h.lt1 v hx).false)
    (fun hx => (h'.lt1 v hx).false) e
  have h2 := split_last h.closed h'.closed (fun hx => (h.lt2 v hx).false)
    (fun hx => (h'.lt2 v hx).false) h1.2
  exact ⟨rfl, blocks_first_unique h.closed1 h'.closed1 h.good1 h'.good1 h1.1, h2.1,
    blocks_last_unique h.closed2 h'.closed2 h.good2 h'.good2 h2.2⟩

lemma Split.length_le [LinearOrder V] [Fintype V] {v : V} {B C : List (V × List V)} {t : List V}
    (h : Split v B t C) :
    B.length + 1 ≤ Fintype.card V ∧ C.length + 1 ≤ Fintype.card V := by
  have key : ∀ D : List (V × List V), (D.map Prod.fst).Nodup → (∀ x ∈ full D, x < v) →
      D.length + 1 ≤ Fintype.card V := by
    intro D hD hlt
    have hv : v ∉ D.map Prod.fst := by
      intro hv
      obtain ⟨p, hp, h'⟩ := List.mem_map.mp hv
      exact (hlt v (mem_full.mpr ⟨p, hp, Or.inl h'.symm⟩)).false
    have := (List.nodup_cons.mpr ⟨hv, hD⟩).length_le_card
    simpa using this
  refine ⟨key B ?_ h.lt1, key C ?_ h.lt2⟩
  · exact List.Pairwise.map _ (fun p r h e => h (by simp [e])) h.good1
  · exact List.Pairwise.map _ (fun p r h e => h (by simp [e])) h.good2

/-! ## Sums over walks -/

section Walks

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma tsum_list {f : List V → ℝ} (hf : Summable f) :
    ∑' s, f s = f [] + ∑ b, ∑' s, f (b :: s) := by
  let e : Unit ⊕ (V × List V) ≃ List V :=
    { toFun := Sum.elim (fun _ => []) fun p => p.1 :: p.2
      invFun := fun s => match s with
        | [] => Sum.inl ()
        | b :: s => Sum.inr (b, s)
      left_inv := fun x => by rcases x with ⟨⟩ | ⟨b, s⟩ <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  have h1 : Summable (f ∘ e) := e.summable_iff.mpr hf
  have h2 : Summable fun p : V × List V => f (p.1 :: p.2) :=
    h1.comp_injective Sum.inr_injective
  rw [← e.tsum_eq f, Summable.tsum_sum (f := fun x => f (e x))
    (h1.comp_injective Sum.inl_injective) h2]
  congr 1
  · simp [e]
  · change ∑' p : V × List V, f (p.1 :: p.2) = _
    rw [h2.tsum_prod' fun b => h2.comp_injective (Prod.mk_right_injective b), tsum_fintype]

variable {P : V → V → ℝ} {q : V → ℝ} {ρ : ℝ}

/-- The data of the walk weights: a substochastic matrix and factors below one. -/
structure Weights (P : V → V → ℝ) (q : V → ℝ) (ρ : ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ P a b
  row : ∀ a, ∑ b, P a b ≤ 1
  q0 : ∀ a, 0 ≤ q a
  le : ∀ a, q a ≤ ρ
  lt : ρ < 1
  rho0 : 0 ≤ ρ

/-- The weight of one step. -/
def step (P : V → V → ℝ) (q : V → ℝ) (a b : V) : ℝ := q a * P a b

omit [DecidableEq V] in
lemma Weights.step_nonneg (h : Weights P q ρ) (a b : V) : 0 ≤ step P q a b :=
  mul_nonneg (h.q0 a) (h.nonneg a b)

omit [DecidableEq V] in
lemma Weights.wp_le (h : Weights P q ρ) (a : V) : ∀ s : List V,
    wp (step P q) (a :: s) ≤ ρ ^ s.length * wp P (a :: s) := by
  intro s
  induction s generalizing a with
  | nil => simp
  | cons b s ih =>
    rw [wp_cons, wp_cons, List.length_cons, pow_succ]
    have h1 : step P q a b ≤ ρ * P a b := mul_le_mul_of_nonneg_right (h.le a) (h.nonneg a b)
    calc step P q a b * wp (step P q) (b :: s)
        ≤ (ρ * P a b) * (ρ ^ s.length * wp P (b :: s)) :=
          mul_le_mul h1 (ih b) (wp_nonneg h.step_nonneg _) (mul_nonneg h.rho0 (h.nonneg a b))
      _ = ρ ^ s.length * ρ * (P a b * wp P (b :: s)) := by ring

/-- Walk families with signs are absolutely summable. -/
lemma Weights.summable (h : Weights P q ρ) (a : V) {f : List V → ℝ}
    (hf : ∀ s, |f s| ≤ wp (step P q) (a :: s)) : Summable f :=
  Summable.of_norm_bounded (summable_length h.nonneg h.row h.rho0 h.lt a)
    fun s => (hf s).trans (h.wp_le a s)

/-- The signed sum of the walks from `a` which stay in `K` and end at `y`. -/
def res (P : V → V → ℝ) (q : V → ℝ) (K : V → Prop) [DecidablePred K] (y a : V)
    (s : List V) : ℝ :=
  if (∀ x ∈ s, K x) ∧ (a :: s).getLast? = some y then wp (fun x z => -step P q x z) (a :: s)
  else 0

lemma Weights.abs_res (h : Weights P q ρ) (K : V → Prop) [DecidablePred K] (y a : V)
    (s : List V) : |res P q K y a s| ≤ wp (step P q) (a :: s) := by
  unfold res
  split_ifs
  · rw [wp_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (wp_nonneg h.step_nonneg _)]
  · simpa using wp_nonneg h.step_nonneg _

lemma Weights.summable_res (h : Weights P q ρ) (K : V → Prop) [DecidablePred K] (y a : V) :
    Summable (res P q K y a) :=
  h.summable a (h.abs_res K y a)

lemma Weights.res_eq (h : Weights P q ρ) (K : V → Prop) [DecidablePred K] (y a : V) :
    ∑' s, res P q K y a s = (if a = y then 1 else 0) -
      ∑ b, (if K b then step P q a b * ∑' s, res P q K y b s else 0) := by
  rw [tsum_list (h.summable_res K y a), sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · simp [res]
  refine sum_congr rfl fun b _ => ?_
  have : ∀ s, res P q K y a (b :: s) =
      if K b then -step P q a b * res P q K y b s else 0 := by
    intro s
    unfold res
    by_cases hb : K b <;> simp [hb, List.getLast?_cons_cons]
  rw [tsum_congr this]
  split_ifs
  · rw [tsum_mul_left, neg_mul]
  · simp

/-- The closed walks in `K` have a positive signed sum. -/
lemma Weights.res_pos (h : Weights P q ρ) (K : V → Prop) [DecidablePred K] (y : V) :
    0 < ∑' s, res P q K y y s := by
  set x : V → ℝ := fun a => ∑' s, res P q K y a s with hx
  have : Nonempty V := ⟨y⟩
  obtain ⟨z, -, hz⟩ := exists_max_image univ (fun a => |x a|) univ_nonempty
  have hbound : ∀ a, |∑ b, (if K b then step P q a b * x b else 0)| ≤ q a * |x z| := by
    intro a
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ b, |if K b then step P q a b * x b else 0| ≤ q a * |x z| * P a b := by
      intro b
      split_ifs
      · rw [abs_mul, abs_of_nonneg (h.step_nonneg a b)]
        calc step P q a b * |x b| ≤ step P q a b * |x z| :=
              mul_le_mul_of_nonneg_left (hz b (mem_univ _)) (h.step_nonneg a b)
          _ = q a * |x z| * P a b := by unfold step; ring
      · simpa using mul_nonneg (mul_nonneg (h.q0 a) (abs_nonneg _)) (h.nonneg a b)
    refine (sum_le_sum fun b _ => h1 b).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (h.q0 a) (abs_nonneg _)) (h.row a)
  have heq : ∀ a, x a = (if a = y then 1 else 0) -
      ∑ b, (if K b then step P q a b * x b else 0) := fun a => h.res_eq K y a
  have hq1 : ∀ a, q a < 1 := fun a => (h.le a).trans_lt h.lt
  -- the largest value is attained at `y`
  have hzy : |x z| = |x y| := by
    rcases eq_or_ne z y with rfl | hne
    · rfl
    have h1 : |x z| ≤ q z * |x z| := by
      conv_lhs => rw [heq z, ite_eq_right hne, zero_sub, abs_neg]
      exact hbound z
    have h2 : |x z| = 0 := by
      nlinarith [hq1 z, abs_nonneg (x z)]
    exact le_antisymm (h2 ▸ abs_nonneg _) (hz y (mem_univ _))
  have h1 : |x y - 1| ≤ q y * |x y| := by
    have e : x y - 1 = -∑ b, (if K b then step P q y b * x b else 0) := by
      rw [heq y, ite_eq_left rfl]; ring
    rw [e, abs_neg, ← hzy]
    exact hbound y
  by_contra hcon
  change ¬ 0 < x y at hcon
  push Not at hcon
  rw [abs_of_nonpos hcon, abs_of_nonpos (by linarith : x y - 1 ≤ 0)] at h1
  nlinarith [hq1 y]

/-- A closed walk fitting a vertex and an allowed set. -/
def Fit (p : V × (V → Bool)) (s : List V) : Prop := Closed p.1 s ∧ ∀ x ∈ s, p.2 x = true

instance (p : V × (V → Bool)) : DecidablePred (Fit p) := fun s => by
  unfold Fit Closed; infer_instance

/-- The signed weight of the closed walks hung on a list of vertices. -/
def hung (P : V → V → ℝ) (q : V → ℝ) : List (V × (V → Bool)) → List (List V) → ℝ
  | [], [] => 1
  | p :: l, s :: z => res P q (fun x => p.2 x = true) p.1 p.1 s * hung P q l z
  | _, _ => 0

/-- Sums over independent closed walks factor, and are positive. -/
lemma Weights.hasSum_hung (h : Weights P q ρ) : ∀ l : List (V × (V → Bool)),
    ∃ c : ℝ, 0 < c ∧ HasSum (hung P q l) c ∧ Summable fun z => ‖hung P q l z‖ := by
  intro l
  induction l with
  | nil =>
    have h0 : ∀ z : List (List V), z ≠ [] → hung P q [] z = 0 := by
      rintro (- | ⟨s, z⟩) hz
      · exact absurd rfl hz
      · rfl
    refine ⟨1, one_pos, hasSum_single [] h0, ?_⟩
    exact (hasSum_single [] fun z hz => by rw [h0 z hz, norm_zero]).summable
  | cons p l ih =>
    obtain ⟨c, hc, hs, hn⟩ := ih
    set f : List V → ℝ := res P q (fun x => p.2 x = true) p.1 p.1 with hf
    have hfs : Summable f := h.summable_res _ _ _
    have hfn : Summable fun s => ‖f s‖ := by
      simpa only [Real.norm_eq_abs] using summable_abs_iff.mpr hfs
    have hcons : Function.Injective fun a : List V × List (List V) => a.1 :: a.2 := by
      rintro ⟨a, b⟩ ⟨c, d⟩ e
      simp only [List.cons.injEq] at e
      exact Prod.ext e.1 e.2
    have h0 : ∀ z : List (List V), z ∉ Set.range (fun a : List V × List (List V) => a.1 :: a.2) →
        hung P q (p :: l) z = 0 := by
      rintro (- | ⟨s, z⟩) hz
      · rfl
      · exact absurd ⟨(s, z), rfl⟩ hz
    have hprod : Summable fun a : List V × List (List V) => f a.1 * hung P q l a.2 :=
      summable_mul_of_summable_norm hfn hn
    have hsum : HasSum (fun a : List V × List (List V) => f a.1 * hung P q l a.2)
        ((∑' s, f s) * c) := by
      have := hfs.hasSum.mul hs hprod
      exact this
    refine ⟨(∑' s, f s) * c, mul_pos (h.res_pos _ _) hc, ?_, ?_⟩
    · exact (hcons.hasSum_iff h0).mp hsum
    · refine (hcons.summable_iff fun z hz => by rw [h0 z hz, norm_zero]).mp ?_
      exact Summable.mul_norm (f := f) (g := hung P q l) hfn hn

end Walks


/-! ## The long walks of two-path length `m` -/

lemma hung_fit (P : V → V → ℝ) (q : V → ℝ) [Fintype V] [DecidableEq V] :
    ∀ {l : List (V × (V → Bool))} {z : List (List V)}, List.Forall₂ Fit l z →
      hung P q l z = (List.zipWith (fun p t => wp (fun x y => -step P q x y) (p.1 :: t)) l z).prod
  | [], _, h => by
    obtain rfl := List.forall₂_nil_left_iff.mp h
    rfl
  | p :: l, _, h => by
    obtain ⟨t, z, h1, h2, rfl⟩ := List.forall₂_cons_left_iff.mp h
    have : res P q (fun x => p.2 x = true) p.1 p.1 t =
        wp (fun x y => -step P q x y) (p.1 :: t) := ite_eq_left ⟨h1.2, h1.1⟩
    rw [hung, this, hung_fit P q h2]
    simp

lemma fit_of_hung_ne (P : V → V → ℝ) (q : V → ℝ) [Fintype V] [DecidableEq V] :
    ∀ {l : List (V × (V → Bool))} {z : List (List V)}, hung P q l z ≠ 0 → List.Forall₂ Fit l z
  | [], [], _ => .nil
  | [], _ :: _, h => absurd rfl h
  | _ :: _, [], h => absurd rfl h
  | p :: l, t :: z, h => by
    rw [hung] at h
    refine .cons ?_ (fit_of_hung_ne P q (right_ne_zero_of_mul h))
    have := left_ne_zero_of_mul h
    unfold res at this
    split_ifs at this with c
    · exact ⟨c.2, c.1⟩
    · exact absurd rfl this

variable [LinearOrder V]

/-- The allowed closed walks along the first path; `u` lists the earlier vertices. -/
def pre (v : V) : List V → List V → List (V × (V → Bool))
  | _, [] => []
  | u, y :: b => (y, fun x => decide (x < v ∧ x ∉ u)) :: pre v (u ++ [y]) b

/-- The allowed closed walks along the second path. -/
def suf (v : V) : List V → List (V × (V → Bool))
  | [] => []
  | y :: c => (y, fun x => decide (x < v ∧ x ∉ c)) :: suf v c

lemma map_fst_pre (v : V) : ∀ u b : List V, (pre v u b).map Prod.fst = b
  | _, [] => rfl
  | u, y :: b => by simp [pre, map_fst_pre v (u ++ [y]) b]

lemma map_fst_suf (v : V) : ∀ c : List V, (suf v c).map Prod.fst = c
  | [] => rfl
  | y :: c => by simp [suf, map_fst_suf v c]

lemma fit_pre (v : V) : ∀ (u : List V) (B : List (V × List V)),
    List.Forall₂ Fit (pre v u (B.map Prod.fst)) (B.map Prod.snd) ↔
      (∀ p ∈ B, Closed p.1 p.2) ∧ (∀ p ∈ B, ∀ x ∈ p.2, x < v ∧ x ∉ u) ∧
        B.Pairwise fun p r => p.1 ∉ r.2
  | u, [] => by simp [pre]
  | u, p :: B => by
    have e : ∀ x r, (x < v ∧ x ∉ u ++ [r]) ↔ ((x < v ∧ x ∉ u) ∧ r ≠ x) := by
      intro x r
      simp [List.mem_append, not_or, and_assoc, eq_comm]
    rw [List.map_cons, List.map_cons, pre, List.forall₂_cons, fit_pre v (u ++ [p.1]) B,
      List.pairwise_cons]
    simp only [Fit, decide_eq_true_eq, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      refine ⟨⟨h1, h3⟩, ⟨h2, fun r hr x hx => ((e x _).mp (h4 r hr x hx)).1⟩,
        fun r hr hx => ((e _ _).mp (h4 r hr _ hx)).2 rfl, h5⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h6, h5⟩
      refine ⟨⟨h1, h2⟩, h3, fun r hr x hx => (e x _).mpr ⟨h4 r hr x hx, ?_⟩, h5⟩
      rintro rfl
      exact h6 r hr hx

lemma fit_suf (v : V) : ∀ C : List (V × List V),
    List.Forall₂ Fit (suf v (C.map Prod.fst)) (C.map Prod.snd) ↔
      (∀ p ∈ C, Closed p.1 p.2) ∧ (∀ p ∈ C, ∀ x ∈ p.2, x < v) ∧
        C.Pairwise fun p r => r.1 ∉ p.2
  | [] => by simp [suf]
  | p :: C => by
    rw [List.map_cons, List.map_cons, suf, List.forall₂_cons, fit_suf v C, List.pairwise_cons]
    simp only [Fit, decide_eq_true_eq, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      refine ⟨⟨h1, h3⟩, ⟨fun x hx => (h2 x hx).1, h4⟩, fun r hr hx => ?_, h5⟩
      exact (h2 _ hx).2 (List.mem_map_of_mem hr)
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h6, h5⟩
      refine ⟨⟨h1, fun x hx => ⟨h2 x hx, fun h => ?_⟩⟩, h3, h4, h5⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      exact h6 r hr hx

/-- The positions of closed walks of a two-path skeleton. -/
def skel (v : V) (b c : List V) : List (V × (V → Bool)) :=
  pre v [] b ++ (v, fun x => decide (x ≤ v)) :: suf v c

lemma map_fst_skel (v : V) (b c : List V) : (skel v b c).map Prod.fst = b ++ v :: c := by
  simp [skel, map_fst_pre, map_fst_suf]

lemma fit_of_split {v : V} {B C : List (V × List V)} {t : List V} (h : Split v B t C) :
    List.Forall₂ Fit (skel v (B.map Prod.fst) (C.map Prod.fst))
      (B.map Prod.snd ++ t :: C.map Prod.snd) := by
  refine List.rel_append ((fit_pre v [] B).mpr ⟨h.closed1, fun p hp x hx => ?_, ?_⟩)
    (.cons ⟨h.closed, fun x hx => by simpa using h.le x hx⟩
      ((fit_suf v C).mpr ⟨h.closed2, fun p hp x hx => ?_, ?_⟩))
  · exact ⟨h.lt1 x (mem_full.mpr ⟨p, hp, Or.inr hx⟩), List.not_mem_nil⟩
  · exact h.good1.imp fun h' hx => h' (List.mem_cons_of_mem _ hx)
  · exact h.lt2 x (mem_full.mpr ⟨p, hp, Or.inr hx⟩)
  · exact h.good2.imp fun h' hx => h' (List.mem_cons_of_mem _ hx)

lemma split_of_fit {v : V} {b c : List V} (hb : b.Nodup) (hc : c.Nodup) (hbv : ∀ x ∈ b, x < v)
    (hcv : ∀ x ∈ c, x < v) {z : List (List V)} (h : List.Forall₂ Fit (skel v b c) z) :
    ∃ (B : List (V × List V)) (t : List V) (C : List (V × List V)), B.map Prod.fst = b ∧
      C.map Prod.fst = c ∧ z = B.map Prod.snd ++ t :: C.map Prod.snd ∧ Split v B t C := by
  have hlen : ∀ {l : List (V × (V → Bool))} {w : List (List V)}, List.Forall₂ Fit l w →
      w.length = l.length := fun h => h.length_eq.symm
  have hpre : (pre v [] b).length = b.length := by
    simpa using congrArg List.length (map_fst_pre v [] b)
  have hsuf : (suf v c).length = c.length := by
    simpa using congrArg List.length (map_fst_suf v c)
  have h1 := List.forall₂_take (pre v [] b).length h
  have h2 := List.forall₂_drop (pre v [] b).length h
  rw [skel, List.take_left' rfl] at h1
  rw [skel, List.drop_left' rfl] at h2
  obtain ⟨t, zc, ht, hzc, e⟩ := List.forall₂_cons_left_iff.mp h2
  set zb := z.take (pre v [] b).length with hzb
  have hz : z = zb ++ t :: zc := by rw [← e, hzb, List.take_append_drop]
  have lb : b.length = zb.length := by rw [hlen h1, hpre]
  have lc : c.length = zc.length := by rw [hlen hzc, hsuf]
  set B := b.zip zb with hB
  set C := c.zip zc with hC
  have b1 : B.map Prod.fst = b := List.map_fst_zip lb.le
  have b2 : B.map Prod.snd = zb := List.map_snd_zip lb.ge
  have c1 : C.map Prod.fst = c := List.map_fst_zip lc.le
  have c2 : C.map Prod.snd = zc := List.map_snd_zip lc.ge
  rw [← b1, ← b2] at h1
  rw [← c1, ← c2] at hzc
  obtain ⟨x1, x2, x3⟩ := (fit_pre v [] B).mp h1
  obtain ⟨y1, y2, y3⟩ := (fit_suf v C).mp hzc
  have mb : ∀ p ∈ B, p.1 ∈ b := fun p hp => b1 ▸ List.mem_map_of_mem hp
  have mc : ∀ p ∈ C, p.1 ∈ c := fun p hp => c1 ▸ List.mem_map_of_mem hp
  refine ⟨B, t, C, b1, c1, by rw [b2, c2]; exact hz, ?_, ?_, ?_, ht.1, x1, y1, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl | hx⟩ := mem_full.mp hx
    exacts [hbv _ (mb p hp), (x2 p hp x hx).1]
  · intro x hx
    obtain ⟨p, hp, rfl | hx⟩ := mem_full.mp hx
    exacts [hcv _ (mc p hp), y2 p hp x hx]
  · exact fun x hx => by simpa using ht.2 x hx
  · have : B.Pairwise fun p r => p.1 ≠ r.1 := List.pairwise_map.mp (b1.symm ▸ hb)
    exact this.imp₂ (fun p r h h' => by simp [h, h']) x3
  · have : C.Pairwise fun p r => p.1 ≠ r.1 := List.pairwise_map.mp (c1.symm ▸ hc)
    exact this.imp₂ (fun p r h h' => by simp [Ne.symm h, h']) y3

/-- The term of the expansion belonging to the walk `i :: s`. -/
def term (P : V → V → ℝ) (q d : V → ℝ) (m : ℕ) (i j : V) (s : List V) : ℝ :=
  if (i :: s).getLast? = some j then
    wp (step P q) (i :: s) / (1 + d j) *
      (if s.length < m then beta ((i :: s).map d) (m - s.length) else (-1) ^ (s.length - m))
  else 0

/-- `s` is a long walk from `i` whose two simple paths have `m` arrows altogether. -/
def Grouped (m : ℕ) (i : V) (s : List V) (k : V × List V × List V) : Prop :=
  ∃ (B : List (V × List V)) (t : List V) (C : List (V × List V)), Split k.1 B t C ∧
    i :: s = full (B ++ (k.1, t) :: C) ∧ B.map Prod.fst = k.2.1 ∧ C.map Prod.fst = k.2.2 ∧
    B.length + C.length = m

lemma Grouped.unique {m : ℕ} {i : V} {s : List V} {k k' : V × List V × List V}
    (h : Grouped m i s k) (h' : Grouped m i s k') : k = k' := by
  obtain ⟨B, t, C, h1, h2, h3, h4, -⟩ := h
  obtain ⟨B', t', C', h1', h2', h3', h4', -⟩ := h'
  obtain ⟨e1, e2, -, e4⟩ := h1.unique h1' (h2.symm.trans h2')
  exact Prod.ext e1 (Prod.ext (by rw [← h3, ← h3', e2]) (by rw [← h4, ← h4', e4]))

lemma Grouped.le_length {m : ℕ} {i : V} {s : List V} {k : V × List V × List V}
    (h : Grouped m i s k) : m ≤ s.length := by
  obtain ⟨B, t, C, -, h2, -, -, h5⟩ := h
  have := congrArg List.length h2
  rw [length_full] at this
  simp only [List.length_cons, List.length_append] at this
  lia

variable [Fintype V]

/-- The walks sharing one two-path skeleton of length `m` have a nonnegative signed sum. -/
lemma tsum_grouped_nonneg {P : V → V → ℝ} {q d : V → ℝ} {ρ : ℝ} (hw : Weights P q ρ)
    (hd : ∀ a, 0 ≤ d a) (m : ℕ) (i j : V) (k : V × List V × List V)
    (G : Set (List V)) (hG : ∀ s, s ∈ G ↔ Grouped m i s k) :
    0 ≤ ∑' s, G.indicator (term P q d m i j) s := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · simp
  by_cases hne : ∀ s, G.indicator (term P q d m i j) s = 0
  · simp [tsum_congr hne]
  push Not at hne
  obtain ⟨s1, hs1⟩ := hne
  have hs1G : s1 ∈ G := by
    by_contra h
    exact hs1 (Set.indicator_of_notMem h _)
  obtain ⟨v, b, c⟩ := k
  -- facts about the skeleton
  obtain ⟨B1, t1, C1, sp, e1, eb, ec, elen⟩ := (hG s1).mp hs1G
  dsimp only at sp e1 eb ec
  have hb : b.Nodup := eb ▸ List.pairwise_map.mpr
    (sp.good1.imp fun h e => h (by simp [e]))
  have hc : c.Nodup := ec ▸ List.pairwise_map.mpr
    (sp.good2.imp fun h e => h (by simp [e]))
  have hbv : ∀ x ∈ b, x < v := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (eb ▸ hx)
    exact sp.lt1 _ (mem_full.mpr ⟨p, hp, Or.inl rfl⟩)
  have hcv : ∀ x ∈ c, x < v := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (ec ▸ hx)
    exact sp.lt2 _ (mem_full.mpr ⟨p, hp, Or.inl rfl⟩)
  have hbc : b.length + c.length = m := by rw [← eb, ← ec]; simpa using elen
  set U := b ++ v :: c with hU
  have hfst : ∀ (B : List (V × List V)) (t : List V) (C : List (V × List V)),
      B.map Prod.fst = b → C.map Prod.fst = c → (B ++ (v, t) :: C).map Prod.fst = U := by
    intro B t C h1 h2
    simp [h1, h2, hU]
  have hcl : ∀ {B : List (V × List V)} {t : List V} {C : List (V × List V)}, Split v B t C →
      ∀ p ∈ B ++ (v, t) :: C, Closed p.1 p.2 := by
    intro B t C h p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h.closed1 p hp
    rcases List.mem_cons.mp hp with rfl | hp
    exacts [h.closed, h.closed2 p hp]
  have hUhead : U.head? = some i := by
    rw [← hfst B1 t1 C1 eb ec, ← head_full, ← e1]
    rfl
  have hUlast : U.getLast? = some j := by
    rw [← hfst B1 t1 C1 eb ec, ← getLast_full (hcl sp), ← e1]
    by_contra h
    exact hs1 (by simp [Set.indicator_of_mem hs1G, term, h])
  set f : V → V → ℝ := fun x y => -step P q x y with hf
  set φ : List (List V) → List V := fun z => (full (U.zip z)).tail with hφ
  have hzip : ∀ (B : List (V × List V)) (t : List V) (C : List (V × List V)),
      B.map Prod.fst = b → C.map Prod.fst = c →
      U.zip (B.map Prod.snd ++ t :: C.map Prod.snd) = B ++ (v, t) :: C := by
    intro B t C h1 h2
    have : B.map Prod.snd ++ t :: C.map Prod.snd = (B ++ (v, t) :: C).map Prod.snd := by simp
    rw [← hfst B t C h1 h2, this]
    exact (List.zip_of_prod rfl rfl).symm
  -- each fitting tuple of closed walks gives a walk of the group
  have hmain : ∀ z, List.Forall₂ Fit (skel v b c) z →
      i :: φ z = full (U.zip z) ∧ φ z ∈ G ∧
        term P q d m i j (φ z) = wp (step P q) U / (1 + d j) * hung P q (skel v b c) z := by
    intro z hz
    obtain ⟨B, t, C, h1, h2, h3, h4⟩ := split_of_fit hb hc hbv hcv hz
    have hUz : U.zip z = B ++ (v, t) :: C := by rw [h3]; exact hzip B t C h1 h2
    have hW : i :: φ z = full (U.zip z) := by
      have hh : (full (U.zip z)).head? = some i := by rw [hUz, head_full, hfst B t C h1 h2, hUhead]
      simp only [hφ]
      cases hF : full (U.zip z) with
      | nil => simp [hF] at hh
      | cons a l =>
        rw [hF] at hh
        simp only [List.head?_cons, Option.some.injEq] at hh
        simp [hh]
    have hmem : Grouped m i (φ z) (v, b, c) :=
      ⟨B, t, C, h4, by rw [hW, hUz], h1, h2, by rw [← hbc, ← h1, ← h2]; simp⟩
    refine ⟨hW, (hG _).mpr hmem, ?_⟩
    have hlen := hmem.le_length
    have hlast : (i :: φ z).getLast? = some j := by
      rw [hW, hUz, getLast_full (hcl h4), hfst B t C h1 h2, hUlast]
    have hprod : hung P q (skel v b c) z =
        ((B ++ (v, t) :: C).map fun p => wp f (p.1 :: p.2)).prod := by
      rw [hung_fit P q hz]
      have h5 : (B ++ (v, t) :: C).map Prod.snd = z := by rw [h3]; simp
      have h6 : (B ++ (v, t) :: C).map Prod.fst = (skel v b c).map Prod.fst := by
        rw [map_fst_skel, hfst B t C h1 h2]
      congr 1
      rw [← h5]
      have : ∀ (l : List (V × (V → Bool))) (M : List (V × List V)),
          M.map Prod.fst = l.map Prod.fst →
          List.zipWith (fun p t => wp f (p.1 :: t)) l (M.map Prod.snd) =
            M.map fun p => wp f (p.1 :: p.2) := by
        intro l
        induction l with
        | nil =>
          intro M hM
          simp [List.map_eq_nil_iff.mp hM]
        | cons a l ih =>
          intro M hM
          cases M with
          | nil => simp at hM
          | cons p M =>
            simp only [List.map_cons, List.cons.injEq] at hM
            simp [hM.1, ih M hM.2]
      exact this _ _ h6
    have hfull := wp_full f (B ++ (v, t) :: C) (hcl h4)
    rw [hfst B t C h1 h2, ← hUz, ← hW, hUz, ← hprod] at hfull
    obtain ⟨u0, U', hU'⟩ : ∃ u0 U', U = u0 :: U' := by
      cases hcase : U with
      | nil => simp [hcase] at hUlast
      | cons a l => exact ⟨a, l, rfl⟩
    have hU'len : U'.length = m := by
      have := congrArg List.length hU'
      rw [hU, List.length_append, List.length_cons, List.length_cons] at this
      lia
    have s1' : wp f (i :: φ z) = (-1) ^ (φ z).length * wp (step P q) (i :: φ z) :=
      wp_neg _ _ _
    have s2 : wp f U = (-1) ^ m * wp (step P q) U := by
      rw [hU', ← hU'len]
      exact wp_neg _ _ _
    have key : wp (step P q) (i :: φ z) * (-1) ^ ((φ z).length - m) =
        wp (step P q) U * hung P q (skel v b c) z := by
      have hpow : (-1 : ℝ) ^ (φ z).length = (-1) ^ ((φ z).length - m) * (-1) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hlen]
      have h0 : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      refine mul_left_cancel₀ h0 ?_
      rw [s1', s2, hpow] at hfull
      linear_combination hfull
    unfold term
    rw [ite_eq_left hlast, ite_eq_right (not_lt.mpr hlen), div_mul_eq_mul_div, key]
    ring
  obtain ⟨c0, hc0, hsum, -⟩ := hw.hasSum_hung (skel v b c)
  have hinj : Function.Injective fun z : Function.support (hung P q (skel v b c)) => φ z.1 := by
    rintro ⟨z, hz⟩ ⟨z', hz'⟩ e
    have f1 := fit_of_hung_ne P q hz
    have f2 := fit_of_hung_ne P q hz'
    obtain ⟨B, t, C, h1, h2, h3, h4⟩ := split_of_fit hb hc hbv hcv f1
    obtain ⟨B', t', C', h1', h2', h3', h4'⟩ := split_of_fit hb hc hbv hcv f2
    have e' : full (B ++ (v, t) :: C) = full (B' ++ (v, t') :: C') := by
      have a := (hmain z f1).1
      have a' := (hmain z' f2).1
      rw [h3, hzip B t C h1 h2, ← h3] at a
      rw [h3', hzip B' t' C' h1' h2', ← h3'] at a'
      rw [← a, ← a']
      exact congrArg (List.cons i) e
    obtain ⟨-, x1, x2, x3⟩ := h4.unique h4' e'
    have : z = z' := by rw [x1, x2, x3] at h3; exact h3.trans h3'.symm
    exact Subtype.ext this
  have : ∑' s, G.indicator (term P q d m i j) s =
      ∑' z, wp (step P q) U / (1 + d j) * hung P q (skel v b c) z := by
    refine tsum_eq_tsum_of_ne_zero_bij
      (fun z : Function.support fun z => wp (step P q) U / (1 + d j) * hung P q (skel v b c) z =>
        φ z.1) ?_ ?_ ?_
    · rintro ⟨z, hz⟩ ⟨z', hz'⟩ e
      have := @hinj ⟨z, right_ne_zero_of_mul hz⟩ ⟨z', right_ne_zero_of_mul hz'⟩ e
      exact Subtype.ext (Subtype.ext_iff.mp this :)
    · intro s hs
      have hsG : s ∈ G := by
        by_contra h
        exact hs (Set.indicator_of_notMem h _)
      obtain ⟨B, t, C, h4, e, h1, h2, -⟩ := (hG s).mp hsG
      dsimp only at h4 e h1 h2
      have hz : List.Forall₂ Fit (skel v b c) (B.map Prod.snd ++ t :: C.map Prod.snd) := by
        rw [← h1, ← h2]
        exact fit_of_split h4
      set z := B.map Prod.snd ++ t :: C.map Prod.snd with hz'
      have hφs : φ z = s := by
        have a := (hmain z hz).1
        rw [hz', hzip B t C h1 h2, ← hz', ← e] at a
        exact (List.cons.inj a).2
      have hne : wp (step P q) U / (1 + d j) * hung P q (skel v b c) z ≠ 0 := by
        rw [← (hmain z hz).2.2, hφs]
        rw [Function.mem_support, Set.indicator_of_mem hsG] at hs
        exact hs
      exact ⟨⟨z, hne⟩, hφs⟩
    · rintro ⟨z, hz⟩
      have f1 := fit_of_hung_ne P q (right_ne_zero_of_mul hz)
      change G.indicator (term P q d m i j) (φ z) = _
      rw [Set.indicator_of_mem (hmain z f1).2.1, (hmain z f1).2.2]
  rw [this, tsum_mul_left, hsum.tsum_eq]
  exact mul_nonneg (div_nonneg (wp_nonneg hw.step_nonneg _) (by have := hd j; linarith)) hc0.le


/-! ## The remaining long walks -/

/-- A retained simple walk for the walk `i :: s`: the bases of the blocks. -/
def Retained (m : ℕ) (i : V) (s : List V) (L : List (V × List V)) (p : ℕ) : Prop :=
  i :: s = full L ∧ (∀ a ∈ L, Closed a.1 a.2) ∧
    ∃ (X : List (V × List V)) (y : V) (c : List V) (Z : List (V × List V)),
      L = X ++ (y, c) :: Z ∧ p = X.length ∧ (∀ a ∈ X, a.1 < y) ∧ (∀ a ∈ Z, a.1 < y) ∧
      X.length + Z.length < m ∧
      (L.flatMap Prod.snd).countP (fun x => decide (y < x)) + m ≤ s.length

lemma exists_retained {m : ℕ} (hm : m + 3 = 2 * Fintype.card V)
    (i : V) (s : List V) (hs : m < s.length) (hg : ∀ k, ¬ Grouped m i s k) :
    ∃ L p, Retained m i s L p := by
  classical
  obtain ⟨v, B, t, C, h, e⟩ := exists_Split (i :: s) (List.cons_ne_nil _ _)
  obtain ⟨hB, hC⟩ := h.length_le
  have hcl : ∀ a ∈ B ++ (v, t) :: C, Closed a.1 a.2 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.closed1 a ha
    rcases List.mem_cons.mp ha with rfl | ha
    exacts [h.closed, h.closed2 a ha]
  have lt1 : ∀ a ∈ B, a.1 < v := fun a ha => h.lt1 _ (mem_full.mpr ⟨a, ha, Or.inl rfl⟩)
  have lt2 : ∀ a ∈ C, a.1 < v := fun a ha => h.lt2 _ (mem_full.mpr ⟨a, ha, Or.inl rfl⟩)
  have nin : ∀ (D : List (V × List V)), (∀ x ∈ full D, x < v) → ∀ a ∈ D, v ∉ a.2 :=
    fun D hD a ha hv => (hD v (mem_full.mpr ⟨a, ha, Or.inr hv⟩)).false
  rcases lt_trichotomy (B.length + C.length) m with hlt | heq | hgt
  · refine ⟨B ++ (v, t) :: C, B.length, e, hcl, B, v, t, C, rfl, rfl, lt1, lt2, hlt, ?_⟩
    have : ((B ++ (v, t) :: C).flatMap Prod.snd).countP (fun x => decide (v < x)) = 0 := by
      refine List.countP_eq_zero.mpr fun x hx => ?_
      obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
      have : x ≤ v := by
        rcases List.mem_append.mp ha with ha | ha
        · exact (h.lt1 x (mem_full.mpr ⟨a, ha, Or.inr hx⟩)).le
        rcases List.mem_cons.mp ha with rfl | ha
        exacts [h.le x hx, (h.lt2 x (mem_full.mpr ⟨a, ha, Or.inr hx⟩)).le]
      simpa using this
    lia
  · exact absurd ⟨B, t, C, h, e, rfl, rfl, heq⟩ (hg (v, B.map Prod.fst, C.map Prod.fst))
  -- both paths are Hamiltonian
  have lB : B.length + 1 = Fintype.card V := by lia
  have lC : C.length + 1 = Fintype.card V := by lia
  have nodupB : (B.map Prod.fst).Nodup := List.pairwise_map.mpr
    (h.good1.imp fun h' e => h' (by simp [e]))
  have nodupC : (C.map Prod.fst).Nodup := List.pairwise_map.mpr
    (h.good2.imp fun h' e => h' (by simp [e]))
  have all : ∀ D : List (V × List V), D.length + 1 = Fintype.card V → (D.map Prod.fst).Nodup →
      (∀ a ∈ D, a.1 < v) → ∀ x, x ≠ v → x ∈ D.map Prod.fst := by
    intro D lD nD ltD x hx
    have hv : v ∉ D.map Prod.fst := by
      intro hv
      obtain ⟨a, ha, h'⟩ := List.mem_map.mp hv
      exact (h' ▸ ltD a ha).false
    have : (v :: D.map Prod.fst).toFinset = univ := by
      refine eq_univ_of_card _ ?_
      rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hv, nD⟩)]
      simpa using lD
    have hx' := this.symm ▸ mem_univ x
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx') with h' | h'
    exacts [absurd h' hx, h']
  have hne : (univ.erase v : Finset V).Nonempty := by
    refine card_pos.mp ?_
    rw [card_erase_of_mem (mem_univ _), card_univ]
    lia
  set w := (univ.erase v : Finset V).max' hne with hw
  have hwv : w ≠ v := (mem_erase.mp (max'_mem _ hne)).1
  have hmax : ∀ x, x ≠ v → x ≤ w := fun x hx => le_max' _ _ (mem_erase.mpr ⟨hx, mem_univ _⟩)
  obtain ⟨⟨_, t1⟩, hm1, rfl⟩ : ∃ a ∈ B, a.1 = w := List.mem_map.mp (all B lB nodupB lt1 w hwv)
  obtain ⟨⟨w2, t2⟩, hm2, e2⟩ := List.mem_map.mp (all C lC nodupC lt2 _ hwv)
  obtain rfl : w2 = w := e2
  obtain ⟨B1, B2, eB⟩ := List.append_of_mem hm1
  obtain ⟨C1, C2, eC⟩ := List.append_of_mem hm2
  have ne_of : ∀ (D : List (V × List V)) (D1 D2 : List (V × List V)) (a : V × List V),
      D = D1 ++ a :: D2 → (D.map Prod.fst).Nodup → ∀ b ∈ D1 ++ D2, b.1 ≠ a.1 := by
    intro D D1 D2 a eD nD b hb h'
    have : (a.1 :: (D1 ++ D2).map Prod.fst).Nodup := by
      refine (List.Perm.nodup_iff ?_).mp nD
      rw [eD]
      simp [List.perm_middle]
    exact (List.nodup_cons.mp this).1 (h' ▸ List.mem_map_of_mem hb)
  have sub1 : ∀ b ∈ B1 ++ B2, b ∈ B := by
    intro b hb
    rw [eB]
    rcases List.mem_append.mp hb with hb | hb
    exacts [List.mem_append_left _ hb, List.mem_append_right _ (List.mem_cons_of_mem _ hb)]
  have sub2 : ∀ b ∈ C1 ++ C2, b ∈ C := by
    intro b hb
    rw [eC]
    rcases List.mem_append.mp hb with hb | hb
    exacts [List.mem_append_left _ hb, List.mem_append_right _ (List.mem_cons_of_mem _ hb)]
  have lt_w : ∀ a : V × List V, a.1 < v → a.1 ≠ w → a.1 < w :=
    fun a h1 h2 => lt_of_le_of_ne (hmax _ h1.ne) h2
  set merged := t1 ++ full (B2 ++ (v, t) :: C1) ++ w :: t2 with hmerged
  set L := B1 ++ (w, merged) :: C2 with hL
  have hfullL : i :: s = full L := by
    rw [e, hL, eB, eC, hmerged]
    simp
  have clB : Closed w t1 := by
    have := h.closed1 _ hm1
    exact this
  have clC : Closed w t2 := h.closed2 _ hm2
  have clm : Closed w merged := by
    have : merged = (t1 ++ full (B2 ++ (v, t) :: C1)) ++ w :: t2 := by rw [hmerged]
    rw [closed_iff, this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact Or.inr clC
  refine ⟨L, B1.length, hfullL, ?_, B1, w, merged, C2, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.closed1 a (sub1 a (List.mem_append_left _ ha))
    rcases List.mem_cons.mp ha with rfl | ha
    · exact clm
    exact h.closed2 a (sub2 a (List.mem_append_right _ ha))
  · intro a ha
    have ha' : a ∈ B1 ++ B2 := List.mem_append_left _ ha
    exact lt_w a (lt1 a (sub1 a ha')) (ne_of B B1 B2 _ eB nodupB a ha')
  · intro a ha
    have ha' : a ∈ C1 ++ C2 := List.mem_append_right _ ha
    exact lt_w a (lt2 a (sub2 a ha')) (ne_of C C1 C2 _ eC nodupC a ha')
  · have h1 : B1.length + 1 ≤ B.length := by rw [eB]; simp
    have h2 : C2.length + 1 ≤ C.length := by rw [eC]; simp
    lia
  -- only departures from the greatest vertex exceed `w`
  have hcount : (L.flatMap Prod.snd).countP (fun x => decide (w < x)) ≤ t.count v + 1 := by
    have h1 : (L.flatMap Prod.snd).countP (fun x => decide (w < x)) =
        (L.flatMap Prod.snd).count v := by
      refine List.countP_congr fun x _ => ?_
      simp only [decide_eq_true_eq, beq_iff_eq]
      constructor
      · intro hx
        by_contra h'
        exact absurd (hmax x h') (not_le.mpr hx)
      · rintro rfl
        exact lt1 _ hm1
    have zero : ∀ D : List (V × List V), (∀ a ∈ D, v ∉ a.2) →
        (D.flatMap Prod.snd).count v = 0 := by
      intro D hD
      refine List.count_eq_zero.mpr fun hv => ?_
      obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp hv
      exact hD a ha hv
    have zfull : ∀ D : List (V × List V), (∀ a ∈ D, a.1 < v ∧ v ∉ a.2) →
        (full D).count v = 0 := by
      intro D hD
      refine List.count_eq_zero.mpr fun hv => ?_
      obtain ⟨a, ha, hv | hv⟩ := mem_full.mp hv
      exacts [(hv ▸ (hD a ha).1).false, (hD a ha).2 hv]
    have vB : ∀ a ∈ B1 ++ B2, a.1 < v ∧ v ∉ a.2 := fun a ha =>
      ⟨lt1 a (sub1 a ha), nin B h.lt1 a (sub1 a ha)⟩
    have vC : ∀ a ∈ C1 ++ C2, a.1 < v ∧ v ∉ a.2 := fun a ha =>
      ⟨lt2 a (sub2 a ha), nin C h.lt2 a (sub2 a ha)⟩
    have c1 := zero B1 fun a ha => (vB a (List.mem_append_left _ ha)).2
    have c2 := zero C2 fun a ha => (vC a (List.mem_append_right _ ha)).2
    have c3 := zfull B2 fun a ha => vB a (List.mem_append_right _ ha)
    have c4 := zfull C1 fun a ha => vC a (List.mem_append_left _ ha)
    have c5 : t1.count v = 0 := List.count_eq_zero.mpr (nin B h.lt1 _ hm1)
    have c6 : t2.count v = 0 := List.count_eq_zero.mpr (nin C h.lt2 _ hm2)
    rw [h1, hL, hmerged]
    simp only [List.flatMap_append, List.flatMap_cons, List.count_append, full_append, full_cons,
      List.count_cons, c1, c2, c3, c4, c5, c6, beq_iff_eq, ite_eq_right hwv]
    simp
  have hlen : s.length = m + 1 + ((B ++ (v, t) :: C).map fun a => a.2.length).sum := by
    have := congrArg List.length e
    rw [length_full] at this
    simp only [List.length_cons, List.length_append] at this
    lia
  have ht : t.length ≤ ((B ++ (v, t) :: C).map fun a => a.2.length).sum := by
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    lia
  have := List.count_le_length (a := v) (l := t)
  lia

omit [Fintype V] in
lemma prod_map_le {q : V → ℝ} (q0 : ∀ a, 0 ≤ q a) (q1 : ∀ a, q a ≤ 1)
    (mono_q : Monotone q) {z y : V} (hzy : z ≤ y) : ∀ t : List V,
    (t.map q).prod ≤ q z ^ t.count z * q y ^ t.countP (fun x => decide (x ≤ y ∧ x ≠ z))
  | [] => by simp
  | x :: t => by
    have ih := prod_map_le q0 q1 mono_q hzy t
    have h0 : 0 ≤ (t.map q).prod :=
      List.prod_nonneg fun a ha => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
        exact q0 b
    rw [List.map_cons, List.prod_cons, List.count_cons, List.countP_cons]
    set A := t.count z
    set E := t.countP (fun x => decide (x ≤ y ∧ x ≠ z))
    rcases eq_or_ne x z with rfl | hxz
    · simp only [beq_self_eq_true, ite_true, ne_eq, not_true_eq_false, and_false, decide_false,
        Bool.false_eq_true, ite_false, add_zero, pow_succ]
      calc q x * (t.map q).prod ≤ q x * (q x ^ A * q y ^ E) :=
            mul_le_mul_of_nonneg_left ih (q0 x)
        _ = q x ^ A * q x * q y ^ E := by ring
    rw [ite_eq_right (show ¬ (x == z) = true by simpa using hxz), add_zero]
    have base : 0 ≤ q z ^ A * q y ^ E := mul_nonneg (pow_nonneg (q0 _) _) (pow_nonneg (q0 _) _)
    by_cases hxy : x ≤ y
    · rw [ite_eq_left (show decide (x ≤ y ∧ x ≠ z) = true by simp [hxy, hxz]), pow_succ]
      calc q x * (t.map q).prod ≤ q y * (q z ^ A * q y ^ E) :=
            mul_le_mul (mono_q hxy) ih h0 (q0 y)
        _ = q z ^ A * (q y ^ E * q y) := by ring
    · rw [ite_eq_right (show ¬ decide (x ≤ y ∧ x ≠ z) = true by simp [hxy]), add_zero]
      exact (mul_le_of_le_one_left h0 (q1 x)).trans ih

omit [LinearOrder V] [Fintype V] in
lemma wp_step_eq (P : V → V → ℝ) (q : V → ℝ) (a : V) : ∀ t : List V,
    wp (step P q) (a :: t) = ((a :: t).dropLast.map q).prod * wp P (a :: t) := by
  intro t
  induction t generalizing a with
  | nil => simp
  | cons b t ih =>
    rw [wp_cons, wp_cons, ih b, List.dropLast_cons_cons, List.map_cons, List.prod_cons]
    unfold step
    ring

omit [LinearOrder V] [Fintype V] in
lemma wp_step_closed (P : V → V → ℝ) (q : V → ℝ) {a : V} {t : List V} (h : Closed a t) :
    wp (step P q) (a :: t) = (t.map q).prod * wp P (a :: t) := by
  classical
  rw [wp_step_eq, (h.perm.map q).prod_eq]

/-- The exponents assigned to a walk with a given retained path. -/
def expo {N : ℕ} (base : Fin N → V) (z : Fin N → List V) (p : Fin N) (y : V) : Fin N → ℕ :=
  fun a => if a = p then
    (z p).countP (fun x => decide (x ≤ y)) +
      ∑ b ∈ univ.erase p, (z b).countP (fun x => decide (x ≤ y ∧ x ≠ base b))
  else (z a).count (base a)

/-- Walks with the same retained path and exponents have total weight at most one. -/
lemma sum_fiber_le {P : V → V → ℝ} (hP : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b, P a b ≤ 1)
    {N : ℕ} (base : Fin N → V) (p : Fin N) (y : V) (hy : base p = y)
    (α : Fin N → ℕ) (E : Finset (Fin N → List V)) (hcl : ∀ z ∈ E, ∀ a, Closed (base a) (z a))
    (hα : ∀ z ∈ E, expo base z p y = α) :
    ∑ z ∈ E, ∏ a, wp P (base a :: z a) ≤ 1 := by
  classical
  set o : (Fin N → List V) → Fin N → List V := fun z => Function.update z p [] with ho
  have hcount : ∀ z ∈ E, ∀ a, a ≠ p → (z a).count (base a) = α a := by
    intro z hz a ha
    have := congrFun (hα z hz) a
    rwa [expo, ite_eq_right ha] at this
  have split : ∀ z : Fin N → List V, ∏ a, wp P (base a :: z a) =
      wp P (base p :: z p) * ∏ a, wp P (base a :: o z a) := by
    intro z
    rw [← mul_prod_erase univ (fun a => wp P (base a :: z a)) (mem_univ p),
      ← mul_prod_erase univ (fun a => wp P (base a :: o z a)) (mem_univ p)]
    have h1 : wp P (base p :: o z p) = 1 := by simp [ho]
    rw [h1, one_mul]
    congr 1
    exact prod_congr rfl fun a ha => by
      rw [ho]; simp only [Function.update_of_ne (ne_of_mem_erase ha)]
  have inner : ∀ w ∈ E.image o,
      ∑ z ∈ E.filter (fun z => o z = w), wp P (base p :: z p) ≤ 1 := by
    intro w _
    have hinj : Set.InjOn (fun z : Fin N → List V => z p) (E.filter fun z => o z = w) := by
      intro z hz z' hz' h
      have e : o z = o z' := (mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm
      funext a
      rcases eq_or_ne a p with rfl | ha
      · exact h
      have := congrFun e a
      simpa [ho, Function.update_of_ne ha] using this
    rw [← sum_image (f := fun t => wp P (base p :: t)) hinj]
    refine sum_prefix_free hP hrow (∑ t ∈ (E.filter fun z => o z = w).image (fun z => z p),
      t.length) _ _ (fun t ht => single_le_sum (fun _ _ => Nat.zero_le _) ht) ?_
    intro t ht r hr
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    obtain ⟨z', hz', h⟩ := mem_image.mp hr
    obtain ⟨hzE, hzw⟩ := mem_filter.mp hz
    obtain ⟨hzE', hzw'⟩ := mem_filter.mp hz'
    have h1 := congrFun ((hα z hzE).trans (hα z' hzE').symm) p
    rw [expo, expo, ite_eq_left rfl, ite_eq_left rfl] at h1
    have h2 : ∑ b ∈ univ.erase p, (z b).countP (fun x => decide (x ≤ y ∧ x ≠ base b)) =
        ∑ b ∈ univ.erase p, (z' b).countP (fun x => decide (x ≤ y ∧ x ≠ base b)) := by
      refine sum_congr rfl fun b hb => ?_
      have := congrFun (hzw.trans hzw'.symm) b
      simp only [ho, Function.update_of_ne (ne_of_mem_erase hb)] at this
      rw [this]
    rw [h2, h, List.countP_append] at h1
    have h3 : r.countP (fun x => decide (x ≤ y)) = 0 := by lia
    by_contra hr0
    have h4 := hcl z' hzE' p
    rw [h, hy] at h4
    have h5 : y ∈ r := by
      rcases closed_iff.mp h4 with h' | h'
      · exact absurd (List.append_eq_nil_iff.mp h').2 hr0
      · rw [List.getLast?_append_of_ne_nil _ hr0] at h'
        exact List.mem_of_getLast? h'
    exact List.countP_eq_zero.mp h3 y h5 (by simp)
  have step1 : ∑ z ∈ E, ∏ a, wp P (base a :: z a) ≤
      ∑ w ∈ E.image o, ∏ a, wp P (base a :: w a) := by
    rw [← sum_fiberwise_of_maps_to (g := o) (t := E.image o)
      (fun z hz => mem_image_of_mem _ hz)]
    refine sum_le_sum fun w hw => ?_
    have : ∑ z ∈ E.filter (fun z => o z = w), ∏ a, wp P (base a :: z a) =
        (∑ z ∈ E.filter (fun z => o z = w), wp P (base p :: z p)) *
          ∏ a, wp P (base a :: w a) := by
      rw [sum_mul]
      exact sum_congr rfl fun z hz => by rw [split z, (mem_filter.mp hz).2]
    rw [this]
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ => wp_nonneg hP _) (inner w hw)
  set F : Fin N → Finset (List V) := fun a => (E.image o).image fun w => w a with hF
  have step2 : ∑ w ∈ E.image o, ∏ a, wp P (base a :: w a) ≤
      ∑ w ∈ Fintype.piFinset F, ∏ a, wp P (base a :: w a) :=
    sum_le_sum_of_subset_of_nonneg
      (fun w hw => Fintype.mem_piFinset.mpr fun a => mem_image_of_mem _ hw)
      fun _ _ _ => prod_nonneg fun _ _ => wp_nonneg hP _
  refine (step1.trans step2).trans ?_
  rw [← prod_univ_sum F (fun a t => wp P (base a :: t))]
  refine Finset.prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => wp_nonneg hP _) fun a _ => ?_
  have mem : ∀ t ∈ F a, ∃ z ∈ E, o z a = t := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    exact ⟨z, hz, rfl⟩
  refine sum_prefix_free hP hrow (∑ t ∈ F a, t.length) _ _
    (fun t ht => single_le_sum (fun _ _ => Nat.zero_le _) ht) fun t ht r hr => ?_
  obtain ⟨z, hz, h1⟩ := mem t ht
  obtain ⟨z', hz', h2⟩ := mem _ hr
  rcases eq_or_ne a p with rfl | ha
  · simp only [ho, Function.update_self] at h1 h2
    subst h1
    simpa using h2.symm
  simp only [ho, Function.update_of_ne ha] at h1 h2
  have h3 := hcl z' hz' a
  rw [h2] at h3
  refine h3.eq_nil_of_count ?_
  rw [← h2, hcount z' hz' a ha, ← h1, hcount z hz a ha]


/-! ## Positivity of the expansion -/

omit [LinearOrder V] [Fintype V] in
lemma beta_nonneg (d : V → ℝ) (hd : ∀ a, 0 ≤ d a) (l : List V) (r : ℕ) :
    0 ≤ beta (l.map d) r := by
  have e : List.ofFn (fun a => d (l.get a)) = l.map d := by
    change List.ofFn (d ∘ l.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  have h := hasSum_count (fun a => d (l.get a)) (fun _ => hd _) r
  rw [e] at h
  exact h.nonneg fun α => mul_nonneg (Nat.cast_nonneg _) (mono_nonneg (fun _ => hd _) α)

/-- The long walks with a fixed retained path are dominated by its own term. -/
lemma sum_retained_le {P : V → V → ℝ} {q d : V → ℝ} {ρ : ℝ} (hw : Weights P q ρ)
    (hd : ∀ a, 0 ≤ d a) (hq : ∀ a, q a = d a / (1 + d a)) (mono_q : Monotone q) {m : ℕ} (i : V)
    (r : List V) (hr : r.length < m) (F : Finset (List V))
    (hF : ∀ s ∈ F, ∃ L p, Retained m i s L p ∧ L.map Prod.fst = i :: r) :
    ∑ s ∈ F, wp (step P q) (i :: s) ≤
      wp (step P q) (i :: r) * beta ((i :: r).map d) (m - r.length) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · rw [sum_empty]
    exact mul_nonneg (wp_nonneg hw.step_nonneg _) (beta_nonneg d hd _ _)
  have q1 : ∀ a, q a ≤ 1 := fun a => (hw.le a).trans hw.lt.le
  set R := i :: r with hR
  set base : Fin R.length → V := R.get with hbase
  have data : ∀ s, ∃ z : Fin R.length → List V, s ∈ F →
      i :: s = full (List.ofFn fun a => (base a, z a)) ∧ (∀ a, Closed (base a) (z a)) ∧
      ∃ p : Fin R.length, (∀ a, base a ≤ base p) ∧ (∀ a, a ≠ p → base a ≠ base p) ∧
        (List.ofFn z).flatten.countP (fun x => decide (base p < x)) + m ≤ s.length := by
    intro s
    by_cases hs : s ∈ F
    swap
    · exact ⟨fun _ => [], fun h => absurd h hs⟩
    obtain ⟨L, p, ⟨e, hcl, X, y, c, Z, eL, -, hX, hZ, -, hcount⟩, hL⟩ := hF s hs
    have hlen : L.length = R.length := by simpa using congrArg List.length hL
    set z : Fin R.length → List V := fun a => (L[a.val]'(hlen.symm ▸ a.isLt)).2 with hz
    have eofn : L = List.ofFn fun a => (base a, z a) := by
      refine List.ext_getElem (by rw [List.length_ofFn]; exact hlen) fun n h1 h2 => ?_
      have hn : n < R.length := hlen ▸ h1
      have : (L[n]).1 = R[n] := by
        have := List.getElem_of_eq hL (i := n) (by simpa using h1)
        simpa using this
      rw [List.getElem_ofFn]
      exact Prod.ext this rfl
    refine ⟨z, fun _ => ⟨by rw [← eofn]; exact e, fun a => ?_, ?_⟩⟩
    · exact hcl (base a, z a) (eofn.symm ▸ List.mem_ofFn.mpr ⟨a, rfl⟩)
    have hXlen : X.length < R.length := by
      rw [← hlen, eL]; simp
    have hbp : base ⟨X.length, hXlen⟩ = y := by
      have h1 : R = X.map Prod.fst ++ y :: Z.map Prod.fst := by rw [← hL, eL]; simp
      change R[X.length]'hXlen = y
      rw [List.getElem_of_eq h1, List.getElem_append_right (by simp)]
      simp
    have others : ∀ a : Fin R.length, a.val ≠ X.length → base a < y := by
      intro a ha
      have h1 : R = X.map Prod.fst ++ y :: Z.map Prod.fst := by rw [← hL, eL]; simp
      change R[a.val]'a.isLt < y
      rw [List.getElem_of_eq h1]
      rcases lt_or_gt_of_ne ha with h | h
      · rw [List.getElem_append_left (by simpa using h), List.getElem_map]
        exact hX _ (List.getElem_mem _)
      · rw [List.getElem_append_right (by simpa using h.le)]
        have : a.val - (X.map Prod.fst).length = (a.val - X.length - 1) + 1 := by
          simp only [List.length_map]; lia
        simp only [this, List.getElem_cons_succ, List.getElem_map]
        exact hZ _ (List.getElem_mem _)
    refine ⟨⟨X.length, hXlen⟩, fun a => ?_, fun a ha => ?_, ?_⟩
    · rw [hbp]
      rcases eq_or_ne a.val X.length with h | h
      · rw [show a = ⟨X.length, hXlen⟩ from Fin.ext h, hbp]
      · exact (others a h).le
    · rw [hbp]
      exact (others a fun h => ha (Fin.ext h)).ne
    · have : (List.ofFn z).flatten = L.flatMap Prod.snd := by
        conv_rhs => rw [eofn]
        rw [List.flatMap_def, List.map_ofFn]
        rfl
      rw [hbp, this]
      exact hcount
  choose z hz using data
  obtain ⟨p, hle, huniq, -⟩ := (hz s0 hs0).2.2
  set y := base p with hy
  have hp : ∀ s ∈ F, (List.ofFn (z s)).flatten.countP (fun x => decide (y < x)) + m ≤
      s.length := by
    intro s hs
    obtain ⟨p', hle', -, h⟩ := (hz s hs).2.2
    have : base p' = y := le_antisymm (hle p') (hle' p)
    rwa [this] at h
  have inj : Set.InjOn z F := by
    intro s hs s' hs' e
    have h1 := (hz s hs).1
    have h2 := (hz s' hs').1
    rw [e, ← h2] at h1
    exact (List.cons.inj h1).2
  have fstR : (List.ofFn base) = R := List.ofFn_get R
  have weight : ∀ s ∈ F, wp (step P q) (i :: s) ≤
      wp (step P q) R * (mono (fun a => d (base a)) (expo base (z s) p y) *
        ∏ a, wp P (base a :: z s a)) := by
    intro s hs
    obtain ⟨e, hcl, -⟩ := hz s hs
    have hfull := wp_full (step P q) (List.ofFn fun a => (base a, z s a)) (fun b hb => by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hb
      exact hcl a)
    rw [← e, List.map_ofFn, List.map_ofFn] at hfull
    have h1 : (Prod.fst ∘ fun a => (base a, z s a)) = base := rfl
    have h2 : ((fun p : V × List V => wp (step P q) (p.1 :: p.2)) ∘ fun a => (base a, z s a)) =
        fun a => wp (step P q) (base a :: z s a) := rfl
    rw [h1, h2, fstR, List.prod_ofFn] at hfull
    rw [hfull]
    refine mul_le_mul_of_nonneg_left ?_ (wp_nonneg hw.step_nonneg _)
    have h3 : ∏ a, wp (step P q) (base a :: z s a) =
        (∏ a, ((z s a).map q).prod) * ∏ a, wp P (base a :: z s a) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun a _ => wp_step_closed P q (hcl a)
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun a _ => wp_nonneg hw.nonneg _)
    have q0 := hw.q0
    have hmono : mono (fun a => d (base a)) (expo base (z s) p y) =
        ∏ a, q (base a) ^ expo base (z s) p y a :=
      prod_congr rfl fun a _ => by rw [hq]
    rw [hmono]
    have nn : ∀ a, 0 ≤ ((z s a).map q).prod := fun a =>
      List.prod_nonneg fun x hx => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
        exact q0 b
    have at_p : ((z s p).map q).prod ≤ q y ^ (z s p).countP (fun x => decide (x ≤ y)) := by
      refine (prod_map_le q0 q1 mono_q (le_refl y) (z s p)).trans (le_of_eq ?_)
      rw [← pow_add]
      congr 1
      generalize z s p = t
      induction t with
      | nil => simp
      | cons x t ih =>
        rw [List.count_cons, List.countP_cons, List.countP_cons, ← ih]
        rcases eq_or_ne x y with rfl | h
        · simp; lia
        · by_cases hx : x ≤ y <;> simp [h, hx]; lia
    have off : ∀ a ∈ univ.erase p, ((z s a).map q).prod ≤ q (base a) ^ (z s a).count (base a) *
        q y ^ (z s a).countP (fun x => decide (x ≤ y ∧ x ≠ base a)) :=
      fun a _ => prod_map_le q0 q1 mono_q (hle a) (z s a)
    have eα : ∏ a, q (base a) ^ expo base (z s) p y a =
        q y ^ (z s p).countP (fun x => decide (x ≤ y)) *
          ∏ a ∈ univ.erase p, q (base a) ^ (z s a).count (base a) *
            q y ^ (z s a).countP (fun x => decide (x ≤ y ∧ x ≠ base a)) := by
      rw [← mul_prod_erase univ _ (mem_univ p)]
      have h1 : q (base p) ^ expo base (z s) p y p =
          q y ^ (z s p).countP (fun x => decide (x ≤ y)) *
            ∏ a ∈ univ.erase p, q y ^ (z s a).countP (fun x => decide (x ≤ y ∧ x ≠ base a)) := by
        rw [expo, ite_eq_left rfl, pow_add, prod_pow_eq_pow_sum]
      rw [h1, mul_assoc, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun a ha => ?_
      rw [expo, ite_eq_right (ne_of_mem_erase ha), mul_comm]
    rw [eα, ← mul_prod_erase univ _ (mem_univ p)]
    refine mul_le_mul at_p (prod_le_prod₀ (fun a _ => nn a) off)
      (prod_nonneg fun a _ => nn a) (pow_nonneg (q0 _) _)
  have total : ∀ s ∈ F, m - r.length ≤ ∑ a, expo base (z s) p y a := by
    intro s hs
    obtain ⟨e, hcl, -⟩ := hz s hs
    have h1 : ∑ a, expo base (z s) p y a = ∑ a, (z s a).countP (fun x => decide (x ≤ y)) := by
      rw [← add_sum_erase univ _ (mem_univ p),
        ← add_sum_erase univ (fun a => (z s a).countP fun x => decide (x ≤ y)) (mem_univ p)]
      rw [expo, ite_eq_left rfl, add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun a ha => ?_
      rw [expo, ite_eq_right (ne_of_mem_erase ha)]
      have hb : base a ≤ y := hle a
      have hne : base a ≠ y := huniq a (ne_of_mem_erase ha)
      generalize z s a = t
      induction t with
      | nil => simp
      | cons x t ih =>
        rw [List.count_cons, List.countP_cons, List.countP_cons, ← ih]
        rcases eq_or_ne x (base a) with h | h
        · subst h; simp [hb]; lia
        · by_cases hx : x ≤ y <;> simp [h, hx]; lia
    have h2 : ∀ t : List V, t.countP (fun x => decide (x ≤ y)) +
        t.countP (fun x => decide (y < x)) = t.length := by
      intro t
      rw [List.length_eq_countP_add_countP (p := fun x => decide (x ≤ y)) (l := t)]
      congr 1
      exact List.countP_congr fun x _ => by simp
    have h3 : s.length = r.length + ∑ a, (z s a).length := by
      have := congrArg List.length e
      rw [length_full, List.map_ofFn, List.sum_ofFn, List.length_ofFn] at this
      have hRl : R.length = r.length + 1 := rfl
      simp only [List.length_cons, Function.comp] at this
      lia
    have h4 : (List.ofFn (z s)).flatten.countP (fun x => decide (y < x)) =
        ∑ a, (z s a).countP (fun x => decide (y < x)) := by
      rw [List.countP_flatten, List.map_ofFn, List.sum_ofFn]
      rfl
    have h5 : ∑ a, (z s a).countP (fun x => decide (x ≤ y)) +
        ∑ a, (z s a).countP (fun x => decide (y < x)) = ∑ a, (z s a).length := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun a _ => h2 _
    have h6 := hp s hs
    rw [h1]
    lia
  set α : List V → Fin R.length → ℕ := fun s => expo base (z s) p y with hα
  refine (sum_le_sum weight).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (wp_nonneg hw.step_nonneg _)
  have e : List.ofFn (fun a => d (base a)) = R.map d := by
    change List.ofFn (d ∘ base) = _
    rw [← List.map_ofFn, fstR]
  have fiber : ∑ s ∈ F, mono (fun a => d (base a)) (α s) * ∏ a, wp P (base a :: z s a) ≤
      ∑ β ∈ F.image α, mono (fun a => d (base a)) β := by
    rw [← sum_fiberwise_of_maps_to (g := α) (t := F.image α)
      (fun s hs => mem_image_of_mem _ hs)]
    refine sum_le_sum fun β _ => ?_
    have h1 : ∑ s ∈ F.filter (fun s => α s = β),
        mono (fun a => d (base a)) (α s) * ∏ a, wp P (base a :: z s a) =
        mono (fun a => d (base a)) β *
          ∑ s ∈ F.filter (fun s => α s = β), ∏ a, wp P (base a :: z s a) := by
      rw [mul_sum]
      exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]
    rw [h1]
    refine mul_le_of_le_one_right (mono_nonneg (fun _ => hd _) _) ?_
    have h2 : Set.InjOn z (F.filter fun s => α s = β) :=
      inj.mono fun s hs => (mem_filter.mp hs).1
    rw [← sum_image (f := fun w => ∏ a, wp P (base a :: w a)) h2]
    refine sum_fiber_le hw.nonneg hw.row base p y hy.symm β _ (fun w hw' a => ?_)
      fun w hw' => ?_
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp hw'
      exact (hz s (mem_filter.mp hs).1).2.1 a
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp hw'
      exact (mem_filter.mp hs).2
  refine fiber.trans ?_
  have := sum_mono_le_beta (fun a => d (base a)) (fun _ => hd _) (m - r.length) (by lia)
    (F.image α) fun β hβ => by
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hβ
      exact total s hs
  rwa [e] at this

/-- The signed sum over all walks is nonnegative. -/
lemma tsum_term_nonneg {P : V → V → ℝ} {q d : V → ℝ} {ρ : ℝ} (hw : Weights P q ρ)
    (hd : ∀ a, 0 ≤ d a) (hq : ∀ a, q a = d a / (1 + d a)) (mono_q : Monotone q) {m : ℕ}
    (hm : m + 3 = 2 * Fintype.card V) (i j : V) :
    Summable (term P q d m i j) ∧ 0 ≤ ∑' s, term P q d m i j s := by
  classical
  set T := term P q d m i j with hT
  set short : Set (List V) := {s | s.length < m} with hshort
  set G : Set (List V) := {s | ∃ k, Grouped m i s k} with hG
  set rest : Set (List V) := {s | (i :: s).getLast? = some j ∧ m < s.length ∧ s ∉ G} with hrest
  set f : List V → ℝ := rest.indicator fun s => wp (step P q) (i :: s) / (1 + d j) with hf
  have d1 : (0 : ℝ) < 1 + d j := by have := hd j; linarith
  have wnn : ∀ s, 0 ≤ wp (step P q) (i :: s) / (1 + d j) := fun s =>
    div_nonneg (wp_nonneg hw.step_nonneg _) d1.le
  have base : Summable fun s => wp (step P q) (i :: s) / (1 + d j) := by
    refine (hw.summable i (f := fun s => wp (step P q) (i :: s)) fun s => ?_).div_const _
    rw [abs_of_nonneg (wp_nonneg hw.step_nonneg _)]
  have hfin : short.Finite := (List.finite_length_le V m).subset fun s (hs : s.length < m) => hs.le
  have sshort : Summable (short.indicator T) :=
    summable_of_hasFiniteSupport (hfin.subset Set.support_indicator_subset)
  have slong : Summable (shortᶜ.indicator T) := by
    refine Summable.of_norm_bounded base fun s => ?_
    rw [Set.indicator_apply]
    split_ifs with h
    · rw [hT, term]
      split_ifs with h1 h2
      · exact absurd h2 h
      · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
          Real.norm_of_nonneg (wnn s)]
      · simpa using wnn s
    · simpa using wnn s
  have sT : Summable T :=
    (sshort.add slong).congr fun s => Set.indicator_self_add_compl_apply short T s
  refine ⟨sT, ?_⟩
  have sf : Summable f := base.indicator _
  have sG : Summable (G.indicator T) := sT.indicator _
  -- the grouped walks
  have gnn : 0 ≤ ∑' s, G.indicator T s := by
    have : Nonempty V := ⟨i⟩
    set sk : List V → V × List V × List V := fun s =>
      if h : ∃ k, Grouped m i s k then h.choose else (i, [], []) with hsk
    refine (sG.hasSum.tsum_fiberwise sk).nonneg fun k => ?_
    set Gk : Set (List V) := {s | Grouped m i s k} with hGk
    have key := tsum_grouped_nonneg hw hd m i j k Gk (fun s => Iff.rfl)
    rw [tsum_subtype (sk ⁻¹' {k}) (G.indicator T), Set.indicator_indicator]
    have : sk ⁻¹' {k} ∩ G = Gk := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : sk s = h2.choose := dite_eq_left_of_eq_true (eq_true h2)
        have h4 := h2.choose_spec
        rw [← h3, show sk s = k from h1] at h4
        exact h4
      · intro h
        have h2 : ∃ k, Grouped m i s k := ⟨k, h⟩
        have h3 : sk s = h2.choose := dite_eq_left_of_eq_true (eq_true h2)
        exact ⟨h3.trans (h2.choose_spec.unique h), h2⟩
    rw [this]
    exact key
  -- the remaining walks
  have rest_le : ∑' s, f s ≤ ∑' s, short.indicator T s := by
    have hsum : ∑' s, short.indicator T s = ∑ s ∈ hfin.toFinset, T s := by
      rw [tsum_eq_sum (s := hfin.toFinset) fun s hs => Set.indicator_of_notMem (by simpa using hs) _]
      exact sum_congr rfl fun s hs => Set.indicator_of_mem (by simpa using hs) _
    have Tnn : ∀ s ∈ short, 0 ≤ T s := by
      intro s hs
      rw [hT, term]
      split_ifs with h1 h2
      · exact mul_nonneg (wnn s) (beta_nonneg d hd _ _)
      · exact absurd hs h2
      · exact le_rfl
    refine Real.tsum_le_of_sum_le (fun s => Set.indicator_nonneg (fun s _ => wnn s) s)
      fun F => ?_
    rw [hsum]
    set F' := F.filter (· ∈ rest) with hF'
    have h1 : ∑ s ∈ F, f s = (∑ s ∈ F', wp (step P q) (i :: s)) / (1 + d j) := by
      rw [sum_div, hF', sum_filter]
      exact sum_congr rfl fun s _ => by rw [hf, Set.indicator_apply]
    have data : ∀ s, ∃ r : List V, s ∈ F' →
        ∃ L p, Retained m i s L p ∧ L.map Prod.fst = i :: r := by
      intro s
      by_cases hs : s ∈ F'
      swap
      · exact ⟨[], fun h => absurd h hs⟩
      obtain ⟨-, -, hlong, hnG⟩ := mem_filter.mp hs
      obtain ⟨L, p, h⟩ := exists_retained hm i s hlong fun k hk => hnG ⟨k, hk⟩
      have h' := h
      obtain ⟨e, -, X, y, c, Z, eL, -⟩ := h'
      have hhead : (L.map Prod.fst).head? = some i := by
        rw [← head_full, ← e]; rfl
      cases hl : L.map Prod.fst with
      | nil => simp [hl] at hhead
      | cons a l =>
        rw [hl] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact ⟨l, fun _ => ⟨L, p, h, by rw [hl, hhead]⟩⟩
    choose R hR using data
    have props : ∀ s ∈ F', (R s).length < m ∧ (i :: R s).getLast? = some j := by
      intro s hs
      obtain ⟨L, p, ⟨e, hcl, X, y, c, Z, eL, -, -, -, hlen, -⟩, hL⟩ := hR s hs
      constructor
      · have := congrArg List.length hL
        rw [eL] at this
        simp only [List.length_map, List.length_append, List.length_cons] at this
        lia
      · rw [← hL, ← getLast_full hcl, ← e]
        exact (mem_filter.mp hs).2.1
    have sub : F'.image R ⊆ hfin.toFinset := by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hr
      simpa [hshort] using (props s hs).1
    have h2 : ∑ s ∈ F', wp (step P q) (i :: s) ≤
        ∑ r ∈ F'.image R, wp (step P q) (i :: r) * beta ((i :: r).map d) (m - r.length) := by
      rw [← sum_fiberwise_of_maps_to (g := R) (t := F'.image R)
        (fun s hs => mem_image_of_mem _ hs)]
      refine sum_le_sum fun r hr => ?_
      obtain ⟨s0, hs0, e0⟩ := mem_image.mp hr
      refine sum_retained_le hw hd hq mono_q i r (e0 ▸ (props s0 hs0).1) _ fun s hs => ?_
      obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
      exact hs2 ▸ hR s hs1
    have h3 : ∑ r ∈ F'.image R, T r =
        (∑ r ∈ F'.image R, wp (step P q) (i :: r) * beta ((i :: r).map d) (m - r.length)) /
          (1 + d j) := by
      rw [sum_div]
      refine sum_congr rfl fun r hr => ?_
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hr
      rw [hT, term, ite_eq_left (props s hs).2, ite_eq_left (props s hs).1, div_mul_eq_mul_div]
    rw [h1]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun r hr _ =>
      Tnn r (by simpa using hr))
    rw [h3]
    exact div_le_div_of_nonneg_right h2 d1.le
  have low : ∀ s, short.indicator T s + G.indicator T s - f s ≤ T s := by
    intro s
    by_cases h1 : s ∈ short
    · have h2 : s ∉ G := by
        rintro ⟨k, hk⟩
        exact absurd hk.le_length (not_le.mpr h1)
      have h3 : s ∉ rest := fun h => (h.2.1.trans h1).false
      simp [hf, h1, h2, h3]
    by_cases h2 : s ∈ G
    · have h3 : s ∉ rest := fun h => h.2.2 h2
      simp [hf, h1, h2, h3]
    by_cases h3 : s ∈ rest
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, hf, Set.indicator_of_mem h3,
        zero_add, zero_sub, hT, term, ite_eq_left h3.1, ite_eq_right (show ¬ s.length < m from h1)]
      rcases neg_one_pow_eq_or ℝ (s.length - m) with e | e <;> rw [e]
      · have := wnn s
        linarith
      · linarith
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, hf,
        Set.indicator_of_notMem h3, add_zero, sub_zero, hT, term,
        ite_eq_right (show ¬ s.length < m from h1)]
      split_ifs with h4
      · have : s.length - m = 0 := by
          have h5 : ¬ m < s.length := fun h => h3 ⟨h4, h, h2⟩
          lia
        rw [this, pow_zero, mul_one]
        exact wnn s
      · exact le_rfl
  have := Summable.tsum_le_tsum low ((sshort.add sG).sub sf) sT
  rw [Summable.tsum_sub (sshort.add sG) sf, Summable.tsum_add sshort sG] at this
  linarith

/-! ## Powers of the matrix -/

/-- The walk expansion of a power of `D (1 + P)`. -/
def powSum (P : V → V → ℝ) (d : V → ℝ) (j : V) (h : ℕ) (a : V) (s : List V) : ℝ :=
  if s.length ≤ h ∧ (a :: s).getLast? = some j then
    wp (fun x y => d x * P x y) (a :: s) * hom ((a :: s).map d) (h - s.length)
  else 0

omit [Fintype V] [LinearOrder V] in
lemma hom_cons_succ (x : ℝ) (l : List ℝ) (r : ℕ) :
    hom (x :: l) (r + 1) = hom l (r + 1) + x * hom (x :: l) r := by
  have e : hom (x :: l) r = ∑ s ∈ range (r + 1), x ^ s * hom l (r - s) := rfl
  rw [e, hom, sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_add_right, pow_succ]
    ring

lemma summable_powSum (P : V → V → ℝ) (d : V → ℝ) (j : V) (h : ℕ) (a : V) :
    Summable (powSum P d j h a) := by
  refine summable_of_hasFiniteSupport ((List.finite_length_le V h).subset fun s hs => ?_)
  by_contra hc
  exact hs (ite_eq_right fun c => hc c.1)

lemma pow_eq_tsum (P : V → V → ℝ) (d : V → ℝ) (M : Matrix V V ℝ)
    (hM : ∀ a b, M a b = d a * ((if a = b then 1 else 0) + P a b)) (j : V) :
    ∀ h a, (M ^ h) a j = ∑' s, powSum P d j h a s := by
  intro h
  induction h with
  | zero =>
    intro a
    rw [tsum_list (summable_powSum P d j 0 a)]
    have : ∀ b s, powSum P d j 0 a (b :: s) = 0 := fun b s => ite_eq_right fun c => by simp at c
    simp [powSum, hom, Matrix.one_apply]
  | succ h ih =>
    intro a
    have cons : ∀ b t, powSum P d j (h + 1) a (b :: t) =
        d a * P a b * powSum P d j h b t + d a * powSum P d j h a (b :: t) := by
      intro b t
      unfold powSum
      simp only [List.length_cons, Nat.add_le_add_iff_right, List.getLast?_cons_cons]
      by_cases hlast : (b :: t).getLast? = some j
      swap
      · simp [hlast]
      by_cases hle : t.length ≤ h
      swap
      · have : ¬ t.length + 1 ≤ h := by lia
        simp [hle, this]
      rw [ite_eq_left ⟨hle, hlast⟩, ite_eq_left ⟨hle, hlast⟩, Nat.add_sub_add_right, wp_cons,
        List.map_cons (a := a)]
      by_cases hlt : t.length + 1 ≤ h
      · rw [ite_eq_left ⟨hlt, hlast⟩,
          show h - t.length = (h - (t.length + 1)) + 1 by lia, hom_cons_succ]
        ring
      · rw [ite_eq_right fun c => hlt c.1, show h - t.length = 0 by lia]
        have : hom (d a :: (b :: t).map d) 0 = hom ((b :: t).map d) 0 := by simp [hom]
        rw [this]
        ring
    have nil : powSum P d j (h + 1) a [] = d a * powSum P d j h a [] := by
      unfold powSum
      by_cases haj : a = j
      · have e := hom_cons_succ (d a) [] h
        have e0 : hom [] (h + 1) = 0 := by simp [hom]
        rw [e0, zero_add] at e
        subst haj
        simp [e]
      · simp [haj]
    have rhs : ∑' s, powSum P d j (h + 1) a s =
        d a * ∑' s, powSum P d j h a s + ∑ b, d a * P a b * ∑' s, powSum P d j h b s := by
      rw [tsum_list (summable_powSum P d j (h + 1) a), tsum_list (summable_powSum P d j h a),
        mul_add, mul_sum, nil, add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun b _ => ?_
      have s1 := summable_powSum P d j h b
      have s2 : Summable fun t => powSum P d j h a (b :: t) :=
        (summable_powSum P d j h a).comp_injective fun x y e => (List.cons.inj e).2
      rw [tsum_congr (cons b), (s1.mul_left _).tsum_add (s2.mul_left _), tsum_mul_left,
        tsum_mul_left, add_comm]
    rw [rhs, pow_succ', Matrix.mul_apply, sum_congr rfl fun b _ => by rw [hM a b, ih b]]
    have : ∀ b, d a * ((if a = b then 1 else 0) + P a b) * (∑' s, powSum P d j h b s) =
        (if a = b then d a * ∑' s, powSum P d j h b s else 0) +
          d a * P a b * ∑' s, powSum P d j h b s := by
      intro b
      split_ifs <;> ring
    rw [sum_congr rfl fun b _ => this b, sum_add_distrib, sum_ite_eq univ a,
      ite_eq_left (mem_univ a)]

omit [Fintype V] [LinearOrder V] in
lemma wp_mul_shift (P : V → V → ℝ) {q d : V → ℝ} (hd : ∀ a, 0 ≤ d a)
    (hq : ∀ a, q a = d a / (1 + d a)) (j a : V) : ∀ s : List V, (a :: s).getLast? = some j →
    wp (fun x y => d x * P x y) (a :: s) * (1 + d j) =
      wp (step P q) (a :: s) * shift ((a :: s).map d) := by
  intro s
  induction s generalizing a with
  | nil =>
    intro h
    obtain rfl : a = j := by simpa using h
    simp [shift]
  | cons b s ih =>
    intro h
    rw [List.getLast?_cons_cons] at h
    have h1 : d a = q a * (1 + d a) := by
      have : (1 : ℝ) + d a ≠ 0 := by have := hd a; positivity
      rw [hq, div_mul_cancel₀ _ this]
    have h2 : shift ((a :: b :: s).map d) = (1 + d a) * shift ((b :: s).map d) := by
      simp [shift]
    rw [wp_cons, wp_cons, h2, mul_assoc, ih b h]
    have e : step P q a b = q a * P a b := rfl
    rw [e]
    linear_combination (P a b * wp (step P q) (b :: s) * shift ((b :: s).map d)) * h1

/-- The entry of `M ^ m * (M + 1)⁻¹` is the signed sum over walks. -/
lemma entry_eq_tsum {P : V → V → ℝ} {q d : V → ℝ} {ρ : ℝ} (hw : Weights P q ρ)
    (hd : ∀ a, 0 ≤ d a) (hq : ∀ a, q a = d a / (1 + d a)) (M : Matrix V V ℝ)
    (hM : ∀ a b, M a b = d a * ((if a = b then 1 else 0) + P a b)) (i j : V) (m : ℕ) :
    ∃ X : Matrix V V ℝ, (M + 1) * X = 1 ∧ (M ^ m * X) i j = ∑' s, term P q d m i j s := by
  set x : V → V → ℝ := fun b a => ∑' s, res P q (fun _ => True) b a s with hx
  set X : Matrix V V ℝ := fun a b => x b a / (1 + d b) with hX
  have d1 : ∀ a, (1 : ℝ) + d a ≠ 0 := fun a => by have := hd a; positivity
  have inv : (M + 1) * X = 1 := by
    ext a b
    have h1 : x b a = (if a = b then 1 else 0) - q a * ∑ k, P a k * x b k := by
      have := hw.res_eq (fun _ => True) b a
      rw [mul_sum]
      simpa [step, mul_assoc] using this
    have h2 : ∑ k, M a k * X k b = d a * (X a b + ∑ k, P a k * X k b) := by
      have : ∀ k, M a k * X k b =
          (if a = k then d a * X k b else 0) + d a * (P a k * X k b) := by
        intro k
        rw [hM]
        split_ifs <;> ring
      rw [sum_congr rfl fun k _ => this k, sum_add_distrib, sum_ite_eq univ a,
        ite_eq_left (mem_univ a), ← mul_sum, mul_add]
    have h3 : ∑ k, P a k * X k b = (∑ k, P a k * x b k) / (1 + d b) := by
      rw [sum_div]
      exact sum_congr rfl fun k _ => by rw [hX]; ring
    have h4 : d a = q a * (1 + d a) := by rw [hq, div_mul_cancel₀ _ (d1 a)]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, h2, h3]
    have h5 : X a b = x b a / (1 + d b) := rfl
    rw [h5]
    set S := ∑ k, P a k * x b k with hS
    have h6 : d a * (x b a / (1 + d b) + S / (1 + d b)) + x b a / (1 + d b) =
        ((1 + d a) * (x b a + q a * S)) / (1 + d b) := by
      rw [← add_div, ← mul_div_assoc, ← add_div]
      congr 1
      linear_combination S * h4
    rw [h6, h1, sub_add_cancel, Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [mul_one, div_self (d1 _)]
    · rw [mul_zero, zero_div]
  refine ⟨X, inv, ?_⟩
  have CX : M * X = 1 - X := by
    rw [eq_sub_iff_add_eq, ← inv, Matrix.add_mul, Matrix.one_mul]
  have expand : ∀ k, M ^ k * X = (∑ h ∈ range k, (-1 : ℝ) ^ (k - 1 - h) • M ^ h) +
      (-1 : ℝ) ^ k • X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : M ^ (k + 1) * X = M ^ k - M ^ k * X := by
        rw [pow_succ, Matrix.mul_assoc, CX, Matrix.mul_sub, Matrix.mul_one]
      have h2 : ∑ h ∈ range k, (-1 : ℝ) ^ (k - h) • M ^ h =
          -∑ h ∈ range k, (-1 : ℝ) ^ (k - 1 - h) • M ^ h := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun h hh => ?_
        have : k - h = k - 1 - h + 1 := by
          have := mem_range.mp hh
          lia
        rw [this, pow_succ, mul_neg_one, neg_smul]
      rw [h1, ih, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul, h2,
        pow_succ, mul_neg_one, neg_smul]
      abel
  have pieces : ∀ h, Summable fun s => (-1 : ℝ) ^ (m - 1 - h) * powSum P d j h i s :=
    fun h => (summable_powSum P d j h i).mul_left _
  have sres := hw.summable_res (fun _ => True) j i
  set c : ℝ := (-1) ^ m / (1 + d j) with hc
  have lhs : (M ^ m * X) i j = ∑' s, ((∑ h ∈ range m, (-1 : ℝ) ^ (m - 1 - h) *
      powSum P d j h i s) + c * res P q (fun _ => True) j i s) := by
    rw [(summable_sum fun h _ => pieces h).tsum_add (sres.mul_left c),
      Summable.tsum_finsetSum fun h _ => pieces h, tsum_mul_left, expand, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply]
    congr 1
    · refine sum_congr rfl fun h _ => ?_
      rw [Matrix.smul_apply, pow_eq_tsum P d M hM, tsum_mul_left, smul_eq_mul]
    · rw [smul_eq_mul, hc]
      change (-1) ^ m * (x j i / (1 + d j)) = _
      ring
  rw [lhs]
  refine tsum_congr fun s => ?_
  unfold term res
  by_cases hlast : (i :: s).getLast? = some j
  swap
  · have : ∀ h, powSum P d j h i s = 0 := fun h => ite_eq_right fun c => hlast c.2
    simp [this, hlast]
  rw [ite_eq_left hlast, ite_eq_left ⟨fun _ _ => trivial, hlast⟩]
  have hsign : wp (fun x z => -step P q x z) (i :: s) =
      (-1) ^ s.length * wp (step P q) (i :: s) := wp_neg _ _ _
  rw [hsign]
  have part : ∑ h ∈ range m, (-1 : ℝ) ^ (m - 1 - h) * powSum P d j h i s =
      ∑ t ∈ range (m - s.length), (-1 : ℝ) ^ (m - s.length - 1 - t) *
        (wp (fun x y => d x * P x y) (i :: s) * hom ((i :: s).map d) t) := by
    have h1 : ∑ h ∈ range m, (-1 : ℝ) ^ (m - 1 - h) * powSum P d j h i s =
        ∑ h ∈ Ico s.length m, (-1 : ℝ) ^ (m - 1 - h) * powSum P d j h i s := by
      refine (sum_subset (fun h hh => mem_range.mpr (mem_Ico.mp hh).2) fun h hh hn => ?_).symm
      have h2 : ¬ s.length ≤ h := fun c => hn (mem_Ico.mpr ⟨c, mem_range.mp hh⟩)
      rw [powSum, ite_eq_right fun c => h2 c.1, mul_zero]
    rw [h1, sum_Ico_eq_sum_range]
    refine sum_congr rfl fun t _ => ?_
    rw [powSum, ite_eq_left ⟨Nat.le_add_right _ _, hlast⟩, Nat.add_sub_cancel_left,
      show m - 1 - (s.length + t) = m - s.length - 1 - t by lia]
  rw [part]
  have d1j := d1 j
  have hsh := wp_mul_shift P hd hq j i s hlast
  have hwp : wp (fun x y => d x * P x y) (i :: s) =
      wp (step P q) (i :: s) / (1 + d j) * shift ((i :: s).map d) := by
    rw [div_mul_eq_mul_div, eq_div_iff d1j]
    exact hsh
  by_cases hlt : s.length < m
  · rw [ite_eq_left hlt, beta]
    have h1 : ∑ t ∈ range (m - s.length), (-1 : ℝ) ^ (m - s.length - 1 - t) *
        (wp (fun x y => d x * P x y) (i :: s) * hom ((i :: s).map d) t) =
        wp (fun x y => d x * P x y) (i :: s) *
          ∑ t ∈ range (m - s.length), (-1) ^ (m - s.length - 1 - t) * hom ((i :: s).map d) t := by
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by ring
    have h2 : (-1 : ℝ) ^ m * (-1) ^ s.length = (-1) ^ (m - s.length) := by
      have e : (-1 : ℝ) ^ m = (-1) ^ (m - s.length) * (-1) ^ s.length := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le]
      have e2 : (-1 : ℝ) ^ s.length * (-1) ^ s.length = 1 := by
        rw [← mul_pow]; simp
      rw [e, mul_assoc, e2, mul_one]
    rw [h1, hwp, hc, ← h2]
    ring
  · rw [ite_eq_right hlt, show m - s.length = 0 by lia, range_zero, sum_empty, zero_add, hc]
    have h2 : (-1 : ℝ) ^ m * (-1) ^ s.length = (-1) ^ (s.length - m) := by
      have e : (-1 : ℝ) ^ s.length = (-1) ^ (s.length - m) * (-1) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (not_lt.mp hlt)]
      have e2 : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by
        rw [← mul_pow]; simp
      rw [e, mul_left_comm, e2, mul_one]
    rw [← h2]
    ring

/-! ## The theorem -/

/-- The normalized case: rows of `C` are dominant and the diagonal is ordered. -/
lemma normalized {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℝ) (hC : ∀ a b, 0 ≤ C a b)
    (hdom : ∀ a, ∑ b ∈ univ.erase a, C a b ≤ C a a)
    (hmono : Monotone fun a => C a a / (1 + C a a)) (i j : Fin n) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, (C + 1) * X = 1 ∧ 0 ≤ (C ^ (2 * n - 3) * X) i j := by
  set d : Fin n → ℝ := fun a => C a a with hd
  set q : Fin n → ℝ := fun a => d a / (1 + d a) with hq
  set P : Fin n → Fin n → ℝ := fun a b => if a = b then 0 else C a b / d a with hP
  have hd0 : ∀ a, 0 ≤ d a := fun a => hC a a
  have d1 : ∀ a, (0 : ℝ) < 1 + d a := fun a => by have := hd0 a; linarith
  have Pnn : ∀ a b, 0 ≤ P a b := by
    intro a b
    simp only [hP]
    split_ifs
    exacts [le_rfl, div_nonneg (hC a b) (hd0 a)]
  have row : ∀ a, ∑ b, P a b ≤ 1 := by
    intro a
    have h1 : ∑ b, P a b = (∑ b ∈ univ.erase a, C a b) / d a := by
      rw [← add_sum_erase univ _ (mem_univ a), sum_div]
      have : P a a = 0 := by simp [hP]
      rw [this, zero_add]
      exact sum_congr rfl fun b hb => by simp [hP, (ne_of_mem_erase hb).symm]
    rw [h1]
    exact div_le_one_of_le₀ (hdom a) (hd0 a)
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ _⟩
  set ρ := univ.sup' hne q with hρ
  have hw : Weights P q ρ :=
    { nonneg := Pnn
      row := row
      q0 := fun a => div_nonneg (hd0 a) (d1 a).le
      le := fun a => le_sup' q (mem_univ a)
      lt := (sup'_lt_iff hne).mpr fun a _ => (div_lt_one (d1 a)).mpr (by linarith)
      rho0 := (div_nonneg (hd0 i) (d1 i).le).trans (le_sup' q (mem_univ i)) }
  have hM : ∀ a b, C a b = d a * ((if a = b then 1 else 0) + P a b) := by
    intro a b
    rcases eq_or_ne a b with rfl | hab
    · simp [hP, hd]
    simp only [hP, ite_eq_right hab, zero_add]
    rcases eq_or_ne (d a) 0 with h0 | h0
    · have h1 : C a b ≤ 0 := by
        refine le_trans ?_ (h0 ▸ hdom a : ∑ b ∈ univ.erase a, C a b ≤ 0)
        exact single_le_sum (fun c _ => hC a c) (mem_erase.mpr ⟨hab.symm, mem_univ _⟩)
      rw [h0, zero_mul]
      exact le_antisymm h1 (hC a b)
    · rw [mul_div_cancel₀ _ h0]
  obtain ⟨X, h1, h2⟩ := entry_eq_tsum hw hd0 (fun _ => rfl) C hM i j (2 * n - 3)
  refine ⟨X, h1, h2 ▸ (tsum_term_nonneg hw hd0 (fun _ => rfl) hmono ?_ i j).2⟩
  rw [Fintype.card_fin]; lia

/-- **Powers of diagonally dominant matrices.** Let `A` be an entrywise nonnegative matrix of order
`n ≥ 2` whose positive diagonal similarity `diag s⁻¹ * A * diag s` is row diagonally dominant.
Then `A ^ (2 * n - 3) * (A + u • 1)⁻¹` is entrywise nonnegative for every `u > 0`. -/
theorem dominant_power_resolvent_nonneg {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hdom : ∀ i, ∑ j ∈ univ.erase i, A i j * s j ≤ A i i * s i) (u : ℝ) (hu : 0 < u)
    (i j : Fin n) : 0 ≤ (A ^ (2 * n - 3) * (A + u • 1)⁻¹) i j := by
  set σ : Equiv.Perm (Fin n) := Tuple.sort fun a => (A a a / u) / (1 + A a a / u) with hσ
  set C : Matrix (Fin n) (Fin n) ℝ :=
    fun a b => A (σ a) (σ b) * s (σ b) / (s (σ a) * u) with hC
  have hu' := hu.ne'
  have hsn : ∀ a, s a ≠ 0 := fun a => (hs a).ne'
  have diag : ∀ a, C a a = A (σ a) (σ a) / u := by
    intro a
    rw [hC]
    field_simp [hsn (σ a)]
  have Cnn : ∀ a b, 0 ≤ C a b := fun a b =>
    div_nonneg (mul_nonneg (hA _ _) (hs _).le) (mul_pos (hs _) hu).le
  have Cdom : ∀ a, ∑ b ∈ univ.erase a, C a b ≤ C a a := by
    intro a
    have h1 : ∑ b ∈ univ.erase a, A (σ a) (σ b) * s (σ b) =
        ∑ k ∈ univ.erase (σ a), A (σ a) k * s k := by
      refine sum_equiv σ (fun b => by simp) fun _ _ => rfl
    have h2 : ∑ b ∈ univ.erase a, C a b =
        (∑ b ∈ univ.erase a, A (σ a) (σ b) * s (σ b)) / (s (σ a) * u) := by
      rw [sum_div]
    have h3 : C a a = A (σ a) (σ a) * s (σ a) / (s (σ a) * u) := rfl
    rw [h2, h3, h1]
    exact div_le_div_of_nonneg_right (hdom _) (mul_pos (hs _) hu).le
  have hmono : Monotone fun a => C a a / (1 + C a a) := by
    have h := Tuple.monotone_sort fun a => (A a a / u) / (1 + A a a / u)
    rw [← hσ] at h
    intro a b hab
    simpa only [diag, Function.comp] using h hab
  obtain ⟨X, hX, hnn⟩ := normalized hn C Cnn Cdom hmono (σ.symm i) (σ.symm j)
  set Y : Matrix (Fin n) (Fin n) ℝ :=
    fun a b => s a * X (σ.symm a) (σ.symm b) / (s b * u) with hY
  -- transport back to `A`
  have entry : ∀ a b, A a b = u * s a * C (σ.symm a) (σ.symm b) / s b := by
    intro a b
    simp only [hC, Equiv.apply_symm_apply]
    field_simp [hsn a, hsn b]
  have sum_symm : ∀ f : Fin n → ℝ, ∑ k, f (σ.symm k) = ∑ k, f k := fun f =>
    Equiv.sum_comp σ.symm f
  have pow : ∀ k a b, (A ^ k) a b = u ^ k * s a * (C ^ k) (σ.symm a) (σ.symm b) / s b := by
    intro k
    induction k with
    | zero =>
      intro a b
      rcases eq_or_ne a b with rfl | hab
      · simp [hsn a]
      · simp [hab]
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply, pow_succ (M := Matrix (Fin n) (Fin n) ℝ), Matrix.mul_apply,
        ← sum_symm (fun c => (C ^ k) (σ.symm a) c * C c (σ.symm b)), mul_sum, sum_div]
      refine sum_congr rfl fun c _ => ?_
      rw [ih, entry c b]
      field_simp [hsn b, hsn c]
      ring
  have right : (A + u • 1) * Y = 1 := by
    ext a b
    have h1 : ∑ k, (A + u • (1 : Matrix (Fin n) (Fin n) ℝ)) a k * Y k b =
        s a / s b * ∑ k, (C + 1) (σ.symm a) k * X k (σ.symm b) := by
      rw [← sum_symm (fun k => (C + 1) (σ.symm a) k * X k (σ.symm b)), mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have h2 : (1 : Matrix (Fin n) (Fin n) ℝ) (σ.symm a) (σ.symm k) =
          (1 : Matrix (Fin n) (Fin n) ℝ) a k := by
        simp [Matrix.one_apply]
      have h3 : u • (1 : Matrix (Fin n) (Fin n) ℝ) a k =
          u * s a * (1 : Matrix (Fin n) (Fin n) ℝ) a k / s k := by
        rcases eq_or_ne a k with rfl | hak
        · rw [Matrix.one_apply_eq, smul_eq_mul]
          field_simp [hsn a]
        · simp [hak]
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, h2, h3, entry a k]
      simp only [hY]
      field_simp [hsn b, hsn k]
    rw [Matrix.mul_apply, h1, ← Matrix.mul_apply, hX]
    rcases eq_or_ne a b with rfl | hab
    · simp [hsn a]
    · simp [hab]
  rw [Matrix.inv_eq_right_inv right, Matrix.mul_apply]
  have h1 : ∀ k, (A ^ (2 * n - 3)) i k * Y k j =
      u ^ (2 * n - 3) * s i / (s j * u) *
        ((C ^ (2 * n - 3)) (σ.symm i) (σ.symm k) * X (σ.symm k) (σ.symm j)) := by
    intro k
    rw [pow]
    simp only [hY]
    field_simp [hsn j, hsn k]
  rw [sum_congr rfl fun k _ => h1 k, ← mul_sum,
    sum_symm (fun k => (C ^ (2 * n - 3)) (σ.symm i) k * X k (σ.symm j)), ← Matrix.mul_apply]
  exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hu.le _) (hs i).le)
    (mul_pos (hs j) hu).le) hnn

end

end DiagonallyDominantPowers

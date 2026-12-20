import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# The Hegyvári–Hennecart–Plagne bounded-gap threshold

Formalization of `results/hhp-restricted-sumset-gaps`. Let `k(h)` be the maximum, over sets
`A` of positive integers with `hA` cofinite, of the least `k ≥ 1` such that `k × A` (sums of
exactly `k` distinct members) has bounded gaps.

* `exists_basis_exact_order_unbounded_gaps` (unconditional): for `h ≥ 5` one basis `A` of
  least ordinary order exactly `h` such that `k × A` has unbounded gaps for every
  `k ≤ 2^(2^(h-5)+h-5)`. This is the repository's block construction with mixed-radix
  denominations, proved in full.
* `boundedGaps_of_progression` (unconditional): the fixed-set padding step.
* `kHHP_bounds`, `kHHP_tendsto`: the explicit bounds
  `2^(2^(h-5)+h-5) + 1 ≤ k(h) ≤ exp(C' 2^h h log(2h))` and
  `log log k(h) / h → log 2`, assuming the two external inputs `HHPDensityTheorem`
  (published Hegyvári–Hennecart–Plagne density theorem) and `GaoRobustProgression C` (Gao's robust
  progression theorem from an unrefereed manuscript, case of no deletions) as explicit hypotheses.
-/

namespace HHPRestrictedSumsetGaps

open Finset

/-! ## Mixed-radix denominations -/

/-- The digit denominations of a radix list `u :: rs`: the multiples `a * rs.prod`,
`0 ≤ a < u`, followed recursively by the denominations of `rs`. -/
def digitSet : List ℕ → Finset ℕ
  | [] => ∅
  | u :: rs => (range u).image (· * rs.prod) ∪ digitSet rs

lemma prod_pos_of_pos : ∀ rs : List ℕ, (∀ u ∈ rs, 0 < u) → 0 < rs.prod
  | [], _ => by simp
  | u :: rs, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h u (by simp)) (prod_pos_of_pos rs (fun v hv => h v (by simp [hv])))

lemma digitSet_le : ∀ (rs : List ℕ), (∀ u ∈ rs, 0 < u) → ∀ c ∈ digitSet rs, c ≤ rs.prod
  | [], _, c, hc => by simp [digitSet] at hc
  | u :: rs, h, c, hc => by
    have hp := prod_pos_of_pos rs (fun v hv => h v (by simp [hv]))
    have hu : 0 < u := h u (by simp)
    simp only [digitSet, mem_union, mem_image, mem_range] at hc
    simp only [List.prod_cons]
    rcases hc with ⟨a, ha, rfl⟩ | hc
    · exact Nat.mul_le_mul_right _ ha.le
    · have := digitSet_le rs (fun v hv => h v (by simp [hv])) c hc
      calc c ≤ rs.prod := this
        _ ≤ u * rs.prod := Nat.le_mul_of_pos_left _ hu

/-- Mixed-radix representation: every `r < rs.prod` is a sum of at most `rs.length`
denominations, one per place. -/
lemma digit_repr : ∀ (rs : List ℕ), (∀ u ∈ rs, 0 < u) → ∀ r < rs.prod,
    ∃ l : List ℕ, l.length ≤ rs.length ∧ (∀ c ∈ l, c ∈ digitSet rs) ∧ l.sum = r
  | [], _, r, hr => ⟨[], by simp, by simp, by simp at hr; simp [hr]⟩
  | u :: rs, h, r, hr => by
    have hp := prod_pos_of_pos rs (fun v hv => h v (by simp [hv]))
    simp only [List.prod_cons] at hr
    obtain ⟨l, hl, hlD, hls⟩ :=
      digit_repr rs (fun v hv => h v (by simp [hv])) (r % rs.prod) (Nat.mod_lt _ hp)
    refine ⟨(r / rs.prod * rs.prod) :: l, by simp; omega, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      simp only [digitSet, mem_union, mem_image, mem_range]
      rcases hc with rfl | hc
      · left
        exact ⟨r / rs.prod, (Nat.div_lt_iff_lt_mul hp).2 hr, rfl⟩
      · right; exact hlD c hc
    · simp [hls, Nat.div_add_mod']

lemma two_mul_sum_image_le (u p : ℕ) :
    2 * ((range u).image (· * p)).sum id ≤ u * (u - 1) * p := by
  have h1 : ((range u).image (· * p)).sum id ≤ ∑ a ∈ range u, a * p :=
    sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have h2 : (∑ a ∈ range u, a * p) * 2 = u * (u - 1) * p := by
    rw [← sum_mul, mul_assoc, mul_comm p 2, ← mul_assoc, sum_range_id_mul_two]
  omega

lemma two_mul_weight_step (u : ℕ) (rs : List ℕ) :
    2 * (digitSet (u :: rs)).sum id ≤ u * (u - 1) * rs.prod + 2 * (digitSet rs).sum id := by
  have h : ((range u).image (· * rs.prod) ∪ digitSet rs).sum id
      + ((range u).image (· * rs.prod) ∩ digitSet rs).sum id
      = ((range u).image (· * rs.prod)).sum id + (digitSet rs).sum id := sum_union_inter
  have := two_mul_sum_image_le u rs.prod
  simp only [digitSet]
  omega

/-- The tail radices `2^(c+1), 2^(2c+1), 2^(4c+1), …` (`n` of them). -/
def tailRadices : ℕ → ℕ → List ℕ
  | _, 0 => []
  | c, n + 1 => 2 ^ (c + 1) :: tailRadices (2 * c) n

lemma tailRadices_pos : ∀ (c n : ℕ), ∀ u ∈ tailRadices c n, 0 < u
  | _, 0, u, hu => by simp [tailRadices] at hu
  | c, n + 1, u, hu => by
    simp only [tailRadices, List.mem_cons] at hu
    rcases hu with rfl | hu
    · positivity
    · exact tailRadices_pos (2 * c) n u hu

lemma tailRadices_prod : ∀ (c n : ℕ),
    (tailRadices c n).prod * 2 ^ c = 2 ^ (c * 2 ^ n + n)
  | c, 0 => by simp [tailRadices]
  | c, n + 1 => by
    have ih := tailRadices_prod (2 * c) n
    simp only [tailRadices, List.prod_cons]
    calc 2 ^ (c + 1) * (tailRadices (2 * c) n).prod * 2 ^ c
        = 2 * ((tailRadices (2 * c) n).prod * 2 ^ (2 * c)) := by ring
      _ = 2 * 2 ^ (2 * c * 2 ^ n + n) := by rw [ih]
      _ = 2 ^ (c * 2 ^ (n + 1) + (n + 1)) := by ring

lemma tailRadices_weight : ∀ (c n : ℕ),
    2 * (digitSet (tailRadices c (n + 1))).sum id
      < 2 * 2 ^ (c + 1) * (tailRadices c (n + 1)).prod
  | c, 0 => by
    have h := two_mul_weight_step (2 ^ (c + 1)) []
    have hrw : tailRadices c (0 + 1) = [2 ^ (c + 1)] := rfl
    have hp : ([2 ^ (c + 1)] : List ℕ).prod = 2 ^ (c + 1) := by simp
    have h0 : (digitSet ([] : List ℕ)).sum id = 0 := rfl
    have h1 : ([] : List ℕ).prod = 1 := rfl
    rw [hrw, hp]
    rw [h0, h1] at h
    have hu : 1 ≤ 2 ^ (c + 1) := Nat.one_le_two_pow
    have : 2 ^ (c + 1) * (2 ^ (c + 1) - 1) < 2 * 2 ^ (c + 1) * 2 ^ (c + 1) := by
      have : 2 ^ (c + 1) - 1 < 2 ^ (c + 1) := by omega
      nlinarith
    omega
  | c, n + 1 => by
    have ih := tailRadices_weight (2 * c) n
    have h := two_mul_weight_step (2 ^ (c + 1)) (tailRadices (2 * c) (n + 1))
    set p := (tailRadices (2 * c) (n + 1)).prod
    set W := (digitSet (tailRadices (2 * c) (n + 1))).sum id
    have hrw : tailRadices c (n + 2) = 2 ^ (c + 1) :: tailRadices (2 * c) (n + 1) := rfl
    rw [hrw, List.prod_cons]
    have hsq : 2 * 2 ^ (2 * c + 1) = 2 ^ (c + 1) * 2 ^ (c + 1) := by ring
    set u := 2 ^ (c + 1)
    have hu : 1 ≤ u := Nat.one_le_two_pow
    have h3 : u * (u - 1) * p ≤ u * u * p := by
      apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
    have h4 : 2 * W < u * u * p := by rw [← hsq]; linarith
    calc 2 * (digitSet (u :: tailRadices (2 * c) (n + 1))).sum id
        ≤ u * (u - 1) * p + 2 * W := h
      _ < u * u * p + u * u * p := by omega
      _ = 2 * u * (u * p) := by ring

/-- The radix list `[4, 4, 8, 32, 512, …]` of length `m + 1` used at order `h = m + 5`. -/
def radices (m : ℕ) : List ℕ := 4 :: tailRadices 1 m

lemma radices_pos (m : ℕ) : ∀ u ∈ radices m, 0 < u := by
  intro u hu
  simp only [radices, List.mem_cons] at hu
  rcases hu with rfl | hu
  · norm_num
  · exact tailRadices_pos 1 m u hu

lemma radices_length (m : ℕ) : (radices m).length = m + 1 := by
  have : ∀ c n, (tailRadices c n).length = n := by
    intro c n
    induction n generalizing c with
    | zero => rfl
    | succ n ih => simp [tailRadices, ih]
  simp [radices, this]

/-- The top denomination `P = 2^(2^m + m + 1)`, i.e. `P_d` with `d = h - 4 = m + 1`. -/
lemma radices_prod (m : ℕ) : (radices m).prod = 2 ^ (2 ^ m + m + 1) := by
  have h := tailRadices_prod 1 m
  simp only [radices, List.prod_cons]
  have : (tailRadices 1 m).prod * 2 = 2 ^ (2 ^ m + m) := by simpa using h
  calc 4 * (tailRadices 1 m).prod = 2 * ((tailRadices 1 m).prod * 2) := by ring
    _ = 2 * 2 ^ (2 ^ m + m) := by rw [this]
    _ = 2 ^ (2 ^ m + m + 1) := by ring

lemma radices_weight (m : ℕ) : 2 * (digitSet (radices m)).sum id < 5 * (radices m).prod := by
  have h := two_mul_weight_step 4 (tailRadices 1 m)
  simp only [radices, List.prod_cons]
  have hp := prod_pos_of_pos _ (tailRadices_pos 1 m)
  rcases m with _ | m
  · simp [tailRadices, digitSet] at h ⊢
    omega
  · have := tailRadices_weight 1 m
    norm_num at this h ⊢
    omega

/-! ## Sumsets, cofiniteness and bounded gaps -/

/-- `hA`: sums of exactly `h` members of `A`, repetition allowed. -/
def hFoldSums (h : ℕ) (A : Set ℕ) : Set ℕ :=
  {n | ∃ l : List ℕ, l.length = h ∧ (∀ a ∈ l, a ∈ A) ∧ l.sum = n}

/-- `k × A`: sums of exactly `k` distinct members of `A`. -/
def distinctSums (k : ℕ) (A : Set ℕ) : Set ℕ :=
  {n | ∃ s : Finset ℕ, (↑s : Set ℕ) ⊆ A ∧ s.card = k ∧ s.sum id = n}

/-- `R_K(A)`: sums of at most `K` distinct members of `A` (the empty sum included). -/
def restrictedSums (K : ℕ) (A : Set ℕ) : Set ℕ :=
  {n | ∃ s : Finset ℕ, (↑s : Set ℕ) ⊆ A ∧ s.card ≤ K ∧ s.sum id = n}

/-- A set of naturals is cofinite if it contains every sufficiently large integer. -/
def IsCofinite (S : Set ℕ) : Prop := ∃ N, ∀ n, N ≤ n → n ∈ S

/-- Bounded gaps: every sufficiently late interval of some fixed length `L` meets `S`. -/
def HasBoundedGaps (S : Set ℕ) : Prop :=
  ∃ L N : ℕ, ∀ y, N ≤ y → ∃ m ∈ S, y ≤ m ∧ m < y + L

/-- `A` is a basis of order `h` in the sense of the source: `A` consists of positive
integers and `hA` is cofinite. -/
def IsBasisOfOrder (h : ℕ) (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 0 < a) ∧ IsCofinite (hFoldSums h A)

/-! ## The block construction (with `0` allowed), for abstract denominations -/

section Blocks

variable (h P : ℕ) (D : Finset ℕ)

/-- The scales `x₀ = h`, `x_{n+1} = 4 P x_n² + h x_n`. -/
def scale : ℕ → ℕ
  | 0 => h
  | n + 1 => 4 * P * scale n ^ 2 + h * scale n

/-- Block `n`: `x_n + ({0, …, X_n - 1} ∪ X_n D)` with `X_n = x_n²`. -/
def block (n : ℕ) : Set ℕ :=
  {a | scale h P n ≤ a ∧ a < scale h P n + scale h P n ^ 2} ∪
    {a | ∃ c ∈ D, a = scale h P n + c * scale h P n ^ 2}

/-- `A₀ = {0} ∪ ⋃ₙ block n`. -/
def A0 : Set ℕ := {0} ∪ ⋃ n, block h P D n

variable {h P D}

lemma scale_succ_gt (hh : 1 ≤ h) (hP : 1 ≤ P) (n : ℕ) :
    scale h P n + P * scale h P n ^ 2 < scale h P (n + 1) := by
  have hx : 1 ≤ scale h P n := by
    induction n with
    | zero => simpa [scale] using hh
    | succ n ih =>
      simp only [scale]
      nlinarith
  simp only [scale]
  have : 1 ≤ scale h P n ^ 2 := Nat.one_le_pow _ _ hx
  nlinarith

lemma scale_ge (hh : 1 ≤ h) (hP : 1 ≤ P) (n : ℕ) : h + n ≤ scale h P n := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    have := scale_succ_gt hh hP n
    omega

lemma scale_strictMono (hh : 1 ≤ h) (hP : 1 ≤ P) : StrictMono (scale h P) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := scale_succ_gt hh hP n
  omega

lemma block_bounds (hP : ∀ c ∈ D, c ≤ P) (hP1 : 1 ≤ P) {n a : ℕ} (ha : a ∈ block h P D n) :
    scale h P n ≤ a ∧ a ≤ scale h P n + P * scale h P n ^ 2 := by
  rcases ha with ⟨h1, h2⟩ | ⟨c, hc, rfl⟩
  · refine ⟨h1, ?_⟩
    have : scale h P n ^ 2 ≤ P * scale h P n ^ 2 := Nat.le_mul_of_pos_left _ hP1
    omega
  · exact ⟨Nat.le_add_right _ _, by have := hP c hc; nlinarith⟩

/-- Every member of `A₀` below `x_{n+1}` is either below `x_n + X_n` or a special
term `x_n + c X_n` with `c ∈ D`. -/
lemma A0_small_or_special (hh : 1 ≤ h) (hP : ∀ c ∈ D, c ≤ P) (hP1 : 1 ≤ P) {n a : ℕ}
    (ha : a ∈ A0 h P D) (hlt : a < scale h P (n + 1)) :
    a < scale h P n + scale h P n ^ 2 ∨ ∃ c ∈ D, a = scale h P n + c * scale h P n ^ 2 := by
  have hX : 0 < scale h P n ^ 2 := by
    have := scale_ge hh hP1 n
    have : 0 < scale h P n := by omega
    positivity
  rcases ha with ha | ha
  · left; simp only [Set.mem_singleton_iff] at ha; omega
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
    have hb := block_bounds hP hP1 hm
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · left
      have h1 := scale_succ_gt hh hP1 m
      have h2 : scale h P (m + 1) ≤ scale h P n :=
        (scale_strictMono hh hP1).monotone (by omega)
      omega
    · rcases hm with ⟨_, h2⟩ | hm
      · left; exact h2
      · right; exact hm
    · exfalso
      have h2 : scale h P (n + 1) ≤ scale h P m :=
        (scale_strictMono hh hP1).monotone (by omega)
      omega

/-- The distinct-sum bound: a sum of distinct members of `A₀`, all below `x_{n+1}`, is at
most `|s| (x_n + X_n) + S X_n` where `S` is the total weight of `D`. -/
lemma distinct_sum_bound (hh : 1 ≤ h) (hP : ∀ c ∈ D, c ≤ P) (hP1 : 1 ≤ P) (n : ℕ)
    (s : Finset ℕ) (hs : (↑s : Set ℕ) ⊆ A0 h P D) (hlt : ∀ a ∈ s, a < scale h P (n + 1)) :
    s.sum id ≤ s.card * (scale h P n + scale h P n ^ 2) + D.sum id * scale h P n ^ 2 := by
  set x := scale h P n
  set X := scale h P n ^ 2
  have hX : 0 < X := by
    have := scale_ge hh hP1 n
    have : 0 < scale h P n := by omega
    positivity
  classical
  have key : ∀ a ∈ s, a < x + X ∨ ∃ c ∈ D, a = x + c * X :=
    fun a ha => A0_small_or_special hh hP hP1 (hs ha) (hlt a ha)
  let ψ : ℕ → ℕ := fun a => if a < x + X then 0 else (a - x) / X
  have hpt : ∀ a ∈ s, a ≤ (x + X) + ψ a * X := by
    intro a ha
    rcases key a ha with h1 | ⟨c, hc, rfl⟩
    · simp only [ψ]; split_ifs; omega
    · simp only [ψ]
      split_ifs with h2
      · omega
      · rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hX]; omega
  have hψ : ∑ a ∈ s, ψ a ≤ D.sum id := by
    have e1 : ∑ a ∈ s, ψ a = ∑ a ∈ s.filter (fun a => ¬ a < x + X), (a - x) / X := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      simp only [ψ]; split_ifs <;> rfl
    rw [e1]
    set T := s.filter (fun a => ¬ a < x + X)
    have hspec : ∀ a ∈ T, ∃ c ∈ D, a = x + c * X := by
      intro a ha
      rw [mem_filter] at ha
      rcases key a ha.1 with h1 | h1
      · exact absurd h1 ha.2
      · exact h1
    have hval : ∀ a ∈ T, a = x + (a - x) / X * X := by
      intro a ha
      obtain ⟨c, _, rfl⟩ := hspec a ha
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hX]
    have hinj : ∀ a ∈ T, ∀ b ∈ T, (a - x) / X = (b - x) / X → a = b := by
      intro a ha b hb hab
      rw [hval a ha, hval b hb, hab]
    have e2 : ∑ a ∈ T, (a - x) / X = ∑ c ∈ T.image (fun a => (a - x) / X), id c := by
      rw [sum_image hinj]; rfl
    rw [e2]
    apply sum_le_sum_of_subset
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hc
    obtain ⟨c, hcD, rfl⟩ := hspec a ha
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hX]
    exact hcD
  calc s.sum id = ∑ a ∈ s, a := rfl
    _ ≤ ∑ a ∈ s, ((x + X) + ψ a * X) := sum_le_sum hpt
    _ = s.card * (x + X) + (∑ a ∈ s, ψ a) * X := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, sum_mul]
    _ ≤ s.card * (x + X) + D.sum id * X := by
      have := Nat.mul_le_mul_right X hψ; omega

/-- On one basis, every exact arity `k` with `2k ≤ P` has unbounded gaps: just before each
scale `x_{n+1}` the sumset `k × A₀` misses an interval whose length tends to infinity. -/
theorem A0_not_boundedGaps (hh : 1 ≤ h) (hP : ∀ c ∈ D, c ≤ P) (hP1 : 1 ≤ P)
    (hS : 2 * D.sum id < 7 * P) (k : ℕ) (hk : 2 * k ≤ P) :
    ¬ HasBoundedGaps (distinctSums k (A0 h P D)) := by
  rintro ⟨L, N, hBG⟩
  have hxn := scale_ge hh hP1 (N + k + L + 1)
  have hnext : scale h P (N + k + L + 1 + 1) =
      4 * P * scale h P (N + k + L + 1) ^ 2 + h * scale h P (N + k + L + 1) := rfl
  set x := scale h P (N + k + L + 1) with hx
  set S := D.sum id with hSdef
  have hkS : k + S + 1 ≤ 4 * P := by omega
  have hyL : max N (k * x + (k + S) * x ^ 2 + 1) + L ≤ scale h P (N + k + L + 1 + 1) := by
    rw [hnext]
    have h1 : (k + S + 1) * x ^ 2 ≤ 4 * P * x ^ 2 := Nat.mul_le_mul_right _ hkS
    have h2 : (k + L + 1) * x ≤ x ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    have h3 : x ≤ h * x := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : k * x + (k + S) * x ^ 2 + 1 + L ≤ 4 * P * x ^ 2 + h * x := by nlinarith
    omega
  obtain ⟨m, ⟨s, hsA, hcard, hsum⟩, hym, hmy⟩ := hBG _ (le_max_left N (k * x + (k + S) * x ^ 2 + 1))
  by_cases hall : ∀ a ∈ s, a < scale h P (N + k + L + 1 + 1)
  · have hb : s.sum id ≤ k * (x + x ^ 2) + S * x ^ 2 := by
      have := distinct_sum_bound hh hP hP1 (N + k + L + 1) s hsA hall
      rw [hcard] at this; exact this
    have : k * (x + x ^ 2) + S * x ^ 2 = k * x + (k + S) * x ^ 2 := by ring
    omega
  · push Not at hall
    obtain ⟨a, ha, hle⟩ := hall
    have : a ≤ s.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha
    omega

lemma exists_scale_interval (hh : 1 ≤ h) (hP1 : 1 ≤ P) (m : ℕ) (hm : h ≤ m) :
    ∃ n, scale h P n ≤ m ∧ m < scale h P (n + 1) := by
  classical
  have hex : ∃ n, m < scale h P (n + 1) := ⟨m, by have := scale_ge hh hP1 (m + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h0 : Nat.find hex with _ | n'
  · simpa [scale] using hm
  · have := Nat.find_min hex (show n' < Nat.find hex by omega)
    push Not at this
    exact this

lemma sum_map_affine (x X : ℕ) : ∀ l : List ℕ,
    (l.map (fun c => x + c * X)).sum = l.length * x + l.sum * X
  | [] => by simp
  | c :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_affine x X l]
    ring

lemma sum_replicate_nat (n a : ℕ) : (List.replicate n a).sum = n * a := by
  rw [List.sum_replicate, smul_eq_mul]

/-- Cofiniteness: every integer `m ≥ h` is a sum of exactly `h` members of `A₀`. -/
theorem A0_hFoldSums (hh : 1 ≤ h) (hP1 : 1 ≤ P)
    (hrep : ∀ t < 4 * P, ∃ l : List ℕ, l.length ≤ h - 1 ∧ (∀ c ∈ l, c ∈ D) ∧ l.sum = t)
    (m : ℕ) (hm : h ≤ m) : m ∈ hFoldSums h (A0 h P D) := by
  obtain ⟨n, hn0, hn1⟩ := exists_scale_interval hh hP1 m hm
  have hxh := scale_ge hh hP1 n
  have hnext : scale h P (n + 1) = 4 * P * scale h P n ^ 2 + h * scale h P n := rfl
  set x := scale h P n with hx
  have hxpos : 0 < x := by omega
  have hX : 0 < x ^ 2 := by positivity
  have mem_block : ∀ a, a ∈ block h P D n → a ∈ A0 h P D :=
    fun a ha => Or.inr (Set.mem_iUnion.2 ⟨n, ha⟩)
  have zero_mem : (0 : ℕ) ∈ A0 h P D := Or.inl rfl
  by_cases hcase : m < h * x
  · refine ⟨m :: List.replicate (h - 1) 0, by simp; omega, ?_, by simp⟩
    intro a ha
    simp only [List.mem_cons, List.mem_replicate] at ha
    rcases ha with rfl | ⟨_, rfl⟩
    · apply mem_block
      left
      show x ≤ _ ∧ _ < x + x ^ 2
      refine ⟨hn0, ?_⟩
      have : (h - 1) * x ≤ x ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
      have : h * x = (h - 1) * x + x := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · exact zero_mem
  · push Not at hcase
    have hr : m - h * x < 4 * P * x ^ 2 := by omega
    have ht : (m - h * x) / x ^ 2 < 4 * P := (Nat.div_lt_iff_lt_mul hX).2 hr
    obtain ⟨l, hl, hlD, hls⟩ := hrep _ ht
    refine ⟨l.map (fun c => x + c * x ^ 2) ++
      (x + (m - h * x) % x ^ 2) :: List.replicate (h - 1 - l.length) x, ?_, ?_, ?_⟩
    · simp; omega
    · intro a ha
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_replicate] at ha
      apply mem_block
      rcases ha with ⟨c, hc, rfl⟩ | rfl | ⟨_, rfl⟩
      · right; exact ⟨c, hlD c hc, rfl⟩
      · left
        show x ≤ x + (m - h * x) % x ^ 2 ∧ x + (m - h * x) % x ^ 2 < x + x ^ 2
        exact ⟨Nat.le_add_right _ _, by have := Nat.mod_lt (m - h * x) hX; omega⟩
      · left
        show x ≤ x ∧ x < x + x ^ 2
        exact ⟨le_refl _, by omega⟩
    · rw [List.sum_append, List.sum_cons, sum_map_affine, sum_replicate_nat, hls]
      have e1 : l.length * x + (h - 1 - l.length) * x + x = h * x := by
        have e : l.length + (h - 1 - l.length) + 1 = h := by omega
        calc l.length * x + (h - 1 - l.length) * x + x
            = (l.length + (h - 1 - l.length) + 1) * x := by ring
          _ = h * x := by rw [e]
      have e2 := Nat.div_add_mod' (m - h * x) (x ^ 2)
      omega

end Blocks

/-! ## Translating to a set of positive integers -/

/-- The translate `A + 1`. -/
def shift (A : Set ℕ) : Set ℕ := (· + 1) '' A

lemma shift_pos (A : Set ℕ) : ∀ a ∈ shift A, 0 < a := by
  rintro a ⟨b, _, rfl⟩; exact Nat.succ_pos b

lemma sum_map_succ : ∀ l : List ℕ, (l.map (· + 1)).sum = l.sum + l.length
  | [] => by simp
  | c :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_succ l]
    ring

lemma shift_hFoldSums {h n : ℕ} {A : Set ℕ} (hn : n ∈ hFoldSums h A) :
    n + h ∈ hFoldSums h (shift A) := by
  obtain ⟨l, hl, hlA, rfl⟩ := hn
  refine ⟨l.map (· + 1), by simp [hl], ?_, by rw [sum_map_succ, hl]⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact ⟨b, hlA b hb, rfl⟩

lemma shift_distinctSums {k n : ℕ} {A : Set ℕ} (hn : n ∈ distinctSums k (shift A)) :
    k ≤ n ∧ n - k ∈ distinctSums k A := by
  classical
  obtain ⟨s, hsA, hcard, rfl⟩ := hn
  have hpos : ∀ a ∈ s, 1 ≤ a := fun a ha => shift_pos A a (hsA ha)
  have hinj : ∀ a ∈ s, ∀ b ∈ s, a - 1 = b - 1 → a = b := by
    intro a ha b hb hab
    have := hpos a ha; have := hpos b hb; omega
  have hsum : s.sum id = ∑ a ∈ s, (a - 1) + s.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    apply sum_congr rfl
    intro a ha; have := hpos a ha; simp only [id]; omega
  refine ⟨by rw [hsum, hcard]; omega, s.image (· - 1), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.1 (Finset.mem_coe.1 hb)
    obtain ⟨c, hc, rfl⟩ := hsA ha
    simpa using hc
  · rw [card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab), hcard]
  · rw [sum_image hinj, hsum, hcard, Nat.add_sub_cancel]; rfl

lemma boundedGaps_of_shift {k : ℕ} {A : Set ℕ}
    (h : HasBoundedGaps (distinctSums k (shift A))) : HasBoundedGaps (distinctSums k A) := by
  obtain ⟨L, N, hB⟩ := h
  refine ⟨L, N, fun y hy => ?_⟩
  obtain ⟨m, hm, h1, h2⟩ := hB (y + k) (by omega)
  obtain ⟨hk, hm'⟩ := shift_distinctSums hm
  exact ⟨m - k, hm', by omega, by omega⟩

/-! ## Minimum number of denominations for `4P - 1` -/

/-- Number of nonzero mixed-radix digits of `n` (for `n < rs.prod`). -/
def nz : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _ :: rs, n => (if n / rs.prod = 0 then 0 else 1) + nz rs (n % rs.prod)

lemma nz_zero : ∀ rs : List ℕ, nz rs 0 = 0
  | [] => rfl
  | _ :: rs => by simp [nz, nz_zero rs]

lemma digitSet_lt : ∀ (rs : List ℕ), (∀ u ∈ rs, 0 < u) → ∀ c ∈ digitSet rs, c < rs.prod
  | [], _, c, hc => by simp [digitSet] at hc
  | u :: rs, h, c, hc => by
    have hp := prod_pos_of_pos rs (fun v hv => h v (by simp [hv]))
    have hu : 0 < u := h u (by simp)
    simp only [digitSet, mem_union, mem_image, mem_range] at hc
    simp only [List.prod_cons]
    rcases hc with ⟨a, ha, rfl⟩ | hc
    · exact Nat.mul_lt_mul_of_pos_right ha hp
    · have := digitSet_lt rs (fun v hv => h v (by simp [hv])) c hc
      calc c < rs.prod := this
        _ ≤ u * rs.prod := Nat.le_mul_of_pos_left _ hu

lemma add_div_mod (a b p : ℕ) (hp : 0 < p) :
    (a + b) / p = a / p + b / p + (a % p + b % p) / p ∧ (a + b) % p = (a % p + b % p) % p := by
  have e : a + b = (a % p + b % p) + (a / p + b / p) * p := by
    have := Nat.div_add_mod' a p; have := Nat.div_add_mod' b p
    rw [add_mul]; omega
  constructor
  · rw [e, Nat.add_mul_div_right _ _ hp]; omega
  · rw [e, Nat.add_mul_mod_self_right]

lemma digit_ineq (u a1 b1 c : ℕ) (hu : 2 ≤ u) (ha : a1 < u) (hb : b1 < u) (hc : c ≤ 1) :
    (a1 + b1 + c) / u + (if (a1 + b1 + c) % u = 0 then 0 else 1) ≤
      (if a1 = 0 then 0 else 1) + (if b1 = 0 then 0 else 1) + c := by
  rcases lt_or_ge (a1 + b1 + c) u with h | h
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · have h1 : (a1 + b1 + c) / u = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h2 : (a1 + b1 + c) % u = a1 + b1 + c - u := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    split_ifs <;> omega

/-- Carry estimate: adding two numbers below `rs.prod` never creates more nonzero digits
(counting the carry out of the top place) than the summands have together. -/
lemma nz_carry : ∀ rs : List ℕ, (∀ u ∈ rs, 2 ≤ u) → ∀ a b, a < rs.prod → b < rs.prod →
    (a + b) / rs.prod + nz rs ((a + b) % rs.prod) ≤ nz rs a + nz rs b
  | [], _, a, b, ha, hb => by
    simp only [List.prod_nil, Nat.lt_one_iff] at ha hb
    subst ha; subst hb; simp [nz]
  | u :: rs, hu, a, b, ha, hb => by
    have hp : 0 < rs.prod :=
      prod_pos_of_pos rs (fun v hv => by have := hu v (by simp [hv]); omega)
    have hu2 : 2 ≤ u := hu u (by simp)
    simp only [List.prod_cons] at ha hb
    have ih := nz_carry rs (fun v hv => hu v (by simp [hv])) (a % rs.prod) (b % rs.prod)
      (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
    obtain ⟨key, keymod⟩ := add_div_mod a b rs.prod hp
    have ha1 : a / rs.prod < u := (Nat.div_lt_iff_lt_mul hp).2 ha
    have hb1 : b / rs.prod < u := (Nat.div_lt_iff_lt_mul hp).2 hb
    have hc : (a % rs.prod + b % rs.prod) / rs.prod ≤ 1 := by
      have := Nat.mod_lt a hp; have := Nat.mod_lt b hp
      have : (a % rs.prod + b % rs.prod) / rs.prod < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
      omega
    have hd := digit_ineq u _ _ _ hu2 ha1 hb1 hc
    have q1 : (a + b) % (u * rs.prod) / rs.prod =
        (a / rs.prod + b / rs.prod + (a % rs.prod + b % rs.prod) / rs.prod) % u := by
      rw [Nat.mod_mul_left_div_self, key]
    have q2 : (a + b) % (u * rs.prod) % rs.prod = (a % rs.prod + b % rs.prod) % rs.prod := by
      rw [Nat.mod_mul_left_mod, keymod]
    have q3 : (a + b) / (u * rs.prod) =
        (a / rs.prod + b / rs.prod + (a % rs.prod + b % rs.prod) / rs.prod) / u := by
      rw [mul_comm, ← Nat.div_div_eq_div_mul, key]
    simp only [nz, List.prod_cons, q1, q2, q3]
    omega

lemma nz_digit : ∀ rs : List ℕ, (∀ u ∈ rs, 0 < u) → ∀ c ∈ digitSet rs, nz rs c ≤ 1
  | [], _, c, hc => by simp [digitSet] at hc
  | u :: rs, hu, c, hc => by
    have hp := prod_pos_of_pos rs (fun v hv => hu v (by simp [hv]))
    have hlt := digitSet_lt rs (fun v hv => hu v (by simp [hv]))
    simp only [digitSet, mem_union, mem_image, mem_range] at hc
    simp only [nz]
    rcases hc with ⟨a, _, rfl⟩ | hc
    · rw [Nat.mul_div_cancel _ hp, Nat.mul_mod_left, nz_zero]
      split_ifs <;> omega
    · rw [Nat.div_eq_of_lt (hlt c hc), Nat.mod_eq_of_lt (hlt c hc)]
      have := nz_digit rs (fun v hv => hu v (by simp [hv])) c hc
      simpa using this

lemma nz_pred : ∀ rs : List ℕ, (∀ u ∈ rs, 2 ≤ u) → nz rs (rs.prod - 1) = rs.length
  | [], _ => rfl
  | u :: rs, hu => by
    have hp : 0 < rs.prod :=
      prod_pos_of_pos rs (fun v hv => by have := hu v (by simp [hv]); omega)
    have hu2 : 2 ≤ u := hu u (by simp)
    simp only [nz, List.prod_cons, List.length_cons]
    have hle : rs.prod ≤ u * rs.prod := Nat.le_mul_of_pos_left _ (by omega)
    have e : u * rs.prod - 1 = (rs.prod - 1) + (u - 1) * rs.prod := by
      rw [Nat.sub_mul, one_mul]; omega
    have q1 : (u * rs.prod - 1) / rs.prod = u - 1 := by
      rw [e, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega : rs.prod - 1 < rs.prod)]
      omega
    have q2 : (u * rs.prod - 1) % rs.prod = rs.prod - 1 := by
      rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : rs.prod - 1 < rs.prod)]
    simp only [q1, q2, nz_pred rs (fun v hv => hu v (by simp [hv]))]
    split_ifs <;> omega

/-- The cost potential `F(n) = ⌊n / P⌋ + (nonzero digits of n mod P)`. -/
def cost (rs : List ℕ) (n : ℕ) : ℕ := n / rs.prod + nz rs (n % rs.prod)

lemma cost_add (rs : List ℕ) (h2 : ∀ u ∈ rs, 2 ≤ u) (a b : ℕ) :
    cost rs (a + b) ≤ cost rs a + cost rs b := by
  have hp : 0 < rs.prod :=
    prod_pos_of_pos rs (fun v hv => by have := h2 v hv; omega)
  obtain ⟨key, keymod⟩ := add_div_mod a b rs.prod hp
  have := nz_carry rs h2 (a % rs.prod) (b % rs.prod) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
  unfold cost
  rw [key, keymod]
  omega

lemma cost_list (rs : List ℕ) (h2 : ∀ u ∈ rs, 2 ≤ u) :
    ∀ cs : List ℕ, (∀ c ∈ cs, cost rs c ≤ 1) → cost rs cs.sum ≤ cs.length
  | [], _ => by simp [cost, nz_zero]
  | c :: cs, hc => by
    have h1 := cost_add rs h2 c cs.sum
    have h3 := cost_list rs h2 cs (fun d hd => hc d (by simp [hd]))
    have h4 := hc c (by simp)
    simp only [List.sum_cons, List.length_cons]
    omega

lemma cost_top (rs : List ℕ) (h2 : ∀ u ∈ rs, 2 ≤ u) :
    cost rs (4 * rs.prod - 1) = 3 + rs.length := by
  have hp : 0 < rs.prod :=
    prod_pos_of_pos rs (fun v hv => by have := h2 v hv; omega)
  have e : 4 * rs.prod - 1 = (rs.prod - 1) + 3 * rs.prod := by omega
  unfold cost
  rw [e, Nat.add_mul_div_right _ _ hp, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt (by omega : rs.prod - 1 < rs.prod),
    Nat.mod_eq_of_lt (by omega : rs.prod - 1 < rs.prod), nz_pred rs h2]

lemma one_mem_digitSet : ∀ rs : List ℕ, rs ≠ [] → (∀ u ∈ rs, 2 ≤ u) → 1 ∈ digitSet rs
  | [], h, _ => absurd rfl h
  | [u], _, hu => by
    have := hu u (by simp)
    simp only [digitSet, mem_union, mem_image, mem_range, List.prod_nil, mul_one]
    left; exact ⟨1, by omega, rfl⟩
  | u :: v :: rs, _, hu =>
    mem_union_right _ (one_mem_digitSet (v :: rs) (by simp) (fun w hw => hu w (by simp [hw])))

lemma radices_two_le (m : ℕ) : ∀ u ∈ radices m, 2 ≤ u := by
  have ht : ∀ c n, ∀ u ∈ tailRadices c n, 2 ≤ u := by
    intro c n
    induction n generalizing c with
    | zero => simp [tailRadices]
    | succ n ih =>
      intro u hu
      simp only [tailRadices, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact Nat.one_lt_two_pow (by omega)
      · exact ih _ u hu
  intro u hu
  simp only [radices, List.mem_cons] at hu
  rcases hu with rfl | hu
  · norm_num
  · exact ht 1 m u hu

/-! ## No short sums in the window: the ordinary order is exactly `h` -/

section ExactOrder

variable {h P : ℕ} {D : Finset ℕ}

/-- Splitting a sum of members of `A₀` below `x_{n+1}` into special terms `x_n + c X_n`
(recorded by their coefficients `cs`) and `b` small terms below `x_n + X_n`. -/
lemma decompose (hh : 1 ≤ h) (hP : ∀ c ∈ D, c ≤ P) (hP1 : 1 ≤ P) (n : ℕ) :
    ∀ l : List ℕ, (∀ a ∈ l, a ∈ A0 h P D) → (∀ a ∈ l, a < scale h P (n + 1)) →
    ∃ cs : List ℕ, ∃ b : ℕ, (∀ c ∈ cs, c ∈ D) ∧ cs.length + b = l.length ∧
      l.sum ≤ cs.length * scale h P n + cs.sum * scale h P n ^ 2 +
        b * (scale h P n + scale h P n ^ 2) ∧
      cs.sum * scale h P n ^ 2 ≤ l.sum
  | [], _, _ => ⟨[], 0, by simp, by simp, by simp, by simp⟩
  | a :: l, hA, hlt => by
    obtain ⟨cs, b, hcs, hlen, hup, hlow⟩ := decompose hh hP hP1 n l
      (fun a ha => hA a (by simp [ha])) (fun a ha => hlt a (by simp [ha]))
    rcases A0_small_or_special hh hP hP1 (hA a (by simp)) (hlt a (by simp)) with h1 | ⟨c, hc, rfl⟩
    · refine ⟨cs, b + 1, hcs, by simp; omega, ?_, ?_⟩
      · simp only [List.sum_cons]; nlinarith
      · simp only [List.sum_cons]; omega
    · refine ⟨c :: cs, b, ?_, by simp; omega, ?_, ?_⟩
      · intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact hc
        · exact hcs c' hc'
      · simp only [List.sum_cons, List.length_cons]; nlinarith
      · simp only [List.sum_cons]; nlinarith

/-- No sum of at most `h - 1` members of `A₀` (padded with zeros to exactly `h - 1`) lies in
`((4P-1)X_n + (h-1)x_n, 4P X_n)`. -/
lemma no_short_sum_in_window (hh : 1 ≤ h) (hP : ∀ c ∈ D, c ≤ P) (hP1 : 1 ≤ P)
    (hcost : ∀ cs : List ℕ, (∀ c ∈ cs, c ∈ D) → cs.sum = 4 * P - 1 → h - 1 ≤ cs.length)
    (h1D : 1 ∈ D) (n : ℕ) (l : List ℕ) (hl : l.length ≤ h - 1)
    (hA : ∀ a ∈ l, a ∈ A0 h P D)
    (hlo : (4 * P - 1) * scale h P n ^ 2 + (h - 1) * scale h P n < l.sum)
    (hhi : l.sum < 4 * P * scale h P n ^ 2) : False := by
  have hnext : scale h P (n + 1) = 4 * P * scale h P n ^ 2 + h * scale h P n := rfl
  have hlt : ∀ a ∈ l, a < scale h P (n + 1) := by
    intro a ha
    have := List.le_sum_of_mem ha
    rw [hnext]; nlinarith
  obtain ⟨cs, b, hcs, hlen, hup, hlow⟩ := decompose hh hP hP1 n l hA hlt
  set x := scale h P n
  set X := scale h P n ^ 2
  have hX : 0 < X := by
    have := scale_ge hh hP1 n
    have : 0 < scale h P n := by omega
    positivity
  have hz : cs.sum < 4 * P := Nat.lt_of_mul_lt_mul_right (a := X) (by omega)
  have hlenx : cs.length * x + b * x ≤ (h - 1) * x := by
    rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hzb : 4 * P - 1 < cs.sum + b := by
    apply Nat.lt_of_mul_lt_mul_right (a := X)
    have : l.sum ≤ cs.length * x + b * x + (cs.sum + b) * X := by
      have e : cs.length * x + cs.sum * X + b * (x + X) = cs.length * x + b * x + (cs.sum + b) * X :=
        by ring
      omega
    omega
  have := hcost (cs ++ List.replicate (4 * P - 1 - cs.sum) 1) (by
      intro c hc
      simp only [List.mem_append, List.mem_replicate] at hc
      rcases hc with hc | ⟨_, rfl⟩
      · exact hcs c hc
      · exact h1D) (by rw [List.sum_append, sum_replicate_nat]; omega)
  simp only [List.length_append, List.length_replicate] at this
  omega

lemma unshift_list {A : Set ℕ} : ∀ l : List ℕ, (∀ a ∈ l, a ∈ shift A) →
    ∃ l' : List ℕ, l'.length = l.length ∧ (∀ a ∈ l', a ∈ A) ∧ l'.sum + l.length = l.sum
  | [], _ => ⟨[], rfl, by simp, by simp⟩
  | a :: l, h => by
    obtain ⟨l', hlen, hA, hsum⟩ := unshift_list l (fun b hb => h b (by simp [hb]))
    obtain ⟨c, hc, rfl⟩ := h a (by simp)
    refine ⟨c :: l', by simp [hlen], ?_, ?_⟩
    · intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hc
      · exact hA d hd
    · simp only [List.sum_cons, List.length_cons]; omega

/-- For every `j < h`, `jA` is not cofinite for the translate `A = A₀ + 1`. -/
theorem shift_A0_not_cofinite (hh : 2 ≤ h) (hP : ∀ c ∈ D, c ≤ P) (hP1 : 1 ≤ P)
    (hcost : ∀ cs : List ℕ, (∀ c ∈ cs, c ∈ D) → cs.sum = 4 * P - 1 → h - 1 ≤ cs.length)
    (h1D : 1 ∈ D) (j : ℕ) (hj : j < h) :
    ¬ IsCofinite (hFoldSums j (shift (A0 h P D))) := by
  rintro ⟨N, hN⟩
  have hxn := scale_ge (by omega : 1 ≤ h) hP1 N
  set x := scale h P N with hx
  have hX2 : (h - 1) * x + 1 < x ^ 2 := by
    have : h * x ≤ x * x := Nat.mul_le_mul_right _ (by omega)
    have : h * x = (h - 1) * x + x := by
      rw [← Nat.succ_mul]; congr 1; omega
    rw [pow_two]; omega
  have hXx : x ≤ x ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have e4 : (4 * P - 1) * x ^ 2 + x ^ 2 = 4 * P * x ^ 2 := by
    rw [← Nat.succ_mul]; congr 1; omega
  obtain ⟨l, hl, hlA, hls⟩ := hN ((4 * P - 1) * x ^ 2 + (h - 1) * x + 1 + j) (by nlinarith)
  obtain ⟨l', hlen', hA', hsum'⟩ := unshift_list l hlA
  apply no_short_sum_in_window (by omega) hP hP1 hcost h1D N
    (l' ++ List.replicate (h - 1 - j) 0) (by simp; omega)
  · intro a ha
    simp only [List.mem_append, List.mem_replicate] at ha
    rcases ha with ha | ⟨_, rfl⟩
    · exact hA' a ha
    · exact Or.inl rfl
  · rw [List.sum_append, sum_replicate_nat, ← hx]; omega
  · rw [List.sum_append, sum_replicate_nat, ← hx]; omega

end ExactOrder

/-! ## The lower-bound basis -/

/-- The denominations `D = {P} ∪ digits` at order `h = m + 5`. -/
def denoms (m : ℕ) : Finset ℕ := insert (radices m).prod (digitSet (radices m))

/-- **Lower bound (explicit construction), with exact ordinary order.** For every `h ≥ 5`
there is a single set `A` of positive integers such that `hA` is cofinite, `jA` is not
cofinite for any `j < h` (so the least ordinary order is exactly `h`), and, for every
`k ≤ 2^(2^(h-5)+h-5)`, the set `k × A` of sums of exactly `k` distinct members of `A`
does not have bounded gaps. -/
theorem exists_basis_exact_order_unbounded_gaps (h : ℕ) (hh : 5 ≤ h) :
    ∃ A : Set ℕ, IsBasisOfOrder h A ∧ (∀ j < h, ¬ IsCofinite (hFoldSums j A)) ∧
      ∀ k ≤ 2 ^ (2 ^ (h - 5) + h - 5), ¬ HasBoundedGaps (distinctSums k A) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 5 := ⟨h - 5, by omega⟩
  have hm5 : 2 ^ (m + 5 - 5) + (m + 5) - 5 = 2 ^ m + m := by
    rw [Nat.add_sub_cancel]
    generalize 2 ^ m = z
    omega
  rw [hm5]
  have hW := radices_weight m
  have hlen := radices_length m
  have hPval : (radices m).prod = 2 ^ (2 ^ m + m + 1) := radices_prod m
  set R := radices m
  set P := R.prod with hPdef
  have hP1 : 1 ≤ P := by rw [hPval]; exact Nat.one_le_two_pow
  have hD : ∀ c ∈ denoms m, c ≤ P := by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact le_refl _
    · exact digitSet_le R (radices_pos m) c hc
  have hS : 2 * (denoms m).sum id < 7 * P := by
    have : (denoms m).sum id ≤ P + (digitSet R).sum id := by
      classical
      unfold denoms
      by_cases hmem : P ∈ digitSet R
      · rw [insert_eq_of_mem hmem]; omega
      · rw [sum_insert hmem]; rfl
    omega
  have hrep : ∀ t < 4 * P, ∃ l : List ℕ, l.length ≤ m + 5 - 1 ∧
      (∀ c ∈ l, c ∈ denoms m) ∧ l.sum = t := by
    intro t ht
    obtain ⟨l, hl, hlD, hls⟩ :=
      digit_repr R (radices_pos m) (t % P) (Nat.mod_lt _ (by omega))
    have hq : t / P ≤ 3 := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < P)).2 (show t < 4 * P by omega)
      omega
    refine ⟨List.replicate (t / P) P ++ l, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]
      omega
    · intro c hc
      simp only [List.mem_append, List.mem_replicate] at hc
      rcases hc with ⟨_, rfl⟩ | hc
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hlD c hc)
    · rw [List.sum_append, sum_replicate_nat, hls, mul_comm]
      exact Nat.div_add_mod t P
  have h2 := radices_two_le m
  have hcost : ∀ cs : List ℕ, (∀ c ∈ cs, c ∈ denoms m) → cs.sum = 4 * P - 1 →
      m + 5 - 1 ≤ cs.length := by
    intro cs hcs hsum
    have h1 := cost_list R h2 cs (fun c hc => by
      rcases mem_insert.1 (hcs c hc) with hcP | hc'
      · rw [hcP]; unfold cost
        rw [Nat.div_self (show 0 < P by omega), Nat.mod_self, nz_zero]
      · unfold cost
        have hlt := digitSet_lt R (radices_pos m) c hc'
        rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
        have := nz_digit R (radices_pos m) c hc'
        omega)
    rw [hsum, cost_top R h2, hlen] at h1
    omega
  have h1D : 1 ∈ denoms m :=
    mem_insert_of_mem (one_mem_digitSet R (by simp [R, radices]) h2)
  refine ⟨shift (A0 (m + 5) P (denoms m)), ⟨shift_pos _, ⟨2 * (m + 5), fun n hn => ?_⟩⟩,
    fun j hj => shift_A0_not_cofinite (by omega) hD hP1 hcost h1D j hj, ?_⟩
  · have := shift_hFoldSums (A0_hFoldSums (h := m + 5) (by omega) hP1 hrep (n - (m + 5))
      (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this
  · intro k hk hgap
    have hk2 : 2 * k ≤ P := by
      rw [hPval, pow_succ]; omega
    exact A0_not_boundedGaps (by omega) hD hP1 hS k hk2 (boundedGaps_of_shift hgap)

/-- **Lower bound (explicit construction).** For every `h ≥ 5` there is a single set `A` of
positive integers with `hA` cofinite such that, for every `k ≤ 2^(2^(h-5)+h-5)`, the set
`k × A` of sums of exactly `k` distinct members of `A` does not have bounded gaps. -/
theorem exists_basis_unbounded_gaps (h : ℕ) (hh : 5 ≤ h) :
    ∃ A : Set ℕ, IsBasisOfOrder h A ∧
      ∀ k ≤ 2 ^ (2 ^ (h - 5) + h - 5), ¬ HasBoundedGaps (distinctSums k A) := by
  obtain ⟨A, hA, -, hgaps⟩ := exists_basis_exact_order_unbounded_gaps h hh
  exact ⟨A, hA, hgaps⟩

/-! ## The threshold `k(h)` -/

/-- The least `k ≥ 1` such that `k × A` has bounded gaps (`sInf ∅ = 0` if there is none). -/
noncomputable def threshold (A : Set ℕ) : ℕ :=
  sInf {k | 1 ≤ k ∧ HasBoundedGaps (distinctSums k A)}

/-- The thresholds of all bases of order `h`. -/
def thresholdSet (h : ℕ) : Set ℕ := {t | ∃ A, IsBasisOfOrder h A ∧ threshold A = t}

/-- The Hegyvári–Hennecart–Plagne quantity
`k(h) = max_{hA cofinite} min {k ≥ 1 : k × A has bounded gaps}`, as a supremum in `ℕ`.
The upper bound below shows that the set is bounded and the maximum is attained. -/
noncomputable def kHHP (h : ℕ) : ℕ := sSup (thresholdSet h)

lemma threshold_spec {A : Set ℕ} {K : ℕ} (hK1 : 1 ≤ K) (hK : HasBoundedGaps (distinctSums K A)) :
    1 ≤ threshold A ∧ HasBoundedGaps (distinctSums (threshold A) A) ∧ threshold A ≤ K := by
  have hne : {k | 1 ≤ k ∧ HasBoundedGaps (distinctSums k A)}.Nonempty := ⟨K, hK1, hK⟩
  exact ⟨(Nat.sInf_mem hne).1, (Nat.sInf_mem hne).2, Nat.sInf_le ⟨hK1, hK⟩⟩

/-! ## Padding a progression to an exact number of distinct terms -/

lemma restricted_pad {A : Set ℕ} {K : ℕ} (F : Finset ℕ) (hF : (↑F : Set ℕ) ⊆ A)
    (hFc : F.card = 2 * K) {n : ℕ} (hn : n ∈ restrictedSums K A) :
    ∃ m ∈ distinctSums K A, n ≤ m ∧ m ≤ n + F.sum id := by
  classical
  obtain ⟨s, hsA, hsK, rfl⟩ := hn
  have hcard : K - s.card ≤ (F \ s).card := by
    have h1 := card_sdiff_add_card_inter F s
    have h2 := card_le_card (inter_subset_right : F ∩ s ⊆ s)
    omega
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hcard
  have hdisj : Disjoint s T := by
    rw [disjoint_left]; intro a ha haT; exact (mem_sdiff.1 (hT haT)).2 ha
  have hTF : T.sum id ≤ F.sum id := sum_le_sum_of_subset (hT.trans sdiff_subset)
  refine ⟨(s ∪ T).sum id, ⟨s ∪ T, ?_, ?_, rfl⟩, ?_, ?_⟩
  · intro a ha
    rcases mem_union.1 ha with h | h
    · exact hsA h
    · exact hF (mem_sdiff.1 (hT h)).1
  · rw [card_union_of_disjoint hdisj, hTc]; omega
  · have hu : (s ∪ T).sum id = s.sum id + T.sum id := sum_union hdisj
    omega
  · have hu : (s ∪ T).sum id = s.sum id + T.sum id := sum_union hdisj
    omega

lemma exists_residue_in_window (g a y : ℕ) (hg : 1 ≤ g) :
    ∃ n, y ≤ n ∧ n < y + g ∧ n % g = a % g := by
  have hr : a % g < g := Nat.mod_lt _ (by omega)
  have hdm := Nat.div_add_mod (y + g - 1 - a % g) g
  have hlt := Nat.mod_lt (y + g - 1 - a % g) (show 0 < g by omega)
  refine ⟨a % g + g * ((y + g - 1 - a % g) / g), by omega, by omega, ?_⟩
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- **Padding.** If `A` is infinite and `R_K(A)` contains every sufficiently large integer
of a residue class modulo `g`, then `K × A` has bounded gaps. -/
theorem boundedGaps_of_progression {A : Set ℕ} (hinf : A.Infinite) {K g N0 a : ℕ}
    (hg : 1 ≤ g) (hprog : ∀ n, N0 ≤ n → n % g = a % g → n ∈ restrictedSums K A) :
    HasBoundedGaps (distinctSums K A) := by
  obtain ⟨F, hF, hFc⟩ := hinf.exists_subset_card_eq (2 * K)
  refine ⟨g + F.sum id + 1, N0, fun y hy => ?_⟩
  obtain ⟨n, h1, h2, h3⟩ := exists_residue_in_window g a y hg
  obtain ⟨m, hm, h4, h5⟩ := restricted_pad F hF hFc (hprog n (by omega) h3)
  exact ⟨m, hm, by omega, by omega⟩

lemma basis_infinite {h : ℕ} {A : Set ℕ} (hA : IsBasisOfOrder h A) : A.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨N, hN⟩ := hA.2
  obtain ⟨l, hl, hlA, hls⟩ := hN (N + h * M + 1) (by omega)
  have h1 : l.sum ≤ l.length * M := by
    have := List.sum_le_length_nsmul l M (fun x hx => hM (hlA x hx))
    simpa using this
  rw [hl] at h1; omega

/-! ## Lower density and the two external inputs (as explicit hypotheses) -/

/-- Lower asymptotic density `liminf_N |S ∩ [1,N]| / N`. -/
noncomputable def lowerDensity (S : Set ℕ) : ℝ :=
  Filter.liminf (fun N : ℕ => ((S ∩ Set.Icc 1 N).ncard : ℝ) / N) Filter.atTop

/-- The constant `h^{-h} exp(-π √(2h/3))` of the Hegyvári–Hennecart–Plagne density theorem. -/
noncomputable def hhpConstant (h : ℕ) : ℝ :=
  1 / ((h : ℝ) ^ h * Real.exp (Real.pi * Real.sqrt (2 * h / 3)))

/-- **Hypothesis (published theorem): Hegyvári–Hennecart–Plagne density theorem**
(J. reine angew. Math. 2003; Hegyvári's dissertation, Theorem 4.8): for a set `A` of positive
integers with `d(hA) > 0`, `d(h × A) ≥ h^{-h} exp(-π√(2h/3)) d(hA)`, with `d` the lower
asymptotic density. Not proved here. -/
def HHPDensityTheorem : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → 0 < lowerDensity (hFoldSums h A) →
    hhpConstant h * lowerDensity (hFoldSums h A) ≤ lowerDensity (distinctSums h A)

/-- **Hypothesis (unrefereed manuscript theorem): Gao's robust progression theorem**, the case
`E = ∅` of Theorem 1 of Gao's AI-assisted, unrefereed manuscript (27 November 2026), with absolute implicit constant `C`:
if `d(R_h(A)) > δ` with `0 < δ < 1`, there are `K, g, N₀ ≥ 1` and a residue `a` with
`[N₀, ∞) ∩ (a + gℤ) ⊆ R_K(A)` and `log(K + g) ≤ C 2^h (log(1/δ) + log(2h))`.
Not proved here. -/
def GaoRobustProgression (C : ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → ∀ δ : ℝ, 0 < δ → δ < 1 →
    δ < lowerDensity (restrictedSums h A) →
    ∃ K g N0 a : ℕ, 1 ≤ K ∧ 1 ≤ g ∧ 1 ≤ N0 ∧
      (∀ n, N0 ≤ n → n % g = a % g → n ∈ restrictedSums K A) ∧
      Real.log ((K : ℝ) + g) ≤ C * 2 ^ h * (Real.log (1 / δ) + Real.log (2 * h))

lemma ncard_inter_Icc_le (S : Set ℕ) (N : ℕ) : (S ∩ Set.Icc 1 N).ncard ≤ N := by
  have h1 := Set.ncard_le_ncard (Set.inter_subset_right : S ∩ Set.Icc 1 N ⊆ Set.Icc 1 N)
    (Set.finite_Icc 1 N)
  have h2 : (Set.Icc 1 N).ncard = N := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  omega

lemma ratio_le_one (S : Set ℕ) (N : ℕ) : ((S ∩ Set.Icc 1 N).ncard : ℝ) / N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [div_le_one (by exact_mod_cast hN)]
    exact_mod_cast ncard_inter_Icc_le S N

lemma lowerDensity_mono {S T : Set ℕ} (hST : S ⊆ T) : lowerDensity S ≤ lowerDensity T := by
  unfold lowerDensity
  apply Filter.liminf_le_liminf
  · refine Filter.Eventually.of_forall fun N => ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ hST)
      ((Set.finite_Icc 1 N).subset Set.inter_subset_right)
  · exact Filter.isBoundedUnder_of ⟨0, fun N => by positivity⟩
  · exact Filter.isCoboundedUnder_ge_of_le _ (fun N => ratio_le_one T N)

lemma lowerDensity_cofinite {S : Set ℕ} (hS : IsCofinite S) : lowerDensity S = 1 := by
  obtain ⟨N0, hN0⟩ := hS
  apply Filter.Tendsto.liminf_eq
  have hlow : Filter.Tendsto (fun N : ℕ => (1 : ℝ) - N0 / N) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (N0 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Filter.Eventually.of_forall (ratio_le_one S))
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN
  have hsub : (↑(Finset.Icc (N0 + 1) N) : Set ℕ) ⊆ S ∩ Set.Icc 1 N := by
    intro n hn
    simp only [Finset.coe_Icc, Set.mem_Icc] at hn
    exact ⟨hN0 n (by omega), by simp only [Set.mem_Icc]; omega⟩
  have h1 := Set.ncard_le_ncard hsub ((Set.finite_Icc 1 N).subset Set.inter_subset_right)
  rw [Set.ncard_coe_finset, Nat.card_Icc] at h1
  have h2 : N ≤ (S ∩ Set.Icc 1 N).ncard + N0 := by omega
  have h3 : (N : ℝ) ≤ ((S ∩ Set.Icc 1 N).ncard : ℝ) + N0 := by exact_mod_cast h2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show (1 : ℝ) - N0 / N = (N - N0) / N by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) hNpos.le

lemma hhpConstant_pos (h : ℕ) (hh : 1 ≤ h) : 0 < hhpConstant h := by
  unfold hhpConstant
  have : (0 : ℝ) < h := by exact_mod_cast hh
  positivity

lemma hhpConstant_le_one (h : ℕ) (hh : 1 ≤ h) : hhpConstant h ≤ 1 := by
  unfold hhpConstant
  have h1 : (1 : ℝ) ≤ (h : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hh)
  have h2 : (1 : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * h / 3)) :=
    Real.one_le_exp (by positivity)
  rw [div_le_one (by positivity)]
  nlinarith

lemma distinct_subset_restricted (h : ℕ) (A : Set ℕ) : distinctSums h A ⊆ restrictedSums h A := by
  rintro n ⟨s, hs, hc, rfl⟩; exact ⟨s, hs, hc.le, rfl⟩

/-- From cofiniteness of `hA`, the density theorem gives `d(R_h(A)) ≥ c_h > c_h / 2`. -/
lemma restricted_density_gt (hD : HHPDensityTheorem) {h : ℕ} (hh : 1 ≤ h) {A : Set ℕ}
    (hA : IsBasisOfOrder h A) : hhpConstant h / 2 < lowerDensity (restrictedSums h A) := by
  have h1 := lowerDensity_cofinite hA.2
  have h2 := hD h hh A hA.1 (by rw [h1]; norm_num)
  rw [h1, mul_one] at h2
  have h3 := lowerDensity_mono (distinct_subset_restricted h A)
  have h4 := hhpConstant_pos h hh
  linarith

/-- `log(1/δ) + log(2h) ≤ (3 + 4 / log 2) h log(2h)` for `δ = c_h / 2`. -/
lemma log_terms_le (h : ℕ) (hh : 1 ≤ h) :
    Real.log (1 / (hhpConstant h / 2)) + Real.log (2 * h)
      ≤ (3 + 4 / Real.log 2) * (h * Real.log (2 * h)) := by
  have hR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE : 1 / (hhpConstant h / 2) =
      2 * ((h : ℝ) ^ h * Real.exp (Real.pi * Real.sqrt (2 * h / 3))) := by
    unfold hhpConstant
    have : (0 : ℝ) < (h : ℝ) ^ h * Real.exp (Real.pi * Real.sqrt (2 * h / 3)) := by positivity
    field_simp
  rw [hE, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp]
  set L := Real.log (2 * h) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hLh : Real.log h ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hLpos : 0 < L := lt_of_lt_of_le hl2 hL2
  have hsq : Real.sqrt (2 * h / 3) ≤ h := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hpi : Real.pi * Real.sqrt (2 * h / 3) ≤ 4 * h := by
    have := Real.pi_le_four
    have : 0 ≤ Real.sqrt (2 * h / 3) := Real.sqrt_nonneg _
    nlinarith [Real.pi_pos]
  have h4 : 4 * (h : ℝ) ≤ 4 / Real.log 2 * (h * L) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    nlinarith
  have hhL : L ≤ h * L := by nlinarith
  have hhlog : (h : ℝ) * Real.log h ≤ h * L := by nlinarith
  nlinarith

/-- The constant in the upper bound, derived from Gao's constant `C`. -/
noncomputable def upperConst (C : ℝ) : ℝ := max C 0 * (3 + 4 / Real.log 2) + 1

lemma upperConst_pos (C : ℝ) : 0 < upperConst C := by
  unfold upperConst
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 ≤ max C 0 := le_max_right _ _
  positivity

/-- **Upper bound for one basis (conditional on the two external inputs).** Every basis of
order `h` has some `K ≥ 1` with `K × A` having bounded gaps and
`K ≤ exp(C' 2^h h log(2h))`, where `C' = upperConst C` depends only on Gao's constant. -/
theorem exists_good_arity (C : ℝ) (hG : GaoRobustProgression C) (hD : HHPDensityTheorem)
    {h : ℕ} (hh : 1 ≤ h) {A : Set ℕ} (hA : IsBasisOfOrder h A) :
    ∃ K : ℕ, 1 ≤ K ∧ HasBoundedGaps (distinctSums K A) ∧
      (K : ℝ) ≤ Real.exp (upperConst C * 2 ^ h * h * Real.log (2 * h)) := by
  have hc := hhpConstant_pos h hh
  have hc1 := hhpConstant_le_one h hh
  obtain ⟨K, g, N0, a, hK, hg, -, hprog, hlog⟩ :=
    hG h hh A hA.1 (hhpConstant h / 2) (by positivity) (by linarith)
      (restricted_density_gt hD hh hA)
  refine ⟨K, hK, boundedGaps_of_progression (basis_infinite hA) hg hprog, ?_⟩
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  rw [← Real.exp_log hKpos]
  apply Real.exp_le_exp.2
  have hR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set Q := Real.log (1 / (hhpConstant h / 2)) + Real.log (2 * h) with hQ
  have hQ0 : 0 ≤ Q := by
    have : 1 ≤ 1 / (hhpConstant h / 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h1 := Real.log_nonneg this
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 * h by linarith)
    linarith
  have hQb := log_terms_le h hh
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 ≤ Real.log (2 * h) := Real.log_nonneg (by linarith)
  have h2h : (0 : ℝ) < 2 ^ h := by positivity
  have hm : 0 ≤ max C 0 := le_max_right _ _
  have step1 : Real.log K ≤ Real.log ((K : ℝ) + g) := Real.log_le_log hKpos (by linarith)
  have step2 : C * 2 ^ h * Q ≤ max C 0 * 2 ^ h * Q := by
    apply mul_le_mul_of_nonneg_right _ hQ0
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) h2h.le
  have step3 : max C 0 * 2 ^ h * Q ≤
      max C 0 * 2 ^ h * ((3 + 4 / Real.log 2) * (h * Real.log (2 * h))) :=
    mul_le_mul_of_nonneg_left hQb (by positivity)
  have step4 : max C 0 * 2 ^ h * ((3 + 4 / Real.log 2) * (h * Real.log (2 * h))) ≤
      upperConst C * 2 ^ h * h * Real.log (2 * h) := by
    unfold upperConst
    have : 0 ≤ (2 : ℝ) ^ h * h * Real.log (2 * h) := by positivity
    nlinarith
  linarith

lemma thresholdSet_bdd (C : ℝ) (hG : GaoRobustProgression C) (hD : HHPDensityTheorem)
    {h : ℕ} (hh : 1 ≤ h) :
    ∀ t ∈ thresholdSet h, (t : ℝ) ≤ Real.exp (upperConst C * 2 ^ h * h * Real.log (2 * h)) := by
  rintro t ⟨A, hA, rfl⟩
  obtain ⟨K, hK1, hK, hKle⟩ := exists_good_arity C hG hD hh hA
  have := (threshold_spec hK1 hK).2.2
  have : (threshold A : ℝ) ≤ K := by exact_mod_cast this
  linarith

/-- **Upper bound on `k(h)` (conditional on the two external inputs).** -/
theorem kHHP_le (C : ℝ) (hG : GaoRobustProgression C) (hD : HHPDensityTheorem)
    (h : ℕ) (hh : 1 ≤ h) :
    (kHHP h : ℝ) ≤ Real.exp (upperConst C * 2 ^ h * h * Real.log (2 * h)) := by
  have hb := thresholdSet_bdd C hG hD hh
  rcases (thresholdSet h).eq_empty_or_nonempty with he | hne
  · unfold kHHP; rw [he, csSup_empty, Nat.bot_eq_zero, Nat.cast_zero]; exact (Real.exp_pos _).le
  · have hbdd : BddAbove (thresholdSet h) :=
      ⟨⌈Real.exp (upperConst C * 2 ^ h * h * Real.log (2 * h))⌉₊, fun t ht => by
        have := hb t ht
        exact_mod_cast this.trans (Nat.le_ceil _)⟩
    exact hb _ (Nat.sSup_mem hne hbdd)

/-- **Lower bound on `k(h)`.** The basis of `exists_basis_unbounded_gaps` has threshold
larger than `2^(2^(h-5)+h-5)`; the conditional upper bound is used only to know that
`k(h)` is a genuine maximum (and that this basis has a threshold at all). -/
theorem le_kHHP (C : ℝ) (hG : GaoRobustProgression C) (hD : HHPDensityTheorem)
    (h : ℕ) (hh : 5 ≤ h) : 2 ^ (2 ^ (h - 5) + h - 5) + 1 ≤ kHHP h := by
  obtain ⟨A, hA, hgaps⟩ := exists_basis_unbounded_gaps h hh
  obtain ⟨K, hK1, hK, -⟩ := exists_good_arity C hG hD (by omega) hA
  obtain ⟨-, hthr, -⟩ := threshold_spec hK1 hK
  have hlt : 2 ^ (2 ^ (h - 5) + h - 5) < threshold A := by
    by_contra hc
    exact hgaps _ (not_lt.1 hc) hthr
  have hb := thresholdSet_bdd C hG hD (show 1 ≤ h by omega)
  have hbdd : BddAbove (thresholdSet h) :=
    ⟨⌈Real.exp (upperConst C * 2 ^ h * h * Real.log (2 * h))⌉₊, fun t ht => by
      have := hb t ht
      exact_mod_cast this.trans (Nat.le_ceil _)⟩
  have := le_csSup hbdd ⟨A, hA, rfl⟩
  unfold kHHP
  omega

/-- **Main theorem, explicit form (conditional on the two external inputs).** For an
absolute constant `C'` and all `h ≥ 5`,
`2^(2^(h-5)+h-5) + 1 ≤ k(h) ≤ exp(C' 2^h h log(2h))`. -/
theorem kHHP_bounds (C : ℝ) (hG : GaoRobustProgression C) (hD : HHPDensityTheorem) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ h : ℕ, 5 ≤ h →
      2 ^ (2 ^ (h - 5) + h - 5) + 1 ≤ kHHP h ∧
        (kHHP h : ℝ) ≤ Real.exp (C' * 2 ^ h * h * Real.log (2 * h)) :=
  ⟨upperConst C, upperConst_pos C, fun h hh =>
    ⟨le_kHHP C hG hD h hh, kHHP_le C hG hD h (by omega)⟩⟩

lemma tendsto_log_div_nat :
    Filter.Tendsto (fun h : ℕ => Real.log h / h) Filter.atTop (nhds 0) := by
  have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using this

/-- **Main theorem (conditional on the two external inputs).**
`lim_{h→∞} log log k(h) / h = log 2`. -/
theorem kHHP_tendsto (C : ℝ) (hG : GaoRobustProgression C) (hD : HHPDensityTheorem) :
    Filter.Tendsto (fun h : ℕ => Real.log (Real.log (kHHP h)) / h) Filter.atTop
      (nhds (Real.log 2)) := by
  set Cu := upperConst C
  have hCu : 0 < Cu := upperConst_pos C
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : Filter.Tendsto
      (fun h : ℕ => Real.log 2 + (Real.log (Real.log 2) - 5 * Real.log 2) / h)
      Filter.atTop (nhds (Real.log 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat
      (Real.log (Real.log 2) - 5 * Real.log 2))
  have hup : Filter.Tendsto
      (fun h : ℕ => Real.log 2 + ((Real.log Cu + 2 * Real.log 2) / h + 2 * (Real.log h / h)))
      Filter.atTop (nhds (Real.log 2)) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat
      (Real.log Cu + 2 * Real.log 2)).add (tendsto_log_div_nat.const_mul 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 5] with h hh
    have hb := le_kHHP C hG hD h hh
    have hhR : (5 : ℝ) ≤ h := by exact_mod_cast hh
    have hpos : (0 : ℝ) < h := by linarith
    have hK : (2 : ℝ) ^ (2 ^ (h - 5)) ≤ (kHHP h : ℝ) := by
      have : 2 ^ (2 ^ (h - 5)) ≤ kHHP h :=
        le_trans (Nat.pow_le_pow_right (by norm_num)
          (show 2 ^ (h - 5) ≤ 2 ^ (h - 5) + h - 5 by omega)) (by omega)
      exact_mod_cast this
    have hlogK : (2 : ℝ) ^ (h - 5) * Real.log 2 ≤ Real.log (kHHP h) := by
      have := Real.log_le_log (by positivity) hK
      rwa [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at this
    have hll := Real.log_le_log (by positivity) hlogK
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub hh] at hll
    rw [le_div_iff₀ hpos]
    have : (Real.log 2 + (Real.log (Real.log 2) - 5 * Real.log 2) / h) * h
        = ((h : ℝ) - 5) * Real.log 2 + Real.log (Real.log 2) := by
      field_simp; ring
    rw [this]; push_cast at hll; linarith
  · filter_upwards [Filter.eventually_ge_atTop 5] with h hh
    have hhR : (5 : ℝ) ≤ h := by exact_mod_cast hh
    have hpos : (0 : ℝ) < h := by linarith
    have hb := le_kHHP C hG hD h hh
    have hKpos : (1 : ℝ) < kHHP h := by
      have : 0 < 2 ^ (2 ^ (h - 5) + h - 5) := by positivity
      have : 1 < kHHP h := by omega
      exact_mod_cast this
    have hlogKpos : 0 < Real.log (kHHP h) := Real.log_pos hKpos
    have hL : 0 < Real.log (2 * h) := Real.log_pos (by linarith)
    have hup' : Real.log (kHHP h) ≤ Cu * 2 ^ h * h * Real.log (2 * h) := by
      rw [Real.log_le_iff_le_exp (by linarith)]
      exact kHHP_le C hG hD h (by omega)
    have hll := Real.log_le_log hlogKpos hup'
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hll
    have hLL : Real.log (Real.log (2 * h)) ≤ Real.log (2 * h) := by
      have := Real.log_le_sub_one_of_pos hL; linarith
    have h2h : Real.log (2 * h) = Real.log 2 + Real.log h :=
      Real.log_mul (by norm_num) (by positivity)
    rw [div_le_iff₀ hpos]
    have : (Real.log 2 + ((Real.log Cu + 2 * Real.log 2) / h + 2 * (Real.log h / h))) * h
        = h * Real.log 2 + Real.log Cu + 2 * Real.log 2 + 2 * Real.log h := by
      field_simp; ring
    rw [this]
    have hlh : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
    linarith


end HHPRestrictedSumsetGaps

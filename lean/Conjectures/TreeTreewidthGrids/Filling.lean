import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Maps from two-dimensional skeleta to simply connected sets

* `exists_fill`: a loop that consists of three paths in a simply connected space extends to a triangle.
* `exists_map_skeleton`: let `A q` be sets such that all unions of three of them are simply connected.
  Then there is a continuous map on the two-dimensional skeleton of a simplex, such that every point is
  mapped to one of the sets that belong to the vertices of its carrier.
-/

namespace TreeTreewidthGrids

open scoped Classical unitInterval
open Set

/-! ## Triangles -/

/-- The standard triangle. -/
def Triangle : Set (ℝ × ℝ × ℝ) := {p | (0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) ∧ p.1 + p.2.1 + p.2.2 = 1}

/-- The point that divides the way from a point of the third side to a point of the union of the other
two sides. -/
noncomputable def sweep (q : I × I) : ℝ × ℝ × ℝ :=
  ((1 - q.1.1) * (1 - q.2.1) + q.1.1 * max 0 (1 - 2 * q.2.1), q.1.1 * min (2 * q.2.1) (2 - 2 * q.2.1),
    (1 - q.1.1) * q.2.1 + q.1.1 * max 0 (2 * q.2.1 - 1))

lemma sweep_mem (q : I × I) : sweep q ∈ Triangle := by
  obtain ⟨⟨t, ht, ht'⟩, ⟨s, hs, hs'⟩⟩ := q
  have h1 : 0 ≤ 1 - t := by linarith
  have h2 : 0 ≤ 1 - s := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg h1 h2) (mul_nonneg ht (le_max_left _ _))
  · exact mul_nonneg ht (le_min (by linarith) (by linarith))
  · exact add_nonneg (mul_nonneg h1 hs) (mul_nonneg ht (le_max_left _ _))
  · change (1 - t) * (1 - s) + t * max 0 (1 - 2 * s) + t * min (2 * s) (2 - 2 * s) +
      ((1 - t) * s + t * max 0 (2 * s - 1)) = 1
    rcases le_total s (1 / 2) with h | h
    · rw [max_eq_right (by linarith), min_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]; ring

lemma sweep_diff (q : I × I) : (sweep q).2.2 - (sweep q).1 = 2 * q.2.1 - 1 := by
  obtain ⟨⟨t, ht, ht'⟩, ⟨s, hs, hs'⟩⟩ := q
  change (1 - t) * s + t * max 0 (2 * s - 1) - ((1 - t) * (1 - s) + t * max 0 (1 - 2 * s)) = 2 * s - 1
  rcases le_total s (1 / 2) with h | h
  · rw [max_eq_right (by linarith : 0 ≤ 1 - 2 * s), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith : 1 - 2 * s ≤ 0), max_eq_right (by linarith)]; ring

lemma continuous_sweep : Continuous sweep := by
  unfold sweep
  fun_prop

lemma sweep_surj {p : ℝ × ℝ × ℝ} (hp : p ∈ Triangle) : ∃ q, sweep q = p := by
  obtain ⟨u, v, w⟩ := p
  obtain ⟨⟨hu, hv, hw⟩, h⟩ := hp
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  change 0 ≤ w at hw
  change u + v + w = 1 at h
  have hle : v ≤ min (2 * ((1 + w - u) / 2)) (2 - 2 * ((1 + w - u) / 2)) :=
    le_min (by linarith) (by linarith)
  obtain ⟨t, ht, ht', h'⟩ : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧
      t * min (2 * ((1 + w - u) / 2)) (2 - 2 * ((1 + w - u) / 2)) = v := by
    rcases hv.eq_or_lt with rfl | hv
    · exact ⟨0, le_rfl, zero_le_one, zero_mul _⟩
    · have hpos := hv.trans_le hle
      exact ⟨_, (div_pos hv hpos).le, (div_le_one hpos).2 hle, div_mul_cancel₀ _ hpos.ne'⟩
  let q : I × I := (⟨t, ht, ht'⟩, ⟨(1 + w - u) / 2, by linarith, by linarith⟩)
  have h1 : (sweep q).2.1 = v := h'
  have h2 := sweep_diff q
  have h3 := (sweep_mem q).2
  change _ = 2 * ((1 + w - u) / 2) - 1 at h2
  exact ⟨q, Prod.ext (by change _ = u; linarith) (Prod.ext h1 (by change _ = w; linarith))⟩

/-- **Filling a triangle.** -/
theorem exists_fill {S : Type*} [TopologicalSpace S] [SimplyConnectedSpace S] {α β γ : ℝ → S}
    (hα : Continuous α) (hβ : Continuous β) (hγ : Continuous γ) (h₀ : α 0 = γ 0) (h₁ : α 1 = β 0)
    (h₂ : β 1 = γ 1) :
    ∃ t : ℝ × ℝ × ℝ → S, ContinuousOn t Triangle ∧ (∀ v ∈ Icc (0 : ℝ) 1, t (1 - v, v, 0) = α v) ∧
      (∀ w ∈ Icc (0 : ℝ) 1, t (0, 1 - w, w) = β w) ∧ ∀ w ∈ Icc (0 : ℝ) 1, t (1 - w, 0, w) = γ w := by
  let a : Path (γ 0) (β 0) := ⟨⟨fun s => α s, hα.comp continuous_subtype_val⟩, h₀, h₁⟩
  let b : Path (β 0) (γ 1) := ⟨⟨fun s => β s, hβ.comp continuous_subtype_val⟩, rfl, h₂⟩
  let c : Path (γ 0) (γ 1) := ⟨⟨fun s => γ s, hγ.comp continuous_subtype_val⟩, rfl, rfl⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic c (a.trans b)
  let q : I × I → Triangle := fun x => ⟨sweep x, sweep_mem x⟩
  have hq : Continuous q := continuous_sweep.subtype_mk _
  have hsurj : Function.Surjective q := fun p => (sweep_surj p.2).imp fun _ h => Subtype.ext h
  have hquot : Topology.IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hsurj
  have hfac : ∀ x y, sweep x = sweep y → H x = H y := by
    intro x y h
    have h1 : x.2 = y.2 := Subtype.ext (by
      have h1 := sweep_diff x
      have h2 := sweep_diff y
      rw [h] at h1
      linarith)
    obtain ⟨t, s⟩ := x
    obtain ⟨t', s'⟩ := y
    obtain rfl : s = s' := h1
    by_cases hs : s = 0
    · rw [hs, H.source, H.source]
    by_cases hs' : s = 1
    · rw [hs', H.target, H.target]
    have h2 : t.1 * min (2 * s.1) (2 - 2 * s.1) = t'.1 * min (2 * s.1) (2 - 2 * s.1) :=
      congrArg (fun p => p.2.1) h
    have h3 : 0 < s.1 := unitInterval.pos_iff_ne_zero.2 hs
    have h4 : s.1 < 1 := unitInterval.lt_one_iff_ne_one.2 hs'
    have h5 : t = t' := Subtype.ext (mul_right_cancel₀
      (lt_min (by linarith) (by linarith) : 0 < min (2 * s.1) (2 - 2 * s.1)).ne' h2)
    rw [h5]
  let t : Triangle → S := fun p => H (Function.surjInv hsurj p)
  have ht : ∀ x, t (q x) = H x := fun x =>
    hfac _ _ (congrArg Subtype.val (Function.surjInv_eq hsurj (q x)))
  have hcont : Continuous t := by
    rw [hquot.continuous_iff]
    exact (H.continuous).congr fun x => (ht x).symm
  have key : ∀ x p, sweep x = p → (if h : p ∈ Triangle then t ⟨p, h⟩ else α 0) = H x := by
    rintro x _ rfl
    rw [dite_eq_left (sweep_mem x)]
    exact ht x
  refine ⟨fun p => if h : p ∈ Triangle then t ⟨p, h⟩ else α 0, ?_, fun v hv => ?_, fun w hw => ?_,
    fun w hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hcont.congr fun p => by
      change t p = if h : p.1 ∈ Triangle then t ⟨p.1, h⟩ else α 0
      rw [dite_eq_left p.2]
  · have h1 : v / 2 ≤ 1 / 2 := by linarith [hv.2]
    let s : I := ⟨v / 2, by linarith [hv.1], by linarith⟩
    refine (key (1, s) _ ?_).trans ?_
    · change ((1 - 1) * (1 - v / 2) + 1 * max 0 (1 - 2 * (v / 2)), 1 * min (2 * (v / 2)) (2 - 2 * (v / 2)),
        (1 - 1) * (v / 2) + 1 * max 0 (2 * (v / 2) - 1)) = (1 - v, v, 0)
      rw [max_eq_right (by linarith [hv.2]), min_eq_left (by linarith), max_eq_left (by linarith)]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
    · rw [H.apply_one]
      change (a.trans b) s = _
      rw [Path.trans_apply, dite_eq_left (show (s : ℝ) ≤ 1 / 2 from h1)]
      change α (2 * (v / 2)) = α v
      rw [mul_div_cancel₀ _ two_ne_zero]
  · have h1 : 1 / 2 ≤ (1 + w) / 2 := by linarith [hw.1]
    let s : I := ⟨(1 + w) / 2, by linarith, by linarith [hw.2]⟩
    refine (key (1, s) _ ?_).trans ?_
    · change ((1 - 1) * (1 - (1 + w) / 2) + 1 * max 0 (1 - 2 * ((1 + w) / 2)),
        1 * min (2 * ((1 + w) / 2)) (2 - 2 * ((1 + w) / 2)),
        (1 - 1) * ((1 + w) / 2) + 1 * max 0 (2 * ((1 + w) / 2) - 1)) = (0, 1 - w, w)
      rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by linarith [hw.1])]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
    · rw [H.apply_one]
      change (a.trans b) s = _
      rw [Path.trans_apply]
      split_ifs with h2
      · have h3 : w = 0 := by
          have : (1 + w) / 2 ≤ 1 / 2 := h2
          linarith [hw.1]
        subst h3
        change α (2 * ((1 + 0) / 2)) = β 0
        rw [← h₁]
        norm_num
      · change β (2 * ((1 + w) / 2) - 1) = β w
        congr 1
        ring
  · let s : I := ⟨w, hw⟩
    refine (key (0, s) _ ?_).trans ?_
    · change ((1 - 0) * (1 - w) + 0 * max 0 (1 - 2 * w), 0 * min (2 * w) (2 - 2 * w),
        (1 - 0) * w + 0 * max 0 (2 * w - 1)) = (1 - w, 0, w)
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
    · rw [H.apply_zero]
      rfl

/-! ## The skeleton -/

/-- The points of the standard simplex that are contained in a triangle. -/
def Skeleton (Q : Type*) [Fintype Q] : Set (Q → ℝ) :=
  {x | (∀ q, 0 ≤ x q) ∧ ∑ q, x q = 1 ∧ (Finset.univ.filter fun q => x q ≠ 0).card ≤ 3}

section

variable {X Q : Type*} [TopologicalSpace X] [Fintype Q] [LinearOrder Q]

/-- The value at `x` of the map that is given on vertices, edges and triangles. -/
inductive Val (a : Q → X) (p : Q → Q → ℝ → X) (t : Q → Q → Q → ℝ × ℝ × ℝ → X) (x : Q → ℝ) : X → Prop
  | vertex (i : Q) (hi : x i ≠ 0) (h : ∀ q, x q ≠ 0 → q = i) : Val a p t x (a i)
  | edge (i j : Q) (hij : i < j) (hi : x i ≠ 0) (hj : x j ≠ 0) (h : ∀ q, x q ≠ 0 → q = i ∨ q = j) :
      Val a p t x (p i j (x j))
  | triangle (i j l : Q) (hij : i < j) (hjl : j < l) (hi : x i ≠ 0) (hj : x j ≠ 0) (hl : x l ≠ 0)
      (h : ∀ q, x q ≠ 0 → q = i ∨ q = j ∨ q = l) : Val a p t x (t i j l (x i, x j, x l))

omit [TopologicalSpace X] [Fintype Q] in
lemma Val.unique {a : Q → X} {p : Q → Q → ℝ → X} {t : Q → Q → Q → ℝ × ℝ × ℝ → X} {x : Q → ℝ} {y y' : X}
    (h : Val a p t x y) (h' : Val a p t x y') : y = y' := by
  rcases h with ⟨i, hi, h⟩ | ⟨i, j, hij, hi, hj, h⟩ | ⟨i, j, l, hij, hjl, hi, hj, hl, h⟩ <;>
    rcases h' with ⟨i', hi', h'⟩ | ⟨i', j', hij', hi', hj', h'⟩ |
      ⟨i', j', l', hij', hjl', hi', hj', hl', h'⟩
  · rw [h i' hi']
  · have := h i' hi'
    have := h j' hj'
    order
  · have := h i' hi'
    have := h j' hj'
    order
  · have := h' i hi
    have := h' j hj
    order
  · have h1 := h i' hi'
    have h2 := h j' hj'
    have h3 : i' = i := by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> order
    have h4 : j' = j := by rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> order
    rw [h3, h4]
  · have h1 := h i' hi'
    have h2 := h j' hj'
    have h3 := h l' hl'
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> order
  · have := h' i hi
    have := h' j hj
    order
  · have h1 := h' i hi
    have h2 := h' j hj
    have h3 := h' l hl
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> order
  · have h1 := h i' hi'
    have h2 := h j' hj'
    have h3 := h l' hl'
    obtain ⟨h4, h5, h6⟩ : i' = i ∧ j' = j ∧ l' = l := by
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
        first | exact ⟨h1, h2, h3⟩ | (exfalso; order)
    rw [h4, h5, h6]

/-- **Maps from a skeleton.** -/
theorem exists_map_skeleton (hQ : 3 ≤ Fintype.card Q) (A : Q → Set X)
    (hA : ∀ i j l, IsSimplyConnected (A i ∪ A j ∪ A l)) :
    ∃ ψ : (Q → ℝ) → X, ContinuousOn ψ (Skeleton Q) ∧ ∀ x ∈ Skeleton Q, ∃ q, x q ≠ 0 ∧ ψ x ∈ A q := by
  have hne : ∀ i, (A i).Nonempty := fun i => by
    obtain ⟨x, (h | h) | h⟩ := (hA i i i).nonempty <;> exact ⟨x, h⟩
  choose a ha using hne
  have hpath : ∀ i j, ∃ p : ℝ → X, Continuous p ∧ (∀ r, p r ∈ A i ∪ A j) ∧ p 0 = a i ∧ p 1 = a j := by
    intro i j
    have h1 := (hA i j j).isPathConnected
    rw [union_assoc, union_self] at h1
    obtain ⟨γ, hγ⟩ := h1.joinedIn (a i) (Or.inl (ha i)) (a j) (Or.inr (ha j))
    exact ⟨γ.extend, γ.continuous_extend, fun r => hγ _, γ.extend_zero, γ.extend_one⟩
  choose p hp hpA hp0 hp1 using hpath
  have htri : ∀ i j l, ∃ t : ℝ × ℝ × ℝ → X, ContinuousOn t Triangle ∧ (∀ x, t x ∈ A i ∪ A j ∪ A l) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, t (1 - v, v, 0) = p i j v) ∧
      (∀ w ∈ Icc (0 : ℝ) 1, t (0, 1 - w, w) = p j l w) ∧
      ∀ w ∈ Icc (0 : ℝ) 1, t (1 - w, 0, w) = p i l w := by
    intro i j l
    have : SimplyConnectedSpace ↥(A i ∪ A j ∪ A l) := hA i j l
    obtain ⟨t, h1, h2, h3, h4⟩ := exists_fill (S := ↥(A i ∪ A j ∪ A l))
      (α := fun r => ⟨p i j r, Or.inl (hpA i j r)⟩)
      (β := fun r => ⟨p j l r, (hpA j l r).imp Or.inr id⟩)
      (γ := fun r => ⟨p i l r, (hpA i l r).imp Or.inl id⟩)
      ((hp i j).subtype_mk _) ((hp j l).subtype_mk _) ((hp i l).subtype_mk _)
      (Subtype.ext ((hp0 i j).trans (hp0 i l).symm)) (Subtype.ext ((hp1 i j).trans (hp0 j l).symm))
      (Subtype.ext ((hp1 j l).trans (hp1 i l).symm))
    exact ⟨fun x => (t x).1, continuous_subtype_val.comp_continuousOn h1, fun x => (t x).2,
      fun v hv => congrArg Subtype.val (h2 v hv), fun v hv => congrArg Subtype.val (h3 v hv),
      fun v hv => congrArg Subtype.val (h4 v hv)⟩
  choose t ht htA ht1 ht2 ht3 using htri
  -- the values on a triangle
  have hval : ∀ x ∈ Skeleton Q, ∀ i j l, i < j → j < l → (∀ q, x q ≠ 0 → q = i ∨ q = j ∨ q = l) →
      (x i, x j, x l) ∈ Triangle ∧ Val a p t x (t i j l (x i, x j, x l)) := by
    intro x hx i j l hij hjl hs
    have hsum : x i + x j + x l = 1 := by
      rw [← hx.2.1, ← Finset.sum_subset (Finset.subset_univ {i, j, l}) fun q _ hq => ?_]
      · rw [Finset.sum_insert (by simp [hij.ne, (hij.trans hjl).ne]),
          Finset.sum_insert (by simp [hjl.ne]), Finset.sum_singleton, add_assoc]
      · by_contra h
        exact hq (by simpa using hs q h)
    refine ⟨⟨⟨hx.1 i, hx.1 j, hx.1 l⟩, hsum⟩, ?_⟩
    have h0i := hx.1 i
    have h0j := hx.1 j
    have h0l := hx.1 l
    by_cases hi : x i = 0 <;> by_cases hj : x j = 0 <;> by_cases hl : x l = 0
    · rw [hi, hj, hl] at hsum; norm_num at hsum
    · have h1 : x l = 1 := by linarith
      have h2 : t i j l (x i, x j, x l) = a l := by
        rw [hi, hj, h1, ← hp1 j l, ← ht2 i j l 1 ⟨zero_le_one, le_rfl⟩, sub_self]
      rw [h2]
      refine .vertex l hl fun q hq => ?_
      rcases hs q hq with rfl | rfl | rfl
      exacts [absurd hi hq, absurd hj hq, rfl]
    · have h1 : x j = 1 := by linarith
      have h2 : t i j l (x i, x j, x l) = a j := by
        rw [hi, hl, h1, ← hp0 j l, ← ht2 i j l 0 ⟨le_rfl, zero_le_one⟩, sub_zero]
      rw [h2]
      refine .vertex j hj fun q hq => ?_
      rcases hs q hq with rfl | rfl | rfl
      exacts [absurd hi hq, rfl, absurd hl hq]
    · have h2 : t i j l (x i, x j, x l) = p j l (x l) := by
        rw [← ht2 i j l (x l) ⟨h0l, by linarith⟩, hi, show 1 - x l = x j by linarith]
      rw [h2]
      refine .edge j l hjl hj hl fun q hq => ?_
      rcases hs q hq with rfl | h | h
      exacts [absurd hi hq, Or.inl h, Or.inr h]
    · have h1 : x i = 1 := by linarith
      have h2 : t i j l (x i, x j, x l) = a i := by
        rw [hj, hl, h1, ← hp0 i j, ← ht1 i j l 0 ⟨le_rfl, zero_le_one⟩, sub_zero]
      rw [h2]
      refine .vertex i hi fun q hq => ?_
      rcases hs q hq with rfl | rfl | rfl
      exacts [rfl, absurd hj hq, absurd hl hq]
    · have h2 : t i j l (x i, x j, x l) = p i l (x l) := by
        rw [← ht3 i j l (x l) ⟨h0l, by linarith⟩, hj, show 1 - x l = x i by linarith]
      rw [h2]
      refine .edge i l (hij.trans hjl) hi hl fun q hq => ?_
      rcases hs q hq with h | rfl | h
      exacts [Or.inl h, absurd hj hq, Or.inr h]
    · have h2 : t i j l (x i, x j, x l) = p i j (x j) := by
        rw [← ht1 i j l (x j) ⟨h0j, by linarith⟩, hl, show 1 - x j = x i by linarith]
      rw [h2]
      refine .edge i j hij hi hj fun q hq => ?_
      rcases hs q hq with h | h | rfl
      exacts [Or.inl h, Or.inr h, absurd hl hq]
    · exact .triangle i j l hij hjl hi hj hl hs
  -- the triangles cover the skeleton
  have hcov : ∀ x ∈ Skeleton Q, ∃ i j l, i < j ∧ j < l ∧ ∀ q, x q ≠ 0 → q = i ∨ q = j ∨ q = l := by
    intro x hx
    obtain ⟨s, hs, -, hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hx.2.2
      (by rwa [Finset.card_univ])
    let e := s.orderEmbOfFin hcard
    refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), fun q hq => ?_⟩
    have h1 : q ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hs (by simpa using hq)
    obtain ⟨k, rfl⟩ := h1
    fin_cases k
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have hex : ∀ x ∈ Skeleton Q, ∃ y, Val a p t x y := fun x hx => by
    obtain ⟨i, j, l, h1, h2, h3⟩ := hcov x hx
    exact ⟨_, (hval x hx i j l h1 h2 h3).2⟩
  have : Nonempty X := ⟨a (Fintype.card_pos_iff.1 (by omega) : Nonempty Q).some⟩
  choose! ψ hψ using hex
  refine ⟨ψ, ?_, fun x hx => ?_⟩
  · let K : Q × Q × Q → Set (Q → ℝ) := fun τ => {x | τ.1 < τ.2.1 ∧ τ.2.1 < τ.2.2 ∧ (∀ q, 0 ≤ x q) ∧
      ∑ q, x q = 1 ∧ ∀ q, q ≠ τ.1 → q ≠ τ.2.1 → q ≠ τ.2.2 → x q = 0}
    have hK : ∀ τ, IsClosed (K τ) := by
      intro τ
      simp only [K, Set.ofPred_and, Set.ofPred_forall]
      refine isClosed_const.inter (isClosed_const.inter (.inter ?_ (.inter ?_ ?_)))
      · exact isClosed_iInter fun q => isClosed_le continuous_const (continuous_apply q)
      · exact isClosed_eq (continuous_finsetSum _ fun q _ => continuous_apply q) continuous_const
      · exact isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_iInter fun _ => isClosed_eq (continuous_apply q) continuous_const
    have hsupp : ∀ τ, ∀ x ∈ K τ, ∀ q, x q ≠ 0 → q = τ.1 ∨ q = τ.2.1 ∨ q = τ.2.2 := by
      rintro τ x ⟨-, -, -, -, h⟩ q hq
      by_contra h'
      push Not at h'
      exact hq (h q h'.1 h'.2.1 h'.2.2)
    have hKS : ∀ τ, ∀ x ∈ K τ, x ∈ Skeleton Q := by
      intro τ x hx
      refine ⟨hx.2.2.1, hx.2.2.2.1, (Finset.card_le_card (t := {τ.1, τ.2.1, τ.2.2}) fun q hq => ?_).trans
        Finset.card_le_three⟩
      simpa using hsupp τ x hx q (by simpa using hq)
    refine ContinuousOn.mono (s := ⋃ τ, K τ) ((locallyFinite_of_finite K).continuousOn_iUnion hK
      fun τ => ?_) fun x hx => ?_
    · have h1 : ContinuousOn (fun x : Q → ℝ => t τ.1 τ.2.1 τ.2.2 (x τ.1, x τ.2.1, x τ.2.2)) (K τ) := by
        refine (ht τ.1 τ.2.1 τ.2.2).comp (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
        exact (hval x (hKS τ x hx) _ _ _ hx.1 hx.2.1 (hsupp τ x hx)).1
      refine h1.congr fun x hx => ?_
      exact (hψ x (hKS τ x hx)).unique (hval x (hKS τ x hx) _ _ _ hx.1 hx.2.1 (hsupp τ x hx)).2
    · obtain ⟨i, j, l, h1, h2, h3⟩ := hcov x hx
      refine Set.mem_iUnion.2 ⟨(i, j, l), h1, h2, hx.1, hx.2.1, fun q hi hj hl => ?_⟩
      by_contra hq
      rcases h3 q hq with h | h | h
      exacts [hi h, hj h, hl h]
  · have h := hψ x hx
    generalize ψ x = y at h
    rcases h with ⟨i, hi, -⟩ | ⟨i, j, -, hi, hj, -⟩ | ⟨i, j, l, -, -, hi, hj, hl, -⟩
    · exact ⟨i, hi, ha i⟩
    · rcases hpA i j (x j) with h | h
      exacts [⟨i, hi, h⟩, ⟨j, hj, h⟩]
    · rcases htA i j l (x i, x j, x l) with (h | h) | h
      exacts [⟨i, hi, h⟩, ⟨j, hj, h⟩, ⟨l, hl, h⟩]

end

end TreeTreewidthGrids

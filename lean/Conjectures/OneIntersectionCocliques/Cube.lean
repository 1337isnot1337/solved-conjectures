import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Conjectures.OneIntersectionCocliques.Scheme

/-!
# Exchanging the points of a member

Let `A` be a `k`-set and let `b` be an injection of `A` into the complement of `A`. The sets
`T ∪ b(A \ T)`, `T ⊆ A`, form a cube. A function in `U 2` is quadratic on this cube, so its value
at `A` is determined by its values at the subsets `T` with at most two elements. Applied to a
family without intersections of size one, this excludes two disjoint members and forces the family
to contain a 2-star.
-/

namespace OneIntersectionCocliques

open Finset

variable {α : Type*} [DecidableEq α]

/-- The set obtained from `A` by replacing each point `i ∉ T` by `b i`. -/
def exch (A : Finset α) (b : α → α) (T : Finset α) : Finset α := T ∪ (A \ T).image b

theorem exch_inter {A : Finset α} {b : α → α} (hb : ∀ i ∈ A, b i ∉ A) {T : Finset α}
    (hT : T ⊆ A) : exch A b T ∩ A = T := by
  ext x
  simp only [exch, mem_inter, mem_union, mem_image, mem_sdiff]
  constructor
  · rintro ⟨h | ⟨i, hi, rfl⟩, h2⟩
    · exact h
    · exact absurd h2 (hb i hi.1)
  · intro h; exact ⟨Or.inl h, hT h⟩

theorem card_exch {A : Finset α} {b : α → α} (hb : ∀ i ∈ A, b i ∉ A) (hi : Set.InjOn b A)
    {T : Finset α} (hT : T ⊆ A) : (exch A b T).card = A.card := by
  rw [exch, card_union_of_disjoint, card_image_of_injOn, card_sdiff_of_subset hT]
  · have := card_le_card hT; omega
  · exact hi.mono (by intro x hx; exact (mem_sdiff.1 (mem_coe.1 hx)).1)
  · rw [disjoint_left]
    rintro x hx h
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    exact hb i (mem_sdiff.1 hi).1 (hT hx)

theorem exch_full (A : Finset α) (b : α → α) : exch A b A = A := by simp [exch]

theorem exch_empty (A : Finset α) (b : α → α) : exch A b ∅ = A.image b := by simp [exch]

/-- Membership of a point in the exchanged set is an affine function of `T`. -/
theorem mem_exch {A : Finset α} {b : α → α} (hb : ∀ i ∈ A, b i ∉ A) (hi : Set.InjOn b A)
    {T : Finset α} (hT : T ⊆ A) (p : α) :
    (if p ∈ exch A b T then (1 : ℝ) else 0) = (∑ i ∈ A, if b i = p then (1 : ℝ) else 0)
      + ∑ i ∈ T, ((if i = p then (1 : ℝ) else 0) - if b i = p then 1 else 0) := by
  have h1 : ∀ T' ⊆ A, (∑ i ∈ T', if b i = p then (1 : ℝ) else 0)
      = if p ∈ T'.image b then 1 else 0 := by
    intro T' hT'
    split_ifs with h
    · obtain ⟨i, hi', rfl⟩ := mem_image.1 h
      rw [sum_eq_single i]
      · simp
      · intro j hj hne
        exact ite_eq_right fun h => hne (hi (hT' hj) (hT' hi') h)
      · exact fun h => absurd hi' h
    · refine sum_eq_zero fun i hi' => ite_eq_right fun h' => h (mem_image.2 ⟨i, hi', h'⟩)
  rw [sum_sub_distrib, ← sum_sdiff hT, h1 _ sdiff_subset, sum_ite_eq' T p]
  have hd : p ∈ T → p ∉ (A \ T).image b := by
    intro hp h
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h
    exact hb i (mem_sdiff.1 hi).1 (hT hp)
  simp only [exch, mem_union]
  by_cases h : p ∈ T
  · simp [h, hd h]
  · simp only [h, ite_false, zero_sub, add_neg_cancel_right]
    exact if_congr (or_iff_right not_false) rfl rfl

theorem quad_identity (A : Finset α) (x y : ℝ) (s t : α → ℝ) :
    2 * ((x + ∑ i ∈ A, s i) * (y + ∑ i ∈ A, t i)) = 2 * (x * y)
      + ∑ i ∈ A, 2 * ((x + s i) * (y + t i) - x * y)
      + ∑ i ∈ A, ∑ j ∈ A.erase i, ((x + (s i + s j)) * (y + (t i + t j)) - (x + s i) * (y + t i)
          - (x + s j) * (y + t j) + x * y) := by
  have h1 : ∀ i ∈ A, ∑ j ∈ A.erase i, ((x + (s i + s j)) * (y + (t i + t j))
      - (x + s i) * (y + t i) - (x + s j) * (y + t j) + x * y)
      = s i * (∑ j ∈ A, t j) + (∑ j ∈ A, s j) * t i - 2 * (s i * t i) := by
    intro i hi
    have : ∀ j ∈ A.erase i, ((x + (s i + s j)) * (y + (t i + t j))
      - (x + s i) * (y + t i) - (x + s j) * (y + t j) + x * y) = s i * t j + s j * t i := by
      intro j _; ring
    rw [sum_congr rfl this, sum_erase_eq_sub hi, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  have h2 : ∀ i ∈ A, 2 * ((x + s i) * (y + t i) - x * y)
      = 2 * x * t i + 2 * y * s i + 2 * (s i * t i) := by intro i _; ring
  rw [sum_congr rfl h1, sum_congr rfl h2]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

/-- `F` is quadratic on every cube of exchanged `k`-sets. -/
def CubeQuadratic (k : ℕ) (F : Finset α → ℝ) : Prop :=
  ∀ (A : Finset α) (b : α → α), A.card = k → (∀ i ∈ A, b i ∉ A) → Set.InjOn b A →
    2 * F A = 2 * F (exch A b ∅) + ∑ i ∈ A, 2 * (F (exch A b {i}) - F (exch A b ∅))
      + ∑ i ∈ A, ∑ j ∈ A.erase i, (F (exch A b {i, j}) - F (exch A b {i}) - F (exch A b {j})
          + F (exch A b ∅))

/-- Extension by zero of a function on `k`-sets to all sets. -/
noncomputable def ext0 {k : ℕ} (f : Fun α k) (K : Finset α) : ℝ :=
  if h : K.card = k then f ⟨K, h⟩ else 0

theorem cube_of_mem_U {k : ℕ} {f : Fun α k} (hf : f ∈ U α k 2) :
    CubeQuadratic k (ext0 f) := by
  intro A b hA hb hi
  have hc : ∀ T ⊆ A, (exch A b T).card = k := fun T hT => (card_exch hb hi hT).trans hA
  have c0 := hc ∅ (empty_subset _)
  have c1 : ∀ i ∈ A, (exch A b {i}).card = k := fun i h => hc _ (singleton_subset_iff.2 h)
  have c2 : ∀ i ∈ A, ∀ j ∈ A.erase i, (exch A b {i, j}).card = k := fun i h j h' =>
    hc _ (insert_subset h (singleton_subset_iff.2 (mem_of_mem_erase h')))
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨J, hJ, rfl⟩ := hx
    obtain ⟨p, r, hpr, rfl⟩ := card_eq_two.1 hJ
    have e : ∀ T ⊆ A, ext0 (incl k {p, r}) (exch A b T) =
        ((∑ i ∈ A, if b i = p then (1 : ℝ) else 0)
          + ∑ i ∈ T, ((if i = p then (1 : ℝ) else 0) - if b i = p then 1 else 0)) *
        ((∑ i ∈ A, if b i = r then (1 : ℝ) else 0)
          + ∑ i ∈ T, ((if i = r then (1 : ℝ) else 0) - if b i = r then 1 else 0)) := by
      intro T hT
      rw [← mem_exch hb hi hT p, ← mem_exch hb hi hT r, ext0, dite_eq_left (hc T hT), incl_apply]
      by_cases h1 : p ∈ exch A b T <;> by_cases h2 : r ∈ exch A b T <;>
        simp [insert_subset_iff, h1, h2]
    have eA := e A subset_rfl
    rw [exch_full] at eA
    have e0 := e ∅ (empty_subset _)
    rw [sum_empty, sum_empty, add_zero, add_zero] at e0
    have e1 := fun i (h : i ∈ A) => e {i} (singleton_subset_iff.2 h)
    simp only [sum_singleton] at e1
    rw [eA, quad_identity, e0]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · exact sum_congr rfl fun i h => by rw [e1 i h]
    · refine sum_congr rfl fun i h => sum_congr rfl fun j h' => ?_
      have hj := mem_of_mem_erase h'
      rw [e1 i h, e1 j hj, e {i, j} (insert_subset h (singleton_subset_iff.2 hj)),
        sum_pair (ne_of_mem_erase h').symm, sum_pair (ne_of_mem_erase h').symm]
  | zero => simp [ext0]
  | add x y _ _ hx hy =>
    have e : ∀ K, ext0 (x + y) K = ext0 x K + ext0 y K := by
      intro K; unfold ext0; split_ifs <;> simp
    simp only [e]
    calc _ = 2 * ext0 x A + 2 * ext0 y A := by ring
      _ = _ := by
        rw [hx, hy]
        simp only [mul_sub, mul_add, sum_add_distrib, sum_sub_distrib]
        ring
  | smul c x _ hx =>
    have e : ∀ K, ext0 (c • x) K = c * ext0 x K := by
      intro K; unfold ext0; split_ifs <;> simp
    simp only [e]
    calc _ = c * (2 * ext0 x A) := by ring
      _ = _ := by
        rw [hx]
        simp only [mul_add, mul_sum]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring) ?_) ?_
        · exact sum_congr rfl fun i _ => by ring
        · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- An injection of `S ∪ T` that maps `S` to `P` and `T` to `C`. -/
theorem exists_glue {S T P C : Finset α} (h1 : S.card = P.card) (h2 : T.card = C.card)
    (hPC : Disjoint P C) : ∃ b : α → α, (∀ i ∈ S, b i ∈ P) ∧ (∀ i ∈ T, i ∉ S → b i ∈ C) ∧
      Set.InjOn b (S ∪ T : Finset α) := by
  let e1 := Finset.equivOfCardEq h1
  let e2 := Finset.equivOfCardEq h2
  refine ⟨fun i => if h : i ∈ S then e1 ⟨i, h⟩ else if h : i ∈ T then e2 ⟨i, h⟩ else i,
    ?_, ?_, ?_⟩
  · intro i hi; simp [hi]
  · intro i hi hS; simp [hi, hS]
  · intro i hi j hj hij
    have hi := mem_coe.1 hi
    have hj := mem_coe.1 hj
    rw [mem_union] at hi hj
    rw [disjoint_left] at hPC
    by_cases a : i ∈ S <;> by_cases c : j ∈ S <;> simp only [a, c, dite_true, dite_false] at hij
    · simpa using e1.injective (Subtype.ext hij)
    · have hj' := hj.resolve_left c
      simp only [hj', dite_true] at hij
      exact absurd (e2 ⟨j, hj'⟩).2 (hij ▸ hPC (e1 ⟨i, a⟩).2)
    · have hi' := hi.resolve_left a
      simp only [hi', dite_true] at hij
      exact absurd (e2 ⟨i, hi'⟩).2 (hij ▸ hPC (e1 ⟨j, c⟩).2)
    · simp only [hi.resolve_left a, hj.resolve_left c, dite_true] at hij
      simpa using e2.injective (Subtype.ext hij)

/-! ### Families -/

section Family

variable {k : ℕ} {𝓕 : Finset (Finset α)}

/-- Two members of the family cannot be disjoint. This is where `k ≥ 4` is used. -/
theorem not_disjoint (hk : 4 ≤ k) (hcard : ∀ K ∈ 𝓕, K.card = k)
    (hone : ∀ K ∈ 𝓕, ∀ L ∈ 𝓕, (K ∩ L).card ≠ 1)
    (hquad : CubeQuadratic k fun K => if K ∈ 𝓕 then (1 : ℝ) else 0)
    {A B : Finset α} (hA : A ∈ 𝓕) (hB : B ∈ 𝓕) : ¬ Disjoint A B := by
  intro hd
  obtain ⟨b, _, hb, hi⟩ := exists_glue (S := ∅) (T := A) (P := ∅) (C := B) rfl
    ((hcard A hA).trans (hcard B hB).symm) (disjoint_empty_left _)
  rw [empty_union] at hi
  have hbA : ∀ i ∈ A, b i ∉ A := fun i h h' =>
    disjoint_left.1 hd h' (hb i h (notMem_empty i))
  have hB' : exch A b ∅ = B := by
    rw [exch_empty]
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, h, rfl⟩ := mem_image.1 hx
      exact hb i h (notMem_empty i)
    · rw [card_image_of_injOn hi, hcard A hA, hcard B hB]
  have h1 : ∀ i ∈ A, exch A b {i} ∉ 𝓕 := by
    intro i h hF
    apply hone _ hF _ hA
    rw [exch_inter hbA (singleton_subset_iff.2 h), card_singleton]
  have key := hquad A b (hcard A hA) hbA hi
  simp only [hA, hB', hB, ite_true] at key
  have e1 : ∑ i ∈ A, 2 * ((if exch A b {i} ∈ 𝓕 then (1 : ℝ) else 0) - 1) = -2 * k := by
    rw [sum_congr rfl fun i h => by rw [ite_eq_right (h1 i h)], sum_const, hcard A hA,
      nsmul_eq_mul]
    ring
  have e2 : (k : ℝ) * (k - 1) ≤ ∑ i ∈ A, ∑ j ∈ A.erase i,
      ((if exch A b {i, j} ∈ 𝓕 then (1 : ℝ) else 0) - (if exch A b {i} ∈ 𝓕 then (1 : ℝ) else 0)
        - (if exch A b {j} ∈ 𝓕 then (1 : ℝ) else 0) + 1) := by
    have : ∀ i ∈ A, ((k : ℝ) - 1) ≤ ∑ j ∈ A.erase i,
      ((if exch A b {i, j} ∈ 𝓕 then (1 : ℝ) else 0) - (if exch A b {i} ∈ 𝓕 then (1 : ℝ) else 0)
        - (if exch A b {j} ∈ 𝓕 then (1 : ℝ) else 0) + 1) := by
      intro i h
      have hc : ((A.erase i).card : ℝ) = k - 1 := by
        rw [card_erase_of_mem h, hcard A hA, Nat.cast_sub (by omega)]; simp
      rw [← hc, card_eq_sum_ones, Nat.cast_sum]
      refine sum_le_sum fun j hj => ?_
      rw [ite_eq_right (h1 i h), ite_eq_right (h1 j (mem_of_mem_erase hj))]
      split_ifs <;> norm_num
    have := card_nsmul_le_sum A _ _ this
    rwa [hcard A hA, nsmul_eq_mul] at this
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  rw [e1] at key
  nlinarith

/-- If `A` is a member and `b(A)` is not, some member arises from `A` by exchanging all but two
points. -/
theorem exists_pair (hcard : ∀ K ∈ 𝓕, K.card = k)
    (hone : ∀ K ∈ 𝓕, ∀ L ∈ 𝓕, (K ∩ L).card ≠ 1)
    (hquad : CubeQuadratic k fun K => if K ∈ 𝓕 then (1 : ℝ) else 0)
    {A : Finset α} (hA : A ∈ 𝓕) {b : α → α} (hb : ∀ i ∈ A, b i ∉ A) (hi : Set.InjOn b A)
    (h0 : exch A b ∅ ∉ 𝓕) : ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ exch A b {i, j} ∈ 𝓕 := by
  by_contra hne
  push Not at hne
  have h1 : ∀ i ∈ A, exch A b {i} ∉ 𝓕 := by
    intro i h hF
    apply hone _ hF _ hA
    rw [exch_inter hb (singleton_subset_iff.2 h), card_singleton]
  have key := hquad A b (hcard A hA) hb hi
  simp only [hA, h0, ite_true, ite_false] at key
  rw [sum_eq_zero fun i h => by rw [ite_eq_right (h1 i h)]; ring,
    sum_eq_zero fun i h => sum_eq_zero fun j hj => by
      rw [ite_eq_right (h1 i h), ite_eq_right (h1 j (mem_of_mem_erase hj)),
        ite_eq_right (hne i h j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm)]; ring] at key
  norm_num at key

variable [Fintype α]

/-- If members `A` and `B` have exactly the pair `S` in common, every `k`-set `K ⊇ S` that has no
other point in `A ∪ B` is a member. -/
theorem sunflower (hk : 4 ≤ k) (hn : 3 * k ≤ Fintype.card α + 2)
    (hcard : ∀ K ∈ 𝓕, K.card = k) (hone : ∀ K ∈ 𝓕, ∀ L ∈ 𝓕, (K ∩ L).card ≠ 1)
    (hquad : CubeQuadratic k fun K => if K ∈ 𝓕 then (1 : ℝ) else 0)
    {A B S K : Finset α} (hA : A ∈ 𝓕) (hB : B ∈ 𝓕) (hS : A ∩ B = S) (hS2 : S.card = 2)
    (hK : K.card = k) (hSK : S ⊆ K) (hKA : K ∩ A = S) (hKB : K ∩ B = S) : K ∈ 𝓕 := by
  have hSA : S ⊆ A := hS ▸ inter_subset_left
  obtain ⟨P, hP, hP2⟩ : ∃ P ⊆ (A ∪ B ∪ K)ᶜ, P.card = 2 := by
    apply exists_subset_card_eq
    have h1 := card_union_add_card_inter A B
    have h2 := card_union_add_card_inter (A ∪ B) K
    have h3 : S ⊆ (A ∪ B) ∩ K := subset_inter (hSA.trans subset_union_left) hSK
    have h4 := card_le_card h3
    rw [hS] at h1
    rw [card_compl]
    have := hcard A hA
    have := hcard B hB
    omega
  have hP' : ∀ x ∈ P, x ∉ A ∧ x ∉ B ∧ x ∉ K := by
    intro x hx
    simpa [and_assoc] using hP hx
  have hR : ∀ x ∈ K \ S, x ∉ A ∧ x ∉ B := by
    intro x hx
    rw [mem_sdiff] at hx
    exact ⟨fun h => hx.2 (hKA ▸ mem_inter.2 ⟨hx.1, h⟩), fun h => hx.2 (hKB ▸ mem_inter.2 ⟨hx.1, h⟩)⟩
  have hPR : Disjoint P (K \ S) := by
    rw [disjoint_left]; intro x hx h; exact (hP' x hx).2.2 (mem_sdiff.1 h).1
  have hc : (A \ S).card = (K \ S).card := by
    rw [card_sdiff_of_subset hSA, card_sdiff_of_subset hSK, hcard A hA, hK]
  obtain ⟨b, hb1, hb2, hi⟩ := exists_glue (hS2.trans hP2.symm) hc hPR
  rw [union_sdiff_of_subset hSA] at hi
  have hb2' : ∀ i ∈ A \ S, b i ∈ K \ S := fun i h => hb2 i h (mem_sdiff.1 h).2
  have hb : ∀ i ∈ A, b i ∉ A ∧ b i ∉ B := by
    intro i h
    by_cases hs : i ∈ S
    · exact ⟨(hP' _ (hb1 i hs)).1, (hP' _ (hb1 i hs)).2.1⟩
    · exact hR _ (hb2' i (mem_sdiff.2 ⟨h, hs⟩))
  have h0 : exch A b ∅ ∉ 𝓕 := by
    intro hF
    apply not_disjoint hk hcard hone hquad hF hA
    rw [disjoint_iff_inter_eq_empty, exch_inter (fun i h => (hb i h).1) (empty_subset _)]
  obtain ⟨i, hiA, j, hjA, hij, hL⟩ := exists_pair hcard hone hquad hA (fun i h => (hb i h).1) hi h0
  have hLB : exch A b {i, j} ∩ B ⊆ {i, j} := by
    intro x hx
    rw [mem_inter, exch, mem_union] at hx
    rcases hx with ⟨hx | hx, hB'⟩
    · exact hx
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact absurd hB' (hb y (mem_sdiff.1 hy).1).2
  have hL2 : 2 ≤ (exch A b {i, j} ∩ B).card := by
    have h1 := hone _ hL _ hB
    have h2 : (exch A b {i, j} ∩ B).card ≠ 0 := fun h =>
      not_disjoint hk hcard hone hquad hL hB (disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h))
    omega
  have hij2 : ({i, j} : Finset α).card = 2 := card_pair hij
  have he := eq_of_subset_of_card_le hLB (by rw [hij2]; exact hL2)
  have hSe : ({i, j} : Finset α) = S := by
    apply eq_of_subset_of_card_le _ (by rw [hS2, hij2])
    rw [← hS]
    exact subset_inter (insert_subset hiA (singleton_subset_iff.2 hjA))
      (he ▸ inter_subset_right)
  rw [hSe, exch] at hL
  have him : (A \ S).image b = K \ S := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact hb2' y hy
    · rw [card_image_of_injOn (hi.mono (by intro x hx; exact (mem_sdiff.1 (mem_coe.1 hx)).1)), hc]
  rwa [him, union_sdiff_of_subset hSK] at hL

/-- Room for a further `k`-set through `S` avoiding three given ones outside `S`. -/
theorem exists_petal (hk : 2 ≤ k) (hn : 4 * k ≤ Fintype.card α + 6) {S X Y Z : Finset α}
    (hS : S.card = 2) (hX : X.card = k) (hY : Y.card = k) (hZ : Z.card = k)
    (hSX : S ⊆ X) (hSY : S ⊆ Y) (hSZ : S ⊆ Z) :
    ∃ M : Finset α, M.card = k ∧ S ⊆ M ∧ M ∩ X = S ∧ M ∩ Y = S ∧ M ∩ Z = S := by
  obtain ⟨R, hR, hRc⟩ : ∃ R ⊆ (X ∪ Y ∪ Z)ᶜ, R.card = k - 2 := by
    apply exists_subset_card_eq
    have h1 := card_union_add_card_inter X Y
    have h2 := card_union_add_card_inter (X ∪ Y) Z
    have h3 := card_le_card (subset_inter hSX hSY)
    have h4 := card_le_card (subset_inter (hSX.trans subset_union_left) hSZ : S ⊆ (X ∪ Y) ∩ Z)
    rw [card_compl]
    omega
  have hR' : ∀ x ∈ R, x ∉ X ∧ x ∉ Y ∧ x ∉ Z := by
    intro x hx
    simpa [and_assoc] using hR hx
  have aux : ∀ W : Finset α, S ⊆ W → (∀ x ∈ R, x ∉ W) → (S ∪ R) ∩ W = S := by
    intro W h1 h2
    ext x
    have := @h1 x
    have := h2 x
    simp only [mem_inter, mem_union]
    tauto
  refine ⟨S ∪ R, ?_, subset_union_left, aux X hSX fun x h => (hR' x h).1,
    aux Y hSY fun x h => (hR' x h).2.1, aux Z hSZ fun x h => (hR' x h).2.2⟩
  rw [card_union_of_disjoint, hS, hRc]
  · omega
  · rw [disjoint_left]; exact fun x hx h => (hR' x h).1 (hSX hx)

/-- A nonempty family without intersections of size one whose indicator function is quadratic on
cubes contains all `k`-sets through some pair of points. -/
theorem contains_star (hk : 4 ≤ k) (hn : 4 * k ≤ Fintype.card α + 6)
    (hcard : ∀ K ∈ 𝓕, K.card = k) (hone : ∀ K ∈ 𝓕, ∀ L ∈ 𝓕, (K ∩ L).card ≠ 1)
    (hquad : CubeQuadratic k fun K => if K ∈ 𝓕 then (1 : ℝ) else 0) (hne : 𝓕.Nonempty) :
    ∃ S : Finset α, S.card = 2 ∧ ∀ K : Finset α, K.card = k → S ⊆ K → K ∈ 𝓕 := by
  have hn3 : 3 * k ≤ Fintype.card α + 2 := by omega
  obtain ⟨A, hA⟩ := hne
  obtain ⟨C, hC, hCc⟩ : ∃ C ⊆ Aᶜ, C.card = k := by
    apply exists_subset_card_eq
    rw [card_compl, hcard A hA]
    omega
  obtain ⟨b, _, hb, hi⟩ := exists_glue (S := ∅) (T := A) (P := ∅) (C := C) rfl
    ((hcard A hA).trans hCc.symm) (disjoint_empty_left _)
  rw [empty_union] at hi
  have hbA : ∀ i ∈ A, b i ∉ A := fun i h => mem_compl.1 (hC (hb i h (notMem_empty i)))
  have h0 : exch A b ∅ ∉ 𝓕 := by
    intro hF
    apply not_disjoint hk hcard hone hquad hF hA
    rw [disjoint_iff_inter_eq_empty, exch_inter hbA (empty_subset _)]
  obtain ⟨i, hiA, j, hjA, hij, hB⟩ := exists_pair hcard hone hquad hA hbA hi h0
  have hS : A ∩ exch A b {i, j} = {i, j} := by
    rw [inter_comm]
    exact exch_inter hbA (insert_subset hiA (singleton_subset_iff.2 hjA))
  have hS2 : ({i, j} : Finset α).card = 2 := card_pair hij
  generalize ({i, j} : Finset α) = S at hS hS2 hB
  have hSA : S ⊆ A := hS ▸ inter_subset_left
  have hSB : S ⊆ exch A b S := subset_union_left
  refine ⟨S, hS2, fun K hK hSK => ?_⟩
  obtain ⟨M, hM, hSM, hMA, hMB, hMK⟩ := exists_petal (by omega) hn hS2 (hcard A hA) (hcard _ hB) hK
    hSA hSB hSK
  have hMF := sunflower hk hn3 hcard hone hquad hA hB hS hS2 hM hSM hMA hMB
  obtain ⟨N, hN, hSN, hNA, hNM, hNK⟩ := exists_petal (by omega) hn hS2 (hcard A hA) hM hK
    hSA hSM hSK
  have hNF := sunflower hk hn3 hcard hone hquad hA hMF (by rw [inter_comm]; exact hMA) hS2 hN hSN
    hNA hNM
  exact sunflower hk hn3 hcard hone hquad hMF hNF (by rw [inter_comm]; exact hNM) hS2 hK hSK
    (by rw [inter_comm]; exact hMK) (by rw [inter_comm]; exact hNK)

end Family

end OneIntersectionCocliques

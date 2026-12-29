import Conjectures.TreeTreewidthGrids.Filling
import Conjectures.TreeTreewidthGrids.FixedPoint
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The overlap lemma

* `exists_common_point`: let `f` be a continuous map from a space to a contractible complex of dimension
  at most two, and let `𝒵` be a family of sets such that all unions of three of them are simply connected.
  If the images are closed, then they have a common point.
* `exists_common_point_of_complexes`: Lemma 1.

In the written proof a fine subdivision of the complex is mapped to the space. Here the subdivision is
replaced by the points of a fine lattice near a given point. There are at most three of them for a point
of a triangle.
-/

namespace TreeTreewidthGrids

open scoped Classical
open Set

variable {W : Type*} [Fintype W]

/-- The points of a lattice in a simplex. -/
abbrev Lattice (W : Type*) (m : ℕ) : Type _ := W → Fin (m + 1)

/-- The weight of a lattice point at a point of the simplex. -/
noncomputable def weight (m : ℕ) (y : W → ℝ) (q : Lattice W m) : ℝ :=
  if ∑ v, (q v).val = m then max 0 (1 - ‖fun v => (m : ℝ) * y v - (q v).val‖) else 0

lemma weight_nonneg (m : ℕ) (y : W → ℝ) (q : Lattice W m) : 0 ≤ weight m y q := by
  unfold weight
  split_ifs
  exacts [le_max_left _ _, le_rfl]

lemma continuous_weight (m : ℕ) (q : Lattice W m) : Continuous fun y : W → ℝ => weight m y q := by
  unfold weight
  split_ifs
  · fun_prop
  · exact continuous_const

lemma weight_ne_zero_iff {m : ℕ} {y : W → ℝ} {q : Lattice W m} : weight m y q ≠ 0 ↔
    ∑ v, (q v).val = m ∧ ∀ v, |(m : ℝ) * y v - (q v).val| < 1 := by
  unfold weight
  split_ifs with h
  · have h1 : ‖fun v => (m : ℝ) * y v - (q v).val‖ < 1 ↔ ∀ v, |(m : ℝ) * y v - (q v).val| < 1 := by
      rw [pi_norm_lt_iff zero_lt_one]
      rfl
    rw [← h1]
    refine ⟨fun h2 => ⟨h, ?_⟩, fun h2 => ?_⟩
    · by_contra h3
      exact h2 (max_eq_left (by linarith [not_lt.1 h3]))
    · exact (lt_max_of_lt_right (by linarith [h2.2])).ne'
  · simp [h]

/-- Rounding. -/
lemma exists_weight_ne_zero (m : ℕ) {y : W → ℝ} (hy : ∀ v, 0 ≤ y v) (hy' : ∑ v, y v = 1) :
    ∃ q : Lattice W m, weight m y q ≠ 0 := by
  let a : W → ℝ := fun v => (m : ℝ) * y v
  have ha : ∀ v, 0 ≤ a v := fun v => mul_nonneg (Nat.cast_nonneg _) (hy v)
  have hsum : ∑ v, a v = m := by rw [← Finset.mul_sum, hy', mul_one]
  let N : Finset W := Finset.univ.filter fun v => (⌊a v⌋₊ : ℝ) ≠ a v
  have h1 : ∀ v, (⌊a v⌋₊ : ℝ) ≤ a v := fun v => Nat.floor_le (ha v)
  have h2 : ∀ v, a v < ⌊a v⌋₊ + 1 := fun v => Nat.lt_floor_add_one _
  have h3 : ∑ v, ⌊a v⌋₊ ≤ m := by
    have : ((∑ v, ⌊a v⌋₊ : ℕ) : ℝ) ≤ m := by
      rw [Nat.cast_sum, ← hsum]; exact Finset.sum_le_sum fun v _ => h1 v
    exact_mod_cast this
  have h4 : m - ∑ v, ⌊a v⌋₊ ≤ N.card := by
    have : (m : ℝ) ≤ (∑ v, ⌊a v⌋₊ + N.card : ℕ) := by
      rw [Nat.cast_add, Nat.cast_sum, ← hsum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      split_ifs with h
      · rw [Nat.cast_one]; exact (h2 v).le
      · rw [add_zero]; exact (not_not.1 h).ge
    have : m ≤ ∑ v, ⌊a v⌋₊ + N.card := by exact_mod_cast this
    omega
  obtain ⟨s, hsN, hs⟩ := Finset.exists_subset_card_eq h4
  let q : W → ℕ := fun v => ⌊a v⌋₊ + if v ∈ s then 1 else 0
  have hq : ∑ v, q v = m := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.card_eq_sum_ones, hs]
    omega
  have hq' : ∀ v, q v < m + 1 := fun v =>
    Nat.lt_succ_of_le (hq ▸ Finset.single_le_sum (fun v _ => Nat.zero_le (q v)) (Finset.mem_univ v))
  refine ⟨fun v => ⟨q v, hq' v⟩, weight_ne_zero_iff.2 ⟨hq, fun v => ?_⟩⟩
  change |a v - ((⌊a v⌋₊ + if v ∈ s then 1 else 0 : ℕ) : ℝ)| < 1
  have h5 := h1 v
  have h6 := h2 v
  split_ifs with h
  · have h7 : (⌊a v⌋₊ : ℝ) < a v := h5.lt_of_ne (Finset.mem_filter.1 (hsN h)).2
    rw [Nat.cast_add, Nat.cast_one, abs_lt]
    constructor <;> linarith
  · rw [add_zero, abs_lt]
    constructor <;> linarith

/-- There are at most three lattice points near a point of a triangle. -/
lemma card_weight_le (m : ℕ) {y : W → ℝ} {s : Finset W} (hs : s.card ≤ 3) (hy : ∀ v, v ∉ s → y v = 0) :
    (Finset.univ.filter fun q : Lattice W m => weight m y q ≠ 0).card ≤ 3 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · refine (Finset.card_le_one.2 fun q hq q' hq' => ?_).trans (by norm_num)
    have hz : ∀ q : Lattice W m, weight m y q ≠ 0 → q = 0 := fun q hq => by
      funext v
      have h1 := (weight_ne_zero_iff.1 hq).2 v
      rw [hy v (Finset.notMem_empty v), mul_zero, zero_sub, abs_neg, Nat.abs_cast] at h1
      exact Fin.ext (Nat.lt_one_iff.1 (by exact_mod_cast h1))
    rw [hz q (Finset.mem_filter.1 hq).2, hz q' (Finset.mem_filter.1 hq').2]
  obtain ⟨b, c, hbc⟩ : ∃ b c, ∀ v ∈ s, v = a ∨ v = b ∨ v = c := by
    have h1 : (s.erase a).card ≤ 2 := by rw [Finset.card_erase_of_mem ha]; omega
    rcases (s.erase a).eq_empty_or_nonempty with h2 | ⟨b, hb⟩
    · exact ⟨a, a, fun v hv => Or.inl (by
        by_contra h
        exact Finset.notMem_empty v (h2 ▸ Finset.mem_erase.2 ⟨h, hv⟩))⟩
    · have h3 : ((s.erase a).erase b).card ≤ 1 := by rw [Finset.card_erase_of_mem hb]; omega
      rcases ((s.erase a).erase b).eq_empty_or_nonempty with h2 | ⟨c, hc⟩
      · refine ⟨b, b, fun v hv => ?_⟩
        by_contra h
        push Not at h
        exact Finset.notMem_empty v (h2 ▸ Finset.mem_erase.2 ⟨h.2.1, Finset.mem_erase.2 ⟨h.1, hv⟩⟩)
      · refine ⟨b, c, fun v hv => ?_⟩
        by_contra h
        push Not at h
        exact h.2.2 (Finset.card_le_one.1 h3 v
          (Finset.mem_erase.2 ⟨h.2.1, Finset.mem_erase.2 ⟨h.1, hv⟩⟩) c hc)
  have hz : ∀ q : Lattice W m, weight m y q ≠ 0 → ∀ v, v ≠ a → v ≠ b → v ≠ c → (q v).val = 0 := by
    intro q hq v h1 h2 h3
    have h4 := (weight_ne_zero_iff.1 hq).2 v
    rw [hy v fun h => (hbc v h).elim h1 fun h => h.elim h2 h3, mul_zero, zero_sub, abs_neg,
      Nat.abs_cast] at h4
    exact Nat.lt_one_iff.1 (by exact_mod_cast h4)
  -- the coordinates at a point are one of two consecutive numbers
  have hfl : ∀ q : Lattice W m, weight m y q ≠ 0 → ∀ v,
      ((q v).val : ℤ) = ⌊(m : ℝ) * y v⌋ ∨ ((q v).val : ℤ) = ⌊(m : ℝ) * y v⌋ + 1 := by
    intro q hq v
    have h1 := abs_lt.1 ((weight_ne_zero_iff.1 hq).2 v)
    have h2 := Int.floor_le ((m : ℝ) * y v)
    have h3 := Int.lt_floor_add_one ((m : ℝ) * y v)
    have h4 : (((q v).val : ℤ) : ℝ) = ((q v).val : ℝ) := by norm_cast
    have h5 : (⌊(m : ℝ) * y v⌋ : ℝ) < ((q v).val : ℤ) + 1 := by rw [h4]; linarith
    have h6 : (((q v).val : ℤ) : ℝ) < ⌊(m : ℝ) * y v⌋ + 2 := by rw [h4]; linarith
    have h7 : ⌊(m : ℝ) * y v⌋ < ((q v).val : ℤ) + 1 := by exact_mod_cast h5
    have h8 : ((q v).val : ℤ) < ⌊(m : ℝ) * y v⌋ + 2 := by exact_mod_cast h6
    omega
  -- two points with the same coordinates at `a` and `b` agree
  have hsub : ∀ q q' : Lattice W m, weight m y q ≠ 0 → weight m y q' ≠ 0 →
      ∑ v, (((q v).val : ℤ) - (q' v).val) = 0 := by
    intro q q' hq hq'
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, (weight_ne_zero_iff.1 hq).1,
      (weight_ne_zero_iff.1 hq').1, sub_self]
  have hinj : ∀ q q' : Lattice W m, weight m y q ≠ 0 → weight m y q' ≠ 0 → (q a).val = (q' a).val →
      (q b).val = (q' b).val → q = q' := by
    intro q q' hq hq' h1 h2
    have h3 : ∀ v, v ≠ c → (q v).val = (q' v).val := fun v hv => by
      by_cases h : v = a
      · rw [h, h1]
      by_cases h' : v = b
      · rw [h', h2]
      rw [hz q hq v h h' hv, hz q' hq' v h h' hv]
    have h4 := hsub q q' hq hq'
    rw [Finset.sum_eq_single c (fun v _ hv => by rw [h3 v hv, sub_self])
      (fun h => absurd (Finset.mem_univ c) h)] at h4
    funext v
    refine Fin.ext ?_
    by_cases hv : v = c
    · subst hv; omega
    · exact h3 v hv
  let g : Lattice W m → Bool × Bool := fun q =>
    (decide (((q a).val : ℤ) = ⌊(m : ℝ) * y a⌋), decide (((q b).val : ℤ) = ⌊(m : ℝ) * y b⌋))
  have hg : ∀ q q' : Lattice W m, weight m y q ≠ 0 → weight m y q' ≠ 0 → g q = g q' → q = q' := by
    intro q q' hq hq' h
    have h1 := decide_eq_decide.1 (congrArg Prod.fst h)
    have h2 := decide_eq_decide.1 (congrArg Prod.snd h)
    have h3 := hfl q hq a
    have h4 := hfl q' hq' a
    have h5 := hfl q hq b
    have h6 := hfl q' hq' b
    exact hinj q q' hq hq' (by omega) (by omega)
  obtain ⟨z, hzz⟩ : ∃ z, ∀ q : Lattice W m, weight m y q ≠ 0 → g q ≠ z := by
    by_contra hcon
    push Not at hcon
    by_cases hab : a = b
    · obtain ⟨q, hq, h⟩ := hcon (true, false)
      have h1 := of_decide_eq_true (congrArg Prod.fst h)
      have h2 := of_decide_eq_false (congrArg Prod.snd h)
      rw [← hab] at h2
      exact h2 h1
    · obtain ⟨q, hq, h⟩ := hcon (true, true)
      obtain ⟨q', hq', h'⟩ := hcon (false, false)
      have h1 := of_decide_eq_true (congrArg Prod.fst h)
      have h2 := of_decide_eq_true (congrArg Prod.snd h)
      have h1' := of_decide_eq_false (congrArg Prod.fst h')
      have h2' := of_decide_eq_false (congrArg Prod.snd h')
      have h3 := hfl q' hq' a
      have h4 := hfl q' hq' b
      have h5 := hsub q' q hq' hq
      by_cases hc : c = a ∨ c = b
      · rw [← Finset.sum_subset (Finset.subset_univ {a, b}) fun v _ hv => ?_,
          Finset.sum_pair hab] at h5
        · omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          have hvc : v ≠ c := by rcases hc with rfl | rfl; exacts [hv.1, hv.2]
          rw [hz q hq v hv.1 hv.2 hvc, hz q' hq' v hv.1 hv.2 hvc, sub_self]
      · push Not at hc
        rw [← Finset.sum_subset (Finset.subset_univ {a, b, c}) fun v _ hv => ?_,
          Finset.sum_insert (by simp [hab, hc.1.symm]), Finset.sum_pair hc.2.symm] at h5
        · have h6 := hfl q hq c
          have h7 := hfl q' hq' c
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          rw [hz q hq v hv.1 hv.2.1 hv.2.2, hz q' hq' v hv.1 hv.2.1 hv.2.2, sub_self]
  have h1 := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun q : Lattice W m => weight m y q ≠ 0)
    (t := Finset.univ.erase z) g
    (fun q hq => Finset.mem_erase.2 ⟨hzz q (Finset.mem_filter.1 hq).2, Finset.mem_univ _⟩)
    fun q hq q' hq' h => hg q q' (Finset.mem_filter.1 hq).2 (Finset.mem_filter.1 hq').2 h
  rwa [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool] at h1

/-- **The overlap lemma for closed images.** -/
theorem exists_common_point {X : Type*} [TopologicalSpace X] {Y : PreAbstractSimplicialComplex W}
    (hdim : ∀ s ∈ Y.faces, s.card ≤ 3) [ContractibleSpace (realization Y)] {f : X → realization Y}
    (hf : Continuous f) (𝒵 : Set (Set X)) (hcl : ∀ Z ∈ 𝒵, IsClosed (f '' Z))
    (hZ : ∀ Z₁ ∈ 𝒵, ∀ Z₂ ∈ 𝒵, ∀ Z₃ ∈ 𝒵, IsSimplyConnected (Z₁ ∪ Z₂ ∪ Z₃)) :
    ∃ y, ∀ Z ∈ 𝒵, y ∈ f '' Z := by
  by_contra! hcon
  have : CompactSpace (realization Y) := isCompact_iff_compactSpace.1 (isCompact_realization Y)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (realization Y)))
    (c := fun Z : 𝒵 => (f '' Z.1)ᶜ) isCompact_univ (fun Z => (hcl _ Z.2).isOpen_compl) fun y _ => by
      obtain ⟨Z, hZ, hy⟩ := hcon y
      exact mem_iUnion.2 ⟨⟨Z, hZ⟩, hy⟩
  choose ζ hζ using fun y : realization Y => hball y (mem_univ y)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hm0 : (0 : ℝ) < m := (div_pos two_pos hδ).trans hm
  have hmδ : 2 < m * δ := (div_lt_iff₀ hδ).1 hm
  obtain ⟨y₀⟩ := (inferInstance : Nonempty (realization Y))
  -- a member of the family for every lattice point
  let near : Lattice W m → realization Y := fun q =>
    if h : ∃ y : realization Y, weight m y.1 q ≠ 0 then h.choose else y₀
  have hnear : ∀ q, ∀ y : realization Y, weight m y.1 q ≠ 0 → y ∉ f '' (ζ (near q)).1 := by
    intro q y hy
    have h : ∃ y : realization Y, weight m y.1 q ≠ 0 := ⟨y, hy⟩
    have h1 : near q = h.choose := dite_eq_left h
    have h2 := (weight_ne_zero_iff.1 h.choose_spec).2
    have h3 := (weight_ne_zero_iff.1 hy).2
    rw [← h1] at h2
    refine hζ (near q) ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hδ]
    intro v
    rw [Real.dist_eq]
    have h4 := abs_lt.1 (h2 v)
    have h5 := abs_lt.1 (h3 v)
    have h6 : |(m : ℝ) * (y.1 v - (near q).1 v)| < m * δ := by
      refine lt_trans ?_ hmδ
      rw [abs_lt]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hm0] at h6
    exact lt_of_mul_lt_mul_left h6 hm0.le
  -- the points of the skeleton
  let Q := Lattice W m × Fin 3
  let : LinearOrder Q := LinearOrder.lift' (Fintype.equivFin Q) (Fintype.equivFin Q).injective
  have hQ : 3 ≤ Fintype.card Q := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have : 0 < Fintype.card (Lattice W m) := Fintype.card_pos
    omega
  obtain ⟨ψ, hψ, hψ'⟩ := exists_map_skeleton hQ (fun q : Q => (ζ (near q.1)).1)
    fun i j l => hZ _ (ζ _).2 _ (ζ _).2 _ (ζ _).2
  let S : (W → ℝ) → ℝ := fun y => ∑ q, weight m y q
  have hS : ∀ y : realization Y, 0 < S y.1 := fun y => by
    obtain ⟨q, hq⟩ := exists_weight_ne_zero m y.2.1 y.2.2.1
    exact Finset.sum_pos' (fun q _ => weight_nonneg m _ q)
      ⟨q, Finset.mem_univ q, (weight_nonneg m _ q).lt_of_ne hq.symm⟩
  let Λ : realization Y → Q → ℝ := fun y q => if q.2 = 0 then weight m y.1 q.1 / S y.1 else 0
  have hΛ : Continuous Λ := by
    refine continuous_pi fun q => ?_
    change Continuous fun y : realization Y => if q.2 = 0 then weight m y.1 q.1 / S y.1 else 0
    split_ifs
    · exact ((continuous_weight m q.1).comp continuous_subtype_val).div
        ((continuous_finsetSum _ fun q _ => continuous_weight m q).comp continuous_subtype_val)
        fun y => (hS y).ne'
    · exact continuous_const
  have hsupp : ∀ y q, Λ y q ≠ 0 → q.2 = 0 ∧ weight m y.1 q.1 ≠ 0 := by
    intro y q hq
    by_cases h : q.2 = 0
    · refine ⟨h, fun h' => hq ?_⟩
      change (if q.2 = 0 then weight m y.1 q.1 / S y.1 else 0) = 0
      rw [h', zero_div, ite_self]
    · exact absurd (ite_eq_right h) hq
  have hmem : ∀ y, Λ y ∈ Skeleton Q := by
    intro y
    refine ⟨fun q => ?_, ?_, ?_⟩
    · change 0 ≤ if q.2 = 0 then weight m y.1 q.1 / S y.1 else 0
      split_ifs
      exacts [div_nonneg (weight_nonneg m _ _) (hS y).le, le_rfl]
    · change ∑ q : Q, (if q.2 = 0 then weight m y.1 q.1 / S y.1 else 0) = 1
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← Finset.sum_div]
      exact div_self (hS y).ne'
    · obtain ⟨-, -, s, hs, h⟩ := y.2
      refine le_trans ?_ (card_weight_le m (hdim s hs) h)
      refine Finset.card_le_card_of_injOn Prod.fst (fun q hq => ?_) fun q hq q' hq' h' => ?_
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsupp y q (Finset.mem_filter.1 hq).2).2⟩
      · exact Prod.ext h' ((hsupp y q (Finset.mem_filter.1 hq).2).1.trans
          (hsupp y q' (Finset.mem_filter.1 hq').2).1.symm)
  obtain ⟨y, hy⟩ := exists_fixedPoint_realization (g := fun y => f (ψ (Λ y)))
    (hf.comp (hψ.comp_continuous hΛ hmem))
  obtain ⟨q, hq, hq'⟩ := hψ' (Λ y) (hmem y)
  exact hnear q.1 y (hsupp y q hq).2 ⟨_, hq', hy⟩

lemma realization_sup (K L : PreAbstractSimplicialComplex W) :
    realization (K ⊔ L) = realization K ∪ realization L := by
  ext x
  constructor
  · rintro ⟨h1, h2, s, hs | hs, h⟩
    exacts [Or.inl ⟨h1, h2, s, hs, h⟩, Or.inr ⟨h1, h2, s, hs, h⟩]
  · rintro (⟨h1, h2, s, hs, h⟩ | ⟨h1, h2, s, hs, h⟩)
    exacts [⟨h1, h2, s, Or.inl hs, h⟩, ⟨h1, h2, s, Or.inr hs, h⟩]

lemma realization_mono {K L : PreAbstractSimplicialComplex W} (h : K ≤ L) :
    realization K ⊆ realization L := fun _ ⟨h1, h2, s, hs, h3⟩ => ⟨h1, h2, s, h hs, h3⟩

/-- **Lemma 1.** Let `X` be a finite simplicial complex and let `𝒵` be a family of subcomplexes, such that
the union of any three members, which need not be distinct, is simply connected. Let `Y` be a
contractible finite simplicial complex of dimension at most two, and let `f` be a continuous map from `X`
to `Y`. Then there is a point of `Y` that is in the image of all members of `𝒵`. -/
theorem exists_common_point_of_complexes {V : Type*} [Fintype V] (X : PreAbstractSimplicialComplex V)
    (𝒵 : Set (PreAbstractSimplicialComplex V)) (hX : ∀ Z ∈ 𝒵, Z ≤ X)
    (hZ : ∀ Z₁ ∈ 𝒵, ∀ Z₂ ∈ 𝒵, ∀ Z₃ ∈ 𝒵, SimplyConnectedSpace (realization (Z₁ ⊔ Z₂ ⊔ Z₃)))
    (Y : PreAbstractSimplicialComplex W) (hdim : ∀ s ∈ Y.faces, s.card ≤ 3)
    [ContractibleSpace (realization Y)] (f : C(realization X, realization Y)) :
    ∃ y, ∀ Z ∈ 𝒵, ∃ x, x.1 ∈ realization Z ∧ f x = y := by
  have : CompactSpace (realization X) := isCompact_iff_compactSpace.1 (isCompact_realization X)
  obtain ⟨y, hy⟩ := exists_common_point hdim f.continuous
    ((fun Z => Subtype.val ⁻¹' realization Z) '' 𝒵)
    (by
      rintro _ ⟨Z, -, rfl⟩
      exact (((isClosed_realization Z).preimage continuous_subtype_val).isCompact.image
        f.continuous).isClosed)
    (by
      rintro _ ⟨Z₁, h₁, rfl⟩ _ ⟨Z₂, h₂, rfl⟩ _ ⟨Z₃, h₃, rfl⟩
      rw [← preimage_union, ← preimage_union, ← realization_sup, ← realization_sup,
        ← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (realization_mono (sup_le (sup_le (hX _ h₁) (hX _ h₂)) (hX _ h₃)))]
      exact hZ _ h₁ _ h₂ _ h₃)
  exact ⟨y, fun Z hZ => hy _ ⟨Z, hZ, rfl⟩⟩

end TreeTreewidthGrids

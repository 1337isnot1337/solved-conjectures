import Conjectures.IntersectingFamilyDegree.Layers

/-!
# Small influences force a small third component

A bound for the component of degree three of an intersecting family on a nearly balanced slice in
terms of the number of jumps at a single point. It takes the place of the theorem of O'Donnell and
Wimmer on influences in the slice that Section 3.2 of the written proof cites.
-/

open Finset
open scoped InnerProductSpace

namespace IntersectingFamilyDegree

variable {α : Type*} [DecidableEq α] [Fintype α]

/-! ### Transpositions acting on the slice -/

/-- The image of a `k`-set under a transposition. -/
def swapSet {k : ℕ} (i j : α) (K : {K : Finset α // #K = k}) : {K : Finset α // #K = k} :=
  ⟨K.1.map (Equiv.swap i j).toEmbedding, by rw [card_map, K.2]⟩

omit [Fintype α] in
lemma mem_swapSet {k : ℕ} {i j x : α} {K : {K : Finset α // #K = k}} :
    x ∈ (swapSet i j K).1 ↔ Equiv.swap i j x ∈ K.1 := by
  rw [swapSet, mem_map_equiv, Equiv.symm_swap]

omit [Fintype α] in
lemma swapSet_swapSet {k : ℕ} (i j : α) (K : {K : Finset α // #K = k}) :
    swapSet i j (swapSet i j K) = K := by
  ext x
  rw [mem_swapSet, mem_swapSet, Equiv.swap_apply_self]

/-- Composition with a transposition. -/
noncomputable def swapFun {k : ℕ} (i j : α) : SliceFun α k →ₗ[ℝ] SliceFun α k where
  toFun φ := WithLp.toLp 2 fun K => φ (swapSet i j K)
  map_add' φ ψ := by ext K; simp
  map_smul' c φ := by ext K; simp

lemma swapFun_apply {k : ℕ} (i j : α) (φ : SliceFun α k) (K : {K : Finset α // #K = k}) :
    swapFun i j φ K = φ (swapSet i j K) := rfl

lemma inner_swapFun {k : ℕ} (i j : α) (φ ψ : SliceFun α k) :
    ⟪swapFun i j φ, ψ⟫_ℝ = ⟪φ, swapFun i j ψ⟫_ℝ := by
  rw [inner_eq, inner_eq]
  refine sum_bij' (fun K _ => swapSet i j K) (fun K _ => swapSet i j K) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro K _; exact swapSet_swapSet i j K
  · intro K _; exact swapSet_swapSet i j K
  · intro K _; rw [swapFun_apply, swapFun_apply, swapSet_swapSet]

lemma swapFun_swapFun {k : ℕ} (i j : α) (φ : SliceFun α k) :
    swapFun i j (swapFun i j φ) = φ := by
  ext K; rw [swapFun_apply, swapFun_apply, swapSet_swapSet]

lemma swapFun_mono {k : ℕ} (i j : α) (S : Finset α) :
    swapFun i j (mono k S) = mono k (S.map (Equiv.swap i j).toEmbedding) := by
  ext K
  rw [swapFun_apply, mono_apply, mono_apply]
  congr 1
  rw [eq_iff_iff]
  constructor
  · intro h x hx
    rw [mem_map_equiv, Equiv.symm_swap] at hx
    have := h hx
    rwa [mem_swapSet, Equiv.swap_apply_self] at this
  · intro h x hx
    rw [mem_swapSet]
    exact h (mem_map_of_mem _ hx)

lemma swapFun_mem_level {k d : ℕ} (i j : α) {u : SliceFun α k} (hu : u ∈ level α k d) :
    swapFun i j u ∈ level α k d := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨S, hS, rfl⟩ := hu
    rw [swapFun_mono]
    exact mono_mem_level (by rw [card_map]; exact hS)
  | zero => simp
  | add u v _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c u _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- The difference of a function and its composition with a transposition. -/
noncomputable def diff {k : ℕ} (i j : α) (φ : SliceFun α k) : SliceFun α k := φ - swapFun i j φ

lemma diff_mem_level {k d : ℕ} (i j : α) {u : SliceFun α k} (hu : u ∈ level α k d) :
    diff i j u ∈ level α k d := Submodule.sub_mem _ hu (swapFun_mem_level i j hu)

lemma inner_diff {k : ℕ} (i j : α) (φ ψ : SliceFun α k) :
    ⟪diff i j φ, ψ⟫_ℝ = ⟪φ, diff i j ψ⟫_ℝ := by
  rw [diff, diff, inner_sub_left, inner_sub_right, inner_swapFun]

lemma normSq_diff {k : ℕ} (i j : α) (φ : SliceFun α k) :
    ⟪diff i j φ, diff i j φ⟫_ℝ = 2 * ⟪φ, diff i j φ⟫_ℝ := by
  have h1 : diff i j (diff i j φ) = (2 : ℝ) • diff i j φ := by
    simp only [diff, map_sub, swapFun_swapFun]; module
  rw [inner_diff, h1, inner_smul_right]

/-- The sum of the differences over all ordered pairs acts on degree `d` as a scalar, up to lower
degree. -/
lemma sum_diff_level {k d : ℕ} {u : SliceFun α k} (hu : u ∈ level α k (d + 1)) :
    ∑ i, ∑ j, diff i j u - (2 * (d + 1) * (Fintype.card α - d) : ℝ) • u ∈ level α k d := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨S, hS, rfl⟩ := hu
    have hS' : #S = d + 1 := hS
    -- the pairs that move `S`
    have hzero : ∀ i j, (i ∈ S ↔ j ∈ S) → diff i j (mono k S) = 0 := by
      intro i j hij
      rw [diff, swapFun_mono, sub_eq_zero]
      congr 1
      ext x
      rw [mem_map_equiv, Equiv.symm_swap]
      rcases eq_or_ne x i with rfl | hxi
      · rw [Equiv.swap_apply_left, hij]
      rcases eq_or_ne x j with rfl | hxj
      · rw [Equiv.swap_apply_right, hij]
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    have hmove : ∀ i ∈ S, ∀ j ∉ S, diff i j (mono k S)
        = mono k S - mono k (insert j (S.erase i)) := by
      intro i hi j hj
      rw [diff, swapFun_mono]
      congr 2
      ext x
      rw [mem_map_equiv, Equiv.symm_swap, mem_insert, mem_erase]
      rcases eq_or_ne x i with rfl | hxi
      · rw [Equiv.swap_apply_left]
        have : x ≠ j := fun h => hj (h ▸ hi)
        simp [hj, this]
      rcases eq_or_ne x j with rfl | hxj
      · rw [Equiv.swap_apply_right]; simp [hi]
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]; simp [hxi, hxj]
    have hsymm : ∀ i j, diff i j (mono k S) = diff j i (mono k S) := by
      intro i j; rw [diff, diff, swapFun_mono, swapFun_mono, Equiv.swap_comm]
    have hrow : ∀ i ∈ S, ∑ j, diff i j (mono k S)
        = (Fintype.card α - d : ℝ) • mono k S - ((k : ℝ) - d) • mono k (S.erase i) := by
      intro i hi
      have hcard : #(univ \ S) = Fintype.card α - (d + 1) := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hS']
      have hle : d + 1 ≤ Fintype.card α := hS' ▸ card_le_univ S
      rw [← sum_subset (subset_univ (univ \ S)) (fun j _ hj => hzero i j (by
        simp only [mem_sdiff, mem_univ, true_and, not_not] at hj; simp [hi, hj])),
        sum_congr rfl (fun j hj => hmove i hi j (mem_sdiff.1 hj).2), sum_sub_distrib, sum_const,
        hcard, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub hle]
      have hmis : ∑ j ∈ univ \ S, mono k (insert j (S.erase i))
          = ((k : ℝ) - d) • mono k (S.erase i) - mono k S := by
        ext K
        rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, PiLp.smul_apply]
        simp only [mono_apply, insert_subset_iff, smul_eq_mul]
        by_cases hSK : S.erase i ⊆ K.1
        · simp only [hSK, and_true, ite_true, mul_one]
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          have e1 : (univ \ S).filter (fun j => j ∈ K.1) = K.1 \ S := by ext x; simp [and_comm]
          have e2 := card_sdiff_add_card_inter K.1 S
          rw [K.2] at e2
          have e3 : #(S.erase i) = d := by rw [card_erase_of_mem hi, hS']; rfl
          by_cases hiK : i ∈ K.1
          · have hS2 : S ⊆ K.1 := by
              rw [← insert_erase hi]; exact insert_subset hiK hSK
            rw [inter_eq_right.2 hS2, hS'] at e2
            have e2' : (#(K.1 \ S) : ℝ) + (d + 1) = k := by exact_mod_cast e2
            rw [e1, ite_eq_left hS2]; linarith
          · have hS2 : ¬ S ⊆ K.1 := fun h => hiK (h hi)
            have e4 : K.1 ∩ S = S.erase i := by
              ext x
              rw [mem_inter, mem_erase]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨fun h => hiK (h ▸ h1), h2⟩
              · rintro ⟨h1, h2⟩; exact ⟨hSK (mem_erase.2 ⟨h1, h2⟩), h2⟩
            rw [e4, e3] at e2
            have e2' : (#(K.1 \ S) : ℝ) + d = k := by exact_mod_cast e2
            rw [e1, ite_eq_right hS2]; linarith
        · have hS2 : ¬ S ⊆ K.1 := fun h => hSK ((erase_subset _ _).trans h)
          simp [hSK, hS2]
      rw [hmis]; push_cast; module
    have htot : ∑ i, ∑ j, diff i j (mono k S) = (2 : ℝ) • ∑ i ∈ S, ∑ j, diff i j (mono k S) := by
      have e1 : ∀ i ∈ S, ∑ j, diff i j (mono k S) = ∑ j ∈ univ \ S, diff i j (mono k S) :=
        fun i hi => (sum_subset (subset_univ _) fun j _ hj => hzero i j (by
          simp only [mem_sdiff, mem_univ, true_and, not_not] at hj; simp [hi, hj])).symm
      have e2 : ∀ i ∈ univ \ S, ∑ j, diff i j (mono k S) = ∑ j ∈ S, diff i j (mono k S) :=
        fun i hi => (sum_subset (subset_univ _) fun j _ hj => hzero i j (by
          simp [(mem_sdiff.1 hi).2, hj])).symm
      rw [← sum_sdiff (subset_univ S), sum_congr rfl e2, sum_congr rfl e1, sum_comm,
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsymm j i, two_smul]
    rw [htot, sum_congr rfl hrow, sum_sub_distrib, sum_const, hS', ← Nat.cast_smul_eq_nsmul ℝ,
      ← smul_sum]
    have : (2 : ℝ) • (((d + 1 : ℕ) : ℝ) • (Fintype.card α - d : ℝ) • mono k S
        - ((k : ℝ) - d) • ∑ i ∈ S, mono k (S.erase i))
        - (2 * (d + 1) * (Fintype.card α - d) : ℝ) • mono k S
        = (-(2 * ((k : ℝ) - d))) • ∑ i ∈ S, mono k (S.erase i) := by
      push_cast; module
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => mono_mem_level ?_)
    rw [card_erase_of_mem hi, hS']; rfl
  | zero => simp [diff]
  | add u v _ _ h1 h2 =>
    have := Submodule.add_mem _ h1 h2
    convert this using 1
    simp only [diff, map_add, smul_add, add_sub_add_comm, sum_add_distrib]
  | smul c u _ h =>
    have := Submodule.smul_mem _ c h
    convert this using 1
    simp only [diff, map_smul, smul_sub, smul_sum]
    rw [smul_comm c]

/-- The total of the squared norms of the differences of a function of pure degree `d + 1`. -/
lemma sum_normSq_diff {k d : ℕ} {u : SliceFun α k} (hu : u ∈ level α k (d + 1))
    (ho : ∀ v ∈ level α k d, ⟪u, v⟫_ℝ = 0) :
    ∑ i, ∑ j, ⟪diff i j u, diff i j u⟫_ℝ = 4 * (d + 1) * (Fintype.card α - d) * ⟪u, u⟫_ℝ := by
  have h := ho _ (sum_diff_level hu)
  rw [inner_sub_right, inner_smul_right, sub_eq_zero, inner_sum] at h
  simp_rw [normSq_diff, ← mul_sum]
  simp_rw [inner_sum] at h
  rw [h]; ring

/-! ### Harmonic coefficients -/

lemma exists_coeff {k d : ℕ} {u : SliceFun α k} (hu : u ∈ level α k d) :
    ∃ c : Finset α → ℝ, (∀ S, #S ≠ d → c S = 0) ∧ u = ∑ S, c S • mono k S := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨S, hS, rfl⟩ := hu
    refine ⟨fun R => if R = S then 1 else 0, fun R hR => ?_, ?_⟩
    · have : R ≠ S := fun h => hR (h ▸ hS)
      simp [this]
    · simp
  | zero => exact ⟨fun _ => 0, fun _ _ => rfl, by simp⟩
  | add u v _ _ h1 h2 =>
    obtain ⟨c, hc, rfl⟩ := h1
    obtain ⟨c', hc', rfl⟩ := h2
    refine ⟨fun S => c S + c' S, fun S hS => by simp only [hc S hS, hc' S hS, add_zero], ?_⟩
    rw [← sum_add_distrib]
    exact sum_congr rfl fun S _ => (add_smul _ _ _).symm
  | smul a u _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    refine ⟨fun S => a * c S, fun S hS => by simp only [hc S hS, mul_zero], ?_⟩
    rw [smul_sum]
    exact sum_congr rfl fun S _ => smul_smul _ _ _

/-- The indicator of the `k`-sets disjoint from `e`. -/
noncomputable def avoid (k : ℕ) (e : Finset α) : SliceFun α k :=
  ∑ R ∈ e.powerset, (-1 : ℝ) ^ #R • mono k R

lemma avoid_mem_level {k i : ℕ} (hi : i ≤ k) {e : Finset α} (he : #e ≤ i) :
    avoid k e ∈ level α k i := by
  refine Submodule.sum_mem _ fun R hR => Submodule.smul_mem _ _ ?_
  have := card_le_card (mem_powerset.1 hR)
  exact level_mono (by omega) hi (mono_mem_level rfl)

omit [Fintype α] in
/-- Inclusion and exclusion over the subsets of `e`. -/
lemma alternating_subsets (e K : Finset α) :
    ∑ R ∈ e.powerset, (-1 : ℝ) ^ #R * (if R ⊆ K then 1 else 0) = if Disjoint e K then 1 else 0 := by
  have h1 : ∑ R ∈ e.powerset, (-1 : ℝ) ^ #R * (if R ⊆ K then 1 else 0)
      = ((∑ R ∈ (e ∩ K).powerset, (-1 : ℤ) ^ #R : ℤ) : ℝ) := by
    push_cast
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext R; simp only [mem_filter, mem_powerset, subset_inter_iff]
  rw [h1, sum_powerset_neg_one_pow_card]
  simp only [disjoint_iff_inter_eq_empty]
  push_cast; rfl

lemma avoid_apply {k : ℕ} (e : Finset α) (K : {K : Finset α // #K = k}) :
    avoid k e K = if Disjoint e K.1 then 1 else 0 := by
  rw [← alternating_subsets, avoid, WithLp.ofLp_sum, Finset.sum_apply]
  exact sum_congr rfl fun R _ => by rw [PiLp.smul_apply, mono_apply, smul_eq_mul]

lemma inner_avoid_mono {k : ℕ} (e S : Finset α) (hS : #S ≤ k) :
    ⟪avoid k e, mono k S⟫_ℝ
      = if Disjoint S e then ((Fintype.card α - #e - #S).choose (k - #S) : ℝ) else 0 := by
  rw [inner_eq]
  simp only [avoid_apply, mono_apply]
  rw [sum_slice (k := k) (fun K => (if Disjoint e K then (1 : ℝ) else 0) * if S ⊆ K then 1 else 0)]
  have h1 : ∑ K ∈ powersetCard k (univ : Finset α),
      (if Disjoint e K then (1 : ℝ) else 0) * (if S ⊆ K then 1 else 0)
      = #((powersetCard k (univ \ e)).filter (fun K => S ⊆ K)) := by
    have h2 : (powersetCard k (univ \ e)).filter (fun K => S ⊆ K)
        = (powersetCard k univ).filter (fun K => Disjoint e K ∧ S ⊆ K) := by
      ext K
      simp only [mem_filter, mem_powersetCard, subset_sdiff, subset_univ, true_and,
        disjoint_comm (a := K)]
      tauto
    rw [h2, card_filter]; push_cast
    refine sum_congr rfl fun K _ => ?_
    by_cases a1 : Disjoint e K <;> by_cases a2 : S ⊆ K <;> simp [a1, a2]
  rw [h1]
  split_ifs with h
  · rw [card_supersets (subset_sdiff.2 ⟨subset_univ _, h⟩) k hS,
      card_sdiff_of_subset (subset_univ _), card_univ]
  · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro K hK hSK
    exact h (disjoint_of_subset_left (hSK.trans (mem_powersetCard.1 hK).1) sdiff_disjoint)

/-- A function of pure degree `d` is a harmonic polynomial. -/
lemma exists_harmonic {k d : ℕ} (hd : d ≤ k) (hn : 2 * k ≤ Fintype.card α) {u : SliceFun α k}
    (hu : u ∈ level α k d) (ho : ∀ i < d, ∀ v ∈ level α k i, ⟪v, u⟫_ℝ = 0) :
    ∃ c : Finset α → ℝ, Harmonic d c ∧ ∀ K : {K : Finset α // #K = k}, poly univ c K.1 = u K := by
  obtain ⟨c, hc, rfl⟩ := exists_coeff hu
  have hB : ∀ e : Finset α, #e < d → ∑ S, (if Disjoint S e then c S else 0) = 0 := by
    intro e he
    have h1 := ho #e he _ (avoid_mem_level (by omega) le_rfl : avoid k e ∈ level α k #e)
    rw [inner_sum] at h1
    have h2 : ∀ S, ⟪avoid k e, c S • mono k S⟫_ℝ
        = (if Disjoint S e then c S else 0) * (Fintype.card α - #e - d).choose (k - d) := by
      intro S
      rw [inner_smul_right]
      by_cases hS : #S = d
      · rw [inner_avoid_mono _ _ (by omega), hS]; split_ifs <;> simp
      · rw [hc S hS]; simp
    rw [sum_congr rfl fun S _ => h2 S, ← sum_mul] at h1
    refine (mul_eq_zero.1 h1).resolve_right ?_
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  refine ⟨c, ⟨hc, fun e he => ?_⟩, fun K => ?_⟩
  · have h1 : ∀ S, (if e ⊆ S then c S else 0)
        = ∑ R ∈ e.powerset, (-1 : ℝ) ^ #R * (if Disjoint S R then c S else 0) := by
      intro S
      have h2 := alternating_subsets e (univ \ S)
      have h3 : Disjoint e (univ \ S) ↔ e ⊆ S := by
        rw [disjoint_sdiff_iff_le (subset_univ e) (subset_univ S)]
      have h4 : ∀ R : Finset α, R ⊆ univ \ S ↔ Disjoint S R := by
        intro R; rw [subset_sdiff, disjoint_comm]; simp only [subset_univ, true_and]
      simp only [h3, h4] at h2
      have h5 : (if e ⊆ S then c S else 0) = (if e ⊆ S then (1 : ℝ) else 0) * c S := by
        split_ifs <;> simp
      rw [h5, ← h2, sum_mul]
      refine sum_congr rfl fun R _ => ?_
      split_ifs <;> simp
    rw [sum_congr rfl fun S _ => h1 S, sum_comm]
    refine Finset.sum_eq_zero fun R hR => ?_
    rw [← mul_sum, hB R (by have := card_le_card (mem_powerset.1 hR); omega), mul_zero]
  · rw [poly_univ, WithLp.ofLp_sum, Finset.sum_apply]
    refine sum_congr rfl fun S _ => ?_
    rw [PiLp.smul_apply, mono_apply, smul_eq_mul]; split_ifs <;> simp

/-! ### The third component -/

/-- The number of `k`-sets at which composition with a transposition changes the indicator. -/
def changes (k : ℕ) (F : Finset (Finset α)) (i j : α) : ℕ :=
  #(univ.filter fun K : {K : Finset α // #K = k} => ¬ (K.1 ∈ F ↔ (swapSet i j K).1 ∈ F))

/-- The indicator and its pure components are related by the differences. -/
lemma inner_diff_comp {k d : ℕ} (hd : d + 1 ≤ k) (i j : α) (φ : SliceFun α k) :
    ⟪diff i j φ, diff i j (comp (level α k) φ (d + 1))⟫_ℝ
      = ⟪diff i j (comp (level α k) φ (d + 1)), diff i j (comp (level α k) φ (d + 1))⟫_ℝ := by
  have hU : level α k d ≤ level α k (d + 1) := level_le_succ (by omega)
  obtain ⟨g, hg⟩ : ∃ g, g = comp (level α k) φ (d + 1) := ⟨_, rfl⟩
  have hgm : g ∈ level α k (d + 1) := hg ▸ comp_succ_mem hU φ
  have hgo : ∀ v ∈ level α k d, ⟪v, g⟫_ℝ = 0 := fun v hv => hg ▸ inner_comp_succ hU φ hv
  rw [← hg, inner_diff, inner_diff]
  have hw : diff i j (diff i j g) ∈ level α k (d + 1) := diff_mem_level i j (diff_mem_level i j hgm)
  have hwo : ∀ v ∈ level α k d, ⟪v, diff i j (diff i j g)⟫_ℝ = 0 := by
    intro v hv
    rw [← inner_diff, ← inner_diff]
    exact hgo _ (diff_mem_level i j (diff_mem_level i j hv))
  have h1 := Submodule.sub_starProjection_mem_orthogonal (K := level α k (d + 1)) φ
  rw [Submodule.mem_orthogonal'] at h1
  have h2 := hwo _ (Submodule.starProjection_apply_mem (level α k d) φ)
  have e : φ = g + (level α k d).starProjection φ + (φ - (level α k (d + 1)).starProjection φ) := by
    rw [hg, comp]; abel
  conv_lhs => rw [e]
  rw [inner_add_left, inner_add_left, h2, h1 _ hw, add_zero, add_zero]

/-- The difference of a pure component is small if the transposition changes few values. -/
lemma normSq_diff_le {k m d : ℕ} (hn : Fintype.card α = 2 * k + m) (hm : m ≤ 2 * k)
    (hk : 4 * (4 * (d + 1) + 1) ^ 2 ≤ k) (F : Finset (Finset α)) (i j : α) :
    (Fintype.card α).choose k
        * ⟪diff i j (comp (level α k) (ind k F) (d + 1)),
            diff i j (comp (level α k) (ind k F) (d + 1))⟫_ℝ ^ 2
      ≤ hyperConst (d + 1) m * (changes k F i j : ℝ) ^ 3 := by
  have hdk : d + 1 ≤ k := by nlinarith
  have hU : level α k d ≤ level α k (d + 1) := level_le_succ (by omega)
  have hin := inner_diff_comp hdk i j (ind k F)
  obtain ⟨u, hu⟩ : ∃ u, u = diff i j (comp (level α k) (ind k F) (d + 1)) := ⟨_, rfl⟩
  rw [← hu] at hin ⊢
  have hum : u ∈ level α k (d + 1) := hu ▸ diff_mem_level i j (comp_succ_mem hU _)
  have huo : ∀ i' < d + 1, ∀ v ∈ level α k i', ⟪v, u⟫_ℝ = 0 := by
    intro i' hi' v hv
    rw [hu, ← inner_diff]
    exact inner_comp_succ hU _ (diff_mem_level i j (level_mono (by omega) (by omega) hv))
  obtain ⟨c, hc, hcu⟩ := exists_harmonic hdk (by omega) hum huo
  have h4 := hc.fourth_moment hn hm hk
  rw [← sum_slice (k := k) (fun K => poly univ c K ^ 4),
    ← sum_slice (k := k) (fun K => poly univ c K ^ 2)] at h4
  simp only [hcu] at h4
  have h2 : ⟪u, u⟫_ℝ = ∑ K, u K ^ 2 := by
    rw [inner_eq]; exact sum_congr rfl fun K _ => (sq _).symm
  rw [← h2] at h4
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪u, u⟫_ℝ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ real_inner_self_nonneg
  obtain ⟨C, hC⟩ : ∃ C, C = univ.filter fun K : {K : Finset α // #K = k} =>
    ¬ (K.1 ∈ F ↔ (swapSet i j K).1 ∈ F) := ⟨_, rfl⟩
  have hCc : changes k F i j = #C := by rw [hC, changes]
  have h5 : X ≤ ∑ K ∈ C, |u K| := by
    rw [hX, ← hin, inner_eq, ← sum_subset (subset_univ C)]
    · refine sum_le_sum fun K _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [diff, PiLp.sub_apply, swapFun_apply, ind_apply, ind_apply]
      split_ifs <;> simp
    · intro K _ hK
      have : (K.1 ∈ F ↔ (swapSet i j K).1 ∈ F) := by
        by_contra h; exact hK (by rw [hC]; exact mem_filter.2 ⟨mem_univ _, h⟩)
      rw [diff, PiLp.sub_apply, swapFun_apply, ind_apply, ind_apply]
      simp [this]
  have h6 : X ^ 4 ≤ (#C : ℝ) ^ 3 * ∑ K, u K ^ 4 := by
    refine (pow_le_pow_left₀ hX0 h5 4).trans ((sum_pow_four_le _ _).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [Even.pow_abs (by decide : Even 4)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  rw [← hX] at h4 ⊢
  rw [hCc]
  have hN : (0 : ℝ) ≤ (Fintype.card α).choose k := Nat.cast_nonneg _
  rcases hX0.eq_or_lt with h0 | hpos
  · rw [← h0]
    have := hyperConst_pos (d + 1) m
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  · refine le_of_mul_le_mul_right ?_ (by positivity : 0 < X ^ 2)
    calc _ = (Fintype.card α).choose k * X ^ 4 := by ring
      _ ≤ (Fintype.card α).choose k * ((#C : ℝ) ^ 3 * ∑ K, u K ^ 4) :=
          mul_le_mul_of_nonneg_left h6 hN
      _ = (#C : ℝ) ^ 3 * ((Fintype.card α).choose k * ∑ K, u K ^ 4) := by ring
      _ ≤ (#C : ℝ) ^ 3 * (hyperConst (d + 1) m * X ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring

/-- The jumps at one point. -/
def jumpsAt (k : ℕ) (F : Finset (Finset α)) (i : α) : Finset (Finset α) :=
  (powersetCard k univ).filter fun L => i ∉ L ∧ L ∉ F ∧ insert i L ∈ up univ F (k + 1)

/-- A transposition changes the indicator only next to jumps. -/
lemma changes_le {k : ℕ} (F : Finset (Finset α)) (i j : α) :
    changes k F i j ≤ 2 * (#((jumpsAt k F i).filter (j ∈ ·)) + #((jumpsAt k F j).filter (i ∈ ·))) := by
  obtain ⟨P, hP⟩ : ∃ P, P = univ.filter fun K : {K : Finset α // #K = k} =>
    K.1 ∈ F ∧ (swapSet i j K).1 ∉ F := ⟨_, rfl⟩
  have key : ∀ K ∈ P, (swapSet i j K).1 ∈ (jumpsAt k F i).filter (j ∈ ·) ∪
      (jumpsAt k F j).filter (i ∈ ·) := by
    intro K hK
    rw [hP, mem_filter] at hK
    obtain ⟨-, h1, h2⟩ := hK
    have hne : ¬ (i ∈ K.1 ↔ j ∈ K.1) := by
      intro h
      apply h2
      have : (swapSet i j K).1 = K.1 := by
        ext x
        rw [mem_swapSet]
        rcases eq_or_ne x i with rfl | hxi
        · rw [Equiv.swap_apply_left, h]
        rcases eq_or_ne x j with rfl | hxj
        · rw [Equiv.swap_apply_right, h]
        rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
      rwa [this]
    have hsub : ∀ a b, (a = i ∧ b = j ∨ a = j ∧ b = i) → a ∈ K.1 → b ∉ K.1 →
        (swapSet i j K).1 ∈ (jumpsAt k F a).filter (b ∈ ·) := by
      intro a b hab ha hb
      have m1 : Equiv.swap i j a = b := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have m2 : Equiv.swap i j b = a := by rw [← m1, Equiv.swap_apply_self]
      rw [mem_filter, jumpsAt, mem_filter, mem_powersetCard, mem_swapSet, mem_swapSet, m1, m2]
      refine ⟨⟨⟨subset_univ _, (swapSet i j K).2⟩, hb, h2, ?_⟩, ha⟩
      refine mem_up.2 ⟨⟨subset_univ _, ?_⟩, K.1, h1, ?_⟩
      · rw [card_insert_of_notMem (by rw [mem_swapSet, m1]; exact hb), (swapSet i j K).2]
      · intro x hx
        rw [mem_insert]
        by_cases hxa : x = a
        · exact Or.inl hxa
        · right
          have hxb : x ≠ b := fun h => hb (h ▸ hx)
          rw [mem_swapSet, Equiv.swap_apply_of_ne_of_ne]
          · exact hx
          · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    rw [mem_union]
    by_cases hi : i ∈ K.1
    · exact Or.inl (hsub i j (Or.inl ⟨rfl, rfl⟩) hi fun hj => hne (by simp [hi, hj]))
    · right
      have hj : j ∈ K.1 := by by_contra hj; exact hne (by simp [hi, hj])
      exact hsub j i (Or.inr ⟨rfl, rfl⟩) hj hi
  have hPc : #P ≤ #((jumpsAt k F i).filter (j ∈ ·)) + #((jumpsAt k F j).filter (i ∈ ·)) := by
    refine le_trans ?_ (card_union_le _ _)
    refine card_le_card_of_injOn (fun K => (swapSet i j K).1) key ?_
    intro K _ K' _ h
    have := congrArg (swapSet i j) (Subtype.ext h)
    rwa [swapSet_swapSet, swapSet_swapSet] at this
  have hsplit : changes k F i j ≤ #P + #(P.image (swapSet i j)) := by
    rw [changes]
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro K hK
    have hK' := (mem_filter.1 hK).2
    rw [mem_union, mem_image]
    by_cases h1 : K.1 ∈ F
    · left; rw [hP]
      exact mem_filter.2 ⟨mem_univ _, h1, fun h2 => hK' (by simp [h1, h2])⟩
    · right
      refine ⟨swapSet i j K, ?_, swapSet_swapSet i j K⟩
      rw [hP]
      refine mem_filter.2 ⟨mem_univ _, ?_, by rwa [swapSet_swapSet]⟩
      by_contra h2; exact hK' (by simp [h1, h2])
  have := card_image_le (s := P) (f := swapSet i j)
  omega

lemma sum_card_jumpsAt (k : ℕ) (F : Finset (Finset α)) (hF : F ⊆ powersetCard k univ) :
    ∑ i, #(jumpsAt k F i) = #(jumps univ univ F k) := by
  rw [← card_sigma]
  refine card_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, L⟩ h
    simp only [mem_sigma, jumpsAt, mem_filter] at h
    simp only [jumps, pairs, mem_filter, mem_sigma, mem_sdiff, mem_univ, true_and]
    refine ⟨⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2.2⟩, fun hL => h.2.2.2.1 ?_⟩
    rw [up_self fun K hK => (mem_powersetCard.1 (hF hK)).2] at hL
    exact (mem_filter.1 hL).1
  · rintro ⟨L, i⟩ h
    simp only [jumps, pairs, mem_filter, mem_sigma, mem_sdiff, mem_univ, true_and] at h
    simp only [mem_sigma, jumpsAt, mem_filter, mem_univ, true_and]
    refine ⟨h.1.1.1, h.1.1.2, fun hL => h.2 ?_, h.1.2⟩
    rw [up_self fun K hK => (mem_powersetCard.1 (hF hK)).2]
    exact mem_filter.2 ⟨hL, subset_univ _⟩
  · rintro ⟨i, L⟩ _; rfl
  · rintro ⟨L, i⟩ _; rfl

/-- The jumps at a point are few if the point has a small degree. -/
lemma card_jumpsAt_le {k : ℕ} {F : Finset (Finset α)} (hF : F ⊆ powersetCard k univ)
    (hI : (F : Set (Finset α)).Intersecting) (hn : 2 * k + 1 ≤ Fintype.card α) (i : α) :
    #(jumpsAt k F i) + 2 * (#F - degree F i) ≤ (Fintype.card α - 1).choose k := by
  obtain ⟨W, hW⟩ : ∃ W : Finset α, W = univ.erase i := ⟨_, rfl⟩
  have hWc : #W = Fintype.card α - 1 := by rw [hW, card_erase_of_mem (mem_univ _), card_univ]
  have hiW : i ∉ W := by rw [hW]; exact notMem_erase _ _
  have hFk : ∀ K ∈ F, #K = k := fun K hK => (mem_powersetCard.1 (hF hK)).2
  have hsubW : ∀ L : Finset α, i ∉ L → L ⊆ W := fun L hL => by
    rw [hW]; exact subset_erase.2 ⟨subset_univ _, hL⟩
  have hA : #(up W F k) = #F - degree F i := by
    rw [up_self hFk, ← card_filter_notMem]
    congr 1
    refine filter_congr fun K _ => ⟨fun h hi => hiW (h hi), hsubW K⟩
  -- the complements in `W` of the sets that contain a member
  obtain ⟨B, hB⟩ : ∃ B, B = up W F (#W - k) := ⟨_, rfl⟩
  have hkW : k ≤ #W := by omega
  have hBc : #(up W F k) ≤ #B := by
    have h1 := dens_mono (W := W) F (by omega : k ≤ #W - k) (Nat.sub_le _ _)
    rw [dens, dens, Nat.choose_symm hkW, ← hB] at h1
    have h2 : (0 : ℝ) < (#W).choose k := by exact_mod_cast Nat.choose_pos hkW
    exact_mod_cast (div_le_div_iff_of_pos_right h2).1 h1
  have hBi : #(B.image (W \ ·)) = #B := by
    refine card_image_of_injOn fun K hK K' hK' he => ?_
    have a1 := (mem_up.1 (hB ▸ mem_coe.1 hK)).1.1
    have a2 := (mem_up.1 (hB ▸ mem_coe.1 hK')).1.1
    have := congrArg (W \ ·) he
    simpa [sdiff_sdiff_right_self, inter_eq_right.2 a1, inter_eq_right.2 a2] using this
  have d1 : Disjoint (jumpsAt k F i) (up W F k) := by
    rw [disjoint_left]
    intro L hL hL'
    rw [up_self hFk] at hL'
    exact (mem_filter.1 hL).2.2.1 (mem_filter.1 hL').1
  have d2 : Disjoint (jumpsAt k F i ∪ up W F k) (B.image (W \ ·)) := by
    rw [disjoint_left]
    intro L hL hL'
    obtain ⟨K, hK, rfl⟩ := mem_image.1 hL'
    obtain ⟨⟨hKW, -⟩, M, hM, hMK⟩ := mem_up.1 (hB ▸ hK)
    have hiK : i ∉ K := fun h => hiW (hKW h)
    have : ∃ M' ∈ F, M' ⊆ insert i (W \ K) := by
      rcases mem_union.1 hL with h | h
      · exact (mem_up.1 (mem_filter.1 h).2.2.2).2
      · obtain ⟨M', h1, h2⟩ := (mem_up.1 h).2
        exact ⟨M', h1, h2.trans (subset_insert _ _)⟩
    obtain ⟨M', hM', hsub⟩ := this
    refine hI (mem_coe.2 hM) (mem_coe.2 hM') ?_
    rw [disjoint_left]
    intro x hx hx'
    rcases mem_insert.1 (hsub hx') with rfl | h
    · exact hiK (hMK hx)
    · exact (mem_sdiff.1 h).2 (hMK hx)
  have hsub : (jumpsAt k F i ∪ up W F k) ∪ B.image (W \ ·) ⊆ powersetCard k W := by
    refine union_subset (union_subset ?_ (filter_subset _ _)) ?_
    · intro L hL
      have h := mem_filter.1 hL
      exact mem_powersetCard.2 ⟨hsubW L h.2.1, (mem_powersetCard.1 h.1).2⟩
    · intro L hL
      obtain ⟨K, hK, rfl⟩ := mem_image.1 hL
      obtain ⟨⟨hKW, hKc⟩, -⟩ := mem_up.1 (hB ▸ hK)
      exact mem_powersetCard.2 ⟨sdiff_subset, by rw [card_sdiff_of_subset hKW]; omega⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hBi, card_powersetCard, hWc] at this
  omega

/-- **Small influences force a small component of degree three.** -/
theorem third_component {k m M : ℕ} (hn : Fintype.card α = 2 * k + m) (hm : m ≤ M) (hm1 : 1 ≤ m)
    (hmk : m ≤ 2 * k) (hk : 676 ≤ k) {F : Finset (Finset α)} (hF : F ⊆ powersetCard k univ)
    (hI : (F : Set (Finset α)).Intersecting) {D J : ℝ}
    (hD : (1 - 2 * dens univ F k) * Fintype.card α ≤ D) (hJ : 0 ≤ J)
    (hJi : ∀ i, (#(jumpsAt k F i) : ℝ) ≤ J * (Fintype.card α).choose k) :
    wt (ind k F) 3 ≤ D * Real.sqrt (4 * hyperConst 3 M * J) * (Fintype.card α).choose k := by
  have hu : #(univ : Finset α) = Fintype.card α := card_univ
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card α).choose k := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (4 * hyperConst 3 M * J) := ⟨_, rfl⟩
  have hH := hyperConst_pos 3 M
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 4 * hyperConst 3 M * J := by rw [hs, Real.sq_sqrt (by positivity)]
  rw [← hN] at hJi ⊢
  rw [← hs]
  obtain ⟨a, ha⟩ : ∃ a : α → α → ℕ, a = fun i j => #((jumpsAt k F i).filter (j ∈ ·)) := ⟨_, rfl⟩
  have hch : ∀ i j, (changes k F i j : ℝ) ≤ 2 * (a i j + a j i) := fun i j => by
    rw [ha]; exact_mod_cast changes_le F i j
  have ha1 : ∀ i j, (a i j : ℝ) ≤ J * N := fun i j =>
    le_trans (by rw [ha]; exact_mod_cast card_filter_le _ _) (hJi i)
  have hX : ∀ i j, ⟪diff i j (comp (level α k) (ind k F) 3), diff i j (comp (level α k) (ind k F) 3)⟫_ℝ
      ≤ s * (2 * (a i j + a j i)) := by
    intro i j
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hch i j) hs0)
    refine (sq_le_sq₀ real_inner_self_nonneg (by positivity)).1 ?_
    have h1 := normSq_diff_le (d := 2) hn hmk (by norm_num; omega) F i j
    rw [← hN] at h1
    refine le_of_mul_le_mul_left ?_ hN0
    refine h1.trans ?_
    have h2 : (changes k F i j : ℝ) ≤ 4 * (J * N) := by
      have := hch i j; have := ha1 i j; have := ha1 j i; linarith
    have h3 := hyperConst_mono 3 hm
    calc hyperConst 3 m * (changes k F i j : ℝ) ^ 3
        ≤ hyperConst 3 M * (changes k F i j : ℝ) ^ 3 := by gcongr
      _ = hyperConst 3 M * (changes k F i j : ℝ) ^ 2 * changes k F i j := by ring
      _ ≤ hyperConst 3 M * (changes k F i j : ℝ) ^ 2 * (4 * (J * N)) := by gcongr
      _ = N * (4 * hyperConst 3 M * J * (changes k F i j : ℝ) ^ 2) := by ring
      _ = _ := by rw [← hs2]; ring
  have hU : level α k 2 ≤ level α k 3 := level_le_succ (by omega)
  have htot := sum_normSq_diff (d := 2) (comp_succ_mem hU (ind k F)) (fun v hv => by
    rw [real_inner_comm]; exact inner_comp_succ hU _ hv)
  have hsa : ∑ i, ∑ j, (a i j : ℝ) = k * #(jumps univ univ F k) := by
    rw [← sum_card_jumpsAt k F hF]
    push_cast; rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h1 : ∑ j, a i j = ∑ L ∈ jumpsAt k F i, #L := by
      simp only [ha, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun L _ => ?_
      rw [← card_filter]; congr 1; ext; simp
    have h2 : ∑ L ∈ jumpsAt k F i, #L = #(jumpsAt k F i) * k := by
      rw [sum_congr rfl (g := fun _ => k), sum_const, smul_eq_mul]
      intro L hL; exact (mem_powersetCard.1 (mem_filter.1 hL).1).2
    rw [h2] at h1
    rw [mul_comm]; exact_mod_cast h1
  have hjc := card_jumps_dens (W := univ) F (by omega : k < #(univ : Finset α))
  rw [hu, ← hN] at hjc
  have hΔ : dens univ F (k + 1) - dens univ F k ≤ 1 - 2 * dens univ F k := by
    have h1 := dens_compl (W := univ) hI (i := k) (j := k + m) (by rw [hu]; omega)
    have h2 := dens_mono (W := univ) F (by omega : k + 1 ≤ k + m) (by omega)
    linarith
  have hsum : ∑ i, ∑ j, ⟪diff i j (comp (level α k) (ind k F) 3),
      diff i j (comp (level α k) (ind k F) 3)⟫_ℝ ≤ s * (4 * (k * #(jumps univ univ F k))) := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hX i j).trans (le_of_eq ?_)
    simp_rw [← mul_sum, sum_add_distrib]
    rw [sum_comm (f := fun i j => (a j i : ℝ)), hsa]; ring
  have hnR : (Fintype.card α : ℝ) = 2 * k + m := by exact_mod_cast hn
  have hkR : (676 : ℝ) ≤ k := by exact_mod_cast hk
  have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hW : wt (ind k F) 3 = ⟪comp (level α k) (ind k F) 3, comp (level α k) (ind k F) 3⟫_ℝ := rfl
  have hW0 := wt_nonneg (ind k F) 3
  have hc12 : (4 * (((2 : ℕ) : ℝ) + 1) * (Fintype.card α - ((2 : ℕ) : ℝ)))
      = 12 * (Fintype.card α - 2) := by push_cast; ring
  rw [hc12] at htot
  rw [htot, ← hW, hjc] at hsum
  have hn0 : (0 : ℝ) < Fintype.card α := by rw [hnR]; linarith
  have h1 : N * (Fintype.card α - k) * (dens univ F (k + 1) - dens univ F k)
      ≤ N * D := by
    have h2 : (Fintype.card α - k) * (dens univ F (k + 1) - dens univ F k) ≤ D := by
      refine le_trans ?_ hD
      have h3 : 0 ≤ dens univ F (k + 1) - dens univ F k := by
        rw [sub_nonneg]; exact dens_le_succ F (by omega)
      rw [mul_comm (1 - _)]
      exact mul_le_mul (by linarith) hΔ h3 hn0.le
    calc _ = N * ((Fintype.card α - k) * (dens univ F (k + 1) - dens univ F k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hN0.le
  have h2 : s * (4 * (k * (N * (Fintype.card α - k) * (dens univ F (k + 1) - dens univ F k))))
      ≤ s * (4 * (k * (N * D))) := by gcongr
  have h3 : 12 * (k : ℝ) * wt (ind k F) 3 ≤ 12 * (Fintype.card α - 2) * wt (ind k F) 3 := by
    refine mul_le_mul_of_nonneg_right ?_ hW0
    rw [hnR]; linarith
  have h4 : 12 * (k : ℝ) * wt (ind k F) 3 ≤ 12 * k * (D * s * N) := by
    have h5 := h3.trans (hsum.trans h2)
    have h6 : 0 ≤ 12 * (k : ℝ) * wt (ind k F) 3 := by positivity
    have : s * (4 * (k * (N * D))) = 4 * k * (D * s * N) := by ring
    rw [this] at h5
    linarith
  exact le_of_mul_le_mul_left h4 (by positivity)

end IntersectingFamilyDegree

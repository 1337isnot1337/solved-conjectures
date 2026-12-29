import Conjectures.FoxWigdersonRemovalThresholds.Tools

/-!
# Points that see many regions

Two counting lemmas for the second upper bound on the chromatic threshold. First, among many dense
sets there are `D` with a dense intersection. Second, let `P i b` (`i < l`, `b` a truth value) be
subsets of `Ω` whose unions `P i false ∪ P i true` have density more than `2/3`, let `Λ u` be a set
for every choice `u` of truth values, and let every point of `Ω` be joined to more than a third of
`Ω`. Then there is one `u` and there are `D` indices `i` such that a positive proportion of the
points of `Ω` belongs to these `P i (u i)` and sees a positive proportion of `Λ u`.
-/

namespace FoxWigdersonRemovalThresholds

open Finset

local notation "‖" s "‖" => ((Finset.card s : ℕ) : ℝ)

/-- A finite set with a map to a finite type has a large fibre. -/
theorem exists_large_fiber {α β : Type*} [Fintype β] [DecidableEq β] (S : Finset α) (f : α → β)
    (hβ : 0 < Fintype.card β) : ∃ b, ‖S‖ / Fintype.card β ≤ ‖S.filter fun a => f a = b‖ := by
  by_contra! hcon
  have h1 : S.card = ∑ b, (S.filter fun a => f a = b).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have hne : (univ : Finset β).Nonempty := card_pos.1 (by rwa [card_univ])
  have h2 := sum_lt_sum_of_nonempty hne fun b _ => hcon b
  rw [sum_const, card_univ, nsmul_eq_mul] at h2
  have h3 : (0 : ℝ) < Fintype.card β := by exact_mod_cast hβ
  rw [mul_div_cancel₀ _ h3.ne'] at h2
  have h4 : ‖S‖ = ∑ b, ‖S.filter fun a => f a = b‖ := by exact_mod_cast h1
  linarith

/-- Among many dense sets there are `D` different ones with a dense intersection. -/
theorem exists_dense_inter (D : ℕ) {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, ∃ c' : ℝ, 0 < c' ∧
    ∀ (ι Ω : Type) [Fintype Ω] [Nonempty Ω] (I : Finset ι) (R : ι → Finset Ω), N ≤ I.card →
      (∀ i ∈ I, c * Fintype.card Ω ≤ ‖R i‖) → ∃ g : Fin D → ι, Function.Injective g ∧
        (∀ j, g j ∈ I) ∧ ∃ S : Finset Ω, c' * Fintype.card Ω ≤ ‖S‖ ∧ ∀ j, S ⊆ R (g j) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (D : ℝ) / c)
  rw [div_lt_iff₀ hc] at hN
  have hN0 : (0 : ℝ) < N := by
    by_contra! h
    have : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, zero_mul] at hN
    linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  refine ⟨N, c / 2 / (N : ℝ) ^ D, by positivity, fun ι Ω _ _ I R hI hR => ?_⟩
  obtain ⟨J, hJI, hJ⟩ := exists_subset_card_eq hI
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  let good : Finset Ω := univ.filter fun ω => D ≤ (J.filter fun i => ω ∈ R i).card
  have h1 : c * N * Fintype.card Ω ≤ ∑ ω : Ω, ‖J.filter fun i => ω ∈ R i‖ := by
    have h2 : ∑ ω : Ω, ‖J.filter fun i => ω ∈ R i‖ = ∑ i ∈ J, ‖R i‖ := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset Ω)) (t := J)
        fun ω i => ω ∈ R i
      simp only [bipartiteAbove, bipartiteBelow] at this
      have h3 : ∀ i, (univ.filter fun ω => ω ∈ R i) = R i := fun i => by ext; simp
      simp_rw [h3] at this
      exact_mod_cast this
    rw [h2]
    calc c * N * Fintype.card Ω = J.card • (c * Fintype.card Ω) := by
          rw [nsmul_eq_mul, hJ]; ring
      _ ≤ _ := card_nsmul_le_sum _ _ _ fun i hi => hR i (hJI hi)
  have h2 : ∑ ω : Ω, ‖J.filter fun i => ω ∈ R i‖ ≤ N * ‖good‖ + D * Fintype.card Ω := by
    calc _ ≤ ∑ ω : Ω, ((if ω ∈ good then (N : ℝ) else 0) + D) := by
          refine sum_le_sum fun ω _ => ?_
          split_ifs with h
          · have : ‖J.filter fun i => ω ∈ R i‖ ≤ N := by
              rw [← hJ]; exact_mod_cast card_filter_le _ _
            linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
          · have : (J.filter fun i => ω ∈ R i).card < D := by
              by_contra! h'
              exact h (mem_filter.2 ⟨mem_univ _, h'⟩)
            rw [zero_add]
            exact_mod_cast this.le
      _ = _ := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter,
            sum_const, nsmul_eq_mul]
          ring
  have hgood : c / 2 * Fintype.card Ω ≤ ‖good‖ := by
    refine le_of_mul_le_mul_left ?_ hN0
    nlinarith
  -- every good point chooses `D` sets
  have h3 : ∀ ω, ∃ g : Fin D → J, ω ∈ good → Function.Injective g ∧ ∀ j, ω ∈ R (g j) := by
    intro ω
    by_cases h : ω ∈ good
    · obtain ⟨T, hT, hTD⟩ := exists_subset_card_eq (mem_filter.1 h).2
      let e := (T.equivFinOfCardEq hTD).symm
      exact ⟨fun j => ⟨e j, (mem_filter.1 (hT (e j).2)).1⟩, fun _ =>
        ⟨fun a b hab => e.injective (Subtype.ext (by simpa using hab)),
          fun j => (mem_filter.1 (hT (e j).2)).2⟩⟩
    · have hJ0 : 0 < J.card := by rw [hJ]; exact_mod_cast hN0
      obtain ⟨i, hi⟩ := card_pos.1 hJ0
      exact ⟨fun _ => ⟨i, hi⟩, fun h' => absurd h' h⟩
  choose g hg using h3
  have hcard : Fintype.card (Fin D → J) = N ^ D := by
    rw [Fintype.card_fun, Fintype.card_coe, hJ, Fintype.card_fin]
  have hN1 : 0 < N := by exact_mod_cast hN0
  obtain ⟨g₀, hg₀⟩ := exists_large_fiber good g (by rw [hcard]; positivity)
  rw [hcard] at hg₀
  have hpos : (0 : ℝ) < ‖good.filter fun ω => g ω = g₀‖ := by
    refine lt_of_lt_of_le ?_ hg₀
    push_cast
    have : 0 < ‖good‖ := lt_of_lt_of_le (by positivity) hgood
    positivity
  obtain ⟨ω₀, hω₀⟩ := card_pos.1 (Nat.cast_pos.1 hpos)
  obtain ⟨h4, h5⟩ := mem_filter.1 hω₀
  refine ⟨fun j => g₀ j, fun a b hab => ?_, fun j => hJI (g₀ j).2,
    good.filter fun ω => g ω = g₀, le_trans ?_ hg₀, fun j ω hω => ?_⟩
  · have := (hg ω₀ h4).1
    rw [h5] at this
    exact this (Subtype.ext hab)
  · push_cast
    rw [div_mul_eq_mul_div]
    gcongr
  · obtain ⟨h6, h7⟩ := mem_filter.1 hω
    have := (hg ω h6).2 j
    rwa [h7] at this

/-- Few choices `u` agree with a given choice `g` in fewer than `D` elements of a large set `B`. -/
theorem card_few_agree_le {l : ℕ} (B : Finset (Fin l)) (g : Fin l → Bool) (D : ℕ) :
    ‖univ.filter fun u : Fin l → Bool => (B.filter fun i => u i = g i).card < D‖ ≤
      2 ^ D * ((3 / 4 : ℝ) ^ B.card * 2 ^ l) := by
  classical
  let f : Fin l → Bool → ℝ := fun i b => if i ∈ B ∧ b = g i then 1 / 2 else 1
  have h1 : ∑ u : Fin l → Bool, ∏ i, f i (u i) = (3 / 4 : ℝ) ^ B.card * 2 ^ l := by
    have h2 := prod_univ_sum (fun _ : Fin l => (univ : Finset Bool)) f
    rw [Fintype.piFinset_univ] at h2
    rw [← h2]
    have h3 : ∀ i, ∑ b, f i b = (if i ∈ B then 3 / 4 else 1) * 2 := by
      intro i
      by_cases hi : i ∈ B
      · cases hg : g i <;> simp [f, hi, hg] <;> norm_num
      · simp [f, hi]
    simp_rw [h3]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_mem, univ_inter,
      prod_const]
  have h4 : ∀ u : Fin l → Bool, ∏ i, f i (u i) = (1 / 2) ^ (B.filter fun i => u i = g i).card := by
    intro u
    simp only [f]
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    congr 2
    ext i
    simp
  have h5 : ∀ u ∈ univ.filter fun u : Fin l → Bool => (B.filter fun i => u i = g i).card < D,
      (1 / 2 : ℝ) ^ D ≤ ∏ i, f i (u i) := by
    intro u hu
    rw [h4]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.1 hu).2.le
  have h6 := card_nsmul_le_sum _ _ _ h5
  have h7 : ∑ u ∈ univ.filter fun u : Fin l → Bool => (B.filter fun i => u i = g i).card < D,
      ∏ i, f i (u i) ≤ ∑ u : Fin l → Bool, ∏ i, f i (u i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => by rw [h4]; positivity
  rw [nsmul_eq_mul] at h6
  rw [← h1]
  have h8 := h6.trans h7
  have h9 : (0 : ℝ) < 2 ^ D := by positivity
  rw [div_pow, one_pow, mul_one_div, div_le_iff₀ h9] at h8
  linarith

open Classical in
/-- Points that see many regions. -/
theorem exists_side {β : ℝ} (hβ : 0 < β) (D : ℕ) : ∃ l : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (P : Fin l → Bool → Finset Ω)
      (Λ : (Fin l → Bool) → Finset Ω) (E : Ω → Ω → Prop), (∀ x y, E x y → E y x) →
      (∀ u, (Λ u).Nonempty) →
      (∀ ω, (1 / 3 + β) * Fintype.card Ω ≤ ‖univ.filter fun z => E ω z‖) →
      (∀ i, (2 / 3 + β) * Fintype.card Ω ≤ ‖P i false ∪ P i true‖) →
      ∃ (u : Fin l → Bool) (g : Fin D → Fin l), Function.Injective g ∧ ∃ Z : Finset Ω,
        c * Fintype.card Ω ≤ ‖Z‖ ∧ ∀ z ∈ Z,
          β / 2 * ‖Λ u‖ ≤ ‖(Λ u).filter fun ω => E z ω‖ ∧ ∀ j, z ∈ P (g j) (u (g j)) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < β / 2 / 2 ^ D by positivity)
    (show (3 / 4 : ℝ) < 1 by norm_num)
  obtain ⟨l₀, hl₀⟩ := exists_nat_gt ((k : ℝ) / β)
  rw [div_lt_iff₀ hβ] at hl₀
  let l := l₀
  have hl : (0 : ℝ) < l := by
    by_contra! h
    have : (l₀ : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, zero_mul] at hl₀
    exact absurd hl₀ (not_lt.2 (Nat.cast_nonneg _))
  let Y := (Fin l → Bool) × (Fin D → Fin l)
  have hl' : 0 < l := by exact_mod_cast hl
  have : Nonempty (Fin l) := ⟨⟨0, hl'⟩⟩
  have hY : 0 < Fintype.card Y := Fintype.card_pos
  have hY' : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hY
  refine ⟨l, β / 2 / Fintype.card Y, by positivity, fun Ω _ _ P Λ E hE hΛ h1 h2 => ?_⟩
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hΛ' : ∀ u, (0 : ℝ) < ‖Λ u‖ := fun u => by exact_mod_cast (hΛ u).card_pos
  let r : (Fin l → Bool) → Ω → ℝ := fun u z => ‖(Λ u).filter fun ω => E z ω‖ / ‖Λ u‖
  have hr0 : ∀ u z, 0 ≤ r u z := fun u z => by positivity
  have hr1 : ∀ u z, r u z ≤ 1 := fun u z =>
    div_le_one_of_le₀ (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)
  let B : Ω → Finset (Fin l) := fun z => univ.filter fun i => z ∈ P i false ∪ P i true
  have hr : ∀ u, (1 / 3 + β) * Fintype.card Ω ≤ ∑ z, r u z := by
    intro u
    simp only [r]
    rw [← sum_div, le_div_iff₀ (hΛ' u)]
    have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset Ω))
      (t := Λ u) fun z ω => E z ω
    simp only [bipartiteAbove, bipartiteBelow] at h3
    have h4 : ∑ z : Ω, ‖(Λ u).filter fun ω => E z ω‖ =
        ∑ ω ∈ Λ u, ‖univ.filter fun z => E z ω‖ := by exact_mod_cast h3
    rw [h4, mul_comm, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun ω _ => (h1 ω).trans ?_
    exact_mod_cast card_le_card fun z hz =>
      mem_filter.2 ⟨mem_univ _, hE _ _ (mem_filter.1 hz).2⟩
  have hB : l * ((2 / 3 + β) * Fintype.card Ω) ≤ ∑ z, ‖B z‖ := by
    have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset Ω))
      (t := (univ : Finset (Fin l))) fun z i => z ∈ P i false ∪ P i true
    simp only [bipartiteAbove, bipartiteBelow] at h3
    have h4 : ∑ z : Ω, ‖B z‖ = ∑ i : Fin l, ‖P i false ∪ P i true‖ := by
      have h5 : ∀ i : Fin l, (univ.filter fun z => z ∈ P i false ∪ P i true) =
          P i false ∪ P i true := fun i => by ext; simp
      simp_rw [h5] at h3
      exact_mod_cast h3
    rw [h4]
    have := card_nsmul_le_sum (univ : Finset (Fin l)) _ _ fun i _ => h2 i
    rwa [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  let A : Ω → ℝ := fun z => (∑ u, r u z) / 2 ^ l
  have hcu : (Fintype.card (Fin l → Bool) : ℝ) = 2 ^ l := by simp
  have hA : (1 / 3 + β) * Fintype.card Ω ≤ ∑ z, A z := by
    simp only [A]
    rw [← sum_div, le_div_iff₀ (by positivity), sum_comm]
    have := card_nsmul_le_sum (univ : Finset (Fin l → Bool)) _ _ fun u _ => hr u
    rw [card_univ, nsmul_eq_mul, hcu] at this
    linarith
  have hA1 : ∀ z, A z ≤ 1 := by
    intro z
    refine div_le_one_of_le₀ ?_ (by positivity)
    have := sum_le_card_nsmul (univ : Finset (Fin l → Bool)) _ _ fun u _ => hr1 u z
    rwa [card_univ, nsmul_eq_mul, hcu, mul_one] at this
  have hB1 : ∀ z, ‖B z‖ / l ≤ 1 := by
    intro z
    refine div_le_one_of_le₀ ?_ hl.le
    have := card_le_univ (B z)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  let Z₀ : Finset Ω := univ.filter fun z => 1 + β ≤ A z + ‖B z‖ / l
  have hZ₀ : β / 2 * Fintype.card Ω ≤ ‖Z₀‖ := by
    have h3 : ∑ z, (A z + ‖B z‖ / l) ≤ ∑ z, ((if z ∈ Z₀ then (2 : ℝ) else 0) + (1 + β)) := by
      refine sum_le_sum fun z _ => ?_
      split_ifs with h
      · linarith [hA1 z, hB1 z]
      · have : A z + ‖B z‖ / l < 1 + β := by
          by_contra! h'
          exact h (mem_filter.2 ⟨mem_univ _, h'⟩)
        linarith
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem,
      univ_inter, sum_const, nsmul_eq_mul] at h3
    have h5 : ∑ z, ‖B z‖ / (l : ℝ) = (∑ z, ‖B z‖) / l := (sum_div _ _ _).symm
    rw [h5] at h3
    change ∑ z, A z + _ ≤ _ at h3
    have h4 : (2 / 3 + β) * Fintype.card Ω ≤ (∑ z, ‖B z‖) / l := by
      rw [le_div_iff₀ hl]
      linarith
    linarith
  -- every point of `Z₀` has a good choice
  have h3 : ∀ z, ∃ y : Y, z ∈ Z₀ → Function.Injective y.2 ∧
      β / 2 * ‖Λ y.1‖ ≤ ‖(Λ y.1).filter fun ω => E z ω‖ ∧ ∀ j, z ∈ P (y.2 j) (y.1 (y.2 j)) := by
    intro z
    by_cases hz : z ∈ Z₀
    swap
    · exact ⟨Classical.arbitrary Y, fun h => absurd h hz⟩
    have hz' := (mem_filter.1 hz).2
    have hAz : β ≤ A z := by linarith [hB1 z]
    have hBz : β * l ≤ ‖B z‖ := by
      rw [← le_div_iff₀ hl]
      linarith [hA1 z]
    have hkB : k ≤ (B z).card := by
      have : (k : ℝ) < ‖B z‖ := by
        refine hl₀.trans_le ?_
        rw [mul_comm]; exact hBz
      exact_mod_cast this.le
    let g₀ : Fin l → Bool := fun i => decide (z ∈ P i true)
    have hg₀ : ∀ i ∈ B z, z ∈ P i (g₀ i) := by
      intro i hi
      by_cases h : z ∈ P i true
      · simp [g₀, h]
      · have := (mem_filter.1 hi).2
        simp only [mem_union, h, or_false] at this
        simpa [g₀, h] using this
    let few := univ.filter fun u : Fin l → Bool => ((B z).filter fun i => u i = g₀ i).card < D
    have hfew : ‖few‖ < β / 2 * 2 ^ l := by
      refine (card_few_agree_le (B z) g₀ D).trans_lt ?_
      have h4 : (3 / 4 : ℝ) ^ (B z).card ≤ (3 / 4 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkB
      rw [lt_div_iff₀ (by positivity)] at hk
      rw [← mul_assoc]
      refine mul_lt_mul_of_pos_right ?_ (by positivity)
      calc _ ≤ 2 ^ D * (3 / 4 : ℝ) ^ k := by gcongr
        _ < _ := by linarith
    let big := univ.filter fun u : Fin l → Bool => β / 2 ≤ r u z
    have hbig : β / 2 * 2 ^ l ≤ ‖big‖ := by
      have h4 : ∑ u, r u z ≤ ∑ u, ((if u ∈ big then (1 : ℝ) else 0) + β / 2) := by
        refine sum_le_sum fun u _ => ?_
        split_ifs with h
        · linarith [hr1 u z]
        · have : r u z < β / 2 := by
            by_contra! h'
            exact h (mem_filter.2 ⟨mem_univ _, h'⟩)
          linarith
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter, sum_const,
        nsmul_eq_mul, hcu, mul_one] at h4
      have h5 : β * 2 ^ l ≤ ∑ u, r u z := by
        rwa [← le_div_iff₀ (by positivity)]
      linarith
    obtain ⟨u, hu, hu'⟩ := exists_mem_notMem_of_card_lt_card
      (show few.card < big.card by exact_mod_cast hfew.trans_le hbig)
    have hu1 : D ≤ ((B z).filter fun i => u i = g₀ i).card := by
      by_contra! h
      exact hu' (mem_filter.2 ⟨mem_univ _, h⟩)
    obtain ⟨S, hS, hSD⟩ := exists_subset_card_eq hu1
    let e := (S.equivFinOfCardEq hSD).symm
    refine ⟨(u, fun j => e j), fun _ => ⟨fun a b hab => e.injective (Subtype.ext hab), ?_,
      fun j => ?_⟩⟩
    · have := (mem_filter.1 hu).2
      simp only [r] at this
      rwa [le_div_iff₀ (hΛ' u)] at this
    · obtain ⟨h4, h5⟩ := mem_filter.1 (hS (e j).2)
      change z ∈ P (e j) (u (e j))
      rw [h5]
      exact hg₀ _ h4
  choose y hy using h3
  obtain ⟨y₀, hy₀⟩ := exists_large_fiber Z₀ y hY
  have hc : β / 2 / Fintype.card Y * Fintype.card Ω ≤ ‖Z₀.filter fun z => y z = y₀‖ := by
    refine le_trans ?_ hy₀
    rw [div_mul_eq_mul_div]
    gcongr
  obtain ⟨z₀, hz₀⟩ := card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hc))
  obtain ⟨h4, h5⟩ := mem_filter.1 hz₀
  refine ⟨y₀.1, y₀.2, h5 ▸ (hy z₀ h4).1, _, hc, fun z hz => ?_⟩
  obtain ⟨h6, h7⟩ := mem_filter.1 hz
  exact h7 ▸ (hy z h6).2

end FoxWigdersonRemovalThresholds

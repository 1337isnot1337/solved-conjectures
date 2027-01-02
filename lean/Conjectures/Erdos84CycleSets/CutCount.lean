import Conjectures.Erdos84CycleSets.Count
import Conjectures.Erdos84CycleSets.DepthSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Counting families with short rows

The counting argument of `CUT.md`, Section 4, for families of integer points with few rows. In each
round every row with many entries has a quarter of them on one of a few lists. So the covered
entries form a subset of few possible positions.
-/

set_option linter.style.header false

open Finset

namespace Erdos84CycleSets

/-! ### Subsets with few elements -/

/-- The number of bits that describe at most `t` of `N` positions. -/
noncomputable def cost (N t : ℝ) : ℝ := t * Real.logb 2 (4 * N / t)

lemma cost_nonneg {N t : ℝ} (ht : 0 < t) (htN : t ≤ N) : 0 ≤ cost N t := by
  refine mul_nonneg ht.le (Real.logb_nonneg (by norm_num) ?_)
  rw [le_div_iff₀ ht]; linarith

lemma card_subsets_le {α : Type*} (P : Finset α) {N t : ℝ} (ht : 0 < t) (htN : t ≤ N)
    (hP : #P ≤ N) : (#(P.powerset.filter fun S => (#S : ℝ) ≤ t) : ℝ) ≤ 2 ^ cost N t := by
  classical
  have hN : 0 < N := ht.trans_le htN
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = t / N := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hN]; exact htN
  have h1 : (#(P.powerset.filter fun S => (#S : ℝ) ≤ t) : ℝ) * x ^ t ≤ Real.exp t := by
    calc _ = ∑ S ∈ P.powerset.filter fun S => (#S : ℝ) ≤ t, x ^ t := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ P.powerset.filter fun S => (#S : ℝ) ≤ t, x ^ #S := by
          refine sum_le_sum fun S hS => ?_
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (mem_filter.1 hS).2
      _ ≤ ∑ S ∈ P.powerset, x ^ #S :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = (x + 1) ^ #P := by
          rw [← sum_pow_mul_eq_add_pow]; simp
      _ ≤ Real.exp x ^ #P := by gcongr; exact Real.add_one_le_exp x
      _ = Real.exp (#P * x) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp t := by
          refine Real.exp_le_exp.2 ?_
          calc (#P : ℝ) * x ≤ N * x := by gcongr
            _ = t := by rw [hx]; field_simp
  have h2 : Real.exp t ≤ (4 : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have h3 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h4 : 1 / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at this ⊢; exact this
    nlinarith
  have h3 : (2 : ℝ) ^ cost N t = 4 ^ t / x ^ t := by
    rw [cost, mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      ← Real.div_rpow (by norm_num) hx0.le, hx]
    congr 1; field_simp
  rw [h3, le_div_iff₀ (by positivity)]
  exact h1.trans h2

/-! ### One round -/

/-- The families in the box `[0, M]²` with at most `R` rows, short lists, at most `m` points and at
most `max (16 b) r` points in every row. -/
noncomputable def rowFamilies (M b K Q R m : ℕ) (r : ℝ) : Finset (Finset (ℤ × ℤ)) := by
  classical
  exact (Icc (0 : ℤ) M ×ˢ Icc (0 : ℤ) M).powerset.filter fun G => ShortRows G b K Q ∧
    #(G.image Prod.fst) ≤ R ∧ #G ≤ m ∧ ∀ z, (#(colOf G z) : ℝ) ≤ max (16 * (b : ℝ)) r

variable {M b K Q R m Λ : ℕ}

lemma mem_rowFamilies {r : ℝ} {G : Finset (ℤ × ℤ)} : G ∈ rowFamilies M b K Q R m r ↔
    G ⊆ Icc (0 : ℤ) M ×ˢ Icc (0 : ℤ) M ∧ ShortRows G b K Q ∧
    #(G.image Prod.fst) ≤ R ∧ #G ≤ m ∧ ∀ z, (#(colOf G z) : ℝ) ≤ max (16 * (b : ℝ)) r := by
  classical
  simp [rowFamilies]

/-- The possible position sets of one round: unions of few rectangles. -/
noncomputable def positions (M Q R N : ℕ) : Finset (Finset (ℤ × ℤ)) := by
  classical
  exact (unions ((((Icc (0 : ℤ) M).powerset.filter fun Z => #Z ≤ R) ×ˢ
    ((Icc (0 : ℤ) M).powerset.filter fun A => #A ≤ 2 * Q)).image fun p => p.1 ×ˢ p.2) N).filter
      fun P => #P ≤ 2 * Q * R

/-- The number of possible position sets. -/
lemma card_positions {N ℓ : ℕ} (hM : M + 2 ≤ 2 ^ ℓ) :
    #(positions M Q R N) ≤ 2 ^ (N * (ℓ * (R + 2 * Q) + 1)) := by
  classical
  refine (card_filter_le _ _).trans ((card_unions _ _).trans ?_)
  rw [mul_comm N, pow_mul]
  refine Nat.pow_le_pow_left ?_ N
  have h1 : ∀ k, #((Icc (0 : ℤ) M).powerset.filter fun Z => #Z ≤ k) ≤ 2 ^ (ℓ * k) := fun k => by
    refine (card_small_subsets _ _).trans ?_
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ k
    rw [Int.card_Icc]; omega
  have h2 := (card_image_le (s := ((Icc (0 : ℤ) M).powerset.filter fun Z => #Z ≤ R) ×ˢ
    ((Icc (0 : ℤ) M).powerset.filter fun A => #A ≤ 2 * Q)) (f := fun p => p.1 ×ˢ p.2)).trans
      ((card_product _ _).le.trans (Nat.mul_le_mul (h1 R) (h1 (2 * Q))))
  rw [← pow_add, ← Nat.mul_add] at h2
  have h3 : 1 ≤ 2 ^ (ℓ * (R + 2 * Q)) := Nat.one_le_two_pow
  rw [pow_succ]; omega

/-- After one round every row with many points has lost a quarter of them. -/
lemma exists_positions (hb : 1 ≤ b) (hM : M < 2 ^ Λ) {r : ℝ} {G : Finset (ℤ × ℤ)}
    (hG : G ∈ rowFamilies M b K Q R m r) : ∃ P ∈ positions M Q R (Λ * (81 * (K + 1))),
      G \ P ∈ rowFamilies M b K Q R m (3 / 4 * r) := by
  classical
  obtain ⟨g1, g2, g3, g4, g5⟩ := mem_rowFamilies.1 hG
  have hbox : ∀ p ∈ G, (0 ≤ p.1 ∧ p.1 ≤ M) ∧ 0 ≤ p.2 ∧ p.2 ≤ M := fun p hp => by
    have := g1 hp
    rwa [mem_product, mem_Icc, mem_Icc] at this
  obtain ⟨I, h1, h2, h3⟩ := exists_lists hb g2.list g2.free (Λ := Λ) fun p hp q hq => by
    have := hbox p hp
    have := hbox q hq
    have h4 : ((M : ℕ) : ℤ) < 2 ^ Λ := by exact_mod_cast hM
    omega
  have hJ : ∀ z, ∃ A, 16 * b ≤ #(colOf G z) → A ∈ I ∧ #(colOf G z) ≤ 4 * #(colOf G z ∩ A) := by
    intro z
    by_cases hz : 16 * b ≤ #(colOf G z)
    · obtain ⟨A, hA, h4⟩ := h3 z hz
      exact ⟨A, fun _ => ⟨hA, h4⟩⟩
    · exact ⟨∅, fun h => absurd h hz⟩
  choose J hJ using hJ
  set Z := (G.image Prod.fst).filter fun z => 16 * b ≤ #(colOf G z) with hZ
  have hZbox : Z ⊆ Icc (0 : ℤ) M := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_filter.1 hz).1
    exact mem_Icc.2 (hbox p hp).1
  have hZR : #Z ≤ R := (card_filter_le _ _).trans g3
  set rect : Finset ℤ → Finset (ℤ × ℤ) := fun A =>
    (Z.filter fun z => J z = A) ×ˢ (A ∩ Icc (0 : ℤ) M) with hrect
  have hPc : #(I.biUnion rect) ≤ 2 * Q * R := by
    calc #(I.biUnion rect) ≤ ∑ A ∈ I, #(rect A) := card_biUnion_le
      _ ≤ ∑ A ∈ I, #(Z.filter fun z => J z = A) * (2 * Q) := by
          refine sum_le_sum fun A hA => ?_
          rw [hrect, card_product]
          exact Nat.mul_le_mul_left _ ((card_le_card inter_subset_left).trans (h2 A hA))
      _ = #Z * (2 * Q) := by
          rw [← sum_mul, ← card_eq_sum_card_fiberwise fun z hz => (hJ z (mem_filter.1 hz).2).1]
      _ ≤ R * (2 * Q) := Nat.mul_le_mul_right _ hZR
      _ = _ := by ring
  refine ⟨I.biUnion rect, mem_filter.2 ⟨unions_mono _ h1 (biUnion_mem_unions _ I rect fun A hA => ?_),
    hPc⟩, mem_rowFamilies.2 ⟨sdiff_subset.trans g1, g2.subset sdiff_subset,
      (card_le_card (image_subset_image sdiff_subset)).trans g3,
      (card_le_card sdiff_subset).trans g4, fun z => ?_⟩⟩
  · exact mem_image.2 ⟨(Z.filter fun z => J z = A, A ∩ Icc (0 : ℤ) M), mem_product.2
      ⟨mem_filter.2 ⟨mem_powerset.2 ((filter_subset _ _).trans hZbox),
        (card_filter_le _ _).trans hZR⟩, mem_filter.2 ⟨mem_powerset.2 inter_subset_right,
        (card_le_card inter_subset_left).trans (h2 A hA)⟩⟩, rfl⟩
  · have h4 := card_le_card (colOf_subset (sdiff_subset : G \ I.biUnion rect ⊆ G) z)
    rcases le_or_gt (16 * b) #(colOf G z) with h5 | h5
    · obtain ⟨h6, h7⟩ := hJ z h5
      have h8 : colOf (G \ I.biUnion rect) z ⊆ colOf G z \ J z := by
        intro u hu
        have h9 := mem_sdiff.1 (mem_colOf.1 hu)
        have h10 := hbox _ h9.1
        refine mem_sdiff.2 ⟨mem_colOf.2 h9.1, fun h11 => h9.2 (mem_biUnion.2 ⟨J z, h6, ?_⟩)⟩
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_image_of_mem _ h9.1, h5⟩, rfl⟩,
          mem_inter.2 ⟨h11, mem_Icc.2 h10.2⟩⟩
      have h9 := card_le_card h8
      have h10 := card_sdiff_add_card_inter (colOf G z) (J z)
      have h11 : 4 * #(colOf (G \ I.biUnion rect) z) ≤ 3 * #(colOf G z) := by omega
      have h12 : (4 * #(colOf (G \ I.biUnion rect) z) : ℝ) ≤ 3 * #(colOf G z) := by
        exact_mod_cast h11
      have h13 := g5 z
      rcases max_cases (16 * b : ℝ) r with ⟨h14, h15⟩ | ⟨h14, h15⟩
      · rw [h14] at h13
        have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        exact le_max_of_le_left (by linarith)
      · rw [h14] at h13
        exact le_max_of_le_right (by linarith)
    · refine le_max_of_le_left ?_
      exact_mod_cast h4.trans h5.le

/-- The number of families before and after one round. -/
lemma card_round (hb : 1 ≤ b) (hM : M < 2 ^ Λ) {ℓ : ℕ} (hℓ : M + 2 ≤ 2 ^ ℓ) {r t : ℝ} (ht : 0 < t)
    (htQ : t ≤ 2 * Q * R) (hrt : min (m : ℝ) (R * max (16 * (b : ℝ)) r) ≤ t) :
    (#(rowFamilies M b K Q R m r) : ℝ) ≤
      2 ^ (((Λ * (81 * (K + 1)) * (ℓ * (R + 2 * Q) + 1) : ℕ) : ℝ) + cost (2 * Q * R) t) *
        #(rowFamilies M b K Q R m (3 / 4 * r)) := by
  classical
  have hsize : ∀ G ∈ rowFamilies M b K Q R m r, (#G : ℝ) ≤ t := by
    intro G hG
    obtain ⟨-, -, g3, g4, g5⟩ := mem_rowFamilies.1 hG
    refine le_trans (le_min (by exact_mod_cast g4) ?_) hrt
    have h1 : (#G : ℝ) = ∑ z ∈ G.image Prod.fst, (#(colOf G z) : ℝ) := by
      rw [card_eq_sum_card_image Prod.fst G]
      push_cast
      refine sum_congr rfl fun z _ => ?_
      rw [colOf, card_image_of_injOn]
      intro p hp q hq h
      exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h
    rw [h1]
    refine (sum_le_sum fun z _ => g5 z).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have : (0 : ℝ) ≤ max (16 * (b : ℝ)) r := le_max_of_le_left (by positivity)
    gcongr
  have hcov : rowFamilies M b K Q R m r ⊆ (positions M Q R (Λ * (81 * (K + 1)))).biUnion fun P =>
      ((P.powerset.filter fun S => (#S : ℝ) ≤ t) ×ˢ rowFamilies M b K Q R m (3 / 4 * r)).image
        fun x => x.1 ∪ x.2 := by
    intro G hG
    obtain ⟨P, hP, hGP⟩ := exists_positions hb hM hG
    refine mem_biUnion.2 ⟨P, hP, mem_image.2 ⟨(G ∩ P, G \ P), mem_product.2 ⟨mem_filter.2
      ⟨mem_powerset.2 inter_subset_right, le_trans ?_ (hsize G hG)⟩, hGP⟩, ?_⟩⟩
    · exact_mod_cast card_le_card inter_subset_left
    · rw [union_comm]; exact sdiff_union_inter G P
  have h1 : (#(rowFamilies M b K Q R m r) : ℝ) ≤ ∑ _P ∈ positions M Q R (Λ * (81 * (K + 1))),
      2 ^ cost (2 * Q * R) t * (#(rowFamilies M b K Q R m (3 / 4 * r)) : ℝ) := by
    have h2 : (#(rowFamilies M b K Q R m r) : ℝ) ≤ ∑ P ∈ positions M Q R (Λ * (81 * (K + 1))),
        ((#(P.powerset.filter fun S => (#S : ℝ) ≤ t) *
          #(rowFamilies M b K Q R m (3 / 4 * r)) : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans (card_biUnion_le.trans (sum_le_sum fun P _ =>
        card_image_le.trans (card_product _ _).le))
    refine h2.trans (sum_le_sum fun P hP => ?_)
    push_cast
    gcongr
    refine card_subsets_le P ht htQ ?_
    exact_mod_cast (mem_filter.1 hP).2
  refine h1.trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, Real.rpow_add (by norm_num), Real.rpow_natCast]
  gcongr
  exact_mod_cast card_positions hℓ

/-! ### All rounds -/

lemma logb_four_thirds_le : Real.logb 2 (4 / 3) ≤ 1 / 2 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by norm_num)

/-- The costs of all rounds. -/
lemma sum_cost_le {B m : ℝ} (hm : 0 < m) (hmB : m ≤ B) (k : ℕ) :
    ∑ i ∈ range k, cost B (min m (B * (3 / 4) ^ i)) ≤ 18 * m * (1 + Real.logb 2 (B / m)) ^ 2 := by
  have hB : 0 < B := hm.trans_le hmB
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.logb 2 (B / m) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]; exact Real.logb_nonneg (by norm_num) ((one_le_div hm).2 hmB)
  rw [← hy]
  have hl4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have hex : ∃ i : ℕ, B * (3 / 4) ^ i ≤ m := by
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (show 0 < m / B by positivity)
      (show (3 / 4 : ℝ) < 1 by norm_num)
    rw [lt_div_iff₀ hB] at hi
    exact ⟨i, by linarith⟩
  classical
  set i₀ := Nat.find hex with hi₀
  have h1 : B * (3 / 4) ^ i₀ ≤ m := Nat.find_spec hex
  have h2 : (i₀ : ℝ) ≤ 1 + 3 * y := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · rw [h]; push_cast; linarith
    have h3 := not_le.1 (Nat.find_min hex (show i₀ - 1 < i₀ by omega))
    have h4 : (4 / 3 : ℝ) ^ (i₀ - 1) ≤ B / m := by
      rw [le_div_iff₀ hm]
      have h5 : (4 / 3 : ℝ) ^ (i₀ - 1) * (3 / 4) ^ (i₀ - 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc (4 / 3 : ℝ) ^ (i₀ - 1) * m ≤ (4 / 3 : ℝ) ^ (i₀ - 1) * (B * (3 / 4) ^ (i₀ - 1)) := by
            gcongr
        _ = B * ((4 / 3 : ℝ) ^ (i₀ - 1) * (3 / 4) ^ (i₀ - 1)) := by ring
        _ = B := by rw [h5, mul_one]
    have h6 : (2 : ℝ) ^ (i₀ - 1) ≤ (B / m) ^ 3 := by
      calc (2 : ℝ) ^ (i₀ - 1) ≤ ((4 / 3 : ℝ) ^ 3) ^ (i₀ - 1) := by gcongr; norm_num
        _ = ((4 / 3 : ℝ) ^ (i₀ - 1)) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ _ := by gcongr
    have h7 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h6
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), ← hy,
      Nat.cast_sub h] at h7
    push_cast at h7
    linarith
  have hhigh : ∀ i < i₀, cost B (min m (B * (3 / 4) ^ i)) = m * (2 + y) := by
    intro i hi
    have h3 := not_le.1 (Nat.find_min hex hi)
    rw [min_eq_left h3.le, cost, mul_div_assoc, Real.logb_mul (by norm_num) (by positivity), hl4, hy]
  have hlow : ∀ j : ℕ, cost B (min m (B * (3 / 4) ^ (i₀ + j))) ≤
      m * ((3 / 4) ^ j * ((2 + i₀ / 2 : ℝ) + j / 2)) := by
    intro j
    have h3 : B * (3 / 4 : ℝ) ^ (i₀ + j) ≤ m * (3 / 4) ^ j := by
      rw [pow_add, ← mul_assoc]; gcongr
    have h4 : (3 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h5 : B * (3 / 4 : ℝ) ^ (i₀ + j) ≤ m := h3.trans (by nlinarith)
    rw [min_eq_right h5, cost]
    have h6 : 4 * B / (B * (3 / 4 : ℝ) ^ (i₀ + j)) = 4 * (4 / 3) ^ (i₀ + j) := by
      have h7 : (4 / 3 : ℝ) ^ (i₀ + j) * (3 / 4) ^ (i₀ + j) = 1 := by rw [← mul_pow]; norm_num
      rw [div_eq_iff (by positivity)]
      linear_combination (-4 * B) * h7
    rw [h6, Real.logb_mul (by norm_num) (by positivity), hl4, Real.logb_pow]
    have h7 : ((i₀ + j : ℕ) : ℝ) * Real.logb 2 (4 / 3) ≤ (i₀ + j : ℕ) * (1 / 2) :=
      mul_le_mul_of_nonneg_left logb_four_thirds_le (Nat.cast_nonneg _)
    push_cast at h7 ⊢
    calc _ ≤ m * (3 / 4) ^ j * (2 + (i₀ + j) * (1 / 2) : ℝ) := by
          refine mul_le_mul h3 (by linarith) ?_ (by positivity)
          have : 0 ≤ Real.logb 2 (4 / 3) := Real.logb_nonneg (by norm_num) (by norm_num)
          positivity
      _ = _ := by ring
  have hgeo : ∀ (u : ℝ) (J : ℕ), ∑ j ∈ range J, (3 / 4 : ℝ) ^ j * (u + j / 2) =
      4 * u + 6 - (3 / 4) ^ J * (4 * u + 6 + 2 * J) := by
    intro u J
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, ih, pow_succ]; push_cast; ring
  have hsum : ∑ i ∈ range k, cost B (min m (B * (3 / 4) ^ i)) ≤
      ∑ i ∈ range (i₀ + k), cost B (min m (B * (3 / 4) ^ i)) := by
    refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i _ _ => ?_
    exact cost_nonneg (by positivity) ((min_le_left _ _).trans hmB)
  refine hsum.trans ?_
  rw [sum_range_add, sum_congr rfl fun i hi => hhigh i (mem_range.1 hi), sum_const, card_range,
    nsmul_eq_mul]
  have h3 : ∑ j ∈ range k, cost B (min m (B * (3 / 4) ^ (i₀ + j))) ≤ m * (4 * (2 + i₀ / 2) + 6) := by
    refine (sum_le_sum fun j _ => hlow j).trans ?_
    rw [← mul_sum, hgeo]
    gcongr
    have : (0 : ℝ) ≤ (3 / 4) ^ k * (4 * (2 + i₀ / 2) + 6 + 2 * k) := by positivity
    linarith
  calc _ ≤ i₀ * (m * (2 + y)) + m * (4 * (2 + i₀ / 2) + 6) := add_le_add_right h3 _
    _ = m * (i₀ * (4 + y) + 14) := by ring
    _ ≤ m * ((1 + 3 * y) * (4 + y) + 14) := by gcongr
    _ ≤ m * (18 * (1 + y) ^ 2) := by gcongr; nlinarith
    _ = _ := by ring

/-- The number of families with short rows. -/
lemma card_rowFamilies (hb : 1 ≤ b) {ℓ : ℕ} (hℓ : M + 2 ≤ 2 ^ ℓ) (hQℓ : Q ≤ 2 ^ ℓ) (hm : 1 ≤ m)
    (hmQ : m ≤ 2 * Q * R) : (#(rowFamilies M b K Q R m Q) : ℝ) ≤
      2 ^ (((3 * ℓ * (ℓ * (81 * (K + 1)) * (ℓ * (R + 2 * Q) + 1)) + 32 * ℓ * (b * R) : ℕ) : ℝ) +
        18 * m * (1 + Real.logb 2 (2 * Q * R / m)) ^ 2) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * Q * R := ⟨_, rfl⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmB : (m : ℝ) ≤ B := by rw [hB]; exact_mod_cast hmQ
  have hB0 : 0 < B := hm0.trans_le hmB
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ℓ * (81 * (K + 1)) * (ℓ * (R + 2 * Q) + 1) := ⟨_, rfl⟩
  have hrounds : ∀ k : ℕ, (∀ i < k, 16 * (b : ℝ) ≤ (3 / 4) ^ i * Q) →
      (#(rowFamilies M b K Q R m Q) : ℝ) ≤
        2 ^ ((k * E : ℕ) + ∑ i ∈ range k, cost B (min m (B * (3 / 4) ^ i))) *
          #(rowFamilies M b K Q R m ((3 / 4) ^ k * Q)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih fun i hi => hk i (by omega)
      have h2 := card_round (M := M) (K := K) (Q := Q) (R := R) (m := m) (Λ := ℓ)
        (r := (3 / 4) ^ k * Q) (t := min m (B * (3 / 4) ^ k)) hb (by omega) hℓ (by positivity)
        (by rw [← hB]; exact (min_le_left _ _).trans hmB) (by
          refine min_le_min_left _ ?_
          rw [max_eq_right (hk k (by omega)), hB]
          have : (0 : ℝ) ≤ R * ((3 / 4) ^ k * Q) := by positivity
          linarith)
      rw [← hE, ← hB, ← mul_assoc, show 3 / 4 * (3 / 4 : ℝ) ^ k = (3 / 4) ^ (k + 1) by ring] at h2
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
      rw [← mul_assoc, ← Real.rpow_add (by norm_num), sum_range_succ]
      congr 2
      push_cast; ring
  have hex : ∃ k : ℕ, (3 / 4 : ℝ) ^ k * Q ≤ 16 * b := by
    refine ⟨3 * ℓ, ?_⟩
    have h1 : (3 / 4 : ℝ) ^ (3 * ℓ) * 2 ^ ℓ ≤ 1 := by
      rw [pow_mul, ← mul_pow]; exact pow_le_one₀ (by positivity) (by norm_num)
    have h2 : (3 / 4 : ℝ) ^ (3 * ℓ) * Q ≤ (3 / 4 : ℝ) ^ (3 * ℓ) * 2 ^ ℓ := by
      gcongr; exact_mod_cast hQℓ
    have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  set k := Nat.find hex with hk
  have hkℓ : k ≤ 3 * ℓ := by
    refine Nat.find_le ?_
    have h1 : (3 / 4 : ℝ) ^ (3 * ℓ) * 2 ^ ℓ ≤ 1 := by
      rw [pow_mul, ← mul_pow]; exact pow_le_one₀ (by positivity) (by norm_num)
    have h2 : (3 / 4 : ℝ) ^ (3 * ℓ) * Q ≤ (3 / 4 : ℝ) ^ (3 * ℓ) * 2 ^ ℓ := by
      gcongr; exact_mod_cast hQℓ
    have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have h1 := hrounds k fun i hi => (not_le.1 (Nat.find_min hex hi)).le
  -- the families with very short rows
  have h2 : #(rowFamilies M b K Q R m ((3 / 4) ^ k * Q)) ≤ 2 ^ (32 * ℓ * (b * R)) := by
    have h3 : rowFamilies M b K Q R m ((3 / 4) ^ k * Q) ⊆
        (Icc (0 : ℤ) M ×ˢ Icc (0 : ℤ) M).powerset.filter fun S => #S ≤ 16 * b * R := by
      intro G hG
      obtain ⟨g1, -, g3, -, g5⟩ := mem_rowFamilies.1 hG
      refine mem_filter.2 ⟨mem_powerset.2 g1, ?_⟩
      refine (card_le_mul_card_image (f := Prod.fst) G (16 * b) fun z _ => ?_).trans
        (Nat.mul_le_mul_left _ g3)
      have h4 := g5 z
      rw [max_eq_left (Nat.find_spec hex)] at h4
      refine le_trans (le_of_eq ?_) (by exact_mod_cast h4 : #(colOf G z) ≤ 16 * b)
      refine (card_image_of_injOn fun p hp q hq h => ?_).symm
      exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h
    refine (card_le_card h3).trans ((card_small_subsets _ _).trans ?_)
    have h4 : #(Icc (0 : ℤ) M ×ˢ Icc (0 : ℤ) M) + 1 ≤ 2 ^ (2 * ℓ) := by
      rw [card_product, Int.card_Icc, two_mul, pow_add]
      have : ((M : ℤ) + 1 - 0).toNat = M + 1 := by omega
      rw [this]
      nlinarith
    calc _ ≤ (2 ^ (2 * ℓ)) ^ (16 * b * R) := Nat.pow_le_pow_left h4 _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  refine h1.trans ?_
  calc _ ≤ 2 ^ (((k * E : ℕ) : ℝ) + ∑ i ∈ range k, cost B (min m (B * (3 / 4) ^ i))) *
        (2 : ℝ) ^ ((32 * ℓ * (b * R) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        gcongr
        exact_mod_cast h2
    _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num), ← hE, ← hB]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h3 := sum_cost_le hm0 hmB k
        have h4 : ((k * E : ℕ) : ℝ) ≤ ((3 * ℓ * E : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_right _ hkℓ
        push_cast at h4 ⊢
        linarith

end Erdos84CycleSets

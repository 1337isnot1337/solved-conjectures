import Conjectures.Erdos866PairwiseSums.Seven

/-!
# Sections 3 and 4: the parity dichotomy (2), compression and the unconditional bound

`seven_dichotomy` : there is an absolute `C` such that every `A ⊆ [1,2N]` (`N ≥ 1`) avoiding
seven summands satisfies
`|A| ≤ N + max(C √N log(2N), F_5(⌈N/2⌉) + C log(2N))`, under either convention.
-/

namespace Erdos866PairwiseSums

open Finset

/-- The power-saving step `r³ - 3r² ≪ √(r m) r^{2-2^{-6}}` gives `r ≤ η m + O_η(1)`. -/
lemma tri_final (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) : ∃ R : ℝ, 0 ≤ R ∧ ∀ r mK : ℝ, 0 ≤ r →
    0 ≤ mK → r ^ 3 - 3 * r ^ 2 ≤ C * r * √(r * mK) * r ^ (1 - (1 / 2 : ℝ) ^ 6) →
    r ≤ η * mK + R := by
  set K' : ℝ := 2 * C / √η with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨6 + K' ^ 64, by positivity, ?_⟩
  intro r mK hr hm h
  have hηm : 0 ≤ η * mK := by positivity
  by_cases h1 : r ≤ η * mK
  · have : 0 ≤ K' ^ 64 := by positivity
    linarith
  by_cases h2 : r ≤ 6
  · have : 0 ≤ K' ^ 64 := by positivity
    linarith
  push Not at h1 h2
  set β : ℝ := 1 - (1 / 2 : ℝ) ^ 6 with hβ
  have hr0 : 0 < r := by linarith
  have hsq : √(r * mK) ≤ r / √η := by
    have hmk : mK ≤ r / η := by rw [le_div_iff₀ hη]; linarith
    calc √(r * mK) ≤ √(r * (r / η)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmk hr)
      _ = r / √η := by
        rw [show r * (r / η) = r ^ 2 / η by ring, Real.sqrt_div' _ hη.le, Real.sqrt_sq hr]
  have hrb : 0 < r ^ β := Real.rpow_pos_of_pos hr0 _
  have h3 : r ^ 3 / 2 ≤ r ^ 3 - 3 * r ^ 2 := by nlinarith
  have h4 : r ^ 3 / 2 ≤ C * r * (r / √η) * r ^ β := by
    refine h3.trans (h.trans ?_)
    apply mul_le_mul_of_nonneg_right _ hrb.le
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hsη : 0 < √η := Real.sqrt_pos.2 hη
  have h5 : r ≤ K' * r ^ β := by
    have : r ^ 3 / 2 = (r ^ 2 / 2) * r := by ring
    have h6 : C * r * (r / √η) * r ^ β = (r ^ 2 / 2) * (K' * r ^ β) := by
      rw [hK']; field_simp
    rw [this, h6] at h4
    exact le_of_mul_le_mul_left h4 (by positivity)
  have hsplit : r ^ (1 / 64 : ℝ) * r ^ β = r := by
    rw [← Real.rpow_add hr0, hβ]; norm_num
  have h7 : r ^ (1 / 64 : ℝ) ≤ K' := by
    have h5' : r ^ (1 / 64 : ℝ) * r ^ β ≤ K' * r ^ β := by rw [hsplit]; exact h5
    exact le_of_mul_le_mul_right h5' hrb
  have h8 : r = (r ^ (1 / 64 : ℝ)) ^ (64 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num
  have h9 : r ≤ K' ^ 64 := by
    rw [h8]; exact pow_le_pow_left₀ (Real.rpow_nonneg hr _) h7 64
  linarith

/-- **Compression** (Section 4): `|E_a ∩ E°| ≤ F_5(⌈N/2⌉)`. -/
lemma compress {pos : Bool} {N : ℕ} {A : Finset ℤ} {a : ℤ} (ha : a = 0 ∨ a = 1)
    (hav : Avoids pos 5 (dil (Ecore N 5 A))) :
    ((Ecore N 5 A).filter (fun e => e % 2 = a)).card ≤ F pos 5 ((N + 1) / 2) := by
  classical
  set P := (Ecore N 5 A).filter (fun e => e % 2 = a)
  have hP : ∀ e ∈ P, e ∈ Ecore N 5 A ∧ 1 ≤ e ∧ e ≤ N ∧ e % 2 = a := by
    intro e he
    rw [mem_filter] at he
    have := mem_Eset.1 (Ecore_subset N 5 A he.1)
    exact ⟨he.1, this.1, this.2.1, he.2⟩
  have hinj : Set.InjOn (fun e => (e + a) / 2) P := by
    intro x hx y hy h
    have := hP x hx; have := hP y hy
    simp only at h; omega
  rw [← card_image_of_injOn hinj]
  apply card_le_F
  · intro b hb
    obtain ⟨e, he, rfl⟩ := mem_image.1 hb
    have := hP e he
    have h2 : ((((N + 1) / 2 : ℕ)) : ℤ) = ((N : ℤ) + 1) / 2 := by push_cast; omega
    rw [mem_Icc, h2]; omega
  · rintro X ⟨hXc, hXd, hXs⟩
    apply hav (X.image (fun x => 2 * x - a))
    refine ⟨?_, ?_, ?_⟩
    · rw [card_image_of_injective _ (by intro x y h; simp only at h; omega), hXc]
    · intro z hz hp
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      have := hXd x hx hp; omega
    · intro z hz w hw hzw
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
      have hxy : x ≠ y := by rintro rfl; exact hzw rfl
      obtain ⟨b, hb, hbe⟩ := mem_image.1 (hXs x hx y hy hxy)
      obtain ⟨e, he, rfl⟩ := mem_image.1 hb
      have := hP e he
      exact mem_image.2 ⟨e, this.1, by omega⟩

/-- Per-interval bound for the minority class: `r_K ≤ m_K/192 + R`. -/
lemma perK_bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ (pos : Bool) (N : ℕ) (A Q : Finset ℤ) (a : ℤ)
    (K : ℤ × ℤ), Avoids pos 7 A → K ∈ family N → Q.card = 4 →
    (∀ b ∈ Q, 1 ≤ b ∧ b ≤ N ∧ b % 2 = a) → (∀ b ∈ Q, ∀ b' ∈ Q, b ≠ b' → b + b' ∈ A) →
    ((((Eset N A).filter (fun e => e % 2 ≠ a ∧ K.1 ≤ e ∧ e ≤ K.2)).card : ℝ) ≤
      (1 / 192) * ∑ b ∈ Q, ((Xb N A K b).card : ℝ) + R) := by
  classical
  obtain ⟨C6, hC6, hcnt⟩ := cnt_bound
  obtain ⟨R, hR, hfin⟩ := tri_final (12 * C6) (1 / 192) (by positivity) (by norm_num)
  refine ⟨R, hR, ?_⟩
  intro pos N A Q a K hav hK hQc hQ hQA
  obtain ⟨S, hS⟩ : ∃ S, S = (Eset N A).filter (fun e => e % 2 ≠ a ∧ K.1 ≤ e ∧ e ≤ K.2) :=
    ⟨_, rfl⟩
  rw [← hS]
  obtain ⟨mK, hmK⟩ : ∃ mK : ℝ, mK = ∑ b ∈ Q, ((Xb N A K b).card : ℝ) := ⟨_, rfl⟩
  rw [← hmK]
  have hgood := mem_family_good hK
  have hSprop : ∀ x ∈ S, x ∈ Eset N A ∧ x % 2 ≠ a ∧ K.1 ≤ x ∧ x ≤ K.2 := by
    intro x hx; rw [hS, mem_filter] at hx; exact ⟨hx.1, hx.2⟩
  have hsub := tri_subset K hav hgood.1 hgood.2.1 hQc hQ hQA S hSprop
  have hcf : CubeFree S ∅ 6 := cubeFree_mono (eset_cubeFree hav) (by rw [hS]; exact filter_subset _ _)
  have hmK0 : 0 ≤ mK := by rw [hmK]; exact sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hge := card_tri_ge S
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (S.card : ℝ) := ⟨_, rfl⟩
  rw [← hr] at hge ⊢
  have hr0 : 0 ≤ r := by rw [hr]; exact Nat.cast_nonneg _
  set β : ℝ := 1 - (1 / 2 : ℝ) ^ 6 with hβdef
  have hrβ : 0 ≤ r ^ β := Real.rpow_nonneg hr0 _
  have hterm : ∀ b ∈ Q, ((B1 S (Xb N A K b) ∪ B2 S (Xb N A K b) ∪ B3 S (Xb N A K b)).card : ℝ) ≤
      3 * (C6 * r * √(r * mK) * r ^ β) := by
    intro b hb
    have h1 := card_union_le (B1 S (Xb N A K b) ∪ B2 S (Xb N A K b)) (B3 S (Xb N A K b))
    have h2 := card_union_le (B1 S (Xb N A K b)) (B2 S (Xb N A K b))
    have h3 := card_B2_le S (Xb N A K b)
    have h4 := card_B3_le S (Xb N A K b)
    have h5 : ((B1 S (Xb N A K b) ∪ B2 S (Xb N A K b) ∪ B3 S (Xb N A K b)).card : ℝ) ≤
        3 * (B1 S (Xb N A K b)).card := by
      have : (B1 S (Xb N A K b) ∪ B2 S (Xb N A K b) ∪ B3 S (Xb N A K b)).card ≤
          3 * (B1 S (Xb N A K b)).card := by omega
      exact_mod_cast this
    have h6 := hcnt S (Xb N A K b) hcf
    rw [← hr] at h6
    have h7 : ((Xb N A K b).card : ℝ) ≤ mK := by
      rw [hmK]
      exact single_le_sum (f := fun b => ((Xb N A K b).card : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hb
    have h8 : C6 * r * √(r * (Xb N A K b).card) * r ^ β ≤ C6 * r * √(r * mK) * r ^ β := by
      apply mul_le_mul_of_nonneg_right _ hrβ
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC6 hr0)
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h7 hr0)
    linarith
  have htri : ((tri S).card : ℝ) ≤ 12 * C6 * r * √(r * mK) * r ^ β := by
    have h1 := card_le_card hsub
    have h2 := card_biUnion_le (s := Q)
      (t := fun b => B1 S (Xb N A K b) ∪ B2 S (Xb N A K b) ∪ B3 S (Xb N A K b))
    have h3 : ((tri S).card : ℝ) ≤ ∑ b ∈ Q,
        ((B1 S (Xb N A K b) ∪ B2 S (Xb N A K b) ∪ B3 S (Xb N A K b)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    refine h3.trans ((sum_le_sum hterm).trans (le_of_eq ?_))
    rw [sum_const, hQc, nsmul_eq_mul]; push_cast; ring
  have := hfin r mK hr0 hmK0 (hge.trans htri)
  linarith

/-- The minority class is sparse once a quartet exists in the majority class. -/
lemma ocl_bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ (pos : Bool) (N : ℕ) (A Q : Finset ℤ) (a : ℤ),
    Avoids pos 7 A → Q.card = 4 →
    (∀ b ∈ Q, 1 ≤ b ∧ b ≤ N ∧ b % 2 = a) → (∀ b ∈ Q, ∀ b' ∈ Q, b ≠ b' → b + b' ∈ A) →
    ((((Eset N A).filter (fun e => e % 2 ≠ a)).card : ℝ) ≤
      ((Mset N A).card : ℝ) / 2 + (family N).card * R) := by
  classical
  obtain ⟨R, hR, hb⟩ := perK_bound
  refine ⟨R, hR, ?_⟩
  intro pos N A Q a hav hQc hQ hQA
  set 𝒦 := family N
  set SK := fun K : ℤ × ℤ => (Eset N A).filter (fun e => e % 2 ≠ a ∧ K.1 ≤ e ∧ e ≤ K.2)
  have hcov : (Eset N A).filter (fun e => e % 2 ≠ a) ⊆ 𝒦.biUnion SK := by
    intro e he
    rw [mem_filter] at he
    have := mem_Eset.1 he.1
    obtain ⟨K, hK, h1, h2⟩ := family_cover N this.1 this.2.1
    rw [mem_biUnion]
    exact ⟨K, hK, mem_filter.2 ⟨he.1, he.2, h1, h2⟩⟩
  have h1 : ((((Eset N A).filter (fun e => e % 2 ≠ a)).card : ℝ)) ≤ ∑ K ∈ 𝒦, ((SK K).card : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans card_biUnion_le
  have h2 : ∑ K ∈ 𝒦, ((SK K).card : ℝ) ≤
      ∑ K ∈ 𝒦, ((1 / 192) * ∑ b ∈ Q, ((Xb N A K b).card : ℝ) + R) :=
    sum_le_sum (fun K hK => hb pos N A Q a K hav hK hQc hQ hQA)
  -- overlap count
  have h3 : ∀ b : ℤ, ∑ K ∈ 𝒦, ((Xb N A K b).card : ℝ) ≤ 24 * (Mset N A).card := by
    intro b
    have hX : ∀ K, (Xb N A K b).card ≤ ((Mset N A).filter (fun z => InStar K (z - b))).card :=
      fun K => card_image_le
    have : ∑ K ∈ 𝒦, ((Mset N A).filter (fun z => InStar K (z - b))).card ≤
        24 * (Mset N A).card := by
      simp_rw [card_filter]
      rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro z _
      rw [← card_filter]
      exact family_overlap N (z - b)
    have h' : ∑ K ∈ 𝒦, (Xb N A K b).card ≤ 24 * (Mset N A).card :=
      (sum_le_sum (fun K _ => hX K)).trans this
    exact_mod_cast h'
  have h4 : ∑ K ∈ 𝒦, ∑ b ∈ Q, ((Xb N A K b).card : ℝ) ≤ 96 * (Mset N A).card := by
    rw [sum_comm]
    calc ∑ b ∈ Q, ∑ K ∈ 𝒦, ((Xb N A K b).card : ℝ) ≤ ∑ b ∈ Q, 24 * ((Mset N A).card : ℝ) :=
          sum_le_sum (fun b _ => h3 b)
      _ = 96 * (Mset N A).card := by rw [sum_const, hQc, nsmul_eq_mul]; push_cast; ring
  have h5 : ∑ K ∈ 𝒦, ((1 / 192) * ∑ b ∈ Q, ((Xb N A K b).card : ℝ) + R) =
      (1 / 192) * ∑ K ∈ 𝒦, ∑ b ∈ Q, ((Xb N A K b).card : ℝ) + 𝒦.card * R := by
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith

/-- Without a quartet, every interval holds at most `2√N + 1` elements of the class. -/
lemma cls_small {N : ℕ} {A : Finset ℤ} {a : ℤ} (hN : 1 ≤ N)
    (h : ∀ J ∈ family N, ¬ (4 * (2 * (J.2 - J.1) + 1) <
      ((((Eset N A).filter (fun e => e % 2 = a ∧ J.1 ≤ e ∧ e ≤ J.2)).card : ℤ) *
        ((((Eset N A).filter (fun e => e % 2 = a ∧ J.1 ≤ e ∧ e ≤ J.2)).card : ℤ) - 1)))) :
    ((((Eset N A).filter (fun e => e % 2 = a)).card : ℝ) ≤
      (family N).card * (2 * √(N : ℝ) + 1)) := by
  classical
  set 𝒦 := family N
  set RJ := fun J : ℤ × ℤ => (Eset N A).filter (fun e => e % 2 = a ∧ J.1 ≤ e ∧ e ≤ J.2)
  have hcov : (Eset N A).filter (fun e => e % 2 = a) ⊆ 𝒦.biUnion RJ := by
    intro e he
    rw [mem_filter] at he
    have := mem_Eset.1 he.1
    obtain ⟨K, hK, h1, h2⟩ := family_cover N this.1 this.2.1
    rw [mem_biUnion]
    exact ⟨K, hK, mem_filter.2 ⟨he.1, he.2, h1, h2⟩⟩
  have hJ : ∀ J ∈ 𝒦, ((RJ J).card : ℝ) ≤ 2 * √(N : ℝ) + 1 := by
    intro J hJ
    have hg := mem_family_good hJ
    have hn := h J hJ
    push Not at hn
    set r := (RJ J).card
    have hr : (r : ℤ) * (r - 1) ≤ 4 * N := by
      have : 4 * (2 * (J.2 - J.1) + 1) ≤ 4 * (N : ℤ) := by omega
      exact hn.trans this
    by_cases hr1 : r ≤ 1
    · have : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
      have : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
      linarith
    · have hsq : ((r : ℝ) - 1) ^ 2 ≤ 4 * N := by
        have h' : ((r : ℤ) - 1) ^ 2 ≤ 4 * N := by nlinarith
        exact_mod_cast h'
      have : (r : ℝ) - 1 ≤ 2 * √(N : ℝ) := by
        have h2 : √(4 * (N : ℝ)) = 2 * √(N : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        rw [← h2]
        apply Real.le_sqrt_of_sq_le hsq
      linarith
  calc ((((Eset N A).filter (fun e => e % 2 = a)).card : ℝ))
      ≤ ∑ J ∈ 𝒦, ((RJ J).card : ℝ) := by exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    _ ≤ ∑ J ∈ 𝒦, (2 * √(N : ℝ) + 1) := sum_le_sum hJ
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma card_family_log {N : ℕ} (hN : 1 ≤ N) :
    ((family N).card : ℝ) ≤ 12 / Real.log 2 * Real.log (2 * N) := by
  have hk := card_family N
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    exact_mod_cast this
  have hlog2N : Real.log (2 * N) = Real.log 2 + Real.log N := by
    rw [Real.log_mul (by norm_num) (by positivity)]
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN'
  have : ((family N).card : ℝ) ≤ 4 * ((Nat.log 2 N : ℝ) + 2) := by exact_mod_cast hk
  rw [hlog2N, div_mul_eq_mul_div, le_div_iff₀ hl2]
  nlinarith

/-- **The unconditional form of the seven-summand reduction.**  There is an absolute constant
`C` such that for every `N ≥ 1` and every `A ⊆ [1,2N]` containing the pairwise sums of no seven
distinct members of `D` (either convention),
`|A| ≤ N + max(C √N log(2N), F_5(⌈N/2⌉) + C log(2N))`. -/
theorem seven_dichotomy : ∃ C : ℝ, 0 ≤ C ∧ ∀ (pos : Bool) (N : ℕ) (A : Finset ℤ), 1 ≤ N →
    A ⊆ Icc 1 (2 * N) → Avoids pos 7 A →
    (A.card : ℝ) ≤ N + max (C * √(N : ℝ) * Real.log (2 * N))
      (F pos 5 ((N + 1) / 2) + C * Real.log (2 * N)) := by
  obtain ⟨R, hR, hocl⟩ := ocl_bound
  obtain ⟨C1, hC1, hsd⟩ := card_Eset_sdiff_core 5
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 - (1 / 2 : ℝ) ^ 5 := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; norm_num
  have hα1 : α < 1 := by rw [hα]; norm_num
  obtain ⟨C2, hC2⟩ := sublinear_absorb hα0 hα1 (by positivity : 0 ≤ 2 * C1)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨cl, hcldef⟩ : ∃ cl : ℝ, cl = 12 / Real.log 2 := ⟨_, rfl⟩
  have hcl : 0 ≤ cl := by rw [hcldef]; positivity
  have hC2' : 0 ≤ C2 + 1 := by
    have := hC2 0 le_rfl
    rw [Real.zero_rpow (by rw [hα]; norm_num)] at this
    linarith
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (C2 + 1) / Real.log 2 + R * cl + 6 * cl := ⟨_, rfl⟩
  refine ⟨C, by rw [hCdef]; positivity, ?_⟩
  intro pos N A hN hA hav
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log 2 ≤ Real.log (2 * N) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog0 : 0 ≤ Real.log (2 * N) := by linarith
  have hk := card_family_log hN
  rw [← hcldef] at hk
  have hsqrt : 1 ≤ √(N : ℝ) := by rw [Real.one_le_sqrt]; exact hN'
  have hcard := card_A_add_m hA
  have hcardR : (A.card : ℝ) + (Mset N A).card = N + (Eset N A).card := by exact_mod_cast hcard
  have hm0 : (0 : ℝ) ≤ ((Mset N A).card : ℝ) := by positivity
  -- splitting `E` by parity
  have hsplitE : ∀ a : ℤ, ((Eset N A).card : ℝ) = ((Eset N A).filter (fun e => e % 2 = a)).card +
      ((Eset N A).filter (fun e => e % 2 ≠ a)).card := by
    intro a
    have := card_filter_add_card_filter_not (s := Eset N A) (fun e => e % 2 = a)
    exact_mod_cast this.symm
  by_cases hq : ∃ a : ℤ, (a = 0 ∨ a = 1) ∧ ∃ J ∈ family N, 4 * (2 * (J.2 - J.1) + 1) <
      ((((Eset N A).filter (fun e => e % 2 = a ∧ J.1 ≤ e ∧ e ≤ J.2)).card : ℤ) *
        ((((Eset N A).filter (fun e => e % 2 = a ∧ J.1 ≤ e ∧ e ≤ J.2)).card : ℤ) - 1))
  · obtain ⟨a, ha, J, hJ, hbig⟩ := hq
    have hg := mem_family_good hJ
    obtain ⟨Q, hQc, hQ, hQA⟩ := exists_quartet
      ((Eset N A).filter (fun e => e % 2 = a ∧ J.1 ≤ e ∧ e ≤ J.2))
      (by intro x hx; rw [mem_filter] at hx; exact ⟨hx.1, hx.2⟩) hg.2.2 hg.1 hg.2.1 hbig
    have h1 := hocl pos N A Q a hav hQc hQ hQA
    -- the majority class
    have hcore : ((Ecore N 5 A).filter (fun e => e % 2 = a)).card ≤ F pos 5 ((N + 1) / 2) :=
      compress ha (ecore_avoids (by norm_num) hav)
    have hmaj : ((Eset N A).filter (fun e => e % 2 = a)) ⊆
        ((Ecore N 5 A).filter (fun e => e % 2 = a)) ∪ (Eset N A \ Ecore N 5 A) := by
      intro e he
      rw [mem_filter] at he
      by_cases hc : e ∈ Ecore N 5 A
      · exact mem_union_left _ (mem_filter.2 ⟨hc, he.2⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨he.1, hc⟩)
    have h2 : ((((Eset N A).filter (fun e => e % 2 = a)).card : ℝ)) ≤
        F pos 5 ((N + 1) / 2) + C1 * (((Mset N A).card : ℝ) + 1) ^ α := by
      have := (card_le_card hmaj).trans (card_union_le _ _)
      have h' : ((((Eset N A).filter (fun e => e % 2 = a)).card : ℝ)) ≤
          ((Ecore N 5 A).filter (fun e => e % 2 = a)).card + (Eset N A \ Ecore N 5 A).card := by
        exact_mod_cast this
      have h'' : (((Ecore N 5 A).filter (fun e => e % 2 = a)).card : ℝ) ≤ F pos 5 ((N + 1) / 2) := by
        exact_mod_cast hcore
      have h4 : ((Eset N A \ Ecore N 5 A).card : ℝ) ≤ C1 * (((Mset N A).card : ℝ) + 1) ^ α :=
        by have := hsd pos N A hav; rw [← hα] at this; exact this
      exact h'.trans (add_le_add h'' h4)
    have h3 := hC2 (((Mset N A).card : ℝ) + 1) (by positivity)
    have hkR : ((family N).card : ℝ) * R ≤ R * cl * Real.log (2 * N) := by
      calc ((family N).card : ℝ) * R ≤ (cl * Real.log (2 * N)) * R :=
            mul_le_mul_of_nonneg_right hk hR
        _ = R * cl * Real.log (2 * N) := by ring
    have hc2 : C2 + 1 ≤ (C2 + 1) / Real.log 2 * Real.log (2 * N) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlog hC2'
    have hsE := hsplitE a
    have hfin : (A.card : ℝ) ≤ N + (F pos 5 ((N + 1) / 2) + C * Real.log (2 * N)) := by
      have : 0 ≤ 6 * cl * Real.log (2 * N) := by positivity
      have hCexp : C * Real.log (2 * N) = (C2 + 1) / Real.log 2 * Real.log (2 * N) +
          R * cl * Real.log (2 * N) + 6 * cl * Real.log (2 * N) := by rw [hCdef]; ring
      linarith
    exact hfin.trans (add_le_add_right (le_max_right _ _) _)
  · push Not at hq
    have hsmall : ∀ a : ℤ, (a = 0 ∨ a = 1) →
        ((((Eset N A).filter (fun e => e % 2 = a)).card : ℝ) ≤
          (family N).card * (2 * √(N : ℝ) + 1)) := by
      intro a ha
      apply cls_small hN
      intro J hJ hlt
      exact absurd (hq a ha J hJ) (not_le.2 hlt)
    have h0 := hsmall 0 (Or.inl rfl)
    have h1 := hsmall 1 (Or.inr rfl)
    have hE := hsplitE 0
    have hfilt : (Eset N A).filter (fun e => e % 2 ≠ 0) = (Eset N A).filter (fun e => e % 2 = 1) := by
      apply filter_congr; intro x _; omega
    rw [hfilt] at hE
    have hk' : ((family N).card : ℝ) * (2 * √(N : ℝ) + 1) ≤ 3 * cl * √(N : ℝ) * Real.log (2 * N) := by
      have : 2 * √(N : ℝ) + 1 ≤ 3 * √(N : ℝ) := by linarith
      calc ((family N).card : ℝ) * (2 * √(N : ℝ) + 1) ≤ (cl * Real.log (2 * N)) * (3 * √(N : ℝ)) :=
            mul_le_mul hk this (by positivity) (by positivity)
        _ = 3 * cl * √(N : ℝ) * Real.log (2 * N) := by ring
    have hfin : (A.card : ℝ) ≤ N + C * √(N : ℝ) * Real.log (2 * N) := by
      have hC6 : 6 * cl ≤ C := by
        have : 0 ≤ (C2 + 1) / Real.log 2 + R * cl := by positivity
        rw [hCdef]; linarith
      have : 6 * cl * √(N : ℝ) * Real.log (2 * N) ≤ C * √(N : ℝ) * Real.log (2 * N) := by
        apply mul_le_mul_of_nonneg_right _ hlog0
        exact mul_le_mul_of_nonneg_right hC6 (by positivity)
      linarith
    exact hfin.trans (add_le_add_right (le_max_left _ _) _)

end Erdos866PairwiseSums

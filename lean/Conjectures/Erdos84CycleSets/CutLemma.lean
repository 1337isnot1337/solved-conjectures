import Conjectures.Erdos84CycleSets.CutCount
import Conjectures.Erdos84CycleSets.Scales

/-!
# The cut lemma

The cut lemma of `CUT.md`.
-/

set_option linter.style.header false

open Finset Filter

namespace Erdos84CycleSets

/-- A set of links `(a, b)` of length `s` on the rim `c 1, …, c h`, as in `CUT.md`, Section 1. For
`s = 1` a link is a chord, and the edge between `c 1` and `c h` is excluded. For `s = 2` the link
`(a, b)` is the path `c a, w a, c b`, where `w a` is not on the rim and different left endpoints use
different outside vertices. -/
structure LinkFamily {V : Type*} (c : ℕ → V) (h s : ℕ) (w : ℕ → V) (F : Finset (ℕ × ℕ)) : Prop where
  left : ∀ p ∈ F, 1 ≤ p.1
  gap : ∀ p ∈ F, p.1 + s < p.2
  right : ∀ p ∈ F, p.2 ≤ h
  proper : s = 1 → ∀ p ∈ F, p ≠ (1, h)
  off : s = 2 → ∀ p ∈ F, ∀ i, 1 ≤ i → i ≤ h → w p.1 ≠ c i
  disj : s = 2 → ∀ p ∈ F, ∀ q ∈ F, p.1 ≠ q.1 → w p.1 ≠ w q.1

/-- The set of cycle lengths of the union of the rim and the links in `X`. -/
abbrev forced {V : Type*} (c : ℕ → V) (h s : ℕ) (w : ℕ → V) (X : Finset (ℕ × ℕ)) : Set ℕ :=
  cycLens c h s (fun p => w p.1) X

section

variable {V : Type*} {c : ℕ → V} {h s : ℕ} {w : ℕ → V} {F X : Finset (ℕ × ℕ)}

lemma LinkFamily.subset (hF : LinkFamily c h s w F) (hX : X ⊆ F) : LinkFamily c h s w X where
  left p hp := hF.left p (hX hp)
  gap p hp := hF.gap p (hX hp)
  right p hp := hF.right p (hX hp)
  proper hs p hp := hF.proper hs p (hX hp)
  off hs p hp := hF.off hs p (hX hp)
  disj hs p hp q hq := hF.disj hs p (hX hp) q (hX hq)

/-- A set of links lives in the graph that it generates. -/
lemma LinkFamily.links (hF : LinkFamily c h s w F) (hh : 3 ≤ h) (hc : Set.InjOn c (Set.Icc 1 h))
    (hs : s = 1 ∨ s = 2) :
    Links (linkGraph c h s (fun p => w p.1) F) c h s (fun p => w p.1) F := by
  have hne : ∀ i j, 1 ≤ i → i < j → j ≤ h → c i ≠ c j := fun i j h1 h2 h3 h4 => by
    have := hc (show i ∈ Set.Icc 1 h from ⟨h1, by omega⟩) (show j ∈ Set.Icc 1 h from ⟨by omega, h3⟩) h4
    omega
  refine ⟨⟨hh, hc, fun i h1 h2 => ?_, ?_⟩, hs, hF.left, hF.gap, hF.right, fun p hp => ?_, fun h1 p hp => ?_,
    fun h1 p hp => ?_, hF.off, fun h1 p hp q hq h2 _ => hF.disj h1 p hp q hq h2⟩
  · exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne i (i + 1) h1 (by omega) (by omega),
      .inl (.inl ⟨i, h1, h2, rfl, rfl⟩)⟩
  · exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨(hne 1 h le_rfl (by omega) le_rfl).symm,
      .inl (.inr (.inl ⟨rfl, rfl⟩))⟩
  · have h1 := hF.left p hp
    have h2 := hF.right p hp
    rcases hs with rfl | rfl
    · have h3 := hF.proper rfl p hp
      by_contra h4
      exact h3 (Prod.ext (by simp only; omega) (by simp only; omega))
    · omega
  · subst h1
    have h1 := hF.left p hp
    have h2 := hF.right p hp
    have h3 := hF.gap p hp
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne _ _ h1 (by omega) h2,
      .inl (.inr (.inr ⟨_, Set.mem_image_of_mem _ (mem_coe.2 hp), by
        simp [toShort, ShortPath.Step]⟩))⟩
  · subst h1
    have h1 := hF.left p hp
    have h2 := hF.right p hp
    have h3 := hF.gap p hp
    refine ⟨(SimpleGraph.fromRel_adj _ _ _).2 ⟨(hF.off rfl p hp p.1 h1 (by omega)).symm,
      .inl (.inr (.inr ⟨_, Set.mem_image_of_mem _ (mem_coe.2 hp), by
        simp [toShort, ShortPath.Step]⟩))⟩,
      (SimpleGraph.fromRel_adj _ _ _).2 ⟨hF.off rfl p hp p.2 (by omega) h2,
      .inl (.inr (.inr ⟨_, Set.mem_image_of_mem _ (mem_coe.2 hp), by
        simp [toShort, ShortPath.Step]⟩))⟩⟩

end

/-- The counting bound at one cut in terms of its parameters. -/
private lemma card_families {n q L m ℓ h s j : ℕ} {c : ℕ → Fin n} {w : ℕ → Fin n} (hh : 3 ≤ h)
    (hc : Set.InjOn c (Set.Icc 1 h)) (hs : s = 1 ∨ s = 2) (hL : 1 ≤ L) (hq : 2000 * L ^ 4 ≤ q)
    (hm : 1 ≤ m) (hℓ : 2 * n + 2 ≤ 2 ^ ℓ) (hqℓ : 40 * q ≤ 2 ^ ℓ) (𝒮 : Finset (Finset (ℕ × ℕ)))
    (h𝒮 : ∀ F ∈ 𝒮, LinkFamily c h s w F ∧ #F = m ∧ (∀ p ∈ F, p.1 ≤ j ∧ j < p.2) ∧
      ∀ X ⊆ F, #X * L ^ 2 ≤ q → (forced c h s w X).ncard < q) (hne : 𝒮.Nonempty) :
    m ≤ 2560 * q ^ 2 ∧ ∃ b, b ≤ Nat.sqrt q + 1 ∧ 4 * q / b ≤ 4 * (Nat.sqrt q + 1) ∧
      (#𝒮 : ℝ) ≤ (2 ^ (((3 * ℓ * (ℓ * (81 * (4 * q / b + 1 + 1)) * (ℓ * (32 * q + 2 * (40 * q)) + 1)) +
        32 * ℓ * (b * (32 * q)) : ℕ) : ℝ) +
          18 * m * (1 + Real.logb 2 (2560 * (q : ℝ) ^ 2 / m)) ^ 2)) ^ 2 := by
  classical
  obtain ⟨b, hb, hbv, hbq, hbd, hbL⟩ := exists_base hL hq
  have hfew : ∀ F ∈ 𝒮, ∀ X ⊆ F, #X * L ^ 2 ≤ q → ∀ T : Finset ℕ,
      (T : Set ℕ) ⊆ cycLens c h s (fun p => w p.1) X → #T < q := fun F hF X hX hXc T hT => by
    have h1 := Set.ncard_le_ncard hT (cycleLengths_finite _)
    rw [Set.ncard_coe_finset] at h1
    exact h1.trans_lt ((h𝒮 F hF).2.2.2 X hX hXc)
  have hlk : ∀ F ∈ 𝒮, Links _ c h s (fun p => w p.1) F := fun F hF => (h𝒮 F hF).1.links hh hc hs
  have hmq : m ≤ 2560 * q ^ 2 := by
    obtain ⟨F, hF⟩ := hne
    rw [← (h𝒮 F hF).2.1]
    exact (hlk F hF).card_cut (h𝒮 F hF).2.2.1 hL hq (hfew F hF)
  refine ⟨hmq, b, hbv, hbd, ?_⟩
  set 𝒬 := rowFamilies (2 * n) b (4 * q / b + 1) (40 * q) (32 * q) m ((40 * q : ℕ) : ℝ) with h𝒬
  have hinj : ∀ G : Finset (ℤ × ℤ), ∀ z, #(colOf G z) ≤ #G := fun G z =>
    card_image_le.trans (card_filter_le _ _)
  have hcov : 𝒮.image (fun F => F.image coord) ⊆
      (𝒬 ×ˢ 𝒬).image fun x => x.1 ∪ x.2.image Prod.swap := by
    intro G hG
    obtain ⟨F, hF, rfl⟩ := mem_image.1 hG
    obtain ⟨Fx, Fy, h1, h2, h3, h4, h5, h6, h7⟩ :=
      ((hlk F hF).certSystem (h𝒮 F hF).2.2.1 (hfew F hF)).shortRows hb hbL hL
    have hbox : ∀ p ∈ F.image coord, (0 ≤ p.1 ∧ p.1 ≤ (2 * n : ℕ)) ∧ 0 ≤ p.2 ∧ p.2 ≤ (2 * n : ℕ) := by
      intro p hp
      obtain ⟨p, hpF, rfl⟩ := mem_image.1 hp
      replace hp := hpF
      have g1 := (h𝒮 F hF).1.left p hp
      have g2 := (h𝒮 F hF).1.right p hp
      have g3 := (h𝒮 F hF).1.gap p hp
      have g4 := (hlk F hF).rim.le_card
      simp only [coord]; push_cast
      omega
    have hcF : #(F.image coord) = m := by
      rw [card_image_of_injective _ coord_injective, (h𝒮 F hF).2.1]
    have hsw : Function.Injective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_injective
    refine mem_image.2 ⟨(Fx, Fy), mem_product.2 ⟨mem_rowFamilies.2 ⟨fun p hp => ?_, h6, h4, ?_,
      fun z => le_max_of_le_right ?_⟩, mem_rowFamilies.2 ⟨fun p hp => ?_, h7, h5, ?_,
      fun z => le_max_of_le_right ?_⟩⟩, subset_antisymm (union_subset h1 h2) h3⟩
    · have := hbox p (h1 hp)
      rw [mem_product, mem_Icc, mem_Icc]; exact this
    · rw [← hcF]; exact card_le_card h1
    · exact_mod_cast h6.card_row hb (by omega) z
    · have := hbox p.swap (h2 (mem_image_of_mem _ hp))
      rw [mem_product, mem_Icc, mem_Icc]; exact ⟨this.2, this.1⟩
    · rw [← hcF, ← card_image_of_injective Fy hsw]; exact card_le_card h2
    · exact_mod_cast h7.card_row hb (by omega) z
  have h1 := card_le_card hcov
  rw [card_image_of_injective _ (image_injective coord_injective)] at h1
  have h2 : (#𝒮 : ℝ) ≤ (#𝒬 : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast h1.trans (card_image_le.trans (card_product _ _).le)
  refine h2.trans ?_
  gcongr
  have h3 := card_rowFamilies (M := 2 * n) (b := b) (K := 4 * q / b + 1) (Q := 40 * q)
    (R := 32 * q) (m := m) (by omega) hℓ hqℓ hm (by nlinarith)
  have h4 : (2 * ((40 * q : ℕ) : ℝ) * ((32 * q : ℕ) : ℝ) / m) = 2560 * (q : ℝ) ^ 2 / m := by
    push_cast; ring
  rwa [h4] at h3

/-- The cost of the lists is negligible. -/
private lemma lists_cheap {q L b k : ℕ} {y m : ℝ} (hy : y = √(q : ℝ)) (hL' : (7 : ℝ) ≤ L)
    (hyL : 10 ^ 8 * (L : ℝ) ^ 11 ≤ y) (hq0 : 0 < q) (hm : (q : ℝ) ^ 2 / (L : ℝ) ^ 8 ≤ m)
    (hb1 : b ≤ Nat.sqrt q + 1) (hb2 : k ≤ 4 * (Nat.sqrt q + 1)) :
    ((3 * (L + 6) * ((L + 6) * (81 * (k + 1 + 1)) *
      ((L + 6) * (32 * q + 2 * (40 * q)) + 1)) + 32 * (L + 6) * (b * (32 * q)) : ℕ) : ℝ) ≤ m := by
  have hy0 : 0 ≤ y := hy ▸ Real.sqrt_nonneg _
  have hy2 : y ^ 2 = q := by rw [hy]; exact Real.sq_sqrt (Nat.cast_nonneg q)
  have hL1 : ∀ k : ℕ, (1 : ℝ) ≤ (L : ℝ) ^ k := fun k => one_le_pow₀ (by linarith)
  have hy1 : 1 ≤ y := by linarith [hL1 11]
  have hv : (Nat.sqrt q : ℝ) ≤ y := by
    rw [hy]; exact Real.nat_sqrt_le_real_sqrt
  have hb1' : (b : ℝ) ≤ 2 * y := by
    have : (b : ℝ) ≤ Nat.sqrt q + 1 := by exact_mod_cast hb1
    linarith
  have hb2' : (k : ℝ) ≤ 8 * y := by
    have : (k : ℝ) ≤ 4 * (Nat.sqrt q + 1) := by exact_mod_cast hb2
    linarith
  push_cast
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hl : (L : ℝ) + 6 ≤ 2 * L := by linarith
  have e1 : 3 * ((L : ℝ) + 6) * (((L : ℝ) + 6) * (81 * (k + 1 + 1)) *
      (((L : ℝ) + 6) * (32 * q + 2 * (40 * q)) + 1)) + 32 * ((L : ℝ) + 6) * (b * (32 * q)) ≤
      3 * (2 * L) * ((2 * L) * (81 * (10 * y)) * ((2 * L) * (113 * q))) +
        32 * (2 * L) * ((2 * y) * (32 * q)) := by
    gcongr ?_ * (?_ * (81 * ?_) * ?_) + _ * ?_ * (?_ * _)
    · linarith
    · linarith
    · nlinarith
  refine e1.trans ?_
  have e2 : 3 * (2 * (L : ℝ)) * ((2 * L) * (81 * (10 * y)) * ((2 * L) * (113 * q))) +
        32 * (2 * L) * ((2 * y) * (32 * q)) ≤ 10 ^ 7 * (L : ℝ) ^ 3 * (y * q) := by
    have h3 : (L : ℝ) ≤ (L : ℝ) ^ 3 := by nlinarith [hL1 2, hL1 1, sq_nonneg (L : ℝ)]
    have h4 : 0 ≤ y * q := by positivity
    have h5 := mul_le_mul_of_nonneg_right h3 h4
    have h6 : 0 ≤ (L : ℝ) ^ 3 * (y * q) := by positivity
    nlinarith
  refine e2.trans (le_trans ?_ hm)
  rw [le_div_iff₀ (by positivity), ← hy2]
  calc 10 ^ 7 * (L : ℝ) ^ 3 * (y * y ^ 2) * (L : ℝ) ^ 8 = 10 ^ 7 * (L : ℝ) ^ 11 * y ^ 3 := by ring
    _ ≤ y * y ^ 3 := by
        gcongr
        linarith [hL1 11]
    _ = _ := by ring

/-- **The cut lemma** (`CUT.md`). There is an absolute constant `C` such that the following holds
for all sufficiently large `n` and all integers `q` with `n ^ 0.49 ≤ q ≤ n`, where `L = ⌈log₂ n⌉`.
Fix a rim of length `h ≤ n`, the length `s` of the links, the outside vertices and a cut `j`. Let
`m ≥ q² / L⁸`, and let `𝒮` be a collection of sets of `m` links across the cut such that no subfamily
of at most `q / L²` links forces `q` distinct cycle lengths. Then
`log₂ |𝒮| ≤ C m (1 + log₂⁺ (q² / m))²`. -/
theorem cut_lemma : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q m : ℕ, (n : ℝ) ^ (0.49 : ℝ) ≤ q →
    q ≤ n → (q : ℝ) ^ 2 / (Nat.clog 2 n : ℝ) ^ 8 ≤ m →
    ∀ (c : ℕ → Fin n) (h s j : ℕ) (w : ℕ → Fin n), 3 ≤ h → Set.InjOn c (Set.Icc 1 h) →
      (s = 1 ∨ s = 2) → ∀ 𝒮 : Finset (Finset (ℕ × ℕ)),
        (∀ F ∈ 𝒮, LinkFamily c h s w F ∧ #F = m ∧ (∀ p ∈ F, p.1 ≤ j ∧ j < p.2) ∧
          ∀ X ⊆ F, #X * Nat.clog 2 n ^ 2 ≤ q → (forced c h s w X).ncard < q) →
        Real.logb 2 #𝒮 ≤ C * m * (1 + max 0 (Real.logb 2 ((q : ℝ) ^ 2 / m))) ^ 2 := by
  refine ⟨2 * (18 * 169 + 1), by norm_num, ?_⟩
  filter_upwards [tendsto_clog.eventually_ge_atTop 7, eventually_ge_atTop 2,
    eventually_clog_pow_le_rpow (10 ^ 8) 11 (show (0 : ℝ) < 0.245 by norm_num)] with n hL hn hbig
  intro q m hq1 hq2 hm c h s j w hh hc hs 𝒮 h𝒮
  have hrhs : 0 ≤ 2 * (18 * 169 + 1) * (m : ℝ) *
      (1 + max 0 (Real.logb 2 ((q : ℝ) ^ 2 / m))) ^ 2 := by positivity
  rcases 𝒮.eq_empty_or_nonempty with rfl | hne
  · simpa using hrhs
  have hnL : n ≤ 2 ^ Nat.clog 2 n := le_two_pow_clog n
  set L := Nat.clog 2 n with hLdef
  have hL' : (7 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = √(q : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hy ▸ Real.sqrt_nonneg _
  have hy2 : y ^ 2 = q := by rw [hy]; exact Real.sq_sqrt (Nat.cast_nonneg q)
  have hyL : 10 ^ 8 * (L : ℝ) ^ 11 ≤ y := by
    refine hbig.trans ?_
    rw [hy]
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hq1)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hL1 : ∀ k : ℕ, (1 : ℝ) ≤ (L : ℝ) ^ k := fun k => one_le_pow₀ (by linarith)
  have hy1 : 1 ≤ y := by linarith [hL1 11]
  have hqL : 2000 * L ^ 4 ≤ q := by
    have h1 : 2000 * (L : ℝ) ^ 4 ≤ q := by
      have h2 : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 11 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 := hL1 11
      rw [← hy2]; nlinarith
    exact_mod_cast h1
  have hq0 : 0 < q := by have := Nat.one_le_pow 4 L (by omega); omega
  have hm0 : (0 : ℝ) < m := by
    refine lt_of_lt_of_le ?_ hm
    have : (0 : ℝ) < q := by exact_mod_cast hq0
    have := hL1 8
    positivity
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  have h64 : 2 ^ (L + 6) = 64 * 2 ^ L := by rw [pow_add]; ring
  obtain ⟨hmq, b, hb1, hb2, hcount⟩ := card_families (ℓ := L + 6) hh hc hs (by omega) hqL hm1
    (by omega) (by omega) 𝒮 h𝒮 hne
  have hcard : (0 : ℝ) < #𝒮 := by exact_mod_cast card_pos.2 hne
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hcard hcount
  rw [Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)] at h1
  refine h1.trans ?_
  have hover := lists_cheap hy hL' hyL hq0 hm hb1 hb2
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = max 0 (Real.logb 2 ((q : ℝ) ^ 2 / m)) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := hz ▸ le_max_left _ _
  have hz1 : Real.logb 2 (2560 * (q : ℝ) ^ 2 / m) ≤ 12 + z := by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq0
    rw [mul_div_assoc, Real.logb_mul (by norm_num) (by positivity)]
    refine add_le_add ?_ (hz ▸ le_max_right _ _)
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num
  have hz2 : 0 ≤ Real.logb 2 (2560 * (q : ℝ) ^ 2 / m) := by
    refine Real.logb_nonneg (by norm_num) ((one_le_div hm0).2 ?_)
    exact_mod_cast hmq
  rw [← hz]
  have h3 : (1 + Real.logb 2 (2560 * (q : ℝ) ^ 2 / m)) ^ 2 ≤ 169 * (1 + z) ^ 2 := by
    calc _ ≤ (13 * (1 + z)) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have h4 : (m : ℝ) ≤ m * (1 + z) ^ 2 := le_mul_of_one_le_right hm0.le (by nlinarith)
  have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 18 * m by positivity)
  push_cast at hover ⊢
  nlinarith

end Erdos84CycleSets

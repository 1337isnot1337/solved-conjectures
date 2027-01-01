import Conjectures.MinimalSpanningForests.Polygon

/-!
# The probability of dangerous blobs

Lemma 11 of the written proof.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

variable {B : Type} [Group B]

/-- At least three exits of `W` belong to `Σ`. -/
def Dang (ω : Om B) (p : ℝ) (W : Finset (Gam B)) : Prop :=
  ∃ s : Finset (Gam B), (s : Set (Gam B)) ⊆ Exits W ∧ s.card = 3 ∧ ∀ x ∈ s, Sig ω p x

/-- The vertex `x` lies in a dangerous blob. -/
def InDang (p : ℝ) (x : Gam B) : Set (Om B) := {ω | ∃ W ∈ an (Gr B) x, UB ω p W ∧ Dang ω p W}

lemma exists_exits (W : Finset (Gam B)) :
    ∃ F : Finset (Gam B), (F : Set (Gam B)) = Exits W ∧ F.card ≤ 4 * W.card ^ 2 := by
  classical
  let f : Gam B × Gam B × Bool × Bool → Gam B := fun q ↦
    ⟨q.1.left, q.2.1.right * uu q.2.2.1 * (sg * cc q.2.2.2)⁻¹⟩
  let T : Finset (Gam B × Gam B × Bool × Bool) := W ×ˢ W ×ˢ Finset.univ
  refine ⟨(T.image f).filter (· ∈ Exits W), ?_, ?_⟩
  · ext x
    rw [Finset.coe_filter, mem_ofPred, and_iff_right_iff_imp]
    rintro ⟨⟨y, hy, hyl⟩, -, d, z, hz, hz'⟩
    obtain ⟨e, he⟩ : ∃ e, x.right * sg * cc d = z.right * uu e := by
      rcases hz' with h | h
      · exact ⟨true, by rw [h]; exact (mul_one _).symm⟩
      · refine ⟨false, ?_⟩
        change _ = z.right * sg
        rw [h, mul_assoc (x.right * sg * cc d), sg_mul_sg, mul_one]
    refine Finset.mem_image.2 ⟨(y, z, e, d), ?_, SemidirectProduct.ext hyl ?_⟩
    · exact Finset.mem_product.2 ⟨hy, Finset.mem_product.2 ⟨hz, Finset.mem_univ _⟩⟩
    · change z.right * uu e * (sg * cc d)⁻¹ = x.right
      rw [← he, mul_assoc x.right, mul_inv_cancel_right]
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (le_of_eq ?_))
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]
    ring

lemma sixpow (n : ℕ) : (4 * n ^ 2) ^ 3 ≤ 2 ^ (12 * n) := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · calc (4 * n ^ 2) ^ 3 = 2 ^ 6 * n ^ 6 := by ring
      _ ≤ 2 ^ (6 * n) * (2 ^ n) ^ 6 := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega))
          (Nat.pow_le_pow_left (by omega) 6)
      _ = 2 ^ (12 * n) := by rw [← pow_mul, ← pow_add]; congr 1; ring

section Fin

variable [Finite B] {p : ℝ}

lemma law_three_sig_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1)
    {W : Finset (Gam B)} (hW : ((Gr B).induce (W : Set (Gam B))).Connected) (s : Finset (Gam B))
    (hs : (s : Set (Gam B)) ⊆ Exits W) (hc : s.card = 3) :
    law (Gr B) ({ω | ∀ x ∈ s, Sig ω p x} ∩ {ω | UB ω p W}) ≤
      th (Nat.card B) p ^ W.card * (11 * aa B p ^ 3) := by
  classical
  have hm : MeasurableSet {ω : Om B | ∀ x ∈ s, Sig ω p x} := by
    have : {ω : Om B | ∀ x ∈ s, Sig ω p x} = ⋂ x ∈ s, {ω | Sig ω p x} := by ext; simp
    rw [this]; exact Finset.measurableSet_biInter _ fun x _ ↦ measurableSet_Sig p x
  have hD : Stable p {ω : Om B | ∀ x ∈ s, Sig ω p x} := fun ω hω hU W hW ω' h1 h2 x hx ↦
    stable_sep univ (fc_brg_ne x) ω (hω x hx) hU W hW ω' h1 h2
  refine (hD.law_UB_le hM (by linarith) h1 (ae_Un hM h0 h1) hm W).trans ?_
  refine mul_le_mul_right (le_trans (measure_mono ?_) (law_three_II_le hM h0 h1 s hc id ?_ ?_)) _
  · exact fun ω hω ↦ mem_iInter₂.2 fun x hx ↦ Sig.mem_II (hω x hx)
  · exact fun i hi j hj h ↦ (exits_Fresh hW (hs hi) (hs hj) h).1
  · exact fun i hi j hj h ↦ (exits_Fresh hW (hs hi) (hs hj) h).2

/-- **Lemma 11.** A vertex lies in a dangerous blob with probability at most `0.001 a³`. -/
theorem law_InDang_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (x : Gam B) :
    law (Gr B) (InDang p x) ≤ ENNReal.ofReal (1 / 1000) * aa B p ^ 3 := by
  classical
  choose F hF hFc using exists_exits (B := B)
  have hsub : InDang p x ⊆ ⋃ W : an (Gr B) x, ⋃ s ∈ (F W).powersetCard 3,
      {ω | ∀ x ∈ s, Sig ω p x} ∩ {ω | UB ω p W} := by
    rintro ω ⟨W, hW, hUB, s, hs, hc, hS⟩
    refine mem_iUnion.2 ⟨⟨W, hW⟩, mem_iUnion₂.2 ⟨s, ?_, hS, hUB⟩⟩
    rw [Finset.mem_powersetCard, ← Finset.coe_subset, hF]; exact ⟨hs, hc⟩
  have hterm : ∀ W : an (Gr B) x, law (Gr B) (⋃ s ∈ (F W).powersetCard 3,
      {ω | ∀ x ∈ s, Sig ω p x} ∩ {ω | UB ω p W}) ≤
        sth (Nat.card B) ^ (W : Finset (Gam B)).card * (11 * aa B p ^ 3) := by
    intro W
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (th (Nat.card B) p ^ (W : Finset (Gam B)).card * (11 * aa B p ^ 3)) fun s hs ↦ ?_).trans ?_)
    · rw [Finset.mem_powersetCard, ← Finset.coe_subset, hF] at hs
      exact law_three_sig_le hM h0 h1 W.2.2 s hs.1 hs.2
    · rw [nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_left ?_ _
      set n := (W : Finset (Gam B)).card
      have hcard : ((F W).powersetCard 3).card ≤ 2 ^ (12 * n) := by
        rw [Finset.card_powersetCard]
        exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (hFc W) 3).trans (sixpow n))
      have h2 : (2 : ℝ≥0∞) ^ 12 * sth (Nat.card B) ≤ 1 := by
        rw [sth, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_one (by positivity)]
        have : (2 : ℝ) ^ 200 ≤ 2 ^ Nat.card B := pow_le_pow_right₀ (by norm_num) hM
        norm_num at this ⊢; linarith
      calc (((F W).powersetCard 3).card : ℝ≥0∞) * th (Nat.card B) p ^ n
          ≤ 2 ^ (12 * n) * (sth (Nat.card B) ^ 2) ^ n := by
            refine mul_le_mul' (by exact_mod_cast hcard) (pow_le_pow_left' (th_le hM h0) n)
        _ = (2 ^ 12 * sth (Nat.card B)) ^ n * sth (Nat.card B) ^ n := by
            rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; ring
        _ ≤ 1 * sth (Nat.card B) ^ n := mul_le_mul_left (pow_le_one' h2 n) _
        _ = _ := one_mul _
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left (tsum_sth_le hM x) _).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  have e1 := epsR_le hM
  rw [eps, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (epsR_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  norm_num at e1 ⊢; linarith

end Fin

end MinimalSpanningForests

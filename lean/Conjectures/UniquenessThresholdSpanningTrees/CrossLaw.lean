import Conjectures.UniquenessThresholdSpanningTrees.NodeLaw
import Conjectures.UniquenessThresholdSpanningTrees.PathSum

/-!
# The probability of passing a face without touching its large cluster

This file contains Lemma 8 of the written proof: if `(1 - p)^3 ≤ 1 / 33`, then the event `Cr` has
probability at most `2 ε^{1/2}`. Here `q8` is the eighth root of `ε`, so the bound is `2 q8 ^ 4`.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)
open MinimalSpanningForests (ltr len)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ} {p : ℝ}

/-! ## Numerical estimates -/

lemma q8_real (R : ℕ) : ∃ q : ℝ, 0 ≤ q ∧ q8 R = ENNReal.ofReal q ∧ q ^ 8 = epsR R := by
  refine ⟨epsR R ^ (1 / 8 : ℝ), Real.rpow_nonneg (epsR_nonneg R) _, rfl, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (epsR_nonneg R)]
  norm_num

lemma q8_small (hM : Big R) {q : ℝ} (hq : q ^ 8 = epsR R) : q ≤ 1 / 10 ^ 12 := by
  refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
  rw [hq]
  exact hM.epsR_le.trans (by norm_num)

/-- The bound `2 ε^{1/2}`. -/
noncomputable def ch (R : ℕ) : ℝ≥0∞ := 2 * q8 R ^ 4

lemma ch_ne_top (R : ℕ) : ch R ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

lemma node_weight_le (hM : Big R) (h1 : p ≤ 1) (h3 : (1 - p) ^ 3 ≤ 1 / 33) :
    3 * q8 R + rr R p (ch R) ≤ ENNReal.ofReal (1 / 32) := by
  obtain ⟨q, h0, hq, hq8⟩ := q8_real R
  have hs := q8_small hM hq8
  have he := hM.epsR_le
  have h2 : q ^ 4 ≤ q := by
    calc q ^ 4 = q * q ^ 3 := by ring
      _ ≤ q * 1 := by gcongr; exact pow_le_one₀ h0 (hs.trans (by norm_num))
      _ = q := mul_one q
  have e3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hp : (0 : ℝ) ≤ 1 - p := by linarith
  have h5 := epsR_nonneg R
  rw [rr, ch, qc, eps, hq, e3, e2, ← ENNReal.ofReal_pow hp, ← ENNReal.ofReal_pow h0,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  norm_num at hs he ⊢
  linarith

lemma eight_pow_le (R : ℕ) : (8 : ℝ) ^ R ≤ (bb R : ℝ) ^ 10 := by
  calc (8 : ℝ) ^ R ≤ ((5 / 4) ^ 10) ^ R := by gcongr; norm_num
    _ = ((5 / 4) ^ R) ^ 10 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := by gcongr; exact bb_growth R

lemma vertex_weight_le (hM : Big R) :
    (bb R : ℝ≥0∞) * (q8 R ^ 6 * 8 ^ R) ≤ ENNReal.ofReal (1 / 1000) := by
  obtain ⟨q, h0, hq, hq8⟩ := q8_real R
  have hb : (1 : ℝ) ≤ bb R := by exact_mod_cast bb_pos R
  have h2 : (bb R : ℝ) ^ 11 * q ^ 6 ≤ 1 / 1000 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    calc ((bb R : ℝ) ^ 11 * q ^ 6) ^ 4 = (q ^ 8) ^ 3 * (bb R : ℝ) ^ 44 := by ring
      _ ≤ (q ^ 8) ^ 3 * (bb R : ℝ) ^ 117 := by gcongr; norm_num
      _ = (epsR R * (bb R : ℝ) ^ 39) ^ 3 := by rw [hq8]; ring
      _ ≤ (1 / 10 ^ 98) ^ 3 := by
          have h5 := epsR_nonneg R
          gcongr; exact hM.small le_rfl
      _ ≤ _ := by norm_num
  have e8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by norm_num
  rw [hq, e8, ← ENNReal.ofReal_natCast (bb R), ← ENNReal.ofReal_pow h0,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ h2)
  calc (bb R : ℝ) * (q ^ 6 * 8 ^ R) ≤ bb R * (q ^ 6 * (bb R : ℝ) ^ 10) := by
        gcongr; exact eight_pow_le R
    _ = _ := by ring

/-! ## The potential -/

/-- The distance in `C` from `c` to the image of `a`. -/
noncomputable def dd (c : C) (a : A) : ℕ := len (c⁻¹ * rho a)

/-- The distance from `c` to a node. -/
noncomputable def dn (c : C) (z : Nod) : ℕ :=
  (Finset.univ : Finset Z3).inf' ⟨1, Finset.mem_univ _⟩ fun u ↦ dd c (rp z * aC (ltr z.1 u))

lemma dd_mul (c : C) (a b : A) : dd c (a * b) ≤ dd c a + len (rho b) := by
  rw [dd, map_mul, ← mul_assoc]; exact len_mul_le _ _

lemma dd_mul_ltr (c : C) (a : A) (t : Bool) (u : Z3) : dd c (a * aC (ltr t u)) ≤ dd c a + 1 := by
  refine (dd_mul c a _).trans (Nat.add_le_add_left ?_ _)
  rw [rho_aC]; exact len_ltr_le _ _

lemma dn_le (c : C) (t : Bool) (a : A) : dn c (nd t a) ≤ dd c a := by
  obtain ⟨v, hv⟩ := rp_nd t a
  refine (Finset.inf'_le _ (Finset.mem_univ v⁻¹)).trans (le_of_eq ?_)
  change dd c (rp (nd t a) * aC (ltr t v⁻¹)) = _
  rw [hv, mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, mul_one]

lemma le_dn (c : C) (z : Nod) (u : Z3) : dd c (rp z * aC (ltr z.1 u)) ≤ dn c z + 1 := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset Z3))
    ⟨1, Finset.mem_univ _⟩ fun u ↦ dd c (rp z * aC (ltr z.1 u))
  have e : rp z * aC (ltr z.1 u) = rp z * aC (ltr z.1 v) * aC (ltr z.1 (v⁻¹ * u)) := by
    rw [mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel_left]
  rw [e, dn, hv]
  exact dd_mul_ltr _ _ _ _

/-- The potential. -/
noncomputable def ph (c : C) : VN → ℝ≥0∞
  | .inl a => 8 ^ dd c a * 8⁻¹ ^ len c
  | .inr z => 2⁻¹ * 8 ^ dn c z * 8⁻¹ ^ len c

open scoped Classical in
/-- The possible next vertices of a chain. -/
noncomputable def Nb (R : ℕ) : VN → Finset VN
  | .inl a => (Ball R).image (fun s ↦ .inl (a * s)) ∪
      (Finset.univ : Finset Bool).image fun t ↦ .inr (nd t a)
  | .inr z => (Finset.univ : Finset Z3).image (fun u ↦ .inl (rp z * aC (ltr z.1 u))) ∪
      (Finset.univ : Finset Z3).image fun u ↦ .inr (nd (!z.1) (rp z * aC (ltr z.1 u)))

lemma exists_rp (t : Bool) (a : A) : ∃ u, a = rp (nd t a) * aC (ltr t u) := by
  obtain ⟨v, hv⟩ := rp_nd t a
  exact ⟨v⁻¹, by
    rw [hv, mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, mul_one]⟩

lemma mem_Nb {x y : VN} (h : Lk R x y ∨ Lk R y x) : y ∈ Nb R x := by
  classical
  have h1 : ∀ x y, Lk R x y → y ∈ Nb R x ∧ x ∈ Nb R y := by
    rintro _ _ (⟨a, s, hs⟩ | ⟨t, a⟩ | ⟨t, a⟩)
    · refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs),
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨s⁻¹, Ball_inv hs, ?_⟩)⟩
      rw [mul_inv_cancel_right]
    · refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)),
        Finset.mem_union_left _ (Finset.mem_image.2 ?_)⟩
      obtain ⟨u, hu⟩ := exists_rp t a
      exact ⟨u, Finset.mem_univ _, congrArg Sum.inl hu.symm⟩
    · refine ⟨Finset.mem_union_right _ (Finset.mem_image.2 ?_),
        Finset.mem_union_right _ (Finset.mem_image.2 ?_)⟩
      · obtain ⟨u, hu⟩ := exists_rp t a
        refine ⟨u, Finset.mem_univ _, ?_⟩
        change Sum.inr (nd (!t) (rp (nd t a) * aC (ltr t u))) = _
        rw [← hu]
      · obtain ⟨u, hu⟩ := exists_rp (!t) a
        refine ⟨u, Finset.mem_univ _, ?_⟩
        change Sum.inr (nd (!!t) (rp (nd (!t) a) * aC (ltr (!t) u))) = _
        rw [← hu, Bool.not_not]
  rcases h with h | h
  exacts [(h1 _ _ h).1, (h1 _ _ h).2]

lemma sum_image_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (f : ι → α) (F : α → ℝ≥0∞)
    {a : ℝ≥0∞} (ha : ∀ i ∈ s, F (f i) ≤ a) : ∑ x ∈ s.image f, F x ≤ s.card * a := by
  refine (Finset.sum_le_card_nsmul _ _ a fun x hx ↦ ?_).trans ?_
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx; exact ha i hi
  · rw [nsmul_eq_mul]; gcongr; exact Finset.card_image_le

lemma sum_union_image_le {ι κ α : Type*} [DecidableEq α] (s : Finset ι) (t : Finset κ) (f : ι → α)
    (g : κ → α) (F : α → ℝ≥0∞) {a b : ℝ≥0∞} (ha : ∀ i ∈ s, F (f i) ≤ a) (hb : ∀ i ∈ t, F (g i) ≤ b) :
    ∑ x ∈ s.image f ∪ t.image g, F x ≤ s.card * a + t.card * b := by
  have h1 : ∑ x ∈ s.image f ∪ t.image g, F x ≤ ∑ x ∈ s.image f, F x + ∑ x ∈ t.image g, F x := by
    rw [← Finset.sum_union_inter]; exact le_self_add
  exact h1.trans (add_le_add (sum_image_le s f F ha) (sum_image_le t g F hb))

/-- The factor of one step. -/
noncomputable def tt : ℝ≥0∞ := ENNReal.ofReal (7 / 8)

lemma ph_step (hM : Big R) {χ : ℝ≥0∞} (hr : 3 * q8 R + rr R p χ ≤ ENNReal.ofReal (1 / 32)) (c : C)
    (x : VN) : ∑ y ∈ Nb R x, wv R p χ y * ph c y ≤ tt * ph c x := by
  classical
  have h8 : (1 : ℝ≥0∞) ≤ 8 := by norm_num
  have hv := vertex_weight_le hM
  set κ : ℝ≥0∞ := 8⁻¹ ^ len c with hκ
  cases x with
  | inl a =>
    refine (sum_union_image_le (Ball R) (Finset.univ : Finset Bool) (fun s ↦ Sum.inl (a * s))
      (fun t ↦ Sum.inr (nd t a)) (fun y ↦ wv R p χ y * ph c y)
      (a := q8 R ^ 6 * (8 ^ (dd c a + R) * κ))
      (b := ENNReal.ofReal (1 / 32) * (2⁻¹ * 8 ^ dd c a * κ)) ?_ ?_).trans ?_
    · intro s hs
      change q8 R ^ 6 * (8 ^ dd c (a * s) * κ) ≤ _
      gcongr
      exact (dd_mul c a s).trans (Nat.add_le_add_left (len_rho_le hs) _)
    · intro t _
      change (3 * q8 R + rr R p χ) * (2⁻¹ * 8 ^ dn c (nd t a) * κ) ≤ _
      gcongr
      exact dn_le c t a
    · change _ ≤ tt * (8 ^ dd c a * κ)
      calc _ = ((bb R : ℝ≥0∞) * (q8 R ^ 6 * 8 ^ R) + 2 * 2⁻¹ * ENNReal.ofReal (1 / 32)) *
            (8 ^ dd c a * κ) := by
            rw [show (Finset.univ : Finset Bool).card = 2 by decide, pow_add, bb]; push_cast; ring
        _ ≤ (ENNReal.ofReal (1 / 1000) + ENNReal.ofReal (1 / 32)) * (8 ^ dd c a * κ) := by
            rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]; gcongr
        _ ≤ _ := by
            gcongr
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), tt]
            exact ENNReal.ofReal_le_ofReal (by norm_num)
  | inr z =>
    refine (sum_union_image_le (Finset.univ : Finset Z3) (Finset.univ : Finset Z3)
      (fun u ↦ Sum.inl (rp z * aC (ltr z.1 u)))
      (fun u ↦ Sum.inr (nd (!z.1) (rp z * aC (ltr z.1 u)))) (fun y ↦ wv R p χ y * ph c y)
      (a := ENNReal.ofReal (1 / 1000) * (8 ^ (dn c z + 1) * κ))
      (b := ENNReal.ofReal (1 / 32) * (2⁻¹ * 8 ^ (dn c z + 1) * κ)) ?_ ?_).trans ?_
    · intro u _
      change q8 R ^ 6 * (8 ^ dd c _ * κ) ≤ _
      gcongr
      · refine le_trans ?_ hv
        have h2 : (1 : ℝ≥0∞) ≤ bb R := by exact_mod_cast bb_pos R
        calc q8 R ^ 6 = 1 * (q8 R ^ 6 * 1) := by rw [one_mul, mul_one]
          _ ≤ _ := by gcongr; exact one_le_pow₀ h8
      exact le_dn c z u
    · intro u _
      change (3 * q8 R + rr R p χ) * (2⁻¹ * 8 ^ dn c _ * κ) ≤ _
      gcongr
      exact (dn_le c _ _).trans (le_dn c z u)
    · change _ ≤ tt * (2⁻¹ * 8 ^ dn c z * κ)
      have e2 : (1 : ℝ≥0∞) = 2 * 2⁻¹ := (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
      calc _ = (3 * 8 * ENNReal.ofReal (1 / 1000) * 1 + 3 * 8 * ENNReal.ofReal (1 / 32) * 2⁻¹) *
            (8 ^ dn c z * κ) := by
            rw [show (Finset.univ : Finset Z3).card = 3 by decide, pow_succ]; push_cast; ring
        _ = (3 * 8 * ENNReal.ofReal (1 / 1000) * 2 + 3 * 8 * ENNReal.ofReal (1 / 32)) *
            (2⁻¹ * 8 ^ dn c z * κ) := by rw [e2]; ring
        _ ≤ ENNReal.ofReal (24 * (1 / 1000) * 2 + 24 * (1 / 32)) * (2⁻¹ * 8 ^ dn c z * κ) := by
            refine mul_le_mul_left (le_of_eq ?_) _
            have a3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
            have a8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by norm_num
            have a2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
            rw [a3, a8, a2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
        _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num)) _

/-- **Lemma 8**, by induction on the length of the path. -/
theorem law_CrN_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (h3 : (1 - p) ^ 3 ≤ 1 / 33)
    (hU : ∀ᵐ ω ∂law (Gr R), Un ω p) (N : ℕ) : ∀ t, law (Gr R) (CrN R p N 1 t) ≤ ch R := by
  classical
  induction N with
  | zero =>
    intro t
    have : CrN R p 0 1 t = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro ω ⟨c, c', h, hr, -⟩
      exact h (by rw [aC_injective (gA_injective (mul_left_cancel hr))])
    rw [this, measure_empty]; exact zero_le
  | succ N ih =>
    intro t
    have hQ : Qc 1 = (Sh : Set G)ᶜ := by
      ext x; change ¬ _ ↔ ¬ _; rw [inv_one, one_mul]; rfl
    let D : C → Set (Om R) := fun c ↦ {ω | ω ∈ EV R p N (.inl (aC c)) ∧
      ∃ z ∈ {z : VN | 1 ≤ ph c z}, (Hw R p N ω).Reachable (.inl (aC c)) z}
    have hsub : ∀ᵐ ω ∂law (Gr R), ω ∈ CrN R p (N + 1) 1 t → ω ∈ ⋃ c, D c := by
      filter_upwards [hU] with ω hU
      rintro ⟨c, c', h, hr, hK⟩
      rw [hQ] at hr hK
      simp only [one_mul] at hr hK
      refine mem_iUnion.2 ⟨c, fun hg ↦ hK _ ?_ hg .rfl, .inl (aC c'), ?_, chain le_rfl hU hK hr⟩
      · rw [← one_mul (gA _), fc_mul_gA]
      · change 1 ≤ (8 : ℝ≥0∞) ^ len (c⁻¹ * rho (aC c')) * 8⁻¹ ^ len c
        rw [rho_aC]
        calc (1 : ℝ≥0∞) = 8 ^ len c * 8⁻¹ ^ len c := by
              rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
          _ ≤ _ := by
              gcongr
              · norm_num
              · exact len_le_of_pt_ne h
    have hD : ∀ c, law (Gr R) (D c) ≤ q8 R ^ 6 * 8 * 8⁻¹ ^ len c := by
      intro c
      have := path_bound (law (Gr R)) (law_EV_le hM h0 h1 ih)
        (ph_step hM (node_weight_le hM h1 h3) c) (T := {z | 1 ≤ ph c z}) (fun _ h ↦ h)
        (Hw R p N) (fun ω x y h ↦ ⟨mem_Nb h.1.2, h.2.2⟩) (.inl (aC c))
      refine this.trans (le_of_eq ?_)
      have e1 : ph c (.inl (aC c)) = 8⁻¹ ^ len c := by
        change 8 ^ len (c⁻¹ * rho (aC c)) * 8⁻¹ ^ len c = _
        rw [rho_aC, inv_mul_cancel, len_one, pow_zero, one_mul]
      have e2 : (1 - tt)⁻¹ = 8 := by
        rw [tt, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
          ← ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [e1, e2]
      change q8 R ^ 6 * _ * 8 = _
      ring
    calc law (Gr R) (CrN R p (N + 1) 1 t) ≤ law (Gr R) (⋃ c, D c) := measure_mono_ae hsub
      _ ≤ ∑' c, q8 R ^ 6 * 8 * 8⁻¹ ^ len c :=
          (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hD)
      _ ≤ q8 R ^ 6 * 8 * 2 := by rw [ENNReal.tsum_mul_left]; gcongr; exact tsum_len_le
      _ = (8 * q8 R ^ 2) * ch R := by rw [ch]; ring
      _ ≤ 1 * ch R := by
          gcongr
          obtain ⟨q, hq0, hq, hq8⟩ := q8_real R
          have hs := q8_small hM hq8
          have e8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by norm_num
          rw [hq, e8, ← ENNReal.ofReal_pow hq0, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have : q ^ 2 ≤ (1 / 10 ^ 12) ^ 2 := by gcongr
          norm_num at this ⊢
          linarith
      _ = ch R := one_mul _

/-- The event `Cr`: some cluster in the bush of the face of `h` contains vertices of the sheet in
different parts at the edge of type `t`, and no vertex of an infinite open `A`-cluster of the
face. -/
def Cr (R : ℕ) (p : ℝ) (h : G) (t : Bool) : Set (Om R) := ⋃ N, CrN R p N h t

lemma mem_Cr {h : G} {t : Bool} {ω : Om R} : ω ∈ Cr R p h t ↔ ∃ c c', pt t c ≠ pt t c' ∧
    (hb (Qc h) ω p).Reachable (h * gA (aC c)) (h * gA (aC c')) ∧
    ∀ u, fc u = fc h → good ω p u → ¬ (hb (Qc h) ω p).Reachable (h * gA (aC c)) u := by
  rw [Cr, mem_iUnion]
  constructor
  · rintro ⟨N, c, c', h1, h2, h3⟩; exact ⟨c, c', h1, h2.reachable, h3⟩
  · rintro ⟨c, c', h1, h2, h3⟩
    obtain ⟨N, hN⟩ := exists_Rn h2
    exact ⟨N, c, c', h1, hN, h3⟩

lemma half_rpow_eps : 2 * eps R ^ (1 / 2 : ℝ) = ch R := by
  rw [ch, ← q8_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]
  norm_num

/-- **Lemma 8.** If `1 / 2 ≤ p ≤ 1` and `(1 - p)^3 ≤ 1 / 33`, then `P(Cr) ≤ 2 ε^{1/2}`. -/
theorem law_Cr_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (h3 : (1 - p) ^ 3 ≤ 1 / 33)
    (hU : ∀ᵐ ω ∂law (Gr R), Un ω p) (h : G) (t : Bool) :
    law (Gr R) (Cr R p h t) ≤ 2 * eps R ^ (1 / 2 : ℝ) := by
  rw [half_rpow_eps]
  have hm : Monotone fun N ↦ CrN R p N h t := fun _ _ hN ↦ CrN_mono hN h t
  exact le_of_tendsto' (tendsto_measure_iUnion_atTop hm) fun N ↦ by
    change law (Gr R) (CrN R p N h t) ≤ _
    rw [law_CrN]; exact law_CrN_le hM h0 h1 h3 hU N t

lemma measurableSet_Cr (h : G) (t : Bool) : MeasurableSet (Cr R p h t) :=
  .iUnion fun N ↦ measurableSet_CrN N h t

end UniquenessThresholdSpanningTrees

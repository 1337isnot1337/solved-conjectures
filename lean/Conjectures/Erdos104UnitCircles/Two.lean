import Conjectures.Erdos104UnitCircles.Traces

/-!
# Two sites on irreducible curves and a free third site
-/

open MvPolynomial ComplexConjugate Finset

namespace Erdos104UnitCircles

/-- The arithmetic of the count. -/
lemma final_bound {ε B C m t : ℝ} {n : ℕ} (hn : 1 ≤ n) (hε : 0 < ε) (hB : 0 ≤ B) (hC : 0 ≤ C) (hm0 : 0 ≤ m)
    (hm : m ^ 2 ≤ n * (2 * (n : ℝ) ^ (7 / 8 : ℝ) * m + 4 * (C * (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ))))
    (ht : (t - m) * (n : ℝ) ^ (7 / 8 : ℝ) ≤ n * (B * (n : ℝ) ^ (12 / 7 : ℝ))) :
    t ≤ (2 + 4 * C + B) * (n : ℝ) ^ (15 / 8 + ε : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set A : ℝ := (n : ℝ) ^ (15 / 8 + ε : ℝ) with hA
  have hA0 : 0 < A := by positivity
  have e1 : (n : ℝ) * (n : ℝ) ^ (7 / 8 : ℝ) ≤ A := by
    rw [← Real.rpow_one_add' hn0.le (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have e2 : (n : ℝ) * (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ) = A ^ 2 := by
    rw [← Real.rpow_one_add' hn0.le (by positivity), hA, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1; push_cast; ring
  have h1 : m ^ 2 ≤ 2 * A * m + 4 * C * A ^ 2 := by
    calc m ^ 2 ≤ 2 * (n * (n : ℝ) ^ (7 / 8 : ℝ)) * m + 4 * C * (n * (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ)) := by linarith
      _ ≤ _ := by rw [e2]; gcongr
  have h2 : m ≤ (2 + 4 * C) * A := by
    by_contra hcon
    push Not at hcon
    have h3 : A ≤ m := by nlinarith [mul_nonneg hC hA0.le]
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hC hA0.le), mul_lt_mul_of_pos_right hcon (hA0.trans_le h3)]
  have h4 : t - m ≤ B * A := by
    have hp : 0 < (n : ℝ) ^ (7 / 8 : ℝ) := by positivity
    refine le_of_mul_le_mul_right (ht.trans ?_) hp
    have e3 : (n : ℝ) * (n : ℝ) ^ (12 / 7 : ℝ) ≤ A * (n : ℝ) ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_one_add' hn0.le (by norm_num), hA, ← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc (n : ℝ) * (B * (n : ℝ) ^ (12 / 7 : ℝ)) = B * (n * (n : ℝ) ^ (12 / 7 : ℝ)) := by ring
      _ ≤ B * (A * (n : ℝ) ^ (7 / 8 : ℝ)) := mul_le_mul_of_nonneg_left e3 hB
      _ = _ := by ring
  linarith

/-- The first two sites on two irreducible curves that agree with their conjugates. -/
theorem card_le_two_curves (h : SharirZahl) {κ : ℕ → ℝ} (hκ : Admissible κ (12 / 7)) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F G : MvPolynomial (Fin 2) ℂ, Irreducible F → Irreducible G → F ∣ star2 F → G ∣ star2 G →
      F.totalDegree ≤ D → G.totalDegree ≤ D → ∀ (R S P : Finset ℂ) (n : ℕ), 1 ≤ n → #R ≤ n → #S ≤ n → #P ≤ n →
        (∀ r ∈ R, aeval ![r, conj r] F = 0) → (∀ s ∈ S, aeval ![s, conj s] G = 0) →
        ∀ T : Finset ℂ, (∀ c ∈ T, Spans ![R, S, P] c) → (#T : ℝ) ≤ C * (n : ℝ) ^ (15 / 8 + ε : ℝ) := by
  classical
  obtain ⟨M, k, hMk⟩ := exists_traces D
  obtain ⟨C, hC0, hC⟩ := h.traces M k hε
  set B₀ : ℝ := κ (6 * (D + D + k) ^ 3) * 3 ^ (12 / 7 : ℝ)
  have hB₀ : 0 ≤ B₀ := mul_nonneg (hκ.nonneg _) (by positivity)
  refine ⟨2 + 4 * C + 2 * B₀, by positivity, fun F G hF hG hFs hGs hdF hdG R S P n hn hR hS hP hRF hSG T hT => ?_⟩
  obtain ⟨lam, mu, τ, hlam, htop, hτ, hinj⟩ := exists_coordinate (R ∪ S ∪ P) ![F, G, G] (by
    intro i; fin_cases i
    · exact hF.ne_zero
    · exact hG.ne_zero
    · exact hG.ne_zero)
  obtain ⟨Tr, Ex, hTr, hEx0, hExk, hfew, hzero⟩ := hMk F G lam mu ⟨_, isCurve_of_dvd_star2 hF hFs⟩
    ⟨_, isCurve_of_dvd_star2 hG hGs⟩ hlam (htop 0) (htop 1) hdF hdG
  choose! w hwinj hw using hT
  let r : ℂ → ℂ := fun c => w c 0
  let s : ℂ → ℂ := fun c => w c 1
  let p : ℂ → ℂ := fun c => w c 2
  have hr : ∀ c ∈ T, r c ∈ R ∧ ‖c - r c‖ = 1 := fun c hc => hw c hc 0
  have hs : ∀ c ∈ T, s c ∈ S ∧ ‖c - s c‖ = 1 := fun c hc => hw c hc 1
  have hp : ∀ c ∈ T, p c ∈ P ∧ ‖c - p c‖ = 1 := fun c hc => hw c hc 2
  have hrs : ∀ c ∈ T, r c ≠ s c := fun c hc => (hwinj c hc).ne (by decide)
  have hrp : ∀ c ∈ T, r c ≠ p c := fun c hc => (hwinj c hc).ne (by decide)
  have hsp : ∀ c ∈ T, s c ≠ p c := fun c hc => (hwinj c hc).ne (by decide)
  have hpairs : ∀ f g : ℂ → ℂ, (∀ c ∈ T, ‖c - f c‖ = 1) → (∀ c ∈ T, ‖c - g c‖ = 1) → (∀ c ∈ T, f c ≠ g c) →
      ∀ T' ⊆ T, ∀ a b, #{c ∈ T' | f c = a ∧ g c = b} ≤ 2 := by
    intro f g hf hg hfg T' hT' a b
    rcases Finset.eq_empty_or_nonempty {c ∈ T' | f c = a ∧ g c = b} with h0 | ⟨c, hc⟩
    · rw [h0]; simp
    · obtain ⟨hcT, rfl, rfl⟩ := Finset.mem_filter.mp hc
      refine two_centers (hfg c (hT' hcT)) fun c' hc' => ?_
      obtain ⟨hc', h1, h2⟩ := Finset.mem_filter.mp hc'
      exact ⟨by rw [← h1]; exact hf c' (hT' hc'), by rw [← h2]; exact hg c' (hT' hc')⟩
  let On : Finset ℂ → Prop := fun A => ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧ Q.totalDegree ≤ k ∧
    ∀ a ∈ A, aeval ![a, conj a] Q = 0
  have hOn : ∀ A ⊆ P, On A → (#{c ∈ T | p c ∈ A} : ℝ) ≤ B₀ * (n : ℝ) ^ (12 / 7 : ℝ) := by
    rintro A hA ⟨Q, hQ, hQk, hAQ⟩
    have hne := mul_ne_zero (mul_ne_zero hF.ne_zero hG.ne_zero) hQ
    have hdeg : (F * G * Q).totalDegree ≤ D + D + k := by
      have h1 := totalDegree_mul (F * G) Q; have h2 := totalDegree_mul F G; omega
    have hcard : #(R ∪ S ∪ A) ≤ 3 * n := by
      have h1 := Finset.card_union_le (R ∪ S) A; have h2 := Finset.card_union_le R S
      have h3 := Finset.card_le_card hA; omega
    have h1 := card_le_support hκ hne (P := R ∪ S ∪ A) (fun a ha => by
      rw [map_mul, map_mul]
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_union.mp ha with ha | ha
        · rw [hRF a ha]; simp
        · rw [hSG a ha]; simp
      · rw [hAQ a ha]; simp) (T := {c ∈ T | p c ∈ A}) (fun c hc => by
      obtain ⟨hc, hcA⟩ := Finset.mem_filter.mp hc
      refine ⟨w c, hwinj c hc, fun i => ⟨?_, (hw c hc i).2⟩⟩
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hr c hc).1)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hs c hc).1)
      · exact Finset.mem_union_right _ hcA)
    refine h1.trans ?_
    have h2 : (#(R ∪ S ∪ A) : ℝ) ^ (12 / 7 : ℝ) ≤ 3 ^ (12 / 7 : ℝ) * (n : ℝ) ^ (12 / 7 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hcard) (by norm_num)
    rw [show B₀ * (n : ℝ) ^ (12 / 7 : ℝ) = κ (6 * (D + D + k) ^ 3) * (3 ^ (12 / 7 : ℝ) * (n : ℝ) ^ (12 / 7 : ℝ)) from
      mul_assoc _ _ _]
    exact mul_le_mul (hκ.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdeg 3))) h2 (by positivity) (hκ.nonneg _)
  obtain ⟨Q₀, hQ₀, hQ₀k, hslice⟩ := exists_slices hEx0 hExk
  let P₁ : Finset ℂ := {a ∈ P | aeval ![a, conj a] Q₀ ≠ 0}
  let P₂ : Finset ℂ := {a ∈ P | aeval ![a, conj a] Q₀ = 0}
  obtain ⟨P₀, hP₀, hsmall, hpr⟩ := exists_pruned T p On (h := (n : ℝ) ^ (7 / 8 : ℝ)) (by positivity) P₁
    fun A hA => hOn A (hA.trans (Finset.filter_subset _ _))
  have hP₂ := hOn P₂ (Finset.filter_subset _ _) ⟨Q₀, hQ₀, hQ₀k, fun a ha => (Finset.mem_filter.mp ha).2⟩
  have hTsplit : (#T : ℝ) ≤ #{c ∈ T | p c ∈ P₁} + #{c ∈ T | p c ∈ P₂} := by
    rw [← Nat.cast_add, Nat.cast_le]
    refine (Finset.card_le_card fun c hc => ?_).trans (Finset.card_union_le _ _)
    by_cases h0 : aeval ![p c, conj (p c)] Q₀ = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, Finset.mem_filter.mpr ⟨(hp c hc).1, h0⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, Finset.mem_filter.mpr ⟨(hp c hc).1, h0⟩⟩)
  have hP₀P : P₀ ⊆ P := hP₀.trans (Finset.filter_subset _ _)
  have hT₀ : {c ∈ T | p c ∈ P₀} ⊆ T := Finset.filter_subset _ _
  let bad : ℂ → ℂ → Prop := fun a b => eval ![a, conj a, b, conj b] Ex = 0
  let J : Finset ((ℂ × ℂ) × (ℂ × ℂ)) := {x ∈ (S ×ˢ S) ×ˢ (P ×ˢ P) | ¬ bad x.2.1 x.2.2 ∧
    eval ![(τ x.1.1 : ℂ), (τ x.1.2 : ℂ), x.2.1, conj x.2.1, x.2.2, conj x.2.2] Tr = 0}
  have hJc := hC Tr Ex hTr hfew τ S P n (hinj.mono fun a ha =>
    Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ ha))) hS hP J fun x hx => by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hx
      obtain ⟨h4, h5⟩ := Finset.mem_product.mp h1
      exact ⟨(Finset.mem_product.mp h4).1, (Finset.mem_product.mp h4).2, (Finset.mem_product.mp h5).1,
        (Finset.mem_product.mp h5).2, h2, h3⟩
  have hτne : ∀ c ∈ T, ∀ c' ∈ T, r c = r c' → lam * r c + mu * conj (r c) ≠ lam * s c' + mu * conj (s c') := by
    intro c hc c' hc' he h0
    rw [he, ← hτ, ← hτ] at h0
    refine hrs c' hc' (hinj ?_ ?_ (by exact_mod_cast h0))
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ (hr c' hc').1))
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ (hs c' hc').1))
  have hsq := sq_card_le (T := {c ∈ T | p c ∈ P₀}) (r := r) (s := s) (p := p) (R := R) (P := P₀)
    (fun c hc => (hr c (hT₀ hc)).1) (fun c hc => (Finset.mem_filter.mp hc).2)
    (hpairs r p (fun c hc => (hr c hc).2) (fun c hc => (hp c hc).2) hrp _ hT₀)
    (hpairs s p (fun c hc => (hs c hc).2) (fun c hc => (hp c hc).2) hsp _ hT₀) bad (h := (n : ℝ) ^ (7 / 8 : ℝ))
    (fun c hc A hA hbad => by
      have h1 : aeval ![p c, conj (p c)] Q₀ ≠ 0 := (Finset.mem_filter.mp (hP₀ (Finset.mem_filter.mp hc).2)).2
      obtain ⟨Q, hQ, hQk, hQe⟩ := hslice _ _ h1
      exact hsmall A hA ⟨Q, hQ, hQk, fun a ha => (hQe a (conj a)).trans (hbad a ha)⟩) J
    (fun c hc c' hc' he hgood => by
      have hcT := hT₀ hc
      have hcT' := hT₀ hc'
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨(hs c hcT).1, (hs c' hcT').1⟩,
        Finset.mem_product.mpr ⟨(hp c hcT).1, (hp c' hcT').1⟩⟩, hgood, ?_⟩
      change eval ![(τ (s c) : ℂ), (τ (s c') : ℂ), p c, conj (p c), p c', conj (p c')] Tr = 0
      rw [hτ, hτ]
      exact hzero (r c) (s c) (s c') (p c) (p c') c c' (hRF _ (hr c hcT).1) (hSG _ (hs c hcT).1) (hSG _ (hs c' hcT').1)
        (hr c hcT).2 (hs c hcT).2 (hp c hcT).2 (by rw [he]; exact (hr c' hcT').2) (hs c' hcT').2 (hp c' hcT').2
        (hτne c hcT c hcT rfl) (hτne c hcT c' hcT' he))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRn : (#R : ℝ) ≤ n := by exact_mod_cast hR
  have h1 : (#{c ∈ T | p c ∈ P₀} : ℝ) ^ 2 ≤ n * (2 * (n : ℝ) ^ (7 / 8 : ℝ) * #{c ∈ T | p c ∈ P₀}
      + 4 * (C * (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ))) :=
    hsq.trans (mul_le_mul hRn (by linarith) (by positivity) (by positivity))
  have h2 : ((#{c ∈ T | p c ∈ P₁} : ℝ) - #{c ∈ T | p c ∈ P₀}) * (n : ℝ) ^ (7 / 8 : ℝ)
      ≤ n * (B₀ * (n : ℝ) ^ (12 / 7 : ℝ)) := by
    refine hpr.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h3 : (#P₁ : ℝ) ≤ n := by exact_mod_cast (Finset.card_filter_le _ _).trans hP
    linarith [Nat.cast_nonneg (α := ℝ) #P₀]
  have h3 := final_bound hn hε hB₀ hC0 (Nat.cast_nonneg _) h1 h2
  have h4 : (n : ℝ) ^ (12 / 7 : ℝ) ≤ (n : ℝ) ^ (15 / 8 + ε : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 hB₀
  linarith

end Erdos104UnitCircles

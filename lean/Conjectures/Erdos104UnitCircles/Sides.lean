import Conjectures.Erdos104UnitCircles.Exceptional

/-!
# Pairs of parallel lines at distance two and concentric circles
-/

open Polynomial ComplexConjugate

namespace Erdos104UnitCircles

/-- The points of a finite set on a factor. -/
def OnFactor (A : Fin 3 → Finset ℂ) (G : Fin 3 → MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ i, ∀ p ∈ A i, MvPolynomial.aeval ![p, conj p] (G i) = 0

lemma ev_eq_zero_of_dvd {f g : ℂ[X][X]} (h : f ∣ g) {x y : ℂ} (h0 : ev (algebraMap ℂ ℂ) x y f = 0) :
    ev (algebraMap ℂ ℂ) x y g = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [ev, eval₂_mul]
  rw [ev] at h0
  rw [h0, zero_mul]

/-- The center between two concentric circles whose radii differ by two. -/
lemma center_between_circles {c₀ p p' c : ℂ} {r : ℝ} (hr : 0 < r) (hp : ‖p - c₀‖ = r)
    (hp' : ‖p' - c₀‖ = r + 2) (h : ‖c - p‖ = 1) (h' : ‖c - p'‖ = 1) :
    c = p + (r : ℂ)⁻¹ * (p - c₀) := by
  have h1 : ‖c - c₀‖ ≤ r + 1 := by
    calc ‖c - c₀‖ = ‖(c - p) + (p - c₀)‖ := by ring_nf
      _ ≤ 1 + r := by rw [← h, ← hp]; exact norm_add_le _ _
      _ = r + 1 := by ring
  have h2 : r + 2 ≤ 1 + ‖c - c₀‖ := by
    calc r + 2 = ‖(c - c₀) - (c - p')‖ := by rw [← hp']; ring_nf
      _ ≤ ‖c - c₀‖ + ‖c - p'‖ := norm_sub_le _ _
      _ = 1 + ‖c - c₀‖ := by rw [h']; ring
  have h3 : ‖(c - p) + (p - c₀)‖ = ‖c - p‖ + ‖p - c₀‖ := by
    rw [h, hp, sub_add_sub_cancel]; linarith
  have h4 := (sameRay_iff_norm_smul_eq.mp (sameRay_iff_norm_add.mpr h3))
  rw [h, hp, Complex.real_smul, Complex.real_smul] at h4
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.ofReal_one, one_mul] at h4
  rw [h4, inv_mul_cancel_left₀ hr']
  ring

lemma eq_one_of_re {x : ℂ} (h : ‖x‖ ≤ 1) (h' : 1 ≤ x.re) : x = 1 := by
  have h1 := Complex.sq_norm x
  rw [Complex.normSq_apply] at h1
  have h2 := norm_nonneg x
  have h3 : x.im * x.im ≤ 0 := by nlinarith
  have h4 : x.im = 0 := by nlinarith
  have h5 : x.re ≤ 1 := (Complex.re_le_norm x).trans h
  exact Complex.ext (by simpa using le_antisymm h5 h') (by simpa using h4)

/-- The center between two parallel lines at distance two. -/
lemma center_between_lines {s r α p p' c : ℂ} (hs : s ≠ 0) (hα : ‖α‖ = 1)
    (hp : s * p + s * α ^ 2 * conj p + r = 0) (hp' : s * p' + s * α ^ 2 * conj p' + (r - 4 * s * α) = 0)
    (h : ‖c - p‖ = 1) (h' : ‖c - p'‖ = 1) : c = p + α := by
  have hαα : α * conj α = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]; norm_num
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  have h1 : conj α * (p' - p) + conj (conj α * (p' - p)) = 4 := by
    have h2 : (p' - p) + α ^ 2 * conj (p' - p) = 4 * α := by
      apply mul_left_cancel₀ hs
      rw [map_sub]; linear_combination hp' - hp
    rw [map_mul, Complex.conj_conj]
    linear_combination conj α * h2 + (4 - α * conj (p' - p)) * hαα
  rw [Complex.add_conj] at h1
  have h2 : (conj α * (p' - p)).re = 2 := by
    have : (2 * (conj α * (p' - p)).re : ℝ) = 4 := by exact_mod_cast h1
    linarith
  have h3 : conj α * (p' - p) = conj α * (c - p) - conj α * (c - p') := by ring
  rw [h3, Complex.sub_re] at h2
  have n1 : ‖conj α * (c - p)‖ = 1 := by rw [norm_mul, RCLike.norm_conj, hα, h, one_mul]
  have n2 : ‖conj α * (c - p')‖ = 1 := by rw [norm_mul, RCLike.norm_conj, hα, h', one_mul]
  have h5 := (abs_le.mp ((Complex.abs_re_le_norm _).trans n2.le)).1
  have h6 := eq_one_of_re n1.le (by linarith)
  linear_combination α * h6 - (c - p) * hαα

/-- If each of three objects is equivalent to another one, then all are equivalent. -/
lemma all_related {r : Fin 3 → Fin 3 → Prop} (hr : ∀ i, r i i) (hs : ∀ i j, r i j → r j i)
    (ht : ∀ i j k, r i j → r j k → r i k) (h : ∀ i, ∃ j, j ≠ i ∧ r j i) (i : Fin 3) : r i 0 := by
  have key : r 1 0 ∧ r 2 0 := by
    obtain ⟨j, hj, h0⟩ := h 0
    obtain ⟨k, hk, h1⟩ := h 1
    obtain ⟨l, hl, h2⟩ := h 2
    have a0 : r 1 0 ∨ r 2 0 := by
      fin_cases j
      exacts [absurd rfl hj, Or.inl h0, Or.inr h0]
    have a1 : r 1 0 ∨ r 1 2 := by
      fin_cases k
      exacts [Or.inl (hs _ _ h1), absurd rfl hk, Or.inr (hs _ _ h1)]
    have a2 : r 2 0 ∨ r 1 2 := by
      fin_cases l
      exacts [Or.inl (hs _ _ h2), Or.inr h2, absurd rfl hl]
    have t1 : r 1 0 → r 1 2 → r 2 0 := fun x y => ht _ _ _ (hs _ _ y) x
    have t2 : r 2 0 → r 1 2 → r 1 0 := fun x y => ht _ _ _ y x
    tauto
  fin_cases i
  exacts [hr 0, key.1, key.2]

/-- If the three supporting curves are lines and circles, then apart from linearly many centers
there is a side for the tangency argument, unless they are the same unit circle. -/
lemma freeSide_or_card_le {G : Fin 3 → MvPolynomial (Fin 2) ℂ} {A : Fin 3 → Finset ℂ}
    (hG : ∀ i, Irreducible (G i)) (hstar : ∀ i, G i ∣ star2 (G i)) (hA : OnFactor A G)
    (hf : ∀ i, IsCurve (toCurve (G i)) 1)
    (hcirc : ¬ ∃ z w : ℂ, ∀ i, toCurve (G i) ∣ circ z w 1) {T : Finset ℂ} (hT : ∀ c ∈ T, Spans A c) :
    (∃ i₀, FreeSide (fun i => toCurve (G i)) i₀) ∨ ∃ i, T.card ≤ (A i).card := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨c₁, hc₁⟩
  · exact Or.inr ⟨0, by simp⟩
  have hev : ∀ i, ∀ p ∈ A i, ev (algebraMap ℂ ℂ) p (conj p) (toCurve (G i)) = 0 := fun i p hp => by
    rw [ev_toCurve]; exact hA i p hp
  have hsingle : ∃ i₀, ∀ i, i ≠ i₀ → ¬ Associated (toCurve (G i)) (toCurve (G i₀)) := by
    by_contra hcon
    push Not at hcon
    have hall := all_related (r := fun i j => Associated (toCurve (G i)) (toCurve (G j)))
      (fun _ => Associated.refl _) (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h') hcon
    obtain ⟨p, hp, h⟩ := hT c₁ hc₁
    have h1 := (hf 0).dvd_circ_of_three hp (fun i => (h i).2)
      (fun i => ev_eq_zero_of_dvd (hall i).dvd (hev i _ (h i).1))
    exact hcirc ⟨c₁, conj c₁, fun i => (hall i).dvd.trans h1⟩
  obtain ⟨i₀, hi₀⟩ := hsingle
  by_cases hfree : FreeSide (fun i => toCurve (G i)) i₀
  · exact Or.inl ⟨i₀, hfree⟩
  right
  refine ⟨i₀, ?_⟩
  have hgen : (∃ φ : ℂ → ℂ, ∃ i, ∀ c p p', p ∈ A i₀ → p' ∈ A i → ‖c - p‖ = 1 → ‖c - p'‖ = 1 → c = φ p) →
      T.card ≤ (A i₀).card := by
    rintro ⟨φ, i, hφ⟩
    have key : ∀ c ∈ T, ∃ p ∈ A i₀, c = φ p := fun c hc => by
      obtain ⟨p, -, h⟩ := hT c hc
      exact ⟨p i₀, (h i₀).1, hφ c _ _ (h i₀).1 (h i).1 (h i₀).2 (h i).2⟩
    classical
    refine (Finset.card_le_card fun c hc => ?_).trans (Finset.card_image_le (s := A i₀) (f := φ))
    obtain ⟨p, hp, hcp⟩ := key c hc
    exact Finset.mem_image.mpr ⟨p, hp, hcp.symm⟩
  apply hgen
  obtain ⟨p₁, -, hp₁⟩ := hT c₁ hc₁
  rcases line_or_circle (hG i₀) (hstar i₀) (hf i₀) (hA i₀ _ (hp₁ i₀).1) with
    ⟨c₀, r, hr, hass⟩ | ⟨s, s', r, α, hs, hs', hα, hα1, hass⟩
  · have hex : ∃ i, toCurve (G i) ∣ circ c₀ (conj c₀) (((r : ℂ) + 2) ^ 2) := by
      by_contra hcon
      push Not at hcon
      refine hfree ⟨hi₀, Or.inl ⟨c₀, conj c₀, r, ?_, ?_, ?_, hass.dvd, hcon⟩⟩
      · exact_mod_cast hr.ne'
      · exact_mod_cast (by linarith : (r + 1 : ℝ) ≠ 0)
      · exact_mod_cast (by linarith : (r + 2 : ℝ) ≠ 0)
    obtain ⟨i, hi⟩ := hex
    have hnorm : ∀ (p : ℂ) (t : ℝ), 0 ≤ t →
        ev (algebraMap ℂ ℂ) p (conj p) (circ c₀ (conj c₀) ((t : ℂ) ^ 2)) = 0 → ‖p - c₀‖ = t := by
      intro p t ht h
      rw [ev_circ] at h
      simp only [Algebra.algebraMap_self, RingHom.id_apply, ← map_sub] at h
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, sub_eq_zero] at h
      have h1 : ‖p - c₀‖ ^ 2 = t ^ 2 := by exact_mod_cast h
      exact (sq_eq_sq₀ (norm_nonneg _) ht).mp h1
    refine ⟨fun p => p + (r : ℂ)⁻¹ * (p - c₀), i, fun c p p' hp hp' h h' => ?_⟩
    refine center_between_circles hr (hnorm p r hr.le (ev_eq_zero_of_dvd hass.symm.dvd (hev i₀ p hp)))
      (hnorm p' (r + 2) (by linarith) ?_) h h'
    have := ev_eq_zero_of_dvd hi (hev i p' hp')
    push_cast
    exact this
  · have hex : ∃ i, toCurve (G i) ∣ lin s s' (r - 4 * s * α) := by
      by_contra hcon
      push Not at hcon
      exact hfree ⟨hi₀, Or.inr ⟨s, s', r, α, hs, hs', hα, hass.dvd, hcon⟩⟩
    obtain ⟨i, hi⟩ := hex
    refine ⟨fun p => p + α, i, fun c p p' hp hp' h h' => ?_⟩
    have h1 := ev_eq_zero_of_dvd hass.symm.dvd (hev i₀ p hp)
    have h2 := ev_eq_zero_of_dvd hi (hev i p' hp')
    rw [ev_lin, ← hα] at h1 h2
    exact center_between_lines hs hα1 h1 h2 h h'

end Erdos104UnitCircles

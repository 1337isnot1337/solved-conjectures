import Conjectures.ErdosPurdyStrausAreas.Rows
import Mathlib.Data.Finset.Sort

/-!
# Lines with many points

Let `k = ⌊(n-1)/2⌋` and let `n ≥ 6` points have area ratio at most `k`. No line holds more
than `k + 1` of them, and if some line holds `k + 1` then the set is an affine image of two
parallel rows and the ratio is `k`.
-/

namespace ErdosPurdyStrausAreas

/-- Real numbers whose pairwise distances are at least `g` span at least `(card - 1) g`,
and in the case of equality they form an arithmetic progression. -/
lemma spread {T : Finset ℝ} {m : ℕ} (hm : T.card = m + 1) {g : ℝ}
    (hg : ∀ x ∈ T, ∀ y ∈ T, x < y → g ≤ y - x) :
    ∃ lo ∈ T, ∃ hi ∈ T, m * g ≤ hi - lo ∧
      (hi - lo ≤ m * g → ∀ i : ℕ, i ≤ m → lo + i * g ∈ T) := by
  set e := T.orderEmbOfFin hm with he
  have mem : ∀ i, e i ∈ T := fun i => T.orderEmbOfFin_mem hm i
  have step : ∀ (d i : ℕ) (h : i + d < m + 1),
      d * g ≤ e ⟨i + d, h⟩ - e ⟨i, by omega⟩ := by
    intro d
    induction d with
    | zero => intro i h; simp
    | succ d ih =>
      intro i h
      have h1 := ih i (by omega)
      have h2 : g ≤ e ⟨i + (d + 1), h⟩ - e ⟨i + d, by omega⟩ :=
        hg _ (mem _) _ (mem _) (e.strictMono (by rw [Fin.lt_def]; simp))
      push_cast
      linarith
  have full := step m 0 (by omega)
  refine ⟨_, mem ⟨0, by omega⟩, _, mem ⟨0 + m, by omega⟩, full, fun heq i hi => ?_⟩
  have h1 := step i 0 (by omega)
  have h2 := step (m - i) i (by omega)
  have e1 : e ⟨i + (m - i), by omega⟩ = e ⟨0 + m, by omega⟩ := by
    congr 1; ext; simp; omega
  have e2 : e ⟨0 + i, by omega⟩ = e ⟨i, by omega⟩ := by
    congr 1; ext; simp
  rw [e1, Nat.cast_sub hi] at h2
  rw [e2] at h1
  have : e ⟨0, by omega⟩ + i * g = e ⟨i, by omega⟩ := by linarith
  rw [this]; exact mem _

/-- Coordinates of the points of a line through `p` and `q`. -/
private lemma line_param {p q x : Pt} (hpq : p ≠ q) (h : det2 p q x = 0) :
    ∃ τ : ℝ, x = (p.1 + τ * (q.1 - p.1), p.2 + τ * (q.2 - p.2)) := by
  have hD : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≠ 0 := by
    intro hz
    have h1 : q.1 - p.1 = 0 := by
      have := sq_nonneg (q.1 - p.1); have := sq_nonneg (q.2 - p.2)
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have h2 : q.2 - p.2 = 0 := by
      have := sq_nonneg (q.1 - p.1); have := sq_nonneg (q.2 - p.2)
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact hpq (Prod.ext (by linarith) (by linarith))
  unfold det2 at h
  refine ⟨((x.1 - p.1) * (q.1 - p.1) + (x.2 - p.2) * (q.2 - p.2)) /
    ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2), Prod.ext ?_ ?_⟩
  · change x.1 = p.1 + _ * (q.1 - p.1)
    rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff hD]
    linear_combination -(q.2 - p.2) * h
  · change x.2 = p.2 + _ * (q.2 - p.2)
    rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff hD]
    linear_combination (q.1 - p.1) * h

/-- Two distinct points of a set that is not on a line leave some third point off their line. -/
lemma exists_off_line {S : Finset Pt} (hS : Noncollinear S) {p q : Pt} (hpq : p ≠ q) :
    ∃ w ∈ S, det2 p q w ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, c, hc, habc⟩ := hS
  obtain ⟨α, hα⟩ := line_param hpq (h a ha)
  obtain ⟨β, hβ⟩ := line_param hpq (h b hb)
  obtain ⟨γ, hγ⟩ := line_param hpq (h c hc)
  apply habc
  rw [hα, hβ, hγ]
  unfold det2
  ring

/-- The main step: in a set of ratio at most `k`, a line with at least `k + 1` points holds
exactly `k + 1`, they are equally spaced with the least area as gap, and the ratio is `k`. -/
private lemma line_structure {S : Finset Pt} {r : ℝ} (h : HasAreaRatio S r) {k : ℕ}
    (hk : 1 ≤ k) (hr : r ≤ k) {p q : Pt} (hpq : p ≠ q)
    (hline : k + 1 ≤ (S.filter fun x => det2 p q x = 0).card) :
    r = k ∧ (S.filter fun x => det2 p q x = 0).card = k + 1 ∧
    ∃ u : ℝ, 0 < u ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, det2 a b c ≠ 0 → u ≤ |det2 a b c|) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, |det2 a b c| ≤ k * u) ∧
      ∃ z v : Pt, (∀ i : ℕ, i ≤ k → (z.1 + i * v.1, z.2 + i * v.2) ∈ S) ∧
        (∃ w ∈ S, det2 p q w ≠ 0) ∧
        (∀ x ∈ S, det2 p q x = 0 → ∃ i : ℕ, i ≤ k ∧ x = (z.1 + i * v.1, z.2 + i * v.2)) ∧
        ∀ w ∈ S, det2 p q w ≠ 0 → |det2 z (z.1 + v.1, z.2 + v.2) w| = u := by
  obtain ⟨u, hu, _, hlow, hhigh, _⟩ := h.exists_unit
  have hhigh' : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, |det2 a b c| ≤ k * u := fun a ha b hb c hc =>
    (hhigh a ha b hb c hc).trans (mul_le_mul_of_nonneg_right hr hu.le)
  set M := S.filter fun x => det2 p q x = 0 with hM
  let P : ℝ → Pt := fun τ => (p.1 + τ * (q.1 - p.1), p.2 + τ * (q.2 - p.2))
  have hP : ∀ x ∈ M, ∃ τ, x = P τ := fun x hx =>
    line_param hpq (Finset.mem_filter.1 hx).2
  choose! τ hτ using hP
  set T := M.image τ with hT
  have hTcard : T.card = M.card := Finset.card_image_of_injOn fun x hx y hy e => by
    rw [hτ x hx, hτ y hy, e]
  have hTP : ∀ s ∈ T, P s ∈ S := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
    rw [← hτ x hx]; exact (Finset.mem_filter.1 hx).1
  have hdet : ∀ s s' : ℝ, ∀ w : Pt, det2 (P s) (P s') w = (s' - s) * det2 p q w := by
    intro s s' w; simp only [det2, P]; ring
  have hmk : T.card = (M.card - 1) + 1 := by omega
  have gaps : ∀ w ∈ S, det2 p q w ≠ 0 → ∀ x ∈ T, ∀ y ∈ T, x < y →
      u / |det2 p q w| ≤ y - x := by
    intro w hw hne x hx y hy hxy
    have h1 := hlow _ (hTP x hx) _ (hTP y hy) w hw
      (by rw [hdet]; exact mul_ne_zero (sub_pos.2 hxy).ne' hne)
    rw [hdet, abs_mul, abs_of_pos (sub_pos.2 hxy)] at h1
    exact (div_le_iff₀ (abs_pos.2 hne)).2 h1
  obtain ⟨w, hw, hwne⟩ := exists_off_line (noncollinear_of_hasAreaRatio h) hpq
  have he : 0 < |det2 p q w| := abs_pos.2 hwne
  have span : ∀ w ∈ S, det2 p q w ≠ 0 → ∀ x ∈ T, ∀ y ∈ T,
      y - x ≤ k * (u / |det2 p q w|) := by
    intro w hw hne x hx y hy
    have h1 := hhigh' _ (hTP x hx) _ (hTP y hy) w hw
    rw [hdet, abs_mul] at h1
    rw [mul_div_assoc', le_div_iff₀ (abs_pos.2 hne)]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans h1
  have hcard : M.card = k + 1 := by
    obtain ⟨lo, hlo, hi, hhi, hsp, _⟩ := spread hmk (gaps w hw hwne)
    have h1 := hsp.trans (span w hw hwne lo hlo hi hhi)
    have h2 : ((M.card - 1 : ℕ) : ℝ) ≤ k := le_of_mul_le_mul_right h1 (div_pos hu he)
    have h3 : M.card - 1 ≤ k := by exact_mod_cast h2
    omega
  have hmk' : T.card = k + 1 := by omega
  obtain ⟨lo, hlo, hi, hhi, hsp, hap⟩ := spread hmk' (gaps w hw hwne)
  set g := u / |det2 p q w| with hg
  have hg0 : 0 < g := div_pos hu he
  have hap' := hap (span w hw hwne lo hlo hi hhi)
  have hT_eq : (Finset.range (k + 1)).image (fun i : ℕ => lo + i * g) = T := by
    refine Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
      exact hap' i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    · rw [hmk', Finset.card_image_of_injective, Finset.card_range]
      intro i j e
      exact_mod_cast mul_right_cancel₀ hg0.ne' (add_left_cancel e)
  have ratio : r = k := by
    refine le_antisymm hr ?_
    have h0 : lo + (0 : ℕ) * g ∈ T := hap' 0 (Nat.zero_le _)
    have h1 : lo + (k : ℕ) * g ∈ T := hap' k le_rfl
    have h2 := hhigh _ (hTP _ h0) _ (hTP _ h1) w hw
    have e : lo + (k : ℝ) * g - (lo + ((0 : ℕ) : ℝ) * g) = k * g := by push_cast; ring
    have e' : (k : ℝ) * g * |det2 p q w| = k * u := by
      rw [hg]; field_simp
    rw [hdet, abs_mul, e, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hg0.le), e'] at h2
    exact le_of_mul_le_mul_right h2 hu
  refine ⟨ratio, hcard, u, hu, hlow, hhigh', P lo, (g * (q.1 - p.1), g * (q.2 - p.2)), ?_,
    ⟨w, hw, hwne⟩, ?_, ?_⟩
  all_goals
    have hPi : ∀ i : ℕ, ((P lo).1 + i * (g * (q.1 - p.1)), (P lo).2 + i * (g * (q.2 - p.2)))
        = P (lo + i * g) := fun i => by
      simp only [P]; ext <;> simp only <;> ring
  · intro i hi
    rw [hPi]; exact hTP _ (hap' i hi)
  · intro x hx hx0
    have hxM : x ∈ M := Finset.mem_filter.2 ⟨hx, hx0⟩
    have : τ x ∈ T := Finset.mem_image_of_mem _ hxM
    rw [← hT_eq] at this
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 this
    refine ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), ?_⟩
    rw [hPi, e]; exact hτ x hxM
  · intro w' hw' hne
    have e1 : ((P lo).1 + g * (q.1 - p.1), (P lo).2 + g * (q.2 - p.2)) = P (lo + g) := by
      simpa using hPi 1
    have hP0 : P lo = P lo := rfl
    simp only
    rw [e1, hdet, add_sub_cancel_left, abs_mul, abs_of_pos hg0]
    have low : u ≤ g * |det2 p q w'| := by
      have h0 : lo ∈ T := hlo
      have h1 : lo + g ∈ T := by simpa using hap' 1 hk
      have := hlow _ (hTP _ h0) _ (hTP _ h1) w' hw'
        (by rw [hdet, add_sub_cancel_left]; exact mul_ne_zero hg0.ne' hne)
      rwa [hdet, add_sub_cancel_left, abs_mul, abs_of_pos hg0] at this
    have high : (k : ℝ) * (g * |det2 p q w'|) ≤ k * u := by
      have h0 : lo ∈ T := by simpa using hap' 0 (Nat.zero_le _)
      have h1 : lo + k * g ∈ T := hap' k le_rfl
      have := hhigh' _ (hTP _ h0) _ (hTP _ h1) w' hw'
      rwa [hdet, add_sub_cancel_left, abs_mul,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hg0.le), mul_assoc] at this
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    exact le_antisymm (le_of_mul_le_mul_left high hk0) low

/-- With ratio at most `k`, no line holds more than `k + 1` points. -/
theorem line_card_le_of_ratio_le {S : Finset Pt} {r : ℝ} (h : HasAreaRatio S r) {k : ℕ}
    (hk : 1 ≤ k) (hr : r ≤ k) (p q : Pt) (hpq : p ≠ q) :
    (S.filter fun x => det2 p q x = 0).card ≤ k + 1 := by
  by_contra hc
  have := (line_structure h hk hr hpq (by omega)).2.1
  omega

/-- **Lines with many points.** For `n ≥ 6` and `k = ⌊(n-1)/2⌋`: a set of `n` points with
area ratio at most `k` and with `k + 1` points on a line has ratio exactly `k` and is an
affine image of two parallel rows. -/
theorem classification_of_long_line {n : ℕ} (hn : 6 ≤ n) {S : Finset Pt} (hS : S.card = n)
    {r : ℝ} (h : HasAreaRatio S r) (hr : r ≤ (((n - 1) / 2 : ℕ) : ℝ)) {p q : Pt}
    (hpq : p ≠ q)
    (hline : (n - 1) / 2 + 1 ≤ (S.filter fun x => det2 p q x = 0).card) :
    r = (((n - 1) / 2 : ℕ) : ℝ) ∧
      ∃ f : Pt ≃ᵃ[ℝ] Pt, ∃ X : Finset ℝ, X.card = n - (n - 1) / 2 - 1 ∧
        RowGaps ((n - 1) / 2) X ∧ S.image f = rows ((n - 1) / 2) X := by
  set k := (n - 1) / 2 with hkdef
  have hk : 1 ≤ k := by omega
  obtain ⟨ratio, hcard, u, hu, hlow, hhigh, z, v, hzS, ⟨w, hw, hwne⟩, hon, hoff⟩ :=
    line_structure h hk hr hpq hline
  refine ⟨ratio, ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set D := det2 z (z.1 + v.1, z.2 + v.2) w with hD
  have hDu : |D| = u := hoff w hw hwne
  have hD0 : D ≠ 0 := abs_pos.1 (hDu ▸ hu)
  -- the inverse of the affine map sending `(α, β)` to `z + α v + β (w - z)`
  set w1 := w.1 - z.1 with hw1
  set w2 := w.2 - z.2 with hw2
  have hDe : D = v.1 * w2 - v.2 * w1 := by
    rw [hD]; simp only [det2, hw1, hw2]; ring
  have hdet : w2 / D * (v.1 / D) - (-w1 / D) * (-v.2 / D) ≠ 0 := by
    have e : w2 / D * (v.1 / D) - (-w1 / D) * (-v.2 / D) = D⁻¹ := by
      field_simp
      rw [hDe]; ring
    rw [e]; exact inv_ne_zero hD0
  set f := mkAff (w2 / D) (-w1 / D) (-v.2 / D) (v.1 / D)
    (-(w2 / D * z.1 + -w1 / D * z.2)) (-(-v.2 / D * z.1 + v.1 / D * z.2)) hdet with hf
  have fapp : ∀ x : Pt, f x = ((w2 * (x.1 - z.1) - w1 * (x.2 - z.2)) / D,
      (v.1 * (x.2 - z.2) - v.2 * (x.1 - z.1)) / D) := by
    intro x
    rw [hf, mkAff_apply]
    ext <;> simp only <;> ring
  have fline : ∀ i : ℕ, f (z.1 + i * v.1, z.2 + i * v.2) = ((i : ℝ), 0) := by
    intro i
    rw [fapp]
    ext
    · simp only
      rw [div_eq_iff hD0, hDe]; ring
    · simp only
      rw [div_eq_iff hD0]; ring
  have fw : f w = (0, 1) := by
    rw [fapp]
    ext
    · simp only
      rw [div_eq_iff hD0, ← hw1, ← hw2]; ring
    · simp only
      rw [div_eq_iff hD0, ← hw1, ← hw2, hDe]; ring
  set S' := S.image f with hS'
  have mem : ∀ x ∈ S, f x ∈ S' := fun x hx => Finset.mem_image_of_mem _ hx
  have hA : |affDet f| = u⁻¹ := by
    have e := det2_map f z (z.1 + v.1, z.2 + v.2) w
    have e1 : f z = (0, 0) := by simpa using fline 0
    have e2 : f (z.1 + v.1, z.2 + v.2) = (1, 0) := by simpa using fline 1
    rw [e1, e2, fw, ← hD] at e
    have : affDet f * D = 1 := by rw [← e]; norm_num [det2]
    have := congrArg abs this
    rw [abs_mul, hDu, abs_one] at this
    exact eq_inv_of_mul_eq_one_left this
  have bounds : ∀ a ∈ S', ∀ b ∈ S', ∀ c ∈ S',
      |det2 a b c| ≤ k ∧ (det2 a b c ≠ 0 → 1 ≤ |det2 a b c|) := by
    simp only [hS', Finset.forall_mem_image]
    intro a ha b hb c hc
    rw [det2_map, abs_mul, hA]
    refine ⟨?_, fun hne => ?_⟩
    · rw [inv_mul_le_iff₀ hu, mul_comm]; exact hhigh a ha b hb c hc
    · have : det2 a b c ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      rw [le_inv_mul_iff₀ hu, mul_one]; exact hlow a ha b hb c hc this
  -- the images of the line and of the other points
  set L := (Finset.range (k + 1)).image (fun i : ℕ => ((i : ℝ), (0 : ℝ))) with hL
  have hLS : L ⊆ S' := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [← fline i]
    exact mem _ (hzS i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have hLcard : L.card = k + 1 := by
    rw [hL, Finset.card_image_of_injective, Finset.card_range]
    intro a b e
    exact Nat.cast_injective (R := ℝ) (Prod.ext_iff.1 e).1
  set O := S' \ L with hO
  have hOcard : O.card = n - k - 1 := by
    rw [hO, Finset.card_sdiff_of_subset hLS, hS', Finset.card_image_of_injective _ f.injective,
      hS, hLcard]
    omega
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ S' := by
    apply hLS; rw [hL]; exact Finset.mem_image.2 ⟨0, by simp, by simp⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ S' := by
    apply hLS; rw [hL]; exact Finset.mem_image.2 ⟨1, by simp; omega, by simp⟩
  have hk00 : ((k : ℝ), (0 : ℝ)) ∈ S' := by
    apply hLS; rw [hL]; exact Finset.mem_image.2 ⟨k, by simp, rfl⟩
  have pm : ∀ y ∈ O, y.2 = 1 ∨ y.2 = -1 := by
    intro y hy
    obtain ⟨hy, hyL⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have hxoff : det2 p q x ≠ 0 := by
      intro h0
      obtain ⟨i, hi, rfl⟩ := hon x hx h0
      apply hyL
      rw [fline, hL]
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_iff.2 hi), rfl⟩
    have h1 := hoff x hx hxoff
    have h2 : (f x).2 = det2 z (z.1 + v.1, z.2 + v.2) x / D := by
      rw [fapp]; simp only [det2]; congr 1; ring
    have : |(f x).2| = 1 := by rw [h2, abs_div, h1, hDu, div_self hu.ne']
    exact (abs_eq (zero_le_one' ℝ)).1 this
  have opposite : ∀ x z' : ℝ, (x, (1 : ℝ)) ∈ S' → (z', (-1 : ℝ)) ∈ S' → x + z' = k := by
    intro x z' hx hz
    have h1 := (bounds _ h00 _ hx _ hz).1
    have h2 := (bounds _ hk00 _ hx _ hz).1
    have e1 : det2 (0, 0) (x, 1) (z', -1) = -(x + z') := by simp [det2]; ring
    have e2 : det2 ((k : ℝ), 0) (x, 1) (z', -1) = 2 * k - (x + z') := by simp [det2]; ring
    rw [e1, abs_neg] at h1
    rw [e2] at h2
    have := (abs_le.1 h1).2
    have := (abs_le.1 h2).2
    linarith
  have hwO : ((0 : ℝ), (1 : ℝ)) ∈ O := by
    refine Finset.mem_sdiff.2 ⟨fw ▸ mem w hw, fun h0 => ?_⟩
    obtain ⟨i, _, e⟩ := Finset.mem_image.1 h0
    exact zero_ne_one (Prod.ext_iff.1 e).2
  have allone : ∀ y ∈ O, y.2 = 1 := by
    intro y hy
    rcases pm y hy with h1 | h1
    · exact h1
    exfalso
    obtain ⟨c, d⟩ := y
    simp only at h1
    subst h1
    have hmS : ∀ y ∈ O, y ∈ S' := fun y hy => (Finset.mem_sdiff.1 hy).1
    have hsub : O ⊆ {((0 : ℝ), (1 : ℝ)), ((k : ℝ), (-1 : ℝ))} := by
      intro y' hy'
      have hc : c = k := by
        have := opposite 0 c (hmS _ hwO) (hmS _ hy); linarith
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases pm y' hy' with h2 | h2
      · left
        have e : y' = (y'.1, 1) := Prod.ext rfl h2
        have := opposite y'.1 c (e ▸ hmS _ hy') (hmS _ hy)
        rw [e, show y'.1 = 0 by linarith]
      · right
        have e : y' = (y'.1, -1) := Prod.ext rfl h2
        have := opposite 0 y'.1 (hmS _ hwO) (e ▸ hmS _ hy')
        rw [e, show y'.1 = k by linarith]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  set X := O.image Prod.fst with hX
  have eta : ∀ y ∈ O, y = (y.1, 1) := fun y hy => Prod.ext rfl (allone y hy)
  have hXO : X.image (fun x => (x, (1 : ℝ))) = O := by
    rw [hX, Finset.image_image]
    calc O.image ((fun x => (x, (1 : ℝ))) ∘ Prod.fst) = O.image id :=
          Finset.image_congr fun y hy => (eta y hy).symm
      _ = O := Finset.image_id
  refine ⟨f, X, ?_, ?_, ?_⟩
  · have hinj : Function.Injective fun x : ℝ => (x, (1 : ℝ)) := fun a b e =>
      (Prod.ext_iff.1 e).1
    rw [← hOcard, ← hXO, Finset.card_image_of_injective X hinj]
  · intro x hx y hy hxy
    have hx' : (x, (1 : ℝ)) ∈ S' := by
      have : (x, (1 : ℝ)) ∈ O := hXO ▸ Finset.mem_image_of_mem _ hx
      exact (Finset.mem_sdiff.1 this).1
    have hy' : (y, (1 : ℝ)) ∈ S' := by
      have : (y, (1 : ℝ)) ∈ O := hXO ▸ Finset.mem_image_of_mem _ hy
      exact (Finset.mem_sdiff.1 this).1
    have e : det2 (0, 0) (x, 1) (y, 1) = -(y - x) := by simp [det2]
    have hb := bounds _ h00 _ hx' _ hy'
    rw [e, abs_neg, abs_of_pos (sub_pos.2 hxy)] at hb
    exact ⟨hb.2 (neg_ne_zero.2 (sub_pos.2 hxy).ne'), hb.1⟩
  · unfold rows
    rw [← hL, hXO, hO, Finset.union_sdiff_of_subset hLS]

end ErdosPurdyStrausAreas

import Conjectures.YanPengDisjointUnions.Splitting
import Conjectures.YanPengDisjointUnions.Avoid

/-!
# A small component of arbitrary structure
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengDisjointUnions

/-- The tilted sampling distribution. -/
theorem tilt {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {c₀ N P : ℝ} {w : V → ℝ}
    {E : Finset (Finset V)} (h : Cfg r N P w E) (hE : Est c₀ r N P w E) (hN : 0 < N) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v) ∧ ∑ v, y v = 1 ∧ (∀ v, y v ≤ 1 / N) ∧
      (∀ v, y v ≤ 2 / N * w v) ∧ MM univ w / N ≤ ∑ v, y v * (1 - w v ^ 2) := by
  have hM0 := hE.M0
  set v : V → ℝ := fun i => max 0 (w i * (2 - w i)) with hv
  have hv0 : ∀ i, 0 ≤ v i := fun i => le_max_left _ _
  have hv1 : ∀ i, v i ≤ 1 := fun i => max_le zero_le_one (by nlinarith [sq_nonneg (w i - 1)])
  have hv2 : ∀ i, v i ≤ 2 * w i := fun i =>
    max_le (by linarith [h.w0 i]) (by nlinarith [h.w0 i, sq_nonneg (w i)])
  have hv3 : ∀ i, w i + mm w i ≤ v i := fun i => by
    have := le_max_right 0 (w i * (2 - w i)); unfold mm; simp only [hv]; linarith
  set Z := ∑ i, v i with hZ
  have hZ1 : N ≤ Z := by
    have : ∑ i, (w i + mm w i) ≤ Z := sum_le_sum fun i _ => hv3 i
    rw [sum_add_distrib] at this
    have e1 : ∑ i, w i = N := h.sum
    have e2 : ∑ i, mm w i = MM univ w := rfl
    linarith
  have hZ2 : Z ≤ 2 * N := by
    rw [← h.sum]; unfold ss; rw [mul_sum]; exact sum_le_sum fun i _ => hv2 i
  have hZ0 : 0 < Z := by linarith
  have hZN : 1 / Z ≤ 1 / N := by gcongr
  refine ⟨fun i => 1 / Z * v i, fun i => mul_nonneg (by positivity) (hv0 i), ?_, ?_, ?_, ?_⟩
  · rw [← mul_sum, ← hZ]; field_simp
  · intro i
    calc 1 / Z * v i ≤ 1 / N * 1 := mul_le_mul hZN (hv1 i) (hv0 i) (by positivity)
      _ = _ := mul_one _
  · intro i
    calc 1 / Z * v i ≤ 1 / N * (2 * w i) := mul_le_mul hZN (hv2 i) (hv0 i) (by positivity)
      _ = _ := by ring
  · have e1 : ∀ i, 2 * mm w i ≤ v i * (1 - w i ^ 2) := by
      intro i
      simp only [hv]; unfold mm
      have h0 := h.w0 i
      rcases le_total (w i) 2 with h1 | h1
      · rw [max_eq_right (mul_nonneg h0 (by linarith))]
        have : w i * (2 - w i) * (1 - w i ^ 2) =
          2 * (w i * (1 - w i)) + (w i * (1 - w i)) ^ 2 := by ring
        rw [this]; linarith [sq_nonneg (w i * (1 - w i))]
      · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)), zero_mul]
        nlinarith
    have e2 : ∑ i, 1 / Z * v i * (1 - w i ^ 2) = 1 / Z * ∑ i, v i * (1 - w i ^ 2) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have e3 : 2 * MM univ w ≤ ∑ i, v i * (1 - w i ^ 2) := by
      unfold MM; rw [mul_sum]; exact sum_le_sum fun i _ => e1 i
    have e4 : 1 / (2 * N) ≤ 1 / Z := by gcongr
    have e5 : MM univ w / N = 1 / (2 * N) * (2 * MM univ w) := by field_simp
    rw [e2, e5]; gcongr

section Events

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V] {y : V → ℝ}

/-- Probability of a prescription of the values on `S`. -/
theorem ex_prescribe (hs : ∑ v, y v = 1) (S : Finset α) (g : α → V) :
    ex y (fun φ => if ∀ t ∈ S, φ t = g t then 1 else 0) = ∏ t ∈ S, y (g t) := by
  have h1 := ex_prod hs S (fun t v => if v = g t then (1 : ℝ) else 0)
  have h2 : (fun φ : α → V => ∏ t ∈ S, (if φ t = g t then (1 : ℝ) else 0)) =
      fun φ => if ∀ t ∈ S, φ t = g t then 1 else 0 := by
    funext φ; rw [prod_boole]; congr
  rw [h2] at h1
  rw [h1]
  exact prod_congr rfl fun t _ => by simp

/-- The probability that a fixed edge goes to a missing set, with one value prescribed. -/
theorem edge_event (hy : ∀ v, 0 ≤ y v) (hs : ∑ v, y v = 1) {r : ℕ} {E : Finset (Finset V)}
    (hE : ∀ f ∈ E, f.card = r) {e : Finset α} (he : e.card = r) {s : α} (hse : s ∈ e) (v : V) :
    ex y (fun φ => (if φ s = v then 1 else 0) * (if e.image φ ∈ E then 1 else 0)) ≤
      (r : ℝ) ^ r * (y v * ∑ f ∈ E.filter (fun f => v ∈ f), ∏ k ∈ f.erase v, y k) := by
  -- candidate placements for a given missing set
  set Gs : Finset V → Finset (α → V) := fun f =>
    (Fintype.piFinset (fun t : α => if t ∈ e then f else {v})).filter
      (fun g => e.image g = f) with hGs
  have hpt : ∀ φ : α → V, (if φ s = v then (1 : ℝ) else 0) * (if e.image φ ∈ E then 1 else 0) ≤
      ∑ f ∈ E.filter (fun f => v ∈ f), ∑ g ∈ Gs f, (if ∀ t ∈ e, φ t = g t then (1 : ℝ) else 0) := by
    intro φ
    have hnn : ∀ f ∈ E.filter (fun f => v ∈ f),
        0 ≤ ∑ g ∈ Gs f, (if ∀ t ∈ e, φ t = g t then (1 : ℝ) else 0) :=
      fun f _ => sum_nonneg fun g _ => by split_ifs <;> norm_num
    by_cases h1 : φ s = v
    · by_cases h2 : e.image φ ∈ E
      · simp only [h1, h2, ite_true, mul_one]
        have hf : e.image φ ∈ E.filter (fun f => v ∈ f) :=
          mem_filter.2 ⟨h2, h1 ▸ mem_image_of_mem φ hse⟩
        refine le_trans ?_ (single_le_sum hnn hf)
        set g : α → V := fun t => if t ∈ e then φ t else v with hg
        have hgφ : ∀ t ∈ e, φ t = g t := fun t ht => by simp [hg, ht]
        have hgG : g ∈ Gs (e.image φ) := by
          refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun t => ?_,
            image_congr fun t ht => (hgφ t ht).symm⟩
          by_cases ht : t ∈ e
          · simp only [hg, ht, ite_true]; exact mem_image_of_mem φ ht
          · simp [hg, ht]
        refine le_trans ?_ (single_le_sum (fun g _ => by split_ifs <;> norm_num) hgG)
        rw [ite_eq_left hgφ]
      · simp only [h2, ite_false, mul_zero]; exact sum_nonneg hnn
    · simp only [h1, ite_false, zero_mul]; exact sum_nonneg hnn
  refine (ex_mono hy hpt).trans ?_
  rw [ex_sum, mul_sum, mul_sum]
  refine sum_le_sum fun f hf => ?_
  rw [mem_filter] at hf
  rw [ex_sum, mul_prod_erase f y hf.2]
  have hval : ∀ g ∈ Gs f, ex y (fun φ => if ∀ t ∈ e, φ t = g t then (1 : ℝ) else 0) =
      ∏ k ∈ f, y k := by
    intro g hg
    have hgi := (mem_filter.1 hg).2
    have hinj : Set.InjOn g e := card_image_iff.1 (by rw [hgi, hE f hf.1, he])
    rw [ex_prescribe hs, ← hgi, prod_image hinj]
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
  have hcard : (Gs f).card ≤ r ^ r := by
    refine (card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset]
    have : ∀ t : α, (if t ∈ e then f else {v}).card = if t ∈ e then r else 1 := fun t => by
      split_ifs
      · exact hE f hf.1
      · simp
    rw [prod_congr rfl fun t _ => this t, prod_ite_mem, univ_inter, prod_const, he]
  have : 0 ≤ ∏ k ∈ f, y k := prod_nonneg fun k _ => hy k
  gcongr
  exact_mod_cast hcard

/-- The probability of a collision of two positions, with one value prescribed. -/
theorem pair_event (hy : ∀ v, 0 ≤ y v) (hs : ∑ v, y v = 1) {b : Finset α} (hb : b.card = 2)
    {s : α} (hsb : s ∈ b) (v : V) :
    ex y (fun φ => (if φ s = v then 1 else 0) * (if (b.image φ).card = 1 then 1 else 0)) ≤
      y v * y v := by
  have hpt : ∀ φ : α → V, (if φ s = v then (1 : ℝ) else 0) *
      (if (b.image φ).card = 1 then 1 else 0) ≤ if ∀ t ∈ b, φ t = (fun _ => v) t then 1 else 0 := by
    intro φ
    by_cases h1 : φ s = v
    · by_cases h2 : (b.image φ).card = 1
      · have h3 : ∀ t ∈ b, φ t = v := by
          obtain ⟨u, hu⟩ := card_eq_one.1 h2
          have h4 : ∀ t ∈ b, φ t = u := fun t ht =>
            mem_singleton.1 (hu ▸ mem_image_of_mem φ ht)
          intro t ht
          rw [h4 t ht, ← h4 s hsb, h1]
        rw [ite_eq_left h3, ite_eq_left h1, ite_eq_left h2, mul_one]
      · rw [ite_eq_right h2, mul_zero]; split_ifs <;> norm_num
    · rw [ite_eq_right h1, zero_mul]; split_ifs <;> norm_num
  refine (ex_mono hy hpt).trans (le_of_eq ?_)
  rw [ex_prescribe hs, prod_const, hb, sq]

theorem exists_pos_of_ex_pos (hy : ∀ v, 0 ≤ y v) {f : (α → V) → ℝ} (h : 0 < ex y f) :
    ∃ φ, 0 < f φ := by
  by_contra hc
  push Not at hc
  have : ex y f ≤ 0 := sum_nonpos fun φ _ =>
    mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun _ _ => hy _) (hc φ)
  linarith

/-- Two prescribed points in the image, under avoidance. -/
theorem pair_in_image {ι : Type*} [DecidableEq ι] {I : ι → (α → V) → ℝ} {supp : ι → Finset α}
    {F : Finset ι} {k : ℕ} {L ρ μ : ℝ} (h : Sparse y I supp F k L ρ) (hk : 2 ≤ k)
    (hμ : ∀ v, y v ≤ μ) {f : Finset V} (hf : f.card = 2) :
    ex y (fun φ => (if f ⊆ univ.image φ then 1 else 0) * av I F φ) ≤
      2 * ((Fintype.card α : ℝ) * μ) ^ 2 * ex y (av I F) := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hf
  have hA0 := (h.pos (Subset.refl F)).le
  have hμ0 : 0 ≤ μ := (h.y0 i).trans (hμ i)
  set D : α → α → (α → V) → ℝ := fun s t φ =>
    if s ≠ t ∧ φ s = i ∧ φ t = j then 1 else 0 with hD
  have hD0 : ∀ s t φ, 0 ≤ D s t φ := fun s t φ => by simp only [hD]; split_ifs <;> norm_num
  have hpt : ∀ φ : α → V, (if {i, j} ⊆ univ.image φ then (1 : ℝ) else 0) * av I F φ ≤
      ∑ s, ∑ t, D s t φ * av I F φ := by
    intro φ
    have hnn : ∀ s t, 0 ≤ D s t φ * av I F φ := fun s t => mul_nonneg (hD0 s t φ) (h.av0 F φ)
    by_cases h1 : {i, j} ⊆ univ.image φ
    · obtain ⟨s, -, hs⟩ := mem_image.1 (h1 (mem_insert_self i {j}))
      obtain ⟨t, -, ht⟩ := mem_image.1 (h1 (mem_insert_of_mem (mem_singleton_self j)))
      have hst : s ≠ t := fun h => hij (by rw [← hs, ← ht, h])
      have e1 : D s t φ = 1 := by simp only [hD]; rw [ite_eq_left ⟨hst, hs, ht⟩]
      rw [ite_eq_left h1]
      calc 1 * av I F φ = D s t φ * av I F φ := by rw [e1]
        _ ≤ ∑ t, D s t φ * av I F φ := single_le_sum (fun t _ => hnn s t) (mem_univ t)
        _ ≤ _ := single_le_sum (f := fun s => ∑ t, D s t φ * av I F φ)
          (fun s _ => sum_nonneg fun t _ => hnn s t) (mem_univ s)
    · rw [ite_eq_right h1, zero_mul]
      exact sum_nonneg fun s _ => sum_nonneg fun t _ => hnn s t
  refine (ex_mono h.y0 hpt).trans ?_
  rw [ex_sum]
  have hst : ∀ s t, ex y (fun φ => D s t φ * av I F φ) ≤ 2 * μ ^ 2 * ex y (av I F) := by
    intro s t
    have hcard : ({s, t} : Finset α).card ≤ k := (card_le_two).trans hk
    refine (h.double _ F rfl (Subset.refl F) {s, t} (D s t) hcard (hD0 s t) ?_).trans ?_
    · intro φ ψ hφ
      simp only [hD]
      rw [hφ s (mem_insert_self _ _), hφ t (mem_insert_of_mem (mem_singleton_self t))]
    · have : ex y (D s t) ≤ μ ^ 2 := by
        by_cases hst : s = t
        · have : D s t = fun _ => 0 := by funext φ; simp [hD, hst]
          rw [this]; unfold ex; simp; positivity
        · have e1 : D s t = fun φ => if ∀ u ∈ ({s, t} : Finset α),
              φ u = (fun u => if u = s then i else j) u then 1 else 0 := by
            funext φ
            simp only [hD, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ite_true]
            simp [hst, Ne.symm hst]
          rw [e1, ex_prescribe h.ysum, prod_pair hst, sq]
          exact mul_le_mul (hμ _) (hμ _) (h.y0 _) hμ0
      gcongr
  calc _ ≤ ∑ _s : α, ∑ _t : α, 2 * μ ^ 2 * ex y (av I F) := by
        refine sum_le_sum fun s _ => ?_
        rw [ex_sum]; exact sum_le_sum fun t _ => hst s t
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

end Events

set_option maxHeartbeats 1000000 in
/-- Placing a small pattern of small maximum degree so that the complement stays dense. -/
theorem place_small {r : ℕ} (hr : 3 ≤ r) {c₀ : ℝ} (hc₀ : 1 ≤ c₀) : ∃ ε N₀ : ℝ, 0 < ε ∧
    ∀ {α : Type*} [Fintype α] [DecidableEq α] {V : Type} [Fintype V] [DecidableEq V]
      (F : Finset (Finset α)) (N P : ℝ) (w : V → ℝ) (E : Finset (Finset V)) (p : ℝ),
      IsUniform r F → Cfg r N P w E → Est c₀ r N P w E → N₀ ≤ N →
      (Fintype.card α : ℝ) = p * N → 1 ≤ Fintype.card α → p ≤ ε →
      (∀ s, ((F.filter (fun e => s ∈ e)).card : ℝ) ≤ ε * N) →
      ∃ φ : α → V, Function.Injective φ ∧ (∀ e ∈ F, e.image φ ∉ E) ∧
        Dense r E (univ.image φ)ᶜ ((1 - p) * N) := by
  obtain ⟨c, p₀, hc, hp₀, hgain⟩ := gain_compl hr hc₀
  have hC := CC_ge hr
  set C := CC r
  have hC0 : 0 < C := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set κ : ℝ := (r : ℝ) ^ r * (2 ^ r * C * c₀) + 1 with hκ
  have hκ1 : 1 ≤ κ := by
    have : 0 ≤ (r : ℝ) ^ r * (2 ^ r * C * c₀) := by positivity
    linarith
  have hκ0 : 0 < κ := by linarith
  set c10 : ℝ := 16 * κ * (1 + C) * c₀ + 4 * C + c + 6 * c * c₀ + 8 * r * κ + 1 with hc10
  have hc100 : 0 < c10 := by positivity
  refine ⟨min p₀ (1 / (2 * c10)), 4 * κ, by positivity, ?_⟩
  intro α _ _ V _ _ F N P w E p hF h hE hN hα hα1 hp hdeg
  set ε := min p₀ (1 / (2 * c10)) with hε
  have hε0 : 0 < ε := by positivity
  have hεc : ε * c10 ≤ 1 / 2 := by
    have := min_le_right p₀ (1 / (2 * c10))
    rw [← hε, le_div_iff₀ (by positivity)] at this; linarith
  set M := MM univ w with hM
  have hM0 : 0 < M := hE.M0
  have hN0 : 0 < N := by linarith
  have hα1' : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast hα1
  have hpN : 1 ≤ p * N := by linarith
  have hp0 : 0 < p := pos_of_mul_pos_left (by linarith) hN0.le
  have hiN : 1 / N ≤ p := by rw [div_le_iff₀ hN0]; exact hpN
  have hell : ∀ e, 0 ≤ ell r N w e := fun e => ell_nonneg hr hN0 h.w0 e
  obtain ⟨y, y0, ys, y1, y2, y3⟩ := tilt h hE hN0
  -- the events
  set I : Finset α → (α → V) → ℝ := fun b φ => if b.card = 2 then
    (if (b.image φ).card = 1 then 1 else 0) else if b.image φ ∈ E then 1 else 0 with hI
  set T : Finset (Finset α) := powersetCard 2 univ ∪ F with hT
  have hTcard : ∀ b ∈ T, b.card = 2 ∨ (b.card = r ∧ b.card ≠ 2) := by
    intro b hb
    rcases mem_union.1 hb with h1 | h1
    · exact Or.inl (mem_powersetCard.1 h1).2
    · have := hF b h1; right; omega
  have hNr0 : 0 < N ^ (r - 2) := by positivity
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
  -- one-point conditional probabilities of the events
  have hmissN : ∀ v, y v * ∑ f ∈ E.filter (fun f => v ∈ f), ∏ k ∈ f.erase v, y k ≤
      y v * (2 ^ r * C * c₀ / N) := by
    intro v
    rcases (y0 v).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    have hwv : 0 < w v := by
      have := lt_of_lt_of_le h0 (y2 v)
      exact pos_of_mul_pos_right this (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have q0 : ∑ f ∈ E.filter (fun f => v ∈ f), ∏ k ∈ f.erase v, y k ≤
        (2 / N) ^ (r - 1) * ∑ f ∈ E.filter (fun f => v ∈ f), ∏ k ∈ f.erase v, w k := by
      rw [mul_sum]
      refine sum_le_sum fun f hf => ?_
      rw [mem_filter] at hf
      calc _ ≤ ∏ k ∈ f.erase v, (2 / N * w k) :=
            prod_le_prod₀ (fun k _ => y0 k) (fun k _ => y2 k)
        _ = _ := by rw [prod_mul_distrib, prod_const, card_erase_of_mem hf.2, h.card f hf.1]
    have q1 : DD r N w E v = r.factorial * w v *
        (∑ e ∈ E.filter (fun e => v ∈ e), ∏ k ∈ e.erase v, w k) / (C * N ^ (r - 2)) := by
      unfold DD coefAt
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun e he => ?_
      unfold ell; rw [← mul_prod_erase e w (mem_filter.1 he).2]
      ring
    have q2 := hE.d1 v
    rw [q1, div_le_iff₀ (by positivity)] at q2
    set SS := ∑ e ∈ E.filter (fun e => v ∈ e), ∏ k ∈ e.erase v, w k
    have hSS0 : 0 ≤ SS := sum_nonneg fun e _ => prod_nonneg fun k _ => h.w0 k
    have q3 : SS ≤ C * N ^ (r - 2) * c₀ := by
      have q4 : w v * (r.factorial * SS) ≤ w v * (C * N ^ (r - 2) * c₀) := by linarith
      have q5 := le_of_mul_le_mul_left q4 hwv
      have q6 : 1 * SS ≤ r.factorial * SS := by gcongr
      linarith
    have q7 : N ^ (r - 1) = N ^ (r - 2) * N := by rw [← pow_succ]; congr 1; omega
    calc _ ≤ (2 / N) ^ (r - 1) * SS := q0
      _ ≤ (2 / N) ^ (r - 1) * (C * N ^ (r - 2) * c₀) := by gcongr
      _ = 2 ^ (r - 1) * C * c₀ / N := by rw [div_pow, q7]; field_simp
      _ ≤ _ := by
          gcongr
          · exact one_le_two
          · omega
  have hv : ∀ b ∈ T, ∀ s ∈ b, ∀ v,
      ex y (fun φ => (if φ s = v then 1 else 0) * I b φ) ≤ κ / N * y v := by
    intro b hb s hs v
    rcases hTcard b hb with h1 | ⟨h1, h2⟩
    · simp only [hI, h1, ite_true]
      refine (pair_event y0 ys h1 hs v).trans ?_
      have : y v ≤ κ / N := (y1 v).trans (by gcongr)
      exact mul_le_mul_of_nonneg_right this (y0 v)
    · simp only [hI, h2, ite_false]
      refine (edge_event y0 ys h.card h1 hs v).trans ?_
      calc _ ≤ (r : ℝ) ^ r * (y v * (2 ^ r * C * c₀ / N)) := by gcongr ?_ * ?_; exact hmissN v
        _ = ((r : ℝ) ^ r * (2 ^ r * C * c₀)) / N * y v := by ring
        _ ≤ _ := by
            have := y0 v
            gcongr
            rw [hκ]; linarith
  have hεκ : 8 * r * (ε * κ) ≤ 1 := by
    have e1 : ε * c10 = 8 * r * (ε * κ) + ε * (16 * κ * (1 + C) * c₀ + 4 * C + c +
      6 * c * c₀ + 1) := by rw [hc10]; ring
    have : 0 ≤ ε * (16 * κ * (1 + C) * c₀ + 4 * C + c + 6 * c * c₀ + 1) := by positivity
    linarith
  have hI01 : ∀ b φ, I b φ = 0 ∨ I b φ = 1 := fun b φ => by
    simp only [hI]; split_ifs <;> simp
  have hsp : Sparse y I id T r (2 * ε * N) (κ / N) := by
    refine ⟨y0, ys, fun b φ => ?_, fun b φ => ?_, ?_, ?_, ?_, ?_, by positivity, ?_, ?_⟩
    · rcases hI01 b φ with h1 | h1 <;> rw [h1]; exact zero_le_one
    · rcases hI01 b φ with h1 | h1 <;> rw [h1]; exact zero_le_one
    · intro b φ ψ hφ
      have : b.image φ = b.image ψ := image_congr hφ
      simp only [hI]; rw [this]
    · intro b hb
      rcases hTcard b hb with h1 | ⟨h1, -⟩ <;> simp only [id] <;> omega
    · intro s
      have h1 : T.filter (fun b => s ∈ id b) ⊆
          univ.image (fun t : α => ({s, t} : Finset α)) ∪ F.filter (fun e => s ∈ e) := by
        intro b hb
        rw [mem_filter] at hb
        rcases mem_union.1 hb.1 with h2 | h2
        · obtain ⟨u, v, -, huv⟩ := card_eq_two.1 (mem_powersetCard.1 h2).2
          have hs : s ∈ b := hb.2
          refine mem_union_left _ (mem_image.2 ?_)
          rw [huv, mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact ⟨v, mem_univ _, huv.symm⟩
          · exact ⟨u, mem_univ _, by rw [huv, pair_comm]⟩
        · exact mem_union_right _ (mem_filter.2 ⟨h2, hb.2⟩)
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 : (univ.image (fun t : α => ({s, t} : Finset α))).card ≤ Fintype.card α :=
        card_image_le
      have h4 : ((T.filter (fun b => s ∈ id b)).card : ℝ) ≤
          Fintype.card α + ((F.filter (fun e => s ∈ e)).card : ℝ) := by exact_mod_cast h2.trans (by omega)
      have h5 := hdeg s
      have h6 : p * N ≤ ε * N := by gcongr
      linarith
    · intro b hb
      obtain ⟨s, hs⟩ : b.Nonempty := by
        rw [← card_pos]; rcases hTcard b hb with h1 | ⟨h1, -⟩ <;> omega
      have e1 : ex y (I b) = ∑ v, ex y (fun φ => (if φ s = v then 1 else 0) * I b φ) := by
        rw [← ex_sum]
        congr 1; funext φ; simp
      rw [e1]
      calc _ ≤ ∑ v, κ / N * y v := sum_le_sum fun v _ => hv b hb s hs v
        _ = κ / N := by rw [← mul_sum, ys, mul_one]
    · rw [div_le_iff₀ hN0]; linarith
    · have : 4 * (r : ℝ) * (2 * ε * N) * (κ / N) = 8 * r * (ε * κ) := by field_simp; ring
      rw [this]; exact hεκ
  set a₀ := ex y (av I T) with ha₀
  have ha0 : 0 < a₀ := hsp.pos (Subset.refl T)
  have hr1 : 1 ≤ r := by omega
  set θ : ℝ := 4 * (2 * ε * N) * (κ / N) with hθ
  have hθe : θ = 8 * (ε * κ) := by rw [hθ]; field_simp; ring
  have hθ0 : 0 ≤ θ := by rw [hθe]; positivity
  have hθ1 : θ ≤ 1 := by
    have : 1 * (8 * (ε * κ)) ≤ r * (8 * (ε * κ)) := by
      gcongr; exact_mod_cast hr1
    rw [hθe]; linarith
  have hlin : ∀ (s : α) (f : V → ℝ), |ex y (fun φ => f (φ s) * av I T φ) -
      (∑ v, y v * f v) * a₀| ≤ θ * ((∑ v, y v * |f v|) * a₀) := fun s f =>
    hsp.linear hr1 s (fun v b hb hs => hv b hb s hs v) f
  -- first moments
  have hU0 : 0 ≤ UU univ w := UU_nonneg _ _
  have hwm : ∀ v, y v * |1 - w v| ≤ 2 / N * |mm w v| := fun v => by
    calc _ ≤ 2 / N * w v * |1 - w v| := mul_le_mul_of_nonneg_right (y2 v) (abs_nonneg _)
      _ = _ := by unfold mm; rw [abs_mul, abs_of_nonneg (h.w0 v)]; ring
  have hUM : UU univ w ≤ c₀ * M := hE.U
  have m1 : ∑ v, y v * |1 - w v ^ 2| ≤ 2 * (1 + C) * (c₀ * M) / N := by
    calc _ ≤ ∑ v, 2 / N * (1 + C) * |mm w v| := by
          refine sum_le_sum fun v _ => ?_
          have q1 : |1 - w v ^ 2| = |1 - w v| * (1 + w v) := by
            rw [show 1 - w v ^ 2 = (1 - w v) * (1 + w v) by ring, abs_mul,
              abs_of_nonneg (by linarith [h.w0 v] : 0 ≤ 1 + w v)]
          have q2 := mul_le_mul (hwm v) (by linarith [h.wW v] : 1 + w v ≤ 1 + C)
            (by linarith [h.w0 v]) (by positivity)
          rw [q1]; linarith
      _ = 2 / N * (1 + C) * UU univ w := by unfold UU; rw [← mul_sum]
      _ ≤ 2 / N * (1 + C) * (c₀ * M) := by gcongr
      _ = _ := by ring
  have m2 : ∑ v, y v * (|mm w v| + |1 - w v|) ≤ 3 * (c₀ * M) / N := by
    calc _ ≤ ∑ v, 3 / N * |mm w v| := by
          refine sum_le_sum fun v _ => ?_
          have q1 := mul_le_mul_of_nonneg_right (y1 v) (abs_nonneg (mm w v))
          have q2 := hwm v
          have : 3 / N * |mm w v| = 1 / N * |mm w v| + 2 / N * |mm w v| := by ring
          rw [this]; linarith
      _ = 3 / N * UU univ w := by unfold UU; rw [← mul_sum]
      _ ≤ 3 / N * (c₀ * M) := by gcongr
      _ = _ := by ring
  -- the gain
  set g1 : V → ℝ := fun v => 1 - w v ^ 2 with hg1
  set g2 : V → ℝ := fun v => |mm w v| + |1 - w v| with hg2
  have hg2a : ∀ v, |g2 v| = g2 v := fun v => abs_of_nonneg (by positivity)
  have k1 : ∀ s : α, (M / N - θ * (2 * (1 + C) * (c₀ * M) / N)) * a₀ ≤
      ex y (fun φ => g1 (φ s) * av I T φ) := by
    intro s
    have q1 := (abs_le.1 (hlin s g1)).1
    have q2 := mul_le_mul_of_nonneg_right y3 ha0.le
    have q3 : θ * ((∑ v, y v * |g1 v|) * a₀) ≤ θ * ((2 * (1 + C) * (c₀ * M) / N) * a₀) := by gcongr
    change M / N * a₀ ≤ (∑ v, y v * g1 v) * a₀ at q2
    linarith
  have k2 : ∀ s : α, ex y (fun φ => g2 (φ s) * av I T φ) ≤ 2 * (3 * (c₀ * M) / N) * a₀ := by
    intro s
    have q1 := (abs_le.1 (hlin s g2)).2
    simp only [hg2a] at q1
    have q2 := mul_le_mul_of_nonneg_right m2 ha0.le
    change (∑ v, y v * g2 v) * a₀ ≤ _ at q2
    have q4 : 0 ≤ (∑ v, y v * g2 v) * a₀ :=
      mul_nonneg (sum_nonneg fun v _ => mul_nonneg (y0 v) (by positivity)) ha0.le
    have q3 := mul_le_mul_of_nonneg_right hθ1 q4
    linarith
  have k3 : ex y (fun φ => RR r N w E (ind (univ.image φ)) * av I T φ) ≤
      4 * C * (p ^ 2 * M) * a₀ := by
    have e1 : ∀ φ : α → V, RR r N w E (ind (univ.image φ)) * av I T φ =
        ∑ x ∈ E.sigma fun e => powersetCard 2 e, ell r N w x.1 *
          ((if x.2 ⊆ univ.image φ then 1 else 0) * av I T φ) := by
      intro φ
      unfold RR pol
      rw [sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [prod_ind]; ring
    rw [show (fun φ : α → V => RR r N w E (ind (univ.image φ)) * av I T φ) = _ from funext e1, ex_sum]
    have e2 : ∀ x ∈ E.sigma fun e => powersetCard 2 e, ex y (fun φ => ell r N w x.1 *
          ((if x.2 ⊆ univ.image φ then 1 else 0) * av I T φ)) ≤
        ell r N w x.1 * (2 * p ^ 2 * a₀) := by
      intro x hx
      rw [ex_smul]
      refine mul_le_mul_of_nonneg_left ?_ (hell _)
      have := pair_in_image hsp (by omega) y1 (mem_powersetCard.1 (mem_sigma.1 hx).2).2
      have e3 : (Fintype.card α : ℝ) * (1 / N) = p := by rw [hα]; field_simp
      rwa [e3] at this
    refine (sum_le_sum e2).trans ?_
    rw [sum_sigma]
    have e3 : ∀ e ∈ E, ∑ f ∈ powersetCard 2 e, ell r N w e * (2 * p ^ 2 * a₀) =
        C * (2 * p ^ 2 * a₀) * ell r N w e := by
      intro e he
      rw [sum_const, card_powersetCard, h.card e he, nsmul_eq_mul, Nat.cast_choose_two]
      simp only [C]; unfold CC; ring
    rw [sum_congr rfl e3, ← mul_sum, ← QQ_univ]
    calc _ ≤ C * (2 * p ^ 2 * a₀) * (2 * M) := by gcongr; exact hE.q
      _ = _ := by ring
  -- total expectation
  set gain : (α → V) → ℝ := fun φ => ∑ s, g1 (φ s) - RR r N w E (ind (univ.image φ)) -
    c * (p ^ 2 * M + (∑ s, g2 (φ s)) / N) with hgaind
  have hexp : ex y (fun φ => gain φ * av I T φ) = ∑ s, ex y (fun φ => g1 (φ s) * av I T φ) -
      ex y (fun φ => RR r N w E (ind (univ.image φ)) * av I T φ) -
      (c * (p ^ 2 * M) * a₀ + c / N * ∑ s, ex y (fun φ => g2 (φ s) * av I T φ)) := by
    rw [← ex_sum, ← ex_sum, ha₀, ← ex_smul, ← ex_smul, ← ex_add, ← ex_sub, ← ex_sub]
    congr 1; funext φ
    simp only [hgaind]
    rw [← sum_mul, ← sum_mul]; ring
  have hpos : 0 < ex y (fun φ => gain φ * av I T φ) := by
    rw [hexp]
    have s1 : (Fintype.card α : ℝ) * ((M / N - θ * (2 * (1 + C) * (c₀ * M) / N)) * a₀) ≤
        ∑ s : α, ex y (fun φ => g1 (φ s) * av I T φ) := by
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const]; exact sum_le_sum fun s _ => k1 s
    have s2 : ∑ s : α, ex y (fun φ => g2 (φ s) * av I T φ) ≤
        (Fintype.card α : ℝ) * (2 * (3 * (c₀ * M) / N) * a₀) := by
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const]; exact sum_le_sum fun s _ => k2 s
    have s3 : c / N * ∑ s : α, ex y (fun φ => g2 (φ s) * av I T φ) ≤
        6 * c * c₀ * (p * (p * M)) * a₀ := by
      calc _ ≤ c / N * ((Fintype.card α : ℝ) * (2 * (3 * (c₀ * M) / N) * a₀)) := by gcongr
        _ = 6 * c * c₀ * (1 / N * (p * M)) * a₀ := by rw [hα]; field_simp; ring
        _ ≤ _ := by gcongr
    have s4 : (Fintype.card α : ℝ) * ((M / N - θ * (2 * (1 + C) * (c₀ * M) / N)) * a₀) =
        (p * M - 16 * κ * (1 + C) * c₀ * (ε * (p * M))) * a₀ := by
      rw [hα, hθe]; field_simp; ring
    have hpM : 0 < p * M := by positivity
    have s5 : p ^ 2 * M ≤ ε * (p * M) := by
      have : p ^ 2 * M = p * (p * M) := by ring
      rw [this]; gcongr
    have s6 : (16 * κ * (1 + C) * c₀ + 4 * C + c + 6 * c * c₀) * (ε * (p * M)) ≤ 1 / 2 * (p * M) := by
      have e1 := mul_le_mul_of_nonneg_right hεc hpM.le
      have e2 : ε * c10 * (p * M) = (16 * κ * (1 + C) * c₀ + 4 * C + c + 6 * c * c₀) *
        (ε * (p * M)) + (8 * r * κ + 1) * (ε * (p * M)) := by rw [hc10]; ring
      have : 0 ≤ (8 * r * κ + 1) * (ε * (p * M)) := by positivity
      linarith
    have t1 : 4 * C * (p ^ 2 * M) * a₀ ≤ 4 * C * (ε * (p * M)) * a₀ := by gcongr
    have t2 : c * (p ^ 2 * M) * a₀ ≤ c * (ε * (p * M)) * a₀ := by gcongr
    have t3 : 6 * c * c₀ * (p * (p * M)) * a₀ ≤ 6 * c * c₀ * (ε * (p * M)) * a₀ := by gcongr
    have t4 := mul_le_mul_of_nonneg_right s6 ha0.le
    have t5 : 0 < p * M * a₀ := by positivity
    rw [s4] at s1
    linarith
  obtain ⟨φ, hφ⟩ := exists_pos_of_ex_pos y0 hpos
  have hav0 := hsp.av0 T φ
  have havp : av I T φ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hφ; exact lt_irrefl _ hφ
  have hgp : 0 < gain φ := pos_of_mul_pos_left hφ hav0
  have hIz : ∀ b ∈ T, I b φ = 0 := by
    intro b hb
    rcases hI01 b φ with h1 | h1
    · exact h1
    · exact absurd (prod_eq_zero hb (by rw [h1, sub_self])) havp
  have hinj : Function.Injective φ := by
    intro s t hst
    by_contra hne
    have h1 := hIz {s, t} (mem_union_left _ (mem_powersetCard.2 ⟨subset_univ _, card_pair hne⟩))
    simp only [hI, card_pair hne, ite_true] at h1
    rw [image_insert, image_singleton, hst, insert_eq_of_mem (mem_singleton_self _),
      card_singleton, ite_eq_left rfl] at h1
    exact one_ne_zero h1
  refine ⟨φ, hinj, ?_, ?_⟩
  · intro e he hmem
    have h1 := hIz e (mem_union_right _ he)
    have h2 : e.card ≠ 2 := by have := hF e he; omega
    simp only [hI, h2, hmem, ite_true, ite_false] at h1
    exact one_ne_zero h1
  · have hcard : (univ.image φ).card = Fintype.card α := by
      rw [card_image_of_injective _ hinj, card_univ]
    refine hgain N P w E (univ.image φ) p h hE (by rw [hcard]; exact hα) (by rw [hcard]; exact hα1)
      (hp.trans (min_le_left _ _)) ?_
    rw [sum_image fun a _ b _ hab => hinj hab, sum_image fun a _ b _ hab => hinj hab]
    exact hgp

end YanPengDisjointUnions

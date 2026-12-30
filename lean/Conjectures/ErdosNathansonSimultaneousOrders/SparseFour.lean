import Conjectures.ErdosNathansonSimultaneousOrders.ReservoirLemma

/-!
# The sparse-set requirements for `w ≥ 4`
-/

namespace ErdosNathansonSimultaneousOrders

open Filter Finset

/-- Short sums with repetitions are bounded once all short positive linear forms are. -/
lemma short_of_forms {w : ℕ} {R : Set ℕ} (hpos : ∀ x ∈ R, 0 < x)
    (h : ∀ j, 0 < j → j < w → ∀ c : Fin j → ℤ, (∀ i, c i ≠ 0) →
      ∃ B : ℕ, ∀ t : ℤ, ∀ F : Finset (Sol c t), (∀ s ∈ F, ∀ i, s.1 i ∈ R) → F.card ≤ B) :
    ∃ B : ℕ, ∀ j, 1 ≤ j → j < w → ∀ t : ℕ,
      {x : Fin j → ℕ | (∀ i, x i ∈ R) ∧ ∑ i, x i = t}.ncard ≤ B := by
  classical
  have main : ∀ j, 1 ≤ j → j < w → ∃ B : ℕ, ∀ t : ℕ,
      {x : Fin j → ℕ | (∀ i, x i ∈ R) ∧ ∑ i, x i = t}.ncard ≤ B := by
    intro j hj hjw
    -- the pattern of a tuple sends each position to a representative with the same value
    set rep : (Fin j → ℕ) → (Fin j → Fin j) := fun (x : Fin j → ℕ) (i : Fin j) =>
      (univ.filter fun l : Fin j => x l = x i).min' ⟨i, mem_filter.2 ⟨mem_univ _, rfl⟩⟩ with hrep
    have hval : ∀ (x : Fin j → ℕ) (i : Fin j), x (rep x i) = x i := fun x i =>
      (mem_filter.1 (min'_mem (univ.filter fun l : Fin j => x l = x i)
        ⟨i, mem_filter.2 ⟨mem_univ _, rfl⟩⟩)).2
    have hsame : ∀ (x : Fin j → ℕ) (i l : Fin j), x i = x l → rep x i = rep x l := by
      intro x i l h
      simp only [hrep]
      congr 1
      rw [h]
    have hfix : ∀ π : Fin j → Fin j, ∃ B : ℕ, ∀ t : ℕ, ∀ F : Finset (Fin j → ℕ),
        (∀ x ∈ F, rep x = π ∧ (∀ i, x i ∈ R) ∧ ∑ i, x i = t) → F.card ≤ B := by
      intro π
      set I := univ.image π with hI
      set e := I.orderEmbOfFin rfl with he
      set c : Fin I.card → ℤ := fun a => ((univ.filter fun i => π i = e a).card : ℤ) with hc
      have heI : ∀ a, e a ∈ I := fun a => I.orderEmbOfFin_mem rfl a
      have hc0 : ∀ a, c a ≠ 0 := by
        intro a
        obtain ⟨i, -, hi⟩ := mem_image.1 (heI a)
        have : (univ.filter fun i => π i = e a).Nonempty := ⟨i, by simp [hi]⟩
        have := card_pos.2 this
        simp only [hc]
        omega
      have hIpos : 0 < I.card := card_pos.2 ⟨π ⟨0, hj⟩, mem_image_of_mem _ (mem_univ _)⟩
      have hIw : I.card < w := lt_of_le_of_lt ((card_le_univ _).trans_eq (Fintype.card_fin _)) hjw
      obtain ⟨B, hB⟩ := h I.card hIpos hIw c hc0
      refine ⟨B, fun t F hF => ?_⟩
      rcases F.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
      · simp
      -- the values at the representatives determine the tuple
      have hrange : ∀ x ∈ F, ∀ i, ∃ a, e a = π i ∧ x (e a) = x i := by
        intro x hx i
        have : π i ∈ Set.range e := by
          rw [he, I.range_orderEmbOfFin rfl]
          exact mem_image_of_mem _ (mem_univ _)
        obtain ⟨a, ha⟩ := this
        refine ⟨a, ha, ?_⟩
        rw [ha, ← (hF x hx).1]
        exact hval x i
      have hinjv : ∀ x ∈ F, Function.Injective (x ∘ e) := by
        intro x hx a b hab
        have hr : ∀ a, rep x (e a) = e a := by
          intro a
          obtain ⟨i, -, hi⟩ := mem_image.1 (heI a)
          rw [← hi, ← (hF x hx).1]
          exact hsame x _ _ (hval x i)
        exact e.injective (by rw [← hr a, ← hr b]; exact hsame x _ _ hab)
      have hsum : ∀ x ∈ F, ∑ a, c a * ((x (e a) : ℕ) : ℤ) = (t : ℤ) := by
        intro x hx
        rw [← (hF x hx).2.2]
        push_cast
        rw [← sum_fiberwise_of_maps_to (s := univ) (t := I) (g := π)
          (fun i _ => mem_image_of_mem _ (mem_univ _)) (fun i => (x i : ℤ))]
        have hm : ∀ G : Fin j → ℤ, ∑ a, G (e a) = ∑ y ∈ I, G y := by
          intro G
          rw [← sum_image (g := e) (f := G) e.injective.injOn]
          exact sum_congr (I.image_orderEmbOfFin_univ rfl) fun _ _ => rfl
        rw [← hm]
        refine sum_congr rfl fun a _ => ?_
        have : ∀ i ∈ univ.filter (fun i => π i = e a), (x i : ℤ) = (x (e a) : ℤ) := by
          intro i hi
          have h1 := hval x i
          rw [(hF x hx).1, (mem_filter.1 hi).2] at h1
          rw [h1]
        have h2 := sum_congr rfl this
        rw [sum_const, nsmul_eq_mul] at h2
        exact h2.symm
      let g : (Fin j → ℕ) → Sol c (t : ℤ) := fun x =>
        if hx : x ∈ F then ⟨x ∘ e, hinjv x hx, fun a => hpos _ ((hF x hx).2.1 _), hsum x hx⟩
        else ⟨x0 ∘ e, hinjv x0 hx0, fun a => hpos _ ((hF x0 hx0).2.1 _), hsum x0 hx0⟩
      have hg : ∀ x ∈ F, (g x).1 = x ∘ e := fun x hx =>
        congrArg Subtype.val (dite_eq_left hx)
      have hginj : Set.InjOn g F := by
        intro x hx y hy hxy
        have h1 : x ∘ e = y ∘ e := by rw [← hg x hx, ← hg y hy, hxy]
        funext i
        obtain ⟨a, ha, hxa⟩ := hrange x hx i
        obtain ⟨b, hb, hyb⟩ := hrange y hy i
        have hab : a = b := e.injective (ha.trans hb.symm)
        subst hab
        rw [← hxa, ← hyb]
        exact congrFun h1 a
      rw [← card_image_of_injOn hginj]
      refine hB _ _ fun s hs i => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hs
      rw [hg x hx]
      exact (hF x hx).2.1 _
    choose B hB using hfix
    refine ⟨∑ π, B π, fun t => ?_⟩
    have hfin := finite_tuples_sum j t R
    rw [Set.ncard_eq_toFinset_card _ hfin]
    rw [card_eq_sum_card_fiberwise (f := rep) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_le_sum fun π _ => hB π t _ fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    rw [hfin.mem_toFinset] at h1
    exact ⟨h2, h1⟩
  have : ∀ j : Fin w, ∃ B : ℕ, 1 ≤ (j : ℕ) → ∀ t : ℕ,
      {x : Fin (j : ℕ) → ℕ | (∀ i, x i ∈ R) ∧ ∑ i, x i = t}.ncard ≤ B := by
    intro j
    by_cases hj : 1 ≤ (j : ℕ)
    · obtain ⟨B, hB⟩ := main j hj j.2
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose B hB using this
  refine ⟨∑ j, B j, fun j hj hjw t => (hB ⟨j, hjw⟩ hj t).trans ?_⟩
  exact single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (mem_univ _)

/-- The set of all primes. -/
def allPrimes : Set ℕ := {p | p.Prime}

/-- Sparse sets exist for `w ≥ 4`, with all primes admissible. -/
theorem exists_sparse_four {w : ℕ} (hw : 4 ≤ w) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 1 / (w : ℝ) < α ∧ α < 1 / ((w : ℝ) - 1) ∧ α < 1 / (w : ℝ) + ε ∧
      ∃ R : Set ℕ, Sparse w α allPrimes R := by
  have hw4 : (4 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < w := by linarith
  set t : ℝ := min (ε / 2) (1 / (2 * (w : ℝ) ^ 2)) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by positivity)
  have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htw : t * (2 * (w : ℝ) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set α : ℝ := 1 / (w : ℝ) + t with hα
  have hwα : (w : ℝ) * α = 1 + w * t := by rw [hα, mul_add, mul_one_div_cancel hw0.ne']
  have h1 : 1 < (w : ℝ) * α := by rw [hwα]; linarith [mul_pos hw0 ht0]
  have hsmall : (w : ℝ) * ((w : ℝ) - 1) * t < 1 := by nlinarith
  have h2 : ((w : ℝ) - 1) * α < 1 := by
    have : (w : ℝ) * (((w : ℝ) - 1) * α) < w * 1 := by
      have e : (w : ℝ) * (((w : ℝ) - 1) * α) = ((w : ℝ) - 1) * (w * α) := by ring
      rw [e, hwα]; nlinarith
    exact lt_of_mul_lt_mul_left this hw0.le
  have h3 : ((w : ℝ) + 3) * α < 2 := by
    have : (w : ℝ) * (((w : ℝ) + 3) * α) < w * 2 := by
      have e : (w : ℝ) * (((w : ℝ) + 3) * α) = ((w : ℝ) + 3) * (w * α) := by ring
      have h4 : ((w : ℝ) + 3) * w * t < w - 3 := by
        have h5 : ((w : ℝ) + 3) * w ≤ 2 * (w : ℝ) ^ 2 := by nlinarith
        have h6 : ((w : ℝ) + 3) * w * t ≤ 1 := by
          refine le_trans (mul_le_mul_of_nonneg_right h5 ht0.le) ?_
          rw [mul_comm]; exact htw
        rcases eq_or_lt_of_le h6 with h7 | h7
        · have h8 : ((w : ℝ) + 3) * w < 2 * (w : ℝ) ^ 2 := by nlinarith
          have h9 := mul_lt_mul_of_pos_right h8 ht0
          linarith
        · linarith
      rw [e, hwα]; nlinarith
    exact lt_of_mul_lt_mul_left this hw0.le
  refine ⟨α, by rw [hα]; linarith, ?_, by rw [hα]; linarith, ?_⟩
  · rw [lt_div_iff₀ (by linarith), mul_comm]; exact h2
  obtain ⟨R, -, hpos, hsidon, hgrowth, hforms, hmany⟩ := reservoir_lemma hw h1
    (by rwa [Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one])
    (by push_cast; exact h3)
  refine ⟨R, hpos, hgrowth, hsidon, short_of_forms hpos (fun j hj hjw c hc =>
    (hforms j hj hjw c hc).1), fun q hq r C => ?_⟩
  have hlog : ∀ᶠ z : ℕ in atTop, (3 * C : ℝ) ≤ Real.log z :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hmany q hq.1 r, hlog, eventually_le_log_sq 0] with z hz hl h0 hmod
  obtain ⟨F, hcard, hF⟩ := hz hmod
  refine ⟨F, le_trans ?_ hcard, fun x hx => (hF.1 x hx).1, hF.2⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), pow_succ (Real.log z) 2]
  have := mul_le_mul_of_nonneg_left hl h0
  linarith

end ErdosNathansonSimultaneousOrders

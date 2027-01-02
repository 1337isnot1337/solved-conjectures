import Conjectures.Erdos813LocalTriangle.Improve
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The degree bound for good graphs

The written proof iterates the improvement step with parameters `B = 2^(k-1), ..., 2, 1`. Here `B`
is read off from the current value of `H`, and the iteration is replaced by choosing a selection
that minimizes the number of deletions minus a multiple of `H^(-1/48)`.
-/

open Finset Classical

noncomputable section

namespace Erdos813LocalTriangle

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A : ℕ}

omit [Fintype V] in
lemma tt_mono {X Y : V → Finset V} (h : ∀ u, Y u ⊆ X u) (u w : V) : tt Y u w ≤ tt X u w :=
  card_le_card (inter_subset_inter (h u) (h w))

lemma TT_mono (G : SimpleGraph V) {X Y : V → Finset V} (h : ∀ u, Y u ⊆ X u) : TT G Y ≤ TT G X :=
  sum_le_sum fun u _ => sum_le_sum fun w _ => Nat.pow_le_pow_left (tt_mono h u w) 2

lemma LL_mono (G : SimpleGraph V) {X Y : V → Finset V} (h : ∀ u, Y u ⊆ X u) (u z : V) :
    LL G Y u z ≤ LL G X u z := by
  unfold LL
  refine (sum_le_sum fun w _ => tt_mono h u w).trans (sum_le_sum_of_subset fun w hw => ?_)
  obtain ⟨h1, h2⟩ := mem_filter.1 hw
  exact mem_filter.2 ⟨h1, h w h2⟩

/-- The weights sum to the square sum. -/
lemma sum_LL (G : SimpleGraph V) (X : V → Finset V) : ∑ u, ∑ z ∈ X u, LL G X u z = TT G X := by
  refine sum_congr rfl fun u _ => ?_
  simp only [LL, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, pow_two]
  congr 2

/-- Markov's inequality for deleting selected neighbors. -/
lemma markov (X : V → Finset V) (f : V → V → ℕ) (D : ℕ) (d E : ℝ) (hd : d ≤ D + 1)
    (hE : ((∑ u, ∑ z ∈ X u, f u z : ℕ) : ℝ) ≤ E) :
    ((∑ u, #((X u).filter fun z => ¬ f u z ≤ D) : ℕ) : ℝ) * d ≤ E := by
  refine le_trans ?_ hE
  push_cast
  rw [sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun u hu => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _)
  have := not_le.1 (mem_filter.1 hu).2
  have h2 : (D : ℝ) + 1 ≤ f v u := by exact_mod_cast this
  exact hd.trans h2

/-- One step of Section 4: trimming, expansion and the improvement (13). -/
theorem Good.step (h : Good G A) {X : V → Finset V} (hX : ∀ u, X u ⊆ nb G u) {q g N : ℝ}
    (hq : 2 ≤ q) (hg : 1 ≤ g) (hgq : g ^ 48 ≤ 2 * q ^ 14) (hA : (A : ℝ) = q ^ 8)
    (hN : N = Fintype.card V) (hN0 : 0 < N) (hT : (TT G X : ℝ) ≤ N * (q ^ 18 * g ^ 48))
    (hM : (MM G X : ℝ) ≤ N * (q ^ 14 * g ^ 48)) :
    ∃ (X' : V → Finset V) (p : ℕ), (∀ u, X' u ⊆ X u) ∧ q ^ 3 / g ≤ p ∧
      (∀ u, Expands G p (X' u)) ∧
      ((∑ u, #(X u \ X' u) : ℕ) : ℝ) ≤ 5 * (N * q ^ 11 / g) ∧
      (TT G X' : ℝ) ≤ N * (10 ^ 7 * (q ^ 18 * g ^ 47)) ∧
      (MM G X' : ℝ) ≤ N * (10 ^ 7 * (q ^ 14 * g ^ 47)) := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hg0 : 0 < g := by linarith
  have hgq3 : 1 ≤ q ^ 3 / g := by
    rw [le_div_iff₀ hg0, one_mul]
    refine le_of_pow_le_pow_left₀ (n := 48) (by norm_num) (by positivity) ?_
    calc g ^ 48 ≤ 2 * q ^ 14 := hgq
      _ ≤ q * q ^ 14 := by gcongr
      _ = q ^ 15 := by ring
      _ ≤ q ^ 144 := pow_le_pow_right₀ hq1 (by norm_num)
      _ = _ := by ring
  set d := q ^ 3 * g ^ 49 with hd
  set l := q ^ 7 * g ^ 49 with hl
  have hd1 : 1 ≤ d := by
    have : (1 : ℝ) * 1 ≤ d := by rw [hd]; gcongr <;> exact one_le_pow₀ ‹_›
    linarith
  set D := ⌊d⌋₊ with hD
  set L := ⌊l⌋₊ with hL
  set p := ⌈q ^ 3 / g⌉₊ with hp
  have hp2 : (p : ℝ) ≤ q ^ 3 / g + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  let X₀ : V → Finset V := fun u => (X u).filter fun z => #(X u ∩ nb G z) ≤ D ∧ LL G X u z ≤ L
  have hex : ∀ u, ∃ Y ⊆ X₀ u, Expands G p Y ∧ #(X₀ u \ Y) ≤ (p + 1) * A :=
    fun u => exists_expands G p A (X₀ u) h.ind
  choose X' hs he hc using hex
  have hsX : ∀ u, X' u ⊆ X u := fun u => (hs u).trans (filter_subset _ _)
  have hX' : ∀ u, X' u ⊆ nb G u := fun u => (hsX u).trans (hX u)
  have hT' : (TT G X' : ℝ) ≤ N * (q ^ 18 * g ^ 48) :=
    (by exact_mod_cast TT_mono G hsX : (TT G X' : ℝ) ≤ TT G X).trans hT
  have hpl : q ^ 3 / g ≤ p := Nat.le_ceil _
  have hTT := h.improve_TT hX' he (D := D) (L := L) (Nat.le_floor (by exact_mod_cast hd1))
    (fun u z hz => (card_le_card (inter_subset_inter_right (hsX u))).trans
      (mem_filter.1 (hs u hz)).2.1)
    (fun u z hz => (LL_mono G hsX u z).trans (mem_filter.1 (hs u hz)).2.2)
    hq1 hg hgq hA hN hN0 hpl (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) hT'
  refine ⟨X', p, hsX, hpl, he, ?_, hTT, h.improve_MM hX' he hq1 hg hA hN hN0 hpl hTT⟩
  set F₁ : ℕ := ∑ u, #((X u).filter fun z => ¬ #(X u ∩ nb G z) ≤ D) with hF₁
  set F₂ : ℕ := ∑ u, #((X u).filter fun z => ¬ LL G X u z ≤ L) with hF₂
  have h1 : (F₁ : ℝ) ≤ N * q ^ 11 / g := by
    have := markov X (fun u z => #(X u ∩ nb G z)) D d (N * (q ^ 14 * g ^ 48)) (Nat.lt_floor_add_one d).le hM
    refine le_of_mul_le_mul_right (this.trans (le_of_eq ?_)) (by positivity : 0 < d)
    rw [hd]; field_simp
  have h2 : (F₂ : ℝ) ≤ N * q ^ 11 / g := by
    have := markov X (LL G X) L l (N * (q ^ 18 * g ^ 48)) (Nat.lt_floor_add_one l).le (by rw [sum_LL]; exact hT)
    refine le_of_mul_le_mul_right (this.trans (le_of_eq ?_)) (by positivity : 0 < l)
    rw [hl]; field_simp
  have h3 : ∑ u, #(X u \ X' u) ≤ F₁ + F₂ + Fintype.card V * ((p + 1) * A) := by
    rw [hF₁, hF₂, ← card_univ, ← smul_eq_mul (#univ), ← sum_const, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    refine le_trans (card_le_card fun z hz => ?_) ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (hc u)))
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
    by_cases c1 : #(X u ∩ nb G z) ≤ D
    · by_cases c2 : LL G X u z ≤ L
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_filter.2 ⟨h1, c1, c2⟩, h2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨h1, c2⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨h1, c1⟩))
  have h4 : ((∑ u, #(X u \ X' u) : ℕ) : ℝ) ≤ F₁ + F₂ + N * ((p + 1) * (A : ℝ)) := by
    rw [hN]; exact_mod_cast h3
  have h5 : N * ((p + 1) * (A : ℝ)) ≤ 3 * (N * q ^ 11 / g) := by
    calc N * ((p + 1) * (A : ℝ)) ≤ N * ((3 * (q ^ 3 / g)) * q ^ 8) := by
          rw [hA]; gcongr; linarith
      _ = _ := by ring
  linarith

/-- The threshold for the parameter `g`. -/
def threshold : ℝ := 2 ^ 48 * 10 ^ 7

/-- The constant in the degree bound. -/
def degreeConst : ℝ := 10 + 10 ^ 7 * threshold ^ 48

theorem Good.degree_sum (h : Good G A) {q N : ℝ} (hq : 2 ≤ q) (hA : (A : ℝ) = q ^ 8)
    (hN : N = Fintype.card V) (hN0 : 0 < N) :
    ((∑ u, #(nb G u) : ℕ) : ℝ) ≤ degreeConst * (N * q ^ 11) := by
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  let H : (V → Finset V) → ℝ := fun X =>
    max 1 (max (TT G X / (N * q ^ 18)) (MM G X / (N * q ^ 14)))
  let γ : (V → Finset V) → ℝ := fun X => H X ^ ((48 : ℕ) : ℝ)⁻¹
  have hH1 : ∀ X, 1 ≤ H X := fun X => le_max_left _ _
  have hγ1 : ∀ X, 1 ≤ γ X := fun X => Real.one_le_rpow (hH1 X) (by positivity)
  have hγH : ∀ X, γ X ^ 48 = H X := fun X =>
    Real.rpow_inv_natCast_pow (by linarith [hH1 X]) (by norm_num)
  have hT : ∀ X, (TT G X : ℝ) ≤ N * (q ^ 18 * γ X ^ 48) := by
    intro X
    have : TT G X / (N * q ^ 18) ≤ H X := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)] at this
    rw [hγH]; linarith
  have hM : ∀ X, (MM G X : ℝ) ≤ N * (q ^ 14 * γ X ^ 48) := by
    intro X
    have : MM G X / (N * q ^ 14) ≤ H X := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)] at this
    rw [hγH]; linarith
  have hnb2 : ∀ u, #(nb G u) ≤ 2 * A ^ 2 := fun u => (h.card_nb u).trans (by
    have := Nat.le_self_pow two_ne_zero A; nlinarith)
  have hHq : ∀ X : V → Finset V, (∀ u, X u ⊆ nb G u) → γ X ^ 48 ≤ 2 * q ^ 14 := by
    intro X hX
    have h1 : TT G X ≤ Fintype.card V * (2 * A ^ 2 * A ^ 2) := by
      rw [← card_univ, ← smul_eq_mul (#univ), ← sum_const]
      refine sum_le_sum fun u _ => ?_
      refine (sum_le_card_nsmul _ _ (A ^ 2) fun w hw => ?_).trans ?_
      · exact Nat.pow_le_pow_left ((card_le_card (inter_subset_inter (hX u) (hX w))).trans
          (h.common (mem_nb.1 hw))) 2
      · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hnb2 u)
    have h2 : MM G X ≤ Fintype.card V * (2 * A ^ 2 * A) := by
      rw [← card_univ, ← smul_eq_mul (#univ), ← sum_const]
      refine sum_le_sum fun u _ => ?_
      refine (sum_le_card_nsmul _ _ A fun w hw => ?_).trans ?_
      · exact (card_le_card (inter_subset_inter_right (hX u))).trans
          (h.common (mem_nb.1 (hX u hw)))
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card (hX u)).trans (hnb2 u))
    have h1' : (TT G X : ℝ) ≤ N * (2 * (A : ℝ) ^ 2 * (A : ℝ) ^ 2) := by
      rw [hN]; exact_mod_cast h1
    have h2' : (MM G X : ℝ) ≤ N * (2 * (A : ℝ) ^ 2 * A) := by rw [hN]; exact_mod_cast h2
    rw [hA] at h1' h2'
    rw [hγH]
    have hq14 : 1 ≤ q ^ 14 := one_le_pow₀ hq1
    refine max_le (by linarith) (max_le ?_ ?_)
    · rw [div_le_iff₀ (by positivity)]
      exact h1'.trans (le_of_eq (by ring))
    · rw [div_le_iff₀ (by positivity)]
      calc (MM G X : ℝ) ≤ _ := h2'
        _ = N * (2 * q ^ 24) := by ring
        _ ≤ N * (2 * q ^ 28) := by gcongr; norm_num
        _ = _ := by ring
  let del : (V → Finset V) → ℝ := fun X => ((∑ u, #(nb G u \ X u) : ℕ) : ℝ)
  let Φ : (V → Finset V) → ℝ := fun X => del X - 5 * (N * q ^ 11 / γ X)
  obtain ⟨X, hXm, hmin⟩ := exists_min_image
    (univ.filter fun X : V → Finset V => ∀ u, X u ⊆ nb G u) Φ
    ⟨nb G, mem_filter.2 ⟨mem_univ _, fun _ => Subset.rfl⟩⟩
  have hX := (mem_filter.1 hXm).2
  have hγ0 : ∀ X, 0 < γ X := fun X => by linarith [hγ1 X]
  obtain ⟨X', p, hs, hp, he, hdel, hT', hM'⟩ :=
    h.step hX hq (hγ1 X) (hHq X hX) hA hN hN0 (hT X) (hM X)
  have hdX' : del X' ≤ del X + 5 * (N * q ^ 11 / γ X) := by
    have : ∑ u, #(nb G u \ X' u) ≤ ∑ u, #(nb G u \ X u) + ∑ u, #(X u \ X' u) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun u _ => (card_le_card fun z hz => ?_).trans (card_union_le _ _)
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
      by_cases h3 : z ∈ X u
      · exact mem_union_right _ (mem_sdiff.2 ⟨h3, h2⟩)
      · exact mem_union_left _ (mem_sdiff.2 ⟨h1, h3⟩)
    have h2 : del X' ≤ del X + ((∑ u, #(X u \ X' u) : ℕ) : ℝ) := by
      simp only [del]; exact_mod_cast this
    linarith
  have hsmall : γ X ≤ threshold := by
    by_contra hc
    rw [not_le, threshold] at hc
    have hg0 := hγ0 X
    have h1 : γ X' ^ 48 ≤ 10 ^ 7 * γ X ^ 47 := by
      rw [hγH]
      have : 1 ≤ γ X ^ 47 := one_le_pow₀ (hγ1 X)
      refine max_le (by linarith) (max_le ?_ ?_)
      · rw [div_le_iff₀ (by positivity)]; exact hT'.trans (le_of_eq (by ring))
      · rw [div_le_iff₀ (by positivity)]; exact hM'.trans (le_of_eq (by ring))
    have h2 : γ X' < γ X / 2 := by
      refine lt_of_pow_lt_pow_left₀ 48 (by positivity) (h1.trans_lt ?_)
      calc 10 ^ 7 * γ X ^ 47 = (2 ^ 48 * 10 ^ 7) * (γ X ^ 47 / 2 ^ 48) := by ring
        _ < γ X * (γ X ^ 47 / 2 ^ 48) := by gcongr
        _ = _ := by ring
    have h3 : N * q ^ 11 / (γ X / 2) < N * q ^ 11 / γ X' :=
      div_lt_div_of_pos_left (by positivity) (hγ0 X') h2
    have h4 : N * q ^ 11 / (γ X / 2) = 2 * (N * q ^ 11 / γ X) := by field_simp
    have h5 := hmin X' (mem_filter.2 ⟨mem_univ _, fun u => (hs u).trans (hX u)⟩)
    simp only [Φ] at h5
    linarith
  have hQ : 0 ≤ N * q ^ 11 := by positivity
  have hdle : ∀ X, N * q ^ 11 / γ X ≤ N * q ^ 11 := fun X => div_le_self hQ (hγ1 X)
  have hdelX : del X ≤ 5 * (N * q ^ 11) := by
    have h5 := hmin (nb G) (mem_filter.2 ⟨mem_univ _, fun u => Subset.rfl⟩)
    have h6 : del (nb G) = 0 := by simp [del]
    have h7 : 0 ≤ N * q ^ 11 / γ (nb G) := div_nonneg hQ (hγ0 _).le
    simp only [Φ] at h5
    rw [h6] at h5
    linarith [hdle X]
  have hlast : ((∑ u, #(X' u) : ℕ) : ℝ) ≤ 10 ^ 7 * threshold ^ 48 * (N * q ^ 11) := by
    have hg0 := hγ0 X
    have h1 : p * ∑ u, #(X' u) ≤ MM G X' := by
      rw [mul_sum]; exact sum_le_sum fun u _ => (he u).card_le
    have h2 : (p : ℝ) * ((∑ u, #(X' u) : ℕ) : ℝ) ≤ MM G X' := by exact_mod_cast h1
    have key : q ^ 3 / γ X * ((∑ u, #(X' u) : ℕ) : ℝ) ≤
        q ^ 3 / γ X * (10 ^ 7 * γ X ^ 48 * (N * q ^ 11)) := by
      calc _ ≤ (p : ℝ) * ((∑ u, #(X' u) : ℕ) : ℝ) := by gcongr
        _ ≤ _ := h2
        _ ≤ _ := hM'
        _ = _ := by field_simp
    refine (le_of_mul_le_mul_left key (by positivity)).trans ?_
    gcongr
  have hsum : ((∑ u, #(nb G u) : ℕ) : ℝ) ≤ del X' + ((∑ u, #(X' u) : ℕ) : ℝ) := by
    have : ∑ u, #(nb G u) = ∑ u, #(nb G u \ X' u) + ∑ u, #(X' u) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ => (card_sdiff_add_card_eq_card ((hs u).trans (hX u))).symm
    simp only [del]
    exact_mod_cast this.le
  rw [degreeConst]
  linarith [hdle X]

end Erdos813LocalTriangle

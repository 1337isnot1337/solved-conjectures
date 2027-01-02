import Conjectures.Erdos813LocalTriangle.Select

/-!
# The mixed count across all scales
-/

open Finset Classical

noncomputable section

namespace Erdos813LocalTriangle

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A : ℕ}

/-- Equation (9) summed over the centers. -/
theorem Good.long_sum (h : Good G A) {X : V → Finset V} {p D : ℕ} (hX : ∀ u, X u ⊆ nb G u)
    (hp : ∀ u, Expands G p (X u)) (hp1 : 1 ≤ p) (hD : 1 ≤ D)
    (hdeg : ∀ u, ∀ z ∈ X u, #(X u ∩ nb G z) ≤ D) {N a d : ℝ} (hN : N = Fintype.card V)
    (ha : 0 < a) (hap : a ≤ p) (hd : (D : ℝ) ≤ d) :
    ((∑ v, ∑ u ∈ nb G v, if 4 * A < p * #(X u ∩ nb G v) then #(X u ∩ nb G v) ^ 2 else 0 : ℕ) : ℝ) ≤
      N * (10 ^ 5 * (A : ℝ) ^ 2 * d / a) := by
  have h1 : p * ∑ v, ∑ u ∈ nb G v, (if 4 * A < p * #(X u ∩ nb G v) then #(X u ∩ nb G v) ^ 2 else 0) ≤
      Fintype.card V * (10 ^ 5 * A ^ 2 * D) := by
    rw [mul_sum, ← card_univ, ← smul_eq_mul (#univ), ← sum_const]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_filter]
    exact h.long_rows hX hp hp1 hD hdeg v _ (filter_subset _ _) (fun u => X u ∩ nb G v)
      (fun _ _ => Subset.rfl) fun u hu => (mem_filter.1 hu).2
  set T := ∑ v, ∑ u ∈ nb G v, (if 4 * A < p * #(X u ∩ nb G v) then #(X u ∩ nb G v) ^ 2 else 0)
  have h2 : (p : ℝ) * T ≤ N * (10 ^ 5 * (A : ℝ) ^ 2 * D) := by rw [hN]; exact_mod_cast h1
  have hN0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  rw [mul_div_assoc', le_div_iff₀ ha]
  calc (T : ℝ) * a ≤ T * p := by gcongr
    _ = p * T := mul_comm _ _
    _ ≤ _ := h2
    _ ≤ _ := by gcongr

theorem sum_half_le (J : ℕ) : ∑ j ∈ range J, (1 : ℝ) / 2 ^ j ≤ 2 := by
  have : ∑ j ∈ range J, (1 : ℝ) / 2 ^ j = 2 - 2 / 2 ^ J := by
    induction J with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; field_simp; ring
  rw [this]
  have : (0 : ℝ) ≤ 2 / 2 ^ J := by positivity
  linarith

/-- Exchanging the order of an ordered pair. -/
theorem sum_swap (G : SimpleGraph V) (f : V → V → ℕ) :
    ∑ v, ∑ u ∈ nb G v, f u v = ∑ u, ∑ v ∈ nb G u, f u v :=
  sum_comm' fun v u => by simpa using G.adj_comm v u

/-- The size of `Y u ∩ N(w)` when it exceeds `4 A / r`, and zero otherwise. -/
def cut (G : SimpleGraph V) (Y : V → Finset V) (r A : ℕ) (u w : V) : ℕ :=
  if 4 * A < r * #(Y u ∩ nb G w) then #(Y u ∩ nb G w) else 0

/-- Splitting the mixed count at one scale by the size of `Y u ∩ N(w)`. -/
theorem mixed_split (G : SimpleGraph V) (X Y : V → Finset V) (p r A : ℕ) (hp0 : (0 : ℝ) < p)
    (hr0 : (0 : ℝ) < r) :
    ((∑ u, ∑ w ∈ nb G u,
      if p * tt X u w ≤ 4 * A then tt X u w ^ 2 * #(Y u ∩ nb G w) else 0 : ℕ) : ℝ) ≤
      4 * A / r * TT G X + 4 * A / p * (∑ u, ∑ w ∈ nb G u, tt X u w * cut G Y r A u w : ℕ) := by
  have hpt : ∀ u w, ((if p * tt X u w ≤ 4 * A then tt X u w ^ 2 * #(Y u ∩ nb G w) else 0 : ℕ) : ℝ) ≤
      4 * A / r * (tt X u w : ℝ) ^ 2 + 4 * A / p * (tt X u w * cut G Y r A u w : ℕ) := by
    intro u w
    split_ifs with hc
    · have hc' : (tt X u w : ℝ) ≤ 4 * A / p := by
        rw [le_div_iff₀ hp0, mul_comm]; exact_mod_cast hc
      by_cases hb : 4 * A < r * #(Y u ∩ nb G w)
      · have e : cut G Y r A u w = #(Y u ∩ nb G w) := by simp [cut, hb]
        rw [e]; push_cast
        have : (tt X u w : ℝ) ^ 2 * #(Y u ∩ nb G w) ≤ 4 * A / p * (tt X u w * #(Y u ∩ nb G w)) := by
          rw [pow_two, mul_assoc]; gcongr
        have : 0 ≤ 4 * A / r * (tt X u w : ℝ) ^ 2 := by positivity
        linarith
      · have hb' : (#(Y u ∩ nb G w) : ℝ) ≤ 4 * A / r := by
          rw [le_div_iff₀ hr0, mul_comm]; exact_mod_cast not_lt.1 hb
        push_cast
        have : (tt X u w : ℝ) ^ 2 * #(Y u ∩ nb G w) ≤ 4 * A / r * (tt X u w : ℝ) ^ 2 := by
          rw [mul_comm]; gcongr
        have : (0 : ℝ) ≤ 4 * A / p * (tt X u w * cut G Y r A u w) := by positivity
        linarith
    · push_cast; positivity
  rw [TT, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have := hpt u w
  push_cast at this ⊢
  exact this

/-- Equation (9) for the second selection. -/
theorem Good.cut_sq (h : Good G A) {Y : V → Finset V} (hY : ∀ u, Y u ⊆ nb G u) {r D : ℕ}
    (hYe : ∀ u, Expands G r (Y u)) (hD : 1 ≤ D) (hdeg : ∀ u, ∀ z ∈ Y u, #(Y u ∩ nb G z) ≤ D)
    {q g μ N : ℝ} (hq : 1 ≤ q) (hμ : 1 ≤ μ) (hA : (A : ℝ) = q ^ 8)
    (hN : N = Fintype.card V) (hr : q ^ 2 * μ ^ 11 ≤ r) (hDle : (D : ℝ) ≤ q ^ 6 * g ^ 48 * μ ^ 9) :
    ((∑ u, ∑ w ∈ nb G u, cut G Y r A u w ^ 2 : ℕ) : ℝ) ≤
      N * (10 ^ 5 * (q ^ 20 * g ^ 48) / μ ^ 2) := by
  have hμ0 : 0 < μ := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr
  have hr1 : 1 ≤ r := by exact_mod_cast hr0
  have h1 := h.long_sum hY hYe hr1 hD hdeg hN (by positivity) hr hDle
  have e : ∑ v, ∑ u ∈ nb G v, (if 4 * A < r * #(Y u ∩ nb G v) then #(Y u ∩ nb G v) ^ 2 else 0) =
      ∑ u, ∑ w ∈ nb G u, cut G Y r A u w ^ 2 := by
    refine (sum_swap G fun u v =>
      if 4 * A < r * #(Y u ∩ nb G v) then #(Y u ∩ nb G v) ^ 2 else 0).trans ?_
    refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
    unfold cut
    split_ifs <;> simp
  rw [e] at h1
  refine h1.trans (le_of_eq ?_)
  rw [hA]; field_simp

/-- The part of the mixed count at one scale. -/
theorem Good.mixed_scale (h : Good G A) {X Y : V → Finset V} (hY : ∀ u, Y u ⊆ nb G u) {p r D : ℕ}
    (hYe : ∀ u, Expands G r (Y u)) (hD : 1 ≤ D) (hdeg : ∀ u, ∀ z ∈ Y u, #(Y u ∩ nb G z) ≤ D)
    {q g μ N : ℝ} (hq : 1 ≤ q) (hg : 1 ≤ g) (hμ : 1 ≤ μ) (hA : (A : ℝ) = q ^ 8)
    (hN : N = Fintype.card V) (hN0 : 0 < N) (hT : (TT G X : ℝ) ≤ N * (q ^ 18 * g ^ 48))
    (hp : q ^ 3 / g ≤ p) (hr : q ^ 2 * μ ^ 11 ≤ r) (hDle : (D : ℝ) ≤ q ^ 6 * g ^ 48 * μ ^ 9) :
    ((∑ u, ∑ w ∈ nb G u, if p * tt X u w ≤ 4 * A then tt X u w ^ 2 * #(Y u ∩ nb G w) else 0 : ℕ) : ℝ)
      ≤ N * (1272 * (q ^ 24 * g ^ 49) / μ) := by
  have hμ0 : 0 < μ := by linarith
  have hq0 : 0 < q := by linarith
  have hg0 : 0 < g := by linarith
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp
  have hBle := h.cut_sq hY hYe hD hdeg hq hμ hA hN hr hDle
  set B : ℕ := ∑ u, ∑ w ∈ nb G u, cut G Y r A u w ^ 2 with hB
  set M : ℕ := ∑ u, ∑ w ∈ nb G u, tt X u w * cut G Y r A u w with hM
  have hMle : (M : ℝ) ≤ N * (317 * (q ^ 19 * g ^ 48) / μ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : M ^ 2 ≤ TT G X * B := by
      rw [hM, TT, hB, sum_sigma', sum_sigma', sum_sigma']
      exact sum_mul_sq_le_sq_mul_sq _ _ _
    calc (M : ℝ) ^ 2 ≤ TT G X * B := by exact_mod_cast h1
      _ ≤ (N * (q ^ 18 * g ^ 48)) * (N * (10 ^ 5 * (q ^ 20 * g ^ 48) / μ ^ 2)) := by gcongr
      _ = N ^ 2 * (10 ^ 5 * (q ^ 38 * g ^ 96) / μ ^ 2) := by ring
      _ ≤ N ^ 2 * (317 ^ 2 * (q ^ 38 * g ^ 96) / μ ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  have hsum := mixed_split G X Y p r A hp0 hr0
  rw [← hM] at hsum
  refine hsum.trans ?_
  calc 4 * A / r * (TT G X : ℝ) + 4 * A / p * M
      ≤ 4 * q ^ 8 / (q ^ 2 * μ ^ 11) * (N * (q ^ 18 * g ^ 48)) +
        4 * q ^ 8 / (q ^ 3 / g) * (N * (317 * (q ^ 19 * g ^ 48) / μ)) := by rw [hA]; gcongr
    _ = N * (4 * (q ^ 24 * g ^ 48) / μ ^ 11) + N * (1268 * (q ^ 24 * g ^ 49) / μ) := by
        field_simp; ring
    _ ≤ N * (4 * (q ^ 24 * g ^ 49) / μ) + N * (1268 * (q ^ 24 * g ^ 49) / μ) := by
        gcongr
        · norm_num
        · exact le_self_pow₀ hμ (by norm_num)
    _ = _ := by ring

/-- The square sum over all retained centers. -/
theorem Good.retained (h : Good G A) {X : V → Finset V} (hX : ∀ u, X u ⊆ nb G u) {p DX : ℕ}
    (hXe : ∀ u, Expands G p (X u)) (hDX : 1 ≤ DX) (hXd : ∀ u, ∀ z ∈ X u, #(X u ∩ nb G z) ≤ DX)
    {q g N : ℝ} (hq : 1 ≤ q) (hg : 1 ≤ g) (hA : (A : ℝ) = q ^ 8) (hN : N = Fintype.card V)
    (hN0 : 0 < N) (hT : (TT G X : ℝ) ≤ N * (q ^ 18 * g ^ 48)) (hp : q ^ 3 / g ≤ p)
    (hDXle : (DX : ℝ) ≤ q ^ 3 * g ^ 49) (J : ℕ) (Y : ℕ → V → Finset V) (r D : ℕ → ℕ)
    (hY : ∀ j u, Y j u ⊆ nb G u) (hYp : ∀ j u, ∀ v ∈ Y j u, p * tt X u v ≤ 4 * A)
    (hYe : ∀ j u, Expands G (r j) (Y j u)) (hD : ∀ j, 1 ≤ D j)
    (hdeg : ∀ j u, ∀ z ∈ Y j u, #(Y j u ∩ nb G z) ≤ D j)
    (hr : ∀ j, q ^ 2 * (2 ^ j : ℝ) ^ 11 ≤ r j)
    (hDle : ∀ j, (D j : ℝ) ≤ q ^ 6 * g ^ 48 * (2 ^ j : ℝ) ^ 9) :
    ((∑ u, ∑ v ∈ (range J).biUnion fun j => Y j u, tt X u v ^ 2 : ℕ) : ℝ) ≤
      N * (1030 * (q ^ 18 * g ^ 27)) := by
  have hq0 : 0 < q := by linarith
  have hg0 : 0 < g := by linarith
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp
  have hp1 : 1 ≤ p := by exact_mod_cast hp0
  let Z : V → Finset V := fun u => (range J).biUnion fun j => Y j u
  have hZ : ∀ u, Z u ⊆ nb G u := fun u => biUnion_subset.2 fun j _ => hY j u
  let R : V → Finset V := fun v => univ.filter fun u => v ∈ Z u
  have hR : ∀ v, R v ⊆ nb G v := fun v u hu =>
    mem_nb.2 (mem_nb.1 (hZ u (mem_filter.1 hu).2)).symm
  have hshort := h.short_rows hX hXe R hR fun v u hu => by
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 (mem_filter.1 hu).2
    rw [tt_comm]; exact hYp j u v hj
  have e : ∑ v, ∑ u ∈ R v, tt X v u ^ 2 = ∑ u, ∑ v ∈ Z u, tt X u v ^ 2 := by
    rw [sum_comm' (t' := univ) (s' := Z) (by simp [R])]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [tt_comm]
  rw [e] at hshort
  have hmix := E2_le_mixed G X Z R fun v u hu => (mem_filter.1 hu).2
  have hlong := h.long_sum hX hXe hp1 hDX hXd hN (by positivity) hp hDXle
  have hE2 : (E2 G X R : ℝ) ≤ N * (102544 * (q ^ 24 * g ^ 50)) := by
    set S₁ : ℕ := ∑ v, ∑ u ∈ nb G v,
      if 4 * A < p * #(X u ∩ nb G v) then #(X u ∩ nb G v) ^ 2 else 0 with hS₁
    let S₂ : ℕ → ℕ := fun j => ∑ u, ∑ w ∈ nb G u,
      if p * tt X u w ≤ 4 * A then tt X u w ^ 2 * #(Y j u ∩ nb G w) else 0
    have h1 : E2 G X R ≤ A * S₁ + ∑ j ∈ range J, S₂ j := by
      refine hmix.trans ?_
      have hS₁' : S₁ = ∑ u, ∑ w ∈ nb G u,
          if 4 * A < p * #(X w ∩ nb G u) then #(X w ∩ nb G u) ^ 2 else 0 := rfl
      rw [hS₁']
      simp only [S₂]
      rw [sum_comm (s := range J), mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      rw [sum_comm (s := range J), mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun w hw => ?_
      have huw := mem_nb.1 hw
      by_cases hc : p * tt X u w ≤ 4 * A
      · refine le_trans ?_ (Nat.le_add_left _ _)
        simp only [hc, ite_true]
        rw [← mul_sum]
        gcongr
        refine le_trans (card_le_card fun x hx => ?_) card_biUnion_le
        obtain ⟨h1, h2⟩ := mem_inter.1 hx
        obtain ⟨j, hj, h1⟩ := mem_biUnion.1 h1
        exact mem_biUnion.2 ⟨j, hj, mem_inter.2 ⟨h1, hZ w h2⟩⟩
      · refine le_trans ?_ (Nat.le_add_right _ _)
        have h3 : tt X u w ≤ #(X w ∩ nb G u) := by
          refine card_le_card fun x hx => ?_
          obtain ⟨h1, h2⟩ := mem_inter.1 hx
          exact mem_inter.2 ⟨h2, hX u h1⟩
        have h4 : 4 * A < p * #(X w ∩ nb G u) :=
          (not_le.1 hc).trans_le (Nat.mul_le_mul_left _ h3)
        rw [ite_eq_left h4, mul_comm]
        gcongr
        exact (card_le_card (inter_subset_inter (hZ u) (hZ w))).trans (h.common huw)
    have h2 : ∀ j ∈ range J, (S₂ j : ℝ) ≤
        N * (1272 * (q ^ 24 * g ^ 49)) * (1 / 2 ^ j) := fun j _ => by
      refine (h.mixed_scale (hY j) (hYe j) (hD j) (hdeg j) hq hg (one_le_pow₀ one_le_two) hA hN hN0
        hT hp (hr j) (hDle j)).trans (le_of_eq (by ring))
    calc (E2 G X R : ℝ) ≤ A * S₁ + ∑ j ∈ range J, (S₂ j : ℝ) := by exact_mod_cast h1
      _ ≤ q ^ 8 * (N * (10 ^ 5 * (A : ℝ) ^ 2 * (q ^ 3 * g ^ 49) / (q ^ 3 / g))) +
          ∑ j ∈ range J, N * (1272 * (q ^ 24 * g ^ 49)) * (1 / 2 ^ j) := by
          refine add_le_add ?_ (sum_le_sum h2)
          rw [hA] at hlong ⊢
          gcongr
      _ ≤ N * (10 ^ 5 * (q ^ 24 * g ^ 50)) + N * (1272 * (q ^ 24 * g ^ 50)) * 2 := by
          rw [← mul_sum]
          refine add_le_add (le_of_eq ?_) ?_
          · rw [hA]; field_simp
          · refine mul_le_mul ?_ (sum_half_le J) (sum_nonneg fun _ _ => by positivity)
              (by positivity)
            gcongr
            norm_num
      _ = _ := by ring
  have hP2 : (P2 G X R : ℝ) ≤ N * (2 * (A : ℝ) ^ 3 + 472 * (q ^ 24 * g ^ 25)) := by
    refine solve_two hN0 (Nat.cast_nonneg _) (by positivity) (by positivity) ?_ hE2 ?_
    · rw [hN]; exact_mod_cast h.tips_two X R
    · rw [hA]
      calc 2 * (q ^ 8) ^ 3 * (102544 * (q ^ 24 * g ^ 50)) = 205088 * (q ^ 48 * g ^ 50) := by ring
        _ ≤ 472 ^ 2 * (q ^ 48 * g ^ 50) := by gcongr; norm_num
        _ = _ := by ring
  have hfin : (p : ℝ) ^ 2 * ((∑ u, ∑ v ∈ Z u, tt X u v ^ 2 : ℕ) : ℝ) ≤
      80 * (A : ℝ) ^ 3 * N + 2 * P2 G X R := by
    rw [hN]; exact_mod_cast hshort
  set T := ((∑ u, ∑ v ∈ Z u, tt X u v ^ 2 : ℕ) : ℝ) with hTdef
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hg25 : 1 ≤ g ^ 25 := one_le_pow₀ hg
  have key : (q ^ 3 / g) ^ 2 * T ≤ (q ^ 3 / g) ^ 2 * (N * (1030 * (q ^ 18 * g ^ 27))) := by
    calc (q ^ 3 / g) ^ 2 * T ≤ (p : ℝ) ^ 2 * T := by gcongr
      _ ≤ _ := hfin
      _ ≤ 80 * (q ^ 8) ^ 3 * N + 2 * (N * (2 * (q ^ 8) ^ 3 + 472 * (q ^ 24 * g ^ 25))) := by
          rw [hA] at hP2 ⊢; gcongr
      _ = N * (84 * (q ^ 24 * 1) + 944 * (q ^ 24 * g ^ 25)) := by ring
      _ ≤ N * (84 * (q ^ 24 * g ^ 25) + 944 * (q ^ 24 * g ^ 25)) := by gcongr
      _ = N * (1028 * (q ^ 24 * g ^ 25)) := by ring
      _ ≤ N * (1030 * (q ^ 24 * g ^ 25)) := by gcongr; norm_num
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left key (by positivity)

end Erdos813LocalTriangle

import Conjectures.MubayiInitialInterval.Value

/-!
# Realizing the values by finite hypergraphs

For a long cycle the relative Lagrangian of the construction for a word equals the value of the
optimization problem at the root coefficient of that word.
-/

set_option linter.unusedSectionVars false

open Finset
open Erdos1075UniformityFour (Pg)

namespace MubayiInitialInterval

theorem exists_normal {V : Type*} [Fintype V] [Nonempty V] {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) {k : ℝ} (hk : 0 < k) :
    ∃ x' : V → ℝ, (∀ v, 0 ≤ x' v) ∧ ∑ v, x' v = k ∧ x = fun v => (∑ v, x v) / k * x' v := by
  classical
  rcases (sum_nonneg fun v (_ : v ∈ univ) => hx v).eq_or_lt with h | h
  · obtain ⟨v0⟩ := ‹Nonempty V›
    refine ⟨fun v => if v = v0 then k else 0, fun v => by dsimp only; split_ifs <;> linarith,
      by simp, ?_⟩
    funext v
    rw [← h, (sum_eq_zero_iff_of_nonneg fun v _ => hx v).1 h.symm v (mem_univ v)]; simp
  · refine ⟨fun v => k * x v / ∑ v, x v, fun v => div_nonneg (mul_nonneg hk.le (hx v)) h.le, ?_, ?_⟩
    · rw [← sum_div, ← mul_sum]; field_simp
    · funext v; field_simp

theorem amgm_split {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A / 3) ^ 3 * (B / 2) ^ 2 ≤ ((A + B) / 5) ^ 5 := by
  obtain ⟨a, rfl⟩ : ∃ a, A = 3 * a := ⟨A / 3, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b := ⟨B / 2, by ring⟩
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have e : ((3 * a + 2 * b) / 5) ^ 5 - (3 * a / 3) ^ 3 * (2 * b / 2) ^ 2
      = (a - b) ^ 2 * (243 * a ^ 3 + 1296 * a ^ 2 * b + 304 * a * b ^ 2 + 32 * b ^ 3) / 3125
        + 0 := by ring
  have : 0 ≤ (a - b) ^ 2 * (243 * a ^ 3 + 1296 * a ^ 2 * b + 304 * a * b ^ 2 + 32 * b ^ 3) / 3125 :=
    by positivity
  linarith

/-- The coefficient function of a word; the last path vertex has no leaves. -/
noncomputable def EW (p : List ℕ) (s : ℝ) : ℝ := eff p s s

theorem EW_ok {p : List ℕ} (hp : Digits p) : EOK (EW p) := fun _ hs => eff_ER hs hs.er hp

/-- **Upper bound.** For long cycles, uniformly in the word, the relative Lagrangian is at most
the value of the optimization problem. -/
theorem upper : ∃ M : ℕ, ∀ m ≥ M, ∀ p, Digits p → RelLe 5 (GW m p) (VV m (EW p)) := by
  obtain ⟨N, hN3, hN⟩ := Pt.localize (J := JJ) (δ := 1 / 10 ^ 4) (by norm_num)
  refine ⟨N, fun m hm p hp w hw => ?_⟩
  have hn : QQ + m ≥ N := by omega
  have h3 : 3 ≤ QQ + m := by omega
  obtain ⟨x, hx, hx3, ex⟩ := exists_normal (x := fun v => w (.inl v)) (fun v => hw _)
    (k := 3) (by norm_num)
  obtain ⟨z, hz, hz2, ez⟩ := exists_normal (x := fun v => w (.inr v)) (fun v => hw _)
    (k := 2) (by norm_num)
  set A := ∑ v, w (.inl v) with hA
  set B := ∑ v, w (.inr v) with hB
  have hA0 : 0 ≤ A := sum_nonneg fun v _ => hw _
  have hB0 : 0 ≤ B := sum_nonneg fun v _ => hw _
  have hV0 : 0 ≤ VV m (EW p) := by
    have h1 := VV_ge_test (m := m) (EW_ok hp)
    have h2 := Bf_pos box_one (EW_ok hp _ (box_facts box_one).2.2.1).pos
    have h3 := mul_pos (g0_pos m) h2
    linarith
  have main : Pg (GW m p) (Sum.elim x z) ≤ VV m (EW p) := by
    have hok := outer_ok hx hz hx3 hz2
    rw [Pg_GW hz2 h3]
    have hD0 : ∀ t, 0 ≤ x (vy t) := fun t => hx _
    have hR : z sv * ∑ j, z (su j) * Pg (DL p j) (fun t => x (vy t))
        ≤ (outer x z).v * (outer x z).U * ((outer x z).D / 3) ^ 3 := by
      change _ ≤ z sv * (∑ j, z (su j)) * ((∑ t, x (vy t)) / 3) ^ 3
      rw [mul_assoc, sum_mul]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (DL_le p j hD0) (hz _)) (hz _)
    by_cases hc : 1 + 1 / (108 * Fintype.card JJ * ((QQ + m : ℕ) : ℝ) ^ 3)
        ≤ (outer x z).base (iota m) + z sv * ∑ j, z (su j) * Pg (DL p j) fun t => x (vy t)
    · obtain ⟨hU, hb, -⟩ := hN _ hn (iota m) (iota_inj m) _ hok _ hR hc
      have hmem : outer x z ∈ Om m := ⟨hok, hU, hb⟩
      refine le_trans ?_ (Obj_le_VV (EW_ok hp) hmem)
      unfold Obj
      refine add_le_add le_rfl ?_
      have h4 := list_upper hp hmem.2.2 hD0
      have hQ := cardR
      have h5 : z sv * ∑ j, z (su j) * Pg (DL p j) (fun t => x (vy t))
          = (outer x z).v * (outer x z).U / Fintype.card JJ
            * ∑ j, th (outer x z) j * Pg (DL p j) fun t => x (vy t) := by
        change (outer x z).v * ∑ j, (outer x z).u j * _ = _
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        unfold th; field_simp
      rw [h5]
      have h6 : 0 ≤ (outer x z).v * (outer x z).U / Fintype.card JJ :=
        div_nonneg (mul_nonneg hok.hv hU.le) (by linarith)
      refine (mul_le_mul_of_nonneg_left h4 h6).trans_eq ?_
      unfold gf EW
      change _ = (outer x z).v * (outer x z).U / _ * ((∑ t, x (vy t)) / 3) ^ 3 * _
      ring
    · push Not at hc
      refine hc.le.trans (le_trans ?_ (VV_ge_test (EW_ok hp)))
      have h2 : 1 ≤ Bf (fun _ => 1) (EW p (sC fun _ => 1)) := by
        obtain ⟨b1, b2, b3, b4, b5, -⟩ := box_facts box_one
        have h6 := rootT_pos b1 b2 (EW_ok hp _ b3).pos
        rw [Bf_eq]
        have b6 : 0 ≤ ∑ l, ∑ τ, muC (fun _ => 1) l τ := sum_nonneg fun l _ =>
          sum_nonneg fun τ _ => le_trans (by positivity) (b5 l τ)
        have b7 : gaC (fun _ => 1) = N2 := by simp [gaC]
        have b8 : (1:ℝ) ≤ N2 := by norm_num [N2]
        linarith
      have := le_mul_of_one_le_right (g0_pos m).le h2
      change 1 + g0 m ≤ _
      linarith
  have e : w = Sum.elim (fun v => A / 3 * x v) fun v => B / 2 * z v := by
    funext v
    rcases v with v | v
    · exact congrFun ex v
    · exact congrFun ez v
  have hs : ∑ v, w v = A + B := Fintype.sum_sum_type _
  have h4 : Pg (GW m p) w = (A / 3) ^ 3 * (B / 2) ^ 2 * Pg (GW m p) (Sum.elim x z) := by
    conv_lhs => rw [e]
    exact Pg_GG_scale cyc (iota m) (DL_unif p) _ _ x z
  rw [hs, h4, mul_comm (VV m (EW p))]
  refine mul_le_mul ?_ main (Pg_nonneg _ ?_) (by positivity)
  · exact_mod_cast amgm_split hA0 hB0
  · rintro (v | v)
    · exact hx v
    · exact hz v

/-- **Attainment.** Every value below the optimum is attained by a weighting. -/
theorem lower {m : ℕ} (h3 : 3 ≤ QQ + m) {p : List ℕ} (hp : Digits p) {t : ℝ}
    (ht : t < VV m (EW p)) :
    ∃ w, (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 5 ∧ t < Pg (GW m p) w := by
  obtain ⟨_, ⟨z, hz, rfl⟩, htz⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image _ ⟨_, test_mem m⟩) ht
  obtain ⟨y, hy, hy3, hye⟩ := list_attain hp hz.2.2
  have hok := hz.1
  have hD := hok.hD
  let x : Core (QQ + m) (Fin 3 × Idx p.length) → ℝ
    | none => z.c
    | some (.inl i) => z.a i
    | some (.inr (.inl i)) => z.b i
    | some (.inr (.inr v)) => z.D / 3 * y v
  let q : Sec JJ → ℝ
    | .inl 0 => z.w0
    | .inl 1 => z.w1
    | .inl 2 => z.v
    | .inr j => z.u j
  have hx : ∀ v, 0 ≤ x v := by
    rintro (_ | i | i | v)
    · exact hok.hc
    · exact hok.ha i
    · exact hok.hb i
    · exact mul_nonneg (by positivity) (hy v)
  have hq : ∀ v, 0 ≤ q v := by
    rintro (i | j)
    · fin_cases i
      · exact hok.hw0
      · exact hok.hw1
      · exact hok.hv
    · exact hok.hu j
  have hDs : ∑ v, x (vy v) = z.D := by
    change ∑ v, z.D / 3 * y v = _
    rw [← mul_sum, hy3]; ring
  have hx3 : ∑ v, x v = 3 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have := hok.core
    change z.c + (∑ i, z.a i + (∑ i, z.b i + ∑ v, x (vy v))) = 3
    rw [hDs]; linarith
  have hq2 : ∑ v, q v = 2 := by
    rw [sum_Sec]; exact hok.sec
  have ho : outer x q = z := by
    have : ∀ a b : Pt (QQ + m) JJ, a.a = b.a → a.b = b.b → a.c = b.c → a.D = b.D → a.w0 = b.w0 →
        a.w1 = b.w1 → a.v = b.v → a.u = b.u → a = b := by
      rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4 h5 h6 h7 h8
      simp only at h1 h2 h3 h4 h5 h6 h7 h8
      subst h1 h2 h3 h4 h5 h6 h7 h8; rfl
    exact this _ _ rfl rfl rfl hDs rfl rfl rfl rfl
  refine ⟨Sum.elim x q, ?_, ?_, ?_⟩
  · rintro (v | v)
    · exact hx v
    · exact hq v
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hx3, hq2]; norm_num
  · rw [Pg_GW hq2 h3, ho]
    refine htz.trans_eq ?_
    unfold Obj
    refine congrArg (fun t => z.base (iota m) + t) ?_
    have hQ := cardR
    have hU := hz.2.1
    have e1 : ∀ j, Pg (DL p j) (fun v => x (vy v)) = (z.D / 3) ^ 3 * Pg (DL p j) y :=
      fun j => Pg_smul (DL_unif p j) _ _
    change _ = z.v * ∑ j, z.u j * _
    simp only [e1]
    unfold EW
    rw [← hye, mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold gf th; field_simp

/-- Values of the optimization problem at words are limits of relative Lagrangians. -/
theorem approx_word : ∃ M : ℕ, ∀ m ≥ M, ∀ p, Digits p → ∀ x y, x < VV m (EW p) →
    VV m (EW p) ≤ y → Approx 5 x y := by
  obtain ⟨M, hM⟩ := upper
  refine ⟨M + 3, fun m hm p hp x y hx hy => ?_⟩
  obtain ⟨w, hw, hs, hl⟩ := lower (by omega) hp hx
  refine ⟨_, inferInstance, Classical.decEq _, GW m p, GG_unif _ _ (DL_unif p), fun w' hw' => ?_,
    w, hw, by exact_mod_cast hs, hl⟩
  exact (hM m (by omega) p hp w' hw').trans (mul_le_mul_of_nonneg_right hy
    (pow_nonneg (div_nonneg (sum_nonneg fun v _ => hw' v) (by positivity)) _))

end MubayiInitialInterval

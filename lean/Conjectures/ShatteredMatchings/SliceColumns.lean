import Conjectures.ShatteredMatchings.Upper

/-!
# Columns for families of sets of half the size

Here the columns take values in `Fin L` for a fixed large `L`. For suitable parameters, columns
can be assigned to the `r`-systems of size `k` such that for any two systems the transversals or
their complements in the systems intersect.
-/

namespace ShatteredMatchings

open Finset

variable {X : Type*} [Fintype X] [LinearOrder X] {r k L : ℕ}

/-- `1 - (1 - v / L) ^ (r - 1)`, a lower bound for the probability that an element with value `v`
is not the smallest of its block. -/
noncomputable def qRest (r L : ℕ) (v : ℕ) : ℝ := 1 - (((L : ℝ) - v) / L) ^ (r - 1)

/-- `(1 - (v + 1) / L) ^ (r - 1)`, a lower bound for the probability that an element with value
`v` is the smallest of its block. -/
noncomputable def qMin (r L : ℕ) (v : ℕ) : ℝ := (((L : ℝ) - (v + 1 : ℕ)) / L) ^ (r - 1)

lemma qRest_mem [NeZero L] (v : Fin L) : 0 ≤ qRest r L v ∧ qRest r L v ≤ 1 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
  have hv : ((v : ℕ) : ℝ) ≤ L := by exact_mod_cast v.2.le
  have h0 : 0 ≤ ((L : ℝ) - (v : ℕ)) / L := div_nonneg (by linarith) hL.le
  have h1 : ((L : ℝ) - (v : ℕ)) / L ≤ 1 := by
    rw [div_le_one hL]; linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  have := pow_nonneg h0 (r - 1)
  have := pow_le_one₀ (n := r - 1) h0 h1
  constructor <;> simp only [qRest] <;> linarith

lemma qMin_mem [NeZero L] (v : Fin L) : 0 ≤ qMin r L v ∧ qMin r L v ≤ 1 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
  have hv : (((v : ℕ) + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast v.2
  have h0 : 0 ≤ ((L : ℝ) - ((v : ℕ) + 1 : ℕ)) / L := div_nonneg (by linarith) hL.le
  have h1 : ((L : ℝ) - ((v : ℕ) + 1 : ℕ)) / L ≤ 1 := by
    rw [div_le_one hL]; linarith [(Nat.cast_nonneg ((v : ℕ) + 1) : (0 : ℝ) ≤ ((v : ℕ) + 1 : ℕ))]
  exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩

/-- The bad columns for a labelled system. -/
def ZBadS (ε : ℝ) (l : Lab X r k) (w : X → Fin L) : Prop :=
  (∃ v, (#{x ∈ l.supp | w x = v} : ℝ) ≤ (r * k : ℕ) / L - ε * Fintype.card X / L) ∨
  (∃ v, (r * Fintype.card X / L ^ 2 + r * Fintype.card X / L ^ 2 : ℝ) ≤
    #{i | 2 ≤ #{x ∈ l.block i | w x = v}}) ∨
  (∃ v, (Fintype.card X / L + ε * Fintype.card X / L : ℝ) ≤ #{x | w x = v})

/-- The conflicts between columns for a labelled system. -/
def EBadS (ε : ℝ) (l : Lab X r k) (y j : X → Fin L) : Prop :=
  (∃ e : Fin L × Fin L, (#{x ∈ {x ∈ l.supp | j x = e.2} | y x = e.1} : ℝ) ≤
    #{x ∈ l.supp | j x = e.2} / L - ε * Fintype.card X / L ^ 2) ∨
  (∃ e : Fin L × Fin L, ¬ ZBadS ε l j ∧
    (#{x ∈ {x ∈ l.supp | j x = e.2} | y x = e.1 ∧ ¬ IsMin l y x} : ℝ) ≤
      ((r * k : ℕ) * qRest r L e.1 - ε * Fintype.card X) / L ^ 2 -
        ε * Fintype.card X / L ^ 2) ∨
  (∃ e : Fin L × Fin L, ¬ ZBadS ε l j ∧
    (#{x ∈ {x ∈ l.supp | j x = e.2} | y x = e.1 ∧ IsMin l y x} : ℝ) ≤
      ((r * k : ℕ) * qMin r L e.1 - ε * Fintype.card X) / L ^ 2 -
        ε * Fintype.card X / L ^ 2) ∨
  (∃ e : Fin L × Fin L, ¬ ZBadS ε l j ∧
    ((1 + ε) * Fintype.card X / L ^ 2 + ε * Fintype.card X / L ^ 2 : ℝ) ≤
      #{x ∈ {x | j x = e.2} | y x = e.1})

section Estimates

variable [NeZero L] [Nonempty X] {ε : ℝ}

/-- The exponent in the bounds for the probability of a single bad event. -/
noncomputable def rate (r L : ℕ) (ε : ℝ) : ℝ := ε ^ 2 / (8 * r ^ 2 * L ^ 4)

omit [LinearOrder X] in
lemma exp_le_rate (hr : 1 ≤ r) {A B : ℝ} (hB : 0 < B) (hB' : B ≤ 8 * r ^ 2 * L ^ 4)
    (hA : ε ^ 2 * Fintype.card X / B ≤ A) :
    Real.exp (-A) ≤ Real.exp (-(rate r L ε * Fintype.card X)) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  apply Real.exp_le_exp.2
  have h1 : ε ^ 2 * Fintype.card X / (8 * r ^ 2 * L ^ 4) ≤ ε ^ 2 * Fintype.card X / B :=
    div_le_div_of_nonneg_left (by positivity) hB hB'
  rw [rate, div_mul_eq_mul_div]
  linarith

lemma pr_zBadS_le (hr : 1 ≤ r) (hε : 0 < ε) (hε1 : ε ≤ 1) (l : Lab X r k) :
    pr (ZBadS (L := L) ε l) ≤ 3 * L * Real.exp (-(rate r L ε * Fintype.card X)) := by
  classical
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_neZero L
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hrk : ((r * k : ℕ) : ℝ) ≤ Fintype.card X := by
    rw [← l.card_supp]; exact_mod_cast card_le_univ _
  set n : ℝ := (Fintype.card X : ℝ) with hn_def
  have hL24 : (L : ℝ) ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hr2 : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr1
  have hB : 4 * (L : ℝ) ^ 2 ≤ 8 * r ^ 2 * L ^ 4 := by
    nlinarith [mul_le_mul hr2 hL24 (by positivity) (by positivity)]
  have hdivL : ∀ z : ℝ, 0 ≤ z → z / L ≤ z := fun z hz => div_le_self hz hL1
  have b1 := pr_exists_le (fun (v : Fin L) (w : X → Fin L) =>
      (#{x ∈ l.supp | w x = v} : ℝ) ≤ (r * k : ℕ) / L - ε * n / L)
    (c := Real.exp (-(rate r L ε * n))) fun v => by
      refine (count_lower (M := n) l.supp (fun u : Fin L => u = v)
        (by rw [pr_eq_value, l.card_supp, mul_one_div])
        (by rw [pr_eq_value, l.card_supp, mul_one_div]
            exact (hdivL _ (Nat.cast_nonneg _)).trans hrk) hn (by positivity)).trans
        (exp_le_rate hr (B := 4 * L ^ 2) (by positivity) hB ?_)
      have : (ε * n / L) ^ 2 / (2 * n) = 2 * (ε ^ 2 * n / (4 * L ^ 2)) := by field_simp; ring
      rw [this]
      have : 0 ≤ ε ^ 2 * n / (4 * L ^ 2) := by positivity
      linarith
  have b2 := pr_exists_le (fun (v : Fin L) (w : X → Fin L) =>
      (r * n / L ^ 2 + r * n / L ^ 2 : ℝ) ≤ #{i | 2 ≤ #{x ∈ l.block i | w x = v}})
    (c := Real.exp (-(rate r L ε * n))) fun v => by
      refine (blocks_upper (M := r * n / L ^ 2) l
        (fun i (w : X → Fin L) => 2 ≤ #{x ∈ l.block i | w x = v})
        (fun i a b h => by
          have : ({x ∈ l.block i | a x = v} : Finset X) = {x ∈ l.block i | b x = v} :=
            filter_congr fun x hx => by rw [h x hx]
          simp only [this]) ?_ le_rfl (by positivity) (by positivity)
          (by have : 0 < r * n / L ^ 2 := by positivity
              linarith)).trans
        (exp_le_rate hr (B := 4 * L ^ 2) (by positivity) hB ?_)
      · have h1 : ∀ i, pr (fun w : X → Fin L => 2 ≤ #{x ∈ l.block i | w x = v}) ≤
            r ^ 2 / L ^ 2 := by
          intro i
          refine (pr_mono (q := fun w => ∃ e ∈ (l.block i).offDiag, w e.1 = v ∧ w e.2 = v)
            fun w hw => ?_).trans ((pr_exists_mem _ _).trans ((sum_le_sum
              (g := fun _ => (1 / L ^ 2 : ℝ)) fun e he => ?_).trans ?_))
          · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < _ from hw)
            exact ⟨(x, y), mem_offDiag.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hy).1, hxy⟩,
              (mem_filter.1 hx).2, (mem_filter.1 hy).2⟩
          · have h2 := pr_forall_coord (V := Fin L) {e.1, e.2} (fun _ u => u = v)
            rw [prod_pair (mem_offDiag.1 he).2.2, pr_eq_value] at h2
            refine (pr_mono fun w hw => ?_).trans (h2.le.trans (le_of_eq (by ring)))
            simpa using hw
          · rw [sum_const, nsmul_eq_mul, offDiag_card, l.card_block, mul_one_div]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [sq]
            exact_mod_cast Nat.sub_le _ _
        refine (sum_le_sum fun i _ => h1 i).trans ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast at hrk
        calc (k : ℝ) * (r ^ 2 / L ^ 2) = r * (r * k) / L ^ 2 := by ring
          _ ≤ r * n / L ^ 2 := by gcongr
      · have : (r * n / L ^ 2) ^ 2 / (4 * (r * n / L ^ 2)) = r * n / (4 * L ^ 2) := by
          field_simp
        rw [this]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← hn_def]
        have : ε ^ 2 ≤ r := (pow_le_one₀ hε.le hε1).trans hr1
        gcongr
  have b3 := pr_exists_le (fun (v : Fin L) (w : X → Fin L) =>
      (n / L + ε * n / L : ℝ) ≤ #{x | w x = v})
    (c := Real.exp (-(rate r L ε * n))) fun v => by
      refine (count_upper (M := n) univ (fun u : Fin L => u = v)
        (by rw [pr_eq_value, card_univ, mul_one_div]) (hdivL _ hn.le) hn (by positivity)
        ((hdivL _ (by positivity)).trans (by nlinarith))).trans
        (exp_le_rate hr (B := 4 * L ^ 2) (by positivity) hB (le_of_eq ?_))
      rw [← hn_def]; field_simp
  rw [Fintype.card_fin] at b1 b2 b3
  refine (pr_or _ _).trans ((add_le_add b1 ((pr_or _ _).trans (add_le_add b2 b3))).trans
    (le_of_eq (by ring)))

lemma pr_eBadS_le (hr : 1 ≤ r) (hε : 0 < ε) (hε1 : ε ≤ 1) (l : Lab X r k) (j : X → Fin L) :
    pr (fun y => EBadS ε l y j) ≤
      4 * L ^ 2 * Real.exp (-(rate r L ε * Fintype.card X)) := by
  classical
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_neZero L
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hrk : ((r * k : ℕ) : ℝ) ≤ Fintype.card X := by
    rw [← l.card_supp]; exact_mod_cast card_le_univ _
  set n : ℝ := (Fintype.card X : ℝ) with hn_def
  have hcard : ∀ s : Finset X, (#s : ℝ) ≤ n := fun s => by
    rw [hn_def]; exact_mod_cast card_le_univ s
  have hr2 : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr1
  have hL4 : (0 : ℝ) < L ^ 4 := by positivity
  have hdivL : ∀ z : ℝ, 0 ≤ z → z / L ≤ z := fun z hz => div_le_self hz hL1
  have hdivL2 : ∀ z : ℝ, 0 ≤ z → z / L ^ 2 ≤ z := fun z hz =>
    div_le_self hz (one_le_pow₀ hL1)
  have hZ : ¬ ZBadS ε l j → ∀ v, (((r * k : ℕ) : ℝ) / L - ε * n / L ≤ #{x ∈ l.supp | j x = v}) ∧
      ((#{x | j x = v} : ℝ) ≤ n / L + ε * n / L) := by
    intro h v
    simp only [ZBadS, not_or, not_exists, not_le] at h
    exact ⟨(h.1 v).le, (h.2.2 v).le⟩
  have hsub : ∀ v, ({x ∈ l.supp | j x = v} : Finset X) ⊆ l.supp := fun v => filter_subset _ _
  have hdep : ∀ (v : Fin L) i, ∀ x ∈ l.block i, ∀ (a b : X → Fin L),
      (∀ x ∈ (l.block i : Set X), a x = b x) →
      (a x = v ↔ b x = v) ∧ (IsMin l a x ↔ IsMin l b x) := fun v i x hx a b h =>
    ⟨by rw [h x hx], iff_of_eq (dependsOn_isMin l hx h)⟩
  have b1 := pr_exists_le (fun (e : Fin L × Fin L) (y : X → Fin L) =>
      (#{x ∈ {x ∈ l.supp | j x = e.2} | y x = e.1} : ℝ) ≤
        #{x ∈ l.supp | j x = e.2} / L - ε * n / L ^ 2)
    (c := Real.exp (-(rate r L ε * n))) fun e => by
      refine (count_lower (M := n) {x ∈ l.supp | j x = e.2} (fun u : Fin L => u = e.1)
        (by rw [pr_eq_value, mul_one_div])
        (by rw [pr_eq_value, mul_one_div]
            exact (hdivL _ (Nat.cast_nonneg _)).trans (hcard _))
        hn (by positivity)).trans
        (exp_le_rate hr (B := 2 * L ^ 4) (by positivity) (by nlinarith) (le_of_eq ?_))
      rw [← hn_def]; field_simp
  have b2 := pr_exists_le (fun (e : Fin L × Fin L) (y : X → Fin L) => ¬ ZBadS ε l j ∧
      (#{x ∈ {x ∈ l.supp | j x = e.2} | y x = e.1 ∧ ¬ IsMin l y x} : ℝ) ≤
        ((r * k : ℕ) * qRest r L e.1 - ε * n) / L ^ 2 - ε * n / L ^ 2)
    (c := Real.exp (-(rate r L ε * n))) fun e => by
      by_cases hj : ZBadS ε l j
      · rw [pr_false fun y h => h.1 hj]; positivity
      refine (pr_mono fun y hy => hy.2).trans ((block_count_lower hr l
        {x ∈ l.supp | j x = e.2} (hsub _) (fun y x => y x = e.1 ∧ ¬ IsMin l y x)
        (fun i x hx a b h => propext (and_congr (hdep e.1 i x hx a b h).1
          (not_congr (hdep e.1 i x hx a b h).2)))
        (fun x hx => le_pr_value_not_isMin l (hsub _ hx) e.1) ?_ (by positivity)).trans
        (exp_le_rate hr (B := 2 * r ^ 2 * L ^ 4) (by positivity) (by nlinarith) (le_of_eq ?_)))
      · obtain ⟨q0, q1⟩ := qRest_mem (r := r) e.1
        change _ ≤ _ * (1 / L * qRest r L e.1)
        have h1 := mul_le_mul_of_nonneg_right (hZ hj e.2).1
          (show 0 ≤ 1 / L * qRest r L e.1 by positivity)
        refine le_trans ?_ h1
        have h2 : (((r * k : ℕ) : ℝ) / L - ε * n / L) * (1 / L * qRest r L e.1) =
            ((r * k : ℕ) * qRest r L e.1 - ε * n * qRest r L e.1) / L ^ 2 := by
          field_simp
        rw [h2]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : ε * n * qRest r L e.1 ≤ ε * n := mul_le_of_le_one_right (by positivity) q1
        linarith
      · rw [← hn_def]; field_simp
  have b3 := pr_exists_le (fun (e : Fin L × Fin L) (y : X → Fin L) => ¬ ZBadS ε l j ∧
      (#{x ∈ {x ∈ l.supp | j x = e.2} | y x = e.1 ∧ IsMin l y x} : ℝ) ≤
        ((r * k : ℕ) * qMin r L e.1 - ε * n) / L ^ 2 - ε * n / L ^ 2)
    (c := Real.exp (-(rate r L ε * n))) fun e => by
      by_cases hj : ZBadS ε l j
      · rw [pr_false fun y h => h.1 hj]; positivity
      refine (pr_mono fun y hy => hy.2).trans ((block_count_lower hr l
        {x ∈ l.supp | j x = e.2} (hsub _) (fun y x => y x = e.1 ∧ IsMin l y x)
        (fun i x hx a b h => propext (and_congr (hdep e.1 i x hx a b h).1
          (hdep e.1 i x hx a b h).2))
        (fun x hx => le_pr_value_isMin l (hsub _ hx) e.1) ?_ (by positivity)).trans
        (exp_le_rate hr (B := 2 * r ^ 2 * L ^ 4) (by positivity) (by nlinarith) (le_of_eq ?_)))
      · obtain ⟨q0, q1⟩ := qMin_mem (r := r) e.1
        change _ ≤ _ * (1 / L * qMin r L e.1)
        have h1 := mul_le_mul_of_nonneg_right (hZ hj e.2).1
          (show 0 ≤ 1 / L * qMin r L e.1 by positivity)
        refine le_trans ?_ h1
        have h2 : (((r * k : ℕ) : ℝ) / L - ε * n / L) * (1 / L * qMin r L e.1) =
            ((r * k : ℕ) * qMin r L e.1 - ε * n * qMin r L e.1) / L ^ 2 := by
          field_simp
        rw [h2]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : ε * n * qMin r L e.1 ≤ ε * n := mul_le_of_le_one_right (by positivity) q1
        linarith
      · rw [← hn_def]; field_simp
  have b4 := pr_exists_le (fun (e : Fin L × Fin L) (y : X → Fin L) => ¬ ZBadS ε l j ∧
      ((1 + ε) * n / L ^ 2 + ε * n / L ^ 2 : ℝ) ≤ #{x ∈ {x | j x = e.2} | y x = e.1})
    (c := Real.exp (-(rate r L ε * n))) fun e => by
      by_cases hj : ZBadS ε l j
      · rw [pr_false fun y h => h.1 hj]; positivity
      refine (pr_mono fun y hy => hy.2).trans ((count_upper (M := 2 * n)
        {x | j x = e.2} (fun u : Fin L => u = e.1) ?_
        ((hdivL2 _ (by positivity)).trans (by nlinarith)) (by positivity) (by positivity)
        ((hdivL2 _ (by positivity)).trans (by nlinarith))).trans
        (exp_le_rate hr (B := 8 * L ^ 4) (by positivity) (by nlinarith) (le_of_eq ?_)))
      · rw [pr_eq_value]
        refine (mul_le_mul_of_nonneg_right (hZ hj e.2).2 (by positivity)).trans (le_of_eq ?_)
        field_simp
      · rw [← hn_def]; field_simp; ring
  rw [Fintype.card_prod, Fintype.card_fin] at b1 b2 b3 b4
  push_cast at b1 b2 b3 b4
  have hbig := (pr_or _ _).trans (add_le_add b1 ((pr_or _ _).trans
    (add_le_add b2 ((pr_or _ _).trans (add_le_add b3 b4)))))
  refine le_trans ?_ (hbig.trans (le_of_eq (by ring)))
  refine pr_mono fun y hy => ?_
  simpa only [EBadS, Nat.cast_mul] using hy

end Estimates

end ShatteredMatchings

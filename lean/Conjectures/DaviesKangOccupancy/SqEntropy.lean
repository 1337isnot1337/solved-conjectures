import Conjectures.DaviesKangOccupancy.SqLocal

/-!
# Davies–Kang occupancy: entropy of the covered neighborhoods (`SQUARES.md`, section 2)

An abstract statement about the marginal law of `S = I ∩ U` on a bipartite graph:
`μ(S) = ∏_{i ∈ S} x i * ∏_{j ∈ J, N(j) ∩ S = ∅} (1 + x j)`.
-/

open Finset Real
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace DaviesKangOccupancy

variable {ι κ : Type*}

/-- the (unnormalized) marginal law of the selection on the first part. -/
def marg (J : Finset κ) (nbr : κ → Finset ι) (x : ι → ℝ) (xj : κ → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, x i) * ∏ j ∈ J, (if Disjoint (nbr j) S then 1 + xj j else 1)

theorem marg_pos {U : Finset ι} {J : Finset κ} {nbr : κ → Finset ι} {x : ι → ℝ} {xj : κ → ℝ}
    (hx : ∀ i ∈ U, 0 < x i) (hxj : ∀ j ∈ J, 0 < xj j) {S : Finset ι} (hS : S ⊆ U) :
    0 < marg J nbr x xj S := by
  unfold marg
  apply mul_pos (prod_pos fun i hi => hx i (hS hi))
  apply prod_pos; intro j hj
  split_ifs <;> linarith [hxj j hj]

theorem log_marg {U : Finset ι} {J : Finset κ} {nbr : κ → Finset ι} {x : ι → ℝ} {xj : κ → ℝ}
    (hx : ∀ i ∈ U, 0 < x i) (hxj : ∀ j ∈ J, 0 < xj j) {S : Finset ι} (hS : S ⊆ U) :
    log (marg J nbr x xj S) = ∑ i ∈ S, log (x i) +
      ∑ j ∈ J, (if Disjoint (nbr j) S then log (1 + xj j) else 0) := by
  unfold marg
  have h1 : (∏ i ∈ S, x i) ≠ 0 := (prod_pos fun i hi => hx i (hS hi)).ne'
  have h2 : (∏ j ∈ J, (if Disjoint (nbr j) S then 1 + xj j else 1)) ≠ 0 := by
    apply (prod_pos _).ne'; intro j hj; split_ifs <;> linarith [hxj j hj]
  rw [log_mul h1 h2, log_prod (fun i hi => (hx i (hS hi)).ne'), log_prod]
  · congr 1; apply sum_congr rfl; intro j _; split_ifs <;> simp
  · intro j hj; split_ifs <;> linarith [hxj j hj]

theorem sum_split_prod (U E D : Finset ι) (hU : U = E ∪ D) (hED : Disjoint E D)
    (F G : Finset ι → ℝ) :
    ∑ S ∈ U.powerset, F (S ∩ E) * G (S ∩ D) =
      (∑ A ∈ E.powerset, F A) * ∑ T ∈ D.powerset, G T := by
  rw [sum_mul_sum, ← sum_product']
  apply sum_nbij' (fun S => (S ∩ E, S ∩ D)) (fun p => p.1 ∪ p.2)
  · intro S _; simp [mem_product, inter_subset_right]
  · intro p hp
    simp only [mem_product, mem_powerset] at hp ⊢
    rw [hU]; exact union_subset_union hp.1 hp.2
  · intro S hS
    simp only [mem_powerset] at hS
    rw [← inter_union_distrib_left, ← hU]; exact inter_eq_left.2 hS
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    have hE : (p.1 ∪ p.2) ∩ E = p.1 := by
      rw [union_inter_distrib_right, inter_eq_left.2 hp.1]
      have : p.2 ∩ E = ∅ := by
        rw [← disjoint_iff_inter_eq_empty]
        exact disjoint_of_subset_left hp.2 hED.symm
      rw [this, union_empty]
    have hD : (p.1 ∪ p.2) ∩ D = p.2 := by
      rw [union_inter_distrib_right, inter_eq_left.2 hp.2]
      have : p.1 ∩ D = ∅ := by
        rw [← disjoint_iff_inter_eq_empty]
        exact disjoint_of_subset_left hp.1 hED
      rw [this, empty_union]
    simp [hE, hD]
  · intro _ _; rfl

/-- total mass of the marginal law. -/
def Ztot (U : Finset ι) (J : Finset κ) (nbr : κ → Finset ι) (x : ι → ℝ) (xj : κ → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, marg J nbr x xj S

/-- the probability that `i` is selected. -/
def pmarg (U : Finset ι) (J : Finset κ) (nbr : κ → Finset ι) (x : ι → ℝ) (xj : κ → ℝ)
    (i : ι) : ℝ :=
  (∑ S ∈ U.powerset, if i ∈ S then marg J nbr x xj S else 0) / Ztot U J nbr x xj

/-- the entropy weight of a vertex of the first part. -/
def Kent (p xi : ℝ) : ℝ := p * log (xi / p) - (1 - p) * log (1 - p)

section

variable (U : Finset ι) (J : Finset κ) (nbr : κ → Finset ι) (x : ι → ℝ) (xj : κ → ℝ)

theorem Ztot_pos (hx : ∀ i ∈ U, 0 < x i) (hxj : ∀ j ∈ J, 0 < xj j) :
    0 < Ztot U J nbr x xj :=
  sum_pos (fun _ hS => marg_pos hx hxj (mem_powerset.1 hS)) ⟨∅, empty_mem_powerset U⟩

theorem pmarg_pos (hx : ∀ i ∈ U, 0 < x i) (hxj : ∀ j ∈ J, 0 < xj j) {i : ι} (hi : i ∈ U) :
    0 < pmarg U J nbr x xj i := by
  apply div_pos _ (Ztot_pos U J nbr x xj hx hxj)
  have hsi : ({i} : Finset ι) ∈ U.powerset := by simp [hi]
  have := single_le_sum (f := fun S => if i ∈ S then marg J nbr x xj S else 0)
    (fun S hS => by
      split_ifs
      · exact (marg_pos hx hxj (mem_powerset.1 hS)).le
      · exact le_rfl) hsi
  simp only [mem_singleton_self, if_true] at this
  exact lt_of_lt_of_le (marg_pos hx hxj (by simp [hi])) this

theorem pmarg_lt_one (hx : ∀ i ∈ U, 0 < x i) (hxj : ∀ j ∈ J, 0 < xj j) (i : ι) :
    pmarg U J nbr x xj i < 1 := by
  have hZ := Ztot_pos U J nbr x xj hx hxj
  rw [pmarg, div_lt_one hZ, Ztot]
  have : ∑ S ∈ U.powerset, marg J nbr x xj S - ∑ S ∈ U.powerset,
      (if i ∈ S then marg J nbr x xj S else 0) =
      ∑ S ∈ U.powerset, (if i ∈ S then 0 else marg J nbr x xj S) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro S _; split_ifs <;> ring
  have h2 := single_le_sum (f := fun S => if i ∈ S then 0 else marg J nbr x xj S)
    (fun S hS => by
      split_ifs
      · exact le_rfl
      · exact (marg_pos hx hxj (mem_powerset.1 hS)).le) (empty_mem_powerset U)
  simp only [notMem_empty, if_false] at h2
  have := marg_pos (nbr := nbr) hx hxj (empty_subset U)
  linarith

/-- **Inequality (2) for an indicator.** -/
theorem entropy_indicator (hx : ∀ i ∈ U, 0 < x i) (hxj : ∀ j ∈ J, 0 < xj j) (D : Finset ι)
    (hD : D ⊆ U) :
    ∑ j ∈ J, log (1 + xj j) * ((∑ S ∈ U.powerset,
        if (nbr j ∩ S).Nonempty ∧ nbr j ∩ S ⊆ D then marg J nbr x xj S else 0) /
          Ztot U J nbr x xj) ≤
      ∑ i ∈ D, Kent (pmarg U J nbr x xj i) (x i) := by
  set μ := marg J nbr x xj with hμ
  set Zt := Ztot U J nbr x xj with hZt_def
  set pm := pmarg U J nbr x xj with hpm_def
  have hZt : 0 < Zt := Ztot_pos U J nbr x xj hx hxj
  have hμpos : ∀ S ∈ U.powerset, 0 < μ S := fun S hS => marg_pos hx hxj (mem_powerset.1 hS)
  have hpm0 : ∀ i ∈ D, 0 < pm i := fun i hi => pmarg_pos U J nbr x xj hx hxj (hD hi)
  have hpm1 : ∀ i, pm i < 1 := fun i => pmarg_lt_one U J nbr x xj hx hxj i
  set num : ι → ℝ := fun i => ∑ S ∈ U.powerset, if i ∈ S then μ S else 0 with hnum
  have hnum_eq : ∀ i, num i = pm i * Zt := fun i => by
    simp only [hpm_def, pmarg, num]; rw [← hZt_def]; field_simp; rfl
  set E := U \ D with hE
  have hUED : U = E ∪ D := (sdiff_union_of_subset hD).symm
  have hED : Disjoint E D := sdiff_disjoint
  set Q : Finset ι → ℝ := fun T => (∏ i ∈ T, pm i) * ∏ i ∈ D \ T, (1 - pm i) with hQ
  have hQpos : ∀ T, T ⊆ D → 0 < Q T := fun T hT => by
    simp only [hQ]
    apply mul_pos (prod_pos fun i hi => hpm0 i (hT hi))
    exact prod_pos fun i _ => by linarith [hpm1 i]
  have hQsum : ∑ T ∈ D.powerset, Q T = 1 := by
    have := prod_add pm (fun i => 1 - pm i) D
    simp only [add_sub_cancel, prod_const_one] at this
    exact this.symm
  set ρ : Finset ι → ℝ := fun S => μ (S ∩ E) * Q (S ∩ D) with hρ
  have hρpos : ∀ S ∈ U.powerset, 0 < ρ S := fun S hS => by
    have hSU := mem_powerset.1 hS
    apply mul_pos (hμpos _ (mem_powerset.2 (inter_subset_left.trans hSU)))
    exact hQpos _ inter_subset_right
  have hρsum : ∑ S ∈ U.powerset, ρ S ≤ Zt := by
    simp only [hρ]
    rw [sum_split_prod U E D hUED hED μ Q, hQsum, mul_one, hZt_def, Ztot]
    apply sum_le_sum_of_subset_of_nonneg (powerset_mono.2 sdiff_subset)
    intro S hS _; exact (hμpos S hS).le
  -- Gibbs' inequality
  have hgibbs : Zt - ∑ S ∈ U.powerset, ρ S ≤ ∑ S ∈ U.powerset, μ S * log (μ S / ρ S) := by
    rw [hZt_def, Ztot, ← sum_sub_distrib]
    apply sum_le_sum; intro S hS
    have h1 := hμpos S hS; have h2 := hρpos S hS
    have := one_sub_inv_le_log_of_pos (div_pos h1 h2)
    rw [inv_div] at this
    have := mul_le_mul_of_nonneg_left this h1.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ h1.ne'] at this
    exact this
  -- the logarithm of the likelihood ratio
  set ℓ : κ → ℝ := fun j => log (1 + xj j)
  set ev : κ → Finset ι → Prop := fun j S => (nbr j ∩ S).Nonempty ∧ nbr j ∩ S ⊆ D
  have hlog : ∀ S ∈ U.powerset, log (μ S / ρ S) =
      ∑ i ∈ D, (if i ∈ S then log (x i) else 0) - ∑ j ∈ J, (if ev j S then ℓ j else 0) -
        ∑ i ∈ D, (if i ∈ S then log (pm i) else log (1 - pm i)) := by
    intro S hS
    have hSU := mem_powerset.1 hS
    have hSE : S ∩ E ⊆ U := inter_subset_left.trans hSU
    have h1 := hμpos S hS
    have h2 := hμpos _ (mem_powerset.2 hSE)
    have h3 := hQpos _ (inter_subset_right : S ∩ D ⊆ D)
    simp only [hρ]
    rw [log_div h1.ne' (mul_pos h2 h3).ne', log_mul h2.ne' h3.ne', hμ,
      log_marg hx hxj hSU, log_marg hx hxj hSE]
    -- the vertex terms
    have hv : ∑ i ∈ S, log (x i) - ∑ i ∈ S ∩ E, log (x i) =
        ∑ i ∈ D, (if i ∈ S then log (x i) else 0) := by
      rw [← sum_inter_add_sum_sdiff S E (fun i => log (x i)), ← sum_filter]
      have : S \ E = D.filter (fun i => i ∈ S) := by
        ext i; simp only [mem_sdiff, mem_filter, hE]
        constructor
        · rintro ⟨hiS, hiE⟩
          exact ⟨by by_contra h; exact hiE ⟨hSU hiS, h⟩, hiS⟩
        · rintro ⟨hiD, hiS⟩; exact ⟨hiS, fun h => h.2 hiD⟩
      rw [this]; ring
    -- the neighborhood terms
    have hn : ∑ j ∈ J, (if Disjoint (nbr j) S then log (1 + xj j) else 0) -
        ∑ j ∈ J, (if Disjoint (nbr j) (S ∩ E) then log (1 + xj j) else 0) =
        -∑ j ∈ J, (if ev j S then ℓ j else 0) := by
      rw [← sum_sub_distrib, ← sum_neg_distrib]
      apply sum_congr rfl; intro j _
      have hiff : Disjoint (nbr j) (S ∩ E) ↔ nbr j ∩ S ⊆ D := by
        rw [disjoint_left]
        constructor
        · intro h i hi
          rw [mem_inter] at hi
          by_contra hiD
          exact h hi.1 (mem_inter.2 ⟨hi.2, mem_sdiff.2 ⟨hSU hi.2, hiD⟩⟩)
        · intro h i hi hiSE
          rw [mem_inter] at hiSE
          exact (mem_sdiff.1 hiSE.2).2 (h (mem_inter.2 ⟨hi, hiSE.1⟩))
      have hdis : Disjoint (nbr j) S ↔ ¬ (nbr j ∩ S).Nonempty := by
        rw [disjoint_iff_inter_eq_empty, not_nonempty_iff_eq_empty]
      simp only [ev, ℓ]
      by_cases hA : (nbr j ∩ S).Nonempty <;> by_cases hB : nbr j ∩ S ⊆ D
      · rw [if_neg (by rw [hdis]; exact not_not.2 hA), if_pos (hiff.2 hB), if_pos ⟨hA, hB⟩]; ring
      · rw [if_neg (by rw [hdis]; exact not_not.2 hA), if_neg (by rw [hiff]; exact hB),
          if_neg (by tauto)]; ring
      · have h0 : nbr j ∩ S = ∅ := not_nonempty_iff_eq_empty.1 hA
        rw [if_pos (hdis.2 hA), if_pos (hiff.2 (by rw [h0]; exact empty_subset _)),
          if_neg (by tauto)]; ring
      · exact (hB (by rw [not_nonempty_iff_eq_empty.1 hA]; exact empty_subset _)).elim
    -- the product reference law
    have hq : log (Q (S ∩ D)) = ∑ i ∈ D, (if i ∈ S then log (pm i) else log (1 - pm i)) := by
      simp only [hQ]
      have hp1 : (∏ i ∈ S ∩ D, pm i) ≠ 0 :=
        (prod_pos fun i hi => hpm0 i (mem_inter.1 hi).2).ne'
      have hp2 : (∏ i ∈ D \ (S ∩ D), (1 - pm i)) ≠ 0 :=
        (prod_pos fun i _ => by linarith [hpm1 i]).ne'
      rw [log_mul hp1 hp2, log_prod (fun i hi => (hpm0 i (mem_inter.1 hi).2).ne'),
        log_prod (fun i _ => by linarith [hpm1 i]), sum_ite]
      have e1 : D.filter (fun i => i ∈ S) = S ∩ D := by
        ext i; simp [and_comm]
      have e2 : D.filter (fun i => i ∉ S) = D \ (S ∩ D) := by
        ext i; simp
      rw [e1, e2]
    rw [hq]
    linarith [hv, hn]
  -- expand the expectations
  have hexp : ∑ S ∈ U.powerset, μ S * log (μ S / ρ S) =
      ∑ i ∈ D, log (x i) * num i - ∑ j ∈ J, ℓ j * (∑ S ∈ U.powerset,
        if ev j S then μ S else 0) -
        ∑ i ∈ D, (log (pm i) * num i + log (1 - pm i) * (Zt - num i)) := by
    rw [sum_congr rfl fun S hS => by rw [hlog S hS]]
    have : ∀ S ∈ U.powerset, μ S * (∑ i ∈ D, (if i ∈ S then log (x i) else 0) -
        ∑ j ∈ J, (if ev j S then ℓ j else 0) -
        ∑ i ∈ D, (if i ∈ S then log (pm i) else log (1 - pm i))) =
        ∑ i ∈ D, log (x i) * (if i ∈ S then μ S else 0) -
          ∑ j ∈ J, ℓ j * (if ev j S then μ S else 0) -
          ∑ i ∈ D, (log (pm i) * (if i ∈ S then μ S else 0) +
            log (1 - pm i) * (μ S - if i ∈ S then μ S else 0)) := by
      intro S _
      rw [mul_sub, mul_sub, mul_sum, mul_sum, mul_sum]
      congr 1; congr 1
      · apply sum_congr rfl; intro i _; split_ifs <;> ring
      · apply sum_congr rfl; intro j _; split_ifs <;> ring
      · apply sum_congr rfl; intro i _; split_ifs <;> ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_sub_distrib, sum_comm, sum_comm (s := U.powerset)
      (t := J), sum_comm (s := U.powerset) (t := D)]
    simp only [← mul_sum, sum_add_distrib, sum_sub_distrib]
    rfl
  have hmain : 0 ≤ ∑ i ∈ D, log (x i) * num i - ∑ j ∈ J, ℓ j * (∑ S ∈ U.powerset,
        if ev j S then μ S else 0) -
        ∑ i ∈ D, (log (pm i) * num i + log (1 - pm i) * (Zt - num i)) := by
    rw [← hexp]; linarith
  -- divide by the total mass
  have hfin : ∑ j ∈ J, ℓ j * ((∑ S ∈ U.powerset, if ev j S then μ S else 0) / Zt) =
      (∑ j ∈ J, ℓ j * (∑ S ∈ U.powerset, if ev j S then μ S else 0)) / Zt := by
    rw [div_eq_mul_inv, sum_mul]; apply sum_congr rfl; intro j _; ring
  have hfin2 : ∑ i ∈ D, Kent (pm i) (x i) =
      (∑ i ∈ D, log (x i) * num i -
        ∑ i ∈ D, (log (pm i) * num i + log (1 - pm i) * (Zt - num i))) / Zt := by
    rw [div_eq_mul_inv, sub_mul, sum_mul, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl; intro i hi
    rw [hnum_eq, Kent, log_div (hx i (hD hi)).ne' (hpm0 i hi).ne']
    field_simp
    ring
  change ∑ j ∈ J, ℓ j * ((∑ S ∈ U.powerset, if ev j S then μ S else 0) / Zt) ≤
    ∑ i ∈ D, Kent (pm i) (x i)
  rw [hfin, hfin2]
  apply div_le_div_of_nonneg_right _ hZt.le
  linarith

end

theorem mn_eq_of_min {b : ι → ℝ} {W : Finset ι} {i : ι} (hi : i ∈ W)
    (hmin : ∀ k ∈ W, b i ≤ b k) : mn b W = b i := by
  unfold mn; rw [dif_pos ⟨i, hi⟩]
  exact le_antisymm (inf'_le _ hi) (le_inf' _ _ hmin)

theorem mn_split {b b' : ι → ℝ} {D W : Finset ι} {c₀ : ℝ}
    (hsub : ∀ i ∈ W, i ∉ D → b i = 0 ∧ b' i = 0) (hD : ∀ i ∈ D, b i = b' i + c₀)
    (hb' : ∀ i, 0 ≤ b' i) (hb : ∀ i, 0 ≤ b i) :
    mn b W = c₀ * (if W.Nonempty ∧ W ⊆ D then 1 else 0) + mn b' W := by
  by_cases hW : W.Nonempty
  · by_cases hWD : W ⊆ D
    · obtain ⟨i, hi, hmin⟩ := exists_min_image W b' hW
      rw [mn_eq_of_min hi hmin, if_pos ⟨hW, hWD⟩,
        mn_eq_of_min (b := b) hi (fun k hk => by rw [hD i (hWD hi), hD k (hWD hk)]; linarith [hmin k hk])]
      rw [hD i (hWD hi)]; ring
    · obtain ⟨i, hi, hiD⟩ := not_subset.1 hWD
      obtain ⟨h1, h2⟩ := hsub i hi hiD
      rw [mn_eq_of_min (b := b) hi (fun k _ => by rw [h1]; exact hb k),
        mn_eq_of_min (b := b') hi (fun k _ => by rw [h2]; exact hb' k), h1, h2, if_neg (by tauto)]
      ring
  · rw [not_nonempty_iff_eq_empty] at hW
    subst hW; simp [mn_empty]

section

variable (U : Finset ι) (J : Finset κ) (nbr : κ → Finset ι) (x : ι → ℝ) (xj : κ → ℝ)

/-- **Inequality (2)** for nonnegative constants, by the layer-cake decomposition. -/
theorem entropy_general (hx : ∀ i ∈ U, 0 < x i) (hxj : ∀ j ∈ J, 0 < xj j) (b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) :
    ∑ j ∈ J, log (1 + xj j) * ((∑ S ∈ U.powerset, marg J nbr x xj S * mn b (nbr j ∩ S)) /
          Ztot U J nbr x xj) ≤
      ∑ i ∈ U, b i * Kent (pmarg U J nbr x xj i) (x i) := by
  induction h : (U.filter (fun i => 0 < b i)).card using Nat.strong_induction_on
    generalizing b with
  | _ n ih =>
  set D := U.filter (fun i => 0 < b i) with hD_def
  by_cases hDne : D.Nonempty
  · set c₀ := D.inf' hDne b with hc₀
    obtain ⟨i₀, hi₀, hi₀eq⟩ := exists_mem_eq_inf' hDne b
    set b' : ι → ℝ := fun i => if i ∈ D then b i - c₀ else b i with hb'_def
    have hc₀le : ∀ i ∈ D, c₀ ≤ b i := fun i hi => inf'_le _ hi
    have hb' : ∀ i, 0 ≤ b' i := fun i => by
      simp only [hb'_def]; split_ifs with h
      · linarith [hc₀le i h]
      · exact hb i
    have hcard : (U.filter (fun i => 0 < b' i)).card < n := by
      rw [← h]
      have hsub : U.filter (fun i => 0 < b' i) ⊆ D.erase i₀ := by
        intro i hi
        rw [mem_filter] at hi
        have hiD : i ∈ D := by
          by_contra hn
          have : b' i = b i := by simp only [hb'_def]; rw [if_neg hn]
          rw [this] at hi
          exact hn (mem_filter.2 hi)
        refine mem_erase.2 ⟨?_, hiD⟩
        rintro rfl
        have : b' i = 0 := by simp only [hb'_def]; rw [if_pos hiD, ← hi₀eq]; ring
        linarith [hi.2]
      calc (U.filter (fun i => 0 < b' i)).card ≤ (D.erase i₀).card := card_le_card hsub
        _ < D.card := card_erase_lt_of_mem hi₀
    have ih' := ih _ hcard b' hb' rfl
    have hind := entropy_indicator U J nbr x xj hx hxj D (filter_subset _ _)
    have hsplit : ∀ j, ∀ S ∈ U.powerset, mn b (nbr j ∩ S) =
        c₀ * (if (nbr j ∩ S).Nonempty ∧ nbr j ∩ S ⊆ D then 1 else 0) + mn b' (nbr j ∩ S) := by
      intro j S hS
      apply mn_split _ _ hb' hb
      · intro i hi hiD
        have hiU : i ∈ U := mem_powerset.1 hS (mem_inter.1 hi).2
        have hb0 : b i = 0 := by
          have : ¬ 0 < b i := fun h' => hiD (mem_filter.2 ⟨hiU, h'⟩)
          exact le_antisymm (not_lt.1 this) (hb i)
        refine ⟨hb0, ?_⟩
        simp only [hb'_def]; rw [if_neg hiD, hb0]
      · intro i hi; simp only [hb'_def]; rw [if_pos hi]; ring
    have hL : ∑ j ∈ J, log (1 + xj j) * ((∑ S ∈ U.powerset, marg J nbr x xj S *
        mn b (nbr j ∩ S)) / Ztot U J nbr x xj) =
        c₀ * ∑ j ∈ J, log (1 + xj j) * ((∑ S ∈ U.powerset,
          if (nbr j ∩ S).Nonempty ∧ nbr j ∩ S ⊆ D then marg J nbr x xj S else 0) /
            Ztot U J nbr x xj) +
        ∑ j ∈ J, log (1 + xj j) * ((∑ S ∈ U.powerset, marg J nbr x xj S *
          mn b' (nbr j ∩ S)) / Ztot U J nbr x xj) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro j _
      rw [sum_congr rfl fun S hS => by rw [hsplit j S hS]]
      have : ∀ S ∈ U.powerset, marg J nbr x xj S * (c₀ * (if (nbr j ∩ S).Nonempty ∧
          nbr j ∩ S ⊆ D then 1 else 0) + mn b' (nbr j ∩ S)) =
          c₀ * (if (nbr j ∩ S).Nonempty ∧ nbr j ∩ S ⊆ D then marg J nbr x xj S else 0) +
            marg J nbr x xj S * mn b' (nbr j ∩ S) := fun S _ => by split_ifs <;> ring
      rw [sum_congr rfl this, sum_add_distrib, ← mul_sum]
      ring
    have hR : ∑ i ∈ U, b i * Kent (pmarg U J nbr x xj i) (x i) =
        c₀ * ∑ i ∈ D, Kent (pmarg U J nbr x xj i) (x i) +
          ∑ i ∈ U, b' i * Kent (pmarg U J nbr x xj i) (x i) := by
      rw [hD_def, sum_filter, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro i hi
      by_cases h1 : 0 < b i
      · have hiD : i ∈ D := mem_filter.2 ⟨hi, h1⟩
        simp only [hb'_def, if_pos hiD, if_pos h1]; ring
      · have hiD : i ∉ D := fun h' => h1 (mem_filter.1 h').2
        simp only [hb'_def, if_neg hiD, if_neg h1]; ring
    rw [hL, hR]
    have hc0 : 0 < c₀ := by rw [hc₀, hi₀eq]; exact (mem_filter.1 hi₀).2
    nlinarith [mul_le_mul_of_nonneg_left hind hc0.le]
  · -- all constants vanish on `U`
    have hb0 : ∀ i ∈ U, b i = 0 := fun i hi => by
      have : ¬ 0 < b i := fun h' => hDne ⟨i, mem_filter.2 ⟨hi, h'⟩⟩
      exact le_antisymm (not_lt.1 this) (hb i)
    have hL : ∀ j ∈ J, ∑ S ∈ U.powerset, marg J nbr x xj S * mn b (nbr j ∩ S) = 0 := by
      intro j _
      apply sum_eq_zero; intro S hS
      by_cases hW : (nbr j ∩ S).Nonempty
      · obtain ⟨i, hi⟩ := hW
        have h0 := hb0 i (mem_powerset.1 hS (mem_inter.1 hi).2)
        rw [mn_eq_of_min hi (fun k _ => by rw [h0]; exact hb k), h0, mul_zero]
      · rw [not_nonempty_iff_eq_empty.1 hW, mn_empty, mul_zero]
    have e1 : ∑ j ∈ J, log (1 + xj j) * ((∑ S ∈ U.powerset, marg J nbr x xj S *
        mn b (nbr j ∩ S)) / Ztot U J nbr x xj) = 0 := by
      apply sum_eq_zero; intro j hj; rw [hL j hj]; simp
    have e2 : ∑ i ∈ U, b i * Kent (pmarg U J nbr x xj i) (x i) = 0 := by
      apply sum_eq_zero; intro i hi; rw [hb0 i hi]; simp
    rw [e1, e2]

end

end DaviesKangOccupancy

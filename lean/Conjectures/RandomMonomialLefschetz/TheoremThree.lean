import Conjectures.RandomMonomialLefschetz.LemmaEight
import Conjectures.RandomMonomialLefschetz.LemmaSeven
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Hilbert function in three variables is not unimodal

Theorem 3 of the written proof. All scales are measured by `r = p^(1/3)`, so `L = 1 / r`.
-/

namespace RandomMonomialLefschetz

open Finset Filter Topology

/-- A sequence that is smaller at `d > t` than at `t` and rises from `d` to `d + 1` is not
unimodal. -/
theorem not_isUnimodal {h : ℕ → ℕ} {t d : ℕ} (htd : t < d) (h1 : h d < h t) (h2 : h d < h (d + 1)) :
    ¬ IsUnimodal h := by
  intro hu
  have h3 : ∃ i, t ≤ i ∧ i < d ∧ h (i + 1) < h i := by
    by_contra hne
    push Not at hne
    have : ∀ k, t ≤ k → k ≤ d → h t ≤ h k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ k hk ih => intro hkd; exact (ih (by omega)).trans (hne k hk (by omega))
    exact absurd (this d htd.le le_rfl) (not_le.mpr h1)
  obtain ⟨i, -, hid, hlt⟩ := h3
  exact absurd (hu i d hid.le hlt) (not_le.mpr h2)

/-- If `B` has no element of degree at most `t`, all monomials of degree `t` lie outside the
ideal. -/
theorem cnt_eq_choose {B : Set (Fin 3 →₀ ℕ)} {t : ℕ} (hB : ∀ g ∈ B, t < g.degree) :
    cnt B t = (t + 2).choose 2 := by
  rw [← card_mons 2 t, cnt, ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, mem_coe, mem_mons, and_iff_right_iff_imp]
  rintro hu ⟨g, hg, hgu⟩
  have := hB g hg
  have := Finsupp.degree_mono hgu
  omega

/-- The scales `16^k d`. The probability that all good events fail decreases geometrically. -/
theorem prob_no_good_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {D d m : ℕ} (hd : 1 ≤ d)
    {G : ℕ → Finset (Fin 3 →₀ ℕ) → Prop}
    (hG1 : ∀ k < m, DependsOnlyOn (G k) {g | 16 ^ k * d < 8 * top g ∧ top g ≤ 16 ^ k * d + 1})
    (hG2 : ∀ k < m, lossConst ≤ Pr (low 3 D) p (G k)) :
    ∀ j ≤ m, Pr (low 3 D) p (fun B => ∀ k < j, ¬ G k B) ≤ (1 - lossConst) ^ j := by
  intro j
  induction j with
  | zero => intro _; rw [pow_zero]; exact Pr_le_one hp hp1
  | succ j ih =>
    intro hj
    have hdep : DependsOnlyOn (fun B => ∀ k < j, ¬ G k B) {g | 8 * top g ≤ 16 ^ j * d} :=
      fun A B hAB => propext (forall₂_congr fun k hk => not_congr (iff_of_eq
        (hG1 k (by omega) A B fun g hg => hAB g (by
          have h1 : 16 ^ (k + 1) ≤ 16 ^ j := Nat.pow_le_pow_right (by norm_num) hk
          have h2 := Nat.mul_le_mul_right d h1
          have h3 : 1 ≤ 16 ^ k := Nat.one_le_pow _ _ (by norm_num)
          have h4 := hg.2
          have h5 : 1 ≤ 16 ^ k * d := Nat.mul_pos h3 hd
          change 8 * top g ≤ 16 ^ j * d
          rw [pow_succ] at h2
          nlinarith))))
    have hdep2 : DependsOnlyOn (fun B => ¬ G j B) {g | 16 ^ j * d < 8 * top g} :=
      fun A B hAB => congrArg Not (hG1 j (by omega) A B fun g hg => hAB g hg.1)
    have h1 : Pr (low 3 D) p (fun B => ∀ k < j + 1, ¬ G k B) =
        Pr (low 3 D) p (fun B => (∀ k < j, ¬ G k B) ∧ ¬ G j B) :=
      Pr_congr fun B _ => by
        constructor
        · exact fun h => ⟨fun k hk => h k (by omega), h j (by omega)⟩
        · rintro ⟨h1, h2⟩ k hk
          rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with h | rfl
          · exact h1 k h
          · exact h2
    rw [h1, Pr_and_of_disjoint hdep hdep2 (Set.disjoint_left.mpr fun g h2 h3 => by
      have h2 : 8 * top g ≤ 16 ^ j * d := h2
      have h3 : 16 ^ j * d < 8 * top g := h3
      omega), pow_succ, Pr_not]
    have := hG2 j (by omega)
    have := Pr_le_one (U := low 3 D) (E := G j) hp hp1
    exact mul_le_mul (ih (by omega)) (by linarith) (by linarith)
      ((Pr_nonneg hp hp1).trans (ih (by omega)))

theorem lossConst_le : lossConst ≤ 1 / 2 := by
  unfold lossConst
  have : Real.exp (-(2 * 9234)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  exact mul_le_of_le_one_right (by norm_num) this

/-- The bound behind Theorem 3: `m` scales `16^k d`, a degree `t` below them and a level `a`. -/
theorem prob_isUnimodal_le {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) {D d m t : ℕ} (hd : 16 ≤ d)
    (hpd : p * ((16 ^ m * d : ℕ) : ℝ) ^ 2 ≤ 1) (hD : 16 ^ m * d + 1 < D) (htd : t < d)
    {η : ℝ} (hη : ∀ k < m, Ex (low 3 D) p (fun B => cnt (B : Set (Fin 3 →₀ ℕ)) (16 ^ k * d)) ≤
      η * ((t + 2).choose 2 : ℕ))
    {M : Set (Fin 3 →₀ ℕ)} (hM : ∀ g ∈ M, D ≤ g.degree) :
    Pr (low 3 D) p (fun B => IsUnimodal (cnt (B ∪ M))) ≤
      (1 - lossConst) ^ m + p * ((16 ^ m * d : ℕ) + 2 : ℝ) ^ 2 + p * ((t : ℝ) + 1) ^ 3 + m * η := by
  classical
  have hp1 : p ≤ 1 := by linarith
  have hle : ∀ k < m, 16 ^ k * d ≤ 16 ^ m * d := fun k hk =>
    Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by norm_num) hk.le)
  have hge : ∀ k, d ≤ 16 ^ k * d := fun k => Nat.le_mul_of_pos_left d (by positivity)
  have h7 : ∀ k, ∃ G : Finset (Fin 3 →₀ ℕ) → Prop, k < m →
      DependsOnlyOn G {g | 16 ^ k * d < 8 * top g ∧ top g ≤ 16 ^ k * d + 1} ∧
      lossConst ≤ Pr (low 3 D) p G ∧ ∀ B, G B → ¬ HasLoss B (16 ^ k * d) := fun k => by
    by_cases hk : k < m
    · have h1 : p * ((16 ^ k * d : ℕ) : ℝ) ^ 2 ≤ 1 := le_trans (by
        have : ((16 ^ k * d : ℕ) : ℝ) ≤ ((16 ^ m * d : ℕ) : ℝ) := by exact_mod_cast hle k hk
        gcongr) hpd
      obtain ⟨G, h⟩ := lemma_7 (D := D) hp hp2 (hd.trans (hge k)) h1
        (by have := hle k hk; omega)
      exact ⟨G, fun _ => h⟩
    · exact ⟨fun _ => True, fun h => absurd h hk⟩
  choose G hG using h7
  let Q₁ : Finset (Fin 3 →₀ ℕ) := box fun i => if i = 2 then {0} else range (16 ^ m * d + 2)
  let Q₂ : Finset (Fin 3 →₀ ℕ) := box fun _ => range (t + 1)
  have hc1 : #Q₁ = (16 ^ m * d + 2) ^ 2 := by
    simp only [Q₁]; rw [card_box, Fin.prod_univ_three]; simp [sq]
  have hc2 : #Q₂ = (t + 1) ^ 3 := by simp only [Q₂]; rw [card_box]; simp
  have hchoose : 0 < (t + 2).choose 2 := Nat.choose_pos (by omega)
  have hsub : ∀ B ⊆ low 3 D, IsUnimodal (cnt ((B : Set (Fin 3 →₀ ℕ)) ∪ M)) →
      (((∀ k < m, ¬ G k B) ∨ ∃ g ∈ Q₁, g ∈ B) ∨ ∃ g ∈ Q₂, g ∈ B) ∨
        ∃ k ∈ range m, (((t + 2).choose 2 : ℕ) : ℝ) ≤ cnt (B : Set (Fin 3 →₀ ℕ)) (16 ^ k * d) := by
    intro B _ hu
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨⟨⟨k, hk, hGk⟩, e1⟩, e2⟩, e3⟩ := hcon
    have hkD := hle k hk
    have hkd := hge k
    have hv : middle (16 ^ k * d) ∉ up (B : Set (Fin 3 →₀ ℕ)) := by
      rintro ⟨g, hg, hgv⟩
      refine e1 g (mem_box.mpr fun i => ?_) hg
      have h0 := hgv 0
      have h1 := hgv 1
      have h2 := hgv 2
      rw [middle_zero] at h0
      rw [middle_one] at h1
      rw [middle_two] at h2
      fin_cases i
      · simp only [Fin.zero_eta]; rw [ite_eq_right (by decide), mem_range]; omega
      · simp only [Fin.mk_one]; rw [ite_eq_right (by decide), mem_range]; omega
      · simp only [Fin.reduceFinMk]; rw [ite_eq_left trivial, mem_singleton]; omega
    have h1 := cnt_lt_of_not_hasLoss ((hG k hk).2.2 B hGk) hv
    have h2 : cnt (B : Set (Fin 3 →₀ ℕ)) t = (t + 2).choose 2 := cnt_eq_choose fun g hg => by
      by_contra hle
      push Not at hle
      exact e2 g (mem_box.mpr fun i => mem_range.mpr
        (Nat.lt_succ_of_le ((Finsupp.le_degree i g).trans hle))) hg
    have h3 : cnt (B : Set (Fin 3 →₀ ℕ)) (16 ^ k * d) < (t + 2).choose 2 := by
      exact_mod_cast e3 k (mem_range.mpr hk)
    refine not_isUnimodal (t := t) (d := 16 ^ k * d) (by omega) ?_ ?_ hu
    · rw [cnt_union _ hM (by omega), cnt_union _ hM (by omega), h2]; exact h3
    · rw [cnt_union _ hM (by omega), cnt_union _ hM (by omega)]; omega
  refine (Pr_mono hp.le hp1 hsub).trans ((Pr_or_le hp.le hp1).trans (add_le_add
    ((Pr_or_le hp.le hp1).trans (add_le_add ((Pr_or_le hp.le hp1).trans
      (add_le_add ?_ ?_)) ?_)) ?_))
  · exact prob_no_good_le hp.le hp1 (by omega) (fun k hk => (hG k hk).1)
      (fun k hk => (hG k hk).2.1) m le_rfl
  · refine (Pr_hit_le hp1 _ _ hp.le).trans (le_of_eq ?_)
    rw [hc1]; push_cast; ring
  · refine (Pr_hit_le hp1 _ _ hp.le).trans (le_of_eq ?_)
    rw [hc2]; push_cast; ring
  · refine (Pr_exists_le hp.le hp1 _ _).trans ?_
    calc _ ≤ ∑ _k ∈ range m, η := sum_le_sum fun k hk => by
          refine (Pr_markov hp.le hp1 (fun B _ => by positivity)
            (by exact_mod_cast hchoose)).trans ?_
          rw [div_le_iff₀ (by exact_mod_cast hchoose)]
          exact hη k (mem_range.mp hk)
      _ = m * η := by simp

/-- The bound with parameters that depend only on the target `δ`, in terms of `r = p^(1/3)`. -/
theorem exists_params_three {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ r₀ > 0, ∃ C : ℝ, ∀ (r : ℝ) (D : ℕ), 0 < r → r ≤ r₀ → C < D * r →
      ∀ M : Set (Fin 3 →₀ ℕ), (∀ g ∈ M, D ≤ g.degree) →
        Pr (low 3 D) (r ^ 3) (fun B => IsUnimodal (cnt (B ∪ M))) ≤ δ := by
  set ε := δ / 8 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 - lossConst) ^ m ≤ δ / 4 := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - lossConst)
      (by linarith [lossConst_le]) (by linarith [lossConst_pos])
    exact (h1.eventually (ge_mem_nhds (by positivity : 0 < δ / 4))).exists
  set η := δ / (4 * (m + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨A, hA1, hA⟩ : ∃ A : ℝ, 1 ≤ A ∧ ∀ x ≥ A, 1 + Real.log x ≤ η * ε ^ 2 / 108 * x := by
    have h1 := (Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).add Real.isLittleO_log_id_atTop
    obtain ⟨A, hA⟩ := eventually_atTop.mp (h1.def (by positivity : 0 < η * ε ^ 2 / 108))
    refine ⟨max A 1, le_max_right _ _, fun x hx => ?_⟩
    have h2 := hA x ((le_max_left _ _).trans hx)
    have hx0 : 0 ≤ x := zero_le_one.trans ((le_max_right _ _).trans hx)
    rw [id, Real.norm_of_nonneg hx0] at h2
    exact (le_abs_self _).trans h2
  set C : ℝ := 16 ^ m * (A + 1) + 2 with hC
  have h16 : (1 : ℝ) ≤ 16 ^ m := one_le_pow₀ (by norm_num)
  have hC1 : 1 ≤ C := by nlinarith
  refine ⟨min (min ε (1 / 16)) (δ / (4 * C ^ 2)), by positivity, C, fun r D hr hr0 hD M hM => ?_⟩
  have hrε : r ≤ ε := hr0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr16 : r ≤ 1 / 16 := hr0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrC : r * C ^ 2 ≤ δ / 4 := by
    have := (le_div_iff₀ (by positivity)).mp (hr0.trans (min_le_right _ _))
    linarith
  set t := ⌊ε / r⌋₊ with ht
  set d := ⌈A / r⌉₊ with hd
  have ht1 : (t : ℝ) * r ≤ ε := by
    have := Nat.floor_le (a := ε / r) (by positivity)
    rwa [le_div_iff₀ hr] at this
  have ht2 : ε ≤ (t + 1) * r := by
    have := (Nat.lt_floor_add_one (ε / r)).le
    rwa [div_le_iff₀ hr] at this
  have hd1 : A ≤ d * r := by
    have := Nat.le_ceil (A / r)
    rwa [div_le_iff₀ hr] at this
  have hd2 : (d : ℝ) * r ≤ A + r := by
    have := (Nat.ceil_lt_add_one (a := A / r) (by positivity)).le
    have h1 := mul_le_mul_of_nonneg_right this hr.le
    rwa [add_mul, div_mul_cancel₀ _ hr.ne', one_mul] at h1
  have hN : (((16 ^ m * d : ℕ) : ℝ) + 2) * r ≤ C := by
    push_cast
    have : (16 : ℝ) ^ m * (d * r) ≤ 16 ^ m * (A + 1) := by gcongr; linarith
    nlinarith
  have hb : r ^ 3 * (((16 ^ m * d : ℕ) : ℝ) + 2) ^ 2 ≤ δ / 4 := by
    calc r ^ 3 * (((16 ^ m * d : ℕ) : ℝ) + 2) ^ 2 = r * ((((16 ^ m * d : ℕ) : ℝ) + 2) * r) ^ 2 := by
          ring
      _ ≤ r * C ^ 2 := by gcongr
      _ ≤ _ := hrC
  have hd16 : 16 ≤ d := by
    have h1 : (16 : ℝ) * r ≤ d * r := by linarith
    exact_mod_cast le_of_mul_le_mul_right h1 hr
  have htd : t < d := by
    have h1 : (t : ℝ) * r < d * r := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right h1 hr.le
  have hDN : 16 ^ m * d + 1 < D := by
    have h1 := lt_of_mul_lt_mul_right (hN.trans_lt hD) hr.le
    have h2 : 16 ^ m * d + 2 < D := by exact_mod_cast h1
    omega
  have hr3 : r ^ 3 ≤ 1 / 2 := by
    calc r ^ 3 ≤ (1 / 16) ^ 3 := by gcongr
      _ ≤ _ := by norm_num
  have hpd : r ^ 3 * ((16 ^ m * d : ℕ) : ℝ) ^ 2 ≤ 1 := by
    refine le_trans ?_ (hb.trans (by linarith))
    gcongr
    linarith
  have hch : ε ^ 2 / (2 * r ^ 2) ≤ (((t + 2).choose 2 : ℕ) : ℝ) := by
    rw [Nat.cast_choose_two]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have h1 : ε ^ 2 ≤ ((t + 1) * r) ^ 2 := by gcongr
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ t + 1) (sq_nonneg r)]
  refine (prob_isUnimodal_le (η := η) (by positivity) hr3 hd16 hpd hDN htd (fun k hk => ?_)
    hM).trans ?_
  · have hk1 : 16 ^ k * d ≤ 16 ^ m * d :=
      Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by norm_num) hk.le)
    have hk2 : d ≤ 16 ^ k * d := Nat.le_mul_of_pos_left d (by positivity)
    set N := 16 ^ k * d with hNdef
    have hk1' : (N : ℝ) ≤ ((16 ^ m * d : ℕ) : ℝ) := by exact_mod_cast hk1
    have hk2' : (d : ℝ) ≤ N := by exact_mod_cast hk2
    set x := (N : ℝ) * r with hx
    have hxA : A ≤ x := hd1.trans (by rw [hx]; gcongr)
    have hx0 : 0 < x := by linarith
    have h3 : r ^ 3 * (N : ℝ) ^ 3 = x ^ 3 := by rw [hx]; ring
    refine (Ex_cnt_le (by positivity) hr3 (by omega) (by omega) (le_trans (by gcongr) hpd) (by
      rw [h3]; exact one_le_pow₀ (by linarith))).trans ?_
    rw [h3, Real.log_pow]
    calc 18 / (r ^ 3 * (N : ℝ)) * (3 + ((3 : ℕ) : ℝ) * Real.log x)
        = 54 / (r ^ 2 * x) * (1 + Real.log x) := by
          rw [hx]; push_cast; field_simp; ring
      _ ≤ 54 / (r ^ 2 * x) * (η * ε ^ 2 / 108 * x) := by gcongr; exact hA x hxA
      _ = η * (ε ^ 2 / (2 * r ^ 2)) := by field_simp; ring
      _ ≤ _ := by gcongr
  · have hb2 : r ^ 3 * ((t : ℝ) + 1) ^ 3 ≤ δ / 4 := by
      rw [← mul_pow]
      calc (r * ((t : ℝ) + 1)) ^ 3 ≤ (2 * ε) ^ 3 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 3
            nlinarith
        _ ≤ (2 * ε) ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
        _ = δ / 4 := by rw [hε]; ring
    have hb3 : m * η ≤ δ / 4 := by
      rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- **Theorem 3.** Let `n = 3`, `p → 0` and `p D^3 → ∞` along a filter `l`, for example along all
integers or along an infinite set of integers `D`. Let `J` be a monomial ideal generated in degrees
at least `D`. Then the probability that the Hilbert function of the quotient by `I + J` is unimodal
tends to `0`. -/
theorem theorem_3 (K : Type*) [Field K] {l : Filter ℕ} {p : ℕ → unitInterval}
    (hp : Tendsto (fun D => (p D : ℝ)) l (𝓝 0))
    (hpD : Tendsto (fun D => (p D : ℝ) * (D : ℝ) ^ 3) l atTop)
    {M : ℕ → Set (Fin 3 →₀ ℕ)} (hM : ∀ D, ∀ m ∈ M D, D ≤ m.degree) :
    Tendsto (fun D => prob₁ 3 D (p D) fun B =>
      IsUnimodal (hilb (monIdeal K B ⊔ monIdeal K (M D)))) l (𝓝 0) := by
  have hn0' : (0 : ℝ) < ((3 : ℕ) : ℝ)⁻¹ := by positivity
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨r₀, hr₀, C, h⟩ := exists_params_three (δ := min (δ / 2) 1) (by positivity)
    (min_le_right _ _)
  have h1 : Tendsto (fun D => (p D : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹) l (𝓝 0) := by
    have := hp.rpow_const (p := ((3 : ℕ) : ℝ)⁻¹) (.inr hn0'.le)
    rwa [Real.zero_rpow hn0'.ne'] at this
  have h2 : Tendsto (fun D => ((p D : ℝ) * (D : ℝ) ^ 3) ^ ((3 : ℕ) : ℝ)⁻¹) l atTop :=
    (tendsto_rpow_atTop hn0').comp hpD
  filter_upwards [h1.eventually (ge_mem_nhds hr₀), h2.eventually_gt_atTop C,
    hpD.eventually_gt_atTop 0] with D hD1 hD2 hD3
  have hp0 : 0 < (p D : ℝ) := by
    rcases (p D).2.1.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hD3; exact absurd hD3 (lt_irrefl _)
  have hr : ((p D : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹) ^ 3 = p D := Real.rpow_inv_natCast_pow (p D).2.1 (by omega)
  have h3 := h ((p D : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹) D (Real.rpow_pos_of_pos hp0 _) hD1 (by
    rwa [Real.mul_rpow (p D).2.1 (by positivity), Real.pow_rpow_inv_natCast (by positivity) (by omega),
      mul_comm] at hD2) (M D) (hM D)
  rw [hr] at h3
  have h4 : 0 ≤ prob₁ 3 D (p D) fun B => IsUnimodal (hilb (monIdeal K B ⊔ monIdeal K (M D))) :=
    MeasureTheory.measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h4, prob₁_eq]
  have h5 : ∀ B : Finset (Fin 3 →₀ ℕ), hilb (monIdeal K (B : Set (Fin 3 →₀ ℕ)) ⊔ monIdeal K (M D)) =
      cnt ((B : Set (Fin 3 →₀ ℕ)) ∪ M D) := fun B => by
    funext d
    rw [monIdeal_sup, hilb_monIdeal, cnt]
  simp only [h5]
  linarith [min_le_left (δ / 2) (1 : ℝ)]

end RandomMonomialLefschetz

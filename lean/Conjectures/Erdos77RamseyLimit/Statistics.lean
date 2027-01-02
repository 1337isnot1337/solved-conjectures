import Conjectures.Erdos77RamseyLimit.Row

/-!
# The two covering statistics

Definitions of `Z`, `f`, `A`, `B` and the two inverse thresholds, the finite covering bounds,
and the endpoint identities for both statistics.
-/

set_option linter.unusedSectionVars false

namespace Erdos77RamseyLimit

open Filter Topology Finset

/-- The largest cochromatic number of a graph of order `n`. -/
noncomputable def Z (n : ℕ) : ℕ := ⨆ G : SimpleGraph (Fin n), zeta G

/-- The largest ratio of chromatic number to clique number over graphs of order `n`. -/
noncomputable def f (n : ℕ) : ℝ := ⨆ G : SimpleGraph (Fin n), (chi G : ℝ) / G.cliqueNum

/-- The least value of `max (α, ω)` over graphs of order `n`. -/
noncomputable def h (n : ℕ) : ℕ := ⨅ G : SimpleGraph (Fin n), hom G

/-- The least value of `α ω` over graphs of order `n`. -/
noncomputable def p (n : ℕ) : ℕ := ⨅ G : SimpleGraph (Fin n), G.indepNum * G.cliqueNum

/-- The normalized cochromatic statistic. -/
noncomputable def A (n : ℕ) : ℝ := Z n * lg n / n

/-- The normalized square root of the largest chromatic ratio. -/
noncomputable def B (n : ℕ) : ℝ := lg n * √(f n / n)

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem univ_iso : Nonempty (G.induce ((univ : Finset V) : Set V) ≃g G) := by
  rw [coe_univ]; exact ⟨SimpleGraph.induceUnivIso G⟩

theorem chi_le_iff_cov (k : ℕ) : chi G ≤ k ↔ Cov (Ind G) univ k := by
  obtain ⟨e⟩ := univ_iso G
  rw [← chi_induce_le_iff, chi_iso e]

theorem zeta_le_iff_cov (k : ℕ) : zeta G ≤ k ↔ Cov (Homog G) univ k := by
  obtain ⟨e⟩ := univ_iso G
  rw [← zeta_induce_le_iff, zeta_iso e]

theorem chi_le_card : chi G ≤ Fintype.card V :=
  (chi_le_iff_cov G _).2 (by simpa using cov_card (hered_ind G) univ)

theorem card_le_chi_mul : Fintype.card V ≤ chi G * G.indepNum := by
  have h := (chi_le_iff_cov G _).1 le_rfl
  simpa using h.card_le fun S _ hS => SimpleGraph.IsIndepSet.card_le_indepNum hS

theorem homog_card_le {S : Finset V} (hS : Homog G S) : S.card ≤ hom G :=
  hS.elim (fun h => h.card_le_cliqueNum.trans (le_max_right _ _))
    (fun h => (SimpleGraph.IsIndepSet.card_le_indepNum h).trans (le_max_left _ _))

theorem card_le_zeta_mul : Fintype.card V ≤ zeta G * hom G := by
  have h := (zeta_le_iff_cov G _).1 le_rfl
  simpa using h.card_le fun S _ hS => homog_card_le G hS

theorem one_le_chi [Nonempty V] : 1 ≤ chi G := by
  have := card_le_chi_mul G
  have h2 : 0 < Fintype.card V := Fintype.card_pos
  by_contra h
  rw [show chi G = 0 by omega] at this; omega

theorem one_le_zeta [Nonempty V] : 1 ≤ zeta G := by
  have := card_le_zeta_mul G
  have h2 : 0 < Fintype.card V := Fintype.card_pos
  by_contra h
  rw [show zeta G = 0 by omega] at this; omega

theorem one_le_hom [Nonempty V] : 1 ≤ hom G := (one_le_indep G).trans (le_max_left _ _)

theorem exists_ind (U : Finset V) :
    ∃ S ⊆ U, Ind G S ∧ S.card = (G.induce (U : Set V)).indepNum := by
  by_contra hc
  push Not at hc
  rcases Nat.eq_zero_or_pos (G.induce (U : Set V)).indepNum with h0 | h0
  · exact hc ∅ (by simp) (hered_ind G).emp (by simp [h0])
  · have := (indep_induce_le_iff G U ((G.induce (U : Set V)).indepNum - 1)).2 fun S hS hi => by
      have h1 := (indep_induce_le_iff G U _).1 le_rfl S hS hi
      have h2 := hc S hS hi
      omega
    omega

theorem exists_homog (U : Finset V) :
    ∃ S ⊆ U, Homog G S ∧ S.card = hom (G.induce (U : Set V)) := by
  by_contra hc
  push Not at hc
  rcases Nat.eq_zero_or_pos (hom (G.induce (U : Set V))) with h0 | h0
  · exact hc ∅ (by simp) (hered_homog G).emp (by simp [h0])
  · have := (hom_induce_le_iff G U (hom (G.induce (U : Set V)) - 1)).2 fun S hS hi => by
      have h1 := (hom_induce_le_iff G U _).1 le_rfl S hS hi
      have h2 := hc S hS hi
      omega
    omega

theorem zeta_le_Z : zeta G ≤ Z (Fintype.card V) := by
  obtain ⟨G', ⟨e⟩⟩ := exists_fin G _ rfl
  rw [zeta_iso e]; exact le_ciSup (Set.finite_range _).bddAbove G'

theorem ratio_le_f : (chi G : ℝ) / G.cliqueNum ≤ f (Fintype.card V) := by
  obtain ⟨G', ⟨e⟩⟩ := exists_fin G _ rfl
  rw [chi_iso e, clique_iso e]
  exact le_ciSup (f := fun G : SimpleGraph (Fin (Fintype.card V)) => (chi G : ℝ) / G.cliqueNum)
    (Set.finite_range _).bddAbove G'

theorem h_le_hom : h (Fintype.card V) ≤ hom G := by
  obtain ⟨G', ⟨e⟩⟩ := exists_fin G _ rfl
  rw [hom_iso e]; exact ciInf_le (OrderBot.bddBelow _) G'

theorem p_le : p (Fintype.card V) ≤ G.indepNum * G.cliqueNum := by
  obtain ⟨G', ⟨e⟩⟩ := exists_fin G _ rfl
  rw [indep_iso e, clique_iso e]
  exact ciInf_le (f := fun G : SimpleGraph (Fin (Fintype.card V)) => G.indepNum * G.cliqueNum)
    (OrderBot.bddBelow _) G'

end Basic

theorem exists_Z (n : ℕ) : ∃ G : SimpleGraph (Fin n), zeta G = Z n := exists_eq_ciSup_of_finite
theorem exists_f (n : ℕ) : ∃ G : SimpleGraph (Fin n), (chi G : ℝ) / G.cliqueNum = f n :=
  exists_eq_ciSup_of_finite
theorem exists_h (n : ℕ) : ∃ G : SimpleGraph (Fin n), hom G = h n := exists_eq_ciInf_of_finite
theorem exists_p (n : ℕ) : ∃ G : SimpleGraph (Fin n), G.indepNum * G.cliqueNum = p n :=
  exists_eq_ciInf_of_finite

theorem fin_nonempty {n : ℕ} (hn : 1 ≤ n) : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩

theorem one_le_h {n : ℕ} (hn : 1 ≤ n) : 1 ≤ h n := by
  have := fin_nonempty hn
  obtain ⟨G, hG⟩ := exists_h n
  rw [← hG]; exact one_le_hom G

theorem one_le_p {n : ℕ} (hn : 1 ≤ n) : 1 ≤ p n := by
  have := fin_nonempty hn
  obtain ⟨G, hG⟩ := exists_p n
  rw [← hG]; exact Nat.mul_pos (one_le_indep G) (one_le_clique G)

theorem exists_order {m n : ℕ} (hmn : m ≤ n) :
    ∃ U : Finset (Fin n), Fintype.card (U : Set (Fin n)) = m := by
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hmn)
  exact ⟨U, by simpa using hU⟩

theorem h_mono {m n : ℕ} (hmn : m ≤ n) : h m ≤ h n := by
  obtain ⟨G, hG⟩ := exists_h n
  obtain ⟨U, hU⟩ := exists_order hmn
  rw [← hG, ← hU]
  exact (h_le_hom (G.induce (U : Set (Fin n)))).trans (hom_induce_le G U)

theorem p_mono {m n : ℕ} (hmn : m ≤ n) : p m ≤ p n := by
  obtain ⟨G, hG⟩ := exists_p n
  obtain ⟨U, hU⟩ := exists_order hmn
  rw [← hG, ← hU]
  exact (p_le (G.induce (U : Set (Fin n)))).trans
    (Nat.mul_le_mul (indep_induce_le G U) (clique_induce_le G U))

theorem h_le_iff (n k : ℕ) : h n ≤ k ↔ n ≤ r k := by
  rw [le_r_iff]
  constructor
  · intro hk; obtain ⟨G, hG⟩ := exists_h n; exact ⟨G, hG ▸ hk⟩
  · rintro ⟨G, hG⟩; have := h_le_hom G; rw [Fintype.card_fin] at this; exact this.trans hG

theorem p_le_iff (n k : ℕ) : p n ≤ k ^ 2 ↔ n ≤ q k := by
  rw [le_q_iff]
  constructor
  · intro hk; obtain ⟨G, hG⟩ := exists_p n; exact ⟨G, hG ▸ hk⟩
  · rintro ⟨G, hG⟩; have := p_le G; rw [Fintype.card_fin] at this; exact this.trans hG

/-- The cochromatic row of the common estimate. -/
noncomputable def rowA : Row where
  d := 1
  H n := h n
  T := r
  F n := Z n
  hd := .inl rfl
  one_le hn := by exact_mod_cast one_le_h hn
  mono _ hmn := by exact_mod_cast h_mono hmn
  thr {n k} _ _ := by rw [Nat.cast_le]; exact h_le_iff n k
  low {n} hn := by
    obtain ⟨G, hG⟩ := exists_h n
    have h1 := card_le_zeta_mul G
    have h2 := zeta_le_Z G
    rw [Fintype.card_fin] at h1 h2
    have h3 : (0 : ℝ) < h n := by exact_mod_cast one_le_h hn
    have h4 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [pow_one, inv_le_iff_one_le_mul₀ h3, div_mul_eq_mul_div, one_le_div h4]
    rw [← hG]
    exact_mod_cast h1.trans (Nat.mul_le_mul_right _ h2)
  up {n} hn := by
    obtain ⟨G, hG⟩ := exists_Z n
    have hpos : ∀ m, 1 ≤ m → (0 : ℝ) < h m := fun m hm => by exact_mod_cast one_le_h hm
    obtain ⟨k, hk, hk'⟩ := greedy (hered_homog G) (fun j => ((h j : ℝ) ^ 1)⁻¹)
      (fun m n hm hmn => by
        have := hpos m hm
        simp only [pow_one]
        exact inv_anti₀ this (by exact_mod_cast h_mono hmn)) 1 zero_le_one univ (by
        intro W _ hW
        obtain ⟨S, hS, hi, hc⟩ := exists_homog G W
        have h1 := h_le_hom (G.induce (W : Set (Fin n)))
        rw [show Fintype.card (W : Set (Fin n)) = W.card by simp, ← hc] at h1
        have h2 := one_le_h (card_pos.2 hW)
        refine ⟨S, hS, hi, card_pos.1 (by omega), ?_⟩
        rw [one_mul, pow_one, ← div_eq_mul_inv, one_le_div (by exact_mod_cast h2)]
        exact_mod_cast h1)
    have h1 : Z n ≤ k := hG ▸ (zeta_le_iff_cov G k).2 hk
    rw [one_mul, card_univ, Fintype.card_fin] at hk'
    exact div_le_div_of_nonneg_right ((by exact_mod_cast h1 : (Z n : ℝ) ≤ k).trans hk') (by positivity)
  T_pos := one_le_r
  T_le hk := (lg_r_le_lg_q hk).trans (lg_q_le _ hk)
  T_ge := lg_r_ge

theorem sqrt_p_sq (n : ℕ) : √(p n : ℝ) ^ 2 = p n := Real.sq_sqrt (by positivity)

/-- The chromatic row of the common estimate. -/
noncomputable def rowB : Row where
  d := 2
  H n := √(p n)
  T := q
  F := f
  hd := .inr rfl
  one_le hn := Real.one_le_sqrt.2 (by exact_mod_cast one_le_p hn)
  mono _ hmn := Real.sqrt_le_sqrt (by exact_mod_cast p_mono hmn)
  thr {n k} _ _ := by
    rw [Real.sqrt_le_left (by positivity), ← p_le_iff]; exact_mod_cast Iff.rfl
  low {n} hn := by
    have := fin_nonempty hn
    obtain ⟨G, hG⟩ := exists_p n
    have h1 := card_le_chi_mul G
    have h2 := ratio_le_f G
    rw [Fintype.card_fin] at h1 h2
    have h3 : (0 : ℝ) < p n := by exact_mod_cast one_le_p hn
    have h4 : (0 : ℝ) < n := by exact_mod_cast hn
    have h5 : (0 : ℝ) < G.cliqueNum := by exact_mod_cast one_le_clique G
    rw [sqrt_p_sq, inv_le_iff_one_le_mul₀ h3, div_mul_eq_mul_div, one_le_div h4]
    rw [div_le_iff₀ h5] at h2
    have h1' : (n : ℝ) ≤ chi G * G.indepNum := by exact_mod_cast h1
    have hG' : (G.indepNum : ℝ) * G.cliqueNum = p n := by exact_mod_cast hG
    calc (n : ℝ) ≤ _ := h1'
      _ ≤ f n * G.cliqueNum * G.indepNum := by gcongr
      _ = _ := by rw [← hG']; ring
  up {n} hn := by
    have := fin_nonempty hn
    obtain ⟨G, hG⟩ := exists_f n
    have h5 : (0 : ℝ) < G.cliqueNum := by exact_mod_cast one_le_clique G
    obtain ⟨k, hk, hk'⟩ := greedy (hered_ind G) (fun j => (√(p j : ℝ) ^ 2)⁻¹)
      (fun m n hm hmn => by
        have : (0 : ℝ) < p m := by exact_mod_cast one_le_p hm
        simp only [sqrt_p_sq]
        exact inv_anti₀ this (by exact_mod_cast p_mono hmn)) G.cliqueNum h5.le univ (by
        intro W _ hW
        obtain ⟨S, hS, hi, hc⟩ := exists_ind G W
        have h1 := p_le (G.induce (W : Set (Fin n)))
        rw [show Fintype.card (W : Set (Fin n)) = W.card by simp, ← hc] at h1
        have h2 := one_le_p (card_pos.2 hW)
        have h3 := Nat.mul_le_mul_left S.card (clique_induce_le G W)
        refine ⟨S, hS, hi, card_pos.1 (by by_contra h0; rw [show S.card = 0 by omega] at h1; omega), ?_⟩
        rw [sqrt_p_sq, ← mul_assoc, ← div_eq_mul_inv, one_le_div (by exact_mod_cast h2), mul_comm]
        exact_mod_cast h1.trans h3)
    have h1 : chi G ≤ k := (chi_le_iff_cov G k).2 hk
    rw [card_univ, Fintype.card_fin] at hk'
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← hG, div_le_iff₀ h5, mul_comm]
    exact (by exact_mod_cast h1 : (chi G : ℝ) ≤ k).trans hk'
  T_pos := one_le_q
  T_le hk := lg_q_le _ hk
  T_ge hk := (lg_r_ge hk).trans (lg_r_le_lg_q (by omega))

theorem rowA_rt (x : ℝ) : rowA.rt x = x := by simp [Row.rt, rowA]
theorem rowB_rt (x : ℝ) : rowB.rt x = √x := by
  rw [Row.rt, Real.sqrt_eq_rpow]; norm_num [rowB]

theorem rowA_D : rowA.D = A := by
  funext n; rw [Row.D, rowA_rt, A]; simp only [rowA]; ring
theorem rowB_D : rowB.D = B := by funext n; rw [Row.D, rowB_rt, B]; rfl

/-- The finite covering bounds: `1 / h(n) ≤ Z(n) / n ≤ n⁻¹ ∑_{j ≤ n} 1 / h(j)` and
`1 / p(n) ≤ f(n) / n ≤ n⁻¹ ∑_{j ≤ n} 1 / p(j)`. -/
theorem common_estimate {n : ℕ} (hn : 1 ≤ n) :
    ((h n : ℝ)⁻¹ ≤ Z n / n ∧ (Z n : ℝ) / n ≤ (∑ j ∈ Icc 1 n, (h j : ℝ)⁻¹) / n) ∧
    ((p n : ℝ)⁻¹ ≤ f n / n ∧ f n / n ≤ (∑ j ∈ Icc 1 n, (p j : ℝ)⁻¹) / n) := by
  have a1 := rowA.low hn
  have a2 := rowA.up hn
  have b1 := rowB.low hn
  have b2 := rowB.up hn
  simp only [rowA, rowB, avg, pow_one, sqrt_p_sq] at a1 a2 b1 b2
  exact ⟨⟨a1, a2⟩, b1, b2⟩

/-- The tail estimate for the two statistics, with the explicit constant three.  In both parts the
series over `n > N` converges, is nonnegative and is at most the stated average. -/
theorem tail_estimate {N : ℕ} (hN : 1 ≤ N) :
    (Summable (fun n : ℕ => if N < n then ((Z n : ℝ) / n - 1 / h n) / n else 0) ∧
      0 ≤ ∑' n : ℕ, (if N < n then ((Z n : ℝ) / n - 1 / h n) / n else 0) ∧
      ∑' n : ℕ, (if N < n then ((Z n : ℝ) / n - 1 / h n) / n else 0)
        ≤ 3 * ((∑ j ∈ Icc 1 N, (h j : ℝ)⁻¹) / N)) ∧
    (Summable (fun n : ℕ => if N < n then (√(f n / n) - 1 / √(p n)) / n else 0) ∧
      0 ≤ ∑' n : ℕ, (if N < n then (√(f n / n) - 1 / √(p n)) / n else 0) ∧
      ∑' n : ℕ, (if N < n then (√(f n / n) - 1 / √(p n)) / n else 0)
        ≤ 3 * √((∑ j ∈ Icc 1 N, (p j : ℝ)⁻¹) / N)) := by
  have a := rowA.tail hN
  have b := rowB.tail hN
  simp only [rowA_rt, rowB_rt, Row.v, avg, Row.u, one_div] at a b ⊢
  simp only [rowA, rowB, pow_one, sqrt_p_sq] at a b
  exact ⟨a, b⟩

/-- The averages in `tail_estimate` are `O(1 / log N)`. -/
theorem average_bound {N : ℕ} (hN : 2 ≤ N) :
    (∑ j ∈ Icc 1 N, (h j : ℝ)⁻¹) / N ≤ 18 / lg N ∧
    √((∑ j ∈ Icc 1 N, (p j : ℝ)⁻¹) / N) ≤ 18 / lg N := by
  have a := rowA.rt_v_le hN
  have b := rowB.rt_v_le hN
  simp only [rowA_rt, rowB_rt, Row.v, avg, Row.u] at a b
  simp only [rowA, rowB, pow_one, sqrt_p_sq] at a b
  exact ⟨a, b⟩

theorem A_nonneg (n : ℕ) : 0 ≤ A n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [A]
  · rw [← rowA_D]; exact rowA.D_nonneg h
theorem B_nonneg (n : ℕ) : 0 ≤ B n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [B]
  · rw [← rowB_D]; exact rowB.D_nonneg h
theorem A_le (n : ℕ) : A n ≤ 18 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [A]
  · rw [← rowA_D]; exact rowA.D_le h
theorem B_le (n : ℕ) : B n ≤ 18 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [B]
  · rw [← rowB_D]; exact rowB.D_le h
theorem bd_A : Bd atTop A := rowA_D ▸ rowA.bd_D
theorem bd_B : Bd atTop B := rowB_D ▸ rowB.bd_D

/-! ### The named exponents -/

/-- The lower diagonal Ramsey exponent, `liminf (log R(k,k)) / k`. -/
noncomputable def expL : ℝ := liminf (fun k : ℕ => lg (R k k) / k) atTop
/-- The upper diagonal Ramsey exponent, `limsup (log R(k,k)) / k`. -/
noncomputable def expD : ℝ := limsup (fun k : ℕ => lg (R k k) / k) atTop
/-- The lower limit of `B`. -/
noncomputable def expm : ℝ := liminf B atTop
/-- The upper limit of `B`. -/
noncomputable def expM : ℝ := limsup B atTop

theorem lim_congr {α : Type*} {l : Filter α} [l.NeBot] {f g : α → ℝ} (hg : Bd l g)
    (h : Tendsto (fun x => f x - g x) l (𝓝 0)) :
    Bd l f ∧ limsup f l = limsup g l ∧ liminf f l = liminf g l := by
  have hf : Bd l f := by
    obtain ⟨K, hK⟩ := hg
    obtain ⟨K', hK'⟩ := bd_of_tendsto h
    exact ⟨K' + K, by filter_upwards [hK, hK'] with x h1 h2
                      calc |f x| = |(f x - g x) + g x| := by ring_nf
                        _ ≤ _ := abs_add_le _ _
                        _ ≤ _ := add_le_add h2 h1⟩
  have h1 : ∀ ε > 0, ∀ᶠ x in l, |f x - g x| < ε := fun ε hε => by
    simpa using h.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < ε by simpa))
  refine ⟨hf, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine limsup_le_limsup_of hf hg fun c hc ε hε => ?_
    filter_upwards [hc, h1 ε hε] with x h2 h3; linarith [(abs_lt.1 h3).2]
  · refine limsup_le_limsup_of hg hf fun c hc ε hε => ?_
    filter_upwards [hc, h1 ε hε] with x h2 h3; linarith [(abs_lt.1 h3).1]
  · refine liminf_le_liminf_of hf hg fun c hc ε hε => ?_
    filter_upwards [hc, h1 ε hε] with x h2 h3; linarith [(abs_lt.1 h3).2]
  · refine liminf_le_liminf_of hg hf fun c hc ε hε => ?_
    filter_upwards [hc, h1 ε hε] with x h2 h3; linarith [(abs_lt.1 h3).1]

theorem shift_aux : Tendsto (fun k : ℕ => lg (R (k + 1) (k + 1)) / (k + 1 : ℕ) - rowA.e k)
    atTop (𝓝 0) := by
  have h4 : Tendsto (fun k : ℕ => (4 : ℝ) / k) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 4
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [eventually_ge_atTop 1] with k hk
  have h1 : R (k + 1) (k + 1) = r k + 1 := by have := r_eq k; have := R_pos k k; omega
  have hr := one_le_r hk
  have hr0 : (1 : ℝ) ≤ r k := by exact_mod_cast hr
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : lg (r k) ≤ lg (R (k + 1) (k + 1)) := lg_mono (by linarith) (by rw [h1]; push_cast; linarith)
  have h3 : lg (R (k + 1) (k + 1)) ≤ 1 + lg (r k) := by
    rw [← lg_two, ← lg_mul (by norm_num) (by linarith)]
    exact lg_mono (by rw [h1]; positivity) (by rw [h1]; push_cast; linarith)
  have h5 : lg (r k) ≤ 3 * k := rowA.T_le hk
  have h6 := lg_nonneg hr0
  have e : rowA.e k = lg (r k) / k := rfl
  rw [e, Real.norm_eq_abs, abs_le]
  push_cast
  have h7 : lg (r k) / k ≤ 3 := by rwa [div_le_iff₀ (by linarith)]
  have h8 : lg (r k) / (k + 1) = lg (r k) / k - lg (r k) / k / (k + 1) := by field_simp; ring
  have h9 : lg (r k) / k / (k + 1) ≤ 3 / k := by
    gcongr; linarith
  have h10 : lg (r k) / (k + 1) ≤ lg (R (k + 1) (k + 1)) / (k + 1) := by gcongr
  have h11 : lg (R (k + 1) (k + 1)) / (k + 1) ≤ (1 + lg (r k)) / (k + 1) := by gcongr
  have h12 : (1 + lg (r k)) / (k + 1) = 1 / (k + 1) + lg (r k) / (k + 1) := by ring
  have h13 : 1 / ((k : ℝ) + 1) ≤ 1 / k := by gcongr; linarith
  have h14 : 0 ≤ lg (r k) / k / (k + 1) := by positivity
  have h15 : (4 : ℝ) / k = 3 / k + 1 / k := by ring
  have h16 : (0 : ℝ) ≤ 3 / k := by positivity
  have h17 : (0 : ℝ) ≤ 1 / k := by positivity
  constructor <;> linarith

theorem expD_eq : expD = limsup rowA.e atTop := by
  rw [← (lim_congr rowA.bd_e shift_aux).2.1, expD, ← limsup_nat_add _ 1]

theorem expL_eq : expL = liminf rowA.e atTop := by
  rw [← (lim_congr rowA.bd_e shift_aux).2.2, expL, ← liminf_nat_add _ 1]

theorem bd_R : Bd atTop (fun k : ℕ => lg (R k k) / k) := by
  obtain ⟨K, hK⟩ := (lim_congr rowA.bd_e shift_aux).1
  exact ⟨K, (eventually_atTop.2 (by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hK
    exact ⟨N + 1, fun b hb => by
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      exact hN c (by omega)⟩))⟩

/-- The cochromatic endpoint identities, for the order threshold and for `R(k,k)`. -/
theorem cochromatic_endpoints :
    limsup A atTop = limsup (fun k : ℕ => lg (r k) / k) atTop ∧
    liminf A atTop = liminf (fun k : ℕ => lg (r k) / k) atTop ∧
    limsup A atTop = expD ∧ liminf A atTop = expL := by
  rw [expD_eq, expL_eq, ← rowA_D]
  exact ⟨rowA.limsup_D, rowA.liminf_D, rowA.limsup_D, rowA.liminf_D⟩

/-- The product endpoint identities (due to Henriksson), proved here. -/
theorem product_endpoints :
    limsup B atTop = limsup (fun k : ℕ => lg (q k) / k) atTop ∧
    liminf B atTop = liminf (fun k : ℕ => lg (q k) / k) atTop := by
  rw [← rowB_D]; exact ⟨rowB.limsup_D, rowB.liminf_D⟩

theorem e_le_e {k : ℕ} (hk : 1 ≤ k) : rowA.e k ≤ rowB.e k := by
  have : lg (r k) ≤ lg (q k) := lg_r_le_lg_q hk
  simp only [Row.e, rowA, rowB]; gcongr

theorem expL_pos : 0 < expL := by rw [expL_eq]; linarith [rowA.liminf_e_pos]
theorem expL_le_D : expL ≤ expD := bd_R.liminf_le_limsup
theorem expm_le_M : expm ≤ expM := bd_B.liminf_le_limsup
theorem expD_le_M : expD ≤ expM := by
  rw [expD_eq, expM, ← rowB_D, rowB.limsup_D]
  refine limsup_le_limsup_of rowA.bd_e rowB.bd_e fun c hc ε hε => ?_
  filter_upwards [hc, eventually_ge_atTop 1] with k h1 h2; linarith [e_le_e h2]
theorem expL_le_m : expL ≤ expm := by
  rw [expL_eq, expm, ← rowB_D, rowB.liminf_D]
  refine liminf_le_liminf_of rowA.bd_e rowB.bd_e fun c hc ε hε => ?_
  filter_upwards [hc, eventually_ge_atTop 1] with k h1 h2; linarith [e_le_e h2]

end Erdos77RamseyLimit

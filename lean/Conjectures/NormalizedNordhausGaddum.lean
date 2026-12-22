import Conjectures.NormalizedNordhausGaddum.Dense
import Conjectures.NormalizedNordhausGaddum.Transport

/-!
# A normalized-Laplacian Nordhaus–Gaddum gap

For a finite simple graph `G`, `normLap G = D^{-1/2} (D - A) D^{-1/2}` (with `(√0)⁻¹ = 0`)
and `lambda2 G` is its second-smallest eigenvalue, i.e. the entry of index `card V - 2` of
Mathlib's decreasingly sorted `Matrix.IsHermitian.eigenvalues₀`.

Main theorem `normalized_nordhaus_gaddum`: there is an absolute constant `c > 0` such that every
simple graph on `n ≥ 3` vertices satisfies `λ₂(ℒ(G)) + λ₂(ℒ(Gᶜ)) ≤ 2 - c / √n`.

The proof has three parts:
* an explicit asymptotic argument for `n ≥ 10⁶⁰` with `c = 10⁻³⁰`
  (`sparse_false`, `dense_false`, assembled in `gap_large`);
* strict inequality `λ₂(G) + λ₂(Gᶜ) < 2` for every graph with `n ≥ 3` (`gap_pos`);
* finiteness of the set of graphs on `Fin n` for each `n < 10⁶⁰`, plus invariance of `λ₂`
  under relabelling (`lambda2_comap`).
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


section General

variable {V : Type*} [Fintype V]

lemma dot_single_left (m : V) (v : V → ℝ) : Pi.single m (1:ℝ) ⬝ᵥ v = v m := by
  simp [dotProduct, Pi.single_apply]

lemma sd_single (F : SimpleGraph V) (m : V) :
    ∑ l, dg F l * (Pi.single m (1:ℝ) : V → ℝ) l = dg F m := by
  simp [Pi.single_apply]

lemma sd_sub_smul (F : SimpleGraph V) (x w : V → ℝ) (c : ℝ) :
    ∑ l, dg F l * (x - c • w) l = ∑ l, dg F l * x l - c * ∑ l, dg F l * w l := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro l _; ring

lemma sd_add_smul (F : SimpleGraph V) (x w : V → ℝ) (c : ℝ) :
    ∑ l, dg F l * (x + c • w) l = ∑ l, dg F l * x l + c * ∑ l, dg F l * w l := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro l _; ring

omit [Fintype V] in
lemma rowv_eq_zero_of_not_adj (F : SimpleGraph V) {i j : V} (h : ¬ F.Adj i j) :
    rowv F i j = 0 := by
  simp [rowv, h]

omit [Fintype V] in
lemma rowv_eq_one_of_adj (F : SimpleGraph V) {i j : V} (h : F.Adj i j) : rowv F i j = 1 := by
  simp [rowv, h]

/-- If `λ₂(F) ≥ 1` and `F` has no isolated vertex, nonadjacent vertices have nested
neighbourhoods. -/
theorem kernel (F : SimpleGraph V) (h2 : 2 ≤ Fintype.card V) (hdeg : ∀ i, 1 ≤ dg F i)
    (hlam : 1 ≤ lambda2 F) {i j : V} (_hij : i ≠ j) (hna : ¬ F.Adj i j) {k : V}
    (hik : F.Adj i k) : F.Adj j k := by
  have hs : 0 < sdeg F := sdeg_pos_of F (i := i) (by have := hdeg i; linarith)
  have hneg : ∀ y : V → ℝ, ∑ l, dg F l * y l = 0 → aq F y y ≤ 0 := by
    intro y hy
    have h1 := adj_form_le F h2 hs y
    rw [hy] at h1
    have hq : 0 ≤ ∑ l, dg F l * y l * y l := Finset.sum_nonneg (fun l _ => by
      rw [mul_assoc]; exact mul_nonneg (dg_nonneg F l) (mul_self_nonneg _))
    have h3 : (1 - lambda2 F) * ∑ l, dg F l * y l * y l ≤ 0 := by nlinarith
    have e : lambda2 F * (0:ℝ) ^ 2 / sdeg F = 0 := by simp
    linarith
  have hdi : 0 < dg F i := by have := hdeg i; linarith
  have hdj : 0 < dg F j := by have := hdeg j; linarith
  set ei : V → ℝ := Pi.single i 1
  set ej : V → ℝ := Pi.single j 1
  set ek : V → ℝ := Pi.single k 1
  set r := dg F i / dg F j with hr
  set q := dg F k / dg F i with hq
  set y := ei - r • ej
  set z := ek - q • ei
  have hy0 : ∑ l, dg F l * y l = 0 := by
    simp only [y, sd_sub_smul, ei, ej, sd_single, hr]; field_simp; ring
  have hz0 : ∑ l, dg F l * z l = 0 := by
    simp only [z, sd_sub_smul, ek, ei, sd_single, hq]; field_simp; ring
  have hdoty : ∀ m, aq F y (Pi.single m 1) = rowv F m i - r * rowv F m j := by
    intro m
    rw [aq_single_right]
    simp only [y, sub_dotProduct, smul_dotProduct, smul_eq_mul, ei, ej, dot_single_left]
  have hrij : rowv F i j = 0 := rowv_eq_zero_of_not_adj F hna
  have hrji : rowv F j i = 0 := by rw [rowv_symm]; exact hrij
  have hyy : aq F y y = 0 := by
    have : aq F y y = aq F y ei - r * aq F y ej := by
      simp only [y, aq_sub_right, aq_smul_right]
    rw [this, hdoty, hdoty, rowv_self, rowv_self, hrij, hrji]; ring
  have hyz : aq F y z = rowv F k i - r * rowv F k j := by
    have : aq F y z = aq F y ek - q * aq F y ei := by
      simp only [z, aq_sub_right, aq_smul_right]
    rw [this, hdoty, hdoty, rowv_self, hrij]; ring
  have hall : ∀ t : ℝ, 0 ≤ 0 + 2 * (-aq F y z) * t + (-aq F z z) * t ^ 2 := by
    intro t
    have h1 := hneg (y + t • z) (by rw [sd_add_smul, hy0, hz0]; ring)
    have e : aq F (y + t • z) (y + t • z) = aq F y y + 2 * aq F y z * t + aq F z z * t ^ 2 := by
      rw [aq_add_left, aq_add_right, aq_add_right, aq_smul_left, aq_smul_left, aq_smul_right,
        aq_smul_right, aq_comm F z y]
      ring
    rw [e, hyy] at h1
    linarith
  have hd := disc_le hall
  have hyz0 : aq F y z = 0 := by nlinarith [sq_nonneg (aq F y z)]
  rw [hyz, rowv_symm F k i, rowv_eq_one_of_adj F hik] at hyz0
  by_contra hjk
  have : rowv F k j = 0 := rowv_eq_zero_of_not_adj F (fun h => hjk h.symm)
  rw [this] at hyz0
  linarith

lemma one_le_dg_of_adj (F : SimpleGraph V) {i j : V} (h : F.Adj i j) : 1 ≤ dg F i := by
  have : 0 < F.degree i := (F.degree_pos_iff_exists_adj i).mpr ⟨j, h⟩
  unfold dg; exact_mod_cast this

lemma exists_adj_of_dg (F : SimpleGraph V) {i : V} (h : 1 ≤ dg F i) : ∃ j, F.Adj i j := by
  have : 0 < F.degree i := by unfold dg at h; exact_mod_cast h
  exact (F.degree_pos_iff_exists_adj i).mp this

/-- A graph with an isolated vertex. -/
theorem isolated_case (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V) (v : V)
    (hv : dg G v = 0) : lambda2 G + lambda2 Gᶜ ≤ 5 / 3 := by
  have hG := lambda2_le_zero_of_isolated G (by omega) v hv
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  have hadj : Gᶜ.Adj v j := by
    rw [SimpleGraph.compl_adj]
    refine ⟨hj.symm, fun h => ?_⟩
    have := one_le_dg_of_adj G h
    linarith
  have hdv : dg Gᶜ v = (Fintype.card V : ℝ) - 1 := by rw [dg_compl, hv]; ring
  have hn3 : (3:ℝ) ≤ Fintype.card V := by exact_mod_cast h3
  have hdj := one_le_dg_of_adj Gᶜ hadj.symm
  have hp := lambda2_le_pair Gᶜ (by omega) hj.symm (by linarith) (by linarith)
  simp only [hadj, ↓reduceIte, mul_one] at hp
  have : 2 / (dg Gᶜ v + dg Gᶜ j) ≤ 2 / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

/-- A graph and its complement without isolated vertices. -/
theorem no_isolated_case (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V)
    (hdeg : ∀ i, 1 ≤ dg G i) (hdegc : ∀ i, 1 ≤ dg Gᶜ i) :
    lambda2 G ≤ 1 ∧ lambda2 Gᶜ ≤ 1 ∧ lambda2 G + lambda2 Gᶜ < 2 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩ := hne
  obtain ⟨j, hj⟩ := exists_adj_of_dg Gᶜ (hdegc i)
  obtain ⟨k, hk⟩ := exists_adj_of_dg G (hdeg i)
  rw [SimpleGraph.compl_adj] at hj
  obtain ⟨hij, hna⟩ := hj
  have hik : i ≠ k := G.ne_of_adj hk
  have hnc : ¬ Gᶜ.Adj i k := by simp [SimpleGraph.compl_adj, hk]
  have h1 : lambda2 G ≤ 1 := by
    have hp := lambda2_le_pair G (by omega) hij (by linarith [hdeg i]) (by linarith [hdeg j])
    simp only [hna, ↓reduceIte, mul_zero, zero_div, add_zero] at hp
    exact hp
  have h2 : lambda2 Gᶜ ≤ 1 := by
    have hp := lambda2_le_pair Gᶜ (by omega) hik (by linarith [hdegc i])
      (by linarith [hdegc k])
    simp only [hnc, ↓reduceIte, mul_zero, zero_div, add_zero] at hp
    exact hp
  refine ⟨h1, h2, ?_⟩
  by_contra hcon
  push Not at hcon
  have hl1 : 1 ≤ lambda2 G := by linarith
  have hl2 : 1 ≤ lambda2 Gᶜ := by linarith
  have hjk := kernel G (by omega) hdeg hl1 hij hna hk
  have hcij : Gᶜ.Adj i j := by rw [SimpleGraph.compl_adj]; exact ⟨hij, hna⟩
  have hkj := kernel Gᶜ (by omega) hdegc hl2 hik hnc hcij
  rw [SimpleGraph.compl_adj] at hkj
  exact hkj.2 hjk.symm

lemma one_le_dg_of_ne (F : SimpleGraph V) {i : V} (h : dg F i ≠ 0) : 1 ≤ dg F i := by
  unfold dg at h ⊢
  have : F.degree i ≠ 0 := by exact_mod_cast h
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

/-- Strict inequality for every graph with at least three vertices. -/
theorem gap_pos (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V) :
    lambda2 G + lambda2 Gᶜ < 2 := by
  by_cases hG : ∃ v, dg G v = 0
  · obtain ⟨v, hv⟩ := hG
    have := isolated_case G h3 v hv
    linarith
  by_cases hGc : ∃ v, dg Gᶜ v = 0
  · obtain ⟨v, hv⟩ := hGc
    have := isolated_case Gᶜ h3 v hv
    rw [compl_compl] at this
    linarith
  push Not at hG hGc
  exact (no_isolated_case G h3 (fun i => one_le_dg_of_ne G (hG i))
    (fun i => one_le_dg_of_ne Gᶜ (hGc i))).2.2

/-- The explicit asymptotic bound in the case without isolated vertices. -/
theorem asymp (G : SimpleGraph V) (hN : (10:ℝ) ^ 60 ≤ Fintype.card V)
    (hdeg : ∀ i, 1 ≤ dg G i) (hdegc : ∀ i, 1 ≤ dg Gᶜ i) :
    (1 / 10 ^ 30) / √(Fintype.card V : ℝ) ≤ (1 - lambda2 G) + (1 - lambda2 Gᶜ) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have h3 : 3 ≤ Fintype.card V := by
    have : (3:ℝ) ≤ Fintype.card V := le_trans (by norm_num) hN
    exact_mod_cast this
  obtain ⟨hθ', hβ', -⟩ := no_isolated_case G h3 hdeg hdegc
  by_contra hlt
  push Not at hlt
  set S := (1 - lambda2 G) + (1 - lambda2 Gᶜ) with hS
  have hS0 : 0 ≤ S := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hN
  have hsq : (10:ℝ) ^ 30 ≤ √n := by
    have := Real.sqrt_le_sqrt hN
    rwa [show (10:ℝ) ^ 60 = (10 ^ 30) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hsp : 0 < √n := lt_of_lt_of_le (by norm_num) hsq
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 1 / 10 ^ 30 := ⟨_, rfl⟩
  rw [← hc_def] at hlt
  have hSc : S * √n < c := by rwa [lt_div_iff₀ hsp] at hlt
  have hγ : S ^ 2 * n ≤ c ^ 2 := by
    have e : S ^ 2 * n = (S * √n) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn0.le]
    rw [e]
    have : 0 ≤ S * √n := mul_nonneg hS0 hsp.le
    nlinarith
  have hγc : S ≤ c ^ 2 := by
    have h1 : c / √n ≤ c / 10 ^ 30 :=
      div_le_div_of_nonneg_left (by rw [hc_def]; norm_num) (by norm_num) hsq
    have h2 : c / 10 ^ 30 = c ^ 2 := by rw [hc_def]; norm_num
    linarith
  have hiN : 1 / n ≤ 1 / 10 ^ 60 := one_div_le_one_div_of_le (by norm_num) hN
  have h : Hyp G c (1 / 10 ^ 60) :=
    { h2 := by omega
      hdeg := hdeg
      hdegc := hdegc
      hθ := by linarith
      hβ := by linarith
      hγ := hγ
      hγc := hγc
      hiN := hiN }
  have heps : 6 * c ^ 2 + 2 * 10 ^ 7 * (1 / 10 ^ 60 + c ^ 2) ≤ 1 / 10 ^ 50 := by
    rw [hc_def]; norm_num
  have heps' : 6 * c ^ 2 + 2 * 10 ^ 7 * (1 / 10 ^ 60 + c ^ 2) ≤ 1 / 10 ^ 5 := by
    rw [hc_def]; norm_num
  have hc2 : c ^ 2 ≤ 1 / 2 := by rw [hc_def]; norm_num
  by_cases hsp1 : sdeg G < n ^ 2 / 10 ^ 7
  · exact sparse_false h heps' hc2 hsp1
  by_cases hsp2 : sdeg Gᶜ < n ^ 2 / 10 ^ 7
  · exact sparse_false h.symm heps' hc2 hsp2
  push Not at hsp1 hsp2
  by_cases hss : sdeg G ≤ sdeg Gᶜ
  · exact dense_false h heps hc2 hsp1 hss
  · push Not at hss
    have hss' : sdeg Gᶜ ≤ sdeg Gᶜᶜ := by rw [compl_compl]; exact hss.le
    exact dense_false h.symm heps hc2 hsp2 hss'

/-- The bound for `n ≥ 10⁶⁰` with the explicit constant `10⁻³⁰`. -/
theorem gap_large (G : SimpleGraph V) (hN : (10:ℝ) ^ 60 ≤ Fintype.card V) :
    lambda2 G + lambda2 Gᶜ ≤ 2 - (1 / 10 ^ 30) / √(Fintype.card V : ℝ) := by
  have h3 : 3 ≤ Fintype.card V := by
    have : (3:ℝ) ≤ Fintype.card V := le_trans (by norm_num) hN
    exact_mod_cast this
  have hsq : 1 ≤ √(Fintype.card V : ℝ) := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (le_trans (by norm_num) hN)
  have hsmall : (1 / 10 ^ 30) / √(Fintype.card V : ℝ) ≤ 1 / 3 := by
    have : (1 / 10 ^ 30) / √(Fintype.card V : ℝ) ≤ 1 / 10 ^ 30 :=
      div_le_self (by norm_num) hsq
    linarith
  by_cases hG : ∃ v, dg G v = 0
  · obtain ⟨v, hv⟩ := hG
    have := isolated_case G h3 v hv
    linarith
  by_cases hGc : ∃ v, dg Gᶜ v = 0
  · obtain ⟨v, hv⟩ := hGc
    have := isolated_case Gᶜ h3 v hv
    rw [compl_compl] at this
    linarith
  push Not at hG hGc
  have := asymp G hN (fun i => one_le_dg_of_ne G (hG i)) (fun i => one_le_dg_of_ne Gᶜ (hGc i))
  linarith

end General

/-! ### Finitely many small graphs -/

theorem finite_pos (n : ℕ) (h3 : 3 ≤ n) :
    ∃ m : ℝ, 0 < m ∧ ∀ G : SimpleGraph (Fin n), m ≤ 2 - (lambda2 G + lambda2 Gᶜ) := by
  obtain ⟨G0, -, hG0⟩ := Finset.exists_min_image (Finset.univ : Finset (SimpleGraph (Fin n)))
    (fun G => 2 - (lambda2 G + lambda2 Gᶜ)) ⟨⊥, Finset.mem_univ _⟩
  refine ⟨2 - (lambda2 G0 + lambda2 G0ᶜ), ?_, fun G => hG0 G (Finset.mem_univ _)⟩
  have := gap_pos G0 (by simp [Fintype.card_fin]; omega)
  linarith

theorem uniform_small :
    ∃ m : ℝ, 0 < m ∧ ∀ n : ℕ, 3 ≤ n → n < 10 ^ 60 →
      ∀ G : SimpleGraph (Fin n), m ≤ 2 - (lambda2 G + lambda2 Gᶜ) := by
  let M : ℕ → ℝ := fun n => if h : 3 ≤ n then Classical.choose (finite_pos n h) else 1
  have hM : ∀ n, 0 < M n := by
    intro n
    by_cases h : 3 ≤ n
    · simp only [M, h, ↓reduceDIte]; exact (Classical.choose_spec (finite_pos n h)).1
    · simp only [M, h, ↓reduceDIte]; norm_num
  obtain ⟨n0, -, hn0⟩ := Finset.exists_min_image (Finset.range (10 ^ 60)) M
    ⟨0, by simp⟩
  refine ⟨M n0, hM n0, fun n h3 hn G => ?_⟩
  have h1 : M n0 ≤ M n := hn0 n (Finset.mem_range.mpr hn)
  have h2 : M n = Classical.choose (finite_pos n h3) := by simp only [M, h3, ↓reduceDIte]
  have h4 := (Classical.choose_spec (finite_pos n h3)).2 G
  rw [← h2] at h4
  linarith

/-! ### Main theorem -/

universe u

/-- **Normalized Nordhaus–Gaddum gap.** There is an absolute constant `c > 0` such that for
every simple graph `G` on `n ≥ 3` vertices (vertex type in any universe),
`λ₂(ℒ(G)) + λ₂(ℒ(Gᶜ)) ≤ 2 - c / √n`. -/
theorem normalized_nordhaus_gaddum :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      3 ≤ Fintype.card V → lambda2 G + lambda2 Gᶜ ≤ 2 - c / √(Fintype.card V : ℝ) := by
  obtain ⟨m, hm, hsmall⟩ := uniform_small
  refine ⟨min (1 / 10 ^ 30) m, lt_min (by norm_num) hm, ?_⟩
  intro V _ G h3
  have hsq : 1 ≤ √(Fintype.card V : ℝ) := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by have : (3:ℝ) ≤ Fintype.card V := by exact_mod_cast h3
                                linarith)
  have hsp : 0 < √(Fintype.card V : ℝ) := lt_of_lt_of_le one_pos hsq
  by_cases hN : (10:ℝ) ^ 60 ≤ Fintype.card V
  · have h1 := gap_large G hN
    have h2 : min (1 / 10 ^ 30) m / √(Fintype.card V : ℝ) ≤
        (1 / 10 ^ 30) / √(Fintype.card V : ℝ) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hsp.le
    linarith
  · have hlt : Fintype.card V < 10 ^ 60 := by
      push Not at hN
      exact_mod_cast hN
    set e := Fintype.equivFin V
    have h1 := hsmall (Fintype.card V) h3 hlt (G.comap e.symm)
    rw [compl_comap, lambda2_comap, lambda2_comap] at h1
    have h2 : min (1 / 10 ^ 30) m / √(Fintype.card V : ℝ) ≤ m := by
      calc min (1 / 10 ^ 30) m / √(Fintype.card V : ℝ) ≤ min (1 / 10 ^ 30) m :=
            div_le_self (le_of_lt (lt_min (by norm_num) hm)) hsq
        _ ≤ m := min_le_right _ _
    linarith

end NormalizedNordhausGaddum


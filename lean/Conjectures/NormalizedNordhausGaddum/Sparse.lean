import Conjectures.NormalizedNordhausGaddum.Setting

/-!
# One graph has vanishing density

If `s < n² / 10⁷` (the sparse regime), the neighbourhood `U` of a minimum-degree vertex is
almost entirely made of vertices of tiny complement degree, whose complement neighbourhoods
again concentrate on `U`.  This gives a sparse cut of the complement, contradicting
`λ₂(Gᶜ) ≥ 1 - c²`.
-/

namespace NormalizedNordhausGaddum

open Matrix Finset
open scoped BigOperators
open Classical


variable {V : Type*} [Fintype V]

/-! ### Generic helpers -/

lemma rel_err (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
    (F : SimpleGraph V) (i : V) (eps η ρ : ℝ) (_hρ0 : 0 ≤ ρ) (hη0 : 0 ≤ η)
    (hPr : Pr g (rowv F i) ⬝ᵥ Pr g (rowv F i) ≤ dg F i * eps)
    (hρ : ρ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) - dg F i) (hηρ : eps ≤ η * ρ) :
    Pr g (cv F i) ⬝ᵥ Pr g (cv F i) ≤ η * (cv F i ⬝ᵥ cv F i) := by
  rw [Pr_cv g hg hn, cv_dot_self F hn]
  have hd := dg_nonneg F i
  have h1 : dg F i * ρ ≤ dg F i * ((Fintype.card V : ℝ) - dg F i) / (Fintype.card V : ℝ) := by
    rw [le_div_iff₀ hn]
    have := mul_le_mul_of_nonneg_left hρ hd
    linarith
  have h2 : dg F i * eps ≤ η * (dg F i * ρ) := by
    have := mul_le_mul_of_nonneg_left hηρ hd
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hη0
  linarith

lemma pair_bound (g : V → ℝ) (hg : g ⬝ᵥ 1 = 0) (hn : (0:ℝ) < Fintype.card V)
    (F H : SimpleGraph V) (i j : V) (η ρ ρ' : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hρ0 : 0 ≤ ρ) (hρ0' : 0 ≤ ρ')
    (h1 : Pr g (cv F i) ⬝ᵥ Pr g (cv F i) ≤ η * (cv F i ⬝ᵥ cv F i))
    (h2 : Pr g (cv H j) ⬝ᵥ Pr g (cv H j) ≤ η * (cv H j ⬝ᵥ cv H j))
    (hρ : ρ * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) - dg F i)
    (hρ' : ρ' * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) - dg H j) :
    (1 - 2 * η) ^ 2 * ((ρ * dg F i) * (ρ' * dg H j)) ≤
      (rowv F i ⬝ᵥ rowv H j - dg F i * dg H j / (Fintype.card V : ℝ)) ^ 2 := by
  have hnp := near_parallel g hg hn (cv F i) (cv H j) (cv_dot_one F hn i) (cv_dot_one H hn j)
    η hη0 hη h1 h2
  rw [cv_dot F H hn] at hnp
  have hx : ρ * dg F i ≤ cv F i ⬝ᵥ cv F i := by
    rw [cv_dot_self F hn, le_div_iff₀ hn]
    have := mul_le_mul_of_nonneg_left hρ (dg_nonneg F i)
    linarith
  have hy : ρ' * dg H j ≤ cv H j ⬝ᵥ cv H j := by
    rw [cv_dot_self H hn, le_div_iff₀ hn]
    have := mul_le_mul_of_nonneg_left hρ' (dg_nonneg H j)
    linarith
  have hxy : (ρ * dg F i) * (ρ' * dg H j) ≤ (cv F i ⬝ᵥ cv F i) * (cv H j ⬝ᵥ cv H j) :=
    mul_le_mul hx hy (mul_nonneg hρ0' (dg_nonneg H j)) (le_trans (mul_nonneg hρ0 (dg_nonneg F i)) hx)
  have := mul_le_mul_of_nonneg_left hxy (sq_nonneg (1 - 2 * η))
  linarith

lemma rowv_dot_nonneg (F H : SimpleGraph V) (i j : V) : 0 ≤ rowv F i ⬝ᵥ rowv H j := by
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (rowv_nonneg F i k) (rowv_nonneg H j k))

lemma rowv_dot_le_left (F H : SimpleGraph V) (i j : V) : rowv F i ⬝ᵥ rowv H j ≤ dg F i := by
  rw [← sum_rowv]
  simp only [dotProduct]
  apply Finset.sum_le_sum; intro k _
  have := rowv_le_one H j k
  have := rowv_nonneg F i k
  nlinarith

lemma rowv_dot_le_right (F H : SimpleGraph V) (i j : V) : rowv F i ⬝ᵥ rowv H j ≤ dg H j := by
  rw [dotProduct_comm]; exact rowv_dot_le_left H F j i

lemma sum_rowv_dot (G : SimpleGraph V) (v : V) :
    ∑ i, rowv G i ⬝ᵥ rowv G v = ∑ j, rowv G v j * dg G j := by
  simp only [dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [← sum_rowv G j, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [rowv_symm G i j]; ring

lemma rowv_eq_ite (G : SimpleGraph V) (v j : V) :
    rowv G v j = if j ∈ G.neighborFinset v then 1 else 0 := by
  simp [rowv, SimpleGraph.mem_neighborFinset]

lemma sum_rowv_mul (G : SimpleGraph V) (v : V) (f : V → ℝ) :
    ∑ j, rowv G v j * f j = ∑ j ∈ G.neighborFinset v, f j := by
  simp_rw [rowv_eq_ite, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma card_nbr (G : SimpleGraph V) (v : V) : ((G.neighborFinset v).card : ℝ) = dg G v := by
  simp [dg, SimpleGraph.card_neighborFinset_eq_degree]

lemma cut_eq (F : SimpleGraph V) (S : Finset V) :
    cut F S = ∑ i ∈ S, ∑ j, rowv F i j * (if j ∈ S then 0 else 1) := by
  unfold cut
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ S)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ S),
      ∑ j, (if F.Adj i j ∧ i ∈ S ∧ j ∉ S then (1:ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    rw [Finset.mem_filter] at hi
    apply Finset.sum_eq_zero; intro j _
    simp [hi.2]
  rw [h0, add_zero]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j _
  unfold rowv
  by_cases ha : F.Adj i j <;> by_cases hj : j ∈ S <;> simp [ha, hj, hi]

lemma sq_le_imp {m k q : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hq : 0 ≤ q) (h : (k * q) ^ 2 ≤ m ^ 2) :
    k * q ≤ m := by
  by_contra hc
  push Not at hc
  have h0 : 0 ≤ k * q := mul_nonneg hk hq
  nlinarith

lemma le_of_sq_le_sq' {m b : ℝ} (hb : 0 ≤ b) (h : m ^ 2 ≤ b ^ 2) : m ≤ b := by
  by_contra hc
  push Not at hc
  nlinarith

lemma sign_lemma {m B P κ ε : ℝ} (hm : 0 ≤ m) (hB : 0 ≤ B) (hP : 0 ≤ P) (hεκ : ε < κ)
    (h1 : κ * P ≤ (m - B) ^ 2) (h2 : B ^ 2 ≤ ε * P) : κ * P ≤ m ^ 2 := by
  rcases le_or_gt B m with hbm | hbm
  · have : (m - B) ^ 2 ≤ m ^ 2 := by nlinarith
    linarith
  · have : (m - B) ^ 2 ≤ B ^ 2 := by nlinarith
    rcases hP.lt_or_eq with hp | hp
    · nlinarith [mul_pos (sub_pos.2 hεκ) hp]
    · rw [← hp, mul_zero]; positivity

lemma lower_lemma {m d e κ κ' : ℝ} (hm : 0 ≤ m) (_hκ' : 0 ≤ κ') (hκ : κ' ^ 2 ≤ κ) (he : 0 ≤ e)
    (hde : e ≤ d) (h : κ * (d * e) ≤ m ^ 2) : κ' * e ≤ m := by
  have h1 : e * e ≤ d * e := mul_le_mul_of_nonneg_right hde he
  have h2 : κ' ^ 2 * (e * e) ≤ κ * (d * e) := by
    have : 0 ≤ e * e := mul_nonneg he he
    have : κ' ^ 2 * (e * e) ≤ κ * (e * e) := mul_le_mul_of_nonneg_right hκ this
    have : κ * (e * e) ≤ κ * (d * e) :=
      mul_le_mul_of_nonneg_left h1 (le_trans (sq_nonneg _) hκ)
    linarith
  have h3 : (κ' * e) ^ 2 ≤ m ^ 2 := by
    have : (κ' * e) ^ 2 = κ' ^ 2 * (e * e) := by ring
    linarith
  by_contra hc
  push Not at hc
  nlinarith

lemma ratio_lemma {m d e κ : ℝ} (hm : 0 ≤ m) (hd : 0 < d) (he : 0 < e) (hmd : m ≤ d)
    (hme : m ≤ e) (hκ : 0 ≤ κ) (h : κ * (d * e) ≤ m ^ 2) :
    κ * e ≤ d ∧ κ * d ≤ e ∧ κ * d ≤ m := by
  have hA : κ * e ≤ d := by
    have : m ^ 2 ≤ d * d := by rw [pow_two]; exact mul_le_mul hmd hmd hm hd.le
    have : d * (κ * e) ≤ d * d := by linarith
    exact le_of_mul_le_mul_left this hd
  have hB : κ * d ≤ e := by
    have : m ^ 2 ≤ e * e := by rw [pow_two]; exact mul_le_mul hme hme hm he.le
    have : e * (κ * d) ≤ e * e := by linarith
    exact le_of_mul_le_mul_left this he
  refine ⟨hA, hB, ?_⟩
  have h1 : (κ * d) ^ 2 ≤ κ * (d * e) := by
    have : (κ * d) * (κ * d) ≤ (κ * d) * e :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg hκ hd.le)
    nlinarith
  have h3 : (κ * d) ^ 2 ≤ m ^ 2 := le_trans h1 h
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hκ hd.le]

/-! ### The sparse regime -/

set_option maxHeartbeats 4000000 in
theorem sparse_false {G : SimpleGraph V} {c iN : ℝ} (h : Hyp G c iN)
    (heps : 6 * c ^ 2 + 2 * 10 ^ 7 * (iN + c ^ 2) ≤ 1 / 10 ^ 5) (_hc : c ^ 2 ≤ 1 / 2)
    (hsp : sdeg G < (Fintype.card V : ℝ) ^ 2 / 10 ^ 7) : False := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn : 0 < n := h.hn
  set s := sdeg G
  set sc := sdeg Gᶜ
  have hs : 0 < s := h.hs
  have hsc_eq : sc = n * (n - 1) - s := sdeg_compl G
  set eps := 6 * c ^ 2 + 2 * 10 ^ 7 * (iN + c ^ 2) with heps_def
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hiN0 : 0 ≤ iN := le_trans (by positivity) h.hiN
  have heps0 : 0 ≤ eps := by positivity
  have hnbig : 10 ^ 12 ≤ n := by
    have h1 : 1 / n ≤ iN := h.hiN
    have h2 : iN ≤ 1 / 10 ^ 12 := by nlinarith
    have h3 : 1 / n ≤ 1 / 10 ^ 12 := le_trans h1 h2
    rw [div_le_div_iff₀ hn (by norm_num)] at h3
    linarith
  have hsc_big : n ^ 2 / 2 ≤ sc := by rw [hsc_eq]; nlinarith
  have hsc_pos : 0 < sc := by nlinarith
  set g := gvec G with hg_def
  have hg : g ⬝ᵥ 1 = 0 := gvec_dot_one G hn
  have hPrc : ∀ x, Pr (gvec Gᶜ) x = Pr g x := by
    intro x; rw [gvec_compl G hn, Pr_neg]
  -- row errors
  have rowG : ∀ i (K : ℝ), 0 ≤ K → K ≤ 10 ^ 7 → dg G i * n ≤ K * s →
      Pr g (rowv G i) ⬝ᵥ Pr g (rowv G i) ≤ dg G i * eps := by
    intro i K hK0 hK hi
    have h1 := h.row_eps K hK0 i hi
    have h2 : 6 * c ^ 2 + 2 * K * (iN + c ^ 2) ≤ eps := by
      have : K * (iN + c ^ 2) ≤ 10 ^ 7 * (iN + c ^ 2) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      simp only [heps_def]; nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (dg_nonneg G i))
  have rowGc : ∀ i, Pr g (rowv Gᶜ i) ⬝ᵥ Pr g (rowv Gᶜ i) ≤ dg Gᶜ i * eps := by
    intro i
    have hi : dg Gᶜ i * n ≤ 2 * sc := by
      have := dg_le Gᶜ i
      have : dg Gᶜ i * n ≤ n * n := by
        apply mul_le_mul_of_nonneg_right _ hn.le; linarith
      nlinarith
    have h1 := h.symm.row_eps 2 (by norm_num) i hi
    rw [hPrc] at h1
    have h2 : 6 * c ^ 2 + 2 * 2 * (iN + c ^ 2) ≤ eps := by
      simp only [heps_def]; nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (dg_nonneg Gᶜ i))
  set η := 2 * eps with hη_def
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 := by simp only [hη_def]; linarith
  have hκ : (9999 / 10000 : ℝ) ≤ (1 - 2 * η) ^ 2 := by
    have : η ≤ 2 / 10 ^ 5 := by simp only [hη_def]; linarith
    nlinarith
  -- minimum degree vertex
  obtain ⟨v0, -, hv0⟩ := Finset.exists_min_image Finset.univ (dg G)
    (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by have := h.h2; omega)))
  set δ := dg G v0 with hδ_def
  have hδ1 : 1 ≤ δ := h.hdeg v0
  have hδmu : δ * n ≤ s := by
    have : ∑ _i : V, δ ≤ ∑ i, dg G i := Finset.sum_le_sum (fun i _ => hv0 i (Finset.mem_univ i))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    simp only [s, sdeg]; linarith
  set μ := s / n with hμ_def
  have hμ : s = μ * n := by simp only [hμ_def]; field_simp
  have hμsmall : μ < n / 10 ^ 7 := by
    rw [hμ_def, div_lt_iff₀ hn]; nlinarith
  -- typical vertices
  set T := Finset.univ.filter (fun i => dg G i ≤ 10 ^ 4 * μ) with hT_def
  set Tc := Finset.univ.filter (fun i => ¬ dg G i ≤ 10 ^ 4 * μ) with hTc_def
  have hTc : (Tc.card : ℝ) * (10 ^ 4 * μ)
      ≤ s := by
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => ¬ dg G i ≤ 10 ^ 4 * μ), (10 ^ 4 * μ)
        ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ dg G i ≤ 10 ^ 4 * μ), dg G i := by
      apply Finset.sum_le_sum; intro i hi
      rw [Finset.mem_filter] at hi; linarith [hi.2]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ dg G i ≤ 10 ^ 4 * μ), dg G i ≤ s := by
      simp only [s, sdeg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => dg_nonneg G i)
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hμpos : 0 < μ := by rw [hμ_def]; positivity
  have hTcard : n - n / 10 ^ 4 ≤ (T.card : ℝ) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun i => dg G i ≤ 10 ^ 4 * μ)
    have hsplit' : (T.card : ℝ) + (Tc.card : ℝ)
        = n := by
      simp only [T, Tc, hn_def]; exact_mod_cast hsplit
    have : (Tc.card : ℝ) ≤ n / 10 ^ 4 := by
      rw [le_div_iff₀ (by norm_num)]
      have h1 := hTc
      rw [hμ] at h1
      have h2 : ((Tc.card : ℝ) * 10 ^ 4) * μ
          ≤ n * μ := by linarith
      exact le_of_mul_le_mul_right h2 hμpos
    linarith
  -- properties of typical vertices
  have htyp_small : ∀ i ∈ T, dg G i ≤ n / 1000 := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have := hi.2; nlinarith
  have hv0T : v0 ∈ T := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    have : δ ≤ μ := by rw [hμ_def, le_div_iff₀ hn]; linarith
    show δ ≤ 10 ^ 4 * μ
    nlinarith
  have hrelT : ∀ i ∈ T, Pr g (cv G i) ⬝ᵥ Pr g (cv G i) ≤ η * (cv G i ⬝ᵥ cv G i) := by
    intro i hi
    apply rel_err g hg hn G i eps η (999 / 1000) (by norm_num) hη0
    · apply rowG i (10 ^ 4) (by norm_num) (by norm_num)
      have h1 := mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2 hn.le
      rw [hμ]
      linarith
    · have := htyp_small i hi; linarith
    · simp only [hη_def]; linarith
  -- Step S1
  set U := G.neighborFinset v0 with hU_def
  have hS1 : ∀ i ∈ T, (499 / 500) * δ ≤ rowv G i ⬝ᵥ rowv G v0 := by
    intro i hi
    have hb := pair_bound g hg hn G G i v0 η (999/1000) (999/1000) hη0 hη1 (by norm_num)
      (by norm_num) (hrelT i hi) (hrelT v0 hv0T) (by have := htyp_small i hi; linarith)
      (by have := htyp_small v0 hv0T; linarith)
    set m := rowv G i ⬝ᵥ rowv G v0
    set d := dg G i
    have hd1 : 1 ≤ d := h.hdeg i
    have hdδ : δ ≤ d := hv0 i (Finset.mem_univ i)
    have hm0 : 0 ≤ m := rowv_dot_nonneg G G i v0
    have hdi := htyp_small i hi
    have hδs := htyp_small v0 hv0T
    have hlow : (9979 / 10000) * (d * δ) ≤ (m - d * δ / n) ^ 2 := by
      have e : ((999 / 1000) * d) * ((999 / 1000) * δ) = (998001 / 1000000) * (d * δ) := by ring
      rw [e] at hb
      have : (9999 / 10000) * ((998001 / 1000000) * (d * δ)) ≤
          (1 - 2 * η) ^ 2 * ((998001 / 1000000) * (d * δ)) :=
        mul_le_mul_of_nonneg_right hκ (by positivity)
      have : 0 ≤ d * δ := by positivity
      linarith
    have hBsmall : (d * δ / n) ^ 2 ≤ (1 / 10 ^ 6) * (d * δ) := by
      have e : (d * δ / n) ^ 2 = (d * δ) * ((d / n) * (δ / n)) := by field_simp
      rw [e]
      have h1 : d / n ≤ 1 / 1000 := by rw [div_le_iff₀ hn]; linarith
      have h2 : δ / n ≤ 1 / 1000 := by rw [div_le_iff₀ hn]; linarith
      have h3 : (d / n) * (δ / n) ≤ 1 / 10 ^ 6 := by
        have := mul_le_mul h1 h2 (by positivity) (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ d * δ)
      linarith
    have hm2 : (9979 / 10000) * (d * δ) ≤ m ^ 2 :=
      sign_lemma hm0 (by positivity) (by positivity) (by norm_num) hlow hBsmall
    exact lower_lemma hm0 (by norm_num) (by norm_num) (by linarith) hdδ hm2
  -- Step S2
  have hS2 : ∑ j, rowv G v0 j * dg Gᶜ j ≤ n * δ * (23 / 10000) := by
    have e1 : ∑ j, rowv G v0 j * dg Gᶜ j = (n - 1) * δ - ∑ i, rowv G i ⬝ᵥ rowv G v0 := by
      rw [sum_rowv_dot]
      simp_rw [dg_compl]
      have : ∀ j, rowv G v0 j * ((Fintype.card V : ℝ) - 1 - dg G j) =
          (n - 1) * rowv G v0 j - rowv G v0 j * dg G j := by intro j; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_rowv]
    have e2 : ∑ i ∈ T, (499 / 500) * δ ≤ ∑ i, rowv G i ⬝ᵥ rowv G v0 := by
      calc ∑ i ∈ T, (499 / 500) * δ ≤ ∑ i ∈ T, rowv G i ⬝ᵥ rowv G v0 :=
            Finset.sum_le_sum hS1
        _ ≤ ∑ i, rowv G i ⬝ᵥ rowv G v0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => rowv_dot_nonneg G G i v0)
    simp only [Finset.sum_const, nsmul_eq_mul] at e2
    rw [e1]
    have : (n - n / 10 ^ 4) * ((499 / 500) * δ) ≤ (T.card : ℝ) * ((499 / 500) * δ) :=
      mul_le_mul_of_nonneg_right hTcard (by positivity)
    nlinarith
  -- Step S3
  set U0 := U.filter (fun u => dg Gᶜ u ≤ n / 20) with hU0_def
  set B := U.filter (fun u => ¬ dg Gᶜ u ≤ n / 20) with hB_def
  have hUcard : (U0.card : ℝ) + (B.card : ℝ) = δ := by
    have := Finset.card_filter_add_card_filter_not (s := U) (fun u => dg Gᶜ u ≤ n / 20)
    rw [hδ_def, ← card_nbr G v0]
    exact_mod_cast this
  have hBcard : (B.card : ℝ) ≤ δ * (46 / 1000) := by
    have h1 : ∑ j ∈ B, n / 20 ≤ ∑ j ∈ B, dg Gᶜ j := by
      apply Finset.sum_le_sum; intro j hj
      rw [Finset.mem_filter] at hj; linarith [hj.2]
    have h2 : ∑ j ∈ B, dg Gᶜ j ≤ ∑ j ∈ U, dg Gᶜ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => dg_nonneg Gᶜ j)
    rw [← sum_rowv_mul] at h2
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have : (B.card : ℝ) * (n / 20) ≤ n * δ * (23 / 10000) := by linarith
    have e : (B.card : ℝ) * (n / 20) = n * ((B.card : ℝ) / 20) := by ring
    rw [e] at this
    have := le_of_mul_le_mul_left (by linarith : n * ((B.card : ℝ) / 20) ≤ n * (δ * (23 / 10000)))
      hn
    linarith
  have hU0card : (1:ℝ) ≤ U0.card := by
    have : (0:ℝ) < U0.card := by linarith
    have : 0 < U0.card := by exact_mod_cast this
    exact_mod_cast this
  -- Step S4
  have hS4 : ∀ u ∈ U0, (237 / 250) * δ ≤ dg Gᶜ u ∧ (237 / 250) * dg Gᶜ u ≤ δ ∧
      (237 / 250) * dg Gᶜ u ≤ rowv Gᶜ u ⬝ᵥ rowv G v0 := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hdc : dg Gᶜ u ≤ n / 20 := hu.2
    have hrel : Pr g (cv Gᶜ u) ⬝ᵥ Pr g (cv Gᶜ u) ≤ η * (cv Gᶜ u ⬝ᵥ cv Gᶜ u) := by
      apply rel_err g hg hn Gᶜ u eps η (19 / 20) (by norm_num) hη0 (rowGc u)
      · linarith
      · simp only [hη_def]; linarith
    have hb := pair_bound g hg hn Gᶜ G u v0 η (19/20) (999/1000) hη0 hη1 (by norm_num)
      (by norm_num) hrel (hrelT v0 hv0T) (by linarith)
      (by have := htyp_small v0 hv0T; linarith)
    set m := rowv Gᶜ u ⬝ᵥ rowv G v0
    set d := dg Gᶜ u
    have hd1 : 1 ≤ d := h.hdegc u
    have hm0 : 0 ≤ m := rowv_dot_nonneg Gᶜ G u v0
    have hmd : m ≤ d := rowv_dot_le_left Gᶜ G u v0
    have hmδ : m ≤ δ := rowv_dot_le_right Gᶜ G u v0
    have hδs := htyp_small v0 hv0T
    have hlow : (237 / 250) * (d * δ) ≤ (m - d * δ / n) ^ 2 := by
      have e : ((19 / 20) * d) * ((999 / 1000) * δ) = (18981 / 20000) * (d * δ) := by ring
      rw [e] at hb
      have : (9999 / 10000) * ((18981 / 20000) * (d * δ)) ≤
          (1 - 2 * η) ^ 2 * ((18981 / 20000) * (d * δ)) :=
        mul_le_mul_of_nonneg_right hκ (by positivity)
      have : 0 ≤ d * δ := by positivity
      linarith
    have hBsmall : (d * δ / n) ^ 2 ≤ (1 / 20000) * (d * δ) := by
      have e : (d * δ / n) ^ 2 = (d * δ) * ((d / n) * (δ / n)) := by field_simp
      rw [e]
      have h1 : d / n ≤ 1 / 20 := by rw [div_le_iff₀ hn]; linarith
      have h2 : δ / n ≤ 1 / 1000 := by rw [div_le_iff₀ hn]; linarith
      have h3 : (d / n) * (δ / n) ≤ 1 / 20000 := by
        have := mul_le_mul h1 h2 (by positivity) (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ d * δ)
      linarith
    have hm2 : (237 / 250) * (d * δ) ≤ m ^ 2 :=
      sign_lemma hm0 (by positivity) (by positivity) (by norm_num) hlow hBsmall
    exact ratio_lemma hm0 (by linarith) (by linarith) hmd hmδ (by norm_num) hm2
  -- Step S5: the cut
  have hcut_pt : ∀ u ∈ U0, ∑ j, rowv Gᶜ u j * (if j ∈ U0 then 0 else 1) ≤
      (103 / 1000) * dg Gᶜ u := by
    intro u hu
    obtain ⟨hA, hB', hC⟩ := hS4 u hu
    have hpt : ∀ j, rowv Gᶜ u j * (if j ∈ U0 then 0 else 1) ≤
        rowv Gᶜ u j * (1 - rowv G v0 j) + (if j ∈ B then 1 else 0) := by
      intro j
      have h0 := rowv_nonneg Gᶜ u j
      have h1 := rowv_le_one Gᶜ u j
      have hr : rowv G v0 j = if j ∈ U then 1 else 0 := rowv_eq_ite G v0 j
      rw [hr]
      by_cases hjU : j ∈ U
      · by_cases hj0 : j ∈ U0
        · have hjB : j ∉ B := by
            rw [Finset.mem_filter] at hj0 ⊢; push Not; intro _; exact hj0.2
          simp only [hjU, hj0, hjB, ↓reduceIte]
          norm_num
        · have hjB : j ∈ B := by
            rw [Finset.mem_filter] at hj0 ⊢; push Not at hj0
            exact ⟨hjU, not_le.mpr (hj0 hjU)⟩
          simp only [hjU, hj0, hjB, ↓reduceIte]
          norm_num
          exact h1
      · have hj0 : j ∉ U0 := fun h' => hjU (Finset.mem_of_mem_filter _ h')
        have hjB : j ∉ B := fun h' => hjU (Finset.mem_of_mem_filter _ h')
        simp only [hjU, hj0, hjB, ↓reduceIte]
        norm_num
    calc ∑ j, rowv Gᶜ u j * (if j ∈ U0 then 0 else 1)
        ≤ ∑ j, (rowv Gᶜ u j * (1 - rowv G v0 j) + (if j ∈ B then 1 else 0)) :=
          Finset.sum_le_sum (fun j _ => hpt j)
      _ = (dg Gᶜ u - rowv Gᶜ u ⬝ᵥ rowv G v0) + B.card := by
          rw [Finset.sum_add_distrib]
          congr 1
          · simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_rowv]
            rfl
          · simp
      _ ≤ (103 / 1000) * dg Gᶜ u := by
          have : (B.card : ℝ) ≤ dg Gᶜ u * (250 / 237) * (46 / 1000) := by
            have : δ ≤ dg Gᶜ u * (250 / 237) := by linarith
            linarith
          linarith
  have hcut : cut Gᶜ U0 ≤ (103 / 1000) * vol Gᶜ U0 := by
    rw [cut_eq, vol, Finset.mul_sum]
    exact Finset.sum_le_sum hcut_pt
  have hvol_pos : 0 < vol Gᶜ U0 := by
    obtain ⟨u, hu⟩ : U0.Nonempty := by
      rw [← Finset.card_pos]; exact_mod_cast (lt_of_lt_of_le zero_lt_one hU0card)
    unfold vol
    have : dg Gᶜ u ≤ ∑ i ∈ U0, dg Gᶜ i :=
      Finset.single_le_sum (fun i _ => dg_nonneg Gᶜ i) hu
    have := h.hdegc u
    linarith
  have hvol_small : vol Gᶜ U0 ≤ n ^ 2 / 10 ^ 13 := by
    unfold vol
    have h1 : ∑ i ∈ U0, dg Gᶜ i ≤ ∑ i ∈ U0, δ * (250 / 237) := by
      apply Finset.sum_le_sum; intro u hu
      have := (hS4 u hu).2.1; linarith
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have hU0le : (U0.card : ℝ) ≤ δ := by
      have : (0:ℝ) ≤ B.card := Nat.cast_nonneg _
      linarith
    have hδle : δ ≤ n / 10 ^ 7 := by
      have : δ ≤ μ := by rw [hμ_def, le_div_iff₀ hn]; linarith
      linarith
    have : (U0.card : ℝ) * (δ * (250 / 237)) ≤ δ * (δ * (250 / 237)) :=
      mul_le_mul_of_nonneg_right hU0le (by positivity)
    have : δ * δ ≤ (n / 10 ^ 7) * (n / 10 ^ 7) := mul_le_mul hδle hδle (by positivity) (by positivity)
    nlinarith
  have hvolc : vol Gᶜ U0 ≤ vol Gᶜ U0ᶜ := by
    have := vol_add_compl Gᶜ U0
    nlinarith
  have hvolc_pos : 0 < vol Gᶜ U0ᶜ := by linarith
  have hlam := lambda2_le_cut Gᶜ h.h2 U0 hvol_pos hvolc_pos
  have hlamlow := h.symm.lam_ge
  have hfrac : cut Gᶜ U0 * (1 / vol Gᶜ U0 + 1 / vol Gᶜ U0ᶜ) ≤ 2 * (103 / 1000) := by
    have h1 : 1 / vol Gᶜ U0ᶜ ≤ 1 / vol Gᶜ U0 := one_div_le_one_div_of_le hvol_pos hvolc
    have h2 : cut Gᶜ U0 * (1 / vol Gᶜ U0 + 1 / vol Gᶜ U0ᶜ) ≤ cut Gᶜ U0 * (2 / vol Gᶜ U0) := by
      apply mul_le_mul_of_nonneg_left _ (cut_nonneg _ _)
      have : 2 / vol Gᶜ U0 = 1 / vol Gᶜ U0 + 1 / vol Gᶜ U0 := by ring
      linarith
    have h3 : cut Gᶜ U0 * (2 / vol Gᶜ U0) ≤ 2 * (103 / 1000) := by
      rw [mul_div_assoc', div_le_iff₀ hvol_pos]; nlinarith
    linarith
  linarith

end NormalizedNordhausGaddum

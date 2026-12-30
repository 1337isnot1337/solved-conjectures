import Conjectures.OrderedStarCliques.Limit
import Conjectures.OrderedStarCliques.Model

/-!
# All near-extremal systems (Theorem 2)
-/

namespace OrderedStarCliques

open Finset Filter Topology

section finite
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {N h q : ℕ}

open scoped Classical in
/-- Anchors that classify nearly all pairs give a nearby model system. -/
theorem model_of_anchors {G : κ → SimpleGraph (Fin N)} (hκ : Fintype.card κ = q) (hh : 1 ≤ h)
    {P : Finset κ} (hP : h + P.card = q) (hN : 0 < N) {ψ : Fin h → Fin N} {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1)
    (hbad : ((univ.filter fun z : Fin N × Fin N => ¬ Gd (pal G) P ψ z.1 z.2).card : ℝ)
      ≤ ρ ^ 2 * (N : ℝ) ^ 2)
    (hdev : ∀ i, devSum G (ψ i) ^ 2 ≤ ρ ^ 2 * (N : ℝ) ^ 2) (hNρ : (h : ℝ) ≤ ρ * N) :
    ∃ p : Fin N → Fin h, Balanced p ∧
      (sysDist G (modelSys p Pᶜ) : ℝ) ≤ q * (2 * q + 5) * ρ * (N : ℝ) ^ 2 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hPu : P ≠ univ := by rintro rfl; rw [card_univ] at hP; omega
  set C := pal G with hC
  have huniq : ∀ x i j, InCl C P ψ x i → InCl C P ψ x j → i = j := by
    intro x i j hi hj
    by_contra hne
    exact hPu (hi.1.symm.trans (hj.2 i hne))
  let p₀ : Fin N → Fin h := fun x => if hx : ∃ i, InCl C P ψ x i then hx.choose else ⟨0, hh⟩
  have hp₀ : ∀ x i, InCl C P ψ x i → p₀ x = i := by
    intro x i hi
    have hx : ∃ i, InCl C P ψ x i := ⟨i, hi⟩
    simp only [p₀, hx, dite_true]
    exact huniq x _ _ hx.choose_spec hi
  let Bad := univ.filter fun z : Fin N × Fin N => ¬ Gd C P ψ z.1 z.2
  let U := univ.filter fun x : Fin N => ¬ ∃ i, InCl C P ψ x i
  have hU : (U.card : ℝ) ≤ ρ * N := by
    have h1 : U ×ˢ (univ : Finset (Fin N)) ⊆ Bad := by
      rintro ⟨x, y⟩ hz
      simp only [U, mem_product, mem_filter, mem_univ, true_and, and_true] at hz
      simp only [Bad, mem_filter, mem_univ, true_and]
      rintro ⟨i, j, hi, -⟩; exact hz ⟨i, hi⟩
    have h2 := card_le_card h1
    rw [card_product, card_univ, Fintype.card_fin] at h2
    have h3 : (U.card : ℝ) * N ≤ ρ ^ 2 * (N : ℝ) ^ 2 := by
      refine le_trans ?_ hbad; exact_mod_cast h2
    have h4 : (U.card : ℝ) * N ≤ (ρ ^ 2 * N) * N := by nlinarith
    have h5 := le_of_mul_le_mul_right h4 hNR
    have h6 : ρ ^ 2 * N ≤ ρ * N := by
      have : ρ ^ 2 ≤ ρ := by nlinarith
      exact mul_le_mul_of_nonneg_right this hNR.le
    linarith
  -- the sizes of the classes
  let F : Fin h → Finset (Fin N) := fun i => univ.filter fun x => p₀ x = i
  have hdP : ∀ x i, InCl C P ψ x i → ∀ j, (dfc C x (ψ j) : ℝ) = if p₀ x = j then (h : ℝ) else 0 := by
    intro x i hi j
    rw [hp₀ x i hi]
    split_ifs with hij
    · subst hij
      have : dfc C x (ψ i) = h := by rw [dfc, hi.1, card_compl, hκ]; omega
      rw [this]
    · have : dfc C x (ψ j) = 0 := by rw [dfc, hi.2 j (Ne.symm hij)]; simp
      rw [this]; simp
  have hsize : ∀ i, (h : ℝ) * (F i).card ≤ N + (1 + q) * ρ * N := by
    intro i
    have h1 : |devSum G (ψ i)| ≤ ρ * N := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]; exact hdev i
    have h2 : (h : ℝ) * (F i).card - N - q * U.card ≤ devSum G (ψ i) := by
      have h3 : (h : ℝ) * (F i).card = ∑ x, if p₀ x = i then (h : ℝ) else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have h4 : (q : ℝ) * U.card = ∑ x, if x ∈ U then (q : ℝ) else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; simp
      have h5 : (N : ℝ) = ∑ _x : Fin N, (1 : ℝ) := by simp
      rw [h3, h4, devSum]
      conv_lhs => rw [h5]
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ U
      · have hhq : (h : ℝ) ≤ q := by exact_mod_cast (show h ≤ q by omega)
        have h6 : (0 : ℝ) ≤ dfc (pal G) x (ψ i) := Nat.cast_nonneg _
        have h7 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
        rw [ite_eq_left hx]
        split_ifs <;> linarith
      · simp only [U, mem_filter, mem_univ, true_and, not_not] at hx
        obtain ⟨j, hj⟩ := hx
        have hxU : x ∉ U := by simp only [U, mem_filter, mem_univ, true_and, not_not]; exact ⟨j, hj⟩
        rw [← hC, hdP x j hj i, ite_eq_right hxU]; linarith
    have h8 := (abs_le.1 h1).2
    have h9 : (q : ℝ) * U.card ≤ q * (ρ * N) := mul_le_mul_of_nonneg_left hU hq0
    linarith
  obtain ⟨p, hpb, hpm⟩ := exists_balanced hh p₀
  rw [Fintype.card_fin] at hpm
  let M := univ.filter fun x => p x ≠ p₀ x
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hM : (M.card : ℝ) ≤ (2 + q) * ρ * N := by
    have h1 : ∀ i, (((F i).card - sz h N i : ℕ) : ℝ) ≤ (2 + q) * ρ * N / h := by
      intro i
      rw [le_div_iff₀ hh0]
      have h2 := hsize i
      have h3 : (N : ℝ) ≤ h * sz h N i + h := by exact_mod_cast le_mul_sz hh N i
      rcases le_total (F i).card (sz h N i) with h4 | h4
      · rw [Nat.sub_eq_zero_of_le h4]; simp; positivity
      · rw [Nat.cast_sub h4]; nlinarith
    calc (M.card : ℝ) ≤ ((∑ i, ((F i).card - sz h N i) : ℕ) : ℝ) := by exact_mod_cast hpm
      _ ≤ ∑ _i : Fin h, (2 + q) * ρ * N / h := by push_cast; exact sum_le_sum fun i _ => h1 i
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  refine ⟨p, hpb, ?_⟩
  have hc : ∀ c, (gDist (G c) (modelSys p Pᶜ c) : ℝ) ≤ (2 * q + 5) * ρ * (N : ℝ) ^ 2 := by
    intro c
    have h1 : (univ.filter fun z : Fin N × Fin N =>
        ¬ ((G c).Adj z.1 z.2 ↔ (modelSys p Pᶜ c).Adj z.1 z.2)) ⊆
        Bad ∪ (M ×ˢ univ ∪ univ ×ˢ M) := by
      rintro ⟨x, y⟩ hz
      by_contra hno
      simp only [mem_union, not_or, mem_product, mem_univ, and_true, true_and, Bad, M, mem_filter,
        not_not] at hno
      obtain ⟨⟨i, j, hi, hj, he⟩, hx, hy⟩ := hno
      simp only [mem_filter, mem_univ, true_and] at hz
      refine hz ?_
      change _ ↔ x ≠ y ∧ (c ∈ Pᶜ → p x ≠ p y)
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [← mem_pal, ← hC, he, hx, hy, hp₀ x i hi, hp₀ y j hj, mem_compl]
        by_cases hij : i = j
        · simp [hij, hxy]
        · simp [hij, hxy]
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [← two_mul_gDist, card_product, card_product, card_univ, Fintype.card_fin] at h2
    have h3 : 2 * (gDist (G c) (modelSys p Pᶜ c) : ℝ) ≤ (Bad.card : ℝ) + (M.card * N + N * M.card) := by
      exact_mod_cast h2
    have h4 : (Bad.card : ℝ) ≤ ρ * (N : ℝ) ^ 2 := by
      refine hbad.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
    have h5 : (M.card : ℝ) * N ≤ (2 + q) * ρ * N * N := mul_le_mul_of_nonneg_right hM hNR.le
    have h6 : (0 : ℝ) ≤ ρ * (N : ℝ) ^ 2 := by positivity
    have h7 : (0 : ℝ) ≤ q * (ρ * (N : ℝ) ^ 2) := by positivity
    nlinarith
  have h8 : (sysDist G (modelSys p Pᶜ) : ℝ) ≤ ∑ _c : κ, (2 * q + 5) * ρ * (N : ℝ) ^ 2 := by
    rw [sysDist]; push_cast; exact sum_le_sum fun c _ => hc c
  rw [sum_const, card_univ, hκ, nsmul_eq_mul] at h8
  linarith

end finite

/-- The case `s = q`, on the vertex sets `Fin n`. -/
theorem stability_eq_fin {κ : Type*} [Fintype κ] {q : ℕ} (hq : 2 ≤ q) (hκ : Fintype.card κ = q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : κ → SimpleGraph (Fin n), ¬ HasOrderedPattern q G →
      (q * SimpleGraph.turanNumber n q : ℝ) - δ * (n : ℝ) ^ 2 ≤ totalEdges G →
      ∃ h, 1 ≤ h ∧ h ≤ q ∧ ∃ (p : Fin n → Fin h) (I : Finset κ), Balanced p ∧ I.card = h ∧
        (sysDist G (modelSys p I) : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  classical
  by_contra! hno
  have hseq : ∀ m : ℕ, ∃ n ≥ m + 1, ∃ G : κ → SimpleGraph (Fin n), ¬ HasOrderedPattern q G ∧
      (q * SimpleGraph.turanNumber n q : ℝ) - ((m : ℝ) + 1)⁻¹ * (n : ℝ) ^ 2 ≤ totalEdges G ∧
      ∀ h, 1 ≤ h → h ≤ q → ∀ (p : Fin n → Fin h) (I : Finset κ), Balanced p → I.card = h →
        ε * (n : ℝ) ^ 2 < sysDist G (modelSys p I) := by
    intro m
    obtain ⟨n, hn, G, h1, h2, h3⟩ := hno (((m : ℝ) + 1)⁻¹) (by positivity) (m + 1)
    exact ⟨n, hn, G, h1, h2, h3⟩
  choose N hN G hfree hnear hfar using hseq
  have hne : ∀ m, NeZero (N m) := fun m => ⟨by have := hN m; omega⟩
  have hq1 : 1 ≤ q := by omega
  have hdev : Tendsto (fun n => ((N n : ℝ)⁻¹) ^ 3 * ∑ r, devSum (G n) r ^ 2) atTop (𝓝 0) := by
    have hbound : ∀ n, ((N n : ℝ)⁻¹) ^ 3 * ∑ r, devSum (G n) r ^ 2 ≤
        ((q : ℝ) ^ 3 + 2 * q) * ((n : ℝ) + 1)⁻¹ := by
      intro n
      have h1 := sum_sq_deviation hq1 hκ (hfree n)
      rw [sum_deviation hq1 hκ, Fintype.card_fin] at h1
      have h2 : ∑ r, devSum (G n) r ^ 2 ≤ q * N n * (2 * (q * SimpleGraph.turanNumber (N n) q) -
          2 * totalEdges (G n) + phi q (N n)) := by
        unfold devSum; exact_mod_cast h1
      have hNp : (0 : ℝ) < N n := by exact_mod_cast (show 0 < N n by have := hN n; omega)
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hNn : ((n : ℝ) + 1) ≤ N n := by exact_mod_cast hN n
      have h3 : (phi q (N n) : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast phi_le q (N n)
      have h4 := hnear n
      have h5 : ∑ r, devSum (G n) r ^ 2 ≤ q * N n * (2 * (((n : ℝ) + 1)⁻¹ * (N n : ℝ) ^ 2) + q ^ 2) :=
        h2.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have h6 : (1 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ * (N n : ℝ) ^ 2 := by
        rw [inv_mul_eq_div, le_div_iff₀ hn1]; nlinarith
      have h7 : (q : ℝ) ^ 2 ≤ q ^ 2 * (((n : ℝ) + 1)⁻¹ * (N n : ℝ) ^ 2) := by
        nlinarith [sq_nonneg (q : ℝ)]
      calc _ ≤ ((N n : ℝ)⁻¹) ^ 3 * (q * N n * (2 * (((n : ℝ) + 1)⁻¹ * (N n : ℝ) ^ 2) +
            q ^ 2 * (((n : ℝ) + 1)⁻¹ * (N n : ℝ) ^ 2))) := by
            refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by field_simp; ring
    refine squeeze_zero (fun n => ?_) hbound ?_
    · have := sum_nonneg (s := univ) fun r (_ : r ∈ univ) => sq_nonneg (devSum (G n) r)
      positivity
    · have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using h1.const_mul ((q : ℝ) ^ 3 + 2 * q)
  obtain ⟨h, P, hh, hP, hanch⟩ := exists_anchors hq hκ hfree hdev
  set K : ℝ := q * (2 * q + 5) with hK
  have hK0 : 0 < K := by
    have : (0 : ℝ) < q := by exact_mod_cast hq1
    positivity
  let ρ : ℝ := min 1 (ε / K)
  have hρ0 : 0 < ρ := lt_min one_pos (div_pos hε hK0)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((h : ℝ) / ρ)
  obtain ⟨n, hn, ψ, h1, h2⟩ := hanch (ρ ^ 2) (by positivity) n₀
  have hNn : (n₀ : ℝ) ≤ N n := by exact_mod_cast (show n₀ ≤ N n by have := hN n; omega)
  obtain ⟨p, hp, hpd⟩ := model_of_anchors hκ hh hP (by have := hN n; omega) hρ0 (min_le_left _ _)
    h1 h2 (by rw [div_le_iff₀ hρ0] at hn₀; nlinarith)
  have h3 := hfar n h hh (by omega) p Pᶜ hp (by rw [card_compl, hκ]; omega)
  have h4 : K * ρ ≤ ε := by
    calc K * ρ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK0.le
      _ = ε := by field_simp
  have h5 : K * ρ * (N n : ℝ) ^ 2 ≤ ε * (N n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  linarith

end OrderedStarCliques

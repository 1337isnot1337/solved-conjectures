import Conjectures.ChromaticTuranSecondLayer.Classes

/-!
# The Motzkin–Straus inequality and its spectral consequences
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

lemma nsum_shift (G : SimpleGraph V) (x : V → ℝ) {u v : V} (huv : u ≠ v) (t : ℝ) (w : V) :
    nsum G (fun a => x a + t * ((if a = u then 1 else 0) - if a = v then 1 else 0)) w
      = nsum G x w + t * ((if G.Adj w u then 1 else 0) - if G.Adj w v then 1 else 0) := by
  rw [nsum_add_smul]
  congr 2
  simp only [nsum]
  have : ∀ a, (if G.Adj w a then ((if a = u then (1 : ℝ) else 0) - if a = v then 1 else 0) else 0)
      = (if a = u then (if G.Adj w u then 1 else 0) else 0)
        - if a = v then (if G.Adj w v then 1 else 0) else 0 := by
    intro a
    by_cases h1 : a = u
    · subst h1; simp [huv]
    · by_cases h2 : a = v
      · subst h2; simp [h1]; split_ifs <;> simp
      · simp [h1, h2]
  rw [sum_congr rfl fun a _ => this a, sum_sub_distrib]
  simp

lemma quad_shift (G : SimpleGraph V) (x : V → ℝ) {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v)
    (t : ℝ) :
    quad G (fun a => x a + t * ((if a = u then 1 else 0) - if a = v then 1 else 0))
      = quad G x + 2 * t * (nsum G x u - nsum G x v) := by
  have hadj' : ¬ G.Adj v u := mt G.adj_symm hadj
  have h : ∀ y : V → ℝ, ∑ w, ((if w = u then (1 : ℝ) else 0) - if w = v then 1 else 0) * y w
      = y u - y v := by
    intro y
    simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
    simp
  have h2 : ∑ w, x w * ((if G.Adj w u then (1 : ℝ) else 0) - if G.Adj w v then 1 else 0)
      = nsum G x u - nsum G x v := by
    simp only [mul_sub, sum_sub_distrib, sum_indicator_adj]
  simp only [quad, nsum_shift G x huv]
  calc _ = ∑ w, x w * nsum G x w
        + t * ∑ w, x w * ((if G.Adj w u then (1 : ℝ) else 0) - if G.Adj w v then 1 else 0)
        + t * ∑ w, ((if w = u then (1 : ℝ) else 0) - if w = v then 1 else 0) * nsum G x w
        + t ^ 2 * ∑ w, ((if w = u then (1 : ℝ) else 0) - if w = v then 1 else 0)
          * ((if G.Adj w u then (1 : ℝ) else 0) - if G.Adj w v then 1 else 0) := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun w _ => by ring
    _ = _ := by rw [h2, h, h]; simp [hadj, hadj']; ring

/-- **Motzkin–Straus inequality.** -/
theorem quad_le_dens {r : ℕ} (hr : 1 ≤ r) {G : SimpleGraph V} (hc : G.CliqueFree (r + 1)) :
    ∀ x : V → ℝ, (∀ v, 0 ≤ x v) → quad G x ≤ dens r * (∑ v, x v) ^ 2 := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have key : ∀ m : ℕ, ∀ x : V → ℝ, (∀ v, 0 ≤ x v) → #(univ.filter fun v => x v ≠ 0) = m →
      quad G x ≤ dens r * (∑ v, x v) ^ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro x hx hm
    set S := univ.filter fun v => x v ≠ 0 with hS
    have hsumS : ∑ v, x v = ∑ v ∈ S, x v := (sum_filter_ne_zero univ).symm
    by_cases hcl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v
    · have hcard : #S ≤ r := by
        by_contra h
        exact (hc.mono (show r + 1 ≤ #S by omega)) S ⟨fun u hu v hv h => hcl u hu v hv h, rfl⟩
      have h1 : quad G x = (∑ v, x v) ^ 2 - ∑ v, x v ^ 2 := by
        rw [sq, sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun u _ => ?_
        by_cases hu : x u = 0
        · simp [hu]
        have hus : u ∈ S := mem_filter.2 ⟨mem_univ u, hu⟩
        have : nsum G x u = ∑ v, x v - x u := by
          rw [eq_sub_iff_add_eq, nsum, ← sum_erase_add _ _ (mem_univ u),
            ← sum_erase_add (a := u) univ x (mem_univ u)]
          simp only [SimpleGraph.irrefl, ite_false, add_zero]
          congr 1
          refine sum_congr rfl fun v hv => ?_
          by_cases hv0 : x v = 0
          · simp [hv0]
          · rw [ite_eq_left (hcl u hus v (mem_filter.2 ⟨mem_univ v, hv0⟩) (ne_of_mem_erase hv).symm)]
        rw [this]; ring
      have h2 : (∑ v, x v) ^ 2 ≤ r * ∑ v, x v ^ 2 := by
        rw [hsumS]
        refine sq_sum_le_card_mul_sum_sq.trans ?_
        have h3 : ∑ v ∈ S, x v ^ 2 ≤ ∑ v, x v ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
        have h4 : 0 ≤ ∑ v ∈ S, x v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        have h5 : (#S : ℝ) ≤ r := by exact_mod_cast hcard
        gcongr
      have h3 : dens r * (∑ v, x v) ^ 2 = (∑ v, x v) ^ 2 - (∑ v, x v) ^ 2 / r := by
        unfold dens; field_simp
      have h4 : (∑ v, x v) ^ 2 / r ≤ ∑ v, x v ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      rw [h1, h3]; linarith
    · push Not at hcl
      have main : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v → nsum G x v ≤ nsum G x u →
          quad G x ≤ dens r * (∑ v, x v) ^ 2 := by
        intro u hu v hv huv hadj hle
        set y : V → ℝ := fun a => x a + x v * ((if a = u then 1 else 0) - if a = v then 1 else 0)
          with hy
        have hyv : y v = 0 := by simp [hy, huv.symm]
        have hy0 : ∀ a, 0 ≤ y a := fun a => by
          by_cases h1 : a = v
          · rw [h1, hyv]
          · simp only [hy, h1, ite_false]
            have := hx a; have := hx v
            split_ifs <;> nlinarith
        have hysum : ∑ a, y a = ∑ a, x a := by
          simp [hy, sum_add_distrib, ← mul_sum]
        have hlt : #(univ.filter fun a => y a ≠ 0) < m := by
          rw [← hm]
          refine card_lt_card ⟨fun a ha => ?_, fun h => ?_⟩
          · have ha := (mem_filter.1 ha).2
            refine mem_filter.2 ⟨mem_univ a, fun h0 => ha ?_⟩
            have h1 : a ≠ u := fun h => (mem_filter.1 hu).2 (h ▸ h0)
            have h2 : a ≠ v := fun h => (mem_filter.1 hv).2 (h ▸ h0)
            simp [hy, h0, h1, h2]
          · exact (mem_filter.1 (h hv)).2 hyv
        have h1 := ih _ hlt y hy0 rfl
        rw [hysum, hy, quad_shift G x huv hadj] at h1
        have h2 : 0 ≤ 2 * x v * (nsum G x u - nsum G x v) :=
          mul_nonneg (by linarith [hx v]) (by linarith)
        linarith
      obtain ⟨u, hu, v, hv, huv, hadj⟩ := hcl
      rcases le_total (nsum G x v) (nsum G x u) with h | h
      · exact main u hu v hv huv hadj h
      · exact main v hv u hu huv.symm (mt G.adj_symm hadj) h
  exact fun x hx => key _ x hx rfl

variable {r : ℕ} {G : SimpleGraph V}

/-- The spectral form of Turán's theorem. -/
theorem rho_le [Nonempty V] (hr : 1 ≤ r) (hc : G.CliqueFree (r + 1)) :
    rho G ≤ dens r * Fintype.card V := by
  obtain ⟨x, hx, h0, he⟩ := exists_perron G
  have h1 := quad_le_dens hr hc x h0
  rw [quad_eq_of_eig G he] at h1
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : 0 ≤ dens r := by unfold dens; apply div_nonneg <;> linarith
  have h2 : (∑ v, x v) ^ 2 ≤ Fintype.card V * ∑ v, x v ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := x)
  have h3 := mul_le_mul_of_nonneg_left h2 hd
  exact le_of_mul_le_mul_right (by linarith) (sum_sq_pos hx)

/-- The spectral radius bounds the number of edges from below. -/
theorem rho_sq_le [Nonempty V] (hr : 1 ≤ r) (hc : G.CliqueFree (r + 1)) :
    rho G ^ 2 ≤ 2 * dens r * edges G := by
  obtain ⟨x, hx, h0, he⟩ := exists_perron G
  have hpos := sum_sq_pos hx
  have h1 := quad_le_dens hr hc (fun v => x v ^ 2) fun v => sq_nonneg _
  have h2 : quad G x ^ 2 ≤ quad G (fun _ => 1) * quad G fun v => x v ^ 2 := by
    have h3 : ∀ y : V → ℝ, quad G y
        = ∑ p : V × V, (if G.Adj p.1 p.2 then (1 : ℝ) else 0) * (y p.1 * y p.2) := by
      intro y
      rw [Fintype.sum_prod_type]
      simp only [quad, nsum, mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [h3, h3 (fun _ => 1), h3 (fun v => x v ^ 2)]
    have h4 := sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V))
      (fun p => if G.Adj p.1 p.2 then (1 : ℝ) else 0)
      (fun p => (if G.Adj p.1 p.2 then (1 : ℝ) else 0) * (x p.1 * x p.2))
    refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
    · congr 1; exact sum_congr rfl fun p _ => by split_ifs <;> simp
    · congr 1 <;> exact sum_congr rfl fun p _ => by split_ifs <;> simp [mul_pow]
  rw [quad_eq_of_eig G he, quad_one] at h2
  have h5 : (rho G * ∑ v, x v ^ 2) ^ 2 ≤ 2 * dens r * edges G * (∑ v, x v ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * edges G by positivity)
    linarith
  rw [mul_pow] at h5
  exact le_of_mul_le_mul_right h5 (by positivity)

end ChromaticTuranSecondLayer

import Conjectures.Erdos104UnitCircles.Family
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Incidences between points and curves from an algebraic family
-/

open MvPolynomial Finset

namespace Erdos104UnitCircles

/-- The theorem of Sharir and Zahl (Cutting algebraic curves into pseudo-segments and applications,
arXiv:1604.07877, Theorem 1.3 with Definition 3.1). Let `Γ` be a finite set of plane curves of degree at most
`D` in an `s`-dimensional family of bounded complexity, no two with a common component. Then `m` points
and `n` curves have at most
`O (m ^ (2 s / (5 s - 4)) * n ^ ((5 s - 6) / (5 s - 4) + ε) + m ^ (2 / 3) * n ^ (2 / 3) + m + n)`
incidences. The source measures complexity by the degree of the variety, which is bounded in terms of `D`
and the bound `K` on the degrees of the defining forms. -/
def SharirZahl : Prop :=
  ∀ (s D K : ℕ) (ε : ℝ), 2 ≤ s → 0 < ε → ∃ C : ℝ, ∀ Z : Set (Exps D → ℝ), IsFamily s D K Z →
    ∀ (P : Finset (Fin 2 → ℝ)) (Γ : Finset (MvPolynomial (Fin 2) ℝ)),
      (∀ Q ∈ Γ, 0 < Q.totalDegree ∧ Q.totalDegree ≤ D ∧ coeffVec D Q ∈ Z) →
      (Γ : Set (MvPolynomial (Fin 2) ℝ)).Pairwise IsRelPrime →
      (#{x ∈ P ×ˢ Γ | eval x.1 x.2 = 0} : ℝ)
        ≤ C * ((#P : ℝ) ^ (2 * s / (5 * s - 4) : ℝ) * (#Γ : ℝ) ^ ((5 * s - 6) / (5 * s - 4) + ε : ℝ)
          + (#P : ℝ) ^ (2 / 3 : ℝ) * (#Γ : ℝ) ^ (2 / 3 : ℝ) + #P + #Γ)

/-- A finite set in which each element is related to at most `Δ` elements splits into `Δ + 1` classes
without related elements. -/
lemma exists_coloring {α : Type*} [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (hr : ∀ a b, r a b → r b a) {Δ : ℕ} (Θ : Finset α) (h : ∀ a ∈ Θ, #{b ∈ Θ | r a b} ≤ Δ) :
    ∃ col : α → Fin (Δ + 1), ∀ a ∈ Θ, ∀ b ∈ Θ, a ≠ b → r a b → col a ≠ col b := by
  induction Θ using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a Θ ha ih =>
    obtain ⟨col, hcol⟩ := ih fun b hb => (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans (h b (Finset.mem_insert_of_mem hb))
    obtain ⟨i, hi⟩ : ∃ i, i ∉ ({b ∈ Θ | r a b} : Finset α).image col := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (fun i _ => hcon i : (Finset.univ : Finset (Fin (Δ + 1))) ⊆ _)
      have h2 := (h1.trans Finset.card_image_le).trans ((Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_insert a Θ))).trans (h a (Finset.mem_insert_self _ _)))
      simp at h2
    have hnew : ∀ b ∈ Θ, r a b → col b ≠ i := fun b hb hab h0 =>
      hi (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩, h0⟩)
    have hne : ∀ b ∈ Θ, b ≠ a := fun b hb h0 => ha (h0 ▸ hb)
    refine ⟨Function.update col a i, fun b hb c hc hbc hr' => ?_⟩
    rcases Finset.mem_insert.mp hb with hba | hb1 <;> rcases Finset.mem_insert.mp hc with hca | hc1
    · exact absurd (hba.trans hca.symm) hbc
    · subst hba
      rw [Function.update_self, Function.update_of_ne (hne c hc1)]; exact (hnew c hc1 hr').symm
    · subst hca
      rw [Function.update_self, Function.update_of_ne (hne b hb1)]; exact hnew b hb1 (hr _ _ hr')
    · rw [Function.update_of_ne (hne b hb1), Function.update_of_ne (hne c hc1)]
      exact hcol b hb1 c hc1 hbc hr'

lemma exponent_bound {n a b : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (ha : a ≤ n ^ 2) (hb : b ≤ n ^ 2) :
    (a : ℝ) ^ (1 / 2 : ℝ) * (b : ℝ) ^ (7 / 8 + ε : ℝ) + (a : ℝ) ^ (2 / 3 : ℝ) * (b : ℝ) ^ (2 / 3 : ℝ) + a + b
      ≤ 4 * (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ha' : (a : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; exact_mod_cast ha
  have hb' : (b : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; exact_mod_cast hb
  have key : ∀ {c : ℕ} {t : ℝ}, (c : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) → 0 ≤ t → (c : ℝ) ^ t ≤ (n : ℝ) ^ (2 * t) := by
    intro c t hc ht
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hc ht
  have mono : ∀ {t : ℝ}, t ≤ 11 / 4 + 2 * ε → (n : ℝ) ^ t ≤ (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ) := fun ht =>
    Real.rpow_le_rpow_of_exponent_le hn1 ht
  have e1 : (a : ℝ) ^ (1 / 2 : ℝ) * (b : ℝ) ^ (7 / 8 + ε : ℝ) ≤ (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ) := by
    refine (mul_le_mul (key ha' (by norm_num)) (key hb' (by positivity)) (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add hn0]; exact mono (by linarith)
  have e2 : (a : ℝ) ^ (2 / 3 : ℝ) * (b : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ) := by
    refine (mul_le_mul (key ha' (by norm_num)) (key hb' (by norm_num)) (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add hn0]; exact mono (by linarith)
  have e3 := mono (t := 2) (by linarith)
  linarith

/-- Incidences with curves that depend polynomially on four parameters and share components boundedly
often. -/
theorem SharirZahl.parameters (h : SharirZahl) {E : ℕ} (hE : 2 ≤ E) (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Exps E → MvPolynomial (Fin 4) ℝ) (N : (Fin 4 → ℝ) → MvPolynomial (Fin 2) ℝ),
      (∀ m, (q m).totalDegree ≤ E) → (∀ θ, (N θ).totalDegree ≤ E) → (∀ θ, coeffVec E (N θ) = fun m => eval θ (q m)) →
      ∀ (Θ : Finset (Fin 4 → ℝ)) (U : Finset (Fin 2 → ℝ)) (n : ℕ), #Θ ≤ n ^ 2 → #U ≤ n ^ 2 →
        (∀ θ ∈ Θ, N θ ≠ 0) → (∀ θ ∈ Θ, ({θ' ∈ (Θ : Set (Fin 4 → ℝ)) | ¬ IsRelPrime (N θ) (N θ')}).ncard ≤ Δ) →
        (#{x ∈ U ×ˢ Θ | eval x.1 (N x.2) = 0} : ℝ) ≤ C * (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ) := by
  classical
  obtain ⟨K, hK⟩ := exists_family_of_parameters E hE
  obtain ⟨C, hC⟩ := h 4 E K ε (by norm_num) hε
  refine ⟨(Δ + 1) * (|C| * 4), by positivity, fun q N hq hNd hNq Θ U n hΘ hU hN0 hΔ => ?_⟩
  obtain ⟨Z, hZ, hZθ⟩ := hK q hq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Θ = ∅ := by rw [← Finset.card_eq_zero]; simpa using hΘ
    rw [this]; simp; positivity
  obtain ⟨col, hcol⟩ := exists_coloring (fun θ θ' => ¬ IsRelPrime (N θ) (N θ')) (fun _ _ h h' => h h'.symm) Θ
    (Δ := Δ) fun θ hθ => by
      have := hΔ θ hθ
      rw [← Set.ncard_coe_finset]
      convert this using 2
      ext θ'; simp
  let Θ' : Fin (Δ + 1) → Finset (Fin 4 → ℝ) := fun i => {θ ∈ Θ | col θ = i ∧ 0 < (N θ).totalDegree}
  have hunit : ∀ θ, 0 < (N θ).totalDegree → ¬ IsUnit (N θ) := fun θ h0 hu => by
    obtain ⟨u, hu⟩ := hu
    have h1 := totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero
    rw [Units.mul_inv, totalDegree_one, hu] at h1; omega
  have hinj : ∀ i, Set.InjOn N (Θ' i) := by
    intro i θ hθ θ' hθ' he
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hθ
    obtain ⟨h1', h2', h3'⟩ := Finset.mem_filter.mp hθ'
    by_contra hne
    refine hcol θ h1 θ' h1' hne (fun hrel => hunit θ h3 ?_) (h2.trans h2'.symm)
    rw [← he] at hrel
    exact hrel dvd_rfl dvd_rfl
  have hclass : ∀ i, (#{x ∈ U ×ˢ Θ' i | eval x.1 (N x.2) = 0} : ℝ) ≤ |C| * 4 * (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ) := by
    intro i
    have h1 := hC Z hZ U ((Θ' i).image N) (fun Q hQ => by
      obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hQ
      exact ⟨(Finset.mem_filter.mp hθ).2.2, hNd θ, by rw [hNq]; exact hZθ θ⟩) (by
      intro Q hQ Q' hQ' hne
      obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨θ', hθ', rfl⟩ := Finset.mem_image.mp hQ'
      by_contra hrel
      obtain ⟨k1, k2, -⟩ := Finset.mem_filter.mp hθ
      obtain ⟨k1', k2', -⟩ := Finset.mem_filter.mp hθ'
      exact hcol θ k1 θ' k1' (fun h => hne (by rw [h])) hrel (k2.trans k2'.symm))
    have hcard : #((Θ' i).image N) ≤ n ^ 2 :=
      Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans hΘ)
    have h2 := exponent_bound hn hε hU hcard
    have h3 : #{x ∈ U ×ˢ Θ' i | eval x.1 (N x.2) = 0} ≤ #{x ∈ U ×ˢ (Θ' i).image N | eval x.1 x.2 = 0} := by
      refine Finset.card_le_card_of_injOn (fun x => (x.1, N x.2)) (fun x hx => ?_) fun x hx y hy hxy => ?_
      · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx3, hx4⟩ := Finset.mem_product.mp hx1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx3, Finset.mem_image_of_mem _ hx4⟩, hx2⟩
      · have hx1 := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
        have hy1 := (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).2
        exact Prod.ext (Prod.mk.inj hxy).1 (hinj i hx1 hy1 (Prod.mk.inj hxy).2)
    have e1 : (2 * ((4 : ℕ) : ℝ) / (5 * ((4 : ℕ) : ℝ) - 4)) = 1 / 2 := by norm_num
    have e2 : ((5 * ((4 : ℕ) : ℝ) - 6) / (5 * ((4 : ℕ) : ℝ) - 4)) = 7 / 8 := by norm_num
    rw [e1, e2] at h1
    have h4 : (#{x ∈ U ×ˢ Θ' i | eval x.1 (N x.2) = 0} : ℝ)
        ≤ #{x ∈ U ×ˢ (Θ' i).image N | eval x.1 x.2 = 0} := by exact_mod_cast h3
    refine (h4.trans h1).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hcover : {x ∈ U ×ˢ Θ | eval x.1 (N x.2) = 0}
      ⊆ Finset.univ.biUnion fun i => {x ∈ U ×ˢ Θ' i | eval x.1 (N x.2) = 0} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx3, hx4⟩ := Finset.mem_product.mp hx1
    refine Finset.mem_biUnion.mpr ⟨col x.2, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx3, Finset.mem_filter.mpr ⟨hx4, rfl, ?_⟩⟩, hx2⟩⟩
    refine Nat.pos_of_ne_zero fun h0 => hN0 x.2 hx4 ?_
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0, eval_C] at hx2
    rw [h0, hx2, map_zero]
  calc (#{x ∈ U ×ˢ Θ | eval x.1 (N x.2) = 0} : ℝ)
      ≤ ∑ i, (#{x ∈ U ×ˢ Θ' i | eval x.1 (N x.2) = 0} : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin (Δ + 1), |C| * 4 * (n : ℝ) ^ (11 / 4 + 2 * ε : ℝ) := Finset.sum_le_sum fun i _ => hclass i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end Erdos104UnitCircles

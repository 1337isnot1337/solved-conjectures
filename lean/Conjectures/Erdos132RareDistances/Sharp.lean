import Conjectures.Erdos132RareDistances.Centres

/-!
# Two centres can occur

An explicit configuration of six points for which a colliding pair has two centres, so the bound
`card_centres_le_two` cannot be improved.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- Integer coordinates of `y, z, w, t, x, x'`; the second-largest distance is `600`. -/
def coords : Fin 6 → ℤ × ℤ := ![(-13, 0), (13, 0), (-493, 360), (-480, -60), (0, 300), (0, 334)]

/-- The six points, scaled so that the second-largest distance is one. -/
def pt (i : Fin 6) : ℂ := ⟨(coords i).1 / 600, (coords i).2 / 600⟩

/-- The squared distances in integer coordinates. -/
def sqd (i j : Fin 6) : ℤ := ((coords i).1 - (coords j).1) ^ 2 + ((coords i).2 - (coords j).2) ^ 2

theorem dist_pt (i j : Fin 6) : dist (pt i) (pt j) ^ 2 = (sqd i j : ℝ) / 360000 := by
  rw [dist_sq]; simp only [pt, sqd]; push_cast; ring

theorem dist_pt_eq {i j : Fin 6} {r : ℝ} (hr : 0 ≤ r) (h : (sqd i j : ℝ) = 360000 * r ^ 2) : dist (pt i) (pt j) = r := by
  refine (pow_left_inj₀ dist_nonneg hr two_ne_zero).1 ?_
  rw [dist_pt, h]; ring

/-- There are a configuration and a pair with exactly two centres at middle distances `d ≥ √(Δ ^ 2 - 1)`. -/
theorem exists_two_centres : ∃ (P : Finset ℂ) (Δ : ℝ) (t : ℂ → ℂ) (D : Finset ℝ) (y z : ℂ), TwoTop P Δ ∧ IsFar P Δ t ∧
    (∀ d ∈ D, 0 < d ∧ Δ ^ 2 - 1 ≤ d * (1 - d) ∧ Δ ^ 2 - 1 ≤ d ^ 2) ∧
    ((active P Δ).filter fun x => ∃ d ∈ D, Collides P Δ t d x y z).card = 2 := by
  set P : Finset ℂ := univ.image pt with hP
  set Δ : ℝ := √(385636 / 360000) with hΔ
  have hΔ2 : Δ ^ 2 = 385636 / 360000 := Real.sq_sqrt (by norm_num)
  have hΔ0 : 0 ≤ Δ := Real.sqrt_nonneg _
  have hm : ∀ i, pt i ∈ P := fun i => mem_image_of_mem _ (mem_univ i)
  have hone : ∀ i j, sqd i j = 360000 → dist (pt i) (pt j) = 1 := fun i j h =>
    dist_pt_eq zero_le_one (by rw [h]; norm_num)
  have htop : ∀ i j, sqd i j = 385636 → dist (pt i) (pt j) = Δ := fun i j h =>
    dist_pt_eq hΔ0 (by rw [h, hΔ2]; norm_num)
  have hne : ∀ i j, i ≠ j → pt i ≠ pt j := fun i j hij => by
    have h1 : ∀ i j : Fin 6, i ≠ j → 0 < sqd i j := by decide
    refine dist_pos.1 (lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_)
    rw [dist_pt, zero_pow two_ne_zero]
    have : (0 : ℝ) < sqd i j := by exact_mod_cast h1 i j hij
    exact div_pos this (by norm_num)
  have hT : TwoTop P Δ := by
    refine ⟨Real.lt_sqrt_of_sq_lt (by norm_num), ?_, ?_, fun d hd => ?_⟩
    · rw [← htop 3 5 (by decide)]; exact dist_mem_distances (hm _) (hm _) (hne _ _ (by decide))
    · rw [← hone 3 4 (by decide)]; exact dist_mem_distances (hm _) (hm _) (hne _ _ (by decide))
    · obtain ⟨_, hx, _, hy, -, rfl⟩ := mem_distances.1 hd
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx; obtain ⟨j, -, rfl⟩ := mem_image.1 hy
      have h1 : ∀ i j : Fin 6, sqd i j = 385636 ∨ sqd i j ≤ 360000 := by decide
      refine (h1 i j).imp (htop i j) fun h => ?_
      refine le_of_sq_le_sq ?_ zero_le_one
      rw [dist_pt, one_pow, div_le_one (by norm_num)]; exact_mod_cast h
  obtain ⟨t, ht⟩ := exists_isFar hT
  have hfar : ∀ i : Fin 6, i = 4 ∨ i = 5 → t (pt i) = pt 3 := by
    intro i hi
    have hact : pt i ∈ active P Δ := mem_filter.2 ⟨hm i, by
      rcases hi with rfl | rfl
      · exact Or.inr ⟨pt 3, mem_nbr.2 ⟨hm _, hone _ _ (by decide)⟩⟩
      · exact Or.inl ⟨pt 3, mem_nbr.2 ⟨hm _, htop _ _ (by decide)⟩⟩⟩
    obtain ⟨h1, -, h3⟩ := ht _ hact
    obtain ⟨j, -, hj⟩ := mem_image.1 h1
    rw [← hj] at h3 ⊢
    have h4 : 360000 ≤ sqd i j := by
      have := pow_le_pow_left₀ zero_le_one h3 2
      rw [dist_pt, one_pow, one_le_div (by norm_num)] at this; exact_mod_cast this
    have h5 : ∀ i j : Fin 6, (i = 4 ∨ i = 5) → 360000 ≤ sqd i j → j = 3 := by decide
    rw [h5 i j hi h4]
  have hd : ∀ i, dist (pt i) (pt 0) = √(sqd i 0 / 360000) := fun i => by
    rw [← dist_pt, Real.sqrt_sq dist_nonneg]
  have e4 : sqd 4 0 = 90169 := by decide
  have e5 : sqd 5 0 = 111725 := by decide
  have col : ∀ i : Fin 6, i = 4 ∨ i = 5 → Collides P Δ t (dist (pt i) (pt 0)) (pt i) (pt 0) (pt 1) := by
    intro i hi
    have h0 : pt 0 ∈ active P Δ := mem_filter.2 ⟨hm _, Or.inr ⟨pt 2, mem_nbr.2 ⟨hm _, hone _ _ (by decide)⟩⟩⟩
    have h1 : pt 1 ∈ active P Δ := mem_filter.2 ⟨hm _, Or.inl ⟨pt 2, mem_nbr.2 ⟨hm _, htop _ _ (by decide)⟩⟩⟩
    refine ⟨h0, h1, rfl, ?_, ?_, ?_⟩
    · have : ∀ i : Fin 6, (i = 4 ∨ i = 5) → sqd i 1 = sqd i 0 := by decide
      refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
      rw [dist_pt, dist_pt, this i hi]
    · rw [hfar i hi]; left
      rcases hi with rfl | rfl <;> constructor <;> simp [cr, pt, coords] <;> norm_num
    · rw [hfar i hi]
      rcases hi with rfl | rfl <;> simp [dt, pt, coords] <;> norm_num
  have hD : ∀ d ∈ ({dist (pt 4) (pt 0), dist (pt 5) (pt 0)} : Finset ℝ),
      0 < d ∧ Δ ^ 2 - 1 ≤ d * (1 - d) ∧ Δ ^ 2 - 1 ≤ d ^ 2 := by
    have key : ∀ q : ℝ, 385636 / 360000 - 1 ≤ q → q ≤ 1 / 3 → 0 < √q ∧ Δ ^ 2 - 1 ≤ √q * (1 - √q) ∧ Δ ^ 2 - 1 ≤ √q ^ 2 := by
      intro q h1 h2
      have h3 : √q ^ 2 = q := Real.sq_sqrt (by linarith)
      have h4 : 1 / 4 ≤ √q := Real.le_sqrt_of_sq_le (by linarith)
      have h5 : √q ≤ 3 / 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      have h6 := mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h5)
      exact ⟨by linarith, by rw [hΔ2]; linarith, by rw [hΔ2, h3]; exact h1⟩
    intro d hd'
    rcases mem_insert.1 hd' with rfl | h
    · rw [hd, e4]; exact key _ (by norm_num) (by norm_num)
    · rw [mem_singleton.1 h, hd, e5]; exact key _ (by norm_num) (by norm_num)
  refine ⟨P, Δ, t, {dist (pt 4) (pt 0), dist (pt 5) (pt 0)}, pt 0, pt 1, hT, ht, hD,
    le_antisymm (card_centres_le_two hT ht _ hD _ _) ?_⟩
  refine Finset.one_lt_card.2 ⟨pt 4, ?_, pt 5, ?_, hne _ _ (by decide)⟩
  · exact mem_filter.2 ⟨mem_filter.2 ⟨hm _, Or.inr ⟨pt 3, mem_nbr.2 ⟨hm _, hone _ _ (by decide)⟩⟩⟩, _,
      mem_insert_self _ _, col 4 (Or.inl rfl)⟩
  · exact mem_filter.2 ⟨mem_filter.2 ⟨hm _, Or.inl ⟨pt 3, mem_nbr.2 ⟨hm _, htop _ _ (by decide)⟩⟩⟩, _,
      mem_insert_of_mem (mem_singleton_self _), col 5 (Or.inr rfl)⟩

end

end Erdos132RareDistances

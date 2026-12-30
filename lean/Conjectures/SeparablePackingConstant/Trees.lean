import Conjectures.SeparablePackingConstant.Small

/-!
# Spaces without deep separated trees

A direct route to `γ*(X) < 2` for super-reflexive spaces that does not use Enflo's renorming
theorem. If the ball of radius 2 contains no dyadic tree of depth `N` with increments of length at
least `1/5`, then suitable displacements exist, by an extremal argument on tree depths that replaces
the extremal argument on distances in Lemma 3.1.
-/

namespace SeparablePackingConstant

open Set L1SumsPackingConstant

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `x` is the root of a full dyadic tree of depth `n` in the ball of radius `b`: every inner node
is the midpoint `y` of its children `y ± p`, and `‖p‖ ≥ c`. -/
def HasTree (c b : ℝ) : ℕ → X → Prop
  | 0, x => ‖x‖ ≤ b
  | n + 1, x => ‖x‖ ≤ b ∧ ∃ p : X, c ≤ ‖p‖ ∧ HasTree c b n (x + p) ∧ HasTree c b n (x - p)

omit [NormedSpace ℝ X] in
theorem HasTree.norm_le {c b : ℝ} {n : ℕ} {x : X} (h : HasTree c b n x) : ‖x‖ ≤ b := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

/-- Two roots of trees of depth `m` that are far apart have a midpoint with a deeper tree. -/
theorem HasTree.mid {c b : ℝ} {n : ℕ} {x y : X} (hx : HasTree c b n x) (hy : HasTree c b n y)
    (h : 2 * c ≤ ‖x - y‖) : HasTree c b (n + 1) ((1 / 2 : ℝ) • (x + y)) := by
  refine ⟨?_, (1 / 2 : ℝ) • (x - y), ?_, ?_, ?_⟩
  · rw [norm_smul]; norm_num
    linarith [norm_add_le x y, hx.norm_le, hy.norm_le]
  · rw [norm_smul]; norm_num; linarith
  · convert hx using 1; module
  · convert hy using 1; module

/-- If trees of depth `N` do not exist, then `γ*(X) < 2`, with an explicit bound. -/
theorem gammaStar_le_of_no_tree (hX : ¬ FiniteDimensional ℝ X) {N : ℕ}
    (hN : ∀ x : X, ¬ HasTree (1 / 5) 2 N x) :
    gammaStar X ≤ ENNReal.ofReal (2 - 1 / (30 * (N + 1))) := by
  obtain ⟨ι, _, _, x, Small, hx, hbot, hstage, hcl⟩ := exists_small hX
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  set η : ℝ := 1 / (10 * (N + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hNη : N * η ≤ 1 / 10 := by
    rw [hη, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- every point at distance at least `9/10` from `Y` has a tree of depth `m` over a translate
  let G : ℕ → ℝ → Submodule ℝ X → Prop := fun m r Y =>
    ∀ u : X, ‖u‖ ≤ r → (∀ q ∈ Y, 9 / 10 ≤ ‖q + u‖) → ∃ p ∈ Y, HasTree (1 / 5) 2 m (u + p)
  obtain ⟨m, hmN, ⟨Ys, hYs, hG⟩, hnG⟩ : ∃ m < N, (∃ Y, Small Y ∧ G m (1 + (N - m : ℝ) * η) Y) ∧
      ¬ ∃ Y, Small Y ∧ G (m + 1) (1 + (N - (m + 1 : ℕ) : ℝ) * η) Y := by
    by_contra! h
    have : ∀ m ≤ N, ∃ Y, Small Y ∧ G m (1 + (N - m : ℝ) * η) Y := by
      intro m
      induction m with
      | zero =>
        refine fun _ => ⟨⊥, hbot, fun u hu _ => ⟨0, zero_mem _, ?_⟩⟩
        rw [add_zero]
        change ‖u‖ ≤ 2
        rw [Nat.cast_zero, sub_zero] at hu
        linarith
      | succ m ih => exact fun hm => h m hm (ih (by omega))
    obtain ⟨Y, hY, hGY⟩ := this N le_rfl
    obtain ⟨u, hu, hq⟩ := exists_far (hcl Y hY) (r := 9 / 10) (by norm_num)
    obtain ⟨p, -, hp⟩ := hGY u (by simpa using hu) hq
    exact hN _ hp
  set r : ℝ := 1 + (N - (m + 1 : ℕ) : ℝ) * η with hr
  have hmN' : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hmN
  have hr1 : 1 ≤ r := by
    have : 0 ≤ (N - (m + 1 : ℕ) : ℝ) * η := mul_nonneg (by linarith) hη0.le
    linarith
  have hrη : r + η = 1 + (N - m : ℝ) * η := by rw [hr]; push_cast; ring
  have hr2 : r + η ≤ 11 / 10 := by
    have : 0 ≤ (m : ℝ) * η := by positivity
    rw [hrη]; linarith
  have hr0 : 0 < r := by linarith
  rw [← hrη] at hG
  set ε : ℝ := 1 / (30 * (N + 1)) with hε
  have hεη : 3 * ε = η := by rw [hε, hη]; field_simp; norm_num
  refine gammaStar_le_of_choice hx Ys (fun Y => Small Y ∧ Ys ≤ Y)
    (fun α u => ⟨hstage Ys hYs α u, le_sup_left⟩)
    (fun Y => {u | ‖r • u‖ ≤ r ∧ (∀ q ∈ Y, 9 / 10 ≤ ‖q + r • u‖) ∧
      ∀ p ∈ Y, ¬ HasTree (1 / 5) 2 (m + 1) (r • u + p)}) (by positivity) (by linarith) ?_ ?_ ?_ ?_
  · rintro Y ⟨hY, -⟩
    have : ¬ G (m + 1) r Y := fun h => hnG ⟨Y, hY, h⟩
    simp only [G] at this
    push Not at this
    obtain ⟨u, hu, hq, hp⟩ := this
    refine ⟨r⁻¹ • u, ?_⟩
    simp only [mem_ofPred_eq, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    exact ⟨hu, hq, hp⟩
  · rintro Y - u ⟨hu, -⟩
    rw [norm_smul, Real.norm_of_nonneg hr0.le] at hu
    exact le_of_mul_le_mul_left (by linarith) hr0
  · rintro Y - u ⟨-, hu, -⟩ q hq
    have h1 := hu (r • q) (Y.smul_mem _ hq)
    rw [← smul_add, norm_smul, Real.norm_of_nonneg hr0.le] at h1
    by_contra! h2
    nlinarith
  · rintro Y Y' ⟨-, hYs1⟩ - hYY' v ⟨-, hv, -⟩ hvY' u ⟨hu, hud, hut⟩ q hq ς hς
    by_contra! hlt
    set w : X := r • q + (ς / 2) • (r • v) with hw
    have hwY' : w ∈ Y' := add_mem (Y'.smul_mem _ (hYY' hq))
      (Y'.smul_mem _ (Y'.smul_mem _ hvY'))
    have hz : ‖w + r • u‖ ≤ r + η := by
      have e : w + r • u = r • (q + (ς / 2) • v + u) := by rw [hw]; module
      rw [e, norm_smul, Real.norm_of_nonneg hr0.le]
      have : r * ‖q + (ς / 2) • v + u‖ ≤ r * (1 + 2 * ε) := by gcongr
      nlinarith
    -- a tree over `u` and a tree over the blocked point, both after a translation by `Y`
    obtain ⟨p₁, hp₁, ht₁⟩ := hG (r • u) (by linarith) fun q hq => hud q (hYY' (hYs1 hq))
    obtain ⟨p₂, hp₂, ht₂⟩ := hG (w + r • u) hz fun q hq => by
      rw [← add_assoc]; exact hud _ (add_mem (hYY' (hYs1 hq)) hwY')
    have hfar : 2 * (1 / 5 : ℝ) ≤ ‖(w + r • u + p₂) - (r • u + p₁)‖ := by
      have hs : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
      have e : (w + r • u + p₂) - (r • u + p₁) =
          (ς / 2) • ((2 * ς) • (r • q + p₂ - p₁) + r • v) := by
        rw [smul_add, smul_smul, show ς / 2 * (2 * ς) = ς * ς by ring, hs, hw]; module
      rw [e, norm_smul, Real.norm_eq_abs, abs_div, hς.abs, abs_two]
      have := hv _ (Y.smul_mem (2 * ς) (sub_mem (add_mem (Y.smul_mem r hq) (hYs1 hp₂))
        (hYs1 hp₁)))
      linarith
    refine hut ((1 / 2 : ℝ) • (w + p₂ + p₁)) (Y'.smul_mem _
      (add_mem (add_mem hwY' (hYY' (hYs1 hp₂))) (hYY' (hYs1 hp₁)))) ?_
    convert ht₂.mid ht₁ hfar using 1
    module

end SeparablePackingConstant

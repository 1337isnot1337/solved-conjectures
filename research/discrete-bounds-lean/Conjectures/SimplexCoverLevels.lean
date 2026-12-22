import Conjectures.SimplexCoverBlocks

/-!
# A cover by positive levels and the remaining set

On any one positive level, oddness forces the sum of two points to have
large norm. On the remaining set, combine the estimates from all blocks.
-/
namespace SimplexSphereCover
noncomputable section

variable {J : Type} [Fintype J] {m : J → ℕ} {n : ℕ}

/-- Leave one index for the points where every function is at most the threshold. -/
def levels {I : Type} (g : I → Euc n → ℝ) (t : ℝ) :
    Option I → Set (Euc n)
  | some i => {x | ‖x‖ = 1 ∧ t ≤ g i x}
  | none => {x | ‖x‖ = 1 ∧ ∀ i, g i x ≤ t}

lemma levels_cover {I : Type} (g : I → Euc n → ℝ) (t : ℝ)
    (r : Fin (n+1) ≃ Option I) :
    IsSphereCover n (n+1) (levels g t ∘ r) := by
  intro x hx
  rw [mem_sphere_zero_iff_norm] at hx
  rw [Set.mem_iUnion]
  by_cases h : ∀ i, g i x ≤ t
  · exact ⟨r.symm none, by rw [Function.comp_apply, Equiv.apply_symm_apply]; exact ⟨hx,h⟩⟩
  · push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨r.symm (some i), ?_⟩
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    exact ⟨hx,hi.le⟩

lemma dist_of_sum {x y : Euc n} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 2*t ≤ ‖x+y‖) :
    dist x y ≤ 2-t^2 := by
  have s : t^2 ≤ 1 := by nlinarith
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by linarith)
  have q := pow_le_pow_left₀ (by positivity) h 2
  rw [norm_add_sq_real, hx, hy] at q
  rw [norm_sub_sq_real, hx, hy]
  linarith only [q, sq_nonneg (t^2)]

lemma positive_sum {x y : Euc n} {g : Euc n → ℝ} {t : ℝ}
    (ho : Function.Odd g) (hl : LipschitzWith 1 g) (hx : t ≤ g x) (hy : t ≤ g y) :
    2*t ≤ ‖x+y‖ := by
  have z := hl.dist_le_mul x (-y)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ho, dist_eq_norm, sub_neg_eq_add, sub_neg_eq_add] at z
  linarith [(abs_le.mp z).2]

lemma block_cover (e : Directions m ≃ Fin n) {a t : ℝ} (ha : 0 ≤ a)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : (Real.sqrt (Fintype.card J) + 2)*t ≤ a)
    (hm : ∀ j, AbsoluteMargin (m j) a) :
    ∃ C : Fin (n+1) → Set (Euc n), IsSphereCover n (n+1) C ∧ PartsDiamLe C (2-t^2) := by
  choose f hf hf' using fun j ↦ (hm j).2
  let g : Directions m → Euc n → ℝ := fun i ↦ f i.1 i.2 ∘ blockAt e i.1
  let r : Fin (n+1) ≃ Option (Directions m) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_option, Fintype.card_congr e, Fintype.card_fin])
  refine ⟨_, levels_cover g t r, ?_⟩
  intro k x hx y hy
  rw [Function.comp_apply] at hx hy
  cases h : r k with
  | some i =>
    rw [h] at hx hy
    change ‖x‖ = 1 ∧ t ≤ g i x at hx
    change ‖y‖ = 1 ∧ t ≤ g i y at hy
    refine dist_of_sum ht ht' hx.1 hy.1 (positive_sum ?_ ?_ hx.2 hy.2)
    · exact fun z ↦ (hf i.1 i.2).1 (blockAt e i.1 z)
    · simpa using (hf i.1 i.2).2.comp (blockAt_lipschitz e i.1)
  | none =>
    rw [h] at hx hy
    change ‖x‖ = 1 ∧ ∀ i, g i x ≤ t at hx
    change ‖y‖ = 1 ∧ ∀ i, g i y ≤ t at hy
    apply dist_of_sum ht ht' hx.1 hy.1
    have bound (j : J) : a*‖blockAt e j x‖ ≤ t + ‖blockAt e j (x+y)‖ := by
      obtain ⟨i,hi⟩ := hf' j (blockAt e j x)
      rw [blockAt_add]
      exact block_control (hf j i).1 (hf j i).2 hi (hx.2 ⟨j,i⟩) (hy.2 ⟨j,i⟩)
    have H := repeated_margin ha ht (fun j ↦ ‖blockAt e j x‖) (fun j ↦ ‖blockAt e j (x+y)‖)
      (norm_nonneg (x+y)) (by rw [blockAt_norms, hx.1, one_pow])
      (blockAt_norms e (x+y)) (fun _ ↦ norm_nonneg _) bound
    linarith only [H,he]

end
end SimplexSphereCover

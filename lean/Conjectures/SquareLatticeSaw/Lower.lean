import Conjectures.SquareLatticeSaw.Bridge

/-!
# Section 1: the lower endpoint `b_w ≤ μ_{2w} ≤ μ`

A weak-bridge test, rotated so that its direction is the tube axis, is concatenated with
alternately reflected copies of itself; the tube susceptibility then bounds
`(z B_{p,q,i}(z))^{2k}` uniformly in `k` for every `z < 1/μ_{2w}`.
-/

namespace SquareLatticeSaw

open Finset Filter Topology

variable {d : ℕ}

/-- The straight walk of `n` positive steps along the axis `a`. -/
def straight (a : Fin d) : Pt d → ℕ → List (Pt d)
  | p, 0 => [p]
  | p, n + 1 => p :: straight a (p + dir (a, true)) n

theorem straight_props (a : Fin d) (n : ℕ) : ∀ p : Pt d,
    IsSAW p (straight a p n) ∧ (straight a p n).length = n + 1 ∧
      ∀ v ∈ straight a p n, p a ≤ v a ∧ ∀ j, j ≠ a → v j = p j := by
  induction n with
  | zero => intro p; simp [straight, isSAW_singleton]
  | succ n ih =>
    intro p
    obtain ⟨h1, h2, h3⟩ := ih (p + dir (a, true))
    have hpa : ∀ v ∈ straight a (p + dir (a, true)) n, p a < v a := by
      intro v hv; have := (h3 v hv).1; simp [dir] at this; omega
    refine ⟨?_, by simp [straight, h2], ?_⟩
    · obtain ⟨t, ht⟩ := h1.eq_cons
      refine ⟨by simp [straight], ?_, ?_⟩
      · simp only [straight]
        rw [ht]
        exact List.IsChain.cons_cons (adj_add_dir p _) (ht ▸ h1.2.1)
      · simp only [straight, List.nodup_cons]
        exact ⟨fun h => lt_irrefl _ (hpa p h), h1.2.2⟩
    · intro v hv
      simp only [straight, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨le_rfl, fun _ _ => rfl⟩
      · refine ⟨(hpa v hv).le, fun j hj => ?_⟩
        rw [(h3 v hv).2 j hj]; simp [dir, hj]

theorem one_le_tubeCount (a : Fin d) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : 1 ≤ tubeCount a m n := by
  have h0 : (0 : Pt d) ∈ tube a m := fun j _ => ⟨le_rfl, by simp; omega⟩
  refine le_trans ?_ (countIn_le_tubeCount h0 n)
  obtain ⟨h1, h2, h3⟩ := straight_props a n 0
  apply card_pos.mpr
  refine ⟨straight a 0 n, mem_sawsR.mpr ⟨⟨h1, h2⟩, fun v hv j hj => ?_⟩⟩
  rw [(h3 v hv).2 j hj]; exact h0 j hj

theorem one_le_muTube (a : Fin d) {m : ℕ} (hm : 1 ≤ m) : 1 ≤ muTube a m := by
  refine ge_of_tendsto' (tendsto_muTube a m) fun n => ?_
  exact Real.one_le_rpow (by exact_mod_cast one_le_tubeCount a hm n) (by positivity)

theorem coordSwap_apply_left (a i : Fin d) (x : Pt d) : (coordSwap a i).toFun x a = x i := by
  simp [coordSwap]

/-- Every `z < 1/μ_{2w}` is admissible. -/
theorem mem_zSet_of_lt (a : Fin d) {w : ℕ} (hw : 1 ≤ w) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : z * muTube a (2 * w) < 1) : z ∈ zSet d w := by
  classical
  have hμ := one_le_muTube a (m := 2 * w) (by omega)
  refine ⟨hz0, by nlinarith, fun p q i => ?_⟩
  rcases (bridges (2 * w) p q i).eq_empty_or_nonempty with he | ⟨γ₀, hγ₀⟩
  · simp [bridgePoly, he]
  set φ := coordSwap a i
  set F := (bridges (2 * w) p q i).image (List.map φ.toFun)
  obtain ⟨⟨hs₀, hb₀⟩, -, hr₀⟩ := mem_bridges.mp hγ₀
  have hpq : p i ≤ q i := (hr₀ p hs₀.mem).2
  have hinj : Set.InjOn (List.map φ.toFun) (bridges (2 * w) p q i) :=
    fun _ _ _ _ h => List.map_injective_iff.mpr φ.inj h
  have hsum : ∑ β ∈ F, wt z β = bridgePoly (2 * w) p q i z := by
    rw [sum_image hinj]
    exact sum_congr rfl fun β _ => by simp [wt, len_map]
  have htube : ∀ v ∈ box (0 : Pt d) (2 * w), φ.toFun v ∈ tube a (2 * w) := by
    intro v hv j _
    have := (mem_box.mp hv) (Equiv.swap a i j)
    simp [φ, coordSwap] at this ⊢
    exact_mod_cast this
  have hF : BridgeFamily a (2 * w) (φ.toFun p) (φ.toFun q) F := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro β hβ <;> obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hβ <;>
      obtain ⟨⟨hs, hb⟩, hl, hr⟩ := mem_bridges.mp hγ
    · exact hs.map φ
    · rw [List.getLast?_map, hl]; rfl
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      simp only [φ, coordSwap_apply_left]; exact hr u hu
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact htube u (hb u hu)
  have h := hF.weight_le (by simp only [φ, coordSwap_apply_left]; exact hpq)
    (htube p (hb₀ p hs₀.mem)) hz0 hz
  rwa [hsum] at h

/-- **Section 1.** `b_w ≤ μ_{2w}` for the tube of width `2w` along any axis. -/
theorem bw_le_muTube (a : Fin d) {w : ℕ} (hw : 1 ≤ w) : bw d w ≤ muTube a (2 * w) := by
  have hμ := one_le_muTube a (m := 2 * w) (by omega)
  have hμpos : 0 < muTube a (2 * w) := by linarith
  unfold bw
  apply inv_le_of_inv_le₀ hμpos
  by_contra hlt
  push Not at hlt
  set z := (zw d w + (muTube a (2 * w))⁻¹) / 2
  have hz1 : zw d w < z := by simp only [z]; linarith
  have hz2 : z < (muTube a (2 * w))⁻¹ := by simp only [z]; linarith
  have hz0 : 0 ≤ z := le_trans (zw_pos d w).le hz1.le
  have hzμ : z * muTube a (2 * w) < 1 := by
    have := mul_lt_mul_of_pos_right hz2 hμpos
    rwa [inv_mul_cancel₀ hμpos.ne'] at this
  exact absurd (le_zw (mem_zSet_of_lt a hw hz0 hzμ)) (not_le.mpr hz1)

/-- `1 ≤ b_w ≤ μ_{2w} ≤ μ ≤ 2d`. -/
theorem one_le_bw_le_muTube_le_mu (a : Fin d) {w : ℕ} (hw : 1 ≤ w) :
    1 ≤ bw d w ∧ bw d w ≤ muTube a (2 * w) ∧ muTube a (2 * w) ≤ mu d ∧ mu d ≤ 2 * d :=
  ⟨one_le_bw d w, bw_le_muTube a hw, muTube_le_mu a _, mu_le_two_d⟩

end SquareLatticeSaw

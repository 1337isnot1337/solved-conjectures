import Conjectures.YanPengCoreLink

/-! Removing one vertex costs at most the degree of a pair.
The estimate also retains the original vertex's degree in the smaller scale. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {r q : ℕ} {V : Type} [DecidableEq V] {G : Graph V} {W : Finset V} {x y : V}

theorem degree_loss (u : IsUniform r G) (onW : On G (insert x W)) (ne : y ≠ x) :
    degree G y ≤ degree (restrict G W) y + W.card^(r-2) := by
  have sub : star G y ⊆ star (restrict G W) y ∪ pairStar G x y := by
    intro e he
    obtain ⟨mem,hy⟩ := mem_star.mp he
    by_cases hx : x ∈ e
    · exact mem_union_right _ (mem_pairStar.mpr ⟨⟨mem,hx⟩,hy⟩)
    refine mem_union_left _ (mem_star.mpr ⟨mem_restrict.mpr ⟨mem,?_⟩,hy⟩)
    intro z hz
    exact (mem_insert.mp (onW _ mem hz)).resolve_left (fun h => hx (h ▸ hz))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (star_pair_le u onW ne) _))

theorem delete_one (hr : 3 ≤ r) (hq : r ≤ q) {ζ : ℝ} (hz : 0 < ζ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] {G : Graph V}
      {W : Finset V} {x : V}, N ≤ W.card → x ∉ W → IsUniform r G → On G (insert x W) →
      MinDegree G (insert x W) (((r:ℝ)*level r q-η)*((W.card:ℝ)+1)^(r-1)) →
      MinDegree (restrict G W) W (((r:ℝ)*level r q-ζ)*(W.card:ℝ)^(r-1)) ∧
      ((r:ℝ)*level r q-ζ)*(W.card:ℝ)^(r-1) ≤ degree G x := by
  have rp : 0 < r := by omega
  have qp : 0 < q := by omega
  have dp := Nat.descFactorial_pos.mpr hq
  have pos : 0 < (r:ℝ)*level r q := by unfold level dval; positivity
  let η := min (ζ/2) ((r:ℝ)*level r q)
  have small : η ≤ ζ/2 := min_le_left _ _
  have left : 0 ≤ (r:ℝ)*level r q-η := sub_nonneg.mpr (min_le_right _ _)
  obtain ⟨N,hn⟩ := exists_nat_gt (2/ζ)
  refine ⟨η,lt_min (by positivity) pos,N,?_⟩
  intro V _ G W x card hx u onW mind
  have large : 2 ≤ (W.card:ℝ)*ζ :=
    (div_le_iff₀ hz).mp (hn.le.trans (Nat.cast_le.mpr card))
  have slack : (W.card:ℝ)^(r-2) ≤ (ζ-η)*(W.card:ℝ)^(r-1) := by
    have b : 1 ≤ (ζ-η)*(W.card:ℝ) := by
      linarith only [large,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) W.card)]
    have a := mul_le_mul_of_nonneg_right b (show 0 ≤ (W.card:ℝ)^(r-2) by positivity)
    rw [show r-1 = r-2+1 by omega,pow_succ]
    linarith only [a]
  have keep : ∀ z ∈ insert x W, ((r:ℝ)*level r q-ζ)*(W.card:ℝ)^(r-1) +
      (W.card:ℝ)^(r-2) ≤ degree G z := by
    intro z hz'
    refine le_trans ?_ (mind z hz')
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg W.card) (le_add_of_nonneg_right zero_le_one) (r-1)) left)
    linarith only [slack]
  refine ⟨?_,le_trans (le_add_of_nonneg_right (by positivity))
    (keep x (mem_insert_self x W))⟩
  intro y hy
  have loss : (degree G y:ℝ) ≤ degree (restrict G W) y + (W.card:ℝ)^(r-2) := by
    exact_mod_cast degree_loss u onW (show y ≠ x by rintro rfl; contradiction)
  exact le_of_add_le_add_right ((keep y (mem_insert_of_mem hy)).trans loss)

end
end YanPengSparsePerfection.Turan

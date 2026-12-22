import Conjectures.YanPengStableCount

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q N : ℕ} {G H : Graph V} {U W Z : Finset V}
  {x : V} {F : Graph (Fin t)} {A b τ ζ d : ℝ}

theorem SmallOutside.common {Y : Finset V} (h : SmallOutside U W b) (k : SmallOutside U Y b)
    (hz : 1 ≤ b*U.card) (x : V) : SmallOutside U ((W ∩ Y).erase x) (3*b) := by
  have sub : U \ (W ∩ Y).erase x ⊆ insert x ((U \ W) ∪ (U \ Y)) := by
    intro y hy
    obtain ⟨hu,d⟩ := mem_sdiff.mp hy
    by_cases e : y = x
    · exact mem_insert.mpr (Or.inl e)
    refine mem_insert.mpr (Or.inr ?_)
    by_cases m : y ∈ W
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hu,fun y' => d (mem_erase.mpr
        ⟨e,mem_inter.mpr ⟨m,y'⟩⟩)⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hu,m⟩)
  have bound := (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have d := (Nat.cast_le (α:=ℝ)).mpr bound
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at d
  unfold SmallOutside at *
  linarith

theorem SmallOutside.min (hr : 3 ≤ r) (unif : IsUniform r G) (onU : On G U)
    (sub : W ⊆ U) (small : SmallOutside U W b)
    (mind : MinDegree G W (d*(U.card:ℝ)^(r-1))) {a : ℝ} (loss : a+b ≤ d) :
    MinDegree (restrict G W) W (a*(W.card:ℝ)^(r-1)) := by
  intro x hx
  by_cases ha : 0 ≤ a
  · have le := (Nat.cast_le (α:=ℝ)).mpr (delete_degree unif onU hx)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at le
    have cost := mul_le_mul_of_nonneg_right (show ((U \ W).card:ℝ) ≤ b*U.card from small)
      (show 0 ≤ (U.card:ℝ)^(r-2) by positivity)
    rw [mul_assoc b,← pow_succ',show r-2+1 = r-1 by omega] at cost
    have ia := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) W.card)
      (Nat.cast_le.mpr (card_le_card sub)) (r-1)
    refine (mul_le_mul_of_nonneg_left ia ha).trans ?_
    linarith only [le,cost,mind x hx,
      mul_le_mul_of_nonneg_right loss (show 0 ≤ (U.card:ℝ)^(r-1) by positivity)]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (by positivity)).trans
    (Nat.cast_nonneg _)

theorem Extendible.restore [Fintype V] (ext : Extendible r q N F d)
    (hr : 3 ≤ r) (unif : IsUniform r G) (onU : On G U) (free : Free F G)
    (sub : W ⊆ U) (high : MinDegree G W (A*(U.card:ℝ)^(r-1)))
    (sz : 2*N ≤ U.card) (hb : b ≤ 1/2) (gap : d+b ≤ A)
    (small : SmallOutside U Z b) (zw : Z ⊆ W) (pc : Partite q (restrict G Z)) :
    Partite q (restrict G W) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases s : W ⊆ Z
    · rwa [Subset.antisymm s zw]
    obtain ⟨x,hx,nx⟩ := not_subset.mp s
    have m := small.mono zw
    have z : N ≤ W.card := by have := m.half hb; omega
    refine ext z (restrict_uniform unif _) (restrict_on _ _) (free.mono (restrict_sub G W))
      (m.min hr unif onU sub high gap) x hx ?_
    rw [restrict_restrict G (erase_subset _ _)]
    refine ih (W.erase x) (erase_ssubset hx) ((erase_subset _ _).trans sub)
      (fun y hy => high y (mem_of_mem_erase hy)) ?_
    exact fun y hy => mem_erase.mpr ⟨fun e => nx (e ▸ hy),zw hy⟩

end
end YanPengSparsePerfection.Turan

import Conjectures.LinearChordFraction.Basic

/-!
# Separated vertices on a linear forest

If `Y ⊆ W` is a set of vertices pairwise at distance greater than `2ρ` in `H`, and `F` is a
linear forest of `H` on `W` with `p` paths, then `(ρ+1)|Y| ≤ (ρ+1) p + |W|`.
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

/-- `S` is closed under `F`-neighbours inside `W`. -/
def Closed (F : SimpleGraph ℕ) (W S : Finset ℕ) : Prop := ∀ s ∈ S, nb F W s ⊆ S

lemma ball_big_or_closed (F : SimpleGraph ℕ) (W : Finset ℕ) (y : ℕ) :
    ∀ i, i + 1 ≤ (ball F W y i).card ∨ Closed F W (ball F W y i) := by
  intro i
  induction i with
  | zero => left; simp [ball]
  | succ i ih =>
    by_cases hsub : (ball F W y i).biUnion (nb F W) ⊆ ball F W y i
    · right
      have heq : ball F W y (i + 1) = ball F W y i := by
        simp only [ball]; exact Finset.union_eq_left.mpr hsub
      rw [heq]
      intro s hs v hv
      exact hsub (Finset.mem_biUnion.mpr ⟨s, hs, hv⟩)
    · left
      have hcl : ¬ Closed F W (ball F W y i) := by
        intro hc
        apply hsub
        intro v hv
        obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.mp hv
        exact hc s hs hv
      have h1 := ih.resolve_right hcl
      have hss : ball F W y i ⊂ ball F W y (i + 1) := by
        simp only [ball]
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
        intro he
        apply hsub
        intro v hv
        rw [he]; exact Finset.mem_union_right _ hv
      have := Finset.card_lt_card hss
      omega

lemma closed_sum_dg {F : SimpleGraph ℕ} {W S : Finset ℕ} (hS : S ⊆ W) (hc : Closed F W S) :
    ∑ s ∈ S, dg F W s = ep F S := by
  rw [ep_eq_sum]
  apply Finset.sum_congr rfl
  intro s hs
  unfold dg
  congr 1
  ext v
  simp only [Finset.mem_filter]
  constructor
  · intro ⟨hv, hadj⟩
    exact ⟨hc s hs (by simp [nb, hv, hadj]), hadj⟩
  · intro ⟨hv, hadj⟩
    exact ⟨hS hv, hadj⟩

theorem lemmaB {H F : SimpleGraph ℕ} {W Y : Finset ℕ} {ρ : ℕ}
    (hF : LinForest H W F) (hY : Y ⊆ W) (hsep : Sep H Y (2 * ρ)) :
    2 * (ρ + 1) * Y.card + (ρ + 1) * ep F W ≤ 2 * (ρ + 1) * W.card + 2 * W.card := by
  set B : ℕ → Finset ℕ := fun y => ball F W y ρ with hB
  have hBW : ∀ y ∈ Y, B y ⊆ W := fun y hy => ball_subset F W (hY hy) ρ
  have hdisj : (Y : Set ℕ).PairwiseDisjoint B := by
    intro y hy y' hy' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    have h1 := walkLe_of_mem_ball hv
    have h2 := walkLe_of_mem_ball hv'
    have h3 : WalkLe F y y' (ρ + ρ) := h1.trans h2.symm
    exact hsep y hy y' hy' hne (h3.mono hF.le (by omega))
  set Yc := Y.filter (fun y => Closed F W (B y)) with hYc
  set Yb := Y.filter (fun y => ¬ Closed F W (B y)) with hYb
  have hsplit : Y.card = Yc.card + Yb.card := by
    rw [hYc, hYb]; exact (Finset.card_filter_add_card_filter_not _).symm
  -- big balls
  have hbig : (ρ + 1) * Yb.card ≤ W.card := by
    have hd : (Yb : Set ℕ).PairwiseDisjoint B :=
      hdisj.subset (by intro y hy; exact (Finset.mem_filter.mp hy).1)
    have hcard := Finset.card_biUnion hd
    have hsub : Yb.biUnion B ⊆ W := by
      intro v hv
      obtain ⟨y, hy, hv⟩ := Finset.mem_biUnion.mp hv
      exact hBW y (Finset.mem_filter.mp hy).1 hv
    have := Finset.card_le_card hsub
    have hge : ∑ _y ∈ Yb, (ρ + 1) ≤ ∑ y ∈ Yb, (B y).card := by
      apply Finset.sum_le_sum
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      exact (ball_big_or_closed F W y ρ).resolve_right hy'.2
    rw [Finset.sum_const, smul_eq_mul] at hge
    rw [mul_comm]
    omega
  -- closed balls
  have hclosed : 2 * Yc.card + ep F W ≤ 2 * W.card := by
    have hd : (Yc : Set ℕ).PairwiseDisjoint B :=
      hdisj.subset (by intro y hy; exact (Finset.mem_filter.mp hy).1)
    set U := Yc.biUnion B with hU
    have hUW : U ⊆ W := by
      intro v hv
      obtain ⟨y, hy, hv⟩ := Finset.mem_biUnion.mp hv
      exact hBW y (Finset.mem_filter.mp hy).1 hv
    have hcardU : U.card = ∑ y ∈ Yc, (B y).card := Finset.card_biUnion hd
    have hsumU : ∑ v ∈ U, dg F W v = ∑ y ∈ Yc, ∑ v ∈ B y, dg F W v := Finset.sum_biUnion hd
    have hper : ∀ y ∈ Yc, ∑ v ∈ B y, dg F W v + 2 ≤ 2 * (B y).card := by
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      rw [closed_sum_dg (hBW y hy'.1) hy'.2]
      exact hF.forest _ (hBW y hy'.1) ⟨y, mem_ball_self _ _ _ _⟩
    have h1 : ∑ y ∈ Yc, (∑ v ∈ B y, dg F W v + 2) ≤ ∑ y ∈ Yc, 2 * (B y).card :=
      Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h1
    have hrest : ∑ v ∈ W \ U, dg F W v ≤ 2 * (W \ U).card := by
      calc _ ≤ ∑ _v ∈ W \ U, 2 := Finset.sum_le_sum (fun v _ => hF.deg v)
        _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hWsplit : ∑ v ∈ W, dg F W v = ∑ v ∈ U, dg F W v + ∑ v ∈ W \ U, dg F W v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUW]
    have hcd := Finset.card_sdiff_add_card_eq_card hUW
    rw [ep_eq_sum]
    omega
  rw [hsplit]
  nlinarith [hbig, hclosed]

end

end LinearChordFraction

import Definitions.Def_Prove2MeErdos23VegaTemplate
import Theorems.Thm_Prove2MeErdos23VegaTemplate_badMass_le_of_sparse_crown
import Theorems.Thm_Prove2MeErdos23VegaTemplate_badMass_le_of_dense_triangleFree

open Prove2MeErdos23VegaTemplate

open scoped BigOperators

namespace U374

theorem fw_core_free (l1 l2 l3 : Label) (r1 r2 r3 : ℕ)
    (h12 : Forward l1 l2 r1 r2 ∨ Forward l2 l1 r2 r1)
    (h13 : Forward l1 l3 r1 r3 ∨ Forward l3 l1 r3 r1)
    (h23 : Forward l2 l3 r2 r3 ∨ Forward l3 l2 r3 r2) : False := by
  have key : ∀ i j : Fin 3, i = j + 1 → j = i + 1 → False := by decide
  have key3 : ∀ i j k : Fin 3, i = j + 1 → i = k + 1 → j = k + 1 → False := by decide
  have key4 : ∀ i j : Fin 3, i = j → j = i + 1 → False := by decide
  cases l1 <;> cases l2 <;> cases l3 <;> simp only [Forward, or_false, false_or, or_self] at h12 h13 h23 <;> grind

theorem bm_scale {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (k : ℝ) (c : V → Bool) :
    badMass G (fun v => k * w v) c = k ^ 2 * badMass G w c := by
  unfold badMass
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

theorem bm_mono {V : Type*} [Fintype V] (G H : SimpleGraph V) (h : ∀ u v, G.Adj u v → H.Adj u v) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (c : V → Bool) : badMass G w c ≤ badMass H w c := by
  unfold badMass
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  have := mul_nonneg (hw u) (hw v)
  split_ifs with h1 h2 h2
  · exact le_refl _
  · exact absurd ⟨h _ _ h1.1, h1.2⟩ h2
  · exact this
  · exact le_refl _

/-- the full template graph with ranks made injective -/
theorem closure {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : OrderedCrown G) :
    ∃ (H : SimpleGraph V) (label : V → Label) (rank : V → ℕ), Function.Injective rank ∧
      (∀ u v, H.Adj u v ↔ (Forward (label u) (label v) (rank u) (rank v) ∨
        Forward (label v) (label u) (rank v) (rank u))) ∧ ∀ u v, G.Adj u v → H.Adj u v := by
  obtain ⟨label, r0, h⟩ := hG
  let e := Fintype.equivFin V
  let N := Fintype.card V
  let rank : V → ℕ := fun v => r0 v * N + (e v).val
  have hmono : ∀ u v, r0 u < r0 v → rank u < rank v := fun u v huv => by
    have h1 : (e u).val < N := (e u).isLt
    have h2 : (r0 u + 1) * N ≤ r0 v * N := Nat.mul_le_mul_right _ huv
    show r0 u * N + (e u).val < r0 v * N + (e v).val
    nlinarith
  have hinj : Function.Injective rank := fun u v huv => by
    rcases lt_trichotomy (r0 u) (r0 v) with q | q | q
    · exact absurd huv (hmono u v q).ne
    · change r0 u * N + (e u).val = r0 v * N + (e v).val at huv
      rw [q] at huv
      exact e.injective (Fin.ext (Nat.add_left_cancel huv))
    · exact absurd huv.symm (hmono v u q).ne
  have hf : ∀ u v, Forward (label u) (label v) (r0 u) (r0 v) →
      Forward (label u) (label v) (rank u) (rank v) := fun u v => by
    have := hmono u v
    generalize label u = lu
    generalize label v = lv
    cases lu <;> cases lv <;> simp only [Forward] <;> first | exact id | exact fun q => ⟨q.1, this q.2⟩
  have hirr : ∀ (l : Label) (r : ℕ), ¬ Forward l l r r := fun l r => by
    cases l <;> simp [Forward]
  refine ⟨⟨fun u v => Forward (label u) (label v) (rank u) (rank v) ∨
      Forward (label v) (label u) (rank v) (rank u), ⟨fun u v q => Or.symm q⟩, ⟨fun u q => ?_⟩⟩, label, rank, hinj,
    fun u v => Iff.rfl, fun u v q => (h u v q).imp (hf u v) (hf v u)⟩
  exact q.elim (hirr _ _) (hirr _ _)

end U374

open U374 in
theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : OrderedCrown G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ c : V → Bool, badMass G w c ≤ (∑ v, w v)^2/25 := by
  classical
  obtain ⟨H, label, rank, hinj, hH, hGH⟩ := closure G hG
  suffices h : ∃ c : V → Bool, badMass H w c ≤ (∑ v, w v)^2/25 by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, (bm_mono G H hGH w hw c).trans hc⟩
  have hS : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => hw v
  rcases hS.eq_or_lt with h0 | h0
  · have hz : ∀ v, w v = 0 := fun v => (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hw v).1 h0.symm v (Finset.mem_univ v)
    refine ⟨fun _ => true, le_of_eq ?_⟩
    rw [← h0]; unfold badMass; simp [hz]
  · set S := ∑ v, w v with hSd
    have hsum : ∑ v, S⁻¹ * w v = 1 := by
      rw [← Finset.mul_sum, ← hSd]; exact inv_mul_cancel₀ h0.ne'
    have hw' : ∀ v, 0 ≤ S⁻¹ * w v := fun v => mul_nonneg (inv_nonneg.2 h0.le) (hw v)
    have key : ∃ c : V → Bool, badMass H (fun v => S⁻¹ * w v) c ≤ 1/25 := by
      rcases le_total (badMass H (fun v => S⁻¹ * w v) (fun _ => true)) (19/100) with he | he
      · exact Prove2MeErdos23VegaTemplate.badMass_le_of_sparse_crown H label rank hinj hH _ hw' hsum he
      · refine Prove2MeErdos23VegaTemplate.badMass_le_of_dense_triangleFree H ?_ _ hw' hsum he
        intro s hs
        obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.1 hs
        exact fw_core_free _ _ _ _ _ _ ((hH a b).1 hab) ((hH a c).1 hac) ((hH b c).1 hbc)
    obtain ⟨c, hc⟩ := key
    refine ⟨c, ?_⟩
    rw [bm_scale] at hc
    have hp : 0 < S ^ 2 := by positivity
    have : badMass H w c = S ^ 2 * (S⁻¹ ^ 2 * badMass H w c) := by
      field_simp
    rw [this]
    calc S ^ 2 * (S⁻¹ ^ 2 * badMass H w c) ≤ S ^ 2 * (1/25) := mul_le_mul_of_nonneg_left hc hp.le
      _ = S ^ 2 / 25 := by ring

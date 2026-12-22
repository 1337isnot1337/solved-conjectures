import Conjectures.PCFBlockAppend
import Conjectures.PCFBlockDisjoint

/-! Each enlarged core has the required density and list agreement. -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]

variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}

theorem Rigid.enlarge (h : Rigid N A Q a x) (hs : Simple N) (hd : ∀ v, (N v).card ≤ Q)
    (lists : ∀ v, (A v).card = Q) (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q)
    (E : Finset V) (disj : Disjoint (core N A Q a x) E)
    (meet : ∀ z ∈ E, ¬ Disjoint (core N A Q a x) (core N A Q a z)) :
    BlockAt N A Q a x (core N A Q a x ∪ E) := by
  let S := core N A Q a x
  have ex (z : V) (hz : z ∈ E) := h.overlap hd lists ha small big (meet z hz)
  have limit := h.append_size hs hd ha small big E disj (fun z hz => (ex z hz).1)
  have bound : ((S ∪ E).card:ℝ) ≤ (1+7*a)*Q := by
    have sz : (S.card:ℝ) ≤ Q := by exact_mod_cast (card_le_card core_subset).trans (hd x)
    rw [card_union_of_disjoint disj,Nat.cast_add]
    linarith only [sz,limit]
  have diff (z : V) (hz : z ∈ S ∪ E) : ((A z \ A x).card:ℝ) ≤ 2*a*Q := by
    rcases mem_union.mp hz with hc|he
    · linarith only [(mem_core.mp hc).2.2,mul_nonneg ha.le (Nat.cast_nonneg Q)]
    exact (ex z he).2
  have den (z : V) (hz : z ∈ S ∪ E) : (1-8*a)*Q ≤ ((N z ∩ (S ∪ E)).card:ℝ) := by
    have sub : N z ∩ S ⊆ N z ∩ (S ∪ E) :=
      inter_subset_inter (Subset.refl _) subset_union_left
    apply le_trans _ (Nat.cast_le.mpr (card_le_card sub))
    rcases mem_union.mp hz with hc|he
    · have low : (1-6*a)*Q ≤ ((N z ∩ S).card:ℝ) := h.core_inside hd ha small big hc
      linarith only [low,mul_nonneg ha.le (Nat.cast_nonneg Q)]
    exact (ex z he).1
  refine ⟨bound,diff,den,fun z hz => ?_,fun z hz => ?_⟩
  · have hdeg : ((N z).card:ℝ) ≤ Q := by exact_mod_cast hd z
    have eq := sdiff_size (N z) (S ∪ E)
    change (((N z) \ (S ∪ E)).card:ℝ) ≤ _
    linarith only [eq,hdeg,den z hz]
  have eq := sdiff_size (S ∪ E) (N z)
  rw [inter_comm] at eq
  change (((S ∪ E) \ N z).card:ℝ) ≤ _
  linarith only [eq,bound,den z hz]

theorem blocks_exist [Fintype V] (hs : Simple N) (hd : ∀ v, (N v).card ≤ Q)
    (lists : ∀ v, (A v).card = Q) (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q) :
    ∃ I B, Blocks N A Q a I B := by
  obtain ⟨I,h⟩ := centers_exist (A:=A) hd ha small big
  obtain ⟨E,hdj,meet,disj,cover⟩ := h.assign
  exact ⟨I,fun i => core N A Q a i ∪ E i,
    fun i hi => (h.rigid i hi).enlarge hs hd lists ha small big (E i) (hdj i hi) (meet i hi),
    disj,cover⟩

end
end PCF

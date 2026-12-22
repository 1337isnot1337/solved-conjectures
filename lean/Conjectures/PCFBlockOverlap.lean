import Conjectures.PCFBlockCore

/-! A common member of two cores certifies both neighborhood
overlap and similarity of the two reference lists. -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]

variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}

theorem Rigid.core_inside (h : Rigid N A Q a x) (hd : ∀ v, (N v).card ≤ Q)
    (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q)
    (hy : y ∈ core N A Q a x) :
    (1-6*a)*Q ≤ ((N y ∩ core N A Q a x).card:ℝ) := by
  have meet := meet_size (N y) (N x) (core N A Q a x)
  rw [inter_eq_right.mpr core_subset] at meet
  have degree : ((N x).card:ℝ) ≤ Q := by exact_mod_cast hd x
  linarith only [meet,degree,(mem_core.mp hy).2.1,h.core_size (hd x) ha small big]

theorem Rigid.overlap (h : Rigid N A Q a x) (hd : ∀ v, (N v).card ≤ Q)
    (lists : ∀ v, (A v).card = Q) (ha : 0 < a) (small : a ≤ 1/100) (big : 1 ≤ a^2*Q)
    (meet : ¬ Disjoint (core N A Q a x) (core N A Q a z)) :
    (1-8*a)*Q ≤ ((N z ∩ core N A Q a x).card:ℝ) ∧
    ((A z \ A x).card:ℝ) ≤ 2*a*Q := by
  obtain ⟨y,hy,hz⟩ := not_disjoint_iff.mp meet
  obtain ⟨_,hyn,hya⟩ := mem_core.mp hy
  obtain ⟨_,hzn,hza⟩ := mem_core.mp hz
  constructor
  · have e := meet_size (N z) (N y) (N x)
    have f := meet_size (N z) (N x) (core N A Q a x)
    rw [inter_eq_right.mpr core_subset] at f
    rw [inter_comm (N z) (N y)] at e
    have degree (v : V) : ((N v).card:ℝ) ≤ Q := by exact_mod_cast hd v
    linarith only [e,f,hyn,hzn,degree y,degree x,h.core_size (hd x) ha small big]
  have sub : A z \ A x ⊆ (A z \ A y) ∪ (A y \ A x) := by
    intro c hc
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hc
    by_cases h3 : c ∈ A y
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h3,h2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨h1,h3⟩)
  have e := (card_le_card sub).trans (card_union_le _ _)
  have rev : (A z \ A y).card = (A y \ A z).card := by rw [card_sdiff,card_sdiff,lists,lists,inter_comm]
  rw [rev] at e
  have f := Nat.cast_le (α:=ℝ) |>.mpr e
  rw [Nat.cast_add] at f
  linarith only [f,hya,hza]

end
end PCF

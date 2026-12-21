import Conjectures.PerturbedSquaresScale

/-! Partition represented squares into rectangles with all cross sums at most X. -/

namespace PerturbedSquares
open Finset
noncomputable section

def roots (R : Set ℕ) (m : ℕ) : Finset ℕ := by
  classical
  exact (range m).filter fun i => i^2 ∈ R

@[simp] lemma mem_roots {R : Set ℕ} {m i : ℕ} : i ∈ roots R m ↔ i < m ∧ i^2 ∈ R := by
  simp [roots]

lemma split_count {E : Finset ℕ} {m H l : ℕ} (he : ∀ i ∈ E, i < m) :
    E.card ≤ (E.filter fun i => H ≤ i ∧ i+l < m).card + H + l := by
  have ht : E ⊆ ((E.filter fun i => H ≤ i ∧ i+l < m) ∪ range H) ∪ Ico (m-l) m := by
    intro i hi
    have h := he _ hi
    simp only [mem_union,mem_filter,mem_range,mem_Ico,hi,true_and]
    omega
  refine (card_le_card ht).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans_eq (by rw [card_range])) ?_))
  rw [Nat.card_Ico]
  omega

lemma grid_size {T m H : ℕ} (hT : 0 < T) (h : 4*T*(H+2) ≤ m) :
    let t := 4*T
    let l := m/t+2
    let r := (m-1)*l
    H ≤ r ∧ m^2 ≤ t*r ∧ 2*T*(H+l) ≤ m := by
  let t := 4*T
  let l := m/t+2
  have ht : 4 ≤ t := by unfold t;omega
  have hh : t*(H+2) ≤ m := h
  have hh' := (Nat.mul_le_mul_right (H+2) ht).trans hh
  have hm : 2 ≤ m := by omega
  have hl : 1 ≤ l := le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _)
  have hb := Nat.mod_add_div m t
  have hb' := Nat.mod_lt m (by omega : 0 < t)
  have h₁ : m+2 ≤ t*l := by
    unfold l
    rw [Nat.mul_add]
    omega
  have h₂ : t*(H+l) ≤ 2*m := by
    unfold l
    rw [Nat.mul_add, Nat.mul_add]
    rw [Nat.mul_add] at hh
    omega
  change H ≤ (m-1)*l ∧ m^2 ≤ t*((m-1)*l) ∧ 2*T*(H+l) ≤ m
  refine ⟨le_trans (show H ≤ m-1 by omega) (Nat.le_mul_of_pos_right _ hl),?_,?_⟩
  · calc
      _ ≤ (m-1)*(m+2) := by
        rw [Nat.sub_mul]
        exact Nat.le_sub_of_add_le (by nlinarith)
      _ ≤ (m-1)*(t*l) := Nat.mul_le_mul_left _ h₁
      _ = _ := by ring
  · unfold t at h₂
    linarith only [h₂]

lemma grid_rows {A B : Set ℕ} {X m T H M P D : ℕ} (hT : 0 < T) (hM : 0 < M)
    (hH : 0 < H) (hd : 1 ≤ D) (hD : DivisorBound X D) (hP : D^20 ≤ P*X)
    (hm : m = X.sqrt+1) (hg : 4*T*(H+2) ≤ m)
    (hc : threshold (6*(4*T)*T) H M P ≤ m)
    (hA : 2*M*(6*(4*T)*T) ≤ (cut A H).card) (hB : 2*M*(6*(4*T)*T) ≤ (cut B H).card)
    (hr : (cut (sums A B) X).card ≤ M*m) :
    T*(roots (sums A B) m).card ≤ m := by
  let t := 4*T
  let l := m/t+2
  let r := (m-1)*l
  let S := roots (sums A B) m
  let E := S.filter fun i => H ≤ i ∧ i+l < m
  obtain ⟨hr₁,hr₂,hl⟩ := grid_size hT hg
  have hx : X < m^2 := hm.symm ▸ Nat.lt_succ_sqrt' X
  have hs : ∀ i ∈ E, ∃ a ∈ A, ∃ b ∈ B, a+b = i^2 := fun _ hi =>
    (mem_roots.mp (mem_filter.mp hi).1).2
  choose! a ha b hb he using hs
  have hpg : 0 < r := hH.trans_le hr₁
  have hi : ∀ i ∈ E, i^2 + r ≤ X := by
    intro i hi
    have h₁ : i+l ≤ X.sqrt := by
      have ht : i+l < m := (mem_filter.mp hi).2.2
      omega
    have h₂ := Nat.mul_le_mul_right X.sqrt h₁
    have h₃ := Nat.mul_le_mul_left i ((Nat.le_add_right i l).trans h₁)
    unfold r
    rw [hm,Nat.add_sub_cancel]
    nlinarith only [h₂,h₃,Nat.sqrt_le X]
  have hf : ∀ i ∈ E, a i / r < t := by
    intro i h
    have hy := hi i h
    have hz := he i h
    exact (Nat.div_lt_iff_lt_mul hpg).mpr
      ((show a i ≤ X by omega).trans_lt (hx.trans_le hr₂))
  have hh : 2*T*E.card ≤ m := by
    refine div_group E (fun i => a i/r) (by unfold t;positivity : 0 < t) hf ?_
    intro j _
    refine small_group (a := a) (b := b) hH hd hD hM
      (fun i h => ha i (mem_filter.mp h).1)
      (fun i h => hb i (mem_filter.mp h).1)
      (fun i h => he i (mem_filter.mp h).1) ?_ ?_ hx.le hP hc hA hB hr
    · intro i h
      have h' := (mem_filter.mp h).1
      exact ⟨(mem_filter.mp h').2.1, (Nat.add_le_add_left hr₁ _).trans (hi i h')⟩
    · intro i h k h'
      obtain ⟨_,ei⟩ := mem_filter.mp h
      obtain ⟨hk,ek⟩ := mem_filter.mp h'
      have hi' := div_window (a i) hpg
      have hk' := div_window (a k) hpg
      rw [ei] at hi'
      rw [ek] at hk'
      have := he k hk
      have := hi k hk
      omega
  have hbound : S.card ≤ E.card + H + l := split_count fun _ hi => (mem_roots.mp hi).1
  change 2*T*(H+l) ≤ m at hl
  change T*S.card ≤ m
  linarith only [Nat.mul_le_mul_left T hbound,hh,hl]

end
end PerturbedSquares

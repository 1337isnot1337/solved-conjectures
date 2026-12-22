import Conjectures.Erdos866Difference

/-!
A set of even halves of a witness-free set is sparse uniformly in short
intervals. Four intersections suffice. The resulting bound is used for
asymptotics only, without trying to optimize the starting point.
-/
namespace E866
open Finset

def threshold := E866.next (E866.next (E866.next (E866.next 4)))

theorem threshold_large : 10 ≤ threshold := by decide

variable {A S : Finset ℕ} {n : ℕ}

private theorem cube (hS : S ⊆ halves n A) {a b c d x : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0 ∧ b ≠ a) (hc : c ≠ 0 ∧ c ≠ a ∧ c ≠ b)
    (hd : d ≠ 0 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c)
    (hx : x ∈ pull (pull (pull (pull S a) b) c) d) : Witness A := by
  simp only [mem_pull] at hx
  have hp := (mem_half.mp (hS hx.1.1.1.1)).1
  have mk (t u v : ℕ) (ht : t ∈ S) (he : u+v = 2*t) : u+v ∈ A := by
    rw [he]
    exact (mem_half.mp (hS ht)).2.2
  refine make (x:=x) (y:=x+2*a) (z:=x+2*b) (u:=x+2*c) (v:=x+2*d)
    hp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (mk _ _ _ hx.1.1.1.2 (by omega)) (mk _ _ _ hx.1.1.2.1 (by omega))
    (mk _ _ _ hx.1.2.1.1 (by omega)) (mk _ _ _ hx.2.1.1.1 (by omega))
    (mk _ _ _ hx.1.1.2.2 (by omega)) (mk _ _ _ hx.1.2.1.2 (by omega))
    (mk _ _ _ hx.2.1.1.2 (by omega)) (mk _ _ _ hx.1.2.2.1 (by omega))
    (mk _ _ _ hx.2.1.2.1 (by omega)) (mk _ _ _ hx.2.2.1.1 (by omega))

theorem sparse (h : ¬ Witness A) (hS : S ⊆ halves n A)
    (ht : threshold ≤ (halves n A).card)
    (hw : ∀ x ∈ S, ∀ y ∈ S, y < x+10*(halves n A).card) :
    4*S.card < (halves n A).card := by
  by_contra! hden
  let t := (halves n A).card
  have ht0 : 0 < t := (by decide : 0 < threshold).trans_le ht
  let step {C : ℕ} {R : Finset ℕ} (hh : E866.next C ≤ threshold) (hr : R ⊆ S)
      (hl : t ≤ C*R.card) (bad : Finset ℕ) (hb : bad.card ≤ 4) :=
    shift ht0 (hh.trans ht) (fun x hx y hy => hw x (hr hx) y (hr hy))
      (card_le_card (hr.trans hS)) hl bad hb
  obtain ⟨a,ha,h1⟩ := step (by decide) (Subset.refl _) hden {0} (by simp)
  have ha' : a ≠ 0 := by simpa using ha
  have haS : pull S a ⊆ S := filter_subset _ _
  obtain ⟨b,hb,h2⟩ := step (by decide) haS h1 {0,a} (card_le_two.trans (by decide))
  have hb' : b ≠ 0 ∧ b ≠ a := by simpa using hb
  have hbS : pull (pull S a) b ⊆ S := (filter_subset _ _).trans haS
  have h3 : ({0,a,b} : Finset ℕ).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  obtain ⟨c,hc,h4⟩ := step (by decide) hbS h2 {0,a,b} (h3.trans (by decide))
  have hc' : c ≠ 0 ∧ c ≠ a ∧ c ≠ b := by simpa only [mem_insert, mem_singleton,not_or] using hc
  have hcS : pull (pull (pull S a) b) c ⊆ S := (filter_subset _ _).trans hbS
  have h4' : ({0,a,b,c} : Finset ℕ).card ≤ 4 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)) 1)
  obtain ⟨d,hd,h5⟩ := step le_rfl hcS h4 {0,a,b,c} h4'
  have hd' : d ≠ 0 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    simpa only [mem_insert, mem_singleton, not_or] using hd
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (ht0.trans_le h5))
  exact h (cube hS ha' hb' hc' hd' hx)

end E866

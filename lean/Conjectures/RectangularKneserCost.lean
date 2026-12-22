import Conjectures.RectangularKneserCells

/-! A uniform bound for the cost in every anchored rectangle. -/

namespace RectangularKneser
open Finset
noncomputable section
open Classical

def box (u v : ℕ) := Icc 1 u ×ˢ Icc 1 v

def points (E : Set Point) (u v : ℕ) := (box u v).filter (· ∈ E)

@[simp] theorem box_card (u v : ℕ) : (box u v).card = u*v := by
  simp [box, Nat.card_Icc]

theorem mem_points {E : Set Point} {u v : ℕ} {p : Point} :
    p ∈ points E u v ↔ (1 ≤ p.1 ∧ p.1 ≤ u) ∧ (1 ≤ p.2 ∧ p.2 ≤ v) ∧ p ∈ E := by
  simp [points,box,and_assoc]

def Bad (u : ℕ) (p : Point) : Prop := Vacant p.1 p.2 ∧ u ≤ p.1 + step p.1

theorem bad_at {u v : ℕ} {p : Point} (hp : p ∈ range u ×ˢ range v) (h : Bad u p) :
    ∃ n i, Cell n i p.1 p.2 ∧ 256 * scale n ≤ u ∧ u ≤ 520 * scale n ∧
      512 * scale n ≤ v ∧ u ≤ p.1 + 8 * scale n := by
  simp only [mem_product,mem_range] at hp
  obtain ⟨⟨n,i,c⟩,l⟩ := h
  rw [cell_step c] at l
  have := bounds c
  exact ⟨n,i,c,by omega,by omega,by omega,l⟩

theorem ordinate {n i x y : ℕ} (c : Cell n i x y) :
    y / (16 * scale n) = 63-i := by
  have hi := c.1
  have eq : (63-i)*(16*scale n) + 16 * (i * scale n) = 1008 * scale n := by
    calc
      _ = (63-i+i)*(16*scale n) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : i ≤ 63)]; ring
  apply Nat.div_eq_of_lt_le
  · unfold Cell at c
    omega
  · rw [Nat.add_mul,one_mul]
    unfold Cell at c
    omega

theorem loss (u v : ℕ) :
    1024 * ((range u ×ˢ range v).filter (Bad u)).card ≤ u*v := by
  let B := (range u ×ˢ range v).filter (Bad u)
  by_cases hb : B.Nonempty
  · obtain ⟨p,hp⟩ := hb
    obtain ⟨n,i,_,l,h,hv,_⟩ := bad_at (mem_filter.mp hp).1 (mem_filter.mp hp).2
    have bounded (q : Point) (hq : q ∈ B) :
        q.1 < u ∧ u ≤ q.1 + 8 * scale n ∧ ∃ j, Cell n j q.1 q.2 := by
      obtain ⟨a,b⟩ := mem_filter.mp hq
      obtain ⟨m,j,c,l',h',_,d⟩ := bad_at a b
      have e := same_scale l h l' h'
      subst m
      exact ⟨mem_range.mp (mem_product.mp a).1,d,j,c⟩
    have t : B.card ≤ (range (8 * scale n) ×ˢ range (16 * scale n)).card := by
      refine card_le_card_of_injOn (fun q => (u-1-q.1,q.2 % (16 * scale n))) ?_ ?_
      · intro q hq
        obtain ⟨ha,hb,_⟩ := bounded q hq
        exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
          mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos (by decide) (scale_pos n)))⟩
      · intro q hq t ht e
        obtain ⟨a,_,j,c⟩ := bounded q hq
        obtain ⟨b,_,k,d⟩ := bounded t ht
        rw [Prod.mk.injEq] at e
        have hx : q.1 = t.1 := by omega
        rw [← hx] at d
        have eq := same_column c d
        have hc := Nat.mod_add_div q.2 (16 * scale n)
        have hd := Nat.mod_add_div t.2 (16 * scale n)
        rw [ordinate c,eq,e.2] at hc
        rw [ordinate d] at hd
        exact Prod.ext hx (by omega)
    rw [card_product,card_range,card_range] at t
    exact (Nat.mul_le_mul_left 1024 t).trans ((show 1024 * (8 * scale n * (16 * scale n))
        = 256 * scale n * (512 * scale n) by ring).le.trans (Nat.mul_le_mul l hv))
  · rw [show (range u ×ˢ range v).filter (Bad u) = ∅ from not_nonempty_iff_eq_empty.mp hb]
    simp

theorem count_bound (u v : ℕ) : 1023*(u*v) ≤ 2048*(points A u v).card + 1023*v := by
  let w := u / 2
  let B := range w ×ˢ range v
  have move : (B.filter (fun p => ¬ Bad w p)).card ≤ (points A u v).card := by
    refine card_le_card_of_injOn send ?_ send_inj.injOn
    intro p hp
    obtain ⟨hr,h⟩ := mem_filter.mp hp
    simp only [B,mem_product,mem_range,w] at hr
    refine mem_points.mpr ⟨?_,?_,send_mem p⟩
    · unfold send
      split
      next h' =>
        have : p.1 + step p.1 < u / 2 := lt_of_not_ge fun he => h ⟨h',he⟩
        dsimp
        omega
      next => dsimp; omega
    · unfold send
      split <;> dsimp <;> omega
  have h := loss w v
  have c := card_filter_add_card_filter_not (s := B) (Bad w)
  change (B.filter (Bad w)).card + (B.filter (fun p => ¬ Bad w p)).card = B.card at c
  rw [show B.card = w*v by simp [B]] at c
  have hv := Nat.mul_le_mul_right v (show u ≤ 2*w+1 by unfold w; omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hv
  change 1024 * (B.filter (Bad w)).card ≤ _ at h
  omega

end
end RectangularKneser

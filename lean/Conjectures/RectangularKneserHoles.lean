import Conjectures.RectangularKneserCost

/-! Odd columns deep inside an emptied block cannot be sums. -/

namespace RectangularKneser
open Finset
noncomputable section
open Classical

def Interior (n i x y : ℕ) : Prop :=
  i < 32 ∧ 257 * scale n + 8 * (i * scale n) ≤ x ∧
  x < 264 * scale n + 8 * (i * scale n) ∧
  1010 * scale n ≤ y + 16 * (i * scale n) ∧
  y + 16 * (i * scale n) < 1024 * scale n

private theorem small_odd {n i x y m j a b : ℕ} (h : Interior n i x y) (h' : Cell m j a b)
    (ha : a + 8 * scale m ≤ x) (hb : b ≤ y) : m < n := by
  have t := bounds h'
  have v := bounds (show Cell n i x y by unfold Interior at h; unfold Cell; omega)
  rcases lt_trichotomy m n with l|e|l
  · exact l
  · subst m
    unfold Cell at h'
    unfold Interior at h
    by_cases w : i ≤ j
    · have := Nat.mul_le_mul_right (scale n) w
      omega
    · have := block_mono (r := scale n) (Nat.lt_of_not_ge w)
      omega
  · have := separated l
    have := scale_pos n
    omega

private theorem obstruct {n i x y m j a b u v : ℕ} (h : Interior n i x y)
    (h' : Cell m j a b) (he : x = (a + 8 * scale m) + u + 1) (he' : y = b + v + 1) :
    Vacant u v := by
  have e := separated (small_odd h h' (by omega) (by omega))
  have t := bounds h'
  unfold Interior at h
  exact ⟨n,i,by unfold Cell; omega⟩

theorem no_sum {n i x y : ℕ} (h : Interior n i x y) : (2*x+1,y+1) ∉ sums A A := by
  rintro ⟨p,⟨a,b,hb,hp⟩,q,⟨u,v,hv,hq⟩,e⟩
  have hx : p.1 + q.1 = 2*x+1 := congrArg Prod.fst e
  have hy : p.2 + q.2 = y+1 := congrArg Prod.snd e
  rcases hp with ⟨ha,na⟩ | ⟨ha,m,j,z,c,hz⟩ <;>
    rcases hq with ⟨hu,nu⟩ | ⟨hu,k,l,w,d,hw⟩
  · omega
  · exact na (obstruct h d (by omega) (by omega))
  · exact nu (obstruct h c (by omega) (by omega))
  · omega

def hole (n : ℕ) (t : ℕ × ℕ × ℕ) : Point :=
  (2*(257 * scale n + 8 * (t.1 * scale n) + t.2.1)+1,
    (1010 * scale n - 16 * (t.1 * scale n) + t.2.2)+1)

def indices (n : ℕ) := range 32 ×ˢ range (7 * scale n) ×ˢ range (14 * scale n)

theorem valid {n : ℕ} {t : ℕ × ℕ × ℕ} (h : t ∈ indices n) :
    Interior n t.1 (257 * scale n + 8 * (t.1 * scale n) + t.2.1)
      (1010 * scale n - 16 * (t.1 * scale n) + t.2.2) := by
  simp only [indices,mem_product,mem_range] at h
  have hm := Nat.mul_le_mul_right (scale n) (show t.1 ≤ 31 by omega)
  unfold Interior
  omega

theorem hole_disjoint {n : ℕ} {t : ℕ × ℕ × ℕ} (h : t ∈ indices n) :
    hole n t ∈ (box (1024 * scale n) (1024 * scale n)).filter (· ∉ sums A A) := by
  refine mem_filter.mpr ⟨?_,no_sum (valid h)⟩
  have c := valid h
  have hm := Nat.mul_le_mul_right (scale n) (show t.1 ≤ 31 from Nat.le_of_lt_succ c.1)
  unfold Interior at c
  simp only [box,hole,mem_product,mem_Icc]
  omega

theorem hole_inj (n : ℕ) : Set.InjOn (hole n) (indices n : Set (ℕ × ℕ × ℕ)) := by
  intro p hp q hq he
  have a := valid hp
  have b := valid hq
  unfold Interior at a b
  unfold hole at he
  rw [Prod.mk.injEq] at he
  have e : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h|h|h
    · have := block_mono (r := scale n) h
      omega
    · exact h
    · have := block_mono (r := scale n) h
      omega
  rw [e] at he
  exact Prod.ext e (Prod.ext (by omega) (by omega))

theorem missing (n : ℕ) :
    let u := 1024 * scale n
    65536 * (points (sums A A) u u).card ≤ 65340 * (u*u) := by
  intro u
  let E := sums A A
  have h : (indices n).card ≤ ((box u u).filter (· ∉ E)).card :=
    card_le_card_of_injOn (hole n) (fun _ he => hole_disjoint he) (hole_inj n)
  simp only [indices,card_product,card_range] at h
  have h' := card_filter_add_card_filter_not (s := box u u) (· ∈ E)
  change (points E u u).card + ((box u u).filter (· ∉ E)).card = (box u u).card at h'
  rw [box_card] at h'
  change 65536 * (points E u u).card ≤ _
  have eq : 65536 * (32 * (7 * scale n * (14 * scale n))) = 196*(u*u) := by
    unfold u
    ring
  omega

end
end RectangularKneser

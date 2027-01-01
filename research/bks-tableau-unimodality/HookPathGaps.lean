import HookGrid

/-!
# Gap density and nonintersecting paths

A gap at p forces at least half of every shorter initial interval
to be gaps. Count gaps on paths along the top and right of successively
smaller rectangles.
-/

namespace HookAudit.Gaps
open Finset

variable {G : Finset ℕ} {p u r s h : ℕ}

theorem gap_density (sem : Closed G) (mem : p ∈ G) (le : u ≤ p) :
    2 * (Icc 1 u \ G).card ≤ u := by
  have ex : ∃ v, u ≤ v ∧ v ∈ G := ⟨p,le,mem⟩
  let v := Nat.find ex
  have hv : u ≤ v ∧ v ∈ G := Nat.find_spec ex
  let S := Icc 1 u \ G
  have sub : S.image (fun i => v-i) ⊆ Icc 1 u ∩ G := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hi,no⟩ := mem_sdiff.mp hi
    obtain ⟨il,iu⟩ := mem_Icc.mp hi
    have gap : v-i ∈ G := by
      by_contra h
      have t := sem.add _ no _ h
      rw [Nat.add_sub_of_le (iu.trans hv.1)] at t
      exact t hv.2
    have lo : 1 ≤ v-i := Nat.pos_of_ne_zero (fun e => sem.zero (e ▸ gap))
    have high : v-i ≤ u := by
      by_contra! lt
      exact Nat.find_min ex (show v-i < v by omega) ⟨lt.le,gap⟩
    exact mem_inter.mpr ⟨mem_Icc.mpr ⟨lo,high⟩,gap⟩
  have inj : Set.InjOn (fun i => v-i) ↑S := by
    intro i hi j hj eq
    have a := (mem_Icc.mp (mem_sdiff.mp hi).1).2
    have b := (mem_Icc.mp (mem_sdiff.mp hj).1).2
    dsimp at eq
    omega
  have t := card_le_card sub
  rw [card_image_of_injOn inj] at t
  have count := card_sdiff_add_card_inter (Icc 1 u) G
  rw [Nat.card_Icc] at count
  unfold S at t
  omega

theorem gap_cap (sem : Closed G) (mem : p ∈ G) (M : ℕ) :
    2 * (Icc 1 M \ G).card ≤ M ∨ 2 * (Icc 1 M \ G).card + p ≤ 2*M := by
  rcases le_total M p with h|h
  · exact Or.inl (gap_density sem mem h)
  have low := gap_density sem mem (le_refl _)
  have t := card_sdiff_add_card_inter (Icc 1 p) G
  have z := card_sdiff_add_card_inter (Icc 1 M) G
  have e : (Icc 1 p ∩ G).card ≤ (Icc 1 M ∩ G).card := by
    exact card_le_card (inter_subset_inter (Icc_subset_Icc le_rfl h) (Subset.refl _))
  rw [Nat.card_Icc] at t z
  omega

def rim (r s h : ℕ) : Finset (ℕ × ℕ) :=
  ({h+1} ×ˢ Icc 1 (s-h)) ∪ (Icc (h+2) r ×ˢ {s-h})

theorem on_rim {x : ℕ × ℕ} (hr : h < r) (hs : h < s) :
    x ∈ rim r s h ↔
      h+1 ≤ x.1 ∧ x.1 ≤ r ∧ 1 ≤ x.2 ∧ x.2 ≤ s-h ∧
      (x.1 = h+1 ∨ x.2 = s-h) := by
  simp only [rim,mem_union,mem_product,mem_singleton,mem_Icc]
  omega

theorem rim_length (hr : h < r) (hs : h < s) :
    (rim r s h).card + 1 + 2*h = r+s := by
  have dis : Disjoint (({h+1} : Finset ℕ) ×ˢ Icc 1 (s-h))
      (Icc (h+2) r ×ˢ ({s-h} : Finset ℕ)) := by
    refine disjoint_left.mpr ?_
    intro x a b
    simp only [mem_product,mem_singleton,mem_Icc] at a b
    omega
  rw [rim,card_union_of_disjoint dis]
  simp only [card_product,card_singleton,Nat.card_Icc,one_mul,mul_one]
  omega

def box (r s : ℕ) := Icc 1 r ×ˢ Icc 1 s

theorem rim_sub (hr : h < r) (hs : h < s) : rim r s h ⊆ box r s := by
  intro x m
  have := (on_rim hr hs).mp m
  simp only [box,mem_product,mem_Icc]
  omega

theorem rim_disjoint {j : ℕ} (lt : h < j) (lo : j < s) (lr : j < r) :
    Disjoint (rim r s h) (rim r s j) := by
  refine disjoint_left.mpr ?_
  intro x a b
  have ea := (on_rim (lt.trans lr) (lt.trans lo)).mp a
  have eb := (on_rim lr lo).mp b
  omega

end HookAudit.Gaps

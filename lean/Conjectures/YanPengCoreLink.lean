import Conjectures.YanPengCoreLocal
import Conjectures.YanPengBalanceCount

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q : ℕ} {G H : Graph V} {U e : Finset V}
  {x y z : V} {F : Graph (Fin t)} {φ : Fin t → V}

variable {W : Finset V} {c : V → Fin q}

theorem erase_star_on (h : On G (insert x W)) (he : e ∈ star G x) :
    e.erase x ⊆ W := by
  intro y hy
  obtain ⟨ne,h'⟩ := mem_erase.mp hy
  exact (mem_insert.mp (h e (mem_star.mp he).1 h')).resolve_left ne

theorem erase_star_inj (x : V) (G : Graph V) : Set.InjOn (fun e : Finset V => e.erase x) ↑(star G x) := by
  intro e he f hf h
  change e.erase x = f.erase x at h
  rw [← insert_erase (mem_star.mp he).2,← insert_erase (mem_star.mp hf).2,h]

theorem star_pair_le (u : IsUniform r G) (onW : On G (insert x W)) (ne : y ≠ x) :
    (pairStar G x y).card ≤ W.card^(r-2) := by
  let D := (star G x).image (fun e : Finset V => e.erase x)
  have ud : IsUniform (r-1) D := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    rw [card_erase_of_mem (mem_star.mp hf).2,u f (mem_star.mp hf).1]
  have od : On D W := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact erase_star_on onW hf
  have le : (pairStar G x y).card ≤ (D.filter ({y} ⊆ ·)).card := by
    refine card_le_card_of_injOn (fun e : Finset V => e.erase x) ?_
      ((erase_star_inj x G).mono (filter_subset _ _))
    intro e he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_image_of_mem _ h,singleton_subset_iff.mpr
      (mem_erase.mpr ⟨ne,h'⟩)⟩
  apply le.trans
  simpa only [card_singleton,Nat.sub_sub] using supersets_card ud od {y}

def hitClass (G : Graph V) (x : V) (c : V → Fin q) (i : Fin q) :=
  (star G x).filter fun e => i ∈ (e.erase x).image c

theorem hitClass_bound (u : IsUniform r G) (onW : On G (insert x W)) (hx : x ∉ W)
    (c : V → Fin q) (i : Fin q) :
    (hitClass G x c i).card ≤
      ((part c W i).filter fun y => Strong r (q+1) (W.card+1) G x y).card * W.card^(r-2)
        + W.card * (space r (q+1) * (W.card+1)^(r-3)) := by
  let A := (part c W i).filter fun y => Strong r (q+1) (W.card+1) G x y
  let B := (part c W i).filter fun y => ¬ Strong r (q+1) (W.card+1) G x y
  have sub : hitClass G x c i ⊆ A.biUnion (pairStar G x) ∪ B.biUnion (pairStar G x) := by
    intro e he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    obtain ⟨y,hy,eq⟩ := mem_image.mp h'
    have hp : y ∈ part c W i := mem_filter.mpr ⟨erase_star_on onW h hy,eq⟩
    have hm : e ∈ pairStar G x y := mem_filter.mpr ⟨h,(mem_erase.mp hy).2⟩
    by_cases d : Strong r (q+1) (W.card+1) G x y
    · exact mem_union_left _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hp,d⟩,hm⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hp,d⟩,hm⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => W.card^(r-2)) ?_).trans ?_)
    · intro y hy
      have mem := (mem_filter.mp (mem_filter.mp hy).1).1
      exact star_pair_le u onW (by rintro rfl; contradiction)
    rw [sum_const,smul_eq_mul]
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => space r (q+1)*(W.card+1)^(r-3))
    (fun y hy => by have h := (mem_filter.mp hy).2; exact le_of_not_gt h)).trans ?_)
  rw [sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro y hy
  exact (mem_filter.mp (mem_filter.mp hy).1).1

end
end YanPengSparsePerfection.Turan

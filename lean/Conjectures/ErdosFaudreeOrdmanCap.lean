import Conjectures.ErdosFaudreeOrdmanPaths
import Mathlib.Data.Finset.Max

/-! Capping the positive scores. Move mass across missing pairs until
the remaining support is a clique. On a clique it suffices to single
out the two largest masses and to use the sum of the remaining ones. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] {W : I → I → ℝ} {x : I → ℝ} {S : Finset I}

theorem transpose (hs : ∀ i j, W i j = W j i) (x y : I → ℝ) :
    bilinear x W y = bilinear y W x := by
  simp only [bilinear,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [hs i j]
  ring

def merge (x : I → ℝ) (a b i : I) :=
  x i + (if i = a then x b else 0) - (if i = b then x b else 0)

private theorem left_merge (a b : I) (x y : I → ℝ) (W : I → I → ℝ) :
    bilinear (merge x a b) W y = bilinear x W y + x b * (mass W y a - mass W y b) := by
  have he (i : I) : ∑ j, y j * W i j = mass W y i :=
    sum_congr rfl fun j _ => mul_comm _ _
  simp only [bilinear,merge,he,sub_mul,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib]
  simp
  ring

private theorem mass_merge (a b i : I) (x : I → ℝ) (W : I → I → ℝ) :
    mass W (merge x a b) i = mass W x i + W i a * x b - W i b * x b := by
  simp [mass,merge,mul_sub,mul_add,mul_ite,sum_add_distrib,sum_sub_distrib]

theorem improve (hs : ∀ i j, W i j = W j i) (diag : ∀ i, W i i = 0)
    (hx : ∀ i, 0 ≤ x i) (a b : I) (hab : W a b = 0) (hbest : mass W x b ≤ mass W x a) :
    bilinear x W x ≤ bilinear (merge x a b) W (merge x a b) := by
  rw [left_merge,transpose hs x (merge x a b),left_merge,
    mass_merge,mass_merge,diag,diag,hab,hs b a,hab]
  linarith [mul_nonneg (hx b) (sub_nonneg.mpr hbest)]

private theorem supported (supp : ∀ i ∉ S, x i = 0) (W : I → I → ℝ) :
    bilinear x W x = ∑ i ∈ S, ∑ j ∈ S, x i * (x j * W i j) := by
  simp only [bilinear,mul_sum]
  symm
  calc
    _ = ∑ i ∈ S, ∑ j, x i * (x j * W i j) := by
      refine sum_congr rfl fun i _ => ?_
      exact sum_subset (subset_univ S) fun j _ hj => by simp [supp j hj]
    _ = _ := sum_subset (subset_univ S) fun i _ hi => by simp [supp i hi]

private theorem clique_pair (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1)
    (supp : ∀ i ∉ S, x i = 0) (hw : ∀ i j, 0 ≤ W i j) (hw' : ∀ i j, W i j ≤ 1)
    (diag : ∀ i, W i i = 0) (cap : ∑ i ∈ S, ∑ j ∈ S, W i j ≤ 4)
    (a : I) (ha : a ∈ S) (top : ∀ i ∈ S, x i ≤ x a)
    (b : I) (hb : b ∈ S.erase a) (next : ∀ i ∈ S.erase a, x i ≤ x b) :
    bilinear x W x ≤ 1/2 := by
  have hba := (mem_erase.mp hb).1
  have hb' := (mem_erase.mp hb).2
  have bound : x a + x b ≤ 1 := by
    have h := single_le_sum (fun i _ => hx i) (show b ∈ univ.erase a by simp [hba])
    linarith [add_sum_erase univ x (mem_univ a)]
  let c := min (x b) (1-x a-x b)
  have hc : 0 ≤ c := le_min (hx b) (by linarith)
  have other (i : I) (hi : i ∈ S) (hne : i ≠ a) (hne' : i ≠ b) : x i ≤ c := by
    refine le_min (next i (mem_erase.mpr ⟨hne,hi⟩)) ?_
    have h := single_le_sum (fun j _ => hx j)
      (show i ∈ (univ.erase a).erase b by simp [hne,hne'])
    linarith [add_sum_erase univ x (mem_univ a),
      add_sum_erase (univ.erase a) x (show b ∈ univ.erase a by simp [hba])]
  let t := x a * c
  let d := x a * x b - t
  have ht : 0 ≤ t := mul_nonneg (hx a) hc
  have hd : 0 ≤ d := sub_nonneg.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) (hx a))
  let bonus (i j : I) := if i = a ∧ j = b then d else 0
  have single (i j : I) (hi : i ∈ S) (hj : j ∈ S) (h : i ≠ j)
      (h1 : ¬(i = a ∧ j = b)) (h2 : ¬(j = a ∧ i = b)) : x i * x j ≤ t := by
    by_cases ia : i = a
    · subst i
      exact mul_le_mul_of_nonneg_left (other _ hj h.symm (fun he => h1 ⟨rfl,he⟩)) (hx a)
    by_cases ib : i = b
    · subst i
      exact mul_le_mul (top _ hi) (other _ hj (fun he => h2 ⟨he,rfl⟩) h.symm) (hx j) (hx a)
    rw [mul_comm]
    exact mul_le_mul (top _ hj) (other _ hi ia ib) (hx i) (hx a)
  have cell (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) :
      x i * (x j * W i j) ≤ t * W i j + bonus i j + bonus j i := by
    have bn (l m : I) : 0 ≤ bonus l m := by unfold bonus; split <;> simp [hd]
    rw [← mul_assoc]
    by_cases he : i = j
    · subst j
      simpa [diag] using add_nonneg (bn i i) (bn i i)
    by_cases h1 : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := h1
      have h := mul_le_of_le_one_right hd (hw' i j)
      unfold bonus
      simp only [and_self,ite_true]
      have hh := bn j i
      unfold bonus at hh
      unfold d at *
      linarith
    by_cases h2 : j = a ∧ i = b
    · obtain ⟨rfl,rfl⟩ := h2
      have h := mul_le_of_le_one_right hd (hw' i j)
      unfold bonus
      simp only [and_self,ite_true]
      have hh := bn i j
      unfold bonus at hh
      unfold d at *
      linarith
    exact (mul_le_mul_of_nonneg_right (single i j hi hj he h1 h2) (hw i j)).trans
      (by linarith [bn i j,bn j i])
  have ht' : (∑ i ∈ S, ∑ j ∈ S, bonus i j) = d := by
    simp [bonus,ite_and,ha,hb',sum_ite_irrel]
  have ht'' : (∑ i ∈ S, ∑ j ∈ S, bonus j i) = d := sum_comm.trans ht'
  rw [supported supp]
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => cell i hi j hj).trans ?_
  simp only [sum_add_distrib,← mul_sum,ht',ht'']
  have hc' : c ≤ 1 - x a - x b := min_le_right _ _
  have hcap := mul_le_mul_of_nonneg_left cap ht
  unfold d t at *
  nlinarith [mul_le_mul_of_nonneg_left hc' (hx a),sq_nonneg (2*x a-1)]

private theorem concentrate (hw : ∀ i j, 0 ≤ W i j) (hw' : ∀ i j, W i j ≤ 1)
    (hs : ∀ i j, W i j = W j i) (diag : ∀ i, W i i = 0)
    (cap : ∀ S : Finset I, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < W i j) →
      ∑ i ∈ S, ∑ j ∈ S, W i j ≤ 4)
    (S : Finset I) (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1)
    (supp : ∀ i ∉ S, x i = 0) : bilinear x W x ≤ 1/2 := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases clique : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < W i j
    · by_cases pair : ∃ i ∈ S, ∃ j ∈ S, i ≠ j
      · obtain ⟨i,hi,j,hj,hij⟩ := pair
        obtain ⟨a,ha,top⟩ := S.exists_max_image x ⟨i,hi⟩
        have hn : (S.erase a).Nonempty := by
          by_cases ia : i = a
          · subst i
            exact ⟨j,mem_erase.mpr ⟨hij.symm,hj⟩⟩
          · exact ⟨i,mem_erase.mpr ⟨ia,hi⟩⟩
        obtain ⟨b,hb,next⟩ := (S.erase a).exists_max_image x hn
        exact clique_pair hx sx supp hw hw' diag (cap S clique) a ha top b hb next
      · rw [supported supp]
        have hz : ∀ i ∈ S, ∀ j ∈ S, W i j = 0 := by
          intro i hi j hj
          have : i = j := Classical.byContradiction fun h => pair ⟨i,hi,j,hj,h⟩
          rw [this,diag]
        rw [sum_eq_zero (fun i hi => sum_eq_zero (fun j hj => by simp [hz i hi j hj]))]
        norm_num
    push Not at clique
    obtain ⟨i,hi,j,hj,hij,hzero⟩ := clique
    have moveTo (a b : I) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) (hz : W a b = 0)
        (hbest : mass W x b ≤ mass W x a) : bilinear x W x ≤ 1/2 := by
      refine (improve hs diag hx a b hz hbest).trans ?_
      apply ih (S.erase b) (erase_ssubset hb) (merge x a b)
      · intro k
        by_cases hkb : k = b
        · simp [merge,hkb,hne.symm]
        · simp [merge,hkb]
          split <;> linarith [hx k,hx b]
      · simp [merge,sum_sub_distrib,sum_add_distrib,sx]
      · intro k hk
        by_cases hkb : k = b
        · simp [merge,hkb,hne.symm]
        have hk' : k ∉ S := fun h => hk (mem_erase.mpr ⟨hkb,h⟩)
        have hka : k ≠ a := fun eq => hk' (eq.symm ▸ ha)
        simp [merge,hkb,hka,supp k hk']
    have hz := le_antisymm hzero (hw i j)
    rcases le_total (mass W x j) (mass W x i) with h|h
    · exact moveTo i j hi hj hij hz h
    · exact moveTo j i hj hi hij.symm ((hs j i).trans hz) h

theorem capped (hw : ∀ i j, 0 ≤ W i j) (hw' : ∀ i j, W i j ≤ 1)
    (hs : ∀ i j, W i j = W j i) (diag : ∀ i, W i i = 0)
    (cap : ∀ S : Finset I, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < W i j) →
      ∑ i ∈ S, ∑ j ∈ S, W i j ≤ 4)
    (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    bilinear x W x ≤ 1/2 :=
  concentrate hw hw' hs diag cap univ x hx sx (by simp)

end
end ErdosFaudreeOrdmanRectangle

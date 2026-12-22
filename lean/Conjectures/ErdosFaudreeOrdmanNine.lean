import Conjectures.ErdosFaudreeOrdmanOverlap
import Conjectures.ErdosFaudreeOrdmanQuadratic

/-! A limiting feasible dual on q covering cliques has score at most
1/8 + q/270. This excludes nine or more labels at the threshold 1/56. -/

namespace ErdosFaudreeOrdmanRectangle.Dual
open Finset
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype I] {S : C → Finset I} {Y : I → I → ℝ}
    {x : I → ℝ}

omit [Fintype I] in
private theorem bounded (h : Dual S Y) (i j : I) : excess Y i j ≤ 1 :=
  max_le zero_le_one (by linarith [h.entry i j])

omit [Fintype I] in
theorem endpoint (h : Dual S Y) (c : C) (l : I) :
    Endpoint (negative Y) (block (excess Y) (S c)) (arm (excess Y) (S c) l) := by
  have pos (i : I) (hi : 0 < arm (excess Y) (S c) l i) :
      i ∈ S c ∧ 0 < excess Y i l := by
    by_cases hs : i ∈ S c
    · exact ⟨hs,by simpa [arm,hs] using hi⟩
    · simp [arm,hs] at hi
  refine ⟨fun i => ?_,fun i => ?_,?_,?_⟩
  · unfold arm
    split
    · exact le_max_left _ _
    · exact le_rfl
  · unfold arm
    split
    · exact h.bounded i l
    · exact zero_le_one
  · intro i j hi hj
    obtain ⟨si,pi⟩ := pos i hi
    obtain ⟨sj,pj⟩ := pos j hj
    simp only [arm,ite_eq_left si,ite_eq_left sj]
    exact (h.constraints c).three l i si j sj pi pj
  intro i j hi hj
  obtain ⟨si,pi⟩ := pos i hi
  obtain ⟨sj,pj⟩ := pos j hj
  have hn := (h.constraints c).three l i si j sj pi pj
  have hneg : 0 < negative Y i j := lt_of_lt_of_le (by positivity) hn
  have hy : Y i j < 0 := by simpa [negative] using hneg
  simp [block,excess,max_eq_left (by linarith : 2*Y i j - 1 ≤ 0)]

theorem energy_bound (h : Dual S Y) (c : C) (hx : ∀ i, 0 ≤ x i)
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (supp : ∀ i ∉ S c, d i = 0) :
    let b := weight x (mass (negative Y) x) d
    bilinear b (block (excess Y) (S c)) b ≤ ∑ i, b i * d i := by
  let n := mass (negative Y) x
  let b := weight x n d
  have hn (i j : I) : 0 ≤ negative Y i j := le_max_left _ _
  have nn (i : I) : 0 ≤ n i := sum_nonneg fun j _ => mul_nonneg (hn i j) (hx j)
  have hb (i : I) : 0 ≤ b i := mul_nonneg (hx i) (div_nonneg (hd i) (nn i))
  have nonpos : bilinear b Y b ≤ 0 := h.nonpositive (c:=c) hb (by
    intro i hi
    by_contra he
    simp [b,weight,supp i he] at hi)
  have cell (i j : I) : block (excess Y) (S c) i j ≤ Y i j + negative Y i j := by
    have hn' : -Y i j ≤ negative Y i j := le_max_right _ _
    unfold block excess
    split
    · exact max_le (by linarith) (by linarith [hn i j,h.entry i j])
    · linarith
  calc
    bilinear b (block (excess Y) (S c)) b ≤ bilinear b Y b + bilinear b (negative Y) b := by
      simp only [bilinear,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [← mul_add,← mul_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cell i j) (hb j)) (hb i)
    _ ≤ bilinear b (negative Y) b := by linarith
    _ ≤ ∑ i, x i * n i * (d i / n i)^2 :=
      energy hx hn (fun i j => by simp only [negative,h.sym i j]) (fun i => d i / n i)
    _ = ∑ i, b i * d i := by
      refine sum_congr rfl fun i _ => ?_
      by_cases he : n i = 0
      · simp [he,b,weight]
      unfold b weight
      field_simp

theorem two_fifths (h : Dual S Y) (c : C) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    let b := weight x (mass (negative Y) x) (mass (excess Y) x)
    bilinear b (block (excess Y) (S c)) b ≤ 2/5 := by
  let n := mass (negative Y) x
  let W := excess Y
  let H := block W (S c)
  let e := arm W (S c)
  let u := arms x n W (S c)
  have hw (i j : I) : 0 ≤ H i j := by
    unfold H block
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hw' (i j : I) : H i j ≤ 1 := by
    unfold H block
    split
    · exact h.bounded i j
    · exact zero_le_one
  have four (i a j b : I) (hij : 0 < H i j) (hib : 0 < H i b)
      (haj : 0 < H a j) (hab : 0 < H a b) :
      H i j + H i b + H a j + H a b ≤ 2*(negative Y i a + negative Y j b - 1) := by
    have mem (r s : I) (hr : 0 < H r s) : r ∈ S c ∧ s ∈ S c := by
      by_contra he
      simp [H,block,he] at hr
    obtain ⟨hi,hj⟩ := mem i j hij
    obtain ⟨ha,hb⟩ := mem a b hab
    simp only [H,block,hi,hj,ha,hb,and_self,ite_true] at hij hib haj hab ⊢
    exact (h.constraints c).four i hi a ha j hj b hb hij hib haj hab
  have mix := mixed_cost (W:=H) hx sx u e (fun l m =>
    overlap_paths hx (fun i j => show 0 ≤ negative Y i j from le_max_left _ _)
      (fun i j => by simp only [negative,h.sym i j]) (fun _ => le_rfl)
      (h.endpoint c l) (h.endpoint c m) hw hw' four)
  have supp (i : I) (hi : i ∉ S c) : mixture x e i = 0 := by simp [mixture,e,arm,hi]
  have hd (i : I) : 0 ≤ mixture x e i :=
    sum_nonneg fun l _ => mul_nonneg (hx l) ((h.endpoint c l).lo i)
  have small := h.energy_bound c hx (mixture x e) hd supp
  have eq : weight x n (mixture x e) = mixture x u := by
    funext i
    unfold weight mixture u arms
    simp only [weight,sum_div,mul_sum]
    exact sum_congr rfl fun l _ => by unfold e; ring
  dsimp only at small
  rw [show weight x (mass (negative Y) x) (mixture x e) = mixture x u from eq] at small
  dsimp only
  rw [← restrict_arms]
  change bilinear (mixture x u) H (mixture x u) ≤ 2/5
  change bilinear (mixture x u) H (mixture x u) ≤ _ at small
  linarith

variable [Fintype C]

theorem objective (h : Dual S Y) (hx : ∀ i, 0 < x i) (sx : ∑ i, x i = 1) :
    bilinear x Y x / 2 ≤ 1/8 + (Fintype.card C:ℝ)/270 := by
  have hw (i j : I) : 0 ≤ excess Y i j := le_max_left _ _
  have cover (i j : I) (he : 0 < excess Y i j) : meet S i j := by
    apply h.present
    intro hz
    simp [excess,hz] at he
  have nn (i : I) : 0 ≤ mass (negative Y) x i :=
    sum_nonneg fun j _ => mul_nonneg (show 0 ≤ negative Y i j from le_max_left _ _) (hx j).le
  have hu (i : I) : 0 ≤ weight x (mass (negative Y) x) (mass (excess Y) x) i :=
    mul_nonneg (hx i).le (div_nonneg
      (sum_nonneg fun j _ => mul_nonneg (hw i j) (hx j).le) (nn i))
  have hp := from_blocks S cover hw hu (b:=2/5) (fun c => h.two_fifths c (fun i => (hx i).le) sx)
  have hs := score_bound (fun i => (hx i).le) nn hw
    (fun i j => by simp only [excess,h.sym i j]) (h.support hx) (h.cap (fun i => (hx i).le) sx)
  linarith

theorem nine_labels (h : Dual S Y) (hq : 9 ≤ Fintype.card C) (hx : ∀ i, 0 < x i)
    (sx : ∑ i, x i = 1) : bilinear x Y x / 2 < (Fintype.card C:ℝ)/56 := by
  have hq' : (9:ℝ) ≤ Fintype.card C := by exact_mod_cast hq
  linarith [h.objective hx sx]

end
end ErdosFaudreeOrdmanRectangle.Dual

import Conjectures.CliqueFreePackingBadTriangles

/-!
# Dyadic levels for good triangles

Each good triangle survives at the dyadic level of its median
price. Rescaling a high vertex pays for its entire price. We
keep ordered triangles and so avoid choosing representatives
of the six possible orderings.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {I B : Type} {H : SimpleGraph I} {w x y : I → ℝ} {part : I → B}
    {A g Λ b : ℝ} {i j k : I}

def dyadic (t : ℤ) : ℝ := 2^t

theorem dyadic_pos (t : ℤ) : 0 < dyadic t := by unfold dyadic; positivity

def band (a : ℝ) : ℤ :=
  if ha : 0 < a then (exists_mem_Ico_zpow ha (show (1:ℝ) < 2 by norm_num)).choose else 0

theorem band_spec {a : ℝ} (ha : 0 < a) : dyadic (band a) ≤ a ∧ a < 2*dyadic (band a) := by
  have h := (exists_mem_Ico_zpow ha (show (1:ℝ) < 2 by norm_num)).choose_spec
  rw [Set.mem_Ico,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm _ (2:ℝ)] at h
  rw [band,dite_eq_left ha]
  exact h

def agree (b : ℝ) (x : I → ℝ) (i j : I) :=
  (b ≤ x i ∨ b ≤ x j) ∧ (x i < 2*b ∨ x j < 2*b)

theorem agree.symm (h : agree b x i j) : agree b x j i := ⟨h.1.symm,h.2.symm⟩

def level (H : SimpleGraph I) (w x y : I → ℝ) (b : ℝ) : SimpleGraph I where
  Adj i j := H.Adj i j ∧ Good w x y i ∧ Good w x y j ∧ agree b x i j
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2.1,e.2.1,e.2.2.2.symm⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

theorem level_le (H : SimpleGraph I) (w x y : I → ℝ) (b : ℝ) :
    level H w x y b ≤ H := fun _ _ e => e.1

def rescale (w x : I → ℝ) (b : ℝ) (i : I) :=
  if 2*b ≤ x i then x i*w i / b else w i

theorem rescale_ge (hb : 0 < b) (hw : 0 < w i) (x : I → ℝ) : w i ≤ rescale w x b i := by
  unfold rescale
  split
  next e =>
    rw [le_div_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_right e hw.le,mul_pos hb hw]
  exact le_rfl

theorem rescale_price (hb : 0 < b) (hw : 0 < w i) (x : I → ℝ) :
    x i*w i ≤ 2*b*rescale w x b i := by
  unfold rescale
  split
  next e =>
    rw [mul_assoc (2:ℝ),mul_div_cancel₀ _ hb.ne']
    linarith [mul_le_mul_of_nonneg_right e hw.le,mul_pos hb hw]
  next e => exact mul_le_mul_of_nonneg_right (le_of_not_ge e) hw.le

theorem Good.price (good : Good w x y i) (hy : 0 ≤ y i) (hw : 0 < w i) : 0 < x i :=
  pos_of_mul_pos_left (hy.trans_lt good) hw.le

variable [Fintype I]

def levels (w x y : I → ℝ) := (univ.filter (Good w x y)).image (fun i => band (x i))

theorem Good.middle (good : Good w x y i) (hy : 0 ≤ y i) (hw : 0 < w i) :
    ∃ t ∈ levels w x y, dyadic t ≤ x i ∧ x i < 2*dyadic t :=
  ⟨band (x i),mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,good⟩),band_spec (good.price hy hw)⟩

theorem level_exists (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 ≤ y i)
    (hi : Good w x y i) (hj : Good w x y j) (hk : Good w x y k) :
    ∃ t ∈ levels w x y, agree (dyadic t) x i j ∧ agree (dyadic t) x i k ∧
      agree (dyadic t) x j k := by
  rcases le_total (x i) (x j) with e|e
  · rcases le_total (x k) (x i) with d|d
    · obtain ⟨t,ht,a,c⟩ := hi.middle (hy i) (hw i)
      exact ⟨t,ht,⟨.inl a,.inl c⟩,⟨.inl a,.inl c⟩,⟨.inl (a.trans e),.inr (d.trans_lt c)⟩⟩
    rcases le_total (x j) (x k) with f|f
    · obtain ⟨t,ht,a,c⟩ := hj.middle (hy j) (hw j)
      exact ⟨t,ht,⟨.inr a,.inr c⟩,⟨.inr (a.trans f),.inl (e.trans_lt c)⟩,⟨.inl a,.inl c⟩⟩
    obtain ⟨t,ht,a,c⟩ := hk.middle (hy k) (hw k)
    exact ⟨t,ht,⟨.inr (a.trans f),.inl (d.trans_lt c)⟩,⟨.inr a,.inr c⟩,⟨.inr a,.inr c⟩⟩
  rcases le_total (x k) (x j) with d|d
  · obtain ⟨t,ht,a,c⟩ := hj.middle (hy j) (hw j)
    exact ⟨t,ht,⟨.inr a,.inr c⟩,⟨.inl (a.trans e),.inr (d.trans_lt c)⟩,⟨.inl a,.inl c⟩⟩
  rcases le_total (x i) (x k) with f|f
  · obtain ⟨t,ht,a,c⟩ := hi.middle (hy i) (hw i)
    exact ⟨t,ht,⟨.inl a,.inl c⟩,⟨.inl a,.inl c⟩,⟨.inr (a.trans f),.inl (e.trans_lt c)⟩⟩
  obtain ⟨t,ht,a,c⟩ := hk.middle (hy k) (hw k)
  exact ⟨t,ht,⟨.inl (a.trans f),.inr (d.trans_lt c)⟩,⟨.inr a,.inr c⟩,⟨.inr a,.inr c⟩⟩

def weightedTerm (H : SimpleGraph I) (w x y : I → ℝ) (t : ℤ) (i j k : I) :=
  dyadic t * term (level H w x y (dyadic t)) (rescale w x (dyadic t)) i j k

def levelMass (H : SimpleGraph I) (w x y : I → ℝ) :=
  ∑ t ∈ levels w x y, ∑ i, ∑ j, ∑ k, weightedTerm H w x y t i j k

def edgeMass (H : SimpleGraph I) (w x : I → ℝ) :=
  ∑ i, x i*w i*load (neighbors H) w i

omit [Fintype I] in
theorem weightedTerm_nonneg (H : SimpleGraph I) (x y : I → ℝ) (hw : ∀ i, 0 < w i)
    (t : ℤ) (i j k : I) : 0 ≤ weightedTerm H w x y t i j k :=
  mul_nonneg (dyadic_pos t).le (term_nonneg
    (fun i => (hw i).trans_le (rescale_ge (dyadic_pos t) (hw i) x)) _ _ _ _)

theorem kept_le (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 ≤ y i) (H : SimpleGraph I)
    (x : I → ℝ) (i j k : I) :
    kept H w x y i j k ≤ 2*∑ t ∈ levels w x y, weightedTerm H w x y t i j k := by
  have nonneg (t : ℤ) (_ : t ∈ levels w x y) := weightedTerm_nonneg H x y hw t i j k
  have nn := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (sum_nonneg nonneg)
  unfold kept
  split
  next good =>
    obtain ⟨hi,hj,hk⟩ := good
    by_cases tri : Tri H i j k
    · obtain ⟨t,ht,a,b,c⟩ := level_exists hw hy hi hj hk
      have ltri : Tri (level H w x y (dyadic t)) i j k :=
        ⟨⟨tri.1,hi,hj,a⟩,⟨tri.2.1,hi,hk,b⟩,⟨tri.2.2,hj,hk,c⟩⟩
      have hb := dyadic_pos t
      have qi := (hw i).trans_le (rescale_ge hb (hw i) x)
      have qj := (hw j).trans_le (rescale_ge hb (hw j) x)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum nonneg ht) (by norm_num))
      rw [term,ite_eq_left tri,weightedTerm,term,ite_eq_left ltri]
      simp only [← mul_assoc]
      exact mul_le_mul (mul_le_mul (rescale_price hb (hw i) x) (rescale_ge hb (hw j) x)
        (hw j).le (by positivity)) (rescale_ge hb (hw k) x) (hw k).le (by positivity)
    rw [term,ite_eq_right tri,mul_zero]
    exact nn
  exact nn

theorem level_sum (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 ≤ y i) (H : SimpleGraph I)
    (x : I → ℝ) : ∑ i, ∑ j, ∑ k, kept H w x y i j k ≤ 2*levelMass H w x y := by
  refine le_trans (sum_le_sum (fun i _ => sum_le_sum
    (fun j _ => sum_le_sum (fun k _ => kept_le hw hy H x i j k)))) ?_
  simp only [← mul_sum,levelMass]
  refine le_of_eq (congrArg (2 * ·) ?_)
  rw [sum_comm (s:=levels w x y)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=levels w x y)]
  exact sum_congr rfl fun _ _ => sum_comm

variable [DecidableEq I]

theorem Valid.of_levels (valid : Valid H part w A Λ x y) (ha : 0 ≤ A) (hl : 4 ≤ Λ)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (load_le : ∀ i, load (neighbors H) w i ≤ Λ)
    (mass : levelMass H w x y ≤ g*edgeMass H w x) : Objective H w x y (2*g) Λ := by
  have h := valid.bad_triangles ha (by linarith) hw hx hy load_le
  have large : 12 ≤ Λ^2 := by nlinarith
  have error : 6*Λ^2 ≤ Λ^4/2 := by
    linarith only [mul_le_mul_of_nonneg_right large (sq_nonneg Λ)]
  have cost := mul_le_mul_of_nonneg_right error (sum_nonneg (s:=univ) fun i _ => hy i)
  unfold Objective
  unfold edgeMass at mass
  linarith only [h,level_sum (fun i => (hw i).1) hy H x,mass,cost]

end Dual

end
end CliqueFreePacking.Drift

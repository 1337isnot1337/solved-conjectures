import PentagonCut

/-! Equality in the class bound with incomplete links. Number the
distinguished class 0 and the remaining path 1,2,3,4. The final
condition tests only edges incident to class 0. -/
noncomputable section
namespace PentagonCut
open Finset
variable {V : Type} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) (f : V → Fin 5)

/-- Suppress the distinguished class. -/
def pathWeight (x : V) := if f x = 0 then 0 else w x

/-- Only the edges from class 0 to the two ends have nonzero cost. -/
def tipWeight (x : V) := if f x = 2 ∨ f x = 3 then 0 else w x

private lemma split_cost (hf : ∀ x y, G.Adj x y → Along (f x) (f y)) (c : V → Bool) :
    cost G w c = cost G (tipWeight w f) c + cost G (pathWeight w f) c := by
  classical
  have h : ∀ i j : Fin 5, Along i j →
      ((i = 0 ∨ j = 0) ∧ ¬(i = 2 ∨ i = 3) ∧ ¬(j = 2 ∨ j = 3)) ∨
      (i ≠ 0 ∧ j ≠ 0 ∧ ((i = 2 ∨ i = 3) ∨ (j = 2 ∨ j = 3))) := by
    unfold Along
    decide
  unfold cost
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split
  next he =>
    rcases h _ _ (hf x y he.1) with ⟨a|a,u,v⟩|⟨u,v,a|a⟩ <;>
      simp only [tipWeight,pathWeight,ite_eq_right u,ite_eq_right v,ite_eq_left a,zero_mul,mul_zero,zero_add,add_zero]
  next => simp

omit [Fintype V] in
private lemma path_nonneg (hw : ∀ x, 0 ≤ w x) : ∀ x, 0 ≤ pathWeight w f x := by
  intro x
  unfold pathWeight
  split
  · exact le_rfl
  · exact hw _

private lemma path_mass (t : ℝ) (hm : ∀ i, i ≠ 0 → mass w f i = t) (i : Fin 5) :
    mass (pathWeight w f) f i = if i = 0 then 0 else t := by
  by_cases h : i = 0
  · subst i
    rw [ite_eq_left rfl]
    apply sum_eq_zero
    intro x _
    by_cases hx : f x = 0 <;> simp [part,pathWeight,hx]
  rw [ite_eq_right h, ← hm i h]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : f x = i <;> simp [part,pathWeight,e,h]

def red (c : V → Bool) (i : Fin 5) := mass (side (pathWeight w f) c false) f i

private lemma red_bounds (hw : ∀ x, 0 ≤ w x) (t : ℝ)
    (hm : ∀ i, i ≠ 0 → mass w f i = t) (c : V → Bool) (i : Fin 5) :
    red w f c i + mass (side (pathWeight w f) c true) f i = (if i = 0 then 0 else t) ∧
    0 ≤ red w f c i ∧ 0 ≤ mass (side (pathWeight w f) c true) f i := by
  have hn (b : Bool) := mass_nonneg (side (pathWeight w f) c b)
    (fun x => by unfold side; split; exact path_nonneg w f hw x; exact le_rfl) f i
  refine ⟨?_,hn false,hn true⟩
  rw [← path_mass w f t hm i]
  unfold red mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases hx : c x <;> simp [part,side,hx]

private def matchMass (t x y : ℝ) := x*y + (t-x)*(t-y)
private def chain (t x y z u : ℝ) := matchMass t x y + matchMass t y z + matchMass t z u

private lemma path_cost (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x y, G.Adj x y → Along (f x) (f y))
    (t : ℝ) (hm : ∀ i, i ≠ 0 → mass w f i = t)
    (hp : Full G (pathWeight w f) f) (c : V → Bool) :
    cost G w c = cost G (tipWeight w f) c +
      2 * chain t (red w f c 1) (red w f c 2) (red w f c 3) (red w f c 4) := by
  rw [split_cost G w f hf c, ← full_cost G _ (path_nonneg w f hw) f hf hp]
  have he (i : Fin 5) :
      mass (side (pathWeight w f) c true) f i =
        (if i = 0 then 0 else t) - red w f c i := by
    linarith only [(red_bounds w f hw t hm c i).1]
  obtain ⟨h,hx,hy⟩ := red_bounds w f hw t hm c 0
  rw [ite_eq_left rfl] at h
  have hz : red w f c 0 = 0 := by linarith
  have five_sum (g : Fin 5 → ℝ) :
      ∑ i, g i = g 0 + (g 1 + (g 2 + (g 3 + g 4))) := by
    simp [Fin.sum_univ_succ]
  have a : (1 : Fin 5) + 1 = 2 := rfl
  have b : (2 : Fin 5) + 1 = 3 := rfl
  have d : (3 : Fin 5) + 1 = 4 := rfl
  have e : (4 : Fin 5) + 1 = 0 := rfl
  have r : mass (side (pathWeight w f) c false) f = red w f c := rfl
  rw [five_sum]
  simp [r,he,hz,a,b,d,e,chain,matchMass,add_assoc]

/-- If the cost at the tips covers both orientations of the imbalance,
the two internal colour masses cannot improve the cut. For fixed
endpoints the path cost is affine separately in each internal mass. -/
private lemma chain_bound {t r x y z u : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) t) (hy : y ∈ Set.Icc (0 : ℝ) t)
    (hz : z ∈ Set.Icc (0 : ℝ) t) (hu : u ∈ Set.Icc (0 : ℝ) t)
    (hl : 2*t*(x-u) ≤ r) (hr : 2*t*(u-x) ≤ r) :
    2*t^2 ≤ r + 2 * chain t x y z u := by
  have nn : 0 ≤ r := by linarith
  rcases (hx.1.trans hx.2).eq_or_lt with ht | ht
  · have ey : y = 0 := by linarith [hy.1,hy.2]
    have ez : z = 0 := by linarith [hz.1,hz.2]
    simpa [← ht,ey,ez,chain,matchMass] using nn
  have at_zero : 2*t^2 ≤ r + 2 * chain t x 0 0 u := by
    unfold chain matchMass
    linarith only [nn, mul_nonneg ht.le (sub_nonneg.mpr hx.2),
      mul_nonneg ht.le (sub_nonneg.mpr hu.2)]
  have at_t : 2*t^2 ≤ r + 2 * chain t x t t u := by
    unfold chain matchMass
    linarith only [nn, mul_nonneg ht.le hx.1, mul_nonneg ht.le hu.1]
  have h₀ : 2*t^2 ≤ r + 2 * chain t x 0 t u := by
    unfold chain matchMass
    linarith only [hl]
  have h₁ : 2*t^2 ≤ r + 2 * chain t x t 0 u := by
    unfold chain matchMass
    linarith only [hr]
  have step (v : ℝ) (a : 2*t^2 ≤ r + 2 * chain t x v 0 u)
      (b : 2*t^2 ≤ r + 2 * chain t x v t u) :
      2*t^2 ≤ r + 2 * chain t x v z u := by
    apply le_of_mul_le_mul_left _ ht
    unfold chain matchMass at *
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hz.2),
      mul_le_mul_of_nonneg_left b hz.1]
  have s₀ := step 0 at_zero h₀
  have s₁ := step t h₁ at_t
  apply le_of_mul_le_mul_left _ ht
  unfold chain matchMass at *
  linarith only [mul_le_mul_of_nonneg_left s₀ (sub_nonneg.mpr hy.2),
    mul_le_mul_of_nonneg_left s₁ hy.1]

/-- Keep the tips fixed and put opposite colours on the two middle classes. -/
private def paint (c : V → Bool) (b : Bool) (x : V) :=
  if f x = 2 then b else if f x = 3 then !b else c x

private lemma paint_cost (c : V → Bool) (b : Bool) :
    cost G (tipWeight w f) (paint f c b) = cost G (tipWeight w f) c := by
  classical
  unfold cost
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : f x = 2 ∨ f x = 3
  · simp [tipWeight,hx]
  by_cases hy : f y = 2 ∨ f y = 3
  · simp [tipWeight,hy]
  simp only [not_or] at hx hy
  simp [paint,hx.1,hx.2,hy.1,hy.2]

private lemma paint_red (t : ℝ) (hm : ∀ i, i ≠ 0 → mass w f i = t)
    (c : V → Bool) (b : Bool) (i : Fin 5) :
    red w f (paint f c b) i =
      if i = 2 then (if b then 0 else t)
      else if i = 3 then (if b then t else 0) else red w f c i := by
  by_cases h : i = 2
  · subst i
    have h₂ := path_mass w f t hm 2
    norm_num at h₂
    rw [ite_eq_left rfl,← h₂]
    cases b
    · refine sum_congr rfl fun x _ => ?_
      by_cases e : f x = 2 <;> simp [part,side,paint,e]
    · apply sum_eq_zero
      intro x _
      by_cases e : f x = 2 <;> simp [part,side,paint,e]
  by_cases k : i = 3
  · subst i
    have h₃ := path_mass w f t hm 3
    norm_num at h₃
    rw [ite_eq_right h,ite_eq_left rfl,← h₃]
    cases b
    · apply sum_eq_zero
      intro x _
      by_cases e : f x = 3 <;> simp [part,side,paint,e]
    · refine sum_congr rfl fun x _ => ?_
      by_cases e : f x = 3 <;> simp [part,side,paint,e]
  rw [ite_eq_right h,ite_eq_right k]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : f x = i <;> simp [part,side,paint,e,h,k]

/-- Equality for the class-zero bound with arbitrary missing edges.
The path joins must be full on the support. For every two-colouring
of the tips, the uncut weight at class 0 must dominate t times the
absolute imbalance of red mass between classes 1 and 4.
The last two inequalities write the two signs separately, in ordered units. -/
theorem class_zero_equality (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x y, G.Adj x y → Along (f x) (f y))
    (t : ℝ) (ht : ∑ x, w x = mass w f 0 + 4*t) :
    IsLeast (Set.range (cost G w)) (2*t^2) ↔
      (∀ i, i ≠ 0 → mass w f i = t) ∧ Full G (pathWeight w f) f ∧
      ∀ c, 2*t*(red w f c 1 - red w f c 4) ≤ cost G (tipWeight w f) c ∧
           2*t*(red w f c 4 - red w f c 1) ≤ cost G (tipWeight w f) c := by
  constructor
  · intro h
    have low (c : V → Bool) : 2*t^2 ≤ cost G w c := h.2 ⟨c,rfl⟩
    have hm := other_masses G w hw f hf 0 t ht low
    have hp : Full G (pathWeight w f) f := by
      intro x y hx hy e
      have ux : f x ≠ 0 := by intro eq; simp [pathWeight,eq] at hx
      have uy : f y ≠ 0 := by intro eq; simp [pathWeight,eq] at hy
      rw [pathWeight,ite_eq_right ux] at hx
      rw [pathWeight,ite_eq_right uy] at hy
      apply (boundary G w hw f hf (f x)).2 _ x y rfl e hx hy
      rw [hm _ ux, ← e, hm _ uy, ← sq]
      exact low _
    refine ⟨hm,hp,fun c => ?_⟩
    have a := low (paint f c true)
    have b := low (paint f c false)
    rw [path_cost G w f hw hf t hm hp, paint_cost] at a b
    simp [paint_red w f t hm, chain, matchMass] at a b
    constructor <;> linarith only [a,b]
  · rintro ⟨hm,hp,check⟩
    have lb (c : V → Bool) : 2*t^2 ≤ cost G w c := by
      rw [path_cost G w f hw hf t hm hp]
      have hb (i : Fin 5) (hi : i ≠ 0) : red w f c i ∈ Set.Icc (0 : ℝ) t := by
        obtain ⟨e,a,b⟩ := red_bounds w f hw t hm c i
        rw [ite_eq_right hi] at e
        exact ⟨a,by linarith⟩
      exact chain_bound (hb 1 (by decide)) (hb 2 (by decide)) (hb 3 (by decide))
        (hb 4 (by decide)) (check c).1 (check c).2
    obtain ⟨c,_,hc⟩ := weighted G w hw f hf
    refine ⟨⟨c,le_antisymm ?_ (lb c)⟩,?_⟩
    · have e := hc 0
      rw [ht,add_sub_cancel_left] at e
      linarith only [e]
    · rintro _ ⟨d,rfl⟩
      exact lb d

#print axioms class_zero_equality

end PentagonCut

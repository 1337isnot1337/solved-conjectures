import Definitions.Def_Prove2MeTriangleFreeCut
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Erdős 23, the one-vertex bipartite remainder case and its homomorphic
preimages. Count each edge twice as in the repository's target.
See PENTAGON-CUTS.md for the source of the remainder estimate and
Erdős, Győri and Simonovits, Corollary 2, for the pentagon product formula. -/

noncomputable section
namespace PentagonCut
open Finset Prove2MeTriangleFreeCut
variable {V : Type} (G : SimpleGraph V)

/-- Consecutive classes on the 5-cycle, in either order. -/
def Along (i j : Fin 5) := j = i + 1 ∨ i = j + 1

def label (apex near side : Bool) : Fin 5 :=
  if apex then 0 else if near then (if side then 4 else 1)
  else (if side then 2 else 3)

private theorem local_edge (a b c x y z : Bool)
    (h₁ : a = true → x = false ∧ y = true)
    (h₂ : x = true → a = false ∧ b = true)
    (h₃ : b = true → y = true → False)
    (h₄ : a = false → x = false → c ≠ z) :
    Along (label a b c) (label x y z) := by
  unfold Along
  revert a b c x y z
  decide

/-- Only triangles through the exceptional vertex need to be ruled out. -/
theorem pentagon (a : V) (b : V → Bool)
    (ht : ∀ x y, G.Adj a x → G.Adj a y → ¬ G.Adj x y)
    (hb : ∀ x y, G.Adj x y → x ≠ a → y ≠ a → b x ≠ b y) :
    ∃ f : V → Fin 5, (∀ x, f x = 0 ↔ x = a) ∧
      ∀ x y, G.Adj x y → Along (f x) (f y) := by
  classical
  refine ⟨fun x => label (decide (x = a)) (decide (G.Adj a x)) (b x), ?_, ?_⟩
  · intro x
    by_cases h : x = a
    · simp [label,h]
    · cases hs : b x <;> by_cases e : G.Adj a x <;> simp [label,hs,h,e]
  intro x y h
  apply local_edge
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    rintro rfl
    exact ⟨h.ne.symm,h⟩
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    rintro rfl
    exact ⟨h.ne,h.symm⟩
  · simp only [decide_eq_true_eq]
    exact fun hx hy => ht x y hx hy h
  · simp only [decide_eq_false_iff_not]
    exact hb x y h

def shade (i j : Fin 5) : Bool :=
  decide ((j.val + 5 - i.val) % 5 = 2 ∨ (j.val + 5 - i.val) % 5 = 4)

private theorem missed (i j k : Fin 5) (h : Along j k) (he : shade i j = shade i k) :
    (j = i ∧ k = i+1) ∨ (k = i ∧ j = i+1) := by
  unfold Along at h
  revert i j k
  decide

variable [Fintype V]

def cost (w : V → ℝ) (c : V → Bool) : ℝ := by
  classical
  exact ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then w x * w y else 0

def part (w : V → ℝ) (f : V → Fin 5) (i : Fin 5) (x : V) : ℝ :=
  if f x = i then w x else 0

def mass (w : V → ℝ) (f : V → Fin 5) (i : Fin 5) := ∑ x, part w f i x

theorem boundary (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (f : V → Fin 5)
    (hf : ∀ x y, G.Adj x y → Along (f x) (f y)) (i : Fin 5) :
    let d := cost G w (fun x => shade i (f x))
    let u := 2 * (mass w f i * mass w f (i+1))
    d ≤ u ∧ (u ≤ d → ∀ x y, f x = i → f y = i+1 → 0 < w x → 0 < w y → G.Adj x y) := by
  dsimp only
  classical
  have nn (j : Fin 5) (x : V) : 0 ≤ part w f j x := by
    unfold part
    split
    · exact hw _
    · exact le_rfl
  let a (x y : V) := if G.Adj x y ∧ shade i (f x) = shade i (f y) then w x * w y else 0
  let b (x y : V) := part w f i x * part w f (i+1) y + part w f (i+1) x * part w f i y
  have le (x y : V) : a x y ≤ b x y := by
    unfold a b
    split
    next h =>
      rcases missed i (f x) (f y) (hf x y h.1) h.2 with ⟨hx,hy⟩ | ⟨hy,hx⟩
      · apply le_add_of_le_of_nonneg _ (mul_nonneg (nn _ _) (nn _ _))
        simp [part,hx,hy]
      · apply le_add_of_nonneg_of_le (mul_nonneg (nn _ _) (nn _ _))
        simp [part,hx,hy]
    next => exact add_nonneg (mul_nonneg (nn _ _) (nn _ _)) (mul_nonneg (nn _ _) (nn _ _))
  have cap : (∑ x, ∑ y, b x y) = 2 * (mass w f i * mass w f (i+1)) := by
    simp only [b, sum_add_distrib, ← mul_sum, ← sum_mul, mass]
    ring
  rw [← cap]
  have row (x : V) (_ : x ∈ univ) : ∑ y, a x y ≤ ∑ y, b x y :=
    sum_le_sum fun y _ => le x y
  have up := sum_le_sum row
  refine ⟨up,?_⟩
  intro low x y hx hy px py
  have eq := (sum_eq_sum_iff_of_le row).mp (le_antisymm up low) x (mem_univ x)
  have e := (sum_eq_sum_iff_of_le (fun z _ => le x z)).mp eq y (mem_univ y)
  by_contra hn
  have hpos : 0 < b x y := by
    apply add_pos_of_pos_of_nonneg _ (mul_nonneg (nn _ _) (nn _ _))
    simpa [part,hx,hy] using mul_pos px py
  rw [← e] at hpos
  simp [a,hn] at hpos

/-- Choose a single boundary of minimum product. -/
theorem minimum_product (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (f : V → Fin 5)
    (hf : ∀ x y, G.Adj x y → Along (f x) (f y)) :
    ∃ c : V → Bool, ∀ i, cost G w c ≤ 2 * (mass w f i * mass w f (i+1)) := by
  obtain ⟨k,_,hk⟩ := univ.exists_min_image
    (fun i => mass w f i * mass w f (i+1)) univ_nonempty
  refine ⟨fun x => shade k (f x),fun i => ?_⟩
  exact (boundary G w hw f hf k).1.trans
    (mul_le_mul_of_nonneg_left (hk i (mem_univ _)) (by norm_num))

lemma mass_nonneg (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (f : V → Fin 5)
    (j : Fin 5) : 0 ≤ mass w f j := by
  apply sum_nonneg
  intro x _
  unfold part
  split
  · exact hw _
  · exact le_rfl

lemma total (w : V → ℝ) (f : V → Fin 5) : ∑ i, mass w f i = ∑ x, w x := by
  unfold mass part
  rw [sum_comm]
  simp

/-- The positive-weight support contains every possible edge between
consecutive classes. The reverse inclusion is the homomorphism assumption. -/
def Full (w : V → ℝ) (f : V → Fin 5) : Prop :=
  ∀ x y, 0 < w x → 0 < w y → f y = f x + 1 → G.Adj x y

private lemma oriented (w : V → ℝ) (f : V → Fin 5) :
    ∑ i, mass w f i * mass w f (i+1) =
    ∑ x, ∑ y, if f y = f x + 1 then w x * w y else 0 := by
  simp only [mass, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [part, ite_mul, zero_mul]
  simp [mul_ite]

def side (w : V → ℝ) (c : V → Bool) (b : Bool) (x : V) : ℝ :=
  if c x = b then w x else 0

lemma full_cost (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (f : V → Fin 5)
    (hf : ∀ x y, G.Adj x y → Along (f x) (f y)) (hfull : Full G w f) (c : V → Bool) :
    2 * (∑ i, (mass (side w c false) f i * mass (side w c false) f (i+1) +
        mass (side w c true) f i * mass (side w c true) f (i+1))) = cost G w c := by
  classical
  let d (x y : V) := if f y = f x + 1 ∧ c x = c y then w x * w y else 0
  have e : (∑ i, (mass (side w c false) f i * mass (side w c false) f (i+1) +
        mass (side w c true) f i * mass (side w c true) f (i+1))) =
        ∑ x, ∑ y, d x y := by
    rw [sum_add_distrib, oriented, oriented, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    cases hx : c x <;> cases hy : c y <;> simp [side,hx,hy,d]
  rw [e,two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases (hw x).eq_or_lt with hx|hx
  · simp [d,← hx]
  rcases (hw y).eq_or_lt with hy|hy
  · simp [d,← hy]
  have ne : ∀ i j : Fin 5, j = i + 1 → i ≠ j + 1 := by decide
  unfold d
  split
  next h => simp [ne _ _ h.1, hfull x y hx hy h.1,h.2]
  next =>
    split
    next h => simp [(hfull y x hy hx h.1).symm,h.2,mul_comm]
    next h₂ =>
      rename_i h₁
      have miss : ¬ (G.Adj x y ∧ c x = c y) := by
        rintro ⟨he,eq⟩
        rcases hf x y he with hz|hz
        · exact h₁ ⟨hz,eq⟩
        · exact h₂ ⟨hz,eq.symm⟩
      simp [miss]

/-- Probability of matching colours at two independent samples. -/
private def agree (x y : ℝ) := x*y + (1-x)*(1-y)

private lemma triangle {x y z : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ agree x y + agree y z + agree x z := by
  have h := mul_nonneg (mul_nonneg hx.1 hy.1) hz.1
  have k := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2))
    (sub_nonneg.mpr hz.2)
  unfold agree
  linarith only [h,k]

private lemma odd (p : Fin 5 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ ∑ i, agree (p i) (p (i+1)) := by
  have h : 1 - p 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hp 2).2, sub_le_self _ (hp 2).1⟩
  have a := triangle (hp 0) (hp 1) (hp 2)
  have b := triangle (hp 2) (hp 3) (hp 4)
  have d := triangle (hp 0) h (hp 4)
  simp only [Fin.sum_univ_succ]
  change 1 ≤ agree (p 0) (p 1) + (agree (p 1) (p 2) + (agree (p 2) (p 3) +
    (agree (p 3) (p 4) + (agree (p 4) (p 0) + 0))))
  unfold agree at *
  linarith only [a,b,d]

/-- Decompose the two colour masses without assuming that a class is nonempty. -/
private lemma fraction {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x + y = m) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, x = m*p ∧ y = m*(1-p) := by
  rcases (show 0 ≤ m by linarith).eq_or_lt with hm|hm
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_,?_⟩ <;> linarith
  · have h := mul_div_cancel₀ x hm.ne'
    refine ⟨x/m,⟨div_nonneg hx hm.le,(div_le_one hm).mpr (by linarith)⟩,?_,?_⟩
    · exact h.symm
    · rw [mul_sub,mul_one,h]
      linarith

/-- The product bound is exact for complete blow-ups, even if a cut
splits some of the classes and even for nonnegative real weights. -/
theorem complete_lower (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (f : V → Fin 5)
    (hf : ∀ x y, G.Adj x y → Along (f x) (f y)) (hfull : Full G w f)
    (c : V → Bool) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, r ≤ mass w f i * mass w f (i+1)) : 2*r ≤ cost G w c := by
  have nn (b : Bool) := mass_nonneg (side w c b)
    (fun x => by unfold side; split; exact hw x; exact le_rfl) f
  have he (i : Fin 5) : mass (side w c false) f i + mass (side w c true) f i =
      mass w f i := by
    unfold mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    cases hx : c x <;> simp [part,side,hx]
  choose p hp h₀ h₁ using fun i => fraction (nn false i) (nn true i) (he i)
  rw [← full_cost G w hw f hf hfull c]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    r ≤ r * ∑ i, agree (p i) (p (i+1)) := le_mul_of_one_le_right hr (odd p hp)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have ha : 0 ≤ agree (p i) (p (i+1)) := add_nonneg
        (mul_nonneg (hp _).1 (hp _).1)
        (mul_nonneg (sub_nonneg.mpr (hp _).2) (sub_nonneg.mpr (hp _).2))
      refine (mul_le_mul_of_nonneg_right (h i) ha).trans_eq ?_
      rw [h₀,h₀,h₁,h₁]
      unfold agree
      ring

/-- The optimum is twice the minimum adjacent product in ordered-edge units. -/
theorem exact_product (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (f : V → Fin 5)
    (hf : ∀ x y, G.Adj x y → Along (f x) (f y)) (hfull : Full G w f) :
    ∃ i : Fin 5, (∀ j, mass w f i * mass w f (i+1) ≤ mass w f j * mass w f (j+1)) ∧
      IsLeast (Set.range (cost G w)) (2 * (mass w f i * mass w f (i+1))) := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image
    (fun i => mass w f i * mass w f (i+1)) univ_nonempty
  have hm (j : Fin 5) : mass w f i * mass w f (i+1) ≤ mass w f j * mass w f (j+1) :=
    hi j (mem_univ _)
  have lb (c : V → Bool) := complete_lower G w hw f hf hfull c _
    (mul_nonneg (mass_nonneg w hw f i) (mass_nonneg w hw f (i+1))) hm
  obtain ⟨c,hc⟩ := minimum_product G w hw f hf
  refine ⟨i,hm,⟨c,le_antisymm (hc i) (lb c)⟩,?_⟩
  rintro _ ⟨d,rfl⟩
  exact lb d

private lemma cover (g : Fin 5 → ℝ) (j : Fin 5) :
    g j + (g (j+1) + g (j+1+1)) + (g (j+3) + g (j+3+1)) = ∑ i, g i := by
  rw [← Equiv.sum_comp (Equiv.addLeft j) g]
  simp only [Equiv.coe_addLeft, Fin.sum_univ_succ]
  change _ = g (j+0) + (g (j+1) + (g (j+2) + (g (j+3) + (g (j+4) + 0))))
  have e : (1 : Fin 5) + 1 = 2 := rfl
  have e' : (3 : Fin 5) + 1 = 4 := rfl
  rw [add_assoc j 1 1,add_assoc j 3 1,e,e',add_zero]
  ring

private lemma pair_bound {x y z w D : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h : D ≤ 2*(x*y)) (k : D ≤ 2*(z*w)) :
    8 * D ≤ (x+y+(z+w))^2 := by
  rcases le_total (x+y) (z+w) with p|p
  · have e : 2*(x+y) ≤ x+y+(z+w) := by linarith
    nlinarith only [h, sq_nonneg (x-y), pow_le_pow_left₀ (by linarith : 0 ≤ 2*(x+y)) e 2]
  · have e : 2*(z+w) ≤ x+y+(z+w) := by linarith
    nlinarith only [k, sq_nonneg (z-w), pow_le_pow_left₀ (by linarith : 0 ≤ 2*(z+w)) e 2]

/-- One cut meets the global bound and every class bound. The case
of a heaviest class implies the global bound by averaging. -/
theorem weighted (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (f : V → Fin 5)
    (hf : ∀ x y, G.Adj x y → Along (f x) (f y)) :
    ∃ c : V → Bool, 25 * cost G w c ≤ 2 * (∑ x, w x)^2 ∧
      ∀ j, 8 * cost G w c ≤ ((∑ x, w x) - mass w f j)^2 := by
  obtain ⟨c,hc⟩ := minimum_product G w hw f hf
  have nn := mass_nonneg w hw f
  have bound (j : Fin 5) : 8 * cost G w c ≤ ((∑ x, w x) - mass w f j)^2 := by
    have e := (cover (mass w f) j).trans (total w f)
    rw [← e,add_assoc (mass w f j),add_sub_cancel_left]
    exact pair_bound (nn _) (nn _) (nn _) (nn _) (hc (j+1)) (hc (j+3))
  refine ⟨c,?_,bound⟩
  obtain ⟨j,hj,hmax⟩ := univ.exists_max_image (mass w f) univ_nonempty
  have hsum := sum_le_sum (fun k (hk : k ∈ univ) => hmax k hk)
  rw [total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num at hsum
  have hmin : 0 ≤ (∑ x, w x) - mass w f j := by
    rw [← total w f]
    exact sub_nonneg.mpr (single_le_sum (fun k _ => nn k) hj)
  have h : 5 * ((∑ x, w x) - mass w f j) ≤ 4 * ∑ x, w x := by linarith only [hsum]
  nlinarith only [bound j, pow_le_pow_left₀ (by linarith : 0 ≤ 5 * ((∑ x, w x) - mass w f j)) h 2]

private lemma amgm {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : t^2 ≤ x*y) :
    2*t ≤ x+y := by
  by_contra! bad
  have e := sq_lt_sq' (show -(2*t) < x+y by linarith) bad
  nlinarith only [h,e,sq_nonneg (x-y)]

private lemma rigid_pair {x y t : ℝ} (h : t^2 ≤ x*y) (he : x+y = 2*t) :
    x = t ∧ y = t := by
  have e : (x-y)^2 ≤ 0 := by nlinarith only [h,congrArg (fun u : ℝ => u^2) he]
  have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _)))
  constructor <;> linarith

/-- If the bound from a designated class is tight, the other four
classes have equal masses. This direction also applies to missing edges. -/
theorem other_masses (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (f : V → Fin 5)
    (hf : ∀ x y, G.Adj x y → Along (f x) (f y)) (j : Fin 5) (t : ℝ)
    (ht : ∑ x, w x = mass w f j + 4*t) (h : ∀ c, 2*t^2 ≤ cost G w c) :
    ∀ k, k ≠ j → mass w f k = t := by
  have low (i : Fin 5) : t^2 ≤ mass w f i * mass w f (i+1) := by
    linarith only [h (fun x => shade i (f x)),(boundary G w hw f hf i).1]
  have pe (i : Fin 5) := amgm (mass_nonneg w hw f i) (mass_nonneg w hw f (i+1)) (low i)
  have e := (cover (mass w f) j).trans ((total w f).trans ht)
  have p := rigid_pair (low (j+1)) (by linarith only [e,pe (j+1),pe (j+3)])
  have q := rigid_pair (low (j+3)) (by linarith only [e,pe (j+1),pe (j+3)])
  have cases5 : ∀ a b : Fin 5, b ≠ a → b = a+1 ∨ b = a+1+1 ∨ b = a+3 ∨ b = a+3+1 := by decide
  intro k hk
  rcases cases5 j k hk with rfl|rfl|rfl|rfl
  · exact p.1
  · exact p.2
  · exact q.1
  · exact q.2

/-- Exact equality criterion for the heaviest-class bound on complete
blow-ups. The normalization also covers a graph of total weight zero. -/
theorem class_equality (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (f : V → Fin 5)
    (hf : ∀ x y, G.Adj x y → Along (f x) (f y)) (hfull : Full G w f)
    (j : Fin 5) (hj : ∀ i, mass w f i ≤ mass w f j)
    (t : ℝ) (ht : ∑ x, w x = mass w f j + 4*t) :
    IsLeast (Set.range (cost G w)) (2*t^2) ↔ ∀ k, k ≠ j → mass w f k = t := by
  constructor
  · intro h
    exact other_masses G w hw f hf j t ht (fun c => h.2 ⟨c,rfl⟩)
  · intro h
    have hm (i : Fin 5) : t ≤ mass w f i := by
      by_cases e : i = j
      · rw [e,← h (j+1) (by simp)]
        exact hj _
      · exact (h i e).symm.le
    have nt : 0 ≤ t := by rw [← h (j+1) (by simp)]; exact mass_nonneg w hw f _
    have lb (c : V → Bool) := complete_lower G w hw f hf hfull c (t^2) (sq_nonneg _)
      (fun i => by rw [sq]; exact mul_le_mul (hm i) (hm _) nt (mass_nonneg w hw f i))
    obtain ⟨c,_,hc⟩ := weighted G w hw f hf
    refine ⟨⟨c, le_antisymm ?_ (lb c)⟩,?_⟩
    · have e := hc j
      rw [ht,add_sub_cancel_left] at e
      linarith only [e]
    · rintro _ ⟨d,rfl⟩
      exact lb d

/-- The uniform bound is sharp precisely for balanced complete blow-ups
on the positive-weight support. No fullness hypothesis is needed. -/
theorem uniform_equality (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (f : V → Fin 5)
    (hf : ∀ x y, G.Adj x y → Along (f x) (f y)) (t : ℝ)
    (ht : ∑ x, w x = 5*t) :
    IsLeast (Set.range (cost G w)) (2*t^2) ↔
      (∀ i, mass w f i = t) ∧ Full G w f := by
  constructor
  · intro h
    obtain ⟨c,_,hc⟩ := weighted G w hw f hf
    have low : 2*t^2 ≤ cost G w c := h.2 ⟨c,rfl⟩
    have up (i : Fin 5) (_ : i ∈ univ) : mass w f i ≤ t := by
      have pos := single_le_sum (s := univ) (f := mass w f)
        (fun k _ => mass_nonneg w hw f k) (mem_univ i)
      rw [total,ht] at pos
      have u := hc i
      rw [ht] at u
      by_contra! bad
      have sq := sq_lt_sq' (show -(4*t) < 5*t - mass w f i by linarith)
        (show 5*t - mass w f i < 4*t by linarith)
      linarith only [u,low,sq]
    have he : (∑ i, mass w f i) = ∑ _ : Fin 5, t := by
      rw [total,ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
    have hm (i : Fin 5) := (sum_eq_sum_iff_of_le up).mp he i (mem_univ _)
    refine ⟨hm,?_⟩
    intro x y hx hy eh
    apply (boundary G w hw f hf (f x)).2 _ x y rfl eh hx hy
    rw [hm,hm,← sq]
    exact h.2 ⟨_,rfl⟩
  · rintro ⟨hm,hfull⟩
    obtain ⟨i,_,hi⟩ := exact_product G w hw f hf hfull
    rwa [hm,hm,← sq] at hi

/-- A sharp family for every feasible largest mass and total. -/
def five : SimpleGraph (Fin 5) where
  Adj := Along
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by unfold Along; decide⟩

def profile (a t : ℝ) (i : Fin 5) : ℝ := if i = 0 then a else t

theorem sharp (a t : ℝ) (ht : 0 ≤ t) (ha : t ≤ a) :
    (∑ i, profile a t i) = a + 4*t ∧
    (∀ i, profile a t i ≤ a) ∧
    IsLeast (Set.range (cost five (profile a t))) (2*t^2) := by
  have e : (∑ i, profile a t i) = a + 4*t := by
    simp [Fin.sum_univ_succ,profile]
  have hm (i : Fin 5) : mass (profile a t) id i = profile a t i := by
    simp [mass,part]
  have pos (i : Fin 5) : 0 ≤ profile a t i := by
    unfold profile
    split <;> linarith
  have mx (i : Fin 5) : profile a t i ≤ a := by
    unfold profile
    split <;> linarith
  refine ⟨e,mx,(class_equality five (profile a t) pos id (fun _ _ h => h)
    (fun _ _ _ _ h => Or.inl h) 0 ?_ t ?_).mpr ?_⟩
  · intro k
    rw [hm,hm]
    exact mx k
  · rw [e,hm]
    rfl
  · intro k hk
    rw [hm]
    simp [profile,hk]

/-- Equality in the bipartite-remainder case, with the exceptional
vertex alone in class zero, including necessity of every allowed link. -/
theorem remainder_equality (a : V) (b : V → Bool)
    (ha : ∀ x y, G.Adj a x → G.Adj a y → ¬ G.Adj x y)
    (hb : ∀ x y, G.Adj x y → x ≠ a → y ≠ a → b x ≠ b y)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (t : ℝ) (ht : ∑ x, w x = 5*t) :
    IsLeast (Set.range (cost G w)) (2*t^2) ↔
    ∃ f : V → Fin 5, (∀ x, f x = 0 ↔ x = a) ∧
      (∀ x y, G.Adj x y → Along (f x) (f y)) ∧
      (∀ i, mass w f i = t) ∧ Full G w f := by
  constructor
  · intro h
    obtain ⟨f,zero,hf⟩ := pentagon G a b ha hb
    exact ⟨f,zero,hf,(uniform_equality G w hw f hf t ht).mp h⟩
  · rintro ⟨f,_,hf,h⟩
    exact (uniform_equality G w hw f hf t ht).mpr h

theorem weighted_preimage {W : Type} (H : SimpleGraph W) (a : W) (b : W → Bool)
    (ht : ∀ x y, H.Adj a x → H.Adj a y → ¬ H.Adj x y)
    (hb : ∀ x y, H.Adj x y → x ≠ a → y ≠ a → b x ≠ b y)
    (φ : V → W) (hφ : ∀ x y, G.Adj x y → H.Adj (φ x) (φ y))
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ c : V → Bool, 25 * cost G w c ≤ 2 * (∑ x, w x)^2 := by
  obtain ⟨f,_,hf⟩ := pentagon H a b ht hb
  obtain ⟨c,h,_⟩ := weighted G w hw (f ∘ φ) (fun x y h => hf _ _ (hφ x y h))
  exact ⟨c,h⟩

lemma cost_one {n : ℕ} (K : SimpleGraph (Fin n)) (c : Fin n → Bool) :
    cost K (fun _ => 1) c = (sameColorOrderedEdges K c : ℝ) := by
  classical
  unfold cost sameColorOrderedEdges
  rw [← Finset.sum_boole (R := ℝ), Fintype.sum_prod_type]
  simp

/-- The repository target with an additional bipartite remainder hypothesis. -/
theorem erdos23_one_vertex (n : ℕ) (K : SimpleGraph (Fin n))
    (hG : ∀ a b c, K.Adj a b → K.Adj b c → ¬ K.Adj c a)
    (a : Fin n) (b : Fin n → Bool)
    (hb : ∀ x y, K.Adj x y → x ≠ a → y ≠ a → b x ≠ b y) :
    ∃ c : Fin n → Bool, 25 * sameColorOrderedEdges K c ≤ 2*n^2 := by
  obtain ⟨c,h⟩ := weighted_preimage K K a b
    (fun x y hax hay hxy => hG a x y hax hxy hay.symm) hb id (fun _ _ e => e)
    (fun _ => 1) (fun _ => zero_le_one)
  rw [cost_one] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact ⟨c, by exact_mod_cast h⟩

#print axioms minimum_product
#print axioms exact_product
#print axioms weighted
#print axioms other_masses
#print axioms class_equality
#print axioms uniform_equality
#print axioms sharp
#print axioms remainder_equality
#print axioms weighted_preimage
#print axioms erdos23_one_vertex

end PentagonCut

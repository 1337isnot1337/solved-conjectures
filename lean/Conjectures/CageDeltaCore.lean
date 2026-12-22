import Conjectures.CageDeltaBasic
import Conjectures.MooreDetProduct

/-! The nonzero spectral differences have nonnegative log sum. Consequently,
the conjugates of an eigenvalue either all have integer squares or their
squares have uniformly positive mean squared distance from every real number. -/

namespace MooreGap.Cage.Delta
open Polynomial Real Finset
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W] {x : V → ℝ} {y : W → ℝ}

theorem Lift.square (hx : Lift x) : Lift (fun i => x i ^ 2) := by
  obtain ⟨p,ep⟩ := lift_eval hx (C X - X^2)
  refine ⟨p,ep.trans ?_⟩
  refine prod_congr rfl fun i _ => ?_
  simp [show extend X = X by exact Polynomial.map_X _]

theorem Lift.difference (hx : Lift x) (hy : Lift y) :
    Lift (fun a : V × W => y a.2 - x a.1) := by
  obtain ⟨q,hq⟩ := hy
  obtain ⟨p,ep⟩ := lift_eval hx ((q.map C).comp (C X + X))
  refine ⟨p,ep.trans ?_⟩
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  have h : extend.comp C = C.comp (Int.castRingHom ℝ) := Subsingleton.elim _ _
  rw [Polynomial.map_comp, Polynomial.map_map,h,← Polynomial.map_map,hq,Polynomial.map_prod,
    eval_comp,eval_prod]
  refine prod_congr rfl fun j _ => ?_
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Polynomial.map_add,eval_add,
    eval_sub,eval_C,eval_X,map_sub,show extend X = X by exact Polynomial.map_X _]
  ring

/-! In the following sums zero differences have log zero. -/

theorem Lift.log_sum (hx : Lift x) : 0 ≤ ∑ i, log |x i| := by
  obtain ⟨p,hp⟩ := hx
  have nn := log_nonneg (Kernel.nonzero_product x hp)
  have nz : ∀ i ∈ univ.filter (fun i => x i ≠ 0), |x i| ≠ 0 :=
    fun i hi => abs_ne_zero.mpr (mem_filter.mp hi).2
  rw [log_prod nz,sum_filter] at nn
  refine nn.trans_eq (sum_congr rfl fun i _ => ?_)
  by_cases h : x i = 0 <;> simp [h]

theorem Lift.log_differences (hx : Lift x) :
    0 ≤ ∑ i, ∑ j, log |x i - x j| := by
  have h := (hx.difference hx).log_sum
  rw [Fintype.sum_prod_type] at h
  rw [sum_comm]
  exact h

theorem Lift.log_squares (hx : Lift x) :
    0 ≤ ∑ i, ∑ j, log |x i ^ 2 - x j ^ 2| :=
  hx.square.log_differences

theorem log_spectrum [DecidableEq V] {A : Matrix V V ℝ} (h : A.IsHermitian)
    (integ : ∀ i j, ∃ n : ℤ, A i j = (n:ℝ)) :
    0 ≤ ∑ i, ∑ j, log |h.eigenvalues i - h.eigenvalues j| := by
  obtain ⟨q,hq⟩ := Kernel.map_charpoly integ
  exact Lift.log_differences ⟨q,hq.trans h.charpoly_eq⟩

/-! Each root and its negative account for at most two excluded slots. -/

theorem point_bound (x y v : ℝ) :
    1 + 2 * log |x^2 - y^2| ≤
      2*(x^2-v)^2 + 2*(y^2-v)^2 + (if y = x then 1 else 0) +
        (if y = -x then 1 else 0) := by
  by_cases h : x^2 = y^2
  · rw [h,sub_self,abs_zero,log_zero]
    have eq := sq_eq_sq_iff_eq_or_eq_neg.mp h.symm
    split_ifs <;> first | tauto | linarith [sq_nonneg (y^2-v)]
  have hp : 0 < |x^2-y^2| := abs_pos.mpr (sub_ne_zero.mpr h)
  have b := log_le_sub_one_of_pos (sq_pos_of_pos hp)
  rw [log_pow,sq_abs] at b
  norm_num only [Nat.cast_ofNat] at b
  split_ifs <;> nlinarith [sq_nonneg (x^2+y^2-2*v)]

theorem row_bound (S : Finset ℝ) (x v : ℝ) :
    (S.card : ℝ) + 2 * ∑ y ∈ S, log |x^2-y^2| ≤
    S.card * (2*(x^2-v)^2) + 2 * (∑ y ∈ S, (y^2-v)^2) + 2 := by
  have a := sum_le_sum (s := S) (fun y _ => point_bound x y v)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum,
    sum_ite_eq'] at a
  split_ifs at a <;> linarith

theorem spread {S : Finset ℝ} (hc : 3 ≤ S.card)
    (h : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, log |x^2-y^2|) (v : ℝ) :
    (S.card:ℝ) ≤ 12 * ∑ x ∈ S, (x^2-v)^2 := by
  have a := sum_le_sum (s := S) (fun x _ => row_bound S x v)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at a
  have hs : 3 ≤ (S.card : ℝ) := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card by linarith)
  nlinarith

variable {p : ℤ[X]} {S : Finset ℝ}

theorem roots_lift (h : Factor.Record p S) : Lift (fun i : S => (i:ℝ)) := by
  refine ⟨p,?_⟩
  have e := h.splits.eq_prod_roots_of_monic (h.monic.map _)
  rw [h.roots] at e
  rw [prod_coe_sort S (fun x => X - C x)]
  exact e

theorem logs (h : Factor.Record p S) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, log |x^2-y^2| := by
  have eq := (roots_lift h).log_squares
  have rows (x : ℝ) : (∑ y : S, log |x^2-(y:ℝ)^2|) =
      ∑ y ∈ S, log |x^2-y^2| := sum_coe_sort S (fun y => log |x^2-y^2|)
  simp_rw [rows] at eq
  rw [sum_coe_sort S (fun x => ∑ y ∈ S, log |x^2-y^2|)] at eq
  exact eq

theorem opposite {x y : ℝ} (h : Factor.Record p {x,y}) (hne : x ≠ y)
    (he : x^2 = y^2) : ∃ m : ℤ, x^2 = (m:ℝ) := by
  have e := h.splits.eval_eq_prod_roots_of_monic (h.monic.map _) 0
  rw [← coeff_zero_eq_eval_zero,coeff_map,h.roots] at e
  change (p.coeff 0:ℝ) = ∏ t ∈ ({x,y} : Finset ℝ), (0-t) at e
  rw [prod_pair hne] at e
  have a := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hne
  refine ⟨-p.coeff 0,?_⟩
  rw [Int.cast_neg,e,a]
  ring

theorem pair_bound {x y : ℝ} (ne : x^2 ≠ y^2) (nonneg : 0 ≤ log |x^2-y^2|) (v : ℝ) :
    2 ≤ 12 * ((x^2-v)^2 + (y^2-v)^2) := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr ne)
  have a := log_le_sub_one_of_pos (sq_pos_of_pos hp)
  rw [log_pow,sq_abs] at a
  norm_num only [Nat.cast_ofNat] at a
  nlinarith [sq_nonneg (x^2+y^2-2*v)]

theorem alternatives {p : Polynomial ℤ} {S : Finset ℝ} (h : Factor.Record p S) :
    (∀ x ∈ S, ∃ m : ℤ, x^2 = (m:ℝ)) ∨
    ∀ v : ℝ, (S.card : ℝ) ≤ 12 * ∑ x ∈ S, (x^2-v)^2 := by
  have e := logs h
  by_cases large : 3 ≤ S.card
  · exact Or.inr (spread large e)
  have hpos := card_pos.mpr h.valid.nonempty
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with one|two
  · obtain ⟨x,rfl⟩ := card_eq_one.mp one
    obtain ⟨m,hm⟩ := h.valid.trace
    rw [sum_singleton] at hm
    left
    intro y hy
    refine ⟨m^2,?_⟩
    rw [mem_singleton.mp hy,hm,Int.cast_pow]
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
  by_cases same : x^2 = y^2
  · obtain ⟨m,hm⟩ := opposite h ne same
    left
    intro a ha
    refine ⟨m,?_⟩
    rcases mem_insert.mp ha with rfl|ha
    · exact hm
    · rw [mem_singleton.mp ha,← same,hm]
  simp only [sum_pair ne,sub_self,abs_zero,log_zero,abs_sub_comm (y^2) (x^2)] at e
  right
  intro v
  rw [two,sum_pair ne]
  norm_num
  exact pair_bound same (by linarith) v

end
end MooreGap.Cage.Delta

/-! A quantitative obstruction to nearly constant multiplicities within one
irreducible factor. The only exceptional factors consist of roots whose
squares are integers. -/

namespace MooreGap.Cage.Delta
open Finset
noncomputable section

def density (z x : ℝ) : ℝ := (z+1)*(4*z-x^2) / (2*((z+1)^2-x^2))

def loss (z c : ℝ) : ℝ := (2*(z+1)^4) / (c*(z+1)*(z-1)^2)

variable {z c x y : ℝ}

theorem loss_pos (hz : 2 ≤ z) (hc : 0 < c) : 0 < loss z c := by
  have : 0 < z-1 := by linarith
  unfold loss
  positivity

theorem inverse_bound (hz : 2 ≤ z) (hc : 0 < c)
    (hx : x^2 < (z+1)^2) (hy : y^2 < (z+1)^2) :
    |x^2-y^2| ≤ loss z c * |c*density z x - c*density z y| := by
  have hp := sub_pos.mpr hx
  have hq := sub_pos.mpr hy
  have ht : 0 < z-1 := by linarith
  have A : 0 < c*(z+1)*(z-1)^2 := by positivity
  have eq : c*(z+1)*(z-1)^2*(x^2-y^2) =
      2*((z+1)^2-x^2)*((z+1)^2-y^2)*(c*density z y-c*density z x) := by
    unfold density
    field_simp
    ring
  have b := congrArg abs eq
  rw [abs_mul,abs_of_pos A,abs_mul,abs_of_pos (by positivity :
    0 < 2*((z+1)^2-x^2)*((z+1)^2-y^2)),abs_sub_comm (c*density z y)] at b
  have le : 2*((z+1)^2-x^2)*((z+1)^2-y^2) ≤ 2*(z+1)^4 := by
    calc
      _ ≤ 2*(z+1)^2*(z+1)^2 := by
        gcongr <;> nlinarith
      _ = _ := by ring
  unfold loss
  rw [div_mul_eq_mul_div,le_div_iff₀ A,mul_comm |x^2-y^2|,b]
  exact mul_le_mul_of_nonneg_right le (abs_nonneg _)

theorem rigidity {p : Polynomial ℤ} {S : Finset ℝ} (h : Factor.Record p S)
    (hz : 2 ≤ z) (hc : 0 < c) (hb : ∀ x ∈ S, x^2 < (z+1)^2) (m : ℝ) :
    (∀ x ∈ S, ∃ r : ℤ, x^2 = (r:ℝ)) ∨
    (S.card:ℝ) ≤ 12 * (2 * loss z c)^2 * ∑ x ∈ S, (c*density z x-m)^2 := by
  rcases alternatives h with a|a
  · exact Or.inl a
  right
  obtain ⟨y,hy,hmin⟩ := S.exists_min_image (fun x => |c*density z x-m|) h.valid.nonempty
  rw [mul_assoc, Finset.mul_sum]
  refine (a (y^2)).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) (by norm_num))
  rw [← mul_pow]
  apply sq_le_sq.mpr
  rw [abs_mul, abs_of_pos (mul_pos (by norm_num) (loss_pos hz hc))]
  refine (inverse_bound hz hc (hb x hx) (hb y hy)).trans ?_
  have b := abs_sub_le (c*density z x) m (c*density z y)
  rw [abs_sub_comm m] at b
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [hmin x hx]) (loss_pos hz hc).le

end
end MooreGap.Cage.Delta

/-! Conjugates have the same multiplicity in the ambient spectrum. A rational
polynomial test selects all or none of a factor, even for repeated factors. -/
namespace MooreGap.Cage.Delta
open Polynomial Finset
noncomputable section

variable {p : ℤ[X]} {S : Finset ℝ} {x y : ℝ}

theorem test_iff (h : Factor.Record p S) (hx : x ∈ S) (hy : y ∈ S) (q : ℚ[X]) :
    aeval x q = 0 ↔ aeval y q = 0 := by
  rcases Det.dichotomy h q with no|yes
  · exact iff_of_false (no x hx) (no y hy)
  · exact iff_of_true (yes x hx) (yes y hy)

theorem mem_of_test (h : Factor.Record p S) :
    aeval x (p.map (Int.castRingHom ℚ)) = 0 ↔ x ∈ S := by
  refine ⟨fun hx => ?_, Det.root_rat h⟩
  rw [← eval_map_algebraMap,Polynomial.map_map,show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) =
    Int.castRingHom ℝ from Subsingleton.elim _ _] at hx
  have hm := (mem_roots (h.monic.map (Int.castRingHom ℝ)).ne_zero).mpr
    (show (p.map (Int.castRingHom ℝ)).IsRoot x from hx)
  rw [h.roots] at hm
  exact hm

theorem count_one_factor (h : Factor.Record p S) (hx : x ∈ S) (hy : y ∈ S)
    {q : ℤ[X]} {R : Finset ℝ} (k : Factor.Record q R) :
    R.val.count x = R.val.count y := by
  have eq : x ∈ R ↔ y ∈ R :=
    (mem_of_test k).symm.trans ((test_iff h hx hy _).trans (mem_of_test k))
  by_cases a : x ∈ R
  · rw [Multiset.count_eq_one_of_mem R.nodup a,
      Multiset.count_eq_one_of_mem R.nodup (eq.mp a)]
  rw [Multiset.count_eq_zero_of_notMem (show x ∉ R.val from a),
    Multiset.count_eq_zero_of_notMem (show y ∉ R.val from mt eq.mpr a)]

theorem conjugate_count (h : Factor.Record p S) (hx : x ∈ S) (hy : y ∈ S)
    (T : Multiset (ℤ[X] × Finset ℝ)) (k : ∀ r ∈ T, Factor.Record r.1 r.2) :
    let L := (T.map fun r => r.2.val).sum
    L.count x = L.count y := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons r T ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.count_add]
    exact congrArg₂ (· + ·) (count_one_factor h hx hy (k r (by simp)))
      (ih fun a ha => k a (Multiset.mem_cons_of_mem ha))

def selected (q : ℚ[X]) (x : ℝ) : Prop :=
  aeval x q = 0 ∧ ¬ ∃ r : ℤ, x^2 = (r:ℝ)

open scoped Classical in
def cost (q : ℚ[X]) (z c : ℝ) (m : ℝ → ℝ) (x : ℝ) :=
  if aeval x q = 0 then (c*density z x-m x)^2 else 0

open scoped Classical in
theorem factor_control (h : Factor.Record p S) {z c : ℝ} (hz : 2 ≤ z)
    (hc : 0 < c) (hb : ∀ x ∈ S, x^2 ≤ (z+1)^2) (q : ℚ[X]) (m : ℝ → ℝ)
    (same : ∀ x ∈ S, ∀ y ∈ S, m x = m y) (hd : ∃ r : ℤ, (z+1)^2 = (r:ℝ)) :
    (∑ x ∈ S, if selected q x then (1:ℝ) else 0) ≤
        12 * (2 * loss z c)^2 * ∑ x ∈ S, cost q z c m x := by
  have pos : ∀ x, 0 ≤ cost q z c m x := by
    intro x
    unfold cost
    split <;> positivity
  by_cases any : ∃ x ∈ S, selected q x
  · obtain ⟨x,hx,eq,hn⟩ := any
    have all (y) (hy : y ∈ S) : aeval y q = 0 := (test_iff h hx hy q).mp eq
    have strict (y) (hy : y ∈ S) : y^2 < (z+1)^2 := by
      apply lt_of_le_of_ne (hb y hy)
      intro e
      obtain ⟨r,hr⟩ := hd
      have test (w : ℝ) : aeval w (X^2 - C (r:ℚ)) = 0 ↔ w^2 = (r:ℝ) := by
        simp [sub_eq_zero]
      exact hn ⟨r,(test x).mp ((test_iff h hx hy _).mpr ((test y).mpr (e.trans hr)))⟩
    refine le_trans (b := ∑ _ ∈ S, (1:ℝ)) (sum_le_sum fun y _ => by split <;> norm_num) ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    have est := (rigidity h hz hc strict (m x)).resolve_left (fun alg => hn (alg x hx))
    refine est.trans_eq ?_
    congr 1
    exact sum_congr rfl fun y hy => by rw [cost,ite_eq_left (all y hy),same y hy x hx]
  · rw [sum_eq_zero fun x hx => ite_eq_right fun a => any ⟨x,hx,a⟩]
    exact mul_nonneg (by positivity) (sum_nonneg fun x _ => pos x)

end
end MooreGap.Cage.Delta

namespace MooreGap.Cage.Delta
open Polynomial Finset
noncomputable section
open scoped Classical

theorem over_factors (T : Multiset (ℤ[X] × Finset ℝ))
    (recOK : ∀ r ∈ T, Factor.Record r.1 r.2) {z c : ℝ} (hz : 2 ≤ z) (hc : 0 < c)
    (hd : ∃ r : ℤ, (z+1)^2 = (r:ℝ)) (q : ℚ[X]) (m : ℝ → ℝ)
    (hb : ∀ x ∈ (T.map fun r => r.2.val).sum, x^2 ≤ (z+1)^2)
    (same : ∀ r ∈ T, ∀ x ∈ r.2, ∀ y ∈ r.2, m x = m y) :
    let L := (T.map fun r => r.2.val).sum
    (L.map fun x => if selected q x then (1:ℝ) else 0).sum ≤
        12 * (2 * loss z c)^2 * (L.map (cost q z c m)).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons r T ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.mem_add] at hb
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,Multiset.sum_add,mul_add]
    have step := factor_control (recOK r (by simp)) hz hc
      (fun x h => hb x (Or.inl h)) q m (same r (by simp)) hd
    exact add_le_add step (ih (fun a ha => recOK a (Multiset.mem_cons_of_mem ha))
      (fun x h => hb x (Or.inr h)) (fun a ha => same a (Multiset.mem_cons_of_mem ha)))

/-- A uniform mean-square approximation of the multiplicities by the tree
density forces exact polynomial incidences to concentrate on the finite
set of numbers with integral squares. -/
theorem incidence {V : Type} [Fintype V] (x : V → ℝ)
    {p : ℤ[X]} (mon : p.Monic) (sp : (p.map (Int.castRingHom ℝ)).Splits)
    (roots : (p.map (Int.castRingHom ℝ)).roots = univ.val.map x)
    {z c : ℝ} (hz : 2 ≤ z) (hc : 0 < c) (hd : ∃ r : ℤ, (z+1)^2 = (r:ℝ))
    (hb : ∀ i, x i ^ 2 ≤ (z+1)^2) (q : ℚ[X]) (scale : ℕ → ℝ) :
    let m := fun t => scale ((univ.val.map x).count t)
    (∑ i, if selected q (x i) then (1:ℝ) else 0) ≤
        12 * (2 * loss z c)^2 * ∑ i, cost q z c m (x i) := by
  obtain ⟨T,hT,_,eq⟩ := Factor.decompose mon sp
  rw [roots] at eq
  let m := fun t => scale ((univ.val.map x).count t)
  have hb' : ∀ t ∈ (T.map fun r => r.2.val).sum, t^2 ≤ (z+1)^2 := by
    rw [← eq]
    intro t ht
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ht
    exact hb i
  have same : ∀ r ∈ T, ∀ a ∈ r.2, ∀ b ∈ r.2, m a = m b := by
    intro r hr a ha b hb
    unfold m
    rw [eq,conjugate_count (hT r hr) ha hb T hT]
  have h := over_factors T hT hz hc hd q m hb' same
  simp only [← eq,Multiset.map_map] at h
  exact h

end
end MooreGap.Cage.Delta

namespace MooreGap.Cage.Delta
open Polynomial Finset
noncomputable section
open scoped Classical

def exceptional (d : ℕ) : Finset ℝ :=
  (range (d^2+1)).image (fun n : ℕ => Real.sqrt (n:ℝ)) ∪
  (range (d^2+1)).image (fun n : ℕ => -Real.sqrt (n:ℝ))

theorem mem_exceptional {x : ℝ} {d : ℕ} (hx : x^2 ≤ (d:ℝ)^2)
    {r : ℤ} (hr : x^2 = (r:ℝ)) : x ∈ exceptional d := by
  have hp : 0 ≤ r := by
    have : (0:ℝ) ≤ (r:ℝ) := hr ▸ sq_nonneg x
    exact_mod_cast this
  have hl : r ≤ (d:ℤ)^2 := by
    rw [hr] at hx
    exact_mod_cast hx
  have le : r.toNat ≤ d^2 := by
    norm_cast at hl
    omega
  have hn := mem_range.mpr (Nat.lt_succ_of_le le)
  have eq : Real.sqrt (r.toNat:ℝ) = |x| := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hp,← hr,Real.sqrt_sq_eq_abs]
  apply mem_union.mpr
  rcases le_total 0 x with pos|neg
  · exact Or.inl (mem_image.mpr ⟨_,hn,eq.trans (abs_of_nonneg pos)⟩)
  · exact Or.inr (mem_image.mpr ⟨_,hn,by rw [eq,abs_of_nonpos neg,neg_neg]⟩)

theorem exc_size (d : ℕ) : (exceptional d).card ≤ 2*(d^2+1) := by
  rw [two_mul]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
    exact card_image_le.trans (card_range _).le

variable {V : Type} [Fintype V]

theorem total_cost (x : V → ℝ) (d : ℕ) (hb : ∀ i, x i ^ 2 ≤ (d:ℝ)^2)
    (q : ℚ[X]) {K : ℝ} (hn : 0 ≤ K)
    (hm : ∀ y, (∑ i, if x i = y then (1:ℝ) else 0) ≤ K) :
    (∑ i, if aeval (x i) q = 0 then (1:ℝ) else 0) ≤
    (∑ i, if selected q (x i) then (1:ℝ) else 0) + 2*((d:ℝ)^2+1)*K := by
  let f (i : V) (y : ℝ) := if x i = y then (1:ℝ) else 0
  have hp (i : V) : 0 ≤ ∑ y ∈ exceptional d, f i y :=
    sum_nonneg fun y _ => by unfold f; split <;> norm_num
  have b : (∑ i, ∑ y ∈ exceptional d, f i y) ≤ 2*((d:ℝ)^2+1)*K := by
    rw [sum_comm]
    refine (sum_le_sum (fun y _ => hm y)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast exc_size d) hn
  apply le_trans _ (add_le_add_right b _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases a : aeval (x i) q = 0
  · rw [ite_eq_left a]
    by_cases h : selected q (x i)
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (hp i)
    rw [ite_eq_right h,zero_add]
    have r : ∃ m : ℤ, x i ^ 2 = (m:ℝ) := by
      by_contra e
      exact h ⟨a,e⟩
    obtain ⟨m,hm'⟩ := r
    have hi := mem_exceptional (hb i) hm'
    simp [f,sum_ite_eq,hi]
  rw [ite_eq_right a]
  exact add_nonneg (by split <;> norm_num) (hp i)

end
end MooreGap.Cage.Delta

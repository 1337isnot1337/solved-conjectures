import Conjectures.ChenDiameterConjecture.Iteration
import Conjectures.ChenDiameterConjecture.TwoDegrees

/-!
# Commutation of ball and sphere averages

Sphere sums satisfy a three-term recurrence below the girth. On a regular graph they are
polynomials in the adjacency operator, so ball averages commute with the walk. On a graph with two
degrees the sums over spheres of even radius commute with each other.
-/

namespace ChenDiameterConjecture

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- The sum of `f` over the sphere of radius `i`. -/
noncomputable def sphSum (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) (f : V → ℝ) : V → ℝ :=
  fun x => ∑ u ∈ sph G x i, f u

/-- The sum of `f` over the neighbours. -/
noncomputable def adjSum (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) : V → ℝ :=
  fun x => ∑ y ∈ G.neighborFinset x, f y

/-- A function that takes the same value at vertices with a common neighbour. -/
def ParityFun (G : SimpleGraph V) (φ : V → ℝ) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj v w → φ u = φ w

theorem sphSum_sub (i : ℕ) (f g : V → ℝ) : sphSum G i (f - g) = sphSum G i f - sphSum G i g := by
  funext x; simp [sphSum]

theorem adjSum_sub (f g : V → ℝ) : adjSum G (f - g) = adjSum G f - adjSum G g := by
  funext x; simp [adjSum]

theorem sphSum_zero (hc : G.Connected) (f : V → ℝ) : sphSum G 0 f = f := by
  funext x
  have : sph G x 0 = {x} := by
    ext u; rw [mem_sph hc, hc.dist_eq_zero_iff, mem_singleton, eq_comm]
  rw [sphSum, this, sum_singleton]

theorem sphSum_one (hc : G.Connected) (f : V → ℝ) : sphSum G 1 f = adjSum G f := by
  funext x
  have : sph G x 1 = G.neighborFinset x := by
    ext u; rw [mem_sph hc, dist_eq_one_iff_adj, mem_neighborFinset]
  rw [sphSum, this, adjSum]

omit [G.LocallyFinite] in
theorem ParityFun.even (hφ : ParityFun G φ) (hc : G.Connected) {x u : V} {j : ℕ}
    (h : G.dist x u = 2 * j) : φ u = φ x := by
  induction j generalizing u with
  | zero => rw [mul_zero, hc.dist_eq_zero_iff] at h; rw [h]
  | succ j ih =>
    obtain ⟨p, hp, hpd⟩ := exists_parent hc (x := x) (u := u) (by omega)
    obtain ⟨p', hp', hpd'⟩ := exists_parent hc (x := x) (u := p) (by omega)
    rw [hφ u p p' hp hp', ih (by omega)]

theorem sphSum_parity (hc : G.Connected) {φ : V → ℝ} (hφ : ParityFun G φ) (j : ℕ) (f : V → ℝ) :
    sphSum G (2 * j) (φ * f) = φ * sphSum G (2 * j) f := by
  funext x
  rw [Pi.mul_apply, sphSum, sphSum, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [Pi.mul_apply, hφ.even hc ((mem_sph hc).mp hu)]

/-- The coefficient in the recurrence. -/
noncomputable def recCoeff (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) : V → ℝ :=
  fun x => if i = 1 then (G.degree x : ℝ) else G.degree x - 1

namespace Core

variable {t c a : ℕ} (C : Core G t c a)
include C

/-- The three-term recurrence for sphere sums below the girth. -/
theorem sphSum_succ {i : ℕ} (h1 : 1 ≤ i) (hi : i < t) (f : V → ℝ) :
    sphSum G (i + 1) f = adjSum G (sphSum G i f) - recCoeff G i * sphSum G (i - 1) f := by
  have hcn := C.connected
  funext x
  rw [Pi.sub_apply, Pi.mul_apply]
  simp only [adjSum, sphSum]
  have h2 : ∀ y ∈ G.neighborFinset x, ∑ u ∈ sph G y i, f u =
      ∑ u ∈ branch G y x i, f u + ∑ u ∈ branch G x y (i + 1), f u := fun y hy =>
    C.sph_split ((mem_neighborFinset _ _ _).mp hy).symm hi f
  have h3 : ∑ y ∈ G.neighborFinset x, ∑ u ∈ branch G x y (i + 1), f u =
      ∑ u ∈ sph G x (i + 1), f u := by
    rw [sum_comm' (t' := sph G x (i + 1)) (s' := fun u => {y ∈ G.neighborFinset x | G.dist u y = i})
      (by
        intro y u
        have h5 : G.dist u y = G.dist y u := SimpleGraph.dist_comm
        simp only [mem_branch hcn, mem_filter, mem_sph hcn, h5]
        grind)]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_sph hcn, SimpleGraph.dist_comm] at hu
    rw [sum_const, C.card_parents hi hu, one_smul]
  have h4 : ∑ y ∈ G.neighborFinset x, ∑ u ∈ branch G y x i, f u =
      recCoeff G i x * ∑ u ∈ sph G x (i - 1), f u := by
    rw [sum_comm' (t' := sph G x (i - 1)) (s' := fun u => {y ∈ G.neighborFinset x | G.dist u y = i})
      (by
        intro y u
        have h5 : G.dist u y = G.dist y u := SimpleGraph.dist_comm
        simp only [mem_branch hcn, mem_filter, mem_sph hcn, h5]
        grind),
      mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_sph hcn] at hu
    rw [sum_const, nsmul_eq_mul, recCoeff]
    congr 1
    split_ifs with h5
    · subst h5
      rw [Nat.sub_self, hcn.dist_eq_zero_iff] at hu
      subst hu
      rw [filter_true_of_mem fun y hy => dist_eq_one_iff_adj.mpr ((mem_neighborFinset _ _ _).mp hy),
        card_neighborFinset_eq_degree]
    · rw [SimpleGraph.dist_comm] at hu
      have h6 := C.card_children' (x := u) (u := x) (i := i - 1) (by omega) (by omega) hu
      have h7 := C.card_children (x := u) (u := x) (by omega) (by omega)
      rw [show i - 1 + 1 = i by omega] at h6
      rw [h6, Nat.cast_sub (by omega), Nat.cast_one]
  rw [sum_congr rfl h2, sum_add_distrib, h3, h4]
  ring

/-! ### Regular graphs -/

theorem sphSum_adjSum {k : ℕ} (hr : ∀ v, G.degree v = k) (i : ℕ) (hi : i ≤ t) (f : V → ℝ) :
    sphSum G i (adjSum G f) = adjSum G (sphSum G i f) := by
  have hcn := C.connected
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | _ | i
    · rw [sphSum_zero hcn, sphSum_zero hcn]
    · rw [sphSum_one hcn, sphSum_one hcn]
    · have h1 : ∀ g, sphSum G (i + 1 + 1) g = _ := C.sphSum_succ (by omega) (by omega)
      rw [h1, h1, ih (i + 1) (by omega) (by omega), adjSum_sub]
      congr 1
      rw [Nat.add_sub_cancel, ih i (by omega) (by omega)]
      funext x
      rw [Pi.mul_apply]
      simp only [adjSum, mul_sum, Pi.mul_apply, recCoeff, hr]

theorem ballSet_sum (f : V → ℝ) (x : V) :
    ∑ u ∈ ballSet G x t, f u = ∑ i ∈ range (t + 1), sphSum G i f x := by
  have hcn := C.connected
  simp only [sphSum]
  rw [← sum_fiberwise_of_maps_to (s := ballSet G x t) (t := range (t + 1)) (g := fun u => G.dist x u)
    (fun u hu => by rw [mem_ballSet hcn] at hu; rw [mem_range]; omega)]
  refine sum_congr rfl fun i hi => sum_congr ?_ fun _ _ => rfl
  ext u
  rw [mem_range] at hi
  rw [mem_filter, mem_ballSet hcn, mem_sph hcn]; omega

/-- Ball averages commute with the walk on a regular graph. -/
theorem ballAvg_walk {k : ℕ} (hr : ∀ v, G.degree v = k) (hc2 : 2 ≤ c) (f : V → ℝ) :
    ballAvg G t (walk G f) = walk G (ballAvg G t f) := by
  funext x
  have hw : ∀ g : V → ℝ, walk G g = fun y => (k : ℝ)⁻¹ * adjSum G g y := by
    intro g; funext y; rw [walk, hr, adjSum, div_eq_inv_mul]
  have hs : ∀ i, sphSum G i (fun y => (k : ℝ)⁻¹ * adjSum G f y) x =
      (k : ℝ)⁻¹ * sphSum G i (adjSum G f) x := by
    intro i; simp only [sphSum, mul_sum]
  have h1 : ∀ y ∈ G.neighborFinset x, ballAvg G t f y =
      (#(ballSet G x t) : ℝ)⁻¹ * ∑ i ∈ range (t + 1), sphSum G i f y := by
    intro y _; rw [ballAvg, C.card_ball_eq hc2 y x, C.ballSet_sum, div_eq_inv_mul]
  rw [hw, hw, ballAvg, C.ballSet_sum, div_eq_inv_mul]
  simp only [hs]
  rw [sum_congr rfl fun i hi => by
    rw [C.sphSum_adjSum hr i (by rw [mem_range] at hi; omega)]]
  simp only [adjSum]
  rw [sum_congr rfl h1]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring

theorem ballAvg_iterate {k : ℕ} (hr : ∀ v, G.degree v = k) (hc2 : 2 ≤ c) (i : ℕ) (f : V → ℝ) :
    ballAvg G t ((walk G)^[i] f) = (walk G)^[i] (ballAvg G t f) := by
  have h1 : Function.Commute (ballAvg G t) (walk G) := C.ballAvg_walk hr hc2
  exact (h1.iterate_right i) f

/-! ### Two degrees -/

omit C in
/-- The operators to which the recurrence transfers commutation. -/
structure _root_.ChenDiameterConjecture.EvenLike (G : SimpleGraph V) [G.LocallyFinite]
    (X : (V → ℝ) → V → ℝ) : Prop where
  sub : ∀ f g, X (f - g) = X f - X g
  parity : ∀ φ, ParityFun G φ → ∀ f, X (φ * f) = φ * X f
  two : ∀ f, X (adjSum G (adjSum G f)) = adjSum G (adjSum G (X f))

omit C in
/-- The common degree of the neighbours, as an average. -/
noncomputable def _root_.ChenDiameterConjecture.nbrDegree (G : SimpleGraph V) [G.LocallyFinite] :
    V → ℝ := walk G fun y => (G.degree y : ℝ)

omit C in
theorem _root_.ChenDiameterConjecture.nbrDegree_eq (hB : SameDegreeAtTwo G) {x y : V}
    (hxy : G.Adj x y) : nbrDegree G x = G.degree y := by
  have hd : 0 < G.degree x := by
    rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨y, by simpa using hxy⟩
  have hd' : (0 : ℝ) < G.degree x := by exact_mod_cast hd
  rw [nbrDegree, walk, sum_congr rfl fun z hz => by
    rw [hB z x y ((mem_neighborFinset _ _ _).mp hz).symm hxy], sum_const, nsmul_eq_mul,
    card_neighborFinset_eq_degree]
  field_simp

omit C in
theorem _root_.ChenDiameterConjecture.recCoeff_parity (hB : SameDegreeAtTwo G) (i : ℕ) :
    ParityFun G (recCoeff G i) := by
  intro u v w h1 h2
  simp only [recCoeff, hB u v w h1 h2]

theorem evenLike_commute (hB : SameDegreeAtTwo G) {X : (V → ℝ) → V → ℝ} (hX : EvenLike G X)
    (j : ℕ) (hj : 2 * j ≤ t) :
    (∀ f, X (sphSum G (2 * j) f) = sphSum G (2 * j) (X f)) ∧
    (2 * j + 2 ≤ t → ∀ f, X (adjSum G (sphSum G (2 * j + 1) f)) =
      adjSum G (sphSum G (2 * j + 1) (X f))) := by
  have hcn := C.connected
  induction j with
  | zero =>
    refine ⟨fun f => ?_, fun _ f => ?_⟩
    · rw [mul_zero, sphSum_zero hcn, sphSum_zero hcn]
    · rw [mul_zero, zero_add, sphSum_one hcn, sphSum_one hcn, hX.two]
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have ih2 := ih2 (by omega)
    have h1 : ∀ f, sphSum G (2 * (j + 1)) f = adjSum G (sphSum G (2 * j + 1) f) -
        recCoeff G (2 * j + 1) * sphSum G (2 * j) f := fun f =>
      C.sphSum_succ (i := 2 * j + 1) (by omega) (by omega) f
    have h2 : ∀ f, X (sphSum G (2 * (j + 1)) f) = sphSum G (2 * (j + 1)) (X f) := by
      intro f
      rw [h1, h1, hX.sub, ih2, hX.parity _ (recCoeff_parity hB _), ih1]
    refine ⟨h2, fun hj2 f => ?_⟩
    have h3 : ∀ f, adjSum G (sphSum G (2 * (j + 1) + 1) f) =
        adjSum G (adjSum G (sphSum G (2 * (j + 1)) f)) -
          (nbrDegree G - 1) * adjSum G (sphSum G (2 * j + 1) f) := by
      intro f
      rw [C.sphSum_succ (i := 2 * (j + 1)) (by omega) (by omega) f, adjSum_sub]
      congr 1
      funext x
      rw [Pi.mul_apply]
      simp only [adjSum, mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [Pi.mul_apply, recCoeff, ite_eq_right (by omega), Pi.sub_apply, Pi.one_apply,
        nbrDegree_eq hB ((mem_neighborFinset _ _ _).mp hy)]
      rfl
    have h4 : ParityFun G (nbrDegree G - 1) := by
      intro u v w huv hvw
      rw [Pi.sub_apply, Pi.sub_apply, nbrDegree_eq hB huv, nbrDegree_eq hB hvw.symm]
      rfl
    rw [h3, h3, hX.sub, hX.two, h2, hX.parity _ h4, ih2]

omit C in
theorem _root_.ChenDiameterConjecture.adjSum_two_parity {φ : V → ℝ} (hφ : ParityFun G φ)
    (f : V → ℝ) : adjSum G (adjSum G (φ * f)) = φ * adjSum G (adjSum G f) := by
  funext x
  rw [Pi.mul_apply]
  simp only [adjSum, mul_sum]
  refine sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  rw [mem_neighborFinset] at hy hz
  rw [Pi.mul_apply, hφ x y z hy hz]

/-- Sphere sums of even radii commute. -/
theorem sphSum_comm (hB : SameDegreeAtTwo G) {i j : ℕ} (hi : 2 * i ≤ t) (hj : 2 * j ≤ t)
    (f : V → ℝ) :
    sphSum G (2 * i) (sphSum G (2 * j) f) = sphSum G (2 * j) (sphSum G (2 * i) f) := by
  have hQ : EvenLike G fun f => adjSum G (adjSum G f) :=
    ⟨fun f g => by rw [adjSum_sub, adjSum_sub], fun φ hφ f => adjSum_two_parity hφ f,
      fun _ => rfl⟩
  have hX : EvenLike G (sphSum G (2 * i)) :=
    ⟨sphSum_sub _, fun φ hφ f => sphSum_parity C.connected hφ i f,
      fun f => ((C.evenLike_commute hB hQ i hi).1 f).symm⟩
  exact (C.evenLike_commute hB hX j hj).1 f

theorem sphAvg_comm (hB : SameDegreeAtTwo G) {i j : ℕ} (hi : 2 * i ≤ t) (hj : 2 * j ≤ t)
    (f : V → ℝ) :
    sphAvg G (2 * i) (sphAvg G (2 * j) f) = sphAvg G (2 * j) (sphAvg G (2 * i) f) := by
  have hcn := C.connected
  have hw : ∀ i, 2 * i ≤ t → ParityFun G fun x => (#(sph G x (2 * i)) : ℝ)⁻¹ := by
    intro i hi u v w huv hvw
    simp only [C.card_sph hB huv hi, C.card_sph hB hvw.symm hi, hB u v w huv hvw]
  have e : ∀ i g, sphAvg G i g = (fun x => (#(sph G x i) : ℝ)⁻¹) * sphSum G i g := by
    intro i g; funext x; rw [Pi.mul_apply, sphAvg, sphSum, div_eq_inv_mul]
  rw [e (2 * i), e (2 * j) f, e (2 * j) (sphAvg G (2 * i) f), e (2 * i) f,
    sphSum_parity hcn (hw j hj), sphSum_parity hcn (hw i hi), C.sphSum_comm hB hi hj,
    ← mul_assoc, ← mul_assoc, mul_comm (fun x => (#(sph G x (2 * i)) : ℝ)⁻¹)]

end Core

end ChenDiameterConjecture

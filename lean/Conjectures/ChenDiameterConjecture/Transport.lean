import Conjectures.ChenDiameterConjecture.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transport between adjacent balls

The difference of two ball sums at adjacent centres is a sum of differences along edges, equation
(1) of the written proof. The Lipschitz constant therefore contracts by the factor `1 - 1/k` under
averaging over balls of radius `t = s-1`, and the diameter is at most `2tk`.
-/

namespace ChenDiameterConjecture

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- The part `U_{x|y}` of the outer sphere of `x` not reached through the neighbour `y`. -/
noncomputable def outer (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ) (x y : V) : Finset V :=
  {u ∈ sph G x t | t ≤ G.dist y u}

/-- The average of `f` over the closed ball of radius `t`. -/
noncomputable def ballAvg (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ) (f : V → ℝ) (x : V) : ℝ :=
  (∑ u ∈ ballSet G x t, f u) / #(ballSet G x t)

omit [G.LocallyFinite] in
/-- A bound along edges gives a bound proportional to the distance. -/
theorem abs_sub_le_dist (hc : G.Connected) {g : V → ℝ} {L : ℝ}
    (h : ∀ u v, G.Adj u v → |g u - g v| ≤ L) (x y : V) : |g x - g y| ≤ L * G.dist x y := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x y
  rw [← hw]
  clear hw
  induction w with
  | nil => simp
  | @cons u v z huv w ih =>
    have h1 := h u v huv
    have h2 := abs_sub_le (g u) (g v) (g z)
    rw [Walk.length_cons]; push_cast; linarith

theorem mem_outer (hc : G.Connected) {t : ℕ} {x y u : V} :
    u ∈ outer G t x y ↔ G.dist x u = t ∧ t ≤ G.dist y u := by
  rw [outer, mem_filter, mem_sph hc]

theorem card_ballSet_pos (hc : G.Connected) (x : V) (t : ℕ) : 0 < #(ballSet G x t) :=
  card_pos.mpr ⟨x, by rw [mem_ballSet hc, SimpleGraph.dist_self]; exact Nat.zero_le _⟩

namespace Core

variable {t c a : ℕ} (C : Core G t c a)
include C

/-- **Transport.** The identity behind equation (1). -/
theorem transport {x y : V} (hxy : G.Adj x y) (f : V → ℝ) :
    ((c : ℝ) - 1) * (∑ v ∈ outer G t y x, f v - ∑ u ∈ outer G t x y, f u) =
      ∑ u ∈ outer G t x y, ∑ v ∈ G.neighborFinset u with G.dist y v = t ∧ t ≤ G.dist x v,
        (f v - f u) := by
  have hcn := C.connected
  have row : ∀ {x y : V}, G.Adj x y → ∀ g : V → ℝ, ∑ u ∈ outer G t x y,
      ∑ _v ∈ G.neighborFinset u with G.dist y _v = t ∧ t ≤ G.dist x _v, g u =
      ((c : ℝ) - 1) * ∑ u ∈ outer G t x y, g u -
        ((c : ℝ) - a) * ∑ u ∈ outer G t x y with G.dist y u = t, g u := by
    intro x y hxy g
    rw [sum_filter, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_outer hcn] at hu
    have h := C.card_row hxy hu.1 hu.2
    rw [sum_const, nsmul_eq_mul]
    split_ifs with h1
    · rw [ite_eq_left h1] at h
      rw [← h]; push_cast; ring
    · rw [ite_eq_right h1] at h
      rw [← h]; push_cast; ring
  have swap : ∑ u ∈ outer G t x y,
      ∑ v ∈ G.neighborFinset u with G.dist y v = t ∧ t ≤ G.dist x v, f v =
      ∑ v ∈ outer G t y x, ∑ _u ∈ G.neighborFinset v with G.dist x _u = t ∧ t ≤ G.dist y _u, f v := by
    refine sum_comm' fun u v => ?_
    simp only [mem_outer hcn, mem_filter, mem_neighborFinset, G.adj_comm u v]
    tauto
  have same : ({u ∈ outer G t x y | G.dist y u = t} : Finset V) =
      {u ∈ outer G t y x | G.dist x u = t} := by
    ext u
    simp only [mem_outer hcn, mem_filter]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h3, h1.ge⟩, h1⟩
  simp only [sum_sub_distrib]
  rw [swap, row hxy, row hxy.symm, same]
  ring

theorem card_outer_eq (hc2 : 2 ≤ c) {x y : V} (hxy : G.Adj x y) :
    #(outer G t x y) = #(outer G t y x) := by
  have h := C.transport hxy fun _ => 1
  simp only [sub_self, sum_const_zero, sum_const, nsmul_eq_mul, mul_one] at h
  have h2 : (c : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc2
    linarith
  have h3 := (mul_eq_zero.mp h).resolve_left h2
  have h4 : (#(outer G t y x) : ℝ) = #(outer G t x y) := by linarith
  exact_mod_cast h4.symm

/-- The part common to the two balls after removing the two outer sets. -/
theorem ball_split (x y : V) (f : V → ℝ) :
    ∑ u ∈ ballSet G x t, f u = ∑ u ∈ outer G t x y, f u +
      ∑ u ∈ ballSet G x t with G.dist x u < t ∨ G.dist y u < t, f u := by
  rw [← sum_filter_not_add_sum_filter (ballSet G x t) (fun u => G.dist x u < t ∨ G.dist y u < t)]
  congr 2
  ext u
  simp only [mem_filter, mem_outer C.connected, mem_ballSet C.connected]
  omega

theorem ball_common {x y : V} (hxy : G.Adj x y) :
    ({u ∈ ballSet G x t | G.dist x u < t ∨ G.dist y u < t} : Finset V) =
      {u ∈ ballSet G y t | G.dist y u < t ∨ G.dist x u < t} := by
  ext u
  simp only [mem_filter, mem_ballSet C.connected]
  have := C.step' hxy u
  omega

/-- The difference of ball sums is the difference over the two outer sets. -/
theorem ball_sub {x y : V} (hxy : G.Adj x y) (f : V → ℝ) :
    ∑ u ∈ ballSet G y t, f u - ∑ u ∈ ballSet G x t, f u =
      ∑ v ∈ outer G t y x, f v - ∑ u ∈ outer G t x y, f u := by
  rw [C.ball_split x y, C.ball_split y x, C.ball_common hxy]
  ring

theorem card_ball_adj (hc2 : 2 ≤ c) {x y : V} (hxy : G.Adj x y) :
    #(ballSet G x t) = #(ballSet G y t) := by
  have h := C.ball_sub hxy fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, C.card_outer_eq hc2 hxy, sub_self] at h
  have h4 : (#(ballSet G y t) : ℝ) = #(ballSet G x t) := by linarith
  exact_mod_cast h4.symm

/-- All balls of radius `t` have the same size. -/
theorem card_ball_eq (hc2 : 2 ≤ c) (x y : V) : #(ballSet G x t) = #(ballSet G y t) := by
  obtain ⟨w⟩ := C.connected.preconnected x y
  induction w with
  | nil => rfl
  | cons h _ ih => exact (C.card_ball_adj hc2 h).trans ih

/-- The form of the ball-size bound `b ≥ n + n/(k-1)` without division. -/
theorem card_outer_le {k : ℕ} (hk : ∀ v, G.degree v ≤ k) {x y : V} (hxy : G.Adj x y) :
    #(outer G t x y) ≤ (k - 1) * (#(ballSet G x t) - #(outer G t x y)) := by
  have ht := C.pos
  have hcn := C.connected
  have hcard : #(ballSet G x t) - #(outer G t x y) =
      #{u ∈ ballSet G x t | G.dist x u < t ∨ G.dist y u < t} := by
    have h := C.ball_split x y fun _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    have h' : #(ballSet G x t) = #(outer G t x y) +
      #{u ∈ ballSet G x t | G.dist x u < t ∨ G.dist y u < t} := by exact_mod_cast h
    omega
  rw [hcard]
  have hp : ∀ u ∈ outer G t x y, ∃ p, G.Adj u p ∧ G.dist x p + 1 = t := by
    intro u hu
    rw [mem_outer hcn] at hu
    obtain ⟨p, h1, h2⟩ := exists_parent hcn (x := x) (u := u) (by omega)
    exact ⟨p, h1, by omega⟩
  choose! par hpar using hp
  refine card_le_mul_card_image_of_maps_to (f := par) ?_ _ ?_
  · intro u hu
    have := (hpar u hu).2
    rw [mem_filter, mem_ballSet hcn]
    omega
  · intro p hp
    by_cases hne : ({u ∈ outer G t x y | par u = p} : Finset V) = ∅
    · rw [hne]; simp
    obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hne
    rw [mem_filter] at hu
    have hpd := (hpar u hu.1).2
    rw [hu.2] at hpd
    -- one neighbour of `p` is not a child in the outer set
    have hq : ∃ q ∈ G.neighborFinset p, q ∉ outer G t x y := by
      by_cases h1 : G.dist x p = 0
      · rw [hcn.dist_eq_zero_iff] at h1
        subst h1
        refine ⟨y, by simpa using hxy, ?_⟩
        rw [mem_outer hcn, SimpleGraph.dist_self]; omega
      · obtain ⟨q, h2, h3⟩ := exists_parent hcn (x := x) (u := p) (by omega)
        refine ⟨q, by simpa using h2, ?_⟩
        rw [mem_outer hcn]; omega
    obtain ⟨q, hq, hq'⟩ := hq
    have hsub : ({u ∈ outer G t x y | par u = p} : Finset V) ⊆ (G.neighborFinset p).erase q := by
      intro v hv
      rw [mem_filter] at hv
      rw [mem_erase, mem_neighborFinset]
      refine ⟨by rintro rfl; exact hq' hv.1, ?_⟩
      have := (hpar v hv.1).1
      rw [hv.2] at this
      exact this.symm
    have h4 := card_le_card hsub
    have h5 := card_erase_add_one hq
    rw [card_neighborFinset_eq_degree] at h5
    have := hk p
    omega

/-- **Contraction of the edge Lipschitz constant** by the factor `1 - 1/k`. -/
theorem ballAvg_contract {k : ℕ} (hk : ∀ v, G.degree v ≤ k) (hc2 : 2 ≤ c) (hac : a ≤ c)
    {f : V → ℝ} {L : ℝ} (hf : ∀ u v, G.Adj u v → |f u - f v| ≤ L) {x y : V} (hxy : G.Adj x y) :
    |ballAvg G t f x - ballAvg G t f y| ≤ (1 - 1 / k) * L := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hf x y hxy)
  have hcn := C.connected
  have hk1 : 1 ≤ k := le_trans (by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨y, by simpa using hxy⟩) (hk x)
  have hb := card_ballSet_pos hcn x t
  have hn := C.card_outer_le hk hxy
  have hle : #(outer G t x y) ≤ #(ballSet G x t) := by
    refine card_le_card fun u hu => ?_
    rw [mem_outer hcn] at hu
    rw [mem_ballSet hcn]; omega
  have hsum : |∑ v ∈ outer G t y x, f v - ∑ u ∈ outer G t x y, f u| ≤ #(outer G t x y) * L := by
    have h1 : (1 : ℝ) ≤ (c : ℝ) - 1 := by
      have : (2 : ℝ) ≤ c := by exact_mod_cast hc2
      linarith
    have h2 : ((c : ℝ) - 1) * |∑ v ∈ outer G t y x, f v - ∑ u ∈ outer G t x y, f u| ≤
        ((c : ℝ) - 1) * (#(outer G t x y) * L) := by
      rw [← abs_of_pos (by linarith : (0 : ℝ) < (c : ℝ) - 1), ← abs_mul, C.transport hxy,
        abs_of_pos (by linarith : (0 : ℝ) < (c : ℝ) - 1)]
      calc _ ≤ ∑ _u ∈ outer G t x y, ((c : ℝ) - 1) * L := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
            refine (abs_sum_le_sum_abs _ _).trans ?_
            rw [mem_outer hcn] at hu
            have hr := C.card_row hxy hu.1 hu.2
            have hr' : #{v ∈ G.neighborFinset u | G.dist y v = t ∧ t ≤ G.dist x v} + 1 ≤ c := by
              rw [hr]; split_ifs <;> omega
            have hr2 : (#{v ∈ G.neighborFinset u | G.dist y v = t ∧ t ≤ G.dist x v} : ℝ) ≤
                (c : ℝ) - 1 := by
              have : (#{v ∈ G.neighborFinset u | G.dist y v = t ∧ t ≤ G.dist x v} : ℝ) + 1 ≤ c := by
                exact_mod_cast hr'
              linarith
            calc _ ≤ ∑ _v ∈ G.neighborFinset u with G.dist y _v = t ∧ t ≤ G.dist x _v, L := by
                  refine sum_le_sum fun v hv => ?_
                  rw [mem_filter, mem_neighborFinset] at hv
                  exact hf v u hv.1.symm
              _ ≤ _ := by
                  rw [sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right hr2 hL
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hb' : (0 : ℝ) < #(ballSet G x t) := by exact_mod_cast hb
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn' : (#(outer G t x y) : ℝ) ≤ ((k : ℝ) - 1) * (#(ballSet G x t) - #(outer G t x y)) := by
    have : (#(outer G t x y) : ℝ) ≤
        ((k - 1 : ℕ) : ℝ) * ((#(ballSet G x t) - #(outer G t x y) : ℕ) : ℝ) := by
      exact_mod_cast hn
    rwa [Nat.cast_sub hk1, Nat.cast_sub hle, Nat.cast_one] at this
  rw [abs_sub_comm, ballAvg, ballAvg, ← C.card_ball_eq hc2 x y, ← sub_div, C.ball_sub hxy, abs_div,
    abs_of_pos hb', div_le_iff₀ hb']
  refine hsum.trans ?_
  have h3 : (#(outer G t x y) : ℝ) ≤ (1 - 1 / k) * #(ballSet G x t) := by
    have : (1 - 1 / (k : ℝ)) * #(ballSet G x t) = ((k : ℝ) - 1) * #(ballSet G x t) / k := by
      field_simp
    rw [this, le_div_iff₀ hk']
    linarith
  calc _ ≤ (1 - 1 / (k : ℝ)) * #(ballSet G x t) * L := mul_le_mul_of_nonneg_right h3 hL
    _ = _ := by ring

omit C in
/-- Ball averages move a function by at most `t` times its edge Lipschitz constant. -/
theorem _root_.ChenDiameterConjecture.abs_ballAvg_sub_le (hc : G.Connected) {f : V → ℝ} {L : ℝ}
    {t : ℕ} (hL : 0 ≤ L) (hf : ∀ u v, G.Adj u v → |f u - f v| ≤ L) (x : V) :
    |ballAvg G t f x - f x| ≤ t * L := by
  have hb : (0 : ℝ) < #(ballSet G x t) := by exact_mod_cast card_ballSet_pos hc x t
  have e : ballAvg G t f x - f x = (∑ u ∈ ballSet G x t, (f u - f x)) / #(ballSet G x t) := by
    rw [ballAvg, sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  rw [e, abs_div, abs_of_pos hb, div_le_iff₀ hb]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _u ∈ ballSet G x t, t * L := by
        refine sum_le_sum fun u hu => ?_
        rw [mem_ballSet hc, dist_comm] at hu
        refine (abs_sub_le_dist hc hf u x).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hL
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **The elementary bound.** Any two vertices are at distance at most `2tk`. -/
theorem dist_le_two_mul {k : ℕ} (hk : ∀ v, G.degree v ≤ k) (hk1 : 1 ≤ k) (hc2 : 2 ≤ c)
    (hac : a ≤ c) (x y : V) : G.dist x y ≤ 2 * t * k := by
  have hcn := C.connected
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set q : ℝ := 1 - 1 / k with hq
  have hkq : (k : ℝ) * (1 - q) = 1 := by rw [hq]; field_simp; ring
  have hq0 : 0 ≤ q := by
    rw [hq, sub_nonneg, div_le_one (by linarith)]; exact hk'
  have hq1 : q < 1 := by
    rw [hq]; have : (0 : ℝ) < 1 / k := by positivity
    linarith
  set f : V → ℝ := fun u => G.dist x u with hf
  have hlip : ∀ n : ℕ, ∀ u v, G.Adj u v →
      |(ballAvg G t)^[n] f u - (ballAvg G t)^[n] f v| ≤ q ^ n := by
    intro n
    induction n with
    | zero =>
      intro u v huv
      have := C.step x huv
      rw [pow_zero, Function.iterate_zero, id, hf, abs_le]
      have h1 : (G.dist x v : ℝ) ≤ G.dist x u + 1 := by exact_mod_cast this.1
      have h2 : (G.dist x u : ℝ) ≤ G.dist x v + 1 := by exact_mod_cast this.2
      constructor <;> simp only <;> linarith
    | succ n ih =>
      intro u v huv
      rw [Function.iterate_succ_apply', pow_succ']
      exact C.ballAvg_contract hk hc2 hac ih huv
  have hmove : ∀ n : ℕ, ∀ u, |(ballAvg G t)^[n] f u - f u| ≤ t * k * (1 - q ^ n) := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      have h1 := abs_ballAvg_sub_le (t := t) hcn (pow_nonneg hq0 n) (hlip n) u
      have h2 := abs_sub_le ((ballAvg G t)^[n + 1] f u) ((ballAvg G t)^[n] f u) (f u)
      rw [Function.iterate_succ_apply'] at h2 ⊢
      refine h2.trans ((add_le_add h1 (ih u)).trans (le_of_eq ?_))
      have : (k : ℝ) * q = k - 1 := by linarith
      calc _ = (t : ℝ) * (k - (k - 1) * q ^ n) := by ring
        _ = (t : ℝ) * (k - (k * q) * q ^ n) := by rw [this]
        _ = _ := by ring
  have hmain : ∀ n : ℕ, (G.dist x y : ℝ) ≤ 2 * t * k + q ^ n * G.dist x y := by
    intro n
    have h1 := abs_le.mp (hmove n x)
    have h2 := abs_le.mp (hmove n y)
    have h3 := abs_le.mp (abs_sub_le_dist hcn (hlip n) x y)
    have h4 : 0 ≤ (t : ℝ) * k * q ^ n := by positivity
    have h5 : f x = 0 := by simp [hf]
    have h6 : f y = G.dist x y := rfl
    rw [h5] at h1; rw [h6] at h2
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hlim : Filter.Tendsto (fun n : ℕ => 2 * (t : ℝ) * k + q ^ n * G.dist x y) Filter.atTop
      (nhds (2 * t * k + 0 * G.dist x y)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _).const_add _
  have := ge_of_tendsto' hlim hmain
  rw [zero_mul, add_zero] at this
  exact_mod_cast this

end Core

end ChenDiameterConjecture

import Conjectures.BallTouchingBlowups.Weight
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# One cut

`exists_cut_step` makes one cut in a region of large measure. It gives the invariant for the two
sides, the growth estimate (4) of the written proof, and the bounds (C1) to (C4) for the sizes of the
new fronts and slabs and for the number of deleted vertices.
-/

namespace BallTouchingBlowups

open Real
open scoped Classical

variable {V : Type*}

/-- The part of a cut with depth `k`, after the vertices of `Y` are deleted. -/
noncomputable def layer (R : Region V) (Y : Finset V) (D : V → ℕ) (k : ℕ) : Finset V :=
  (R.U \ Y).filter fun v => D v = k

/-- The bounds (C1), (C2) and (C4) for the layers of a cut of the region `R` in round `i`. -/
structure LayerBounds (P : Par V) (i : ℕ) (R : Region V) (Y : Finset V) (D : V → ℕ) : Prop where
  card : ∀ j, i ≤ j → j ≤ P.s → ((layer R Y D (2 * (j - i))).card : ℝ) ≤ P.cost (j - i) R.U.card
  deg : ∀ j, i ≤ j → j ≤ P.s → ∑ v ∈ layer R Y D (2 * (j - i)), (P.d v : ℝ) ≤
    P.cost (j - i) (lowDeg P.ε P.d R.U (P.τ j))
  slab : ∀ j, i < j → j ≤ P.s → ((layer R Y D (2 * (j - i) - 1)).card : ℝ) ≤
    20 * (P.s * P.γ) * R.U.card

namespace Par.Valid

variable {P : Par V} {G : SimpleGraph V} (h : P.Valid G)
include h

/-- The weight that a cut adds to a vertex. -/
lemma wt_child_le {i : ℕ} {R : Region V} {Y : Finset V} {D : V → ℕ} {side : V → Bool} {b : Bool}
    (v : V) :
    P.wt G i (R.child i Y D side b).F (R.child i Y D side b).Φ v ≤ P.wt G i R.F R.Φ v +
      (((layer R Y D 0).filter fun u => G.Adj v u).card / P.m +
      ∑ j ∈ Finset.Ioc i P.s, if v ∈ layer R Y D (2 * (j - i)) then
        P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m else 0) := by
  have hm := h.m_pos
  have h1 : (((R.child i Y D side b).F.filter fun u => G.Adj v u).card : ℝ) / P.m ≤
      ((R.F.filter fun u => G.Adj v u).card : ℝ) / P.m +
        ((layer R Y D 0).filter fun u => G.Adj v u).card / P.m := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hm.le
    have : (R.child i Y D side b).F = R.F ∪ layer R Y D 0 := rfl
    rw [this, Finset.filter_union]
    exact_mod_cast Finset.card_union_le _ _
  have h2 : ∑ j ∈ Finset.Ioc i P.s, (if v ∈ (R.child i Y D side b).Φ j then
        P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m else 0) ≤
      ∑ j ∈ Finset.Ioc i P.s, (if v ∈ R.Φ j then
        P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m else 0) +
      ∑ j ∈ Finset.Ioc i P.s, if v ∈ layer R Y D (2 * (j - i)) then
        P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 : 0 ≤ P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m := by
      have := h.lam_pos i j; positivity
    have h4 : v ∈ (R.child i Y D side b).Φ j → v ∈ R.Φ j ∨ v ∈ layer R Y D (2 * (j - i)) := by
      intro hv
      refine (Finset.mem_union.1 hv).imp id fun hv => ?_
      obtain ⟨h5, -, h6⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨h5, h6⟩
    split_ifs with c1 c2 c3 c3 c2 c3 c3 <;> first | linarith | (exfalso; tauto)
  unfold Par.wt
  linarith

/-- The growth of the measure in estimate (4). -/
lemma extra_le {i : ℕ} (hi : 1 ≤ i) (his : i ≤ P.s) {R : Region V} {Y : Finset V} {D : V → ℕ}
    (hb : LayerBounds P i R Y D) (T : Finset V) :
    ∑ v ∈ T, (((layer R Y D 0).filter fun u => G.Adj v u).card / P.m +
      ∑ j ∈ Finset.Ioc i P.s, if v ∈ layer R Y D (2 * (j - i)) then
        P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m else 0) ≤
      1000 * P.A * P.nu G i R ^ (1 - P.ε) := by
  have hm := h.m_pos
  have hn := h.n_pos
  have hr := h.r_pos
  have hA := h.A_pos
  have hν := h.nu_nonneg i R
  set ν := P.nu G i R
  have hνr : 0 ≤ ν ^ (1 - P.ε) := by positivity
  rw [Finset.sum_add_distrib]
  -- edges to the new part of the front
  have h1 : ∑ v ∈ T, (((layer R Y D 0).filter fun u => G.Adj v u).card : ℝ) / P.m ≤
      80 * P.A * ν ^ (1 - P.ε) := by
    rw [← Finset.sum_div]
    have h2 : ∑ v ∈ T, (((layer R Y D 0).filter fun u => G.Adj v u).card : ℝ) ≤
        ∑ u ∈ layer R Y D 0, (P.d u : ℝ) := by
      have h3 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := T) (t := layer R Y D 0) G.Adj
      have h4 : ∑ v ∈ T, ((layer R Y D 0).filter fun u => G.Adj v u).card ≤
          ∑ u ∈ layer R Y D 0, P.d u := by
        refine (le_of_eq h3).trans (Finset.sum_le_sum fun u _ => ?_)
        refine le_trans (Finset.card_le_card fun v hv => ?_) (h.deg u T)
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_filter.2 ⟨h5, G.adj_symm h6⟩
      exact_mod_cast h4
    have h3 := hb.deg i le_rfl his
    rw [Nat.sub_self, mul_zero] at h3
    refine (div_le_div_of_nonneg_right (h2.trans h3) hm.le).trans ?_
    have hL : 0 ≤ lowDeg P.ε P.d R.U (P.τ i) := Finset.sum_nonneg fun v _ => by positivity
    rw [Par.cost, mul_div_assoc, h.rpow_div_m hL, pf_zero]
    have h5 := h.low_le_nu le_rfl his R
    rw [h.lam_self, one_mul] at h5
    have h6 := rpow_le_rpow (div_nonneg hL hn.le) h5 hr.le
    have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 4 * P.A * 20)
    linarith
  -- new parts of the later fronts
  have h2 : ∑ v ∈ T, ∑ j ∈ Finset.Ioc i P.s, (if v ∈ layer R Y D (2 * (j - i)) then
      P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m else 0) ≤
      ∑ j ∈ Finset.Ioc i P.s, (80 * P.A * ν ^ (1 - P.ε) * (3 / 32) ^ (j - i) +
        320 * P.A * ν ^ (1 - P.ε) * (3 / 8) ^ (j - i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hij, hjs⟩ := Finset.mem_Ioc.1 hj
    have hl := h.lam_pos i j
    have hnn : ∀ v : V, 0 ≤ P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m :=
      fun v => by positivity
    have h3 : ∑ v ∈ T, (if v ∈ layer R Y D (2 * (j - i)) then
        P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m else 0) ≤
        ∑ v ∈ layer R Y D (2 * (j - i)),
          (P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun v hv => (Finset.mem_filter.1 hv).2) fun v _ _ => hnn v
    refine h3.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
    have e1 : (3 / 32 : ℝ) ^ (j - i) = (3 / 2) ^ (j - i) * (1 / 16) ^ (j - i) := by
      rw [← mul_pow]; norm_num
    have e2 : (3 / 8 : ℝ) ^ (j - i) = (3 / 2) ^ (j - i) * (1 / 4) ^ (j - i) := by
      rw [← mul_pow]; norm_num
    refine add_le_add ?_ ?_
    · have hL : 0 ≤ lowDeg P.ε P.d R.U (P.τ j) := Finset.sum_nonneg fun v _ => by positivity
      have h4 := div_le_div_of_nonneg_right (hb.deg j hij.le hjs) hm.le
      rw [Par.cost, mul_div_assoc, h.rpow_div_m hL] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 hl.le
      refine h5.trans ?_
      -- `λ x ^ (1 - ε) = λ ^ ε (λ x) ^ (1 - ε)`
      have hx : 0 ≤ lowDeg P.ε P.d R.U (P.τ j) / P.n := div_nonneg hL hn.le
      have e3 : P.lam i j * (lowDeg P.ε P.d R.U (P.τ j) / P.n) ^ (1 - P.ε) =
          P.lam i j ^ P.ε * (P.lam i j * (lowDeg P.ε P.d R.U (P.τ j) / P.n)) ^ (1 - P.ε) := by
        rw [mul_rpow hl.le hx, ← mul_assoc, ← rpow_add hl]; simp
      have h6 : P.lam i j ^ P.ε ≤ (1 / 16) ^ (j - i) := by
        have hDi := h.D_pos i
        have hDj := h.D_pos j
        have h7 : P.lam i j ≤ P.D i / P.D j :=
          mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        refine (rpow_le_rpow hl.le h7 h.ε_pos.le).trans ?_
        rw [div_rpow hDi.le hDj.le, div_le_iff₀ (by positivity)]
        exact h.ratio_pow_le hi hij.le
      have h7 := rpow_le_rpow (mul_nonneg hl.le hx) (h.low_le_nu hij.le hjs R) hr.le
      have h8 := mul_le_mul h6 h7 (by positivity) (by positivity)
      rw [← e3] at h8
      have hpf := pf_pos (j - i)
      have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 4 * P.A * pf (j - i))
      refine (le_of_eq (by ring)).trans (h9.trans (le_of_eq ?_))
      rw [e1, pf]; ring
    · have h4 := div_le_div_of_nonneg_right (hb.card j hij.le hjs) hm.le
      have hU : (0 : ℝ) ≤ R.U.card := Nat.cast_nonneg _
      rw [Par.cost, mul_div_assoc, h.rpow_div_m hU] at h4
      have h5 : (R.U.card : ℝ) / P.n ≤ ν :=
        le_trans (le_mul_of_one_le_left (by positivity) (h.D_ge i)) (h.card_le_nu his R)
      have h6 := rpow_le_rpow (by positivity) h5 hr.le
      have hpf := pf_pos (j - i)
      have h7 := h4.trans (mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 4 * P.A * pf (j - i)))
      have h8 := mul_le_mul_of_nonneg_right h7 (by positivity : (0 : ℝ) ≤ 4 * (1 / 4) ^ (j - i))
      refine (le_of_eq (by ring)).trans (h8.trans (le_of_eq ?_))
      rw [e2, pf]; ring
  have h3 := geom_Ioc_le (by norm_num : (0 : ℝ) ≤ 3 / 32) (by norm_num) i P.s
  have h4 := geom_Ioc_le (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num) i P.s
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 80 * P.A * ν ^ (1 - P.ε))
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 320 * P.A * ν ^ (1 - P.ε))
  have h7 : 0 ≤ P.A * ν ^ (1 - P.ε) := by positivity
  linarith

/-- One cut in a region of large measure. -/
theorem exists_cut_step {i : ℕ} (hi : 1 ≤ i) (his : i ≤ P.s) {R : Region V}
    (hR : Good G P.d P.m P.τ P.s i R) (hν : 15 * P.A₀ < P.nu G i R) :
    ∃ (Y : Finset V) (D : V → ℕ) (side : V → Bool), Y ⊆ R.U ∧ LayerBounds P i R Y D ∧
      (∀ b, Good G P.d P.m P.τ P.s i (R.child i Y D side b)) ∧
      (∀ b, P.nu G i (R.child i Y D side b) ≤
        (1 - P.σ) * P.nu G i R + 1000 * P.A * P.nu G i R ^ (1 - P.ε)) ∧
      P.nu G i (R.child i Y D side true) + P.nu G i (R.child i Y D side false) ≤
        P.nu G i R + 1000 * P.A * P.nu G i R ^ (1 - P.ε) ∧
      (Y.card : ℝ) ≤ 20 * (P.s - i : ℕ) * (P.A ^ (1 / P.ε) * P.γ ^ (1 - 1 / P.ε)) +
        ∑ j ∈ Finset.Icc i P.s, P.cost (j - i) (highDeg P.d R.U (P.τ j)) := by
  have hr := h.r_pos
  have hA := h.A_pos
  have hγ := h.γ_pos
  have hwt := h.wt_nonneg i R.F R.Φ
  obtain ⟨a, b, hab, hadj, hpow, h0, h1⟩ := h.cut R.U (P.wt G i R.F R.Φ) hwt fun v hv => by
    refine (h.wt_le R.F R.Φ (hR.deg v hv)).trans_lt ?_
    rw [lt_div_iff₀ h.A₀_pos]; exact hν
  let w : ℕ → Fin 3 → V → ℝ := fun k l v => match l with
    | 0 => 1
    | 1 => if P.d v < P.τ (i + k) then (P.d v : ℝ) else 0
    | 2 => if P.τ (i + k) ≤ P.d v then 1 else 0
  have hw : ∀ k l v, 0 ≤ w k l v := by
    intro k l v
    fin_cases l
    · exact zero_le_one
    · simp only [w]; split_ifs <;> positivity
    · simp only [w]; split_ifs <;> norm_num
  obtain ⟨X, D, side, hXU, hdep, hside, hbal, hS, hSl, hX⟩ := exists_cut (t := P.s - i) (γ := P.γ)
    (w := w) h.ε_pos h.ε_lt hA hγ hwt hw (fun v hv => (hab v hv).2.1) hadj hpow h0 h1
  -- the sizes of the layers before the vertices of high degree are deleted
  have S0 : ∀ j, i ≤ j → j ≤ P.s → (((R.U \ X).filter fun v => D v = 2 * (j - i)).card : ℝ) ≤
      P.cost (j - i) R.U.card := by
    intro j hij hjs
    have := hS (j - i) (by omega) 0
    simpa [w, Par.cost] using this
  have S1 : ∀ j, i ≤ j → j ≤ P.s → ∑ v ∈ (R.U \ X).filter (fun v => D v = 2 * (j - i)),
      (if P.d v < P.τ j then (P.d v : ℝ) else 0) ≤
      P.cost (j - i) (lowDeg P.ε P.d R.U (P.τ j)) := by
    intro j hij hjs
    have := hS (j - i) (by omega) 1
    simp only [w, Nat.add_sub_cancel' hij] at this
    refine this.trans (le_of_eq ?_)
    rw [Par.cost, lowDeg, Finset.sum_filter]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · rfl
    · exact zero_rpow (by positivity)
  have S2 : ∀ j, i ≤ j → j ≤ P.s → (((R.U \ X).filter fun v => D v = 2 * (j - i) ∧
      P.τ j ≤ P.d v).card : ℝ) ≤ P.cost (j - i) (highDeg P.d R.U (P.τ j)) := by
    intro j hij hjs
    have := hS (j - i) (by omega) 2
    simp only [w, Nat.add_sub_cancel' hij] at this
    have e1 : ∑ v ∈ R.U, (if P.τ j ≤ P.d v then (1 : ℝ) else 0) ^ (1 / (1 - P.ε)) =
        highDeg P.d R.U (P.τ j) := by
      rw [highDeg, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · simp
      · exact zero_rpow (by positivity)
    rw [e1, ← Finset.sum_filter, Finset.filter_filter] at this
    rw [Par.cost, Finset.card_eq_sum_ones, Nat.cast_sum]
    simpa using this
  let H : Finset V := (Finset.Icc i P.s).biUnion fun j =>
    (R.U \ X).filter fun v => D v = 2 * (j - i) ∧ P.τ j ≤ P.d v
  have hHU : H ⊆ R.U := Finset.biUnion_subset.2 fun j _ =>
    (Finset.filter_subset _ _).trans Finset.sdiff_subset
  let Y := X ∪ H
  have hY : ∀ {v}, v ∈ R.U \ Y → v ∈ R.U \ X := fun hv =>
    Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hv).1, fun h2 =>
      (Finset.mem_sdiff.1 hv).2 (Finset.mem_union_left _ h2)⟩
  have hlow : ∀ j, i ≤ j → j ≤ P.s → ∀ v ∈ R.U \ Y, D v = 2 * (j - i) → P.d v < P.τ j := by
    intro j hij hjs v hv hD
    by_contra hcon
    exact (Finset.mem_sdiff.1 hv).2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨j, Finset.mem_Icc.2 ⟨hij, hjs⟩, Finset.mem_filter.2 ⟨hY hv, hD, not_lt.1 hcon⟩⟩))
  have hlayer : ∀ k, layer R Y D k ⊆ (R.U \ X).filter fun v => D v = k := fun k v hv =>
    Finset.mem_filter.2 ⟨hY (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩
  have hb : LayerBounds P i R Y D := by
    constructor
    · intro j hij hjs
      exact le_trans (by exact_mod_cast Finset.card_le_card (hlayer _)) (S0 j hij hjs)
    · intro j hij hjs
      refine le_trans ?_ (S1 j hij hjs)
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (hlayer _)
        fun v _ _ => by split_ifs <;> positivity)
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hv
      rw [ite_eq_left (hlow j hij hjs v h2 h3)]
    · intro j hij hjs
      have h2 := Finset.single_le_sum (f := fun k => (((R.U \ X).filter
        fun v => D v = 2 * k + 1).card : ℝ)) (fun k _ => Nat.cast_nonneg _)
        (Finset.mem_range.2 (by omega : j - i - 1 < P.s - i))
      have h3 : ((layer R Y D (2 * (j - i) - 1)).card : ℝ) ≤
          ((R.U \ X).filter fun v => D v = 2 * (j - i - 1) + 1).card := by
        refine Nat.cast_le.2 (Finset.card_le_card ?_)
        have : 2 * (j - i) - 1 = 2 * (j - i - 1) + 1 := by omega
        rw [this]; exact hlayer _
      refine h3.trans (h2.trans (hSl.trans ?_))
      have : ((P.s - i : ℕ) : ℝ) ≤ P.s := by exact_mod_cast Nat.sub_le _ _
      gcongr
  have hex := fun T => h.extra_le hi his hb T
  have hwc : ∀ c, P.nu G i (R.child i Y D side c) ≤
      ∑ v ∈ (R.child i Y D side c).U, P.wt G i R.F R.Φ v +
      ∑ v ∈ (R.child i Y D side c).U, _ := fun c =>
    (Finset.sum_le_sum fun v _ => h.wt_child_le (i := i) (R := R) (Y := Y) (D := D) (side := side)
      (b := c) v).trans (le_of_eq Finset.sum_add_distrib)
  have hdisj : Disjoint (R.child i Y D side true).U (R.child i Y D side false).U := by
    refine Finset.disjoint_left.2 fun v hv hv' => ?_
    have h2 := (Finset.mem_filter.1 hv).2.2
    have h3 := (Finset.mem_filter.1 hv').2.2
    rw [h2] at h3; exact absurd h3 (by simp)
  refine ⟨Y, D, side, Finset.union_subset hXU hHU, hb, fun c => ?_, fun c => ?_, ?_, ?_⟩
  · exact hR.child (fun u hu v hv => hdep u (hY hu) v (hY hv))
      (fun u hu v hv => hside u (hY hu) v (hY hv)) (fun j hij hjs => hlow j hij.le hjs) c
  · refine (hwc c).trans (add_le_add ?_ (hex _))
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hwt v)
      (hbal c)
    exact Finset.mem_filter.2 ⟨hY (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩
  · refine (add_le_add (hwc true) (hwc false)).trans ?_
    have h2 := hex ((R.child i Y D side true).U ∪ (R.child i Y D side false).U)
    rw [Finset.sum_union hdisj] at h2
    have h3 : ∑ v ∈ (R.child i Y D side true).U, P.wt G i R.F R.Φ v +
        ∑ v ∈ (R.child i Y D side false).U, P.wt G i R.F R.Φ v ≤ P.nu G i R := by
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset ?_ ?_) fun v _ _ => hwt v <;>
      exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
    linarith
  · have h2 : (Y.card : ℝ) ≤ X.card + ∑ j ∈ Finset.Icc i P.s, (((R.U \ X).filter
        fun v => D v = 2 * (j - i) ∧ P.τ j ≤ P.d v).card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    exact h2.trans (add_le_add hX (Finset.sum_le_sum fun j hj =>
      S2 j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2))

end Par.Valid

end BallTouchingBlowups

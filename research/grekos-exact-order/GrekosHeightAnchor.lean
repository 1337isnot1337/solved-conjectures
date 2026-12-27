import GrekosHeightClip
import GrekosHeightDigits

/-!
# Interior anchors for displaced endpoints

Use integer fields Q times the leading coefficient and D times the
weight. Thus all subsequent margins are inequalities between integers.
-/

namespace GrekosHeight
open Finset

variable {m C : ℕ} {s : Scale m C}

/-- The extra scale relations used in the split. Here W is B H and
Y is the sum of the positive powers of B through H. -/
structure Resolution (s : Scale m C) where
  Q : ℤ
  D : ℤ
  W : ℤ
  Y : ℤ
  positive : 0 < Q ∧ 0 < D ∧ 0 < Y
  leading : s.G = Q*W
  weight : s.Δ = D*Y
  large : (C+6 : ℤ)*s.Δ ≤ W
  split : ∀ n : ℤ, 0 < n → n ≤ m*(C : ℤ) → n ∣ Q
  scale : (m : ℤ) ∣ D

/-- Fieldwise addition of endpoints. -/
def aggregate (f : Fin m → Endpoint) : Endpoint :=
  ⟨∑ i, (f i).lead, ∑ i, (f i).weight, ∑ i, (f i).err⟩

theorem aggregate_val (s : Scale m C) (f : Fin m → Endpoint) :
    (aggregate f).val s = ∑ i, (f i).val s := by
  simp only [aggregate, Endpoint.val, Nat.cast_sum, sum_add_distrib, sum_sub_distrib, sum_mul]

/-- Summing unit errors yields an aggregate error at most m. -/
theorem aggregate_small (f : Fin m → Endpoint) (hf : ∀ i, (f i).Small 1) :
    (aggregate f).Small m := by
  have lower := sum_le_sum (s := univ) fun i _ => (hf i).1
  have upper := sum_le_sum (s := univ) fun i _ => (hf i).2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, mul_neg,
    mul_one] at lower upper
  exact ⟨lower,upper⟩

private theorem errors (e : Endpoint) (small : e.Small m) :
    ∃ ε : Fin m → ℤ, (∀ i, |ε i| ≤ 1) ∧ ∑ i, ε i = -e.err := by
  obtain ⟨a,b⟩ := small
  have le : e.err.natAbs ≤ ∑ _ : Fin m, (1 : ℕ) := by simp; omega
  obtain ⟨f,bound,eq⟩ := distribute _ le
  have cast : ∑ i, (f i : ℤ) = ↑e.err.natAbs := by rw [← Nat.cast_sum, eq]
  by_cases neg : e.err ≤ 0
  · exact ⟨fun i => f i, fun i => by simp only [abs_le]; have := bound i; omega,
      by rw [cast]; omega⟩
  exact ⟨fun i => -(f i : ℤ), fun i => by simp only [abs_le]; have := bound i; omega,
    by rw [sum_neg_distrib]; omega⟩

private theorem leading_split (r : Resolution s) (l u : Fin m → Endpoint)
    (span : ∀ i, (l i).lead < (u i).lead)
    (short : (aggregate u).lead - (aggregate l).lead ≤ m*(C : ℤ))
    (j : ℤ) (low : (aggregate l).lead < j) (high : j ≤ (aggregate u).lead) :
    ∃ J : Fin m → ℤ, ∑ i, J i = r.Q*j ∧
      ∀ i, r.Q*(l i).lead < J i ∧
        (if j = (aggregate u).lead then J i = r.Q*(u i).lead else J i < r.Q*(u i).lead) := by
  let f := (aggregate l).lead
  let g := (aggregate u).lead
  change f < j at low
  change j ≤ g at high
  obtain ⟨k,q⟩ := r.split (g-f) (by omega) short
  have kp : 0 < k := (mul_pos_iff_of_pos_left (show 0 < g-f by omega)).mp
    (by rw [← q]; exact r.positive.1)
  let t := k*(j-f)
  have tp : 0 < t := mul_pos kp (by omega)
  refine ⟨fun i => r.Q*(l i).lead + t*((u i).lead - (l i).lead), ?_, ?_⟩
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib]
    change r.Q*f + t*(g-f) = r.Q*j
    unfold t
    rw [q]
    ring
  intro i
  dsimp only
  have diff := sub_pos.mpr (span i)
  have gap := mul_pos tp diff
  have eq : r.Q*(l i).lead + r.Q*((u i).lead - (l i).lead) = r.Q*(u i).lead := by ring
  refine ⟨by omega, ?_⟩
  split
  · next same =>
      have te : t = r.Q := by unfold t; rw [same, q, mul_comm k]
      rw [te,eq]
  next ne =>
    have lt : t < r.Q := by
      rw [q,mul_comm _ k]
      exact mul_lt_mul_of_pos_left (by change j ≠ g at ne; omega) kp
    have := mul_lt_mul_of_pos_right lt diff
    omega

private theorem weight_split (r : Resolution s) (u : Fin m → Endpoint)
    (balanced : ∀ i, m*((u i).weight : ℤ) - (aggregate u).weight < m)
    (τ j : ℤ) (cap : τ ≤ m*(C : ℤ)) (gap : (aggregate u).weight + 3*(C : ℤ) ≤ τ)
    (R : Fin m → ℤ) (small : ∀ i, |R i| ≤ r.D) (zero : ∑ i, R i = 0) :
    ∃ α : Fin m → ℤ, (∑ i, α i) = r.D*τ ∧
      ∀ i, -r.D ≤ α i ∧ α i ≤ ((C : ℤ)+2)*r.D ∧
        (j = (aggregate u).lead → ((u i).weight + 4 : ℤ)*r.D ≤ α i) ∧
        m*(α i-R i) = r.D*(τ + if j = (aggregate u).lead then
          m*((u i).weight : ℤ) - (aggregate u).weight else 0) := by
  obtain ⟨k,mk⟩ := r.scale
  have mo : (0 : ℤ) < m := by have := s.order; omega
  have kp : 0 < k := (mul_pos_iff_of_pos_left mo).mp (by rw [← mk]; exact r.positive.2.1)
  have dp := r.positive.2.1
  have lim : k*τ ≤ C*r.D := by
    rw [mk]
    linarith only [mul_le_mul_of_nonneg_left cap kp.le]
  have step : 300*r.D ≤ k*(τ - (aggregate u).weight) := by
    have cm : (C : ℤ) = 100*m := by exact_mod_cast s.cap
    rw [cm] at gap
    rw [mk]
    linarith only [mul_le_mul_of_nonneg_left gap kp.le]
  by_cases edge : j = (aggregate u).lead
  · refine ⟨fun i => r.D*(u i).weight + k*(τ - (aggregate u).weight) + R i, ?_, ?_⟩
    · rw [sum_add_distrib, sum_add_distrib, zero, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum]
      unfold aggregate
      rw [mk]
      ring
    intro i
    dsimp only
    have localGap := mul_le_mul_of_nonneg_left (balanced i).le kp.le
    have near : r.D*(u i).weight + k*(τ - (aggregate u).weight) ≤ k*τ + r.D := by
      rw [mk]
      linarith only [localGap]
    have pos := mul_nonneg dp.le (show (0 : ℤ) ≤ (u i).weight by omega)
    obtain ⟨neg,up⟩ := abs_le.mp (small i)
    rw [ite_eq_left edge]
    refine ⟨by omega, by linarith only [near, lim, up], fun _ => ?_, ?_⟩
    · linarith only [step, neg, dp]
    rw [mk]
    ring
  refine ⟨fun i => k*τ + R i, ?_, ?_⟩
  · rw [sum_add_distrib, zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mk]
    ring
  intro i
  dsimp only
  obtain ⟨neg,up⟩ := abs_le.mp (small i)
  have pos := mul_nonneg kp.le (show 0 ≤ τ by omega)
  rw [ite_eq_right edge]
  refine ⟨by omega, by linarith only [lim, up, dp], fun eq => (edge eq).elim, ?_⟩
  rw [mk]
  ring

/-- The three fields of a displaced anchor, with denominators cleared. -/
structure Anchor where
  J : ℤ
  α : ℤ
  ε : ℤ

def Anchor.val (r : Resolution s) (z : Anchor) : ℤ := z.J*r.W - z.α*r.Y + z.ε

private theorem margins (r : Resolution s) (l u : Endpoint)
    (hl : l.Small 1) (hu : u.Small 1) (cap : u.weight ≤ C)
    (z : Anchor) (err : |z.ε| ≤ 1) (low : -r.D ≤ z.α) (high : z.α ≤ ((C : ℤ)+2)*r.D)
    (first : r.Q*l.lead < z.J)
    (last : z.J < r.Q*u.lead ∨ (z.J = r.Q*u.lead ∧ (u.weight+4 : ℤ)*r.D ≤ z.α)) :
    l.val s + 2*s.H ≤ z.val r ∧ z.val r + 2*s.H ≤ u.val s := by
  obtain ⟨_,dp,yp⟩ := r.positive
  have wp : 0 ≤ r.W := (mul_nonneg (show (0 : ℤ) ≤ C+6 by omega)
    (s.pos.le.trans s.coarse)).trans r.large
  have full := r.large
  have rough := s.coarse
  have hp := s.pos
  rw [r.weight] at full rough
  obtain ⟨_,le⟩ := hl
  obtain ⟨ue,_⟩ := hu
  rw [Nat.cast_one] at le ue
  obtain ⟨em,ep⟩ := abs_le.mp err
  unfold Anchor.val Endpoint.val
  rw [r.leading,r.weight]
  constructor
  · have step := mul_le_mul_of_nonneg_right (show r.Q*l.lead+1 ≤ z.J by omega) wp
    have cost := mul_le_mul_of_nonneg_right high yp.le
    have save := mul_nonneg (show (0 : ℤ) ≤ l.weight by omega) (mul_pos dp yp).le
    linarith only [step, cost, save, full, rough, hp, le, em]
  rcases last with nextJ | ⟨eq,extra⟩
  · have step := mul_le_mul_of_nonneg_right (show z.J+1 ≤ r.Q*u.lead by omega) wp
    have cost := mul_le_mul_of_nonneg_right (show (u.weight : ℤ) ≤ C by omega) (mul_pos dp yp).le
    have save := mul_le_mul_of_nonneg_right low yp.le
    linarith only [step, cost, save, full, rough, hp, ue, ep]
  rw [eq]
  have gain := mul_le_mul_of_nonneg_right extra yp.le
  linarith only [gain, rough, hp, ue, ep]

/-- Conditions on a nominal profile used in the displaced case. The last
inequality follows from a floor and ceiling split of the upper weight. -/
structure Profile (s : Scale m C) (l u : Fin m → Endpoint) : Prop where
  smallL : ∀ i, (l i).Small 1
  smallU : ∀ i, (u i).Small 1
  cap : ∀ i, (u i).weight ≤ C
  span : ∀ i, (l i).lead < (u i).lead
  short : (aggregate u).lead - (aggregate l).lead ≤ m*(C : ℤ)
  balanced : ∀ i, m*((u i).weight : ℤ) - (aggregate u).weight < m

/-- Exact field totals, margins and the weight identity for a displaced row. -/
def Split (r : Resolution s) (l u : Fin m → Endpoint) (e : Endpoint)
    (R : Fin m → ℤ) (z : Fin m → Anchor) : Prop :=
  let j := m*(C : ℤ)-e.lead
  let τ := m*(C : ℤ)-e.weight
  (∑ i, (z i).val r) = s.K - e.val s ∧
  (∑ i, (z i).J) = r.Q*j ∧ (∑ i, (z i).α) = r.D*τ ∧ (∑ i, (z i).ε) = -e.err ∧
  ∀ i, (l i).val s + 2*s.H ≤ (z i).val r ∧ (z i).val r + 2*s.H ≤ (u i).val s ∧
    |(z i).ε| ≤ 1 ∧ |(z i).α| ≤ ((C : ℤ)+2)*r.D ∧
    m*((z i).α - R i) = r.D*(τ + if j = (aggregate u).lead then
      m*((u i).weight : ℤ) - (aggregate u).weight else 0)

/-- Displaced anchors, with the prescribed zero-sum integer perturbations
already multiplied by their common factor. The final identity recovers
the weight before perturbation in either leading case. -/
theorem displaced_anchors (r : Resolution s) (l u : Fin m → Endpoint) (h : Profile s l u)
    (e : Endpoint) (small : e.Small m)
    (joint : (aggregate l).weight + (aggregate u).weight + e.weight ≤ (m-3)*C)
    (inside : s.K - e.val s ∈ Set.Icc ((aggregate l).val s) ((aggregate u).val s))
    (R : Fin m → ℤ) (tiny : ∀ i, |R i| ≤ r.D) (zero : ∑ i, R i = 0) :
    ∃ z : Fin m → Anchor, Split r l u e R z := by
  obtain ⟨low,high⟩ := displaced s _ _ _ (aggregate_small l h.smallL) (aggregate_small u h.smallU)
    small joint inside
  obtain ⟨J,sumJ,leads⟩ := leading_split r l u h.span h.short _ low high
  have joint' : ((aggregate l).weight : ℤ) + (aggregate u).weight + e.weight ≤ ((m : ℤ)-3)*C := by
    rw [← (show ((3 : ℕ) : ℤ) = 3 by decide), ← Nat.cast_sub s.order]
    exact_mod_cast joint
  rw [sub_mul] at joint'
  obtain ⟨α,sumα,weights⟩ := weight_split r u h.balanced (m*(C : ℤ)-e.weight)
    (m*(C : ℤ)-e.lead) (by omega) (by omega) R tiny zero
  obtain ⟨ε,err,sumε⟩ := errors e small
  refine ⟨fun i => ⟨J i,α i,ε i⟩,?_,sumJ,sumα,sumε,?_⟩
  · simp only [Anchor.val, sum_add_distrib, sum_sub_distrib, ← sum_mul, sumJ, sumα, sumε]
    unfold Scale.K Scale.L Endpoint.val
    rw [r.leading,r.weight]
    ring
  intro i
  obtain ⟨lower,upper,edge,form⟩ := weights i
  obtain ⟨first,last⟩ := leads i
  have margin := margins r _ _ (h.smallL i) (h.smallU i) (h.cap i) ⟨J i,α i,ε i⟩
    (err i) lower upper first (by
      split at last
      · next eq => exact .inr ⟨last, edge eq⟩
      exact .inl last)
  have lim := le_mul_of_one_le_left r.positive.2.1.le (show (1 : ℤ) ≤ C+2 by omega)
  exact ⟨margin.1,margin.2,err i,abs_le.mpr ⟨neg_le_neg lim |>.trans lower, upper⟩,form⟩

end GrekosHeight

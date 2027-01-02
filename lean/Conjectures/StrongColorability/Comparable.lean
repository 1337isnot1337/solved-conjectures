import Conjectures.StrongColorability.Arbitrary

/-!
# Scaling comparable weights

Let `B`, `p` and `A` be integers. A vertex is discarded when its weight is zero, when a neighbor or a
vertex of its part is heavier by a factor more than `B`, or when the integer part of the logarithm to
base `B` of its weight lies in a chosen residue class modulo `p`. Neighboring survivors then lie in the
same run of `p - 1` classes, so one power of `B` scales all of them to integers between `A` and
`A B ^ p`.
-/

namespace StrongColorability

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {s : ℕ}

section Cut
variable (B p A : ℕ) (r : ℤ) (G : SimpleGraph (ι × Fin s)) (w : ι × Fin s → ℝ)

/-- A neighbor or a vertex of the same part is much heavier. -/
def Steep (v : ι × Fin s) : Prop := ∃ u, (G.Adj v u ∨ u.1 = v.1) ∧ B * w v < w u

/-- The class of a vertex. -/
def cls (v : ι × Fin s) : ℤ := Int.log B (w v) - r

/-- The vertices that are kept. -/
def Live (v : ι × Fin s) : Prop := 0 < w v ∧ ¬ Steep B G w v ∧ cls B r w v % p ≠ 0

/-- The edges between vertices that are kept. -/
def liveG : SimpleGraph (ι × Fin s) where
  Adj a b := G.Adj a b ∧ Live B p r G w a ∧ Live B p r G w b
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl := fun a h => G.loopless.irrefl a h.1

/-- The unit of a run. -/
def unit (g : ℤ) : ℝ := (B : ℝ) ^ (r + p * g) / A

/-- The scaled integer weight. -/
def scaled (v : ι × Fin s) : ℕ :=
  if Live B p r G w v then ⌊w v / unit B p A r (cls B r w v / p)⌋₊ else 0

end Cut

variable {B p A : ℕ} {r : ℤ} {G : SimpleGraph (ι × Fin s)} {w : ι × Fin s → ℝ}

lemma unit_pos (hB : 1 < B) (hA : 0 < A) (g : ℤ) : 0 < unit B p A r g := by
  unfold unit
  have h1 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have h2 : (0 : ℝ) < A := by exact_mod_cast hA
  exact div_pos (zpow_pos h1 _) h2

/-- Live neighbors, and live vertices of one part, are in the same run. -/
lemma same_run (hB : 1 < B) (hp : 1 < p) {u v : ι × Fin s} (hu : Live B p r G w u)
    (hv : Live B p r G w v) (e : G.Adj u v ∨ u.1 = v.1) :
    cls B r w u / p = cls B r w v / p := by
  have hB' : (1 : ℝ) < B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have step : ∀ u v : ι × Fin s, Live B p r G w u → Live B p r G w v → (G.Adj v u ∨ u.1 = v.1) →
      cls B r w u ≤ cls B r w v + 1 := by
    intro u v hu hv e
    have h1 : w u ≤ B * w v := not_lt.1 fun h => hv.2.1 ⟨u, e, h⟩
    have h2 := Int.zpow_log_le_self hB hu.1
    have h3 := Int.lt_zpow_succ_log_self hB (w v)
    have h4 : (B : ℝ) ^ Int.log B (w u) < (B : ℝ) ^ (Int.log B (w v) + 1 + 1) := by
      rw [zpow_add_one₀ hB0.ne', mul_comm]
      exact (h2.trans h1).trans_lt (mul_lt_mul_of_pos_left h3 hB0)
    have := (zpow_lt_zpow_iff_right₀ hB').1 h4
    unfold cls
    omega
  have a1 := step u v hu hv (e.imp (·.symm) id)
  have a2 := step v u hv hu (e.imp id (·.symm))
  have hp0 : (0 : ℤ) < p := by omega
  have b1 := Int.emod_add_mul_ediv (cls B r w u) p
  have b2 := Int.emod_add_mul_ediv (cls B r w v) p
  have c1 := Int.emod_lt_of_pos (cls B r w u) hp0
  have c2 := Int.emod_lt_of_pos (cls B r w v) hp0
  have d1 := Int.emod_nonneg (cls B r w u) hp0.ne'
  have d2 := Int.emod_nonneg (cls B r w v) hp0.ne'
  have f1 := hu.2.2
  have f2 := hv.2.2
  set x := cls B r w u / p
  set y := cls B r w v / p
  rcases lt_trichotomy x y with h | h | h
  · have : (p : ℤ) * (x + 1) ≤ p * y := mul_le_mul_of_nonneg_left h hp0.le
    rw [mul_add] at this
    omega
  · exact h
  · have : (p : ℤ) * (y + 1) ≤ p * x := mul_le_mul_of_nonneg_left h hp0.le
    rw [mul_add] at this
    omega

/-- The scaled weight of a live vertex. -/
lemma scaled_bounds (hB : 1 < B) (hp : 1 < p) (hA : 0 < A) {v : ι × Fin s}
    (hv : Live B p r G w v) :
    0 < scaled B p A r G w v ∧ scaled B p A r G w v ≤ A * B ^ p ∧
      unit B p A r (cls B r w v / p) * scaled B p A r G w v ≤ w v ∧
      w v ≤ unit B p A r (cls B r w v / p) * scaled B p A r G w v +
        unit B p A r (cls B r w v / p) ∧
      A * unit B p A r (cls B r w v / p) ≤ w v := by
  have hB' : (1 : ℝ) < B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hp0 : (0 : ℤ) < p := by omega
  set g := cls B r w v / p with hg
  have U := unit_pos (p := p) (r := r) hB hA g
  have b := Int.emod_add_mul_ediv (cls B r w v) p
  have c := Int.emod_lt_of_pos (cls B r w v) hp0
  have d := Int.emod_nonneg (cls B r w v) hp0.ne'
  rw [← hg] at b
  have h2 := Int.zpow_log_le_self hB hv.1
  have h3 := Int.lt_zpow_succ_log_self hB (w v)
  have low : A * unit B p A r g ≤ w v := by
    unfold unit
    rw [mul_div_cancel₀ _ hA'.ne']
    refine (zpow_le_zpow_right₀ hB'.le ?_).trans h2
    unfold cls at b d
    omega
  have up : w v ≤ A * B ^ p * unit B p A r g := by
    have e : (A * B ^ p * unit B p A r g : ℝ) = (B : ℝ) ^ (r + p * g + p) := by
      unfold unit
      rw [zpow_add₀ hB0.ne' (r + p * g) p, zpow_natCast]
      field_simp
    rw [e]
    refine h3.le.trans (zpow_le_zpow_right₀ hB'.le ?_)
    unfold cls at b c
    omega
  have e : scaled B p A r G w v = ⌊w v / unit B p A r g⌋₊ := ite_eq_left hv
  have pos : 0 ≤ w v / unit B p A r g := div_nonneg hv.1.le U.le
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, low⟩
  · refine Nat.floor_pos.2 ((one_le_div U).2 (le_trans ?_ low))
    exact le_mul_of_one_le_left U.le (by exact_mod_cast hA)
  · refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ U]
    push_cast
    exact up
  · have := Nat.floor_le pos
    rw [le_div_iff₀ U] at this
    linarith
  · have := (Nat.lt_floor_add_one (w v / unit B p A r g)).le
    rw [div_le_iff₀ U] at this
    linarith

lemma scaled_dead {v : ι × Fin s} (hv : ¬ Live B p r G w v) : scaled B p A r G w v = 0 :=
  ite_eq_right hv

variable [Fintype ι]

/-- The weight of the steep vertices. -/
lemma steep_weight {D : ℕ} (hB : 1 < B) (hD : ∀ a, (univ.filter (G.Adj a)).card ≤ D)
    (hw : ∀ a, 0 ≤ w a) :
    ∑ v ∈ univ.filter (Steep B G w), w v ≤ (D + s) / B * ∑ v, w v := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have h1 : ∀ v ∈ univ.filter (Steep B G w), w v ≤
      ∑ u ∈ univ.filter (fun u => G.Adj v u ∨ u.1 = v.1), w u / B := by
    intro v hv
    obtain ⟨u, e, h⟩ := (mem_filter.1 hv).2
    have h0 : ∀ u ∈ univ.filter (fun u => G.Adj v u ∨ u.1 = v.1), 0 ≤ w u / B :=
      fun u _ => div_nonneg (hw u) hB0.le
    refine le_trans ?_ (single_le_sum h0 (mem_filter.2 ⟨mem_univ u, e⟩))
    rw [le_div_iff₀ hB0]
    linarith
  refine (sum_le_sum h1).trans ?_
  have h2 : ∑ v ∈ univ.filter (Steep B G w),
      ∑ u ∈ univ.filter (fun u => G.Adj v u ∨ u.1 = v.1), w u / B ≤
      ∑ v, ∑ u ∈ univ.filter (fun u => G.Adj v u ∨ u.1 = v.1), w u / B :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
      sum_nonneg fun u _ => div_nonneg (hw u) hB0.le
  refine h2.trans ?_
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h3 : (univ.filter fun v => G.Adj v u ∨ u.1 = v.1).card ≤ D + s := by
    rw [filter_or]
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine le_trans (le_of_eq ?_) (hD u)
      exact congrArg _ (filter_congr fun v _ => G.adj_comm v u)
    · have : univ.filter (fun v : ι × Fin s => u.1 = v.1) ⊆
          (univ : Finset (Fin s)).image fun a => (u.1, a) := fun v hv =>
        mem_image.2 ⟨v.2, mem_univ _, Prod.ext (mem_filter.1 hv).2 rfl⟩
      exact (card_le_card this).trans (card_image_le.trans (by simp))
  have h4 : ((univ.filter fun v => G.Adj v u ∨ u.1 = v.1).card : ℝ) ≤ D + s := by exact_mod_cast h3
  calc _ ≤ (D + s) * (w u / B) := mul_le_mul_of_nonneg_right h4 (div_nonneg (hw u) hB0.le)
    _ = _ := by ring

/-- Every class is discarded for just one residue. -/
lemma residue_weight [NeZero p] (w : ι × Fin s → ℝ) :
    av (fun r : Fin p => ∑ v ∈ univ.filter (fun v => cls B r w v % p = 0), w v) =
      (∑ v, w v) / p := by
  rw [av, Fintype.card_fin]
  congr 1
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have hp0 : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  let r₀ : Fin p := ⟨(Int.log B (w v) % p).toNat, by
    have := Int.emod_lt_of_pos (Int.log B (w v)) hp0
    have := Int.emod_nonneg (Int.log B (w v)) hp0.ne'
    omega⟩
  have hr₀ : ((r₀ : ℕ) : ℤ) = Int.log B (w v) % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
  have h : ∀ r : Fin p, cls B r w v % p = 0 ↔ r = r₀ := by
    intro r
    have hr : ((r : ℕ) : ℤ) % p = r := Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.isLt)
    unfold cls
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, hr, Fin.ext_iff]
    omega
  simp only [h, sum_ite_eq', mem_univ, ite_true]

end
end StrongColorability

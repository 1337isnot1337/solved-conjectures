import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The index arithmetic of the two translation paths (`translations.md`, Sections 2 and 3)

`check_paths.py` replays these paths on small parameters.  Here they are proved for all
parameters.

* `far_path`, `far_edges_unique` — Section 2: for a crossing pair `u ∈ [L-t, x)` the path goes
  from `u` down to `w = u mod t` in steps `t`, across to `w + Δ`, and down to `v = u + t - x` in
  steps `t`; it stays inside `[0, L)`, and no edge of either descending portion is used by two
  different crossing pairs.
* `nearby_path` — Section 3: from `v` take one step `t`, then `m` steps `e`, then `m - 2` steps
  `t`; every point stays inside `[0, L)` and the path ends at `u`.
-/

namespace Erdos124Powers

/-- **The far path** (Section 2). Assume `x ≤ L`, `Δ + t ≤ L` and `t ∣ x + Δ`. For a
crossing pair `L - t ≤ u < x` put `v = u + t - x` and `w = u mod t`. Then `v < t`, `u < L`, the
point `w + Δ` lies in the word, `w ≡ u` and `v ≡ w + Δ` modulo `t`, with `w ≤ u` and
`v ≤ w + Δ`. -/
theorem far_path (t x L Δ u : ℕ) (ht : 0 < t) (hxL : x ≤ L)
    (hΔ : Δ + t ≤ L) (hdiv : t ∣ x + Δ) (hu1 : L ≤ u + t) (hu2 : u < x) :
    u + t - x < t ∧ u < L ∧ u % t ≤ u ∧ t ∣ u - u % t ∧ u % t + Δ < L ∧
      u + t - x ≤ u % t + Δ ∧ t ∣ (u % t + Δ) - (u + t - x) := by
  have hw : u % t < t := Nat.mod_lt _ ht
  have hmod : (u % t + Δ) % t = u + t - x := by
    have h1 : u % t + Δ + x ≡ u + t - x + x [MOD t] := by
      have e1 : u + t - x + x = u + t := by omega
      rw [e1]
      calc u % t + Δ + x = u % t + (x + Δ) := by ring
        _ ≡ u + 0 [MOD t] := (Nat.mod_modEq u t).add (Nat.modEq_zero_iff_dvd.2 hdiv)
        _ ≡ u + t [MOD t] := Nat.ModEq.add_left u (Nat.modEq_zero_iff_dvd.2 (dvd_refl t)).symm
    have h2 := Nat.ModEq.add_right_cancel' x h1
    rw [h2, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, Nat.mod_le _ _, Nat.dvd_sub_mod u, by omega, ?_, ?_⟩
  · rw [← hmod]; exact Nat.mod_le _ _
  · conv_rhs => rw [← hmod]
    exact Nat.dvd_sub_mod _

/-- **No edge is reused** (Section 2). An edge `a` of the first descending portion satisfies
`a mod t = u mod t`, and an edge of the second satisfies `a mod t = u + t - x`. Either residue
determines the crossing pair `u ∈ [L - t, x)`. -/
theorem far_edges_unique (t x L u u' : ℕ) (hxL : x ≤ L)
    (hu1 : L ≤ u + t) (hu2 : u < x) (hu1' : L ≤ u' + t) (hu2' : u' < x) :
    (u % t = u' % t → u = u') ∧ (u + t - x = u' + t - x → u = u') := by
  refine ⟨fun h => ?_, fun h => by omega⟩
  rcases le_total u u' with huu | huu
  · have hd : t ∣ u' - u := (Nat.modEq_iff_dvd' huu).1 h
    rcases Nat.eq_zero_or_pos (u' - u) with h0 | hpos
    · omega
    · have := Nat.le_of_dvd hpos hd; omega
  · have hd : t ∣ u - u' := (Nat.modEq_iff_dvd' huu).1 h.symm
    rcases Nat.eq_zero_or_pos (u - u') with h0 | hpos
    · omega
    · have := Nat.le_of_dvd hpos hd; omega

/-- **The nearby path** (Section 3). Let `m ≥ 2`, `m |e| < t`, `x = m (t + e)`, `2t ≤ L` and
`x ≤ L`. For a crossing pair `L - t ≤ u < x`, starting from `v = u + t - x ∈ [0, t)`, the points
`v + t + k e` (`0 ≤ k ≤ m`) and `v + t + m e + k t` (`0 ≤ k ≤ m - 2`) all lie in `[0, L)`, and the
last one is `u`. -/
theorem nearby_path (t m : ℕ) (e x L u : ℤ) (hm : 2 ≤ m) (he : (m : ℤ) * |e| < t)
    (hx : x = m * (t + e)) (hL2 : 2 * (t : ℤ) ≤ L) (hxL : x ≤ L) (hu1 : L ≤ u + t)
    (hu2 : u < x) :
    (0 ≤ u + t - x ∧ u + t - x < t) ∧
      (∀ k : ℕ, k ≤ m → 0 ≤ u + t - x + t + k * e ∧ u + t - x + t + k * e < L) ∧
      (∀ k : ℕ, k ≤ m - 2 →
        0 ≤ u + t - x + t + m * e + k * t ∧ u + t - x + t + m * e + k * t < L) ∧
      u + t - x + t + m * e + ((m - 2 : ℕ) : ℤ) * t = u := by
  have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have habs := abs_nonneg e
  have hle := le_abs_self e
  have hge := neg_abs_le e
  have hme : -(t : ℤ) < m * e := by nlinarith
  have hme' : (m : ℤ) * e < t := by nlinarith
  refine ⟨⟨by linarith, by linarith⟩, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · have hk' : (k : ℤ) ≤ m := by exact_mod_cast hk
    have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    have h1 : (k : ℤ) * |e| ≤ m * |e| := mul_le_mul_of_nonneg_right hk' habs
    have h2 : -((k : ℤ) * |e|) ≤ k * e := by nlinarith
    have h3 : (k : ℤ) * e ≤ k * |e| := mul_le_mul_of_nonneg_left hle hk0
    constructor
    · nlinarith
    · rcases le_total e 0 with he0 | he0
      · have : (k : ℤ) * e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk0 he0
        nlinarith
      · have : (k : ℤ) * e ≤ m * e := mul_le_mul_of_nonneg_right hk' he0
        nlinarith
  · have hk' : (k : ℤ) ≤ m - 2 := by
      have : k ≤ m - 2 := hk
      have : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by push_cast [Nat.cast_sub hm]; ring
      omega
    have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
    constructor
    · nlinarith
    · nlinarith
  · rw [Nat.cast_sub hm]; push_cast; rw [hx]; ring

end Erdos124Powers

import Conjectures.PolynomialRemovalThresholdsDense.Multiplicative
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact

/-!
# The circular chromatic number: standard facts

The minimum in the definition is attained, a graph is homomorphic to `K_{p/q}` if and only if its
circular chromatic number is at most `p/q`, and the chromatic number is the circular chromatic
number rounded up.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

theorem CircularColourable.mono {V : Type*} {H : SimpleGraph V} {r r' : ℝ} (hr : 0 < r)
    (h : r ≤ r') (hc : CircularColourable H r) : CircularColourable H r' := by
  obtain ⟨θ, hθ⟩ := hc
  exact ⟨θ, fun u v huv => (one_div_le_one_div_of_le hr h).trans (hθ u v huv)⟩

theorem norm_circle_le (z : UnitAddCircle) : ‖z‖ ≤ 1 / 2 := by
  have := norm_le_rep z
  linarith

/-! ## Homomorphisms to `K_{p/q}` -/

theorem circularClique_colourable {p q : ℕ} [NeZero p] (hq : 0 < q) :
    CircularColourable (circularClique p q) ((p : ℝ) / q) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  refine ⟨fun x => ((x.val : ℝ) / p : ℝ), fun x y h => ?_⟩
  rw [circularClique_adj hq] at h
  have h1 : (((y.val : ℝ) / p : ℝ) : UnitAddCircle) - ((x.val : ℝ) / p : ℝ) =
      (((y - x).val : ℝ) / p : ℝ) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, ← AddCircle.coe_sub, coe_eq_zero_iff_int]
    have h2 : (((y.val : ℤ) - x.val - (y - x).val : ℤ) : ZMod p) = 0 := by simp
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    obtain ⟨k, hk⟩ := h2
    refine ⟨k, ?_⟩
    have : (y.val : ℝ) - x.val - (y - x).val = p * k := by exact_mod_cast hk
    field_simp
    exact this
  have hlt := ZMod.val_lt (y - x)
  have h3 : ((y - x).val : ℝ) + q ≤ p := by exact_mod_cast (by omega : (y - x).val + q ≤ p)
  have h4 : (q : ℝ) ≤ (y - x).val := by exact_mod_cast h.1
  rw [h1, one_div_div]
  refine norm_coe_ge ((div_le_div_iff_of_pos_right hp).2 h4) ?_
  rw [le_sub_iff_add_le, ← add_div, div_le_one hp]
  exact h3

theorem hom_circularClique_of_colourable {V : Type*} {H : SimpleGraph V} {p q : ℕ} [NeZero p]
    (hq : 0 < q) (h : CircularColourable H ((p : ℝ) / q)) :
    Nonempty (H →g circularClique p q) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  obtain ⟨θ, hθ⟩ := h
  let f : V → ZMod p := fun v => ((⌊(p : ℝ) * rep (θ v)⌋ : ℤ) : ZMod p)
  have key : ∀ u v, H.Adj u v → rep (θ u) ≤ rep (θ v) → (circularClique p q).Adj (f u) (f v) := by
    intro u v huv hle
    have h1 := hθ u v huv
    rw [one_div_div] at h1
    have h2 : θ v - θ u = ((rep (θ v) - rep (θ u) : ℝ) : UnitAddCircle) := by simp
    rw [h2] at h1
    have h3 := h1.trans (norm_coe_le_abs_sub _ 0)
    have h4 := h1.trans (norm_coe_le_abs_sub _ 1)
    have h5 := rep_mem (θ u)
    have h6 := rep_mem (θ v)
    rw [Int.cast_zero, sub_zero, abs_of_nonneg (by linarith), div_le_iff₀ hp] at h3
    rw [Int.cast_one, abs_sub_comm, abs_of_nonneg (by linarith), div_le_iff₀ hp] at h4
    set A := ⌊(p : ℝ) * rep (θ u)⌋ with hA
    set B := ⌊(p : ℝ) * rep (θ v)⌋ with hB
    have a1 := Int.floor_le ((p : ℝ) * rep (θ u))
    have a2 := Int.lt_floor_add_one ((p : ℝ) * rep (θ u))
    have b1 := Int.floor_le ((p : ℝ) * rep (θ v))
    have b2 := Int.lt_floor_add_one ((p : ℝ) * rep (θ v))
    rw [← hA] at a1 a2
    rw [← hB] at b1 b2
    have c1 : (q : ℤ) < B - A + 1 := by
      have : (q : ℝ) < B - A + 1 := by nlinarith
      exact_mod_cast this
    have c2 : B - A < p - q + 1 := by
      have : (B : ℝ) - A < p - q + 1 := by nlinarith
      exact_mod_cast this
    rw [circularClique_adj hq]
    have hv : (((f v - f u).val : ℕ) : ℤ) = B - A := by
      have : f v - f u = ((B - A : ℤ) : ZMod p) := by simp [f, hA, hB]
      rw [this, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  refine ⟨⟨f, fun {u v} huv => ?_⟩⟩
  rcases le_total (rep (θ u)) (rep (θ v)) with h | h
  · exact key u v huv h
  · exact (key v u huv.symm h).symm

theorem hom_circularClique_iff_colourable {V : Type*} {H : SimpleGraph V} {p q : ℕ} [NeZero p]
    (hq : 0 < q) :
    Nonempty (H →g circularClique p q) ↔ CircularColourable H ((p : ℝ) / q) :=
  ⟨fun ⟨f⟩ => (circularClique_colourable hq).of_hom f, hom_circularClique_of_colourable hq⟩

/-- An `n`-circular colouring is the same as a colouring with `n` colours. -/
theorem circularColourable_natCast {V : Type*} {H : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n) :
    CircularColourable H n ↔ H.Colorable n := by
  have : NeZero n := ⟨by omega⟩
  have h1 := hom_circularClique_iff_colourable (H := H) (p := n) one_pos
  rw [Nat.cast_one, div_one] at h1
  rw [← h1]
  constructor
  · rintro ⟨f⟩
    have : H.Coloring (ZMod n) := Coloring.mk f fun {u v} h => (f.map_adj h).ne
    simpa using this.colorable
  · rintro ⟨c⟩
    let e : Fin n ≃ ZMod n := Fintype.equivOfCardEq (by simp)
    refine ⟨⟨fun v => e (c v), fun {u v} h => ?_⟩⟩
    have hne : e (c v) - e (c u) ≠ 0 :=
      sub_ne_zero.2 fun h' => c.valid h (e.injective h').symm
    have h0 : (e (c v) - e (c u)).val ≠ 0 := fun h => hne ((ZMod.val_eq_zero _).1 h)
    have := ZMod.val_lt (e (c v) - e (c u))
    rw [circularClique_adj one_pos]
    omega

/-! ## The minimum is attained -/

section Finite

variable {V : Type*} [Finite V] (H : SimpleGraph V)

theorem exists_natCast_colourable : ∃ n : ℕ, 2 ≤ n ∧ CircularColourable H n := by
  classical
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V + 2, by omega, ?_⟩
  exact (circularColourable_natCast (by omega)).2 (H.colorable_of_fintype.mono (by omega))

theorem isLeast_circularChromaticNumber :
    IsLeast {r | 2 ≤ r ∧ CircularColourable H r} (circularChromaticNumber H) := by
  classical
  have := Fintype.ofFinite V
  suffices h : ∃ r, IsLeast {r | 2 ≤ r ∧ CircularColourable H r} r by
    obtain ⟨r, hr⟩ := h
    rwa [circularChromaticNumber, hr.csInf_eq]
  let E : Finset (V × V) := univ.filter fun x => H.Adj x.1 x.2
  by_cases hE : E.Nonempty
  swap
  · refine ⟨2, ⟨le_rfl, fun _ => 0, fun u v h => ?_⟩, fun r hr => hr.1⟩
    exact absurd ⟨(u, v), by simpa [E] using h⟩ hE
  let F : (V → UnitAddCircle) → ℝ := fun θ => E.inf' hE fun x => ‖θ x.2 - θ x.1‖
  have hF : Continuous F := by
    refine Continuous.finset_inf'_apply hE fun x _ => ?_
    exact ((continuous_apply x.2).sub (continuous_apply x.1)).norm
  obtain ⟨θ, -, hθ⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty) hF.continuousOn
  have hle : ∀ r, 2 ≤ r → CircularColourable H r → 1 / r ≤ F θ := by
    rintro r - ⟨φ, hφ⟩
    refine le_trans ?_ (hθ (Set.mem_univ φ))
    exact le_inf' _ _ fun x hx => hφ _ _ (by simpa [E] using hx)
  obtain ⟨n, hn, hc⟩ := exists_natCast_colourable H
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < F θ := lt_of_lt_of_le (by positivity) (hle n hn' hc)
  have hhalf : F θ ≤ 1 / 2 := by
    obtain ⟨x, hx⟩ := hE
    exact (inf'_le _ hx).trans (norm_circle_le _)
  refine ⟨1 / F θ, ⟨?_, θ, fun u v h => ?_⟩, fun r hr => ?_⟩
  · rw [le_div_iff₀ hpos]; linarith
  · rw [one_div_one_div]
    exact inf'_le (fun x : V × V => ‖θ x.2 - θ x.1‖) (b := (u, v)) (by simpa [E] using h)
  · have h0 : 0 < r := by linarith [hr.1]
    rw [div_le_iff₀ hpos]
    have := hle r hr.1 hr.2
    rwa [div_le_iff₀ h0, mul_comm] at this

/-- The minimum in the definition of the circular chromatic number is attained. -/
theorem circularColourable_circularChromaticNumber :
    CircularColourable H (circularChromaticNumber H) :=
  (isLeast_circularChromaticNumber H).1.2

theorem two_le_circularChromaticNumber : 2 ≤ circularChromaticNumber H :=
  (isLeast_circularChromaticNumber H).1.1

variable {H}

theorem circularChromaticNumber_le_iff {r : ℝ} (hr : 2 ≤ r) :
    circularChromaticNumber H ≤ r ↔ CircularColourable H r :=
  ⟨fun h => (circularColourable_circularChromaticNumber H).mono
    (by linarith [two_le_circularChromaticNumber H]) h,
    fun h => (isLeast_circularChromaticNumber H).2 ⟨hr, h⟩⟩

/-- `H → K_{p/q}` if and only if `χ_c(H) ≤ p/q`. -/
theorem hom_circularClique_iff {p q : ℕ} [NeZero p] (hq : 0 < q) (h2 : 2 * q ≤ p) :
    Nonempty (H →g circularClique p q) ↔ circularChromaticNumber H ≤ (p : ℝ) / q := by
  rw [hom_circularClique_iff_colourable hq, circularChromaticNumber_le_iff]
  rw [le_div_iff₀ (by exact_mod_cast hq)]
  exact_mod_cast h2

/-- A graph is bipartite if and only if its circular chromatic number is `2`. -/
theorem two_lt_circularChromaticNumber_iff : 2 < circularChromaticNumber H ↔ ¬ H.IsBipartite := by
  rw [← not_le, circularChromaticNumber_le_iff le_rfl]
  have := circularColourable_natCast (H := H) (n := 2) (by omega)
  rw [Nat.cast_ofNat] at this
  rw [this]

/-- The chromatic number of a graph with an edge is `⌈χ_c⌉`. -/
theorem chromaticNumber_eq_ceil (hE : ∃ u v, H.Adj u v) :
    H.chromaticNumber = (⌈circularChromaticNumber H⌉₊ : ℕ) := by
  have hiff : ∀ n : ℕ, H.Colorable n ↔ ⌈circularChromaticNumber H⌉₊ ≤ n := by
    intro n
    rw [Nat.ceil_le]
    have h2 := two_le_circularChromaticNumber H
    constructor
    · intro h
      obtain ⟨u, v, huv⟩ := hE
      have hn : 2 ≤ n := by
        obtain ⟨c⟩ := h
        by_contra hn
        have h1 := c.valid huv
        have h3 := (c u).2
        have h4 := (c v).2
        exact h1 (Fin.ext (by omega))
      exact (circularChromaticNumber_le_iff (by exact_mod_cast hn)).2
        ((circularColourable_natCast (by omega)).2 h)
    · intro h
      have hn : (2 : ℝ) ≤ n := h2.trans h
      have hn' : 2 ≤ n := by exact_mod_cast hn
      exact (circularColourable_natCast (by omega)).1 ((circularChromaticNumber_le_iff hn).1 h)
  refine le_antisymm ((hiff _).2 le_rfl).chromaticNumber_le ?_
  exact le_chromaticNumber_iff_colorable.2 fun n hn => by exact_mod_cast (hiff n).1 hn

end Finite

end PolynomialRemovalThresholdsDense

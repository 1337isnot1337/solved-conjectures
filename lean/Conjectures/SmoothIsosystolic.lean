import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff

/-!
The dynamical obstruction in §1 of results/smooth-isosystolic/EXTREMA.md.
The scalar argument uses the Wronskian instead of compactly supported index tests.
Also included are the compact variation argument in §2 and the opposite-edge
argument for projected loops from §4 of CONSTRUCTION.md.
Geometric inputs, including the construction of the first integral from the measure
and the dense orbit theorem, are hypotheses of the final result.
-/

open Set Filter Topology

namespace SmoothIsosystolic

/-- Scalar Jacobi equation along a complete geodesic with curvature function k.
The velocity is recorded separately to keep all differentiability explicit. -/
structure Jacobi (k j v : ℝ → ℝ) : Prop where
  position : ∀ t, HasDerivAt j (v t) t
  velocity : ∀ t, HasDerivAt v (-(k t) * j t) t

variable {k j v y w : ℝ → ℝ}

/-- Pair the field vanishing at the initial point with any second solution. -/
theorem wronskian (hj : Jacobi k j v) (hy : Jacobi k y w)
    (h0 : j 0 = 0) (h1 : v 0 = 1) (t : ℝ) :
    v t * y t - j t * w t = y 0 := by
  let W := fun s => v s * y s - j s * w s
  have dW : ∀ s, HasDerivAt W 0 s := by
    intro s
    have h := ((hj.velocity s).mul (hy.position s)).sub
      ((hj.position s).mul (hy.velocity s))
    rw [show (-(k s) * j s * y s + v s * w s) -
        (v s * w s + j s * (-(k s) * y s)) = 0 by ring] at h
    exact h
  have hc : W t = W 0 := is_const_of_deriv_eq_zero
    (fun s => (dW s).differentiableAt) (fun s => (dW s).deriv) t 0
  simpa [W, h0, h1] using hc

/-- A positive scalar solution forces the normalized angular Jacobi field
to be positive at every positive time. -/
theorem positive_of_companion (hj : Jacobi k j v) (hy : Jacobi k y w)
    (h0 : j 0 = 0) (h1 : v 0 = 1) (hp : ∀ s, 0 < y s)
    {t : ℝ} (ht : 0 < t) : 0 < j t := by
  have hm : StrictMono (fun s => j s / y s) := by
    apply strictMono_of_deriv_pos
    intro s
    rw [((hj.position s).fun_div (hy.position s) (hp s).ne').deriv,
      wronskian hj hy h0 h1 s]
    exact div_pos (hp 0) (pow_pos (hp s) 2)
  have h : j 0 / y 0 < j t / y t := hm ht
  rw [h0, zero_div] at h
  exact (div_pos_iff_of_pos_right (hp t)).mp h

variable {X : Type*} [TopologicalSpace X]
    {K J V : X → ℝ → ℝ} {U : Set X}

/-- Positivity persists on the closure in the space of initial directions.
The auxiliary field with initial value one need not be positive or continuous
in the direction. Its Wronskian rules out a double zero at a local minimum. -/
theorem positive_on_closure
    (hj : ∀ x, Jacobi (K x) (J x) (V x))
    (h0 : ∀ x, J x 0 = 0) (h1 : ∀ x, V x 0 = 1)
    (hc : ∀ t, Continuous (fun x => J x t))
    (hb : ∀ x, ∃ y w, Jacobi (K x) y w ∧ y 0 = 1)
    (hp : ∀ x ∈ U, ∃ y w, Jacobi (K x) y w ∧ ∀ s, 0 < y s)
    {x : X} (hx : x ∈ closure U) {t : ℝ} (ht : 0 < t) : 0 < J x t := by
  have hn : ∀ s : ℝ, 0 < s → 0 ≤ J x s := by
    intro s hs
    have hclosed : IsClosed {z | 0 ≤ J z s} := isClosed_le continuous_const (hc s)
    refine closure_minimal ?_ hclosed hx
    intro z hz
    obtain ⟨y, w, hy, hpos⟩ := hp z hz
    exact (positive_of_companion (hj z) hy (h0 z) (h1 z) hpos hs).le
  refine lt_of_le_of_ne (hn t ht) ?_
  intro he
  have hmin : IsLocalMin (J x) t := by
    show ∀ᶠ s in 𝓝 t, J x t ≤ J x s
    exact Filter.mem_of_superset (Ioi_mem_nhds ht) fun s hs => he.symm.le.trans (hn s hs)
  have hv := hmin.hasDerivAt_eq_zero ((hj x).position t)
  obtain ⟨y, w, hy, hy0⟩ := hb x
  have h := wronskian (hj x) hy (h0 x) (h1 x) t
  simp [hv, ← he, hy0] at h

/-- The fixed-period condition in the interior gives J(L) = 0 there.
Continuity propagates the zero to its boundary, while the complementary
positive fields prohibit it. Thus every geodesic has no positive conjugate time. -/
theorem no_conjugate_time [PreconnectedSpace X]
    (hj : ∀ x, Jacobi (K x) (J x) (V x))
    (h0 : ∀ x, J x 0 = 0) (h1 : ∀ x, V x 0 = 1)
    (hc : ∀ t, Continuous (fun x => J x t))
    (hb : ∀ x, ∃ y w, Jacobi (K x) y w ∧ y 0 = 1)
    {S : Set X} (hs : S ≠ univ)
    (hp : ∀ x ∈ Sᶜ, ∃ y w, Jacobi (K x) y w ∧ ∀ s, 0 < y s)
    {L : ℝ} (hL : 0 < L) (hfix : ∀ x ∈ interior S, J x L = 0) :
    ∀ x, ∀ t : ℝ, 0 < t → 0 < J x t := by
  have hzero : closure (interior S) ⊆ {x | J x L = 0} :=
    closure_minimal (fun x hx => hfix x hx) (isClosed_eq (hc L) continuous_const)
  have hi : IsClosed (interior S) := by
    apply isClosed_of_closure_subset
    intro x hx
    by_contra h
    have hu : x ∈ closure Sᶜ := by rw [closure_compl]; exact h
    exact (positive_on_closure hj h0 h1 hc hb hp hu hL).ne' (hzero hx)
  have hempty : interior S = ∅ := by
    rcases isClopen_iff.mp (show IsClopen (interior S) from ⟨hi, isOpen_interior⟩) with h | h
    · exact h
    · have hsub : interior S ⊆ S := interior_subset
      rw [h] at hsub
      exact (hs (Subset.antisymm (subset_univ _) hsub)).elim
  intro x t ht
  have hu : x ∈ closure Sᶜ := by simp [closure_compl, hempty]
  exact positive_on_closure hj h0 h1 hc hb hp hu ht

/-- Abstract obstruction on the unit tangent bundle. The orbit hypothesis
is the implication used from Eberlein's transitivity theorem. The nonconstant
first integral is supplied in the manuscript by the angular Hilbert transform. -/
theorem support_obstruction [PreconnectedSpace X]
    (hj : ∀ x, Jacobi (K x) (J x) (V x))
    (h0 : ∀ x, J x 0 = 0) (h1 : ∀ x, V x 0 = 1)
    (hc : ∀ t, Continuous (fun x => J x t))
    (hb : ∀ x, ∃ y w, Jacobi (K x) y w ∧ y 0 = 1)
    {S : Set X} (hclosed : IsClosed S) (hs : S ≠ univ)
    (hp : ∀ x ∈ Sᶜ, ∃ y w, Jacobi (K x) y w ∧ ∀ s, 0 < y s)
    {L : ℝ} (hL : 0 < L) (hfix : ∀ x ∈ interior S, J x L = 0)
    (orbit : X → ℝ → X) (hinv : ∀ x t, orbit x t ∈ S ↔ x ∈ S)
    (hdense : (∀ x, ∀ t : ℝ, 0 < t → 0 < J x t) → ∃ x, Dense (range (orbit x)))
    (F : X → ℝ) (hF : ContinuousOn F Sᶜ)
    (hfirst : ∀ x ∈ Sᶜ, ∀ t, F (orbit x t) = F x)
    (hne : ∃ a ∈ Sᶜ, ∃ b ∈ Sᶜ, F a ≠ F b) : False := by
  obtain ⟨x, hx⟩ := hdense (no_conjugate_time hj h0 h1 hc hb hs hp hL hfix)
  have hout : x ∈ Sᶜ := by
    intro h
    have hsub : range (orbit x) ⊆ S := by
      rintro _ ⟨t, rfl⟩
      exact (hinv x t).mpr h
    exact hs (Subset.antisymm (subset_univ _) (fun z _ => closure_minimal hsub hclosed (hx z)))
  have hr : range (orbit x) ⊆ Sᶜ := by
    rintro _ ⟨t, rfl⟩
    exact fun h => hout ((hinv x t).mp h)
  have he : EqOn F (fun _ => F x) (range (orbit x)) := by
    rintro _ ⟨t, rfl⟩
    exact hfirst x hout t
  have he' := he.of_subset_closure hF continuousOn_const hr (fun z _ => hx z)
  obtain ⟨a, ha, b, hbb, hab⟩ := hne
  exact hab ((he' ha).trans (he' hbb).symm)

/-- Normalized conformal variation. The compact parameter set may be taken
to consist of pairs (old length, integral of the variation) for candidate
minimizers, with their limits. The positive integral bound is required only
on the old minimizers. The formula for area uses the mean-zero condition. -/
theorem conformal_gain {C : Set X} (hC : IsCompact C) (hne : C.Nonempty)
    {len slope : X → ℝ} (hl : ContinuousOn len C) (hd : ContinuousOn slope C)
    (hbase : ∀ x ∈ C, 1 ≤ len x)
    {A B δ : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hsep : ∀ x ∈ C, len x = 1 → δ < slope x) :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      ∀ x ∈ C, 1 / A + b * t ≤ (len x + t * slope x) ^ 2 / (A + B * t ^ 2) := by
  let gap := fun x => max (len x - 1) (slope x - δ)
  have hg : ContinuousOn gap C :=
    (hl.sub (continuousOn_const (c := (1 : ℝ)))).sup (hd.sub (continuousOn_const (c := δ)))
  obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn hne hg
  obtain ⟨q, _, hlow⟩ := hC.exists_isMinOn hne hd
  have hgap : 0 < gap p := by
    rcases (hbase p hp).eq_or_lt with he | hlt
    · exact (sub_pos.mpr (hsep p hp he.symm)).trans_le (le_max_right _ _)
    · exact (sub_pos.mpr hlt).trans_le (le_max_left _ _)
  let M := max 1 (δ - slope q)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨δ / A, min (gap p / M) (A * δ / (B + 1)), div_pos hδ hA,
    lt_min (div_pos hgap hM) (by positivity), ?_⟩
  intro t ht hsmall x hx
  have htM := (lt_div_iff₀ hM).mp (lt_min_iff.mp hsmall).1
  have htB := (lt_div_iff₀ (show 0 < B + 1 by positivity)).mp (lt_min_iff.mp hsmall).2
  have hlen : 1 + δ * t ≤ len x + t * slope x := by
    rcases le_max_iff.mp (show gap p ≤ max (len x - 1) (slope x - δ) from hmin hx)
      with hlong | hsteep
    · have hbound : δ - slope x ≤ M :=
        (sub_le_sub_left (hlow hx) δ).trans (le_max_right _ _)
      linarith [mul_le_mul_of_nonneg_left hbound ht.le]
    · linarith [hbase x hx, mul_nonneg ht.le (hgap.le.trans hsteep)]
  have harea : A + B * t ^ 2 ≤ A * (1 + δ * t) := by
    linarith [mul_le_mul_of_nonneg_right (show B * t ≤ A * δ by linarith) ht.le]
  have hpos : 0 < 1 + δ * t := by positivity
  rw [show 1 / A + δ / A * t = (1 + δ * t) / A by ring,
    div_le_div_iff₀ hA (by positivity)]
  calc
    _ ≤ (1 + δ * t) * (A * (1 + δ * t)) := mul_le_mul_of_nonneg_left harea hpos.le
    _ = (1 + δ * t) ^ 2 * A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hlen 2) hA.le

/-- Colour the vertices by the component of the projected loop's complement.
An edge joins distinct, non-antipodal vertices. If every colour misses at
least two vertices, there are opposite edges crossing the partition.
The proof works for arbitrary nonempty antipodal pairs. -/
theorem opposite_crossings {P D : Type*} [Nonempty P] (τ : P → P)
    (hτ : Function.Involutive τ) (c : P → D)
    (hparts : ∀ i, ∃ j, j ≠ τ i ∧ c j ≠ c i) :
    ∃ i j, j ≠ τ i ∧ c j ≠ c i ∧ c (τ j) ≠ c (τ i) := by
  by_contra h
  have same (i j : P) (hn : j ≠ τ i) (hd : c j ≠ c i) : c (τ j) = c (τ i) :=
    by_contra fun he => h ⟨i, j, hn, hd, he⟩
  have splitPair : ∃ i, c (τ i) ≠ c i := by
    by_contra hn
    have hall (i : P) : c (τ i) = c i := by_contra fun hi => hn ⟨i, hi⟩
    obtain ⟨i⟩ := ‹Nonempty P›
    obtain ⟨j, hj, hd⟩ := hparts i
    exact hd ((hall j).symm.trans ((same i j hj hd).trans (hall i)))
  obtain ⟨i, hi⟩ := splitPair
  obtain ⟨j, hj, hd⟩ := hparts i
  obtain ⟨k, hk, he⟩ := hparts (τ i)
  have hj' := same i j hj hd
  have hk' := same (τ i) k hk he
  rw [hτ i] at hk'
  have hjn : τ j ≠ τ i := fun hji => hd (congrArg c (hτ.injective hji))
  have hjc := same i (τ j) hjn (fun e => hi (hj'.symm.trans e))
  rw [hτ j] at hjc
  have hkj : k ≠ τ j := fun e => he ((congrArg c e).trans hj')
  have hdiff : c k ≠ c j := fun e => he (e.trans hjc)
  exact hi (hj'.symm.trans ((same j k hkj hdiff).symm.trans hk'))

/-- A unit-speed parametrization visits any two points at distance at most
half its period. Only the upper speed bound and equality at the ends are used. -/
theorem loop_diameter {Y : Type*} [PseudoMetricSpace Y] {L : ℝ}
    (γ : ℝ → Y) (hloop : γ 0 = γ L)
    (hspeed : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) ≤ |t - s|)
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    2 * dist (γ s) (γ t) ≤ L := by
  have ordered (a b : ℝ) (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (hab : a ≤ b) :
      2 * dist (γ a) (γ b) ≤ L := by
    have h1 := hspeed a ha b hb
    have h2 := hspeed 0 ⟨le_rfl, ha.1.trans ha.2⟩ a ha
    have h3 := hspeed b hb L ⟨hb.1.trans hb.2, le_rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
    rw [sub_zero, abs_of_nonneg ha.1, dist_comm] at h2
    rw [abs_of_nonneg (sub_nonneg.mpr hb.2), dist_comm, ← hloop] at h3
    linarith [dist_triangle (γ a) (γ 0) (γ b)]
  rcases le_total s t with h | h
  · exact ordered s t hs ht h
  · rw [dist_comm]
    exact ordered t s ht hs h

/-- Lower bound in the genus-two construction, given the topological
partition, edge crossings, and separation of opposite edges from §3. -/
theorem projected_length_four {P D Y : Type*} [Nonempty P] [PseudoMetricSpace Y]
    (τ : P → P) (hτ : Function.Involutive τ) (c : P → D)
    (hparts : ∀ i, ∃ j, j ≠ τ i ∧ c j ≠ c i)
    (edge : P → P → Set Y) {L : ℝ} (γ : ℝ → Y) (hloop : γ 0 = γ L)
    (hspeed : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) ≤ |t - s|)
    (hcross : ∀ i j, j ≠ τ i → c j ≠ c i → ∃ t ∈ Icc 0 L, γ t ∈ edge i j)
    (hsep : ∀ i j, j ≠ τ i → j ≠ i →
      ∀ a ∈ edge i j, ∀ b ∈ edge (τ i) (τ j), 2 ≤ dist a b) : 4 ≤ L := by
  obtain ⟨i, j, hji, hc, hd⟩ := opposite_crossings τ hτ c hparts
  obtain ⟨s, hs, ha⟩ := hcross i j hji hc
  obtain ⟨t, ht, hb⟩ := hcross (τ i) (τ j) (fun e => hji (hτ.injective e)) hd
  have hdist := hsep i j hji (fun e => hc (congrArg c e)) _ ha _ hb
  linarith [loop_diameter γ hloop hspeed hs ht]

/-! The equal-sign cutoff from CONSTRUCTION.md §3. The parameter r is √2,
so a = r/2 and b = r-1. Radius equations are squared to avoid division. -/

noncomputable def cutoff (D R : ℝ) : ℝ := min D (3 / 8 + max 0 (R - 1 / 20))

noncomputable def thirdSector (r u v : ℝ) : ℝ := min (1 - |u - v|) (r - min u v)

private theorem root_bounds {r : ℝ} (hr : 0 < r) (hr2 : r ^ 2 = 2) :
    141 / 100 < r ∧ r < 142 / 100 := by
  constructor <;> nlinarith

/-- The two auxiliary formulas for D agree where the third sector meets
a signed vertex's sector. The same radius on either side then preserves equality. -/
theorem cutoff_seam {r t : ℝ} (ha : r / 2 ≤ t) (ht : t ≤ 1) (R : ℝ) :
    cutoff (thirdSector r 1 t) R = cutoff (r - t) R := by
  unfold thirdSector
  rw [abs_of_nonneg (sub_nonneg.mpr ht), min_eq_right ht, min_eq_right (by linarith : r - t ≤ 1 - (1 - t))]

/-- The cutoff is constant throughout the modified corner in all three sectors. -/
theorem cutoff_corner {r p q R : ℝ} (hr : 0 < r) (hr2 : r ^ 2 = 2)
    (hp : p ∈ Icc (0 : ℝ) (1 / 50)) (hq : q ∈ Icc (0 : ℝ) (1 / 50))
    (hR : R ^ 2 = p ^ 2 + (p - r * q) ^ 2) :
    R < 1 / 20 ∧ cutoff (r * (1 - q) - (1 - p)) R = 3 / 8 ∧
      cutoff (thirdSector r (1 - p) (1 - q)) R = 3 / 8 := by
  obtain ⟨hlo, hhi⟩ := root_bounds hr hr2
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  have hprod : r * q ≤ 3 / 100 := by
    nlinarith [mul_le_mul_of_nonneg_left hq1 hr.le]
  have hrad : R < 1 / 20 := by
    have hlow : 0 ≤ 3 / 100 + (p - r * q) := by linarith
    have hupp : 0 ≤ 3 / 100 - (p - r * q) := by linarith [mul_nonneg hr.le hq0]
    nlinarith [mul_nonneg hlow hupp, mul_le_mul_of_nonneg_left hp1 hp0]
  have hd : 3 / 8 ≤ thirdSector r (1 - p) (1 - q) := by
    apply le_min
    · have h : |1 - p - (1 - q)| ≤ 1 / 50 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · linarith [min_le_left (1 - p) (1 - q)]
  have hcut (d : ℝ) (h : 3 / 8 ≤ d) : cutoff d R = 3 / 8 := by
    unfold cutoff
    rw [max_eq_left (sub_nonpos.mpr hrad.le), add_zero, min_eq_right h]
  exact ⟨hrad, hcut _ (by linarith), hcut _ hd⟩

/-- The two halves of the edge have the same squared radius at equal distances
from their respective endpoints. A single uniform estimate protects both traces. -/
theorem cutoff_edge {r s R : ℝ} (hr : 0 < r) (hr2 : r ^ 2 = 2)
    (hs : s ∈ Icc (0 : ℝ) 1) (hR : 0 ≤ R)
    (heq : R ^ 2 = (1 - s) ^ 2 + (r - 1) ^ 2) :
    (1 - r / 2 * s) ^ 2 + (r - 1 - r / 2 * s) ^ 2 = R ^ 2 ∧
    cutoff (r / 2 * s) R = r / 2 * s ∧
    cutoff (thirdSector r s (r / 2 * s)) R = 1 - (1 - r / 2) * s := by
  obtain ⟨hlo, hhi⟩ := root_bounds hr hr2
  obtain ⟨hs0, hs1⟩ := hs
  have hrad : 39 / 100 + 3 / 10 * (1 - s) ≤ R := by
    by_contra! h
    have hprod := mul_pos (sub_pos.mpr h)
      (show 0 < 39 / 100 + 3 / 10 * (1 - s) + R by linarith)
    have hb : (41 / 100 : ℝ) ^ 2 ≤ (r - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith only [heq, hprod, hb, sq_nonneg (910 * (1 - s) - 117)]
  have hsl : r / 2 * s ≤ 71 / 100 * s := mul_le_mul_of_nonneg_right (by linarith) hs0
  have hsr : r / 2 * s ≤ s := by linarith
  have hform : thirdSector r s (r / 2 * s) = 1 - (1 - r / 2) * s := by
    unfold thirdSector
    rw [abs_of_nonneg (sub_nonneg.mpr hsr), min_eq_right hsr,
      min_eq_left (show 1 - (s - r / 2 * s) ≤ r - r / 2 * s by
        nlinarith [mul_nonneg (show 0 ≤ r - 1 by linarith) (sub_nonneg.mpr hs1)])]
    ring
  rw [hform]
  have hmax := le_max_right (0 : ℝ) (R - 1 / 20)
  refine ⟨?_, min_eq_left ?_, min_eq_left ?_⟩
  · nlinarith only [heq, congrArg (fun z : ℝ => z * s) hr2,
      congrArg (fun z : ℝ => z * s ^ 2) hr2]
  · linarith
  · linarith

end SmoothIsosystolic

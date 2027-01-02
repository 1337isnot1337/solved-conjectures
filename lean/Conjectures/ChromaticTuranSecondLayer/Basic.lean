import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Admissible graphs and the adjacency spectral radius

The admissible graphs of the chromatic Turán problem, the largest adjacency eigenvalue `rho`,
and the elementary variational and Perron facts about it.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset Matrix
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

/-- `G` contains no clique of order `r + 1` and needs at least `s` colors. -/
def Admissible {V : Type*} (r s : ℕ) (G : SimpleGraph V) : Prop :=
  G.CliqueFree (r + 1) ∧ (s : ℕ∞) ≤ G.chromaticNumber

/-- The largest eigenvalue of the adjacency matrix. -/
noncomputable def rho (G : SimpleGraph V) : ℝ := sSup (spectrum ℝ (G.adjMatrix ℝ))

/-- The number of edges. -/
noncomputable def edges (G : SimpleGraph V) : ℕ := #G.edgeFinset

/-- The sum of `x` over the neighbors of `v`. -/
noncomputable def nsum (G : SimpleGraph V) (x : V → ℝ) (v : V) : ℝ :=
  ∑ w, if G.Adj v w then x w else 0

/-- The adjacency quadratic form. -/
noncomputable def quad (G : SimpleGraph V) (x : V → ℝ) : ℝ := ∑ v, x v * nsum G x v

lemma mulVec_eq_nsum (G : SimpleGraph V) (x : V → ℝ) : G.adjMatrix ℝ *ᵥ x = nsum G x := by
  ext v
  simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, nsum, ite_mul, one_mul, zero_mul]

lemma adjMatrix_isHermitian (G : SimpleGraph V) : (G.adjMatrix ℝ).IsHermitian := by
  ext i j; simp [SimpleGraph.adj_comm]

lemma rho_isGreatest [Nonempty V] (G : SimpleGraph V) :
    IsGreatest (spectrum ℝ (G.adjMatrix ℝ)) (rho G) := by
  have h := (adjMatrix_isHermitian G).spectrum_real_eq_range_eigenvalues
  have hf : (spectrum ℝ (G.adjMatrix ℝ)).Finite := h ▸ Set.finite_range _
  have hn : (spectrum ℝ (G.adjMatrix ℝ)).Nonempty := h ▸ Set.range_nonempty _
  exact hf.isCompact.isGreatest_sSup hn

/-- Any real number with a nonzero eigenvector is at most `rho`, and conversely `rho` has one. -/
lemma exists_eig [Nonempty V] (G : SimpleGraph V) :
    ∃ x : V → ℝ, x ≠ 0 ∧ ∀ v, nsum G x v = rho G * x v := by
  have h := (rho_isGreatest G).1
  rw [(adjMatrix_isHermitian G).spectrum_real_eq_range_eigenvalues] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨⇑((adjMatrix_isHermitian G).eigenvectorBasis i), ?_, fun v => ?_⟩
  · intro h0
    have := (adjMatrix_isHermitian G).eigenvectorBasis.orthonormal.ne_zero i
    exact this (by ext v; exact congrFun h0 v)
  · have := congrFun ((adjMatrix_isHermitian G).mulVec_eigenvectorBasis i) v
    rw [mulVec_eq_nsum, hi] at this
    simpa using this

lemma quad_le [Nonempty V] (G : SimpleGraph V) (x : V → ℝ) :
    quad G x ≤ rho G * ∑ v, x v ^ 2 := by
  have hA := adjMatrix_isHermitian G
  have hle : ∀ i, hA.eigenvalues i ≤ rho G := fun i =>
    (rho_isGreatest G).2 (hA.eigenvalues_mem_spectrum_real i)
  set b := hA.eigenvectorBasis
  let X : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have e1 : ∑ v, x v ^ 2 = ∑ i, (inner ℝ (b i) X) ^ 2 := by
    have h := b.sum_inner_mul_inner X X
    have h2 : inner ℝ X X = ∑ v, x v ^ 2 := by
      simp only [PiLp.inner_apply, X, RCLike.inner_apply, conj_trivial]
      exact sum_congr rfl fun v _ => by ring
    rw [← h2, ← h]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm X (b i)]; ring
  have e2 : quad G x = ∑ i, hA.eigenvalues i * (inner ℝ (b i) X) ^ 2 := by
    let Y : EuclideanSpace ℝ V := WithLp.toLp 2 (nsum G x)
    have h := b.sum_inner_mul_inner X Y
    have h2 : inner ℝ X Y = quad G x := by
      simp only [PiLp.inner_apply, X, Y, RCLike.inner_apply, conj_trivial, quad]
      exact sum_congr rfl fun v _ => by ring
    rw [← h2, ← h]
    refine sum_congr rfl fun i _ => ?_
    have h3 : inner ℝ (b i) Y = hA.eigenvalues i * inner ℝ (b i) X := by
      have h4 := hA.mulVec_eigenvectorBasis i
      have h5 : inner ℝ (b i) Y = ∑ v, nsum G (b i) v * x v := by
        simp only [PiLp.inner_apply, Y, RCLike.inner_apply, conj_trivial, nsum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
        by_cases hh : G.Adj v w
        · simp [hh, hh.symm, mul_comm]
        · simp [hh, mt G.adj_symm hh]
      rw [h5, ← mulVec_eq_nsum]
      have h6 : ∀ v, (G.adjMatrix ℝ *ᵥ ⇑(b i)) v = hA.eigenvalues i * b i v := fun v => by
        have := congrFun h4 v
        simpa using this
      simp only [h6, PiLp.inner_apply, X, RCLike.inner_apply, conj_trivial, mul_sum]
      exact sum_congr rfl fun v _ => by ring
    rw [h3, real_inner_comm X (b i)]; ring
  rw [e1, e2, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)

lemma quad_eq_of_eig (G : SimpleGraph V) {x : V → ℝ} {t : ℝ} (h : ∀ v, nsum G x v = t * x v) :
    quad G x = t * ∑ v, x v ^ 2 := by
  rw [quad, mul_sum]
  exact sum_congr rfl fun v _ => by rw [h v]; ring

lemma sum_mul_nsum_comm (G : SimpleGraph V) (x y : V → ℝ) :
    ∑ v, x v * nsum G y v = ∑ v, y v * nsum G x v := by
  simp only [nsum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  by_cases hh : G.Adj v w
  · simp [hh, hh.symm, mul_comm]
  · simp [hh, mt G.adj_symm hh]

lemma nsum_add_smul (G : SimpleGraph V) (x y : V → ℝ) (t : ℝ) (v : V) :
    nsum G (fun w => x w + t * y w) v = nsum G x v + t * nsum G y v := by
  simp only [nsum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by split_ifs <;> ring

/-- A vector attaining the variational maximum is an eigenvector. -/
lemma eig_of_quad_eq [Nonempty V] (G : SimpleGraph V) {x : V → ℝ}
    (h : quad G x = rho G * ∑ v, x v ^ 2) (v : V) : nsum G x v = rho G * x v := by
  set y : V → ℝ := fun w => nsum G x w - rho G * x w with hy
  have key : ∀ t : ℝ, 0 ≤ t * (-2 * ∑ w, y w ^ 2) +
      t ^ 2 * (rho G * ∑ w, y w ^ 2 - quad G y) := by
    intro t
    have h1 := quad_le G (fun w => x w + t * y w)
    have h2 : quad G (fun w => x w + t * y w)
        = quad G x + 2 * t * ∑ w, y w * nsum G x w + t ^ 2 * quad G y := by
      simp only [quad, nsum_add_smul]
      have := sum_mul_nsum_comm G x y
      calc _ = ∑ w, x w * nsum G x w + t * ∑ w, x w * nsum G y w + t * ∑ w, y w * nsum G x w
            + t ^ 2 * ∑ w, y w * nsum G y w := by
            simp only [mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun w _ => by ring
        _ = _ := by rw [this]; ring
    have h3 : ∑ w, (x w + t * y w) ^ 2 = ∑ w, x w ^ 2 + 2 * t * ∑ w, y w * x w
        + t ^ 2 * ∑ w, y w ^ 2 := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun w _ => by ring
    have h4 : ∑ w, y w ^ 2 = ∑ w, y w * nsum G x w - rho G * ∑ w, y w * x w := by
      simp only [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun w _ => by simp only [hy]; ring
    rw [h2, h3, h] at h1
    have h5 : t * (-2 * ∑ w, y w ^ 2) + t ^ 2 * (rho G * ∑ w, y w ^ 2 - quad G y)
        = rho G * (∑ w, x w ^ 2 + 2 * t * ∑ w, y w * x w + t ^ 2 * ∑ w, y w ^ 2)
          - (rho G * ∑ w, x w ^ 2 + 2 * t * ∑ w, y w * nsum G x w + t ^ 2 * quad G y) := by
      linear_combination (-2 * t) * h4
    linarith
  set a := ∑ w, y w ^ 2
  set b := rho G * a - quad G y
  have ha : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := sub_nonneg.2 (quad_le G y)
  have ha0 : a = 0 := by
    by_contra hne
    have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
    have := key (a / (b + 1))
    have hb1 : 0 < b + 1 := by linarith
    have e : a / (b + 1) * (-2 * a) + (a / (b + 1)) ^ 2 * b
        = a ^ 2 / (b + 1) ^ 2 * (-b - 2) := by field_simp; ring
    rw [e] at this
    have : 0 < a ^ 2 / (b + 1) ^ 2 := by positivity
    nlinarith
  have := (sum_eq_zero_iff_of_nonneg fun w _ => sq_nonneg (y w)).1 ha0 v (mem_univ v)
  have : y v = 0 := by simpa using this
  simp only [hy] at this; linarith

lemma sum_sq_pos {x : V → ℝ} (h : x ≠ 0) : 0 < ∑ v, x v ^ 2 := by
  obtain ⟨v, hv⟩ := Function.ne_iff.1 h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨v, mem_univ v, by positivity [show x v ≠ 0 from hv]⟩

/-- There is a nonnegative eigenvector for `rho`. -/
lemma exists_perron [Nonempty V] (G : SimpleGraph V) :
    ∃ x : V → ℝ, x ≠ 0 ∧ (∀ v, 0 ≤ x v) ∧ ∀ v, nsum G x v = rho G * x v := by
  obtain ⟨x, hx, he⟩ := exists_eig G
  refine ⟨fun v => |x v|, ?_, fun v => abs_nonneg _, ?_⟩
  · intro h; apply hx; ext v; simpa using congrFun h v
  · refine eig_of_quad_eq G (le_antisymm (quad_le G _) ?_)
    have h1 : ∑ v, |x v| ^ 2 = ∑ v, x v ^ 2 := sum_congr rfl fun v _ => sq_abs _
    rw [h1, ← quad_eq_of_eig G he]
    refine sum_le_sum fun v _ => ?_
    simp only [nsum, mul_sum]
    refine sum_le_sum fun w _ => ?_
    split_ifs
    · rw [← abs_mul]; exact le_abs_self _
    · simp

/-- A test vector bounds `rho` from below. -/
lemma le_rho_of_quad [Nonempty V] (G : SimpleGraph V) {x : V → ℝ} {t : ℝ} (hx : x ≠ 0)
    (h : t * ∑ v, x v ^ 2 ≤ quad G x) : t ≤ rho G :=
  le_of_mul_le_mul_right (h.trans (quad_le G x)) (sum_sq_pos hx)

lemma lt_rho_of_quad [Nonempty V] (G : SimpleGraph V) {x : V → ℝ} {t : ℝ}
    (h : t * ∑ v, x v ^ 2 < quad G x) : t < rho G := by
  have h0 : 0 ≤ ∑ v, x v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  exact lt_of_mul_lt_mul_right (h.trans_le (quad_le G x)) h0

lemma nsum_nonneg (G : SimpleGraph V) {x : V → ℝ} (h : ∀ v, 0 ≤ x v) (v : V) :
    0 ≤ nsum G x v := sum_nonneg fun w _ => by split_ifs <;> simp [h w]

lemma rho_nonneg [Nonempty V] (G : SimpleGraph V) : 0 ≤ rho G := by
  obtain ⟨x, hx, h0, he⟩ := exists_perron G
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hx
  have hpos : 0 < x v := lt_of_le_of_ne (h0 v) (Ne.symm hv)
  have := nsum_nonneg G h0 v
  rw [he] at this
  exact le_of_mul_le_mul_right (by simpa using this) hpos

/-- Transport of the quadratic form along an injective homomorphism. -/
lemma rho_le_of_injective [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : Function.Injective f) (h : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) : rho G ≤ rho H := by
  have : Nonempty W := ⟨f (Classical.arbitrary V)⟩
  obtain ⟨x, hx, h0, he⟩ := exists_perron G
  set y : W → ℝ := fun w => ∑ v, if f v = w then x v else 0 with hy
  have hyf : ∀ v, y (f v) = x v := fun v => by
    simp only [hy]
    rw [sum_eq_single v (fun u _ hu => ite_eq_right fun h => hu (hf h)) (by simp)]
    simp
  have hy0 : ∀ w, 0 ≤ y w := fun w => sum_nonneg fun v _ => by split_ifs <;> simp [h0 v]
  have hsumf : ∀ g : W → ℝ, (∀ w, 0 ≤ g w) → ∑ v, g (f v) ≤ ∑ w, g w := fun g hg => by
    rw [← sum_image (f := g) (g := f) (s := univ) (fun a _ b _ h => hf h)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hg w
  have hsumeq : ∀ g : W → ℝ, (∀ w, y w = 0 → g w = 0) → ∑ w, g w = ∑ v, g (f v) := fun g hg => by
    rw [← sum_image (f := g) (g := f) (s := univ) (fun a _ b _ h => hf h)]
    refine (sum_subset (subset_univ _) fun w _ hw => hg w ?_).symm
    simp only [mem_image, mem_univ, true_and, not_exists] at hw
    exact sum_eq_zero fun v _ => ite_eq_right (hw v)
  refine le_rho_of_quad H (x := y) ?_ ?_
  · intro h; apply hx; ext v; rw [← hyf, h]; rfl
  · rw [hsumeq _ (fun w hw => by rw [hw]; simp)]
    simp only [hyf]
    rw [← quad_eq_of_eig G he, quad, quad,
      hsumeq (fun w => y w * nsum H y w) (fun w hw => by simp [hw])]
    refine sum_le_sum fun v _ => ?_
    rw [hyf]
    refine mul_le_mul_of_nonneg_left ?_ (h0 v)
    refine le_trans ?_ (hsumf (fun w => if H.Adj (f v) w then y w else 0)
      fun w => by split_ifs <;> simp [hy0 w])
    refine sum_le_sum fun w _ => ?_
    by_cases hh : G.Adj v w
    · simp [hh, h _ _ hh, hyf]
    · simp only [hh, ite_false]; split_ifs <;> simp [hyf, h0 w]

lemma rho_eq_of_iso [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    rho G = rho H := by
  have : Nonempty W := ⟨e (Classical.arbitrary V)⟩
  exact le_antisymm (rho_le_of_injective e e.injective fun u v h => e.map_rel_iff.2 h)
    (rho_le_of_injective e.symm e.symm.injective fun u v h => e.symm.map_rel_iff.2 h)

lemma edges_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    edges G = edges H := by
  unfold edges
  exact e.card_edgeFinset_eq

lemma Admissible.of_iso {V W : Type*} {r s : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : Admissible r s G) : Admissible r s H :=
  ⟨h.1.comap ⟨e.symm.toEmbedding.toCopy⟩, h.2.trans (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)⟩

end ChromaticTuranSecondLayer

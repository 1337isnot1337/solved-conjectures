import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# The adjacency operator of an infinite graph with a local spectral bound

Let `G` be an infinite connected graph of degree `v` in which adjacent vertices have `k` common
neighbours. Suppose the adjacency form of every link is at most
`θ ‖g‖² + (k - θ) / v * (∑ g)²`. Then the adjacency operator on `ℓ²(V)` has norm at most
`ρ = v θ / (k - θ)`. The statement used later is `sum_sq_adj_le`, which speaks of
square-summable functions only.

The spectral argument is replaced by two elementary facts about symmetric operators on a real
Hilbert space, `gap_of_sq_ge` and `norm_sq_le_of_form_le`.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace WeetmanLocalFinite

/-! ### Two facts about symmetric operators -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Let `K` be a positive symmetric operator with trivial kernel and `K² ≥ δ K`. Then `K ≥ δ`. -/
theorem gap_of_sq_ge [CompleteSpace H] (K : H →L[ℝ] H) (hsymm : ∀ x y, ⟪K x, y⟫_ℝ = ⟪x, K y⟫_ℝ)
    (hpos : ∀ x, 0 ≤ ⟪K x, x⟫_ℝ) (hker : ∀ x, K x = 0 → x = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsq : ∀ x, δ * ⟪K x, x⟫_ℝ ≤ ‖K x‖ ^ 2) (x : H) : δ * ‖x‖ ^ 2 ≤ ⟪K x, x⟫_ℝ := by
  have hdense : Dense (Set.range K) := by
    have h1 : (LinearMap.range K.toLinearMap).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro y hy
      refine hker y (ext_inner_left ℝ fun z => ?_)
      rw [← hsymm, inner_zero_right]
      exact (Submodule.mem_orthogonal _ _).1 hy (K z) ⟨z, rfl⟩
    have := Submodule.dense_iff_topologicalClosure_eq_top.2 h1
    exact this
  have hclosed : IsClosed {x : H | δ * ‖x‖ ^ 2 ≤ ⟪K x, x⟫_ℝ} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine hclosed.closure_subset_iff.2 ?_ (hdense x)
  rintro _ ⟨z, rfl⟩
  have h1 := hpos (K z - δ • z)
  have h2 : ⟪K (K z - δ • z), K z - δ • z⟫_ℝ
      = ⟪K (K z), K z⟫_ℝ - 2 * δ * ‖K z‖ ^ 2 + δ ^ 2 * ⟪K z, z⟫_ℝ := by
    have h3 : ⟪K (K z), z⟫_ℝ = ‖K z‖ ^ 2 := by rw [hsymm, real_inner_self_eq_norm_sq]
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, h3, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]; ring
  rw [h2] at h1
  have h4 := mul_le_mul_of_nonneg_left (hsq z) hδ
  change δ * ‖K z‖ ^ 2 ≤ ⟪K (K z), K z⟫_ℝ
  nlinarith

/-- A symmetric operator whose form lies between `-ρ` and `ρ` has norm at most `ρ`. -/
theorem norm_sq_le_of_form_le (A : H →L[ℝ] H) (hsymm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hle : ∀ x, ⟪A x, x⟫_ℝ ≤ ρ * ‖x‖ ^ 2) (hge : ∀ x, -(ρ * ‖x‖ ^ 2) ≤ ⟪A x, x⟫_ℝ)
    (x : H) : ‖A x‖ ^ 2 ≤ ρ ^ 2 * ‖x‖ ^ 2 := by
  have h1 := hge (ρ • x - A x)
  have h2 := hle (ρ • x + A x)
  have h3 : ⟪A (A x), x⟫_ℝ = ‖A x‖ ^ 2 := by rw [hsymm, real_inner_self_eq_norm_sq]
  have e0 : ⟪x, A x⟫_ℝ = ⟪A x, x⟫_ℝ := (hsymm x x).symm
  rw [← real_inner_self_eq_norm_sq, map_sub, map_smul] at h1
  rw [← real_inner_self_eq_norm_sq, map_add, map_smul] at h2
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial, h3, e0, real_inner_self_eq_norm_sq] at h1 h2
  have h5 : 0 ≤ 2 * ρ * (ρ ^ 2 * ‖x‖ ^ 2 - ‖A x‖ ^ 2) := by nlinarith
  have := nonneg_of_mul_nonneg_right h5 (by positivity)
  linarith

end Hilbert

/-! ### Sums over directed edges -/

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- Summability over all pairs `(x, y)` with `y` a neighbour of `x`. -/
def DartSummable (G : SimpleGraph V) [G.LocallyFinite] (F : V → V → ℝ) : Prop :=
  Summable fun p : (x : V) × G.neighborFinset x => F p.1 p.2

/-- Reversal of directed edges. -/
def dartSwap (G : SimpleGraph V) [G.LocallyFinite] :
    ((x : V) × G.neighborFinset x) ≃ ((x : V) × G.neighborFinset x) where
  toFun p := ⟨p.2, p.1, by
    have := p.2.2; rw [SimpleGraph.mem_neighborFinset] at this ⊢; exact this.symm⟩
  invFun p := ⟨p.2, p.1, by
    have := p.2.2; rw [SimpleGraph.mem_neighborFinset] at this ⊢; exact this.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem DartSummable.swap {F : V → V → ℝ} (h : DartSummable G F) :
    DartSummable G fun x y => F y x :=
  (dartSwap G).summable_iff.2 h

theorem DartSummable.tsum_eq {F : V → V → ℝ} (h : DartSummable G F) :
    ∑' p : (x : V) × G.neighborFinset x, F p.1 p.2 = ∑' x, ∑ y ∈ G.neighborFinset x, F x y := by
  rw [Summable.tsum_sigma' (fun _ => Summable.of_finite) h]
  refine tsum_congr fun x => ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (G.neighborFinset x) fun y => F x y

theorem DartSummable.summable {F : V → V → ℝ} (h : DartSummable G F) :
    Summable fun x => ∑ y ∈ G.neighborFinset x, F x y := by
  refine (Summable.sigma h).congr fun x => ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (G.neighborFinset x) fun y => F x y

/-- An edge sum may be taken from either end. -/
theorem DartSummable.tsum_swap {F : V → V → ℝ} (h : DartSummable G F) :
    ∑' x, ∑ y ∈ G.neighborFinset x, F x y = ∑' x, ∑ y ∈ G.neighborFinset x, F y x := by
  rw [← h.tsum_eq, ← h.swap.tsum_eq]
  exact ((dartSwap G).tsum_eq fun p => F p.1 p.2).symm

/-- In a graph of bounded degree, an edge function bounded by a summable function of the two ends
is summable. -/
theorem dartSummable_of_le {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) {F : V → V → ℝ}
    {a b : V → ℝ} (ha : Summable a) (hb : Summable b) (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (h : ∀ x y, |F x y| ≤ a x + b y) : DartSummable G F := by
  have key : ∀ a : V → ℝ, Summable a → (∀ x, 0 ≤ a x) → DartSummable G fun x _ => a x := by
    intro a ha ha0
    refine (summable_sigma_of_nonneg fun p => ha0 p.1).2 ⟨fun _ => Summable.of_finite, ?_⟩
    refine (ha.mul_left (v : ℝ)).congr fun x => ?_
    rw [tsum_fintype]; simp [hdeg]
  refine Summable.of_norm_bounded ((key a ha ha0).add (key b hb hb0).swap) fun p => ?_
  exact h _ _

/-! ### The operator -/

theorem memlp_iff {f : V → ℝ} : Memℓp f 2 ↔ Summable fun x => f x ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

/-- The sum over the neighbours. -/
def nbrSum (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, f y

theorem dartSummable_mul {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) {f g : V → ℝ}
    (hf : Summable fun x => f x ^ 2) (hg : Summable fun x => g x ^ 2) :
    DartSummable G fun x y => f x * g y := by
  refine dartSummable_of_le hdeg hf hg (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) fun x y => ?_
  rw [abs_mul]
  nlinarith [sq_nonneg (|f x| - |g y|), sq_abs (f x), sq_abs (g y)]

theorem nbrSum_sq_le {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) (f : V → ℝ) (x : V) :
    nbrSum G f x ^ 2 ≤ v * ∑ y ∈ G.neighborFinset x, f y ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset x) (f := f)
  rwa [hdeg] at this

theorem dartSummable_snd {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) {f : V → ℝ}
    (hf : Summable fun x => f x ^ 2) : DartSummable G fun _ y => f y ^ 2 :=
  dartSummable_of_le hdeg (a := 0) summable_zero hf (fun _ => le_rfl) (fun _ => sq_nonneg _)
    fun x y => by simp

theorem summable_nbrSum_sq {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) {f : V → ℝ}
    (hf : Summable fun x => f x ^ 2) : Summable fun x => nbrSum G f x ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (nbrSum_sq_le hdeg f)
    ((dartSummable_snd hdeg hf).summable.mul_left _)

theorem tsum_nbrs_sq {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) {f : V → ℝ}
    (hf : Summable fun x => f x ^ 2) :
    ∑' x, ∑ y ∈ G.neighborFinset x, f y ^ 2 = v * ∑' x, f x ^ 2 := by
  rw [(dartSummable_snd hdeg hf).tsum_swap, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [sum_const, hdeg, nsmul_eq_mul]

theorem norm_sq_eq (f : lp (fun _ : V => ℝ) 2) : ‖f‖ ^ 2 = ∑' x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  exact tsum_congr fun x => by simp [sq]

theorem inner_eq (f g : lp (fun _ : V => ℝ) 2) : ⟪f, g⟫_ℝ = ∑' x, f x * g x := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun x => by simp [mul_comm]

theorem summable_sq (f : lp (fun _ : V => ℝ) 2) : Summable fun x => f x ^ 2 :=
  memlp_iff.1 (lp.memℓp f)

/-- The adjacency operator of a graph of degree `v` on `ℓ²(V)`. -/
def adjOp {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) :
    lp (fun _ : V => ℝ) 2 →L[ℝ] lp (fun _ : V => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨nbrSum G f, memlp_iff.2 (summable_nbrSum_sq hdeg (summable_sq f))⟩
      map_add' := fun f g => by
        ext x; exact sum_add_distrib
      map_smul' := fun c f => by
        ext x; exact (mul_sum _ _ _).symm }
    v fun f => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, norm_sq_eq, norm_sq_eq]
      calc ∑' x, nbrSum G f x ^ 2
          ≤ ∑' x, v * ∑ y ∈ G.neighborFinset x, f y ^ 2 :=
            (summable_nbrSum_sq hdeg (summable_sq f)).tsum_le_tsum (nbrSum_sq_le hdeg f)
              ((dartSummable_snd hdeg (summable_sq f)).summable.mul_left _)
        _ = _ := by rw [tsum_mul_left, tsum_nbrs_sq hdeg (summable_sq f)]; ring

theorem adjOp_apply {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) (f : lp (fun _ : V => ℝ) 2)
    (x : V) : adjOp hdeg f x = nbrSum G f x := rfl

theorem adjOp_symm {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v)
    (f g : lp (fun _ : V => ℝ) 2) : ⟪adjOp hdeg f, g⟫_ℝ = ⟪f, adjOp hdeg g⟫_ℝ := by
  rw [inner_eq, inner_eq]
  have h := (dartSummable_mul hdeg (summable_sq f) (summable_sq g)).tsum_swap
  calc ∑' x, adjOp hdeg f x * g x = ∑' x, ∑ y ∈ G.neighborFinset x, f y * g x :=
        tsum_congr fun x => by rw [adjOp_apply, nbrSum, sum_mul]
    _ = ∑' x, ∑ y ∈ G.neighborFinset x, f x * g y := h.symm
    _ = _ := tsum_congr fun x => by rw [adjOp_apply, nbrSum, mul_sum]

theorem adjOp_form {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) (f : lp (fun _ : V => ℝ) 2) :
    ⟪adjOp hdeg f, f⟫_ℝ = ∑' x, ∑ y ∈ G.neighborFinset x, f x * f y := by
  rw [adjOp_symm, inner_eq]
  exact tsum_congr fun x => by rw [adjOp_apply, nbrSum, mul_sum]

/-- `⟨(v - A) f, f⟩` is half the sum of `(f x - f y)²` over directed edges. -/
theorem laplace_sum {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v)
    {f : V → ℝ} (hf : Summable fun x => f x ^ 2) :
    DartSummable G (fun x y => (f x - f y) ^ 2) ∧
      ∑' x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2
        = 2 * (v * ∑' x, f x ^ 2 - ∑' x, ∑ y ∈ G.neighborFinset x, f x * f y) := by
  have h1 := dartSummable_snd hdeg hf
  have h2 := dartSummable_mul hdeg hf hf
  have h3 : DartSummable G (fun x y => f x ^ 2 + f y ^ 2 - 2 * (f x * f y)) :=
    (h1.swap.add h1).sub (h2.mul_left 2)
  have h4 : (fun x y => (f x - f y) ^ 2) = fun x y => f x ^ 2 + f y ^ 2 - 2 * (f x * f y) := by
    funext x y; ring
  have h5 : ∀ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2
      = (∑ y ∈ G.neighborFinset x, f x ^ 2 + ∑ y ∈ G.neighborFinset x, f y ^ 2)
        - 2 * ∑ y ∈ G.neighborFinset x, f x * f y := by
    intro x
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  refine ⟨by rw [h4]; exact h3, ?_⟩
  rw [tsum_congr h5, ((h1.swap.summable).add h1.summable).tsum_sub ((h2.summable).mul_left 2),
    (h1.swap.summable).tsum_add h1.summable, tsum_mul_left, ← h1.tsum_swap, tsum_nbrs_sq hdeg hf]
  ring

theorem two_mul_laplace_form {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v)
    (f : lp (fun _ : V => ℝ) 2) :
    DartSummable G (fun x y => (f x - f y) ^ 2) ∧
      ∑' x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2
        = 2 * (v * ‖f‖ ^ 2 - ⟪adjOp hdeg f, f⟫_ℝ) := by
  rw [adjOp_form, norm_sq_eq]
  exact laplace_sum hdeg (summable_sq f)

/-- On an infinite connected graph `v` is not an eigenvalue. -/
theorem eq_zero_of_eigen {v : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v) (hc : G.Connected)
    [Infinite V] (f : lp (fun _ : V => ℝ) 2) (hf : ⟪adjOp hdeg f, f⟫_ℝ = v * ‖f‖ ^ 2) : f = 0 := by
  obtain ⟨h1, h2⟩ := two_mul_laplace_form hdeg f
  rw [hf, sub_self, mul_zero] at h2
  have h3 : ∀ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 = 0 := by
    have := (h1.summable.hasSum_iff.2 h2)
    exact congrFun ((hasSum_zero_iff_of_nonneg
      (fun x => sum_nonneg fun _ _ => sq_nonneg _)).1 this)
  have h4 : ∀ x y, G.Adj x y → f x = f y := by
    intro x y hxy
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (h3 x) y (by simpa using hxy)
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this)
  have h5 : ∀ x y, f x = f y := by
    intro x y
    obtain ⟨p⟩ := hc.preconnected x y
    induction p with
    | nil => rfl
    | cons h _ ih => exact (h4 _ _ h).trans ih
  obtain ⟨o⟩ := hc.nonempty
  have h6 : Summable fun _ : V => f o ^ 2 := (summable_sq f).congr fun x => by rw [h5 x o]
  have h7 : f o ^ 2 = 0 := (summable_const_iff _).1 h6
  ext x
  rw [h5 x o]
  simpa using h7

variable [DecidableEq V]

/-- The double count: each edge lies in `k` links. -/
theorem link_form_sum {v k : ℕ} (hdeg : ∀ x, #(G.neighborFinset x) = v)
    (hedge : ∀ x y, G.Adj x y → #(G.neighborFinset x ∩ G.neighborFinset y) = k)
    (f : lp (fun _ : V => ℝ) 2) :
    (Summable fun x => ∑ y ∈ G.neighborFinset x,
        ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, f y * f z) ∧
      ∑' x, ∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, f y * f z
        = k * ⟪adjOp hdeg f, f⟫_ℝ := by
  classical
  have hf := summable_sq f
  have hs : Summable fun y => (∑ z ∈ G.neighborFinset y, f z ^ 2) :=
    (dartSummable_snd hdeg hf).summable
  have h1 : DartSummable G
      fun x y => ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, f y * f z := by
    refine dartSummable_of_le hdeg (a := 0)
      (b := fun y => (v : ℝ) * f y ^ 2 + ∑ z ∈ G.neighborFinset y, f z ^ 2) summable_zero
      ((hf.mul_left _).add hs) (fun _ => le_rfl)
      (fun y => add_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) fun x y => ?_
    calc |∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, f y * f z|
        ≤ ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, |f y * f z| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ G.neighborFinset y, |f y * f z| :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _
      _ ≤ ∑ z ∈ G.neighborFinset y, (f y ^ 2 + f z ^ 2) := sum_le_sum fun z _ => by
          rw [abs_mul]
          nlinarith [sq_nonneg (|f y| - |f z|), sq_abs (f y), sq_abs (f z)]
      _ = _ := by
          rw [sum_add_distrib, sum_const, hdeg, nsmul_eq_mul]; simp
  refine ⟨h1.summable, ?_⟩
  rw [h1.tsum_swap, adjOp_form, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [mul_sum]
  have h2 : ∀ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset y ∩ G.neighborFinset x, f x * f z
      = ∑ z ∈ G.neighborFinset x, if G.Adj y z then f x * f z else 0 := by
    intro y _
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext z; simp [and_comm]
  rw [sum_congr rfl h2, sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← hedge x z (by simpa using hz)]
  congr 3
  ext y; simp [G.adj_comm]

/-- **The norm bound.** With the spectral bound for the links, the neighbour sums of a
square-summable function `f` satisfy `‖A f‖ ≤ ρ ‖f‖`, where `ρ = v θ / (k - θ)`. -/
theorem sum_sq_adj_le {v k : ℕ} {θ : ℝ} (hv : 0 < v)
    (hdeg : ∀ x, #(G.neighborFinset x) = v)
    (hedge : ∀ x y, G.Adj x y → #(G.neighborFinset x ∩ G.neighborFinset y) = k)
    (hc : G.Connected) [Infinite V] (h0 : 0 < θ) (hθ : 2 * θ < k)
    (hlink : ∀ x, ∀ g : V → ℝ, ∑ y ∈ G.neighborFinset x,
        ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, g y * g z
      ≤ θ * ∑ y ∈ G.neighborFinset x, g y ^ 2
        + (k - θ) / v * (∑ y ∈ G.neighborFinset x, g y) ^ 2)
    {f : V → ℝ} (hf : Summable fun x => f x ^ 2) :
    ∑' x, nbrSum G f x ^ 2 ≤ (v * (θ / (k - θ))) ^ 2 * ∑' x, f x ^ 2 := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hkθ : 0 < k - θ := by linarith
  set ρ : ℝ := v * (θ / (k - θ)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρv : ρ ≤ v := by
    rw [hρ]
    have : θ / (k - θ) ≤ 1 := by rw [div_le_one hkθ]; linarith
    nlinarith
  set A := adjOp hdeg
  have hquad : ∀ f : lp (fun _ : V => ℝ) 2,
      k * ⟪A f, f⟫_ℝ ≤ θ * (v * ‖f‖ ^ 2) + (k - θ) / v * ‖A f‖ ^ 2 := by
    intro f
    obtain ⟨h1, h2⟩ := link_form_sum hdeg hedge f
    have hf := summable_sq f
    have h3 := (dartSummable_snd hdeg hf).summable
    have h4 := summable_nbrSum_sq hdeg hf
    have h5 := h1.tsum_le_tsum (fun x => hlink x f) ((h3.mul_left θ).add (h4.mul_left _))
    have h6 := (h3.mul_left θ).tsum_add (h4.mul_left ((k - θ) / v))
    rw [tsum_mul_left, tsum_mul_left, tsum_nbrs_sq hdeg hf] at h6
    rw [norm_sq_eq, norm_sq_eq, ← h2]
    exact h5.trans_eq h6
  let K : lp (fun _ : V => ℝ) 2 →L[ℝ] lp (fun _ : V => ℝ) 2 :=
    (v : ℝ) • ContinuousLinearMap.id ℝ _ - A
  have hK : ∀ f, K f = (v : ℝ) • f - A f := fun _ => rfl
  have hKf : ∀ f, ⟪K f, f⟫_ℝ = v * ‖f‖ ^ 2 - ⟪A f, f⟫_ℝ := fun f => by
    rw [hK, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
  have hle : ∀ f, ⟪A f, f⟫_ℝ ≤ ρ * ‖f‖ ^ 2 := by
    intro f
    have h1 := gap_of_sq_ge K
      (fun f g => by
        rw [hK, hK, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          adjOp_symm hdeg f g]; simp [A])
      (fun f => by
        rw [hKf]
        have h2 := (two_mul_laplace_form hdeg f).2
        have h3 : 0 ≤ ∑' x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 :=
          tsum_nonneg fun x => sum_nonneg fun _ _ => sq_nonneg _
        linarith)
      (fun f hf => by
        refine eq_zero_of_eigen hdeg hc f ?_
        have h2 := hKf f
        rw [hf, inner_zero_left] at h2
        linarith)
      (δ := v - ρ) (by linarith)
      (fun f => by
        have h2 : ‖K f‖ ^ 2 = v ^ 2 * ‖f‖ ^ 2 - 2 * v * ⟪A f, f⟫_ℝ + ‖A f‖ ^ 2 := by
          rw [hK, norm_sub_sq_real, inner_smul_left, norm_smul, mul_pow, real_inner_comm]
          simp; ring
        rw [h2, hKf]
        have h3 := hquad f
        have h4 : ρ * (k - θ) = v * θ := by rw [hρ]; field_simp
        have h5 : (k * ⟪A f, f⟫_ℝ - θ * (v * ‖f‖ ^ 2)) * v ≤ (k - θ) * ‖A f‖ ^ 2 := by
          have h6 := mul_le_mul_of_nonneg_right h3 hv'.le
          have h7 : (θ * (v * ‖f‖ ^ 2) + (k - θ) / v * ‖A f‖ ^ 2) * v
              = θ * (v * ‖f‖ ^ 2) * v + (k - θ) * ‖A f‖ ^ 2 := by field_simp
          rw [h7] at h6; linarith
        refine le_of_mul_le_mul_left ?_ hkθ
        linear_combination h5 + (⟪A f, f⟫_ℝ - v * ‖f‖ ^ 2) * h4)
      f
    rw [hKf] at h1; linarith
  have hge : ∀ f, -(ρ * ‖f‖ ^ 2) ≤ ⟪A f, f⟫_ℝ := by
    intro f
    have hf := summable_sq f
    have habs : Summable fun x => |f x| ^ 2 := by simpa using hf
    let f' : lp (fun _ : V => ℝ) 2 := ⟨fun x => |f x|, memlp_iff.2 habs⟩
    have h1 := hle f'
    have h2 : ‖f'‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]; exact tsum_congr fun x => sq_abs (f x)
    rw [h2, adjOp_form] at h1
    rw [adjOp_form]
    have h3 := (dartSummable_mul hdeg (summable_sq f') (summable_sq f')).summable
    have h4 := (dartSummable_mul hdeg hf hf).summable
    have h5 : ∀ x, 0 ≤ ∑ y ∈ G.neighborFinset x, f x * f y
        + ∑ y ∈ G.neighborFinset x, f' x * f' y := fun x => by
      rw [← sum_add_distrib]
      refine sum_nonneg fun y _ => ?_
      change 0 ≤ f x * f y + |f x| * |f y|
      rw [← abs_mul]; linarith [neg_abs_le (f x * f y)]
    have h6 : 0 ≤ ∑' x, (∑ y ∈ G.neighborFinset x, f x * f y
        + ∑ y ∈ G.neighborFinset x, f' x * f' y) := tsum_nonneg h5
    rw [h4.tsum_add h3] at h6
    linarith
  have := norm_sq_le_of_form_le A (adjOp_symm hdeg) hρ0 hle hge ⟨f, memlp_iff.2 hf⟩
  rw [norm_sq_eq, norm_sq_eq] at this
  exact this

end WeetmanLocalFinite

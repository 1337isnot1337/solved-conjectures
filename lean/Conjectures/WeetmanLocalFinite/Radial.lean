import Conjectures.WeetmanLocalFinite.Growth
import Conjectures.WeetmanLocalFinite.Link
import Conjectures.WeetmanLocalFinite.Numeric
import Conjectures.WeetmanLocalFinite.Operator

/-!
# The radial test function

This file puts the parts together. It assumes that `G` is infinite, connected and has the local
structure, tests the norm bound on `f x = s ^ (-dist o x)`, and derives the scalar inequality that
`numeric` contradicts. The result is `finite_of_link`.
-/

open Finset

noncomputable section

namespace WeetmanLocalFinite

variable {V : Type*} {G : SimpleGraph V}

/-! ### From the link graphs to neighbourhoods in `G` -/

section Transfer

variable [G.LocallyFinite]

theorem card_link (x : V) (p : V → Prop) [DecidablePred p] :
    #{z : G.neighborSet x | p z} = #{z ∈ G.neighborFinset x | p z} := by
  rw [card_filter, card_filter]
  exact (sum_subtype _ (fun y => by simp) fun y => if p y then 1 else 0).symm

theorem sum_link (x : V) (g : V → ℝ) :
    ∑ z : G.neighborSet x, g z = ∑ z ∈ G.neighborFinset x, g z :=
  (sum_subtype _ (fun y => by simp) g).symm

/-- Link graphs that are links in the sense of `Link` give the local structure in `G`. -/
theorem localLinks_of_link [DecidableEq V] [DecidableRel G.Adj] {v k q : ℕ}
    (hcard : ∀ x, Fintype.card (G.neighborSet x) = v)
    (h : ∀ x, Link (G.induce (G.neighborSet x)) k q) : LocalLinks G v k q where
  deg x := by rw [SimpleGraph.card_neighborFinset_eq_degree, ← hcard x,
    SimpleGraph.card_neighborSet_eq_degree]
  edge x y hxy := by
    rw [← (h x).reg ⟨y, hxy⟩]
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    rw [card_link x fun z => G.Adj y z]
    congr 1; ext z; simp
  tri x y z hxy hxz hyz := by
    rw [← (h x).adj ⟨y, hxy⟩ ⟨z, hxz⟩ hyz]
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    rw [card_link x fun w => G.Adj y w ∧ G.Adj z w]
    congr 2; ext w; simp
  ex x a b hxa hxb hne hab := by
    obtain ⟨w, hw⟩ := (h x).exists_common (u := ⟨a, hxa⟩) (w := ⟨b, hxb⟩)
      (fun hh => hne (congrArg Subtype.val hh)) hab
    exact ⟨w, w.2, hw⟩
  un x a b u w ha hb hu hw huw h1 h2 h3 h4 := by
    rcases (h x).eq_or_adj (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (u := ⟨u, hu⟩) (w := ⟨w, hw⟩)
      (fun hh => huw (congrArg Subtype.val hh)) h1 h2 h3 h4 with h5 | h5
    · exact Or.inl (congrArg Subtype.val h5)
    · exact Or.inr h5

end Transfer

/-! ### Radial sums -/

section Radial

open scoped Classical

variable [G.LocallyFinite]

/-- The neighbours of `x` one step closer to `o`. -/
def preds (G : SimpleGraph V) [G.LocallyFinite] (o x : V) : Finset V :=
  {y ∈ G.neighborFinset x | G.dist o y + 1 = G.dist o x}

/-- The neighbours of `x` one step farther from `o`. -/
def succs (G : SimpleGraph V) [G.LocallyFinite] (o x : V) : Finset V :=
  {y ∈ G.neighborFinset x | G.dist o y = G.dist o x + 1}

theorem summable_radial (hc : G.Connected) (o : V) {z : ℝ} (hz : 0 ≤ z)
    (h : Summable fun i => (#(sphere hc o i) : ℝ) * z ^ i) :
    Summable fun x => z ^ G.dist o x := by
  refine summable_of_sum_le (c := ∑' i, (#(sphere hc o i) : ℝ) * z ^ i)
    (fun x => by positivity) fun T => ?_
  rw [← sum_fiberwise_of_maps_to (t := T.image (G.dist o)) (g := G.dist o)
    fun x hx => mem_image_of_mem _ hx]
  refine le_trans (sum_le_sum fun i _ => ?_)
    (h.sum_le_tsum (T.image (G.dist o)) fun i _ => by positivity)
  rw [sum_congr rfl (g := fun _ => z ^ i) fun x hx => by rw [(mem_filter.1 hx).2], sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card fun x hx => (mem_sphere hc).2 (mem_filter.1 hx).2

variable {v k q : ℕ}

/-- The neighbour sum of the radial function `t ^ dist o x`. -/
theorem nbrSum_radial (hc : G.Connected) (hdeg : ∀ x, #(G.neighborFinset x) = v) (o : V) {t : ℝ}
    (ht : 0 < t) (x : V) :
    nbrSum G (fun x => t ^ G.dist o x) x
      = t ^ G.dist o x * (v - #(succs G o x) + (1 / t - 1) * #(preds G o x)
          + t * #(succs G o x)) := by
  have h1 : ∀ y ∈ G.neighborFinset x, t ^ G.dist o y
      = t ^ G.dist o x * (1 + (t - 1) * (if G.dist o y = G.dist o x + 1 then 1 else 0)
        + (1 / t - 1) * (if G.dist o y + 1 = G.dist o x then 1 else 0)) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    have e1 := dist_le_succ hc o hy
    have e2 := dist_le_succ hc o hy.symm
    rcases (by omega : G.dist o y = G.dist o x + 1 ∨ G.dist o y + 1 = G.dist o x
      ∨ G.dist o y = G.dist o x) with h | h | h
    · have h' : ¬ (G.dist o x + 1 + 1 = G.dist o x) := by omega
      rw [h]; simp only [h', ite_true, ite_false, pow_succ]; ring
    · rw [← h]
      have : ¬ (G.dist o y = G.dist o y + 1 + 1) := by omega
      simp only [this, ite_true, ite_false, pow_succ]; field_simp; ring
    · rw [h]; simp
  rw [nbrSum, sum_congr rfl h1, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← card_filter_cast, ← card_filter_cast, sum_const, hdeg, nsmul_eq_mul]
  simp only [succs, preds]; ring
where
  card_filter_cast {s : Finset V} {p : V → Prop} [DecidablePred p] :
      ((#{y ∈ s | p y} : ℕ) : ℝ) = ∑ y ∈ s, if p y then 1 else 0 := by
    rw [card_filter]; push_cast; rfl

/-- Each outward edge is counted at both of its ends. -/
theorem sum_succs_eq (hdeg : ∀ x, #(G.neighborFinset x) = v) (o : V) {t : ℝ} (ht : 0 < t)
    (hf : Summable fun x => (t ^ G.dist o x) ^ 2) :
    (Summable fun x => (#(succs G o x) : ℝ) * (t ^ G.dist o x) ^ 2) ∧
    (Summable fun x => (#(preds G o x) : ℝ) * (t ^ G.dist o x) ^ 2) ∧
    t ^ 2 * ∑' x, (#(succs G o x) : ℝ) * (t ^ G.dist o x) ^ 2
      = ∑' x, (#(preds G o x) : ℝ) * (t ^ G.dist o x) ^ 2 := by
  have h1 : DartSummable G fun x y =>
      if G.dist o y = G.dist o x + 1 then (t ^ G.dist o x) ^ 2 else 0 := by
    refine dartSummable_of_le hdeg hf (b := 0) summable_zero (fun _ => sq_nonneg _)
      (fun _ => le_rfl) fun x y => ?_
    split_ifs
    · rw [abs_of_nonneg (sq_nonneg _)]; simp
    · simp; positivity
  have h2 : ∀ x, ∑ y ∈ G.neighborFinset x,
      (if G.dist o y = G.dist o x + 1 then (t ^ G.dist o x) ^ 2 else 0)
        = (#(succs G o x) : ℝ) * (t ^ G.dist o x) ^ 2 := by
    intro x; rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  have h3 : ∀ x, ∑ y ∈ G.neighborFinset x,
      (if G.dist o x = G.dist o y + 1 then (t ^ G.dist o y) ^ 2 else 0)
        = (1 / t ^ 2) * ((#(preds G o x) : ℝ) * (t ^ G.dist o x) ^ 2) := by
    intro x
    rw [← sum_filter, sum_congr rfl (g := fun _ => 1 / t ^ 2 * (t ^ G.dist o x) ^ 2), sum_const,
      nsmul_eq_mul]
    · have : ({y ∈ G.neighborFinset x | G.dist o x = G.dist o y + 1} : Finset V)
          = preds G o x := filter_congr fun y _ => eq_comm
      rw [this]; ring
    · intro y hy
      rw [(mem_filter.1 hy).2, pow_succ]; field_simp; ring
  have h4 := h1.tsum_swap
  rw [tsum_congr h2, tsum_congr h3, tsum_mul_left] at h4
  refine ⟨h1.summable.congr h2, ?_, ?_⟩
  · refine ((h1.swap.summable.congr h3).mul_left (t ^ 2)).congr fun x => ?_
    field_simp
  · rw [h4]; field_simp

/-- Elimination of the edge counts from the two averaged inequalities. -/
theorem scalar_elim {k v ℓ s t S B C : ℝ} (hk0 : 0 < k) (hv : 0 < v) (hs1 : 1 < s) (hS : 0 < S)
    (ht : t = 1 / s) (hBC : t ^ 2 * B = C)
    (m1 : v * S - B + (s - 1) * C + t * B ≤ v * ℓ * S)
    (m2 : 31 / 32 * k * C ≤ v * S - B + (v * ℓ) ^ 2 / (k * (s - 1)) * S) :
    (31 / 32 * k + 2 * s - 1) * (1 - ℓ)
      ≤ ℓ * (s - 1) ^ 2 + ℓ ^ 2 * v / k * (s - 1) := by
  have hs0 : 0 < s := by linarith
  have hs1' : 0 < s - 1 := by linarith
  have hB : B = s ^ 2 * C := by rw [← hBC, ht]; field_simp
  have htB : t * B = s * C := by rw [hB, ht]; field_simp
  rw [htB, hB] at m1
  rw [hB] at m2
  obtain ⟨e, he⟩ : ∃ e, e = (v * ℓ) ^ 2 / (k * (s - 1)) := ⟨_, rfl⟩
  rw [← he] at m2
  have n1 : (v - v * ℓ) * S ≤ (s - 1) ^ 2 * C := by linarith
  have n2 : (31 / 32 * k + 2 * s - 1) * C ≤ (v * ℓ + e) * S := by linarith
  have hcoef : 0 < 31 / 32 * k + 2 * s - 1 := by linarith
  have n3 : (31 / 32 * k + 2 * s - 1) * (v - v * ℓ) * S ≤ (s - 1) ^ 2 * (v * ℓ + e) * S := by
    calc _ = (31 / 32 * k + 2 * s - 1) * ((v - v * ℓ) * S) := by ring
      _ ≤ (31 / 32 * k + 2 * s - 1) * ((s - 1) ^ 2 * C) := mul_le_mul_of_nonneg_left n1 hcoef.le
      _ = (s - 1) ^ 2 * ((31 / 32 * k + 2 * s - 1) * C) := by ring
      _ ≤ (s - 1) ^ 2 * ((v * ℓ + e) * S) := mul_le_mul_of_nonneg_left n2 (sq_nonneg _)
      _ = _ := by ring
  have n4 := le_of_mul_le_mul_right n3 hS
  refine le_of_mul_le_mul_left (a := v) ?_ hv
  calc v * ((31 / 32 * k + 2 * s - 1) * (1 - ℓ))
      = (31 / 32 * k + 2 * s - 1) * (v - v * ℓ) := by ring
    _ ≤ _ := n4
    _ = _ := by rw [he]; field_simp

/-- The scalar inequality that an infinite graph would satisfy for every `s` above the growth
rate. -/
theorem scalar_of_infinite [Infinite V] (h : LocalLinks G v k q) (hc : G.Connected)
    {θ : ℝ} (h0 : 0 < θ) (hθk : 2 * θ < k) (hv : 0 < v)
    (hlink : ∀ x, ∀ g : V → ℝ, ∑ y ∈ G.neighborFinset x,
        ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, g y * g z
      ≤ θ * ∑ y ∈ G.neighborFinset x, g y ^ 2
        + (k - θ) / v * (∑ y ∈ G.neighborFinset x, g y) ^ 2)
    (o : V) (hexp : ∀ x, 31 / 32 * (k : ℝ) * #(preds G o x)
      ≤ (v - #(succs G o x)) * (1 + 4 * #(preds G o x) / k))
    {s : ℝ} (hs1 : 1 < s) (hs : ((q - 1) * (k - q) / 2 : ℝ) < s ^ 2) :
    (31 / 32 * k + 2 * s - 1) * (1 - θ / (k - θ))
      ≤ θ / (k - θ) * (s - 1) ^ 2 + (θ / (k - θ)) ^ 2 * v / k * (s - 1) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hk0 : (0 : ℝ) < k := by linarith
  have hκ : (0 : ℝ) < k - θ := by linarith
  have hs0 : 0 < s := by linarith
  have ht : 0 < 1 / s := by positivity
  set t := 1 / s with htdef
  have hf : Summable fun x => (t ^ G.dist o x) ^ 2 := by
    have h1 := summable_radial hc o (z := t ^ 2) (by positivity)
      (h.summable_sphere hc o (by positivity) (by
        rw [htdef, one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]; exact hs))
    refine h1.congr fun x => ?_
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hnorm := sum_sq_adj_le hv h.deg h.edge hc h0 hθk hlink hf
  have hsZ := summable_nbrSum_sq h.deg hf
  obtain ⟨sB, sC, hBC⟩ := sum_succs_eq h.deg o ht hf
  set f : V → ℝ := fun x => t ^ G.dist o x with hfdef
  set ℓ := θ / (k - θ) with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hℓ1 : ℓ < 1 := by rw [hℓ, div_lt_one hκ]; linarith
  set ρ : ℝ := v * ℓ with hρ
  have hρ0 : 0 < ρ := by positivity
  set S := ∑' x, f x ^ 2
  set B := ∑' x, (#(succs G o x) : ℝ) * f x ^ 2
  set C := ∑' x, (#(preds G o x) : ℝ) * f x ^ 2
  have hS : 0 < S := hf.tsum_pos (fun x => sq_nonneg _) o (by simp)
  have hB0 : 0 ≤ B := tsum_nonneg fun x => by positivity
  have hZ : ∀ x, nbrSum G f x = f x * (v - #(succs G o x) + (s - 1) * #(preds G o x)
      + t * #(succs G o x)) := by
    intro x
    have := nbrSum_radial hc h.deg o ht x
    rw [htdef, one_div_one_div] at this
    rw [hfdef, htdef]; exact this
  have hU : ∀ x, (0 : ℝ) ≤ v - #(succs G o x) := by
    intro x
    rw [← h.deg x, sub_nonneg]
    exact_mod_cast card_le_card (filter_subset _ _)
  -- the first moment
  have m1 : v * S - B + (s - 1) * C + t * B ≤ ρ * S := by
    have h1 : ∀ x, 2 * ρ * (v * f x ^ 2 - #(succs G o x) * f x ^ 2
        + (s - 1) * (#(preds G o x) * f x ^ 2) + t * (#(succs G o x) * f x ^ 2))
        ≤ nbrSum G f x ^ 2 + ρ ^ 2 * f x ^ 2 := by
      intro x
      rw [hZ]
      nlinarith [mul_nonneg (sq_nonneg (f x)) (sq_nonneg (v - #(succs G o x)
        + (s - 1) * #(preds G o x) + t * #(succs G o x) - ρ))]
    have e1 := (((hf.mul_left (v : ℝ)).sub sB).add (sC.mul_left (s - 1))).add (sB.mul_left t)
    have h2 := (e1.mul_left (2 * ρ)).tsum_le_tsum h1 (hsZ.add (hf.mul_left (ρ ^ 2)))
    rw [tsum_mul_left, (((hf.mul_left (v : ℝ)).sub sB).add (sC.mul_left (s - 1))).tsum_add
      (sB.mul_left t), ((hf.mul_left (v : ℝ)).sub sB).tsum_add (sC.mul_left (s - 1)),
      (hf.mul_left (v : ℝ)).tsum_sub sB, hsZ.tsum_add (hf.mul_left (ρ ^ 2)), tsum_mul_left,
      tsum_mul_left, tsum_mul_left, tsum_mul_left] at h2
    refine le_of_mul_le_mul_left (a := 2 * ρ) ?_ (by positivity)
    calc _ ≤ _ := h2
      _ ≤ _ := by linarith
  -- the averaged expansion inequality
  have m2 : 31 / 32 * k * C ≤ v * S - B + ρ ^ 2 / (k * (s - 1)) * S := by
    have hks : 0 < k * (s - 1) := mul_pos hk0 (by linarith)
    have h1 : ∀ x, 31 / 32 * k * (#(preds G o x) * f x ^ 2)
        ≤ v * f x ^ 2 - #(succs G o x) * f x ^ 2 + 1 / (k * (s - 1)) * nbrSum G f x ^ 2 := by
      intro x
      have h2 := hexp x
      have h3 := hU x
      rw [hZ]
      set U : ℝ := v - #(succs G o x) with hUdef
      set c : ℝ := (#(preds G o x) : ℝ)
      have hc0 : 0 ≤ c := Nat.cast_nonneg _
      have h4 : 0 ≤ t * (#(succs G o x) : ℝ) := by positivity
      have h5 : 4 * ((s - 1) * (U * c)) ≤ (U + (s - 1) * c + t * #(succs G o x)) ^ 2 := by
        have h6 : 0 ≤ (s - 1) * c := mul_nonneg (by linarith) hc0
        nlinarith [sq_nonneg (U - (s - 1) * c), mul_nonneg h4 (add_nonneg h3 h6)]
      have h7 : 4 * (U * c) / k
          ≤ 1 / (k * (s - 1)) * (U + (s - 1) * c + t * #(succs G o x)) ^ 2 := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ hk0 hks]
        nlinarith
      have h8 : U * (1 + 4 * c / k) = U + 4 * (U * c) / k := by ring
      rw [h8] at h2
      have h9 := mul_le_mul_of_nonneg_right (h2.trans (add_le_add_right h7 U)) (sq_nonneg (f x))
      have h10 : (v : ℝ) * f x ^ 2 - #(succs G o x) * f x ^ 2 = U * f x ^ 2 := by
        rw [hUdef]; ring
      rw [h10]
      linarith
    have h2 := (sC.mul_left (31 / 32 * (k : ℝ))).tsum_le_tsum h1
      (((hf.mul_left (v : ℝ)).sub sB).add (hsZ.mul_left _))
    rw [tsum_mul_left, ((hf.mul_left (v : ℝ)).sub sB).tsum_add (hsZ.mul_left _),
      (hf.mul_left (v : ℝ)).tsum_sub sB, tsum_mul_left, tsum_mul_left] at h2
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 1 / (k * (s - 1)))
    have h4 : 1 / (k * (s - 1)) * (ρ ^ 2 * S) = ρ ^ 2 / (k * (s - 1)) * S := by ring
    rw [← h4]; linarith
  exact scalar_elim hk0 hv' hs1 hS (by rw [htdef]) hBC m1 m2

end Radial

/-! ### The conclusion -/

section Final

open scoped Classical

variable [G.LocallyFinite]

/-- **Finiteness for links with parameters `(v, k, q - 1, 1)`.** -/
theorem finite_of_link {v k q : ℕ} (hq : 1 ≤ q) (hc : G.Connected)
    (hcard : ∀ x, Fintype.card (G.neighborSet x) = v)
    (hH : ∀ x, G.induce (G.neighborSet x) ≠ ⊤)
    (h : ∀ x, Link (G.induce (G.neighborSet x)) k q) : Finite V := by
  have hL := localLinks_of_link hcard h
  rcases hq.eq_or_lt with rfl | hq2
  · exact hL.finite_of_q_eq_one hc
  by_contra hfin
  have : Infinite V := not_finite_iff_infinite.1 hfin
  obtain ⟨o⟩ := hc.nonempty
  have hk := (h o).degree_lower_bound (hH o)
  have hw : ∀ x, Nonempty (G.neighborSet x) := by
    intro x
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hH x (by ext a; exact hne.elim a)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hk' : (q : ℝ) * (q + 1) ≤ k := by exact_mod_cast hk
  have hk6 : (6 : ℝ) ≤ k := by nlinarith
  have hv : (v : ℝ) = 1 + k + k * (k - q) := by
    rw [← hcard o]; exact (h o).card_eq (hw o).some
  have hvpos : 0 < v := by rw [← hcard o]; exact Fintype.card_pos_iff.2 (hw o)
  -- the positive nonprincipal eigenvalue
  obtain ⟨θ, h0, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ^ 2 = (q - 2) * θ + (k - 1) := by
    set r := Real.sqrt ((q - 2) ^ 2 + 4 * (k - 1)) with hr
    have hr2 : r ^ 2 = (q - 2) ^ 2 + 4 * (k - 1) := Real.sq_sqrt (by nlinarith)
    have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith)
    exact ⟨((q - 2) + r) / 2, by linarith, by nlinarith⟩
  have hθq : (q : ℝ) - 2 < 2 * θ := by nlinarith
  have hθk : 2 * θ < k := by
    by_contra! hcon
    rcases (by omega : q = 2 ∨ 3 ≤ q) with h2 | h3
    · subst h2; norm_num at hθ; nlinarith
    · have h3' : (3 : ℝ) ≤ q := by exact_mod_cast h3
      have := Link.theta_sq_le hk h0 hθ
      nlinarith
  have hlink : ∀ x, ∀ g : V → ℝ, ∑ y ∈ G.neighborFinset x,
        ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, g y * g z
      ≤ θ * ∑ y ∈ G.neighborFinset x, g y ^ 2
        + (k - θ) / v * (∑ y ∈ G.neighborFinset x, g y) ^ 2 := by
    intro x g
    have h1 := (h x).quadratic_form_le (hw x).some hθ hθq (fun z => g z)
    rw [hcard x, sum_link x fun z => g z ^ 2, sum_link x g] at h1
    refine le_of_eq_of_le ?_ h1
    rw [← sum_link x fun y => ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, g y * g z]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_filter]
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    rw [sum_link x fun z => if G.Adj y z then g y * g z else 0, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext z; simp
  have hexp : ∀ x, 31 / 32 * (k : ℝ) * #(preds G o x)
      ≤ (v - #(succs G o x)) * (1 + 4 * #(preds G o x) / k) := by
    intro x
    have h1 := (h x).expansion hq2 hk h0 hθ
      ({z : G.neighborSet x | G.dist o z + 1 = G.dist o x} : Finset (G.neighborSet x))
    rw [card_link x fun z => G.dist o z + 1 = G.dist o x] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h2 := hL.deg x
    rw [← card_filter_add_card_filter_not (fun y => G.dist o y = G.dist o x + 1)] at h2
    have h3 : (v : ℝ) - #(succs G o x)
        = #{y ∈ G.neighborFinset x | ¬ G.dist o y = G.dist o x + 1} := by
      rw [← h2]; push_cast; simp only [succs]; ring
    rw [h3, ← card_link x fun y => ¬ G.dist o y = G.dist o x + 1]
    refine Nat.cast_le.2 (card_le_card fun z hz => ?_)
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rcases hz with hz | ⟨u, hu, huz⟩
    · omega
    · have := dist_le_succ hc o (show G.Adj u z from huz); omega
  set L : ℝ := (q - 1) * (k - q) / 2 with hLdef
  have hL1 : 1 < L := by rw [hLdef]; nlinarith
  have key : ∀ s ∈ Set.Ioi (Real.sqrt L), (31 / 32 * k + 2 * s - 1) * (1 - θ / (k - θ))
      ≤ θ / (k - θ) * (s - 1) ^ 2 + (θ / (k - θ)) ^ 2 * v / k * (s - 1) := by
    intro s hs
    have h1 : 1 < Real.sqrt L := by rw [Real.lt_sqrt zero_le_one]; simpa using hL1
    exact scalar_of_infinite hL hc h0 hθk hvpos hlink o hexp (h1.trans hs)
      ((Real.sqrt_lt' (by linarith [Set.mem_Ioi.1 hs])).1 hs)
  have hclosed : IsClosed {s : ℝ | (31 / 32 * k + 2 * s - 1) * (1 - θ / (k - θ))
      ≤ θ / (k - θ) * (s - 1) ^ 2 + (θ / (k - θ)) ^ 2 * v / k * (s - 1)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hlim := hclosed.closure_subset_iff.2 key
    (by rw [closure_Ioi]; exact Set.self_mem_Ici : Real.sqrt L ∈ closure (Set.Ioi (Real.sqrt L)))
  rw [Set.mem_ofPred_eq] at hlim
  refine absurd hlim (not_le.2 ?_)
  refine numeric ?_ hk' h0 hθ hθk hv ?_ (Real.sq_sqrt (by linarith))
  · rcases (by omega : q = 2 ∨ 3 ≤ q) with h2 | h3
    · exact Or.inl (by exact_mod_cast h2)
    · exact Or.inr (by exact_mod_cast h3)
  · exact (Real.one_le_sqrt).2 hL1.le

end Final

end WeetmanLocalFinite

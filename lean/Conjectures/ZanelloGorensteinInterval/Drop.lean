import Conjectures.ZanelloGorensteinInterval.Numerics
import Conjectures.GorensteinHilbertMinima.Necessity

/-!
# An initial drop forces a square-zero subspace

Let `V` generate a finite-dimensional commutative algebra with a perfect pairing of `V ^ l` and
`V ^ (d - l)`, as in a Gorenstein algebra of socle degree `d`. If the dimension drops from `V` to
`V ^ 2`, a subspace `W` of `V` for which `dim W - dim (V * W)` is largest, of least dimension among
these, has square zero. The dimensions of the quotient by its annihilator are the partial sums of a
sequence that satisfies Macaulay's bound. When the first two dimensions are extremal, this
determines all of them.

This argument is that of the theorem on pairs of entries in `GorensteinHilbertMinima`, which holds
over every field. It replaces the differentiation argument of the written proof.
-/

namespace ZanelloGorensteinInterval

open Module Submodule
open GorensteinHilbertMinima (shad divs divs_mono Nondeg annIdeal exists_extremal finrank_rad rad
  rad_le mem_rad finrank_map_add_inf hall_of_pow hall_descend exists_sequence divs_le_of_shad)

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [Module.Finite k A]
  {V : Submodule k A}

/-- The quotient map by the annihilator of `W`. -/
def annQuo (W : Submodule k A) : A →ₗ[k] A ⧸ annIdeal W :=
  (Ideal.Quotient.mkₐ k (annIdeal W)).toLinearMap

omit [Module.Finite k A] in
theorem mem_ker_annQuo {W : Submodule k A} {a : A} :
    a ∈ LinearMap.ker (annQuo W) ↔ ∀ w ∈ W, a * w = 0 :=
  LinearMap.mem_ker.trans Ideal.Quotient.eq_zero_iff_mem

omit [Module.Finite k A] in
theorem mul_mem_pow {a b : ℕ} {x y : A} (hx : x ∈ V ^ a) (hy : y ∈ V ^ b) :
    x * y ∈ V ^ (a + b) := by
  rw [pow_add]
  exact mul_mem_mul hx hy

/-- The dimensions of the quotient by the annihilator of `W` are those of the multiples of `W`. -/
theorem finrank_annQuo_add {φ : A →ₗ[k] k} {N : ℕ} (hφ : Nondeg V φ (N + 1)) {W : Submodule k A}
    (hW : W ≤ V) {l p : ℕ} (hlp : l + p = N) {Y : Submodule k A} (hY : Y ≤ V ^ l) :
    finrank k (Y.map (annQuo W)) + finrank k (rad φ (V ^ p * W) Y) =
      finrank k (V ^ p * W : Submodule k A) := by
  have h1 := finrank_map_add_inf Y (annQuo W)
  have h2 := finrank_rad φ Y (V ^ p * W)
  have h3 : Y ⊓ LinearMap.ker (annQuo W) = rad φ Y (V ^ p * W) := by
    ext a
    rw [mem_inf, mem_ker_annQuo, mem_rad]
    refine and_congr_right fun ha ↦ ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
    · induction hy using Submodule.mul_induction_on' with
      | mem_mul_mem c hc w hw => rw [mul_left_comm, h w hw, mul_zero, map_zero]
      | add y _ z _ hy hz => rw [mul_add, map_add, hy, hz, add_zero]
    · exact hφ.eq_zero (l := l) (p := 1) (q := p) (by omega)
        (fun w hw ↦ mul_mem_pow (hY ha) (by rw [pow_one]; exact hW hw))
        fun w hw c hc ↦ h _ (mul_mem_mul hc hw)
  rw [h3] at h1
  omega

theorem finrank_annQuo {φ : A →ₗ[k] k} {N : ℕ} (hφ : Nondeg V φ (N + 1)) {W : Submodule k A}
    (hW : W ≤ V) {l p : ℕ} (hlp : l + p = N) :
    finrank k ((V ^ l).map (annQuo W)) = finrank k (V ^ p * W : Submodule k A) := by
  have h1 := finrank_annQuo_add hφ hW hlp (le_refl (V ^ l))
  have h2 : rad φ (V ^ p * W) (V ^ l) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hle : V ^ p * W ≤ V ^ (p + 1) := by rw [pow_succ]; exact mul_le_mul' le_rfl hW
    refine hφ (p + 1) (by omega) y (hle hy.1) fun b hb ↦ hy.2 b ?_
    rwa [show N + 1 - (p + 1) = l by omega] at hb
  rwa [h2, finrank_bot, add_zero] at h1

/-- **An initial drop** gives a square-zero subspace and a sequence that satisfies Macaulay's
bound. -/
theorem exists_square_zero {φ : A →ₗ[k] k} {N : ℕ} (hφ : Nondeg V φ (N + 1 + 1)) (hN : 1 ≤ N)
    (hdrop : finrank k ↥(V ^ 2) < finrank k ↥V) :
    ∃ W ≤ V, (∀ w ∈ W, ∀ w' ∈ W, w * w' = 0) ∧ ∃ x : ℕ → ℕ, (∀ l, shad l (x (l + 1)) ≤ x l) ∧
      (∀ l ≤ N + 1, ∑ j ∈ Finset.range (l + 1), x j = finrank k ((V ^ l).map (annQuo W))) ∧
      ∑ j ∈ Finset.range (N + 2), x j + ∑ j ∈ Finset.range 2, x j ≤ finrank k V ∧
      finrank k V + x 2 ≤ finrank k ↥(V ^ 2) + x (N + 1) := by
  obtain ⟨W, hW, hmax, hmin⟩ := exists_extremal V
    (fun U ↦ finrank k U - finrank k (V * U : Submodule k A)) fun U ↦ Nat.sub_le _ _
  have hWpos : finrank k (V * W : Submodule k A) < finrank k W := by
    have := hmax V le_rfl
    rw [← sq] at this
    omega
  have hmax' : ∀ U ≤ V, finrank k U + finrank k (V * W : Submodule k A)
      ≤ finrank k W + finrank k (V * U : Submodule k A) := by
    intro U hU
    have := hmax U hU
    omega
  -- the products of members of `W` vanish
  have hsq : ∀ w ∈ W, ∀ w' ∈ W, w * w' = 0 := by
    have h1 : ∀ a ∈ V ^ (N - 1), ∀ w ∈ W, ∀ v ∈ V * W, φ (a * (w * v)) = 0 := by
      intro a ha
      let ψ := φ ∘ₗ LinearMap.mulLeft k a
      have h2 := finrank_rad ψ W (V * W)
      have h3 : V * rad ψ W (V * W) ≤ rad ψ (V * W) W := by
        rw [mul_le]
        intro x hx y hy
        refine ⟨mul_mem_mul hx hy.1, fun w hw ↦ ?_⟩
        rw [show x * y * w = y * (x * w) by ring]
        exact hy.2 _ (mul_mem_mul hx hw)
      have h4 := finrank_mono (R := k) h3
      have h5 := hmin (rad ψ W (V * W)) ((rad_le _ _ _).trans hW) (by omega)
      have h6 : rad ψ W (V * W) = W := eq_of_le_of_finrank_le (rad_le _ _ _) h5
      intro w hw v hv
      exact (h6.ge hw).2 v hv
    intro w hw w' hw'
    refine hφ 2 (by omega) _ (by rw [sq]; exact mul_mem_mul (hW hw) (hW hw')) fun b hb ↦ ?_
    rw [show N + 1 + 1 - 2 = N - 1 + 1 by omega, pow_succ] at hb
    induction hb using Submodule.mul_induction_on' with
    | mem_mul_mem a ha x hx =>
      rw [show w * w' * (a * x) = a * (w * (x * w')) by ring]
      exact h1 a ha w hw _ (mul_mem_mul hx hw')
    | add y _ z _ hy hz => rw [mul_add, map_add, hy, hz, add_zero]
  refine ⟨W, hW, hsq, ?_⟩
  -- the quotient by the annihilator of `W`
  let q := annQuo W
  let V' := V.map q
  have hV' : ∀ l, V' ^ l = (V ^ l).map q := fun l ↦
    (Submodule.map_pow V (Ideal.Quotient.mkₐ k (annIdeal W)) l).symm
  have hq : ∀ X Y : Submodule k A, (X * Y).map q = X.map q * Y.map q := fun X Y ↦
    Submodule.map_mul X Y (Ideal.Quotient.mkₐ k (annIdeal W))
  have hc : ∀ l p, l + p = N + 1 →
      finrank k ↥(V' ^ l) = finrank k (V ^ p * W : Submodule k A) := fun l p hlp ↦ by
    rw [hV']
    exact finrank_annQuo hφ hW hlp
  have hcD : finrank k ↥(V' ^ (N + 1)) = finrank k W := by
    rw [hc _ 0 (add_zero _), pow_zero, one_mul]
  have hcN : finrank k ↥(V' ^ N) = finrank k (V * W : Submodule k A) := by
    rw [hc N 1 rfl, pow_one]
  have hJ : ∀ l, finrank k ↥(V' ^ l) + finrank k (V ^ l ⊓ LinearMap.ker q : Submodule k A)
      = finrank k ↥(V ^ l) := fun l ↦ by rw [hV']; exact finrank_map_add_inf _ _
  have hWi : finrank k W ≤ finrank k (V ⊓ LinearMap.ker q : Submodule k A) :=
    finrank_mono fun w hw ↦ ⟨hW hw, mem_ker_annQuo.2 fun w' hw' ↦ hsq w hw w' hw'⟩
  have hJi : finrank k (V * (V ⊓ LinearMap.ker q) : Submodule k A)
      ≤ finrank k (V ^ 2 ⊓ LinearMap.ker q : Submodule k A) := by
    refine finrank_mono (mul_le.2 fun x hx y hy ↦ ⟨?_, mem_ker_annQuo.2 fun w hw ↦ ?_⟩)
    · rw [sq]
      exact mul_mem_mul hx hy.1
    · rw [mul_assoc, mem_ker_annQuo.1 hy.2 w hw, mul_zero]
  have h4 := hmax' _ (inf_le_left : V ⊓ LinearMap.ker q ≤ V)
  -- multiplication does not lower dimensions
  have hallN : ∀ Y ≤ V' ^ N, finrank k Y ≤ finrank k (V' * Y : Submodule k (A ⧸ annIdeal W)) := by
    intro Y hY
    let Y' := V ^ N ⊓ Y.comap q
    have hY' : Y'.map q = Y := by
      refine le_antisymm (map_le_iff_le_comap.2 inf_le_right) fun y hy ↦ ?_
      have h1 := hY hy
      rw [hV'] at h1
      obtain ⟨a, ha, rfl⟩ := h1
      exact mem_map_of_mem ⟨ha, hy⟩
    have h1 := finrank_annQuo_add hφ hW (l := N) (p := 1) rfl (Y := Y') inf_le_left
    have h2 := finrank_annQuo_add hφ hW (l := N + 1) (p := 0) (add_zero _) (Y := V * Y') (by
      rw [pow_succ']
      exact mul_le_mul' le_rfl inf_le_left)
    change finrank k ((V * Y').map q) + _ = _ at h2
    rw [hq, hY', pow_zero, one_mul] at h2
    change finrank k (V' * Y : Submodule k (A ⧸ annIdeal W)) + _ = _ at h2
    change finrank k (Y'.map q) + _ = _ at h1
    rw [hY', pow_one] at h1
    have h3 : V * rad φ W (V * Y') ≤ rad φ (V * W) Y' := by
      rw [mul_le]
      intro x hx w hw
      refine ⟨mul_mem_mul hx hw.1, fun y hy ↦ ?_⟩
      rw [show x * w * y = w * (x * y) by ring]
      exact hw.2 _ (mul_mem_mul hx hy)
    have h5 := finrank_mono (R := k) h3
    have h6 := hmax' _ ((rad_le φ W (V * Y')).trans hW)
    omega
  have hall : ∀ l ≤ N, ∀ Y ≤ V' ^ l,
      finrank k Y ≤ finrank k (V' * Y : Submodule k (A ⧸ annIdeal W)) := by
    intro l hl
    refine hall_descend hl hallN fun b hb hb0 ↦ ?_
    rw [hV'] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    by_contra! h
    refine hb0 (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
    refine hφ.eq_zero (l := l) (p := 1) (q := N - l + 1) (by omega)
      (fun w hw ↦ mul_mem_pow ha (by rw [pow_one]; exact hW hw)) fun w hw c hc ↦ ?_
    rw [pow_succ] at hc
    induction hc using Submodule.mul_induction_on' with
    | mem_mul_mem c hc x hx =>
      have h1 : q c * q a = 0 := h _ (by rw [hV']; exact mem_map_of_mem hc)
      have h2 : c * a ∈ annIdeal W := by
        refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
        rw [map_mul]
        exact h1
      rw [show a * (c * x * w) = x * (c * a * w) by ring, h2 w hw, mul_zero, map_zero]
    | add y _ z _ hy hz => rw [add_mul, mul_add, map_add, hy, hz, add_zero]
  obtain ⟨x, hx, hxe, -⟩ := exists_sequence V' N (N + 1) (by omega) hall
  refine ⟨x, hx, fun l hl ↦ (hxe l hl).trans (by rw [hV']), ?_, ?_⟩
  · have h1 := hxe (N + 1) le_rfl
    have h2 : ∑ j ∈ Finset.range 2, x j = _ := hxe 1 (by omega)
    have h3 := hJ 1
    rw [pow_one V] at h3
    rw [show N + 1 + 1 = N + 2 by rfl] at h1
    omega
  · have h1 := hxe (N + 1) le_rfl
    have h2 := hxe N (by omega)
    have h3 : ∑ j ∈ Finset.range 2, x j = _ := hxe 1 (by omega)
    have h5 := hxe 2 (by omega)
    have h6 := hJ 1
    have h7 := hJ 2
    rw [pow_one V] at h6
    rw [Finset.sum_range_succ] at h1 h5
    omega

/-- **The initial drop lemma** for an algebra with a perfect pairing. Here `d = N + 2` is the socle
degree, and the number `b_l` of the divisors of degree `l` of the first `q` monomials of degree
`N + 1` is `divs l (N + 1 - l) q`. -/
theorem initial_drop_pairing {φ : A →ₗ[k] k} {N q : ℕ} (hφ : Nondeg V φ (N + 1 + 1)) (hN : 1 ≤ N)
    (hq : divs 2 (N - 1) q < q) (hq' : divs 2 (N - 1) (q - 1) = divs 2 (N - 1) q)
    (h1 : finrank k V = ∑ a ∈ Finset.range (N + 2), divs a (N + 1 - a) q +
      ∑ a ∈ Finset.range 2, divs a (N + 1 - a) q)
    (h2 : finrank k ↥(V ^ 2) = ∑ a ∈ Finset.range (N + 1), divs a (N + 1 - a) q +
      ∑ a ∈ Finset.range 3, divs a (N + 1 - a) q) :
    ∃ W ≤ V, (∀ w ∈ W, ∀ w' ∈ W, w * w' = 0) ∧
      finrank k W = ∑ a ∈ Finset.range (N + 2), divs a (N + 1 - a) q ∧
      ∀ l ≤ N + 1, finrank k ((V ^ l).map (annQuo W)) =
        ∑ a ∈ Finset.range (l + 1), divs a (N + 1 - a) q := by
  have h3 : ∑ a ∈ Finset.range (N + 2), divs a (N + 1 - a) q =
      ∑ a ∈ Finset.range (N + 1), divs a (N + 1 - a) q + q := by
    rw [Finset.sum_range_succ, Nat.sub_self]
    rfl
  have h4 : ∑ a ∈ Finset.range 3, divs a (N + 1 - a) q =
      ∑ a ∈ Finset.range 2, divs a (N + 1 - a) q + divs 2 (N - 1) q := Finset.sum_range_succ _ _
  obtain ⟨W, hW, hsq, x, hx, hxe, h5, h6⟩ := exists_square_zero hφ hN (by omega)
  have h7 : divs 2 (N - 1) (x (N + 1)) ≤ x 2 := by
    have := divs_le_of_shad hx 2 (N - 1)
    rwa [show 2 + (N - 1) = N + 1 by omega] at this
  have h8 : q ≤ x (N + 1) := by
    by_contra! hlt
    have h9 : ∀ n, divs 2 (N - 1) (x (N + 1) + n) ≤ divs 2 (N - 1) (x (N + 1)) + n := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact (divs_succ_le 2 (N - 1) _).trans (Nat.succ_le_succ ih)
    have h10 := h9 (q - 1 - x (N + 1))
    rw [Nat.add_sub_cancel' (by omega), hq'] at h10
    omega
  have h9 : ∀ a ∈ Finset.range (N + 2), divs a (N + 1 - a) q ≤ x a := by
    intro a ha
    have ha' := Finset.mem_range.1 ha
    have := divs_le_of_shad hx a (N + 1 - a)
    rw [Nat.add_sub_cancel' (by omega)] at this
    exact (divs_mono _ _ h8).trans this
  have h10 := Finset.sum_le_sum h9
  have h11 := Finset.sum_le_sum fun a (ha : a ∈ Finset.range 2) => h9 a
    (Finset.mem_range.2 (by have := Finset.mem_range.1 ha; omega))
  have h12 := (Finset.sum_eq_sum_iff_of_le h9).1 (by omega)
  have h13 : ∀ l ≤ N + 1, finrank k ((V ^ l).map (annQuo W)) =
      ∑ a ∈ Finset.range (l + 1), divs a (N + 1 - a) q := by
    intro l hl
    rw [← hxe l hl]
    refine (Finset.sum_congr rfl fun a ha => h12 a ?_).symm
    have := Finset.mem_range.1 ha
    exact Finset.mem_range.2 (by omega)
  refine ⟨W, hW, hsq, ?_, h13⟩
  rw [← h13 (N + 1) le_rfl, finrank_annQuo hφ hW (add_zero (N + 1)), pow_zero, one_mul]

end ZanelloGorensteinInterval

import Conjectures.ErdosRogersStarNumber.Blocks
import Conjectures.ErdosRogersStarNumber.Prism
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Int.Interval

/-!
# The elementary example on the integer grid

The sites are all integer points of `ℝ^(9 r)`, in `r` blocks of nine coordinates. The type of a
block is the parity of its coordinate sum.
-/

open Set Metric Topology Pointwise Filter

namespace ErdosRogersStarNumber

namespace Grid

/-- One block of nine coordinates. -/
abbrev V := EuclideanSpace ℝ (Fin 9)

/-- integer points of a block -/
abbrev Pt := Fin 9 → ℤ

/-- An integer point as a vector. -/
noncomputable def toV (u : Pt) : V := WithLp.toLp 2 fun j => (u j : ℝ)

@[simp] theorem toV_apply (u : Pt) (j : Fin 9) : toV u j = u j := rfl

theorem toV_injective : Function.Injective toV := by
  intro u v h
  funext j
  have := congrArg (fun x : V => x j) h
  simpa using this

theorem toV_add (u v : Pt) : toV (u + v) = toV u + toV v := by ext j; simp

theorem toV_sub (u v : Pt) : toV (u - v) = toV u - toV v := by ext j; simp

theorem toV_neg (u : Pt) : toV (-u) = -toV u := by ext j; simp

theorem norm_toV (u : Pt) : ‖toV u‖ ^ 2 = ((∑ j, u j ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp

open Classical in
/-- The type of a block: the parity of the coordinate sum. -/
noncomputable def odd (x : V) : Bool := decide (∃ u : Pt, toV u = x ∧ Odd (∑ j, u j))

theorem odd_iff (x : V) : odd x = true ↔ ∃ u : Pt, toV u = x ∧ Odd (∑ j, u j) := by
  unfold odd
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem odd_toV (u : Pt) : odd (toV u) = true ↔ Odd (∑ j, u j) := by
  rw [odd_iff]
  exact ⟨fun ⟨v, hv, h⟩ => toV_injective hv ▸ h, fun h => ⟨u, rfl, h⟩⟩

theorem odd_toV_eq_false (u : Pt) : odd (toV u) = false ↔ Even (∑ j, u j) := by
  rw [← Bool.not_eq_true, odd_toV, Int.not_odd_iff_even]

/-- Twice the unit vectors. -/
noncomputable def basis : Module.Basis (Fin 9) ℝ V :=
  (EuclideanSpace.basisFun (Fin 9) ℝ).toBasis.isUnitSMul (w := fun _ => (2 : ℝ))
    fun _ => isUnit_iff_ne_zero.2 (by norm_num)

theorem basis_apply (k : Fin 9) : basis k = toV (Pi.single k 2) := by
  rw [basis, Module.Basis.isUnitSMul_apply]
  ext j
  rcases eq_or_ne j k with rfl | h
  · simp
  · simp [h]

theorem finite_ball (R : ℝ) : (range toV ∩ closedBall 0 R).Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine ((Set.Finite.pi' fun _ : Fin 9 => finite_Icc (-(n : ℤ)) n).image toV).subset ?_
  rintro _ ⟨⟨u, rfl⟩, h⟩
  refine ⟨u, fun j => ?_, rfl⟩
  rw [mem_closedBall, dist_zero_right] at h
  have h1 := (PiLp.norm_apply_le (toV u) j).trans (h.trans hn)
  rw [toV_apply, Real.norm_eq_abs, ← Int.cast_abs] at h1
  exact abs_le.1 (by exact_mod_cast h1)

theorem odd_add_basis (k : Fin 9) (x : V) : odd (x + basis k) = odd x := by
  have key : (∃ u : Pt, toV u = x + basis k ∧ Odd (∑ j, u j)) ↔
      ∃ u : Pt, toV u = x ∧ Odd (∑ j, u j) := by
    have hs : ∀ u : Pt, ∑ j, (u + Pi.single k 2 : Pt) j = ∑ j, u j + 2 := by
      intro u; simp [Finset.sum_add_distrib]
    constructor
    · rintro ⟨u, hu, ho⟩
      refine ⟨u - Pi.single k 2, by rw [toV_sub, hu, basis_apply, add_sub_cancel_right], ?_⟩
      have := hs (u - Pi.single k 2)
      rw [sub_add_cancel] at this
      rw [this] at ho
      exact (Int.odd_add.1 ho).2 even_two
    · rintro ⟨u, rfl, ho⟩
      refine ⟨u + Pi.single k 2, by rw [toV_add, basis_apply], ?_⟩
      rw [hs]
      exact ho.add_even even_two
  rw [Bool.eq_iff_iff, odd_iff, odd_iff, key]

/-- The linear form with weights `1, …, 9`. -/
noncomputable def L : V →ₗ[ℝ] ℝ where
  toFun x := ∑ j : Fin 9, ((j : ℕ) + 1 : ℝ) * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem L_toV (u : Pt) : L (toV u) = ((∑ j : Fin 9, ((j : ℕ) + 1 : ℤ) * u j : ℤ) : ℝ) := by
  simp [L]

/-- The data of the construction with `r` blocks. -/
noncomputable def data (r : ℕ) : BlockData V r (Fin 9) where
  S := fun _ => range toV
  p := fun _ => odd
  b := basis
  c₀ := 0
  c₁ := 1
  L := fun _ => L
  nonempty := fun _ => ⟨toV 0, 0, rfl⟩
  periodic := by
    intro _ k x
    rw [basis_apply]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u - Pi.single k 2, by rw [toV_sub, hu, add_sub_cancel_right]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u + Pi.single k 2, toV_add _ _⟩
  p_periodic := fun _ => odd_add_basis
  finite := fun _ => finite_ball
  strict := by
    intro _ s _ t _ hst
    have h : 0 < ‖t - s‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hst))
    refine ⟨by simp, fun h0 => ?_⟩
    have : 0 < ‖t - s‖ ^ 2 := by positivity
    simp only [zero_mul, add_zero] at h0
    linarith

/-- The common value of the two functions at `j` is exchanged. -/
def swapAt (J : Finset (Fin 9)) (a b : Pt) : Pt := fun j => if j ∈ J then b j else a j

theorem swapAt_add (J : Finset (Fin 9)) (a b : Pt) : swapAt J a b + swapAt J b a = a + b := by
  funext j
  simp only [swapAt, Pi.add_apply]
  split_ifs <;> ring

theorem sum_swapAt (f : Fin 9 → ℤ → ℤ) (J : Finset (Fin 9)) (a b : Pt) :
    ∑ j, f j (swapAt J a b j) = ∑ j, f j (a j) + ∑ j ∈ J, (f j (b j) - f j (a j)) := by
  have h1 : ∑ j ∈ J, (f j (b j) - f j (a j)) =
      ∑ j, if j ∈ J then f j (b j) - f j (a j) else 0 := by
    rw [← Finset.sum_filter]; simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [swapAt]
  split_ifs <;> ring

section Meet

variable {r : ℕ} {u v : BlockData.Sp V r}

/-- Every coordinate changes by at most one. -/
theorem abs_le_one (hu : u ∈ (data r).family.Z) (hv : v ∈ (data r).family.Z)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data r).family.Meet δ u v) {i : Fin r} {a b : Pt}
    (ha : toV a = u i) (hb : toV b = v i) (j : Fin 9) : |b j - a j| ≤ 1 := by
  by_contra hlt
  set m := a j + b j with hm
  let s : Pt := Function.update a j (m / 2)
  let t : Pt := Function.update b j (m - m / 2)
  have hst : toV s + toV t = u i + v i := by
    rw [← ha, ← hb, ← toV_add, ← toV_add]
    congr 1
    funext k
    rcases eq_or_ne k j with rfl | hk
    · simp [s, t, hm]
    · simp [s, t, hk]
  have h1 := (BlockData.replace_block hu hv h i ⟨s, rfl⟩ ⟨t, rfl⟩ hst).1
  rw [← ha, ← hb, norm_toV, norm_toV, norm_toV, norm_toV] at h1
  simp only [data, zero_mul, add_zero] at h1
  have key : ∀ (a : Pt) (x : ℤ), ∑ k, (Function.update a j x k) ^ 2 =
      ∑ k, a k ^ 2 + (x ^ 2 - a j ^ 2) := by
    intro a x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k => a k ^ 2) (Finset.mem_univ j), Function.update_self,
      Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    ring
  have h2 : ∑ k, a k ^ 2 + ∑ k, b k ^ 2 ≤ ∑ k, s k ^ 2 + ∑ k, t k ^ 2 := by
    have : (((∑ k, a k ^ 2 + ∑ k, b k ^ 2 : ℤ)) : ℝ) ≤ ((∑ k, s k ^ 2 + ∑ k, t k ^ 2 : ℤ) : ℝ) := by
      push_cast at h1 ⊢; linarith
    exact_mod_cast this
  rw [key a, key b] at h2
  have h3 : 2 * (m / 2) = m ∨ 2 * (m / 2) = m - 1 := by omega
  have h4 : 2 ≤ |b j - a j| := by omega
  have h5 : 2 ^ 2 ≤ (b j - a j) ^ 2 := by rw [← sq_abs (b j - a j)]; gcongr
  set q := m / 2
  have h6 : b j = m - a j := by omega
  rw [h6] at h5 h2
  rcases h3 with h3 | h3
  · have : m = 2 * q := h3.symm
    rw [this] at h5 h2; nlinarith
  · have : m = 2 * q + 1 := by omega
    rw [this] at h5 h2; nlinarith

theorem ty_toV (i : Fin r) (a : Pt) : (data r).ty i (toV a) = if Odd (∑ j, a j) then 1 else 0 := by
  have h : (data r).p i (toV a) = odd (toV a) := rfl
  rw [BlockData.ty, h]
  by_cases ho : Odd (∑ j, a j)
  · rw [ite_eq_left ((odd_toV a).2 ho), ite_eq_left ho]
  · rw [ite_eq_right (fun hh => ho ((odd_toV a).1 hh)), ite_eq_right ho]

theorem sum_sq_swapAt (J : Finset (Fin 9)) (a b : Pt) :
    ‖toV (swapAt J a b)‖ ^ 2 + ‖toV (swapAt J b a)‖ ^ 2 = ‖toV a‖ ^ 2 + ‖toV b‖ ^ 2 := by
  rw [norm_toV, norm_toV, norm_toV, norm_toV, ← Int.cast_add, ← Int.cast_add]
  congr 1
  rw [sum_swapAt (fun _ x => x ^ 2), sum_swapAt (fun _ x => x ^ 2)]
  have : ∑ j ∈ J, (b j ^ 2 - a j ^ 2) + ∑ j ∈ J, (a j ^ 2 - b j ^ 2) = 0 := by
    rw [← Finset.sum_add_distrib]; simp
  linarith

/-- A change by one unit is odd. -/
theorem odd_sub {a b : Pt} {j : Fin 9} (h1 : |b j - a j| ≤ 1) (hj : a j ≠ b j) :
    Odd (b j - a j) := by
  rw [abs_le] at h1
  have : b j - a j = 1 ∨ b j - a j = -1 := by omega
  rcases this with h | h <;> rw [h] <;> decide

/-- Two odd blocks agree. -/
theorem eq_of_odd (hu : u ∈ (data r).family.Z) (hv : v ∈ (data r).family.Z)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data r).family.Meet δ u v) {i : Fin r} {a b : Pt}
    (ha : toV a = u i) (hb : toV b = v i) (hao : Odd (∑ j, a j)) (hbo : Odd (∑ j, b j)) :
    a = b := by
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hd := odd_sub (abs_le_one hu hv h ha hb j) hj
  obtain ⟨-, h2⟩ := BlockData.replace_block hu hv h i ⟨swapAt {j} a b, rfl⟩ ⟨swapAt {j} b a, rfl⟩
    (by rw [← toV_add, swapAt_add, toV_add, ha, hb])
  have h3 := h2 (by
    rw [sum_sq_swapAt, ← ha, ← hb]; simp [data])
  have h4 : ∑ k, swapAt {j} a b k = ∑ k, a k + (b j - a j) := by
    rw [sum_swapAt fun _ x => x]; simp
  have h5 : ∑ k, swapAt {j} b a k = ∑ k, b k - (b j - a j) := by
    rw [sum_swapAt fun _ x => x, Finset.sum_singleton]; ring
  rw [← ha, ← hb, ty_toV, ty_toV, ty_toV, ty_toV, h4, h5, ite_eq_left hao, ite_eq_left hbo,
    ite_eq_right (Int.not_odd_iff_even.2 (hao.add_odd hd)),
    ite_eq_right (Int.not_odd_iff_even.2 (hbo.sub_odd hd))] at h3
  norm_num [data] at h3

/-- If the types differ, at most one coordinate changes. Here the first block is even. -/
theorem eq_of_even_odd (hu : u ∈ (data r).family.Z) (hv : v ∈ (data r).family.Z)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data r).family.Meet δ u v) {i : Fin r} {a b : Pt}
    (ha : toV a = u i) (hb : toV b = v i) (hae : Even (∑ j, a j)) (hbo : Odd (∑ j, b j))
    {j l : Fin 9} (hj : a j ≠ b j) (hl : a l ≠ b l) : j = l := by
  by_contra hjl
  have hdj := odd_sub (abs_le_one hu hv h ha hb j) hj
  have hdl := odd_sub (abs_le_one hu hv h ha hb l) hl
  let Z : Fin 4 → BlockData.Sp V r := ![u, BlockData.setBlock u i (toV (swapAt {j, l} a b)),
    BlockData.setBlock v i (toV (swapAt {j} b a)), BlockData.setBlock v i (toV (swapAt {l} b a))]
  have hmem : ∀ k, Z k ∈ (data r).family.Z := by
    intro k
    fin_cases k
    · exact hu
    · exact BlockData.setBlock_mem hu ⟨_, rfl⟩
    · exact BlockData.setBlock_mem hv ⟨_, rfl⟩
    · exact BlockData.setBlock_mem hv ⟨_, rfl⟩
  have hv4 : a + swapAt {j, l} a b + swapAt {j} b a + swapAt {l} b a = a + b + (a + b) := by
    funext k
    simp only [Pi.add_apply, swapAt, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : k = j
    · subst h1; simp [hjl]; ring
    · by_cases h2 : k = l
      · subst h2; simp [h1]; ring
      · simp [h1, h2]; ring
  have hsum : (2 : ℝ) • ∑ k, Z k = ((4 : ℕ) : ℝ) • (u + v) := by
    have : ∑ k, Z k = (2 : ℝ) • (u + v) := by
      simp only [Fin.sum_univ_four, Z, Matrix.cons_val]
      ext m n
      rcases eq_or_ne m i with rfl | hm
      · have h1 := congrFun hv4 n
        have h2 : ((a n + swapAt {j, l} a b n + swapAt {j} b a n + swapAt {l} b a n : ℤ) : ℝ) =
            ((a n + b n + (a n + b n) : ℤ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        simp only [PiLp.add_apply, PiLp.smul_apply, BlockData.setBlock_self, ← ha, ← hb, toV_apply,
          smul_eq_mul]
        linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, BlockData.setBlock_ne _ hm, smul_eq_mul]
        ring
    rw [this, smul_smul]; norm_num
  obtain ⟨-, h2, -, -⟩ := BlockData.comparison h hmem hsum
  have hsq : ‖toV (swapAt {j, l} a b)‖ ^ 2 + ‖toV (swapAt {j} b a)‖ ^ 2 +
      ‖toV (swapAt {l} b a)‖ ^ 2 = ‖toV a‖ ^ 2 + 2 * ‖toV b‖ ^ 2 := by
    simp only [norm_toV, sum_swapAt (fun _ x => x ^ 2), Finset.sum_pair hjl, Finset.sum_singleton]
    push_cast; ring
  have h3 := h2 (by
    simp only [Fin.sum_univ_four, Z, Matrix.cons_val, BlockData.norm_setBlock, ← ha, ← hb]
    simp only [data, zero_mul, add_zero]
    push_cast
    linarith)
  have e1 : ¬ Odd (∑ k, swapAt {j, l} a b k) := by
    rw [sum_swapAt (fun _ x => x), Finset.sum_pair hjl, Int.not_odd_iff_even]
    exact hae.add (hdj.add_odd hdl)
  have e2 : ¬ Odd (∑ k, swapAt {j} b a k) := by
    rw [sum_swapAt (fun _ x => x), Finset.sum_singleton, Int.not_odd_iff_even]
    exact hbo.add_odd (by rw [← neg_sub]; exact hdj.neg)
  have e3 : ¬ Odd (∑ k, swapAt {l} b a k) := by
    rw [sum_swapAt (fun _ x => x), Finset.sum_singleton, Int.not_odd_iff_even]
    exact hbo.add_odd (by rw [← neg_sub]; exact hdl.neg)
  simp only [Fin.sum_univ_four, Z, Matrix.cons_val, BlockData.P_setBlock, ← ha, ← hb, ty_toV, e1,
    e2, e3, ite_false, hbo, ite_true, Int.not_odd_iff_even.2 hae] at h3
  simp only [data] at h3
  push_cast at h3
  linarith

/-- In a block that stays even, only the smallest changed coordinate can have the wrong sign. -/
theorem sign_of_even (hu : u ∈ (data r).family.Z) (hv : v ∈ (data r).family.Z)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data r).family.Meet δ u v) {i : Fin r} {a b : Pt}
    (ha : toV a = u i) (hb : toV b = v i) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h0 : 0 ≤ (σ : ℝ) * (data r).lin (v - u)) {j l : Fin 9} (hjl : j < l) (hj : a j ≠ b j)
    (hl : a l ≠ b l) : b l - a l = σ := by
  have h1j := abs_le_one hu hv h ha hb j
  have h1l := abs_le_one hu hv h ha hb l
  have hd : Even ((b j - a j) + (b l - a l)) := (odd_sub h1j hj).add_odd (odd_sub h1l hl)
  have h1 : ∑ k, swapAt {j, l} a b k = ∑ k, a k + ((b j - a j) + (b l - a l)) := by
    rw [sum_swapAt (fun _ x => x), Finset.sum_pair hjl.ne]
  have h2 : ∑ k, swapAt {j, l} b a k = ∑ k, b k - ((b j - a j) + (b l - a l)) := by
    rw [sum_swapAt (fun _ x => x), Finset.sum_pair hjl.ne]; ring
  have hp : ∀ {x y : Pt}, (Odd (∑ k, x k) ↔ Odd (∑ k, y k)) → odd (toV x) = odd (toV y) := by
    intro x y hxy
    rw [Bool.eq_iff_iff, odd_toV, odd_toV, hxy]
  have h3 := BlockData.replace_sign hu hv h i ⟨swapAt {j, l} a b, rfl⟩ ⟨swapAt {j, l} b a, rfl⟩
    (by rw [← toV_add, swapAt_add, toV_add, ha, hb])
    (by rw [← ha]; exact hp (by rw [h1, Int.odd_add]; simp [hd]))
    (by rw [← hb]; exact hp (by rw [h2, Int.odd_sub]; simp [hd]))
    (by rw [sum_sq_swapAt, ha, hb]) (σ := σ) (by rcases hσ with rfl | rfl <;> simp) h0
  rw [← ha, ← hb, ← toV_sub, ← toV_sub] at h3
  have hL : (data r).L i = L := rfl
  rw [hL, L_toV, L_toV, ← Int.cast_mul, ← Int.cast_mul, Int.cast_le] at h3
  have h4 : ∑ k : Fin 9, ((k : ℕ) + 1 : ℤ) * (swapAt {j, l} b a - swapAt {j, l} a b) k =
      ∑ k : Fin 9, ((k : ℕ) + 1 : ℤ) * (b - a) k -
        2 * (((j : ℕ) + 1) * (b j - a j) + ((l : ℕ) + 1) * (b l - a l)) := by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [sum_swapAt (fun k x => ((k : ℕ) + 1 : ℤ) * x), sum_swapAt (fun k x => ((k : ℕ) + 1 : ℤ) * x),
      Finset.sum_pair hjl.ne, Finset.sum_pair hjl.ne]
    ring
  rw [h4] at h3
  have hjl' : ((j : ℕ) : ℤ) < (l : ℕ) := by exact_mod_cast hjl
  have hj0 : (0 : ℤ) ≤ (j : ℕ) := by positivity
  rw [abs_le] at h1j h1l
  have h5 : b j - a j = 1 ∨ b j - a j = -1 := by omega
  have h6 : b l - a l = 1 ∨ b l - a l = -1 := by omega
  rcases hσ with rfl | rfl <;> rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;>
    rw [h5, h6] at h3 <;> first | exact h6 | (exfalso; linarith)

end Meet

/-- The difference vector with support `J` and sign `σ`, except possibly at the smallest index. -/
def choice (σ : ℤ) (J : Finset (Fin 9)) (s : Bool) : Pt := fun j =>
  if j ∈ J then (if s = true ∧ ∀ l ∈ J, j ≤ l then -σ else σ) else 0

/-- The nonempty index sets of even size. -/
@[irreducible] def evenSets : Finset (Finset (Fin 9)) :=
  Finset.univ.filter fun J => J.Nonempty ∧ Even J.card

set_option maxRecDepth 100000 in
theorem card_evenSets : evenSets.card = 255 := by
  rw [evenSets]; decide +kernel

/-- The possible differences in a block that stays even. -/
@[irreducible] def evenChoices (σ : ℤ) : Finset Pt :=
  insert 0 ((evenSets ×ˢ Finset.univ).image fun x => choice σ x.1 x.2)

theorem card_evenChoices (σ : ℤ) : (evenChoices σ).card ≤ 511 := by
  rw [evenChoices]
  refine (Finset.card_insert_le _ _).trans ?_
  have h := Finset.card_image_le (s := evenSets ×ˢ (Finset.univ : Finset Bool))
    (f := fun x => choice σ x.1 x.2)
  rw [Finset.card_product, card_evenSets, Finset.card_univ, Fintype.card_bool] at h
  omega

theorem mem_evenChoices {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {d : Pt} (h1 : ∀ j, |d j| ≤ 1)
    (h2 : Even (∑ j, d j)) (h3 : ∀ j l, j < l → d j ≠ 0 → d l ≠ 0 → d l = σ) :
    d ∈ evenChoices σ := by
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin 9), J = Finset.univ.filter fun j => d j ≠ 0 := ⟨_, rfl⟩
  have hmem : ∀ j, j ∈ J ↔ d j ≠ 0 := fun j => by rw [hJ]; simp
  rcases J.eq_empty_or_nonempty with h0 | h0
  · rw [evenChoices]
    refine Finset.mem_insert.2 (Or.inl (funext fun j => ?_))
    by_contra hj
    have := (hmem j).2 hj
    rw [h0] at this
    simp at this
  · have hodd : ∀ j ∈ J, Odd (d j) := by
      intro j hj
      have h4 := abs_le.1 (h1 j)
      have h5 := (hmem j).1 hj
      have : d j = 1 ∨ d j = -1 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    have hcard : Even J.card := by
      have h4 : ∑ j, d j = ∑ j ∈ J, d j := by
        rw [hJ, Finset.sum_filter_ne_zero]
      have h5 : Even (∑ j ∈ J, (d j - 1)) :=
        Finset.even_sum _ fun j hj => (hodd j hj).sub_odd odd_one
      rw [Finset.sum_sub_distrib, ← h4, Finset.sum_const, nsmul_eq_mul, mul_one] at h5
      have h6 : Even ((J.card : ℕ) : ℤ) := by
        have := h2.sub h5
        rwa [sub_sub_cancel] at this
      exact_mod_cast h6
    set m := J.min' h0
    have hm : m ∈ J := Finset.min'_mem _ _
    rw [evenChoices]
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(J, decide (d m = -σ)),
      Finset.mem_product.2 ⟨by rw [evenSets]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, hcard⟩,
        Finset.mem_univ _⟩, ?_⟩)
    funext j
    simp only [choice, decide_eq_true_eq]
    by_cases hj : j ∈ J
    · rw [ite_eq_left hj]
      rcases eq_or_ne j m with rfl | hjm
      · have h4 : ∀ l ∈ J, m ≤ l := fun l hl => Finset.min'_le _ _ hl
        have h5 := abs_le.1 (h1 m)
        have h6 := (hmem m).1 hm
        split_ifs with h7
        · exact h7.1.symm
        · have h8 : d m ≠ -σ := fun hh => h7 ⟨hh, h4⟩
          rcases hσ with rfl | rfl <;> omega
      · have hlt : m < j := lt_of_le_of_ne (Finset.min'_le _ _ hj) (Ne.symm hjm)
        rw [ite_eq_right fun hh => (hh.2 m hm).not_gt hlt]
        exact (h3 m j hlt ((hmem m).1 hm) ((hmem j).1 hj)).symm
    · rw [ite_eq_right hj]
      by_contra hh
      exact hj ((hmem j).2 (Ne.symm hh))

/-- The unit steps. -/
def unitSteps : Finset Pt :=
  (Finset.univ : Finset (Fin 9 × Bool)).image fun x => Pi.single x.1 (if x.2 then 1 else -1)

theorem card_unitSteps : unitSteps.card ≤ 18 := Finset.card_image_le

theorem mem_unitSteps {d : Pt} (h1 : ∀ j, |d j| ≤ 1) (h2 : Odd (∑ j, d j))
    (h3 : ∀ j l, d j ≠ 0 → d l ≠ 0 → j = l) : d ∈ unitSteps := by
  have hex : ∃ j, d j ≠ 0 := by
    by_contra hh
    push Not at hh
    simp [hh] at h2
  obtain ⟨j, hj⟩ := hex
  have h4 := abs_le.1 (h1 j)
  refine Finset.mem_image.2 ⟨(j, decide (d j = 1)), Finset.mem_univ _, funext fun l => ?_⟩
  rcases eq_or_ne l j with rfl | hl
  · rw [Pi.single_eq_same]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  · rw [Pi.single_eq_of_ne hl]
    by_contra hh
    exact hl (h3 l j (Ne.symm hh) hj)

/-- The sign attached to a truth value. -/
def sgnZ (s : Bool) : ℤ := if s then 1 else -1

theorem sgnZ_eq (s : Bool) : sgnZ s = 1 ∨ sgnZ s = -1 := by cases s <;> simp [sgnZ]

/-- The number of sites whose cells can meet the cell of `u`, bounded by a product of transfer
matrices. -/
theorem count {r : ℕ} {u : BlockData.Sp V r} (hu : u ∈ (data r).family.Z) :
    {v ∈ (data r).family.Z | ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data r).family.Meet δ u v}.encard ≤
      2 * pathTotal r (fun i => odd (u i)) (fun i => if odd (u i) then 1 else 511) fun _ => 18 := by
  classical
  set A := {v ∈ (data r).family.Z | ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data r).family.Meet δ u v}
  let f : BlockData.Sp V r → Fin r → V := fun v i => v i - u i
  have hinj : Function.Injective f := by
    intro v w h
    ext i : 1
    have := congrFun h i
    simpa [f] using this
  let sgn : (Fin r → V) → Bool := fun d => decide (0 ≤ ∑ i, L (d i))
  have hdesc : Described (f '' A) (fun i => odd (u i)) (fun i x => odd (u i) != odd (u i + x))
      (fun s i => toV '' (if odd (u i) then {0} else evenChoices (sgnZ s) : Finset Pt))
      (fun _ => toV '' (unitSteps : Set Pt)) sgn := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨v, ⟨hv, hm⟩, rfl⟩
      simp only [f, add_sub_cancel]
      exact BlockData.alternates hu hv hm
    · rintro _ ⟨v, ⟨hv, hm⟩, rfl⟩ i hi
      simp only [f, add_sub_cancel, bne_eq_false_iff_eq] at hi
      obtain ⟨a, ha⟩ := hu i
      obtain ⟨b, hb⟩ := hv i
      refine ⟨b - a, ?_, by rw [toV_sub, ha, hb]⟩
      cases ho : odd (u i) with
      | true =>
        have hao : Odd (∑ j, a j) := (odd_toV a).1 (by rw [ha, ho])
        have hbo : Odd (∑ j, b j) := (odd_toV b).1 (by rw [hb, ← hi, ho])
        have := eq_of_odd hu hv hm ha hb hao hbo
        simp [this]
      | false =>
        have hae : Even (∑ j, a j) := (odd_toV_eq_false a).1 (by rw [ha, ho])
        have hbe : Even (∑ j, b j) := (odd_toV_eq_false b).1 (by rw [hb, ← hi, ho])
        have hl : ∑ i, L (f v i) = (data r).lin (v - u) := rfl
        have hs : 0 ≤ ((sgnZ (sgn (f v)) : ℤ) : ℝ) * (data r).lin (v - u) := by
          simp only [sgn, hl]
          set y := (data r).lin (v - u)
          by_cases h0 : 0 ≤ y
          · rw [decide_eq_true h0, sgnZ, ite_eq_left rfl]; simpa using h0
          · rw [decide_eq_false h0, sgnZ, ite_eq_right (by simp)]
            push_cast; linarith [not_le.1 h0]
        simp only [Bool.false_eq_true, ite_false]
        refine mem_evenChoices (sgnZ_eq _) (fun j => abs_le_one hu hv hm ha hb j) ?_ ?_
        · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
          exact hbe.sub hae
        · intro j l hjl hj hl
          exact sign_of_even hu hv hm ha hb (sgnZ_eq _) hs hjl (fun h => hj (by simp [h]))
            fun h => hl (by simp [h])
    · rintro _ ⟨v, ⟨hv, hm⟩, rfl⟩ i hi
      simp only [f, add_sub_cancel, bne_iff_ne, ne_eq] at hi
      obtain ⟨a, ha⟩ := hu i
      obtain ⟨b, hb⟩ := hv i
      refine ⟨b - a, ?_, by rw [toV_sub, ha, hb]⟩
      have key : Odd (∑ j, (b - a) j) ∧ ∀ j l, (b - a) j ≠ 0 → (b - a) l ≠ 0 → j = l := by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, sub_ne_zero]
        cases ho : odd (u i) with
        | true =>
          have hao : Odd (∑ j, a j) := (odd_toV a).1 (by rw [ha, ho])
          have hbe : Even (∑ j, b j) := (odd_toV_eq_false b).1 (by
            rw [hb]; rw [ho] at hi; simpa using Ne.symm hi)
          have hm' : ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data r).family.Meet δ v u := hm.mono fun δ h => by
            rw [CostFamily.Meet, inter_comm]; exact h
          exact ⟨hbe.sub_odd hao, fun j l hj hl => eq_of_even_odd hv hu hm' hb ha hbe hao hj hl⟩
        | false =>
          have hae : Even (∑ j, a j) := (odd_toV_eq_false a).1 (by rw [ha, ho])
          have hbo : Odd (∑ j, b j) := (odd_toV b).1 (by
            rw [hb]; rw [ho] at hi; simpa using Ne.symm hi)
          exact ⟨hbo.sub_even hae, fun j l hj hl =>
            eq_of_even_odd hu hv hm ha hb hae hbo (Ne.symm hj) (Ne.symm hl)⟩
      exact mem_unitSteps (fun j => abs_le_one hu hv hm ha hb j) key.1 key.2
  rw [← hinj.encard_image]
  refine encard_le_two_mul hdesc (fun s i => ?_) fun i => ?_
  · refine (encard_image_le _ _).trans ?_
    rw [encard_coe_eq_coe_finsetCard, Nat.cast_le]
    split_ifs
    · simp
    · exact card_evenChoices _
  · refine (encard_image_le _ _).trans ?_
    rw [encard_coe_eq_coe_finsetCard]
    exact_mod_cast card_unitSteps

/-- The transfer matrices grow by a factor of at most `512 - 1/3`. -/
theorem pathCount_le (r : ℕ) (t : Fin r → Bool) :
    (pathCount r t (fun i => if t i then 1 else 511) (fun _ => 18) false : ℝ) ≤
        28 * (512 - 1 / 3) ^ r ∧
      (pathCount r t (fun i => if t i then 1 else 511) (fun _ => 18) true : ℝ) ≤
        (512 - 1 / 3) ^ r := by
  induction r with
  | zero => norm_num [pathCount]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (Fin.tail t)
    have h3 : (Fin.tail fun i => if t i then 1 else 511 : Fin r → ℕ) =
        fun i => if Fin.tail t i then 1 else 511 := rfl
    have h4 : (Fin.tail fun _ => 18 : Fin r → ℕ) = fun _ => 18 := rfl
    have h5 : (0 : ℝ) ≤ (512 - 1 / 3) ^ r := by positivity
    unfold pathCount
    rw [h3, h4, pow_succ]
    set q : ℝ := (512 - 1 / 3) ^ r
    cases h6 : t 0 <;> simp only [h6, Bool.false_eq_true, ite_false, ite_true, Bool.not_false,
      Bool.not_true, reduceCtorEq] <;> push_cast <;> constructor <;> linarith

theorem star_bound {r : ℕ} {u : BlockData.Sp V r} (hu : u ∈ (data r).family.Z) :
    {v ∈ (data r).family.Z | ∃ᶠ δ in 𝓝[>] (0 : ℝ), (data r).family.Meet δ u v}.encard ≤
      (⌊58 * (512 - 1 / 3 : ℝ) ^ r⌋₊ : ℕ∞) := by
  refine (count hu).trans ?_
  obtain ⟨h1, h2⟩ := pathCount_le r fun i => odd (u i)
  have h3 : 2 * pathTotal r (fun i => odd (u i)) (fun i => if odd (u i) then 1 else 511)
      (fun _ => 18) ≤ ⌊58 * (512 - 1 / 3 : ℝ) ^ r⌋₊ := by
    refine Nat.le_floor ?_
    rw [pathTotal]
    push_cast
    push_cast at h1 h2
    linarith
  exact_mod_cast h3

theorem finrank_Sp (n r : ℕ) :
    Module.finrank ℝ (BlockData.Sp (EuclideanSpace ℝ (Fin n)) r) = n * r := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin r → EuclideanSpace ℝ (Fin n))).finrank_eq]
  simp [Module.finrank_pi_fintype, mul_comm]

theorem allSymmetric (r : ℕ) (ε : ℝ) : AllSymmetric ((data r).family.cells ε) := by
  refine BlockData.allSymmetric ?_ ?_ ?_ ε
  · rintro i _ ⟨u, rfl⟩
    exact ⟨-u, toV_neg u⟩
  · intro i s
    change odd (-s) = odd s
    have key : ∀ s, odd s = true → odd (-s) = true := by
      intro s hs
      obtain ⟨u, rfl, ho⟩ := (odd_iff s).1 hs
      rw [← toV_neg, odd_toV]
      simpa using ho
    rw [Bool.eq_iff_iff]
    exact ⟨fun h => by simpa using key _ h, key s⟩
  · rintro i _ ⟨u, rfl⟩
    have : (2 : ℝ) • toV u = ∑ k, u k • basis k := by
      ext j
      simp [basis_apply, Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [this]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end Grid

/-- **The elementary example.** For every `r` there is a periodic tiling of `ℝ^(9 r)` by centrally
symmetric convex polytopes with star number at most `58 (512 - 1/3) ^ r`. -/
theorem exists_grid_tiling (r : ℕ) :
    ∃ T : Set (Set (EuclideanSpace ℝ (Fin (9 * r)))), IsConvexTiling T ∧ AllSymmetric T ∧
      ∃ S : ℕ, starNumber T = S ∧ (S : ℝ) ≤ 58 * (512 - 1 / 3) ^ r := by
  obtain ⟨ε, h1, h2⟩ :=
    ((Grid.data r).family.eventually_tiling (N := (⌊58 * (512 - 1 / 3 : ℝ) ^ r⌋₊ : ℕ∞))
      fun u hu => Grid.star_bound hu).exists
  obtain ⟨e⟩ := exists_isometry (E := BlockData.Sp Grid.V r)
    (F := EuclideanSpace ℝ (Fin (9 * r))) (by rw [Grid.finrank_Sp]; simp)
  refine ⟨mapFamily e _, mapFamily_isConvexTiling e h1,
    allSymmetric_mapFamily e (Grid.allSymmetric r ε), ?_⟩
  rw [starNumber_mapFamily]
  obtain ⟨S, hS, hS'⟩ := ENat.le_natCast_iff.1 h2
  refine ⟨S, hS, ?_⟩
  have h3 : (S : ℝ) ≤ ⌊58 * (512 - 1 / 3 : ℝ) ^ r⌋₊ := by exact_mod_cast hS'
  exact h3.trans (Nat.floor_le (by positivity))

/-- The ratio to `512 ^ (5 k)` for large `k`. -/
theorem grid_ratio {k : ℕ} (hk : 1536 ≤ k) :
    ((512 - 1 / 3 : ℝ) ^ (k * 5)) * 32 ≤ 512 ^ (k * 5) := by
  have h1 : ((512 - 1 / 3 : ℝ) ^ k) * 2 ≤ 512 ^ k := by
    have hb := one_add_mul_le_pow (a := (1 / 1535 : ℝ)) (by norm_num) k
    have h3 : (512 - 1 / 3 : ℝ) ^ k * (1 + 1 / 1535) ^ k = 512 ^ k := by
      rw [← mul_pow]; congr 1; norm_num
    have hk' : (1536 : ℝ) ≤ k := by exact_mod_cast hk
    calc (512 - 1 / 3 : ℝ) ^ k * 2 ≤ (512 - 1 / 3 : ℝ) ^ k * (1 + 1 / 1535) ^ k := by
          gcongr
          linarith
      _ = _ := h3
  calc ((512 - 1 / 3 : ℝ) ^ (k * 5)) * 32 = ((512 - 1 / 3 : ℝ) ^ k * 2) ^ 5 := by
        rw [mul_pow, ← pow_mul]; norm_num
    _ ≤ (512 ^ k) ^ 5 := by gcongr
    _ = _ := (pow_mul _ _ _).symm

/-- With `r = 5 k ≥ 7680` blocks the elementary example is below the conjectured bound. -/
theorem exists_grid_counterexample {k : ℕ} (hk : 1536 ≤ k) :
    ∃ T : Set (Set (EuclideanSpace ℝ (Fin (9 * (k * 5))))), IsConvexTiling T ∧ AllSymmetric T ∧
      starNumber T < ((2 ^ (9 * (k * 5) + 1) - 1 : ℕ) : ℕ∞) := by
  obtain ⟨T, hT, hs, S, hS, hle⟩ := exists_grid_tiling (k * 5)
  refine ⟨T, hT, hs, ?_⟩
  rw [hS, Nat.cast_lt]
  have h2 := grid_ratio hk
  have h6 : (512 : ℝ) ^ (k * 5) = 2 ^ (9 * (k * 5)) := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, ← pow_mul]
  rw [h6] at h2
  have h7 : (S : ℝ) + 1 < 2 ^ (9 * (k * 5) + 1) := by
    have h8 : (32 : ℝ) ≤ 2 ^ (9 * (k * 5)) := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (9 * (k * 5)) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ]
    linarith
  have h8 : S + 1 < 2 ^ (9 * (k * 5) + 1) := by exact_mod_cast h7
  omega

end ErdosRogersStarNumber

import Conjectures.AugmentedChowSimplexMinimum.Poset
import Mathlib.Order.Interval.Finset.Box
import Mathlib.Order.Hom.Basic

/-!
# Isomorphisms, duality, pyramids and the toric `g`-polynomial
-/

namespace AugmentedChowSimplexMinimum

open Polynomial W Finset

set_option linter.unusedSectionVars false

variable {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α] [PartialOrder β] [LocallyFiniteOrder β]

/-! ### Transport -/

lemma Ioo_map_of_embedding (f : α ↪o β) (x z : α)
    (hf : ∀ b, f x < b → b < f z → b ∈ Set.range f) :
    Ioo (f x) (f z) = (Ioo x z).map f.toEmbedding := by
  ext b
  simp only [mem_Ioo, mem_map, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := hf b h1 h2
    exact ⟨a, ⟨f.lt_iff_lt.1 h1, f.lt_iff_lt.1 h2⟩, rfl⟩
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
    exact ⟨f.lt_iff_lt.2 h1, f.lt_iff_lt.2 h2⟩

/-- The `cd`-index of an interval only depends on the interval. -/
lemma cdx_embed (f : α ↪o β) {r : α → ℕ} {s : β → ℕ} {k : ℕ} (hk : ∀ a, s (f a) = r a + k)
    (hf : ∀ x z b, f x < b → b < f z → b ∈ Set.range f) (x z : α) :
    cdx s (f x) (f z) = cdx r x z := by
  refine Ioo_right_induction (P := fun x z => cdx s (f x) (f z) = cdx r x z) ?_ x z
  intro x z ih
  rw [cdx_eq, cdx_eq, Ioo_map_of_embedding f x z (hf x z), sum_map, hk, hk]
  congr 1
  · congr 1; omega
  · congr 1
    refine sum_congr rfl fun y hy => ?_
    rw [RelEmbedding.coe_toEmbedding, ih y hy, hk]
    congr 2; omega

/-- An Eulerian structure passes along an embedding with order convex range. -/
lemma IsEulerian.of_embed (f : α ↪o β) {r : α → ℕ} {s : β → ℕ} {k : ℕ} (hk : ∀ a, s (f a) = r a + k)
    (hf : ∀ x z b, f x ≤ b → b ≤ f z → b ∈ Set.range f) (hs : IsEulerian s) : IsEulerian r where
  mono x y h := by have := hs.mono (f.lt_iff_lt.2 h); rw [hk, hk] at this; omega
  cov x y h := by
    have h1 : f x ⋖ f y := ⟨f.lt_iff_lt.2 h.1, fun b h1 h2 => by
      obtain ⟨a, rfl⟩ := hf x y b h1.le h2.le
      exact h.2 (f.lt_iff_lt.1 h1) (f.lt_iff_lt.1 h2)⟩
    have := hs.cov _ _ h1; rw [hk, hk] at this; omega
  alt x y h := by
    have h1 := hs.alt _ _ (f.lt_iff_lt.2 h)
    have h2 : Icc (f x) (f y) = (Icc x y).map f.toEmbedding := by
      ext b
      simp only [mem_Icc, mem_map, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨a, rfl⟩ := hf x y b h1 h2
        exact ⟨a, ⟨f.le_iff_le.1 h1, f.le_iff_le.1 h2⟩, rfl⟩
      · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
        exact ⟨f.le_iff_le.2 h1, f.le_iff_le.2 h2⟩
    rw [h2, sum_map] at h1
    simp only [RelEmbedding.coe_toEmbedding, hk, pow_add, ← sum_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ (by norm_num))

/-! ### Duality -/

/-- Reversal of words, extended linearly. -/
noncomputable def revCD : CD →ₗ[ℝ] CD := ev fun w => mon (rev w)

@[simp] lemma revCD_mon (w : W) : revCD (mon w) = mon (rev w) := ev_mon _ _
@[simp] lemma revCD_one : revCD 1 = 1 := revCD_mon one

lemma revCD_mul (φ ψ : CD) : revCD (φ * ψ) = revCD ψ * revCD φ := by
  refine CD.induction (P := fun φ => revCD (φ * ψ) = revCD ψ * revCD φ) φ (fun u => ?_) ?_ ?_
  · refine CD.induction (P := fun ψ => revCD (mon u * ψ) = revCD ψ * revCD (mon u)) ψ (fun v => ?_) ?_ ?_
    · rw [mon_mul, revCD_mon, revCD_mon, revCD_mon, mon_mul, rev_mul]
    · intro φ ψ h1 h2; rw [mul_add, map_add, map_add, add_mul, h1, h2]
    · intro a φ h1; rw [mul_smul_comm, map_smul, map_smul, smul_mul_assoc, h1]
  · intro φ ψ' h1 h2; rw [add_mul, map_add, map_add, mul_add, h1, h2]
  · intro a φ h1; rw [smul_mul_assoc, map_smul, map_smul, mul_smul_comm, h1]

lemma revCD_qq_pow (k : ℕ) : revCD (qq ^ k) = qq ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : revCD qq = qq := by
      simp only [qq, lc, ld, mon_mul, map_sub, map_smul, revCD_mon]; rfl
    rw [pow_succ, revCD_mul, ih, this, ← pow_succ', pow_succ]

lemma revCD_ee (n : ℕ) : revCD (ee n) = ee n := by
  rw [ee]; split_ifs
  · exact revCD_qq_pow _
  · simp

lemma revCD_kapL (m : ℕ) : revCD (kapL m) = kap m := by
  rw [kapL, kap]; split_ifs
  · rw [map_neg, revCD_qq_pow]
  · rw [revCD_mul, revCD_qq_pow, lc, revCD_mon]; rfl

lemma ev_revCD {N : Type*} [AddCommGroup N] [Module ℝ N] (B : W → N) (φ : CD) :
    ev B (revCD φ) = ev (fun w => B (rev w)) φ := by
  rw [revCD, ev_map]; simp only [ev_mon]

/-- The `cd`-index of the dual poset is the reverse of the `cd`-index. -/
theorem cdx_dual (f : α → β) (hle : ∀ a b, f a ≤ f b ↔ b ≤ a) {r : α → ℕ} {s : β → ℕ} {R : ℕ}
    (hr : IsEulerian r) (hk : ∀ a, s (f a) + r a = R)
    (hf : Function.Surjective f) (x z : α) (hxz : x < z) :
    cdx s (f z) (f x) = revCD (cdx r x z) := by
  have hlt : ∀ a b, f a < f b ↔ b < a := fun a b => by rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle, hle]
  have hinj : Function.Injective f := fun a b h =>
    le_antisymm ((hle b a).1 h.ge) ((hle a b).1 h.le)
  revert hxz
  refine Ioo_left_induction (P := fun x z => x < z → cdx s (f z) (f x) = revCD (cdx r x z)) ?_ x z
  intro x z ih hxz
  have hI : Ioo (f z) (f x) = (Ioo x z).map ⟨f, hinj⟩ := by
    ext b
    simp only [mem_Ioo, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ := hf b
      exact ⟨a, ⟨(hlt _ _).1 h2, (hlt _ _).1 h1⟩, rfl⟩
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      exact ⟨(hlt _ _).2 h2, (hlt _ _).2 h1⟩
  have h0 := hr.mono hxz
  rw [cdx_eq, hr.cdx_left x z hxz, map_add, map_smul, map_sum, hI, sum_map, revCD_ee]
  congr 1
  · congr 1; have := hk x; have := hk z; omega
  · congr 1
    refine sum_congr rfl fun y hy => ?_
    rw [Function.Embedding.coeFn_mk, ih y hy (mem_Ioo.1 hy).2, revCD_mul, revCD_kapL]
    congr 2; have := hk x; have := hk y; have := hr.mono (mem_Ioo.1 hy).1; omega

/-! ### The pyramid formula -/

/-- The pyramid operation on `cd`-polynomials. -/
noncomputable def pyrCD : CD →ₗ[ℝ] CD := ev (pyr mon)

lemma ev_pyrCD {N : Type*} [AddCommGroup N] [Module ℝ N] (B : W → N) (φ : CD) :
    ev B (pyrCD φ) = ev (pyr B) φ := by
  rw [pyrCD, ev_map]
  congr 1
  congr 1
  funext w
  rw [← pyr_map]; simp only [ev_mon]

lemma mon_c (u : W) : mon (c u) = mon u * lc := by rw [lc, mon_mul, mul_c, mul_one']
lemma mon_d (u : W) : mon (d u) = mon u * ld := by rw [ld, mon_mul, mul_d, mul_one']

/-- `Pyr w = (w c + c w + ∑ w₁ d w₂) / 2`. -/
lemma pyr_mon (w : W) : pyr mon w = (1 / 2 : ℝ) •
    (mon w * lc + lc * mon w + cop (fun u v => mon u * ld * mon v) w) := by
  have hmap : ∀ (ψ : CD) (w : W), cop (fun u v => mon u * ld * (mon v * ψ)) w =
      cop (fun u v => mon u * ld * mon v) w * ψ := fun ψ w => by
    have := cop_map (LinearMap.mulRight ℝ ψ) (fun u v => mon u * ld * mon v) w
    simpa only [LinearMap.mulRight_apply, mul_assoc] using this
  have hp : ∀ (ψ : CD) (w : W), pyr (fun v => mon v * ψ) w = pyr mon w * ψ := fun ψ w =>
    pyr_map (LinearMap.mulRight ℝ ψ) mon w
  induction w with
  | one => simp only [pyr_one, mon_c, mon_one, one_mul, mul_one, cop_one, add_zero]; module
  | c u ih =>
    simp only [pyr_c, cop_c, mon_c, mon_d, hmap, hp, ih, mon_one, mul_one, add_mul, smul_mul_assoc]
    simp only [mul_assoc]
    module
  | d u ih =>
    simp only [pyr_d, cop_d, mon_c, mon_d, hmap, hp, ih, mon_one, mul_one, one_mul, add_mul, smul_mul_assoc]
    simp only [mul_assoc]
    module

lemma ev_mul_const (B : W → CD) (φ ψ : CD) : ev (fun w => B w * ψ) φ = ev B φ * ψ :=
  (ev_map (LinearMap.mulRight ℝ ψ) B φ).symm

lemma ev_const_mul (B : W → CD) (φ ψ : CD) : ev (fun w => ψ * B w) φ = ψ * ev B φ :=
  (ev_map (LinearMap.mulLeft ℝ ψ) B φ).symm

lemma pyrCD_cdx {r : α → ℕ} (hr : IsEulerian r) (x z : α) : pyrCD (cdx r x z) = (1 / 2 : ℝ) •
    (cdx r x z * lc + lc * cdx r x z + ∑ y ∈ Ioo x z, cdx r x y * ld * cdx r y z) := by
  have h : pyr mon = fun w => (1 / 2 : ℝ) •
      (mon w * lc + lc * mon w + cop (fun u v => mon u * ld * mon v) w) := funext pyr_mon
  rw [pyrCD, h, ev_smul_fun, ev_add_fun, ev_add_fun, ev_mul_const, ev_const_mul, ev_mon_eq,
    ← hr.coproduct]
  simp only [ev_const_mul, ev_mul_const, ev_mon_eq]

section Pyramid

variable [LocallyFiniteOrder (α × Bool)]

lemma prod_lt_iff' (a b : α) (i j : Bool) : (a, i) < (b, j) ↔ a ≤ b ∧ i ≤ j ∧ ¬ (b ≤ a ∧ j ≤ i) := by
  rw [lt_iff_le_not_ge, Prod.mk_le_mk, Prod.mk_le_mk, and_assoc]

/-- The inclusion of `α` in `α × Bool` at a level. -/
def inB {α : Type*} (i : Bool) : α ↪ α × Bool :=
  ⟨fun y => (y, i), fun _ _ h => (Prod.mk.inj h).1⟩

@[simp] lemma inB_apply {α : Type*} (i : Bool) (a : α) : inB i a = (a, i) := rfl

lemma sum_Ioo_prod {N : Type*} [AddCommMonoid N] (x z : α) (F : α × Bool → N) :
    ∑ p ∈ Ioo (x, false) (z, true), F p = ∑ y ∈ Ioc x z, F (y, false) + ∑ y ∈ Ico x z, F (y, true) := by
  classical
  have : Ioo (x, false) (z, true) =
      (Ioc x z).map (inB false) ∪
      (Ico x z).map (inB true) := by
    ext ⟨a, i⟩
    simp only [mem_Ioo, mem_union, mem_map, mem_Ioc, mem_Ico,
      inB_apply, Prod.mk.injEq, lt_iff_le_not_ge]
    cases i <;> simp
  rw [this, sum_union, sum_map, sum_map]; · rfl
  rw [disjoint_left]
  simp only [mem_map, inB_apply, not_exists, not_and]
  rintro _ ⟨a, _, rfl⟩ b _ h
  simp at h

lemma cdx_prod_false {r : α → ℕ} (x z : α) :
    cdx (fun p : α × Bool => r p.1 + p.2.toNat) (x, false) (z, false) = cdx r x z := by
  let f : α ↪o α × Bool := ⟨inB false, by simp⟩
  refine cdx_embed (k := 0) f (fun a => by simp [f]) ?_ x z
  rintro x z ⟨b, i⟩ - h2
  have : i ≤ false := ((prod_lt_iff' b z i false).1 h2).2.1
  cases i
  · exact ⟨b, rfl⟩
  · exact absurd this (by decide)

/-- The **pyramid formula** of Ehrenborg and Readdy: the `cd`-index of `[x, z] × {0, 1}` is the
pyramid operation applied to the `cd`-index of `[x, z]`. -/
theorem cdx_pyramid {r : α → ℕ} (hr : IsEulerian r) (x z : α) (hxz : x < z) :
    cdx (fun p : α × Bool => r p.1 + p.2.toNat) (x, false) (z, true) = pyrCD (cdx r x z) := by
  revert hxz
  refine Ioo_right_induction (P := fun x z => x < z →
    cdx (fun p : α × Bool => r p.1 + p.2.toNat) (x, false) (z, true) = pyrCD (cdx r x z)) ?_ x z
  intro x z ih hxz
  have h0 := hr.mono hxz
  have hself : cdx (fun p : α × Bool => r p.1 + p.2.toNat) (x, false) (x, true) = 1 := by
    rw [cdx_eq, sum_Ioo_prod]; simp [ee]
  rw [cdx_eq, sum_Ioo_prod, sum_Ioc_eq hxz, sum_Ico_eq hxz]
  simp only [cdx_prod_false, hself, one_mul, Bool.toNat_false, Bool.toNat_true, add_zero]
  have e1 : r z + 1 - r z = 2 * 0 + 1 := by omega
  have e2 : r z + 1 - r x - 1 = r z - r x := by omega
  have e3 : r z + 1 - (r x + 1) = r z - r x := by omega
  rw [e1, e2, e3, kap_odd, pow_zero, mul_one]
  have h1 : ∀ y ∈ Ioo x z, cdx r x y * kap (r z + 1 - r y) = cdx r x y * kap (r z - r y + 1) := by
    intro y hy
    have := hr.mono (mem_Ioo.1 hy).2
    rw [show r z + 1 - r y = r z - r y + 1 by omega]
  have h2 : ∀ y ∈ Ioo x z, cdx (fun p : α × Bool => r p.1 + p.2.toNat) (x, false) (y, true) *
      kap (r z + 1 - (r y + 1)) = (1 / 2 : ℝ) • (cdx r x y * (lc * kap (r z - r y)) +
        lc * (cdx r x y * kap (r z - r y)) +
        ∑ w ∈ Ioo x y, cdx r x w * ld * (cdx r w y * kap (r z - r y))) := by
    intro y hy
    rw [ih y hy (mem_Ioo.1 hy).1, pyrCD_cdx hr, Nat.add_sub_add_right]
    simp only [smul_mul_assoc, add_mul, mul_assoc, sum_mul]
  have h3 : ∀ x, (1 / 2 : ℝ) • ∑ y ∈ Ioo x z, cdx r x y * kap (r z - r y) =
      cdx r x z - ee (r z - r x - 1) := fun x => by rw [cdx_eq r x z]; abel
  have h4 : (1 / 2 : ℝ) • ∑ y ∈ Ioo x z, ∑ w ∈ Ioo x y, cdx r x w * ld * (cdx r w y * kap (r z - r y)) =
      ∑ w ∈ Ioo x z, cdx r x w * ld * cdx r w z -
        ∑ w ∈ Ioo x z, cdx r x w * (ld * ee (r z - r w - 1)) := by
    rw [sum_Ioo_comm x z fun w y => cdx r x w * ld * (cdx r w y * kap (r z - r y)), smul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum, ← mul_smul_comm, h3, mul_sub, mul_assoc, mul_assoc]
  have h5 : (1 / 2 : ℝ) • ∑ y ∈ Ioo x z, lc * (cdx r x y * kap (r z - r y)) =
      lc * cdx r x z - lc * ee (r z - r x - 1) := by
    rw [← mul_sum, ← mul_smul_comm, h3, mul_sub]
  have hqq : ∀ q : CD, qq * q = lc * (lc * q) - (2 : ℝ) • (ld * q) := fun q => by
    rw [qq, sub_mul, smul_mul_assoc, mul_assoc]
  have h6 : ∀ y ∈ Ioo x z, (1 / 2 : ℝ) • (cdx r x y * (lc * kap (r z - r y))) -
      cdx r x y * (ld * ee (r z - r y - 1)) = -(1 / 2 : ℝ) • (cdx r x y * kap (r z - r y + 1)) := by
    intro y hy
    have h7 := hr.mono (mem_Ioo.1 hy).2
    rw [← mul_smul_comm, ← mul_sub, ← mul_smul_comm]
    obtain ⟨m, hm⟩ : ∃ m, r z - r y = m + 1 := ⟨r z - r y - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [kap_odd, ee_even, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, kap_even, pow_succ', hqq]
      simp only [mul_smul_comm, mul_sub, mul_neg]
      module
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, kap_even, ee_odd, kap_odd, mul_zero]
      simp only [mul_smul_comm, mul_sub, mul_neg, mul_zero]
      module
  have h7 := hr.euler_cdx x z hxz
  have h8 : ee (r z - r x) + (1 / 2 : ℝ) • (kap (r z - r x) - lc * ee (r z - r x - 1) +
      (1 / 2 : ℝ) • (-(2 : ℝ) • ee (r z - r x))) = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, r z - r x = m + 1 := ⟨r z - r x - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [kap_odd, ee_even, ee_odd]; module
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, kap_even, ee_odd, ee_even, mul_zero]; module
  have h9 := sum_congr rfl h6
  rw [sum_sub_distrib, ← smul_sum, ← smul_sum, h7] at h9
  rw [sum_congr rfl h1, sum_congr rfl h2, h7, ← smul_sum, sum_add_distrib, sum_add_distrib,
    pyrCD_cdx hr]
  linear_combination (norm := module) h8 + (1 / 2 : ℝ) • h9 + (1 / 2 : ℝ) • h4 + (1 / 2 : ℝ) • h5

end Pyramid

/-! ### The toric `g`-polynomial -/

open scoped Classical in
/-- The toric `g`-polynomial of the interval `[x, z]`, by its recursion: `g = 1` for a one-element
interval, and otherwise `g[x, z]` is the truncation in degrees at most `(ρ - 1) / 2` of
`(1 - t) ∑ g[x, y] (t - 1) ^ (ρ(y, z) - 1)`, where `x ≤ y < z` and `ρ = ρ(x, z)`. -/
noncomputable def toricG (r : α → ℕ) (x z : α) : ℝ[X] :=
  if x = z then 1 else tr (r z - r x - 1)
    ((1 - X) * ∑ y ∈ (Ico x z).attach, toricG r x y.1 * (X - 1) ^ (r z - r y.1 - 1))
termination_by #(Ico x z)
decreasing_by
  have hy := mem_Ico.1 y.2
  refine card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩
  · have := mem_Ico.1 hw; exact mem_Ico.2 ⟨this.1, this.2.trans hy.2⟩
  · exact lt_irrefl _ (mem_Ico.1 (h y.2)).2

@[simp] lemma toricG_self (r : α → ℕ) (x : α) : toricG r x x = 1 := by rw [toricG]; simp

/-- The toric `h`-polynomial of the boundary, `∑ g[x, y] (t - 1) ^ (ρ(y, z) - 1)` over `x ≤ y < z`. -/
noncomputable def toricH (r : α → ℕ) (x z : α) : ℝ[X] :=
  ∑ y ∈ Ico x z, toricG r x y * (X - 1) ^ (r z - r y - 1)

lemma toricG_eq (r : α → ℕ) {x z : α} (h : x < z) :
    toricG r x z = tr (r z - r x - 1) ((1 - X) * toricH r x z) := by
  rw [toricG, ite_eq_right h.ne, toricH,
    sum_attach (Ico x z) fun y => toricG r x y * (X - 1) ^ (r z - r y - 1)]

/-- `ev` of a family of polynomials satisfying a bound satisfies it. -/
lemma Lo_ev {n : ℕ} (B : W → ℝ[X]) (φ : CD) (h : ∀ w, Lo n (B w)) : Lo n (ev B φ) := by
  refine CD.induction (P := fun φ => Lo n (ev B φ)) φ (fun w => by rw [ev_mon]; exact h w) ?_ ?_
  · intro φ ψ h1 h2; rw [map_add]; exact h1.add h2
  · intro a φ h1 i hi; rw [map_smul, coeff_smul, h1 i hi, smul_zero]

/-- `f ↦ t ^ (r + 1) f (1 / t)` as a linear map. -/
noncomputable def hatL (r : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun := hat r
  map_add' f g := reflect_add f g _
  map_smul' a f := by simp only [hat, smul_eq_C_mul, reflect_C_mul, RingHom.id_apply]

lemma hatL_apply (r : ℕ) (f : ℝ[X]) : hatL r f = hat r f := rfl

/-- The value of `γ` on the `cd`-index of an interval of rank `n + 1` has degree at most `n / 2`. -/
lemma Lo_gam_cdx {r : α → ℕ} (hr : IsEulerian r) {x z : α} (h : x < z) :
    Lo (r z - r x - 1) (ev gam (cdx r x z)) := by
  have e := ev_cdx_congr hr.mono x z h gam (fun w => tr (r z - r x - 1) (gam w)) fun w hw => by
    rw [tr_of_Lo]; convert Lo_gam w using 1; omega
  rw [e]
  exact Lo_ev _ _ fun w => Lo_tr _ _

/-- **Lemma 1**: the toric `g`-polynomial is the value of `γ` on the `cd`-index, and equation (1.1)
holds: `(1 - t) h(∂P) = g(P) - ĝ(P)`. -/
theorem toricG_eq_gam {r : α → ℕ} (hr : IsEulerian r) (x z : α) (hxz : x < z) :
    toricG r x z = ev gam (cdx r x z) ∧
    (1 - X) * toricH r x z = toricG r x z - hat (r z - r x - 1) (toricG r x z) := by
  revert hxz
  refine Ioo_right_induction (P := fun x z => x < z → toricG r x z = ev gam (cdx r x z) ∧
    (1 - X) * toricH r x z = toricG r x z - hat (r z - r x - 1) (toricG r x z)) ?_ x z
  intro x z ih hxz
  have h0 := hr.mono hxz
  have h1 : ev hw (cdx r x z) = toricH r x z := by
    have e1 : ev hw (cdx r x z) = ev (fun w => eps w • (X - 1 : ℝ[X]) ^ w.deg) (cdx r x z) +
        ev (cop fun u v => eps v • (gam u * (X - 1) ^ v.deg)) (cdx r x z) := ev_add_fun _ _ _
    have e2 : ∀ (x z : α) (q : ℝ[X]), x < z → ev (fun w => eps w • (q * (X - 1 : ℝ[X]) ^ w.deg)) (cdx r x z) =
        q * (X - 1) ^ (r z - r x - 1) := by
      intro x z q h
      rw [ev_cdx_congr hr.mono x z h _ (fun w => eps w • (q * (X - 1 : ℝ[X]) ^ (r z - r x - 1)))
        fun w hw => by rw [show w.deg = r z - r x - 1 by omega]]
      have := ev_map (LinearMap.toSpanSingleton ℝ ℝ[X] (q * (X - 1 : ℝ[X]) ^ (r z - r x - 1))) eps
        (cdx r x z)
      simp only [LinearMap.toSpanSingleton_apply] at this
      rw [← this, hr.eps_cdx x z h, one_smul]
    have e3 := e2 x z 1 hxz
    simp only [one_mul] at e3
    rw [e1, e3, ← hr.coproduct, toricH, sum_Ico_eq hxz, toricG_self, one_mul]
    congr 1
    refine sum_congr rfl fun y hy => ?_
    rw [(ih y hy (mem_Ioo.1 hy).1).1]
    have : (fun u => ev (fun v => eps v • (gam u * (X - 1 : ℝ[X]) ^ v.deg)) (cdx r y z)) =
        fun u => gam u * (X - 1 : ℝ[X]) ^ (r z - r y - 1) := funext fun u => e2 y z _ (mem_Ioo.1 hy).2
    rw [this]
    exact (ev_map (LinearMap.mulRight ℝ ((X - 1 : ℝ[X]) ^ (r z - r y - 1))) gam _).symm
  have h2 : (1 - X) * toricH r x z = ev gam (cdx r x z) -
      hat (r z - r x - 1) (ev gam (cdx r x z)) := by
    have e1 : (1 - X) * ev hw (cdx r x z) = ev (fun w => (1 - X) * hw w) (cdx r x z) :=
      ev_map (LinearMap.mulLeft ℝ (1 - X)) hw _
    have e2 : ev hgam (cdx r x z) = hat (r z - r x - 1) (ev gam (cdx r x z)) := by
      rw [← hatL_apply, ev_map]
      refine ev_cdx_congr hr.mono x z hxz _ _ fun w hw => ?_
      rw [hgam, hatL_apply, show r z - r x - 1 = w.deg by omega]
    have e3 : (fun w => (1 - X) * hw w) = fun w => gam w + (-1 : ℝ) • hgam w := by
      funext w; rw [one_sub_X_mul_hw]; module
    rw [← h1, e1, e3, ev_add_fun, ev_smul_fun, e2]; module
  have hL := Lo_gam_cdx hr hxz
  have h3 : toricG r x z = ev gam (cdx r x z) := by
    rw [toricG_eq r hxz, h2, map_sub, tr_of_Lo hL, tr_of_Hi ((Hi_hat hL).mono (Nat.le_succ _)), sub_zero]
  exact ⟨h3, by rw [h2, h3]⟩

end AugmentedChowSimplexMinimum

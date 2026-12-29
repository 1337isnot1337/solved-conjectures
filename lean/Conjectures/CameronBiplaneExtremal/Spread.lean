import Conjectures.CameronBiplaneExtremal.Fans
import Conjectures.CameronBiplaneExtremal.Traces
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The spread: Lemma 4

`Twist K F` packs the involution `σ x = x ^ r` of the quadratic extension `F` of `K` together with
an element `δ ≠ 0` of norm different from `1`. The planes `W c = {(x, c (σ x + δ x))}`, `c ≠ 0`, and
the two axes partition the nonzero vectors of `F × F`. The one-dimensional `K`-subspaces of `W c`
are indexed by the values `σ x / x`, which form the set `dirs`.
-/

namespace CameronBiplaneExtremal

open Finset

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable (K F) in
/-- The conjugation of a quadratic extension and an element `δ ≠ 0` of norm `≠ 1`. -/
structure Twist where
  /-- the conjugation `x ↦ x ^ r` -/
  σ : F →ₐ[K] F
  /-- the element `δ` -/
  δ : F
  σσ : ∀ x, σ (σ x) = x
  fix : ∀ x, σ x = x → ∃ k : K, x = algebraMap K F k
  δ_ne : δ ≠ 0
  norm_ne : δ * σ δ ≠ 1

/-- The conjugation and `δ` exist when `|F| = |K|²` and `|K| > 3`. -/
lemma exists_twist [Fintype K] [Fintype F] (h : Fintype.card F = Fintype.card K ^ 2)
    (h3 : 3 < Fintype.card K) : ∃ D : Twist K F, ∀ x, D.σ x = x ^ Fintype.card K := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : K, d ∉ ({0, 1, -1} : Finset K) := by
    by_contra! hall
    have : Fintype.card K ≤ ({0, 1, -1} : Finset K).card := by
      rw [← card_univ]; exact card_le_card fun x _ => hall x
    have := card_le_three (a := (0 : K)) (b := 1) (c := -1)
    omega
  simp only [mem_insert, mem_singleton, not_or] at hd
  have hσ : ∀ x : F, FiniteField.frobeniusAlgHom K F x = x ^ Fintype.card K := fun x => by simp
  refine ⟨⟨FiniteField.frobeniusAlgHom K F, algebraMap K F d, ?_, ?_, ?_, ?_⟩, hσ⟩
  · intro x
    rw [hσ, hσ, ← pow_mul, ← sq, ← h, FiniteField.pow_card]
  · intro x hx
    rw [hσ] at hx
    have hsub : univ.image (algebraMap K F) ⊆ univ.filter fun x : F => x ^ Fintype.card K = x := by
      intro y hy
      obtain ⟨k, _, rfl⟩ := mem_image.1 hy
      simp [← map_pow, FiniteField.pow_card]
    have hle : (univ.filter fun x : F => x ^ Fintype.card K = x).card
        ≤ (univ.image (algebraMap K F)).card := by
      rw [card_image_of_injective _ (algebraMap K F).injective, card_univ]
      have h1 : 1 < Fintype.card K := by omega
      have hne := FiniteField.X_pow_card_sub_X_ne_zero F h1
      have hdeg := FiniteField.X_pow_card_sub_X_natDegree_eq F h1
      refine le_trans (card_le_card (t := (Polynomial.X ^ Fintype.card K
        - Polynomial.X : Polynomial F).roots.toFinset) ?_)
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg))
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      simpa [sub_eq_zero] using hy
    have : x ∈ univ.image (algebraMap K F) := by
      rw [eq_of_subset_of_card_le hsub hle]; exact mem_filter.2 ⟨mem_univ x, hx⟩
    obtain ⟨k, _, hk⟩ := mem_image.1 this
    exact ⟨k, hk.symm⟩
  · simpa using hd.1
  · rw [AlgHom.commutes, ← map_mul, Ne, ← map_one (algebraMap K F),
      (algebraMap K F).injective.eq_iff]
    intro h
    rcases mul_self_eq_one_iff.1 h with h | h
    · exact hd.2.1 h
    · exact hd.2.2 h

namespace Twist

variable (D : Twist K F)

lemma σ_ne {x : F} (hx : x ≠ 0) : D.σ x ≠ 0 := fun h => hx (by rw [← D.σσ x, h, map_zero])

/-- The direction of a nonzero vector `x` of the plane `F`. -/
def dir (x : F) : F := D.σ x / x

lemma dir_mul_σ {x : F} (hx : x ≠ 0) : D.dir x * D.σ (D.dir x) = 1 := by
  rw [dir, map_div₀, D.σσ]
  have := D.σ_ne hx
  field_simp

lemma dir_add_ne {x : F} (hx : x ≠ 0) : D.dir x + D.δ ≠ 0 := by
  intro h
  have h1 : D.δ = -D.dir x := by linear_combination h
  apply D.norm_ne
  rw [h1, map_neg, neg_mul_neg, D.dir_mul_σ hx]

lemma dir_smul {k : K} (hk : k ≠ 0) (x : F) : D.dir (algebraMap K F k * x) = D.dir x := by
  rw [dir, map_mul, AlgHom.commutes, mul_div_mul_left _ _ (by simpa using hk), dir]

lemma dir_eq {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : D.dir x = D.dir y) :
    ∃ k : K, k ≠ 0 ∧ y = algebraMap K F k * x := by
  rw [dir, dir, div_eq_div_iff hx hy] at h
  obtain ⟨k, hk⟩ := D.fix (y / x) (by
    rw [map_div₀, div_eq_div_iff (D.σ_ne hx) hx]; linear_combination -h)
  refine ⟨k, ?_, by rw [← hk, div_mul_cancel₀ _ hx]⟩
  rintro rfl
  rw [map_zero, div_eq_zero_iff] at hk
  exact hk.elim hy hx

/-- The factor `σ x + δ x` of the second coordinate. -/
lemma factor_eq {x : F} (hx : x ≠ 0) : D.σ x + D.δ * x = x * (D.dir x + D.δ) := by
  rw [dir]; field_simp

lemma factor_ne {x : F} (hx : x ≠ 0) : D.σ x + D.δ * x ≠ 0 := by
  rw [D.factor_eq hx]; exact mul_ne_zero hx (D.dir_add_ne hx)

/-- The map `x ↦ (x, c (σ x + δ x))`. -/
def emb (c : F) : F →ₗ[K] F × F :=
  LinearMap.prod LinearMap.id
    (LinearMap.mulLeft K c ∘ₗ (D.σ.toLinearMap + LinearMap.mulLeft K D.δ))

lemma emb_apply (c x : F) : D.emb c x = (x, c * (D.σ x + D.δ * x)) := rfl

/-- The plane `W_c`. -/
def W (c : F) : Submodule K (F × F) := LinearMap.range (D.emb c)

/-- The axis `L₀ = {(x, 0)}`. -/
def L₀ (K F : Type) [Field K] [Field F] [Algebra K F] : Submodule K (F × F) :=
  LinearMap.ker (LinearMap.snd K F F)

/-- The axis `L_∞ = {(0, y)}`. -/
def Linf (K F : Type) [Field K] [Field F] [Algebra K F] : Submodule K (F × F) :=
  LinearMap.ker (LinearMap.fst K F F)

lemma mem_W {c : F} {v : F × F} : v ∈ D.W c ↔ v.2 = c * (D.σ v.1 + D.δ * v.1) := by
  constructor
  · rintro ⟨x, rfl⟩; rfl
  · intro h; exact ⟨v.1, by rw [emb_apply, ← h]⟩

/-- The parameter `c` of the plane that contains `v`. -/
def par (v : F × F) : F := v.2 / (D.σ v.1 + D.δ * v.1)

lemma mem_W_iff {c : F} {v : F × F} (h1 : v.1 ≠ 0) : v ∈ D.W c ↔ c = D.par v := by
  rw [mem_W, par, eq_div_iff (D.factor_ne h1), eq_comm]

/-- **Lemma 4 (i).** The nonzero vectors are partitioned by the axes and the planes `W_c`. -/
theorem lemma4_partition {v : F × F} (hv : v ≠ 0) :
    ∃! U : Submodule K (F × F),
      (U = L₀ K F ∨ U = Linf K F ∨ ∃ c : F, c ≠ 0 ∧ U = D.W c) ∧ v ∈ U := by
  have m0 : v ∈ L₀ K F ↔ v.2 = 0 := by simp [L₀]
  have mi : v ∈ Linf K F ↔ v.1 = 0 := by simp [Linf]
  have hW : ∀ c, c ≠ 0 → v ∈ D.W c → v.1 ≠ 0 ∧ v.2 ≠ 0 := by
    intro c hc h
    rw [mem_W] at h
    have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 (by rw [h, h1]; simp))
    exact ⟨h1, by rw [h]; exact mul_ne_zero hc (D.factor_ne h1)⟩
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
    refine ⟨Linf K F, ⟨Or.inr (Or.inl rfl), mi.2 h1⟩, ?_⟩
    rintro U ⟨rfl | rfl | ⟨c, hc, rfl⟩, hU⟩
    · exact absurd (m0.1 hU) h2
    · rfl
    · exact absurd h1 (hW c hc hU).1
  by_cases h2 : v.2 = 0
  · refine ⟨L₀ K F, ⟨Or.inl rfl, m0.2 h2⟩, ?_⟩
    rintro U ⟨rfl | rfl | ⟨c, hc, rfl⟩, hU⟩
    · rfl
    · exact absurd (mi.1 hU) h1
    · exact absurd h2 (hW c hc hU).2
  · refine ⟨D.W (D.par v), ⟨Or.inr (Or.inr ⟨_, div_ne_zero h2 (D.factor_ne h1), rfl⟩),
      (D.mem_W_iff h1).2 rfl⟩, ?_⟩
    rintro U ⟨rfl | rfl | ⟨c, hc, rfl⟩, hU⟩
    · exact absurd (m0.1 hU) h2
    · exact absurd (mi.1 hU) h1
    · rw [(D.mem_W_iff h1).1 hU]

variable [DecidableEq F]

lemma slope_eq {v : F × F} (h1 : v.1 ≠ 0) :
    slope v = some (D.par v * (D.dir v.1 + D.δ)) := by
  rw [slope, ite_eq_right h1, par, D.factor_eq h1]
  have := D.dir_add_ne h1
  congr 1
  field_simp

/-- **Lemma 4 (ii)**: nonzero vectors of `W_c` in one `q`-class are proportional over `K`. -/
theorem lemma4_line {c : F} (hc : c ≠ 0) {v v' : F × F} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (h : v ∈ D.W c) (h' : v' ∈ D.W c) (hs : slope v = slope v') :
    ∃ k : K, k ≠ 0 ∧ v' = algebraMap K F k • v := by
  have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 (by rw [D.mem_W.1 h, h1]; simp))
  have h1' : v'.1 ≠ 0 := fun h1 => hv' (Prod.ext h1 (by rw [D.mem_W.1 h', h1]; simp))
  rw [D.slope_eq h1, D.slope_eq h1', ← (D.mem_W_iff h1).1 h, ← (D.mem_W_iff h1').1 h',
    Option.some.injEq] at hs
  obtain ⟨k, hk, hk'⟩ := D.dir_eq h1 h1' (add_right_cancel (mul_left_cancel₀ hc hs))
  refine ⟨k, hk, Prod.ext hk' ?_⟩
  rw [D.mem_W.1 h', hk', Prod.smul_snd, D.mem_W.1 h, smul_eq_mul, map_mul, AlgHom.commutes]
  ring

section Finite

variable [Fintype F]

/-- The set of directions. -/
def dirs : Finset F := (univ.erase (0 : F)).image D.dir

lemma dir_mem {x : F} (hx : x ≠ 0) : D.dir x ∈ D.dirs :=
  mem_image_of_mem _ (mem_erase.2 ⟨hx, mem_univ _⟩)

/-- There are `r + 1` directions. -/
lemma card_dirs [Fintype K] (h : Fintype.card F = Fintype.card K ^ 2) :
    D.dirs.card = Fintype.card K + 1 := by
  classical
  have h1 := card_eq_sum_card_image D.dir (univ.erase (0 : F))
  have h2 : ∀ u ∈ (univ.erase (0 : F)).image D.dir,
      ((univ.erase (0 : F)).filter fun x => D.dir x = u).card = Fintype.card K - 1 := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
    have hx := (mem_erase.1 hx).1
    rw [← card_univ, ← card_erase_of_mem (mem_univ (0 : K))]
    symm
    refine card_bij (fun k _ => algebraMap K F k * x) ?_ ?_ ?_
    · intro k hk
      have hk := (mem_erase.1 hk).1
      simp [D.dir_smul hk, hk, hx]
    · intro k _ k' _ e
      exact (algebraMap K F).injective (mul_right_cancel₀ hx e)
    · intro y hy
      obtain ⟨hy, e⟩ := mem_filter.1 hy
      obtain ⟨k, hk, hk'⟩ := D.dir_eq hx (mem_erase.1 hy).1 e.symm
      exact ⟨k, by simp [hk], hk'.symm⟩
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, h] at h1
  have hK : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card K = m + 2 := ⟨Fintype.card K - 2, by omega⟩
  rw [hm] at h1 ⊢
  change _ = (dirs D).card * _ at h1
  have h3 : (m + 2) ^ 2 - 1 = (m + 3) * (m + 1) := by
    have : (m + 2) ^ 2 = (m + 3) * (m + 1) + 1 := by ring
    omega
  rw [h3] at h1
  exact (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h1).symm

/-- **Lemma 4 (ii)**: `W_c` meets exactly `r + 1` of the `q`-classes. -/
theorem lemma4_classes [Fintype K] (h : Fintype.card F = Fintype.card K ^ 2) {c : F} (hc : c ≠ 0) :
    ((univ.erase (0 : F)).image fun x => slope (D.emb c x)).card = Fintype.card K + 1 := by
  rw [← D.card_dirs h, dirs]
  have : ((univ.erase (0 : F)).image fun x => slope (D.emb c x))
      = ((univ.erase (0 : F)).image D.dir).image fun u => some (c * (u + D.δ)) := by
    rw [image_image]
    refine image_congr fun x hx => ?_
    have hx : x ≠ 0 := by simpa using hx
    have h1 : (D.emb c x).1 ≠ 0 := hx
    rw [D.slope_eq h1, ← (D.mem_W_iff h1).1 ⟨x, rfl⟩]
    rfl
  rw [this, card_image_of_injective]
  intro u u' e
  simpa [hc] using e

/-- **Lemma 4 (iii)**: at most two `q`-classes meet both `W_c` and `W_{c'}`, `c ≠ c'`. In
coordinates, at most two slopes have both forms `c (u + δ)` and `c' (u' + δ)`. -/
theorem lemma4_common {c c' : F} (hc : c ≠ 0) (hc' : c' ≠ 0) (hne : c ≠ c') :
    (univ.filter fun s : F => (∃ u ∈ D.dirs, s = c * (u + D.δ)) ∧
      ∃ u ∈ D.dirs, s = c' * (u + D.δ)).card ≤ 2 := by
  by_contra! h3
  obtain ⟨s₁, h1, s₂, h2, s₃, h3, h12, h13, h23⟩ := two_lt_card.1 h3
  have hu : ∀ u ∈ D.dirs, u ≠ 0 ∧ D.σ u = u⁻¹ := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
    have := D.dir_mul_σ (mem_erase.1 hx).1
    exact ⟨left_ne_zero_of_mul_eq_one this, eq_inv_of_mul_eq_one_right this⟩
  -- each common slope gives a root of one quadratic polynomial
  let α := c / c'
  let β := D.δ * (α - 1)
  have hα : α ≠ 0 := div_ne_zero hc hc'
  have hα1 : α - 1 ≠ 0 := by
    intro h; exact hne (by
      have : c / c' = 1 := sub_eq_zero.1 h
      rwa [div_eq_one_iff_eq hc'] at this)
  have hβ : β ≠ 0 := mul_ne_zero D.δ_ne hα1
  have key : ∀ s ∈ univ.filter (fun s : F => (∃ u ∈ D.dirs, s = c * (u + D.δ)) ∧
      ∃ u ∈ D.dirs, s = c' * (u + D.δ)), ∃ u, s = c * (u + D.δ) ∧
      (α * D.σ β) * u ^ 2 + (α * D.σ α + β * D.σ β - 1) * u + β * D.σ α = 0 := by
    intro s hs
    obtain ⟨_, ⟨u, hud, hsu⟩, u', hud', hsu'⟩ := mem_filter.1 hs
    obtain ⟨hu0, hσu⟩ := hu u hud
    obtain ⟨hu0', hσu'⟩ := hu u' hud'
    refine ⟨u, hsu, ?_⟩
    have e1 : u' = α * u + β := by
      have : c * (u + D.δ) = c' * (u' + D.δ) := by rw [← hsu, hsu']
      simp only [β, α]
      field_simp
      linear_combination -this
    have e2 : (α * u + β) * (D.σ α * u⁻¹ + D.σ β) = 1 := by
      rw [← hσu, ← map_mul, ← map_add, ← e1, hσu', mul_inv_cancel₀ hu0']
    have e3 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    linear_combination u * e2 - (α * u + β) * D.σ α * e3
  obtain ⟨u₁, hs₁, q₁⟩ := key _ h1
  obtain ⟨u₂, hs₂, q₂⟩ := key _ h2
  obtain ⟨u₃, hs₃, q₃⟩ := key _ h3
  have n12 : u₁ ≠ u₂ := fun h => h12 (by rw [hs₁, hs₂, h])
  have n13 : u₁ ≠ u₃ := fun h => h13 (by rw [hs₁, hs₃, h])
  have n23 : u₂ ≠ u₃ := fun h => h23 (by rw [hs₂, hs₃, h])
  exact mul_ne_zero hα (D.σ_ne hβ) (quadratic_three_roots n12 n13 n23 q₁ q₂ q₃).1

end Finite

end Twist

/-- The element `ω` and its coordinate maps exist for a quadratic extension. -/
lemma exists_coords [Fintype K] [Fintype F] (h : Fintype.card F = Fintype.card K ^ 2) :
    Nonempty (Coords K F) := by
  classical
  have hK : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨ω, hω⟩ : ∃ ω : F, ∀ k : K, ω ≠ algebraMap K F k := by
    by_contra! hall
    have := Fintype.card_le_of_surjective (algebraMap K F) fun ω => by
      obtain ⟨k, hk⟩ := hall ω; exact ⟨k, hk.symm⟩
    rw [h] at this
    nlinarith
  let φ : K × K →ₗ[K] F := LinearMap.coprod (Algebra.linearMap K F)
    (LinearMap.toSpanSingleton K F ω)
  have hφ : ∀ a b : K, φ (a, b) = algebraMap K F a + algebraMap K F b * ω := fun a b => by
    simp [φ, Algebra.smul_def]
  have huniq : ∀ a b : K, algebraMap K F a + algebraMap K F b * ω = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hb : b = 0 := by
      by_contra hb
      refine hω (-a / b) ?_
      have : algebraMap K F b ≠ 0 := by simpa using hb
      rw [map_div₀, map_neg, eq_div_iff this]
      linear_combination hab
    subst hb
    simpa using hab
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [hφ] at hab
    obtain ⟨h1, h2⟩ := huniq a b hab
    rw [h1, h2]; rfl
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [Fintype.card_prod, h, sq]⟩
  let ψ := (LinearEquiv.ofBijective φ hbij).symm
  refine ⟨⟨ω, LinearMap.fst K K K ∘ₗ ψ.toLinearMap, LinearMap.snd K K K ∘ₗ ψ.toLinearMap, ?_,
    huniq⟩⟩
  intro z
  have := (LinearEquiv.ofBijective φ hbij).apply_symm_apply z
  conv_lhs => rw [← this]
  exact hφ _ _

end CameronBiplaneExtremal

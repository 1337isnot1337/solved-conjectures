import Conjectures.GorensteinFourSI.TwoSection
import Conjectures.ZanelloLevelFirstHalf

/-!
# Weak Lefschetz in three variables

This module formalizes `results/ternary-weak-lefschetz`: restrictions on a counterexample to the
weak Lefschetz property for standard graded Artinian Gorenstein algebras `A = k[x₀, x₁, x₂] / I`
(Migliore and Zanello, Question 3.8).

An algebra is given by an ideal `I` of `k[x₀, x₁, x₂]`. `GorensteinFourSI.IsGorenstein I e` says
that `I` is homogeneous, `A` is finite dimensional, the socle (the elements killed by all
variables) is the graded piece of degree `e`, and that piece has dimension one.
`ZanelloLevelInterval.hilbertFunction I i` is `dim_k A_i`. `HasWLP I` says that some linear form
`L` gives, in every degree, an injective or surjective multiplication `A_i → A_(i+1)`.

**Two claims of the written note are hypotheses.** The separation theorem of `SEPARATION.md` §3
(`Separation`) and the growth criteria of `MIDDLE-GROWTH.md` (`GrowthCriteria`) are stated as
propositions and used as hypotheses, because their proofs use morphisms of the projective plane,
Bézout's theorem, the Hilbert–Burch and Buchsbaum–Eisenbud resolutions, vector bundles on the plane
and the Grauert–Mülich theorem, none of which is available in Mathlib. The reduction of Boij,
Migliore, Miró-Roig, Nagel and Zanello is the hypothesis `CompressedReduction`.

Everything else is proved:

* `hasWLP_iff`, `hasWLP_iff_line`: the weak Lefschetz property is surjectivity in the middle
  degree, for compressed algebras the condition `S_d = I_d + L S_(d-1)` on the line `L = 0`.
* `isCompressed_iff`, `diff_compressed`, `finrank_part_d`, `numGens_eq_linRel`: in socle degree
  `2d - 1` compressed means `I_(d-1) = 0`; then `g_(d-1) = d`, `dim I_d = d + 1`, and `ν_(d+1)`
  is the number of linear relations among the forms of `I_d`.
* `finrank_inf_mul_le`, `not_le_mul`: inequality (4) of `SEPARATION.md` and the absence of a
  common factor of `I_d`; `middle_no_common_factor`: the same for `I_(⌊e/2⌋+1)` in any socle
  degree (`MIDDLE-GROWTH.md` §1); `isGorenstein_colon`: colon ideals are Gorenstein.
* `separation_corollary`: the Corollary of `SEPARATION.md` §4, from `Separation`.
* `sperner_bound`: bound (1) of `MIDDLE-GROWTH.md`, from `GrowthCriteria`; `diff_ge_min` is the
  binary growth step, from the O-sequence theorem of `ZanelloLevelFirstHalf`.
* `hasWLP_of_linRel`: the criterion for compressed algebras with at least `d - 2` linear
  relations, from `GrowthCriteria`.
-/

namespace TernaryWeakLefschetz

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_apply con_mem hilbertFunction hilbertFunction_add
  IsLevelAlgebra pol_le_of_level finrank_pol)
open GorensteinFourSI (IsGorenstein kerIdeal mem_kerIdeal mem_kerIdeal_of_pol mem_kerIdeal_con
  kerIdeal_isGorenstein hilbertFunction_symm part orth_orth IsGorenstein.exists_form)
open ZanelloLevelFirstHalf (firstDiff IsOSequence mem_orth mul_mem_pol pol_mul_pol)

variable {k : Type*} [Field k]

/-! ## Definitions -/

/-- The polynomial ring `k[x₀, x₁, x₂]`. -/
abbrev Sk (k : Type*) [Field k] := MvPolynomial (Fin 3) k

/-- The first difference `g_i = h_i - h_(i-1)` of the Hilbert function, with `h_(-1) = 0`. -/
noncomputable def diff (I : Ideal (Sk k)) (i : ℕ) : ℤ := firstDiff (hilbertFunction I) i

/-- The part of degree `i + 1` of `𝔪 I`: the span of `x_t f` with `f ∈ I` of degree `i`. -/
noncomputable def lowerPart (I : Ideal (Sk k)) (i : ℕ) : Submodule k (Sk k) :=
  ⨆ t : Fin 3, (part I i).map (LinearMap.mulLeft k (X t))

/-- The number `ν_i` of minimal generators of degree `i` of a homogeneous ideal `I`, that is the
dimension of the part of degree `i` of `I / 𝔪 I`. -/
noncomputable def numGens (I : Ideal (Sk k)) : ℕ → ℕ
  | 0 => finrank k (part I 0)
  | i + 1 => finrank k (part I (i + 1)) - finrank k (lowerPart I i)

/-- Multiplication by `L` from degree `i` to degree `i + 1` of `S / I` is injective. -/
def MulInj (I : Ideal (Sk k)) (L : Sk k) (i : ℕ) : Prop :=
  ∀ f ∈ Pol (Fin 3) k i, L * f ∈ I → f ∈ I

/-- Multiplication by `L` from degree `i` to degree `i + 1` of `S / I` is surjective. -/
def MulSurj (I : Ideal (Sk k)) (L : Sk k) (i : ℕ) : Prop :=
  ∀ g ∈ Pol (Fin 3) k (i + 1), ∃ f ∈ Pol (Fin 3) k i, g - L * f ∈ I

/-- **The weak Lefschetz property.** Some linear form `L` induces, in every degree, a
multiplication `(S / I)_i → (S / I)_(i+1)` of maximal rank, that is injective or surjective. -/
def HasWLP (I : Ideal (Sk k)) : Prop :=
  ∃ L ∈ Pol (Fin 3) k 1, ∀ i, MulInj I L i ∨ MulSurj I L i

/-- A compressed Gorenstein algebra of socle degree `e` (of type one): its Hilbert function is
`h_i = min (dim S_i, dim S_(e-i))`. -/
def IsCompressed (I : Ideal (Sk k)) (e : ℕ) : Prop :=
  IsGorenstein I e ∧ ∀ i ≤ e, hilbertFunction I i =
    min (finrank k (Pol (Fin 3) k i)) (finrank k (Pol (Fin 3) k (e - i)))

/-- The linear form `c₀ x₀ + c₁ x₁ + c₂ x₂`. -/
noncomputable def linForm (c : Fin 3 → k) : Sk k := ∑ t, c t • X t

/-! ## The questions and the claims taken as hypotheses -/

/-- **Migliore and Zanello, Question 3.8**, over `k`: does every standard graded Artinian
Gorenstein algebra of codimension three have the weak Lefschetz property? -/
def Question38 (k : Type*) [Field k] : Prop :=
  ∀ (I : Ideal (Sk k)) (e : ℕ), IsGorenstein I e → hilbertFunction I 1 = 3 → HasWLP I

/-- **Boij, Migliore, Miró-Roig, Nagel and Zanello, Lemma 2.4 and Corollary 2.5** (codimension at
most three), over `k` (the note uses it in characteristic zero): if all compressed Gorenstein
quotients of `k[x₀, x₁, x₂]` of odd socle degree have the weak Lefschetz property, then all
Gorenstein quotients of `k[x₀, x₁, x₂]` have it.
This published theorem is an explicit hypothesis. -/
def CompressedReduction (k : Type*) [Field k] : Prop :=
  (∀ (I : Ideal (Sk k)) (e : ℕ), IsCompressed I e → e % 2 = 1 → HasWLP I) →
    ∀ (I : Ideal (Sk k)) (e : ℕ), IsGorenstein I e → HasWLP I

/-- **The growth criteria** of `MIDDLE-GROWTH.md` (a claim of the written note, taken as a
hypothesis), over the field `k`. The note proves them over fields of characteristic zero. Here
`m = ⌊e / 2⌋` and `e ≥ 2`. -/
structure GrowthCriteria (k : Type*) [Field k] : Prop where
  /-- `e = 2m + 1` and `g_m - ν_(m+2) ≤ 2`. -/
  odd_relations : ∀ (I : Ideal (Sk k)) (m : ℕ), IsGorenstein I (2 * m + 1) → 1 ≤ m →
    diff I m - numGens I (m + 2) ≤ 2 → HasWLP I
  /-- `e = 2m + 1` and `g_m ≤ 3`. -/
  odd_small : ∀ (I : Ideal (Sk k)) (m : ℕ), IsGorenstein I (2 * m + 1) → 1 ≤ m →
    diff I m ≤ 3 → HasWLP I
  /-- `e = 2m` and `g_m ≤ 1`. -/
  even_center : ∀ (I : Ideal (Sk k)) (m : ℕ), IsGorenstein I (2 * m) → 1 ≤ m →
    diff I m ≤ 1 → HasWLP I
  /-- `e = 2m` and `g_(m-1) ≤ 4`. -/
  even_previous : ∀ (I : Ideal (Sk k)) (m : ℕ), IsGorenstein I (2 * m) → 1 ≤ m →
    diff I (m - 1) ≤ 4 → HasWLP I

/-- **The separation theorem** of `SEPARATION.md` §3 (a claim of the written note, taken as a
hypothesis), in algebraic form, over the field `k`. The note proves it over algebraically closed
fields of characteristic zero. For a compressed Gorenstein algebra of socle degree `2d - 1` with
`I_(d-1) = 0`, there is a nonzero polynomial `P` in the coefficients of a linear form `L` such that
whenever `P(L) ≠ 0`, for every quadric `q` that does not vanish on the line `B = {L = 0}`,
```
S_d = I_d + q S_(d-2) + L S_(d-1).
```
Over an algebraically closed field, length-two subschemes of `B` are the zero schemes of such `q`,
so this says that `V = I_d` separates every pair of points and every tangent direction of `B`. -/
def Separation (k : Type*) [Field k] : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (I : Ideal (Sk k)), IsGorenstein I (2 * d - 1) → part I (d - 1) = ⊥ →
    ∃ P : MvPolynomial (Fin 3) k, P ≠ 0 ∧ ∀ c : Fin 3 → k, eval c P ≠ 0 →
      ∀ q ∈ Pol (Fin 3) k 2, q ∉ Ideal.span {linForm c} →
        Pol (Fin 3) k d ≤ part I d ⊔ (Pol (Fin 3) k (d - 2)).map (LinearMap.mulLeft k q) ⊔
          (Pol (Fin 3) k (d - 1)).map (LinearMap.mulLeft k (linForm c))

/-! ## Pairing and duality -/

/-- The perfect pairing: a form of degree `i ≤ e` that multiplies every form of degree `e - i`
into `I` lies in `I`. -/
theorem mem_of_mul_mem {I : Ideal (Sk k)} {e i : ℕ} (hI : IsGorenstein I e) (hi : i ≤ e)
    {f : Sk k} (hf : f ∈ Pol (Fin 3) k i) (h : ∀ g ∈ Pol (Fin 3) k (e - i), f * g ∈ I) : f ∈ I := by
  obtain ⟨Φ, hΦ, -, rfl⟩ := hI.exists_form
  refine mem_kerIdeal_of_pol hΦ (Nat.add_sub_cancel' hi) hf fun u hu => ?_
  simpa using mem_kerIdeal.1 (h u hu) 1

/-- The Hilbert function of a Gorenstein algebra is symmetric. -/
theorem hilb_symm {I : Ideal (Sk k)} {e i : ℕ} (hI : IsGorenstein I e) (hi : i ≤ e) :
    hilbertFunction I i = hilbertFunction I (e - i) := by
  obtain ⟨Φ, hΦ, -, rfl⟩ := hI.exists_form
  exact hilbertFunction_symm hΦ (Nat.add_sub_cancel' hi)

/-- Surjectivity from degree `j` gives injectivity from the complementary degree. -/
theorem mulInj_of_mulSurj {I : Ideal (Sk k)} {e i j : ℕ} (hI : IsGorenstein I e)
    (h : i + j + 1 = e) {L : Sk k} (hs : MulSurj I L j) :
    MulInj I L i := by
  intro u hu hLu
  refine mem_of_mul_mem hI (by omega) hu fun g hg => ?_
  obtain ⟨f, -, hf⟩ := hs g (by rwa [show e - i = j + 1 by omega] at hg)
  have : u * g = L * u * f + u * (g - L * f) := by ring
  rw [this]
  exact I.add_mem (I.mul_mem_right _ hLu) (I.mul_mem_left _ hf)

/-- Injectivity into degree `i + 1` gives surjectivity from the complementary degree. -/
theorem mulSurj_of_mulInj {I : Ideal (Sk k)} {e i j : ℕ} (hI : IsGorenstein I e)
    (h : i + j + 1 = e) {L : Sk k} (hL : L ∈ Pol (Fin 3) k 1) (hi : MulInj I L i) :
    MulSurj I L j := by
  obtain ⟨Φ, hΦ, -, rfl⟩ := hI.exists_form
  set N := part (kerIdeal Φ) (j + 1) ⊔ (Pol (Fin 3) k j).map (LinearMap.mulLeft k L)
  have hN : N ≤ Pol (Fin 3) k (j + 1) := by
    refine sup_le inf_le_left ?_
    rintro _ ⟨f, hf, rfl⟩
    have := mul_mem_pol hL hf
    rwa [add_comm 1 j] at this
  have h1 := orth_orth hΦ (show (j + 1) + i = e by omega) hN le_sup_left
  have h2 : Pol (Fin 3) k (j + 1) ≤
      ZanelloLevelFirstHalf.orth Φ (Pol (Fin 3) k (j + 1))
        (ZanelloLevelFirstHalf.orth Φ (Pol (Fin 3) k i) N) := by
    intro g hg
    refine mem_orth.2 ⟨hg, fun u hu => ?_⟩
    obtain ⟨hu, hu'⟩ := mem_orth.1 hu
    have hLu : L * u ∈ kerIdeal Φ := by
      refine mem_kerIdeal_of_pol hΦ (show (1 + i) + j = e by omega) (mul_mem_pol hL hu)
        fun f hf => ?_
      have := hu' (L * f) (mem_sup_right ⟨f, hf, rfl⟩)
      rwa [show u * (L * f) = L * u * f by ring] at this
    have := mem_kerIdeal.1 (hi u hu hLu) g
    rwa [mul_comm] at this
  rw [h1] at h2
  intro g hg
  obtain ⟨r, hr, _, ⟨f, hf, rfl⟩, hsum⟩ := mem_sup.1 (h2 hg)
  refine ⟨f, hf, ?_⟩
  rw [← hsum]
  simpa using hr.2

/-- Surjectivity persists in higher degrees. -/
theorem mulSurj_succ {I : Ideal (Sk k)} {L : Sk k} {j : ℕ} (hs : MulSurj I L j) :
    MulSurj I L (j + 1) := by
  intro g hg
  rw [show j + 1 + 1 = 1 + (j + 1) by omega, ← pol_mul_pol] at hg
  refine Submodule.mul_induction_on hg (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · obtain ⟨f, hf, hbf⟩ := hs b hb
    refine ⟨a * f, by simpa [add_comm] using mul_mem_pol ha hf, ?_⟩
    rw [show a * b - L * (a * f) = a * (b - L * f) by ring]
    exact I.mul_mem_left _ hbf
  · obtain ⟨f, hf, hxf⟩ := hx
    obtain ⟨f', hf', hyf⟩ := hy
    refine ⟨f + f', add_mem hf hf', ?_⟩
    rw [show x + y - L * (f + f') = (x - L * f) + (y - L * f') by ring]
    exact I.add_mem hxf hyf

theorem mulSurj_of_le {I : Ideal (Sk k)} {L : Sk k} {j j' : ℕ} (hs : MulSurj I L j)
    (h : j ≤ j') : MulSurj I L j' := by
  induction h with
  | refl => exact hs
  | step _ ih => exact mulSurj_succ ih

/-- For a Gorenstein algebra of socle degree `e`, with `m = ⌊e / 2⌋`, surjectivity of one
multiplication by a linear form from degree `m` to degree `m + 1` gives the weak Lefschetz
property (surjectivity persists, and duality gives the earlier injections). -/
theorem hasWLP_of_mulSurj {I : Ideal (Sk k)} {e : ℕ} (hI : IsGorenstein I e) {L : Sk k}
    (hL : L ∈ Pol (Fin 3) k 1) (hs : MulSurj I L (e / 2)) : HasWLP I := by
  refine ⟨L, hL, fun i => ?_⟩
  rcases le_or_gt (e / 2) i with h | h
  · exact Or.inr (mulSurj_of_le hs h)
  · exact Or.inl (mulInj_of_mulSurj hI (j := e - 1 - i) (by omega)
      (mulSurj_of_le hs (by omega)))

/-- The weak Lefschetz property of a Gorenstein algebra is surjectivity of one multiplication by a
linear form from degree `⌊e / 2⌋` to the next degree. -/
theorem hasWLP_iff {I : Ideal (Sk k)} {e : ℕ} (hI : IsGorenstein I e) :
    HasWLP I ↔ ∃ L ∈ Pol (Fin 3) k 1, MulSurj I L (e / 2) := by
  refine ⟨fun ⟨L, hL, h⟩ => ⟨L, hL, ?_⟩, fun ⟨L, hL, h⟩ => hasWLP_of_mulSurj hI hL h⟩
  rcases h (e / 2) with h | h
  · rcases Nat.even_or_odd e with ⟨m, hm⟩ | ⟨m, hm⟩
    · rcases Nat.eq_zero_or_pos e with he | he
      · subst he
        intro g hg
        exact ⟨0, zero_mem _, by simpa using pol_le_of_level hI.level (by omega) g hg⟩
      · exact mulSurj_of_le (mulSurj_of_mulInj hI (j := e / 2 - 1) (by omega) hL h) (by omega)
    · exact mulSurj_of_mulInj hI (j := e / 2) (by omega) hL h
  · exact h

/-- Surjectivity of multiplication by `L` from degree `j` says that the forms of degree `j + 1`
lie in `I_(j+1) + L S_j`. -/
theorem mulSurj_iff_le {I : Ideal (Sk k)} {L : Sk k} (hL : L ∈ Pol (Fin 3) k 1) (j : ℕ) :
    MulSurj I L j ↔ Pol (Fin 3) k (j + 1) ≤
      part I (j + 1) ⊔ (Pol (Fin 3) k j).map (LinearMap.mulLeft k L) := by
  constructor
  · intro h g hg
    obtain ⟨f, hf, hgf⟩ := h g hg
    have hLf : L * f ∈ Pol (Fin 3) k (j + 1) := by simpa [add_comm] using mul_mem_pol hL hf
    refine mem_sup.2 ⟨g - L * f, ⟨sub_mem hg hLf, hgf⟩, L * f, ⟨f, hf, rfl⟩, by ring⟩
  · intro h g hg
    obtain ⟨r, hr, _, ⟨f, hf, rfl⟩, hsum⟩ := mem_sup.1 (h hg)
    refine ⟨f, hf, ?_⟩
    rw [← hsum]
    simpa using hr.2

theorem linForm_mem (c : Fin 3 → k) : linForm c ∈ Pol (Fin 3) k 1 :=
  sum_mem fun t _ => smul_mem _ _ (isHomogeneous_X k t)

/-! ## Dimensions -/

theorem finrank_pol3 (j : ℕ) : finrank k (Pol (Fin 3) k j) = Nat.multichoose 3 j := by
  rw [finrank_pol, Fintype.card_fin]

theorem multichoose_three_succ (j : ℕ) :
    Nat.multichoose 3 (j + 1) = Nat.multichoose 3 j + (j + 2) := by
  rw [Nat.multichoose_succ_succ, Nat.multichoose_two]
  ring

theorem multichoose_three_mono {i j : ℕ} (h : i ≤ j) :
    Nat.multichoose 3 i ≤ Nat.multichoose 3 j := by
  induction h with
  | refl => rfl
  | step _ ih => rw [multichoose_three_succ]; omega

theorem hilb_add_part (I : Ideal (Sk k)) (j : ℕ) :
    hilbertFunction I j + finrank k (part I j) = Nat.multichoose 3 j := by
  rw [← finrank_pol3 (k := k)]
  exact hilbertFunction_add I j

theorem hilb_of_part_eq_bot {I : Ideal (Sk k)} {j : ℕ} (h : part I j = ⊥) :
    hilbertFunction I j = Nat.multichoose 3 j := by
  have := hilb_add_part I j
  rw [h, finrank_bot] at this
  omega

/-- If `I_(d-1) = 0` then `I_i = 0` for all `i ≤ d - 1`. -/
theorem part_eq_bot_of_le {I : Ideal (Sk k)} {i j : ℕ} (h : part I j = ⊥) (hij : i ≤ j) :
    part I i = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  have h1 : X 0 ^ (j - i) * f ∈ part I j := by
    refine ⟨?_, I.mul_mem_left _ hf.2⟩
    have := mul_mem_pol (isHomogeneous_X_pow (R := k) (0 : Fin 3) (j - i)) hf.1
    rwa [Nat.sub_add_cancel hij] at this
  rw [h, mem_bot] at h1
  rw [mem_bot]
  exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (X_ne_zero 0))

section Compressed

variable {I : Ideal (Sk k)} {d : ℕ}

/-- In the compressed case the Hilbert function is maximal up to degree `d - 1`. -/
theorem hilb_low (h0 : part I (d - 1) = ⊥) {i : ℕ} (hi : i ≤ d - 1) :
    hilbertFunction I i = Nat.multichoose 3 i :=
  hilb_of_part_eq_bot (part_eq_bot_of_le h0 hi)

/-- In the compressed case the Hilbert function is `dim S_(e-i)` from degree `d` on. -/
theorem hilb_high (hI : IsGorenstein I (2 * d - 1)) (h0 : part I (d - 1) = ⊥) {i : ℕ}
    (hi : d ≤ i) (hie : i ≤ 2 * d - 1) :
    hilbertFunction I i = Nat.multichoose 3 (2 * d - 1 - i) := by
  rw [hilb_symm hI hie]
  exact hilb_low h0 (by omega)

/-- `g_(d-1) = d` in the compressed case. -/
theorem diff_compressed (h0 : part I (d - 1) = ⊥) (hd : 2 ≤ d) : diff I (d - 1) = d := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
  have h1 := hilb_low (i := c + 1) h0 (by omega)
  have h2 := hilb_low (i := c) h0 (by omega)
  rw [show c + 2 - 1 = c + 1 by omega, diff, firstDiff, h1, h2, multichoose_three_succ]
  push_cast
  ring

/-- `dim I_d = d + 1` in the compressed case. -/
theorem finrank_part_d (hI : IsGorenstein I (2 * d - 1)) (h0 : part I (d - 1) = ⊥) (hd : 1 ≤ d) :
    finrank k (part I d) = d + 1 := by
  have h1 := hilb_add_part I d
  rw [hilb_high hI h0 le_rfl (by omega), show 2 * d - 1 - d = d - 1 by omega] at h1
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  rw [show c + 1 - 1 = c by omega, multichoose_three_succ] at h1
  omega

/-- `dim I_(d+1) = 3 d + 3` in the compressed case. -/
theorem finrank_part_d1 (hI : IsGorenstein I (2 * d - 1)) (h0 : part I (d - 1) = ⊥)
    (hd : 2 ≤ d) : finrank k (part I (d + 1)) = 3 * d + 3 := by
  have h1 := hilb_add_part I (d + 1)
  rw [hilb_high hI h0 (by omega) (by omega), show 2 * d - 1 - (d + 1) = d - 2 by omega] at h1
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
  rw [show c + 2 - 2 = c by omega] at h1
  have a1 : Nat.multichoose 3 (c + 3) = Nat.multichoose 3 (c + 2) + (c + 4) :=
    multichoose_three_succ (c + 2)
  have a2 : Nat.multichoose 3 (c + 2) = Nat.multichoose 3 (c + 1) + (c + 3) :=
    multichoose_three_succ (c + 1)
  have a3 := multichoose_three_succ c
  rw [show c + 2 + 1 = c + 3 by omega] at h1 ⊢
  omega

/-- In odd socle degree `2d - 1`, a Gorenstein algebra is compressed exactly when `I_(d-1) = 0`. -/
theorem isCompressed_iff (hd : 1 ≤ d) :
    IsCompressed I (2 * d - 1) ↔ IsGorenstein I (2 * d - 1) ∧ part I (d - 1) = ⊥ := by
  constructor
  · rintro ⟨hI, h⟩
    refine ⟨hI, ?_⟩
    have h1 := h (d - 1) (by omega)
    rw [min_eq_left (by rw [finrank_pol3, finrank_pol3]; exact multichoose_three_mono (by omega)),
      finrank_pol3] at h1
    have h2 := hilb_add_part I (d - 1)
    rw [h1] at h2
    exact finrank_eq_zero.1 (by omega)
  · rintro ⟨hI, h0⟩
    refine ⟨hI, fun i hi => ?_⟩
    rw [finrank_pol3, finrank_pol3]
    rcases le_or_gt i (d - 1) with h | h
    · rw [hilb_low h0 h, min_eq_left (multichoose_three_mono (by omega))]
    · rw [hilb_high hI h0 (by omega) hi, min_eq_right (multichoose_three_mono (by omega))]

/-- The space of linear relations among the forms of `V = I_d`: triples `(w₀, w₁, w₂)` of
elements of `V` with `x₀ w₀ + x₁ w₁ + x₂ w₂ = 0`. -/
noncomputable def relMap (I : Ideal (Sk k)) (d : ℕ) : (Fin 3 → part I d) →ₗ[k] Sk k :=
  ∑ t : Fin 3, LinearMap.mulLeft k (X t) ∘ₗ (part I d).subtype ∘ₗ LinearMap.proj t

/-- The linear relations among the forms of degree `d` of `I`. -/
noncomputable def linRel (I : Ideal (Sk k)) (d : ℕ) : Submodule k (Fin 3 → part I d) :=
  LinearMap.ker (relMap I d)

theorem range_relMap (I : Ideal (Sk k)) (d : ℕ) : LinearMap.range (relMap I d) = lowerPart I d := by
  classical
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [relMap, LinearMap.sum_apply]
    exact sum_mem fun t _ => mem_iSup_of_mem t (Submodule.mem_map_of_mem (v t).2)
  · refine iSup_le fun t => ?_
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨Pi.single t ⟨f, hf⟩, ?_⟩
    rw [relMap, LinearMap.sum_apply, Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)]
    simp

/-- In the compressed case `ν_(d+1)` is the number of independent linear relations among the
forms of `V = I_d`. -/
theorem numGens_eq_linRel (hI : IsGorenstein I (2 * d - 1)) (h0 : part I (d - 1) = ⊥)
    (hd : 2 ≤ d) : numGens I (d + 1) = finrank k (linRel I d) := by
  have h1 := (relMap I d).finrank_range_add_finrank_ker
  rw [range_relMap, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, finrank_part_d hI h0 (by omega), smul_eq_mul] at h1
  rw [numGens, finrank_part_d1 hI h0 hd, linRel]
  omega

end Compressed

/-- The colon ideal `(I : C) = {f | f C ∈ I}` of a Gorenstein ideal `I` of socle degree `e` by a
form `C ∉ I` of degree `a` is Gorenstein of socle degree `e - a` (`SEPARATION.md` §2 and
`MIDDLE-GROWTH.md` §1 and §4). -/
theorem isGorenstein_colon {I : Ideal (Sk k)} {e a : ℕ} (hI : IsGorenstein I e) {C : Sk k}
    (hC : C ∈ Pol (Fin 3) k a) (hCI : C ∉ I) (hae : a ≤ e) :
    IsGorenstein (I.colon {C}) (e - a) := by
  obtain ⟨Φ, hΦ, -, rfl⟩ := hI.exists_form
  have hΨ0 : con C Φ ≠ 0 := fun h =>
    hCI (mem_kerIdeal.2 fun u => by simpa using LinearMap.congr_fun h u)
  have : (kerIdeal Φ).colon {C} = kerIdeal (con C Φ) := by
    ext f
    rw [Submodule.mem_colon_singleton, mem_kerIdeal_con, smul_eq_mul, mul_comm]
  rw [this]
  exact kerIdeal_isGorenstein (con_mem hΦ hC (Nat.add_sub_cancel' hae)) hΨ0

/-- A compressed Gorenstein algebra of socle degree `2d - 1 ≥ 3` has codimension three. -/
theorem hilb_one_compressed {I : Ideal (Sk k)} {d : ℕ} (h0 : part I (d - 1) = ⊥) (hd : 2 ≤ d) :
    hilbertFunction I 1 = 3 := by
  rw [hilb_low h0 (by omega), Nat.multichoose_one_right]

/-! ## The equations in the first degree -/

section FirstDegree

variable {I : Ideal (Sk k)} {d : ℕ}

/-- **`SEPARATION.md`, inequality (4).** For a compressed Gorenstein algebra of socle degree
`2d - 1` with `I_(d-1) = 0` and a form `C` of degree `a` with `1 ≤ a ≤ d`,
`dim (V ∩ C S_(d-a)) ≤ d - a + 1`, where `V = I_d`. -/
theorem finrank_inf_mul_le (hI : IsGorenstein I (2 * d - 1)) (h0 : part I (d - 1) = ⊥)
    (hd : 2 ≤ d) {a : ℕ} (ha : 1 ≤ a) (had : a ≤ d) {C : Sk k} (hC : C ∈ Pol (Fin 3) k a) :
    finrank k ↥(part I d ⊓ (Pol (Fin 3) k (d - a)).map (LinearMap.mulLeft k C)) ≤ d - a + 1 := by
  by_cases hC0 : C = 0
  · have : (Pol (Fin 3) k (d - a)).map (LinearMap.mulLeft k C) = ⊥ := by
      subst hC0
      refine eq_bot_iff.2 ?_
      rintro _ ⟨f, -, rfl⟩
      simp
    rw [this, inf_bot_eq, finrank_bot]
    omega
  rcases eq_or_lt_of_le had with rfl | hlt
  · calc finrank k ↥(part I a ⊓ (Pol (Fin 3) k (a - a)).map (LinearMap.mulLeft k C))
        ≤ finrank k ↥((Pol (Fin 3) k (a - a)).map (LinearMap.mulLeft k C)) :=
          Submodule.finrank_mono inf_le_right
      _ ≤ finrank k ↥(Pol (Fin 3) k (a - a)) := Submodule.finrank_map_le _ _
      _ = a - a + 1 := by rw [finrank_pol3, Nat.sub_self, Nat.multichoose_zero_right]
  have hCI : C ∉ I := by
    intro h
    have hm : C ∈ part I a := ⟨hC, h⟩
    rw [part_eq_bot_of_le h0 (by omega : a ≤ d - 1), mem_bot] at hm
    exact hC0 hm
  obtain ⟨Φ, hΦ, -, rfl⟩ := hI.exists_form
  have hΨ : con C Φ ∈ Form (Fin 3) k (2 * d - 1 - a) := con_mem hΦ hC (by omega)
  have hΨ0 : con C Φ ≠ 0 := fun h =>
    hCI (mem_kerIdeal.2 fun u => by simpa using LinearMap.congr_fun h u)
  have hJ := kerIdeal_isGorenstein hΨ hΨ0
  have hW : part (kerIdeal Φ) d ⊓ (Pol (Fin 3) k (d - a)).map (LinearMap.mulLeft k C) =
      (part (kerIdeal (con C Φ)) (d - a)).map (LinearMap.mulLeft k C) := by
    ext w
    constructor
    · rintro ⟨⟨-, hwI⟩, f, hf, rfl⟩
      exact ⟨f, ⟨hf, mem_kerIdeal_con.2 hwI⟩, rfl⟩
    · rintro ⟨f, ⟨hf, hfJ⟩, rfl⟩
      refine ⟨⟨?_, mem_kerIdeal_con.1 hfJ⟩, f, hf, rfl⟩
      have := mul_mem_pol hC hf
      rwa [Nat.add_sub_cancel' had] at this
  have hinj : Function.Injective (LinearMap.mulLeft k C) := fun x y h => mul_left_cancel₀ hC0 h
  rw [hW, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq]
  have hJ0 : part (kerIdeal (con C Φ)) (d - a - 1) = ⊥ := by
    refine eq_bot_iff.2 fun f hf => ?_
    have hm : C * f ∈ part (kerIdeal Φ) (d - 1) := by
      refine ⟨?_, mem_kerIdeal_con.1 hf.2⟩
      have := mul_mem_pol hC hf.1
      rwa [show a + (d - a - 1) = d - 1 by omega] at this
    rw [h0, mem_bot] at hm
    rw [mem_bot]
    exact (mul_eq_zero.1 hm).resolve_left hC0
  have h1 := hilb_of_part_eq_bot hJ0
  have h2 := ZanelloLevelFirstHalf.hilbertFunction_le hJ.level (i := d - a - 1) (j := d - a)
    (by omega) (by omega)
  have h3 := hilb_add_part (kerIdeal (con C Φ)) (d - a)
  have h4 := multichoose_three_succ (d - a - 1)
  rw [show d - a - 1 + 1 = d - a by omega] at h4
  have h5 : finrank k ↥(part (kerIdeal (con C Φ)) (d - a)) ≤ d - a + 1 := by omega
  exact h5

/-- **The forms of `V = I_d` have no common factor** (the algebraic content of "`V` has only
finitely many base points" in `SEPARATION.md` §2): no form of positive degree `a ≤ d` divides all
of them. -/
theorem not_le_mul (hI : IsGorenstein I (2 * d - 1)) (h0 : part I (d - 1) = ⊥) (hd : 2 ≤ d)
    {a : ℕ} (ha : 1 ≤ a) (had : a ≤ d) {C : Sk k} (hC : C ∈ Pol (Fin 3) k a) :
    ¬ part I d ≤ (Pol (Fin 3) k (d - a)).map (LinearMap.mulLeft k C) := by
  intro h
  have := finrank_inf_mul_le hI h0 hd ha had hC
  rw [inf_eq_left.2 h, finrank_part_d hI h0 (by omega)] at this
  omega

/-- **The weak Lefschetz property for the compressed algebras**, in terms of the line
`B = {L = 0}`: it holds exactly when, for some linear form `L`, the restrictions of the forms of
`V = I_d` to `B` span all forms of degree `d` on `B`, that is `S_d = I_d + L S_(d-1)`. -/
theorem hasWLP_iff_line (hI : IsGorenstein I (2 * d - 1)) (hd : 1 ≤ d) :
    HasWLP I ↔ ∃ L ∈ Pol (Fin 3) k 1, Pol (Fin 3) k d ≤
      part I d ⊔ (Pol (Fin 3) k (d - 1)).map (LinearMap.mulLeft k L) := by
  rw [hasWLP_iff hI, show (2 * d - 1) / 2 = d - 1 by omega]
  refine exists_congr fun L => and_congr_right fun hL => ?_
  rw [mulSurj_iff_le hL, Nat.sub_add_cancel hd]

/-- **`SEPARATION.md` §4, Corollary**, from the separation theorem. For a general linear form `L`
and every `u` of degree `d - 1` with `u ∉ I` and `L u ∈ I` (a nonzero kernel element, giving the
functional `G(g) = (u g)_(2d-1)` on the forms of degree `d` on `B = {L = 0}`) and every quadric
`q` not vanishing on `B`, the functional `G` does not vanish on `q S_(d-2)`. -/
theorem separation_corollary (hS : Separation k) (hd : 2 ≤ d) (hI : IsGorenstein I (2 * d - 1))
    (h0 : part I (d - 1) = ⊥) :
    ∃ P : MvPolynomial (Fin 3) k, P ≠ 0 ∧ ∀ c : Fin 3 → k, eval c P ≠ 0 →
      ∀ u ∈ Pol (Fin 3) k (d - 1), u ∉ I → linForm c * u ∈ I →
        ∀ q ∈ Pol (Fin 3) k 2, q ∉ Ideal.span {linForm c} →
          ∃ w ∈ Pol (Fin 3) k (d - 2), u * (q * w) ∉ I := by
  obtain ⟨P, hP, hPc⟩ := hS d hd I hI h0
  refine ⟨P, hP, fun c hc u hu huI hLu q hq hqB => ?_⟩
  by_contra hw
  push Not at hw
  refine huI (mem_of_mul_mem hI (by omega) hu fun g hg => ?_)
  rw [show 2 * d - 1 - (d - 1) = d by omega] at hg
  obtain ⟨y, hy, z, ⟨f, -, rfl⟩, rfl⟩ := mem_sup.1 (hPc c hc q hq hqB hg)
  obtain ⟨r, hr, _, ⟨w, hw', rfl⟩, rfl⟩ := mem_sup.1 hy
  simp only [LinearMap.mulLeft_apply]
  rw [show u * (r + q * w + linForm c * f) = u * r + u * (q * w) + linForm c * u * f by ring]
  exact I.add_mem (I.add_mem (I.mul_mem_left _ hr.2) (hw w hw')) (I.mul_mem_right _ hLu)

end FirstDegree

/-! ## The growth criteria and their consequences -/

/-- Macaulay's growth is the identity on values `a ≤ l`. -/
theorem growth_self : ∀ l a : ℕ, a ≤ l → GorensteinHilbertMinima.growth l a = a
  | 0, 0, _ => rfl
  | l + 1, 0, _ => GorensteinHilbertMinima.growth_zero _
  | l + 1, a + 1, h => by
    have := GorensteinHilbertMinima.growth_step (l := l) (v := 1) (a := a)
      (by rw [Nat.multichoose_two]; omega)
    rw [Nat.multichoose_one, Nat.multichoose_one] at this
    rw [add_comm a 1, this, growth_self l a (by omega)]

theorem diff_zero {I : Ideal (Sk k)} {e : ℕ} (hI : IsLevelAlgebra I e) : diff I 0 = 1 := by
  simp [diff, firstDiff, ZanelloLevelFirstHalf.hilbertFunction_zero hI]

theorem hilb_succ (I : Ideal (Sk k)) (i : ℕ) :
    (hilbertFunction I (i + 1) : ℤ) = hilbertFunction I i + diff I (i + 1) := by
  simp [diff, firstDiff]

/-- **Binary growth** (`MIDDLE-GROWTH.md` §4, last paragraph). In a level algebra in three
variables, if `g_j ≥ b` with `j ≤ ⌊(e + 1) / 2⌋`, then `g_i ≥ min (i + 1, b)` for all `i ≤ j`. This
uses that `g_0, …, g_j` is an O-sequence, proved in `ZanelloLevelFirstHalf`. -/
theorem diff_ge_min {I : Ideal (Sk k)} {e : ℕ} (hI : IsLevelAlgebra I e) {j : ℕ}
    (hj : j ≤ (e + 1) / 2) {b : ℤ} (hb : b ≤ diff I j) {i : ℕ} (hij : i ≤ j) :
    min ((i : ℤ) + 1) b ≤ diff I i := by
  have hO := ZanelloLevelFirstHalf.isOSequence_firstDiff hI
  by_contra hlt
  push Not at hlt
  have m1 := min_le_left ((i : ℤ) + 1) b
  have m2 := min_le_right ((i : ℤ) + 1) b
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [diff_zero hI] at hlt
      push_cast at m1
      omega
    · exact h
  have key : ∀ t, i ≤ t → t ≤ j → diff I t ≤ diff I i := by
    intro t hit
    induction t, hit using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t hit ih =>
      intro htj
      have ih := ih (by omega)
      obtain ⟨hnn, hg⟩ := hO.growth_le (l := t) (by omega) (by omega)
      have h1 : (firstDiff (hilbertFunction I) t).toNat ≤ t := by
        have : diff I t ≤ t := by omega
        unfold diff at this
        omega
      rw [growth_self t _ h1, Int.toNat_of_nonneg hnn] at hg
      unfold diff at ih ⊢
      omega
  have := key j hij le_rfl
  omega

/-- `minSum b i = ∑_(t ≤ i) min (t + 1, b)`. -/
def minSum (b : ℤ) : ℕ → ℤ
  | 0 => 1
  | i + 1 => minSum b i + min ((i : ℤ) + 2) b

theorem hilb_ge_minSum {I : Ideal (Sk k)} {e : ℕ} (hI : IsLevelAlgebra I e) {j : ℕ}
    (hj : j ≤ (e + 1) / 2) {b : ℤ} (hb : b ≤ diff I j) :
    ∀ i, i ≤ j → minSum b i ≤ hilbertFunction I i
  | 0, _ => by
    simp [minSum, ZanelloLevelFirstHalf.hilbertFunction_zero hI]
  | i + 1, h => by
    have ih := hilb_ge_minSum hI hj hb i (by omega)
    have := diff_ge_min hI hj hb h
    rw [hilb_succ, minSum]
    push_cast at this
    rw [show (i : ℤ) + 1 + 1 = i + 2 by ring] at this
    omega

theorem minSum_four : ∀ i : ℕ, 4 * (i : ℤ) - 2 ≤ minSum 4 i
  | 0 => by norm_num [minSum]
  | 1 => by norm_num [minSum]
  | 2 => by norm_num [minSum]
  | i + 3 => by
    have := minSum_four (i + 2)
    rw [minSum, min_eq_right (by push_cast; omega)]
    push_cast at this ⊢
    omega

theorem minSum_five : ∀ i : ℕ, 5 * (i : ℤ) - 5 ≤ minSum 5 i
  | 0 => by norm_num [minSum]
  | 1 => by norm_num [minSum]
  | 2 => by norm_num [minSum]
  | 3 => by norm_num [minSum]
  | i + 4 => by
    have := minSum_five (i + 3)
    rw [minSum, min_eq_right (by push_cast; omega)]
    push_cast at this ⊢
    omega

/-- Let `I = kerIdeal Φ` for a form `Φ` of degree `e` and let `C` be a form of degree `a ≤ e`. The
ideal `kerIdeal (con C Φ)` is the colon ideal `(I : C)`, and the Hilbert function of its quotient
does not decrease from degree `j` to degree `j + 1` when `2 j + 1 ≤ e - a` (the quotient is zero if
`C ∈ I` and Gorenstein of socle degree `e - a` otherwise). -/
theorem hilb_colon_le {Φ : Fun (Fin 3) k} {e a j : ℕ} (hΦ : Φ ∈ Form (Fin 3) k e) {C : Sk k}
    (hC : C ∈ Pol (Fin 3) k a) (hae : a ≤ e) (hj : 2 * j + 1 ≤ e - a) :
    hilbertFunction (kerIdeal (con C Φ)) j ≤ hilbertFunction (kerIdeal (con C Φ)) (j + 1) := by
  have hΨ : con C Φ ∈ Form (Fin 3) k (e - a) := con_mem hΦ hC (by omega)
  by_cases hΨ0 : con C Φ = 0
  · have htop : ∀ i, part (kerIdeal (con C Φ)) i = Pol (Fin 3) k i := fun i => by
      refine inf_eq_left.2 fun f _ => ?_
      change f ∈ kerIdeal (con C Φ)
      rw [mem_kerIdeal, hΨ0]
      exact fun _ => rfl
    have h1 := hilb_add_part (kerIdeal (con C Φ)) j
    rw [htop, finrank_pol3] at h1
    omega
  · exact ZanelloLevelFirstHalf.hilbertFunction_le (kerIdeal_isGorenstein hΨ hΨ0).level
      (by omega) (by omega)

/-- **`MIDDLE-GROWTH.md` §1: the forms of degree `D = ⌊e / 2⌋ + 1` of `I` have no common factor.**
For a Gorenstein algebra in three variables of socle degree `e ≥ 2`, no form `C` of positive
degree `a` divides all elements of `I_D`. -/
theorem middle_no_common_factor {I : Ideal (Sk k)} {e : ℕ} (hI : IsGorenstein I e) (he : 2 ≤ e)
    {a : ℕ} (ha : 1 ≤ a) {C : Sk k} (hC : C ∈ Pol (Fin 3) k a) :
    ¬ part I (e / 2 + 1) ≤ (Pol (Fin 3) k (e / 2 + 1 - a)).map (LinearMap.mulLeft k C) := by
  intro hdiv
  have hsym := hilb_symm hI (i := e / 2 + 1) (by omega)
  have hun := ZanelloLevelFirstHalf.hilbertFunction_le hI.level (i := e - (e / 2 + 1))
    (j := e / 2) (by omega) (by omega)
  have p1 := hilb_add_part I (e / 2 + 1)
  have p2 := hilb_add_part I (e / 2)
  have m1 := multichoose_three_succ (e / 2)
  have hbig : finrank k (part I (e / 2)) + (e / 2 + 2) ≤ finrank k (part I (e / 2 + 1)) := by
    omega
  by_cases hC0 : C = 0
  · have : part I (e / 2 + 1) = ⊥ := eq_bot_iff.2 fun f hf => by
      obtain ⟨g, -, rfl⟩ := hdiv hf
      simp [hC0]
    rw [this, finrank_bot] at hbig
    omega
  obtain ⟨Φ, hΦ, -, rfl⟩ := hI.exists_form
  -- `I_D ⊆ C (I : C)_(D-a)`
  have hA : part (kerIdeal Φ) (e / 2 + 1) ≤
      (part (kerIdeal (con C Φ)) (e / 2 + 1 - a)).map (LinearMap.mulLeft k C) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := hdiv hf
    exact ⟨g, ⟨hg, mem_kerIdeal_con.2 hf.2⟩, rfl⟩
  have hA' := (Submodule.finrank_mono hA).trans (Submodule.finrank_map_le _ _)
  rcases le_or_gt a (e / 2) with hae | hae
  · -- `C (I : C)_(D-1-a) ⊆ I_(D-1)`
    have hB : (part (kerIdeal (con C Φ)) (e / 2 - a)).map (LinearMap.mulLeft k C) ≤
        part (kerIdeal Φ) (e / 2) := by
      rintro _ ⟨g, hg, rfl⟩
      refine ⟨?_, mem_kerIdeal_con.1 hg.2⟩
      have := mul_mem_pol hC hg.1
      rwa [Nat.add_sub_cancel' hae] at this
    have hinj : Function.Injective (LinearMap.mulLeft k C) := fun x y h =>
      mul_left_cancel₀ hC0 h
    have hB' := Submodule.finrank_mono hB
    rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at hB'
    have h1 := hilb_colon_le hΦ hC (j := e / 2 - a) (by omega) (by omega)
    have q1 := hilb_add_part (kerIdeal (con C Φ)) (e / 2 - a)
    have q2 := hilb_add_part (kerIdeal (con C Φ)) (e / 2 - a + 1)
    have m2 := multichoose_three_succ (e / 2 - a)
    rw [show e / 2 - a + 1 = e / 2 + 1 - a by omega] at h1 q2 m2
    have h5 : finrank k ↥(part (kerIdeal Φ) (e / 2 + 1)) ≤
        finrank k ↥(part (kerIdeal (con C Φ)) (e / 2 + 1 - a)) := hA'
    have h6 : finrank k ↥(part (kerIdeal (con C Φ)) (e / 2 - a)) ≤
        finrank k ↥(part (kerIdeal Φ) (e / 2)) := hB'
    omega
  · have h0 : finrank k ↥(part (kerIdeal (con C Φ)) (e / 2 + 1 - a)) ≤ 1 := by
      rw [show e / 2 + 1 - a = 0 by omega]
      calc _ ≤ finrank k ↥(Pol (Fin 3) k 0) := Submodule.finrank_mono inf_le_left
        _ = 1 := by rw [finrank_pol3, Nat.multichoose_zero_right]
    have h5 : finrank k ↥(part (kerIdeal Φ) (e / 2 + 1)) ≤
        finrank k ↥(part (kerIdeal (con C Φ)) (e / 2 + 1 - a)) := hA'
    omega

/-- **`MIDDLE-GROWTH.md`, bound (1)**, from the growth criteria: a Gorenstein algebra in three
variables of socle degree `e ≥ 2` without the weak Lefschetz property has Sperner number
`h_m ≥ 4m - 2` if `e = 2m + 1` and `h_m ≥ 5m - 8` if `e = 2m`. -/
theorem sperner_bound (hG : GrowthCriteria k) {I : Ideal (Sk k)} {e : ℕ}
    (hI : IsGorenstein I e) (he : 2 ≤ e) (hf : ¬ HasWLP I) :
    (e % 2 = 1 → 4 * ((e / 2 : ℕ) : ℤ) - 2 ≤ hilbertFunction I (e / 2)) ∧
      (e % 2 = 0 → 5 * ((e / 2 : ℕ) : ℤ) - 8 ≤ hilbertFunction I (e / 2)) := by
  refine ⟨fun hodd => ?_, fun heven => ?_⟩
  · have hI' : IsGorenstein I (2 * (e / 2) + 1) := by rwa [show 2 * (e / 2) + 1 = e by omega]
    have h4 : 4 ≤ diff I (e / 2) := by
      by_contra h
      exact hf (hG.odd_small I (e / 2) hI' (by omega) (by omega))
    have := hilb_ge_minSum hI.level (j := e / 2) (by omega) h4 (e / 2) le_rfl
    have := minSum_four (e / 2)
    omega
  · have hI' : IsGorenstein I (2 * (e / 2)) := by rwa [show 2 * (e / 2) = e by omega]
    have h2 : 2 ≤ diff I (e / 2) := by
      by_contra h
      exact hf (hG.even_center I (e / 2) hI' (by omega) (by omega))
    have h5 : 5 ≤ diff I (e / 2 - 1) := by
      by_contra h
      exact hf (hG.even_previous I (e / 2) hI' (by omega) (by omega))
    have h1 := hilb_ge_minSum hI.level (j := e / 2 - 1) (by omega) h5 (e / 2 - 1) le_rfl
    have h3 := minSum_five (e / 2 - 1)
    have h6 := hilb_succ I (e / 2 - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ e / 2)] at h6
    have h7 : ((e / 2 - 1 : ℕ) : ℤ) = ((e / 2 : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      rfl
    rw [h7] at h3
    omega

/-- **The criterion for compressed algebras** (`README.md`; the earlier `GENERATOR-COUNTS`
theorem), from the growth criteria: a compressed Gorenstein algebra of socle degree `2d - 1`
whose degree-`d` equations have at least `d - 2` independent linear relations has the weak
Lefschetz property. Here `g_(d-1) = d` and `ν_(d+1)` is the number of linear relations. -/
theorem hasWLP_of_linRel (hG : GrowthCriteria k) {I : Ideal (Sk k)} {d : ℕ} (hd : 2 ≤ d)
    (hI : IsGorenstein I (2 * d - 1)) (h0 : part I (d - 1) = ⊥)
    (hs : d - 2 ≤ finrank k (linRel I d)) : HasWLP I := by
  have hI' : IsGorenstein I (2 * (d - 1) + 1) := by rwa [show 2 * (d - 1) + 1 = 2 * d - 1 by omega]
  refine hG.odd_relations I (d - 1) hI' (by omega) ?_
  rw [diff_compressed h0 hd, show d - 1 + 2 = d + 1 by omega, numGens_eq_linRel hI h0 hd]
  omega

/-- With the reduction of Boij, Migliore, Miró-Roig, Nagel and Zanello, a positive answer for
compressed algebras of odd socle degree answers Question 3.8. -/
theorem question38_of_compressed (hR : CompressedReduction k)
    (h : ∀ (I : Ideal (Sk k)) (e : ℕ), IsCompressed I e → e % 2 = 1 → HasWLP I) :
    Question38 k :=
  fun I e hI _ => hR h I e hI

end TernaryWeakLefschetz

/-! ## Review additions: the hypotheses fail in characteristic two -/

namespace TernaryWeakLefschetz

section CharTwo

variable {k : Type*} [Field k] [CharP k 2]

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form hilbertFunction)
open GorensteinFourSI (IsGorenstein kerIdeal mem_kerIdeal mem_kerIdeal_of_pol kerIdeal_isGorenstein)

/-- The monomial `x₀ x₁ x₂`. -/
noncomputable abbrev mxyz : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

/-- The functional "coefficient of `x₀ x₁ x₂`" (the Macaulay dual generator of
`(x₀², x₁², x₂²)`). -/
noncomputable def phiXYZ : Fun (Fin 3) k := MvPolynomial.lcoeff k mxyz

omit [CharP k 2] in
theorem phiXYZ_apply (g : Sk k) : phiXYZ g = g.coeff mxyz := rfl

omit [CharP k 2] in
theorem phiXYZ_mem : phiXYZ ∈ Form (Fin 3) k 3 := by
  intro i hi g hg
  rw [phiXYZ_apply]
  refine hg.coeff_eq_zero ?_
  intro h
  apply hi
  rw [← h, mxyz, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single,
    Finsupp.degree_single]

omit [CharP k 2] in
theorem coeff_X0X1X2 : ((X 0 * (X 1 * X 2) : Sk k)).coeff mxyz = 1 := by
  rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, coeff_monomial]
  simp [mxyz, add_assoc]

omit [CharP k 2] in
theorem phiXYZ_ne_zero : (phiXYZ : Fun (Fin 3) k) ≠ 0 := by
  intro h
  have := LinearMap.congr_fun h (X 0 * (X 1 * X 2) : Sk k)
  rw [phiXYZ_apply, coeff_X0X1X2] at this
  simp at this

omit [CharP k 2] in
theorem exists_linForm3 {L : Sk k} (hL : L ∈ Pol (Fin 3) k 1) :
    ∃ c, linForm c = L := by
  rw [ZanelloLevelInterval.Pol, homogeneousSubmodule_one_eq_span_X] at hL
  exact (Submodule.mem_span_range_iff_exists_fun k).1 hL

theorem two_eq_zero' : (2 : Sk k) = 0 := by
  have h : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  rw [← map_ofNat (C : k →+* Sk k) 2, h, C_0]

theorem sq_linForm (c : Fin 3 → k) :
    linForm c * linForm c = C (c 0 * c 0) * X 0 ^ 2 + C (c 1 * c 1) * X 1 ^ 2 +
      C (c 2 * c 2) * X 2 ^ 2 := by
  simp only [linForm, Fin.sum_univ_three, smul_eq_C_mul, C_mul]
  linear_combination (C (c 0) * C (c 1) * X 0 * X 1 + C (c 0) * C (c 2) * X 0 * X 2 +
    C (c 1) * C (c 2) * X 1 * X 2) * (two_eq_zero' (k := k))

omit [CharP k 2] in
theorem coeff_sq_mul (i j : Fin 3) : ((X i ^ 2 * X j : Sk k)).coeff mxyz = 0 := by
  rw [X_pow_eq_monomial, X, monomial_mul_monomial, coeff_monomial]
  split_ifs with h
  · have := DFunLike.congr_fun h i
    fin_cases i <;> fin_cases j <;> simp at this
  · rfl

omit [CharP k 2] in
theorem coeff_term (a b : k) (i j : Fin 3) :
    phiXYZ ((C a * X i ^ 2) * (C b * X j) : Sk k) = 0 := by
  rw [phiXYZ_apply, show ((C a * X i ^ 2) * (C b * X j) : Sk k) = C (a * b) * (X i ^ 2 * X j) by
    rw [C_mul]; ring, coeff_C_mul, coeff_sq_mul, mul_zero]

theorem linForm_sq_mem (c : Fin 3 → k) :
    linForm c * linForm c ∈ kerIdeal (phiXYZ : Fun (Fin 3) k) := by
  refine mem_kerIdeal_of_pol phiXYZ_mem (show 2 + 1 = 3 by rfl)
    (by simpa using ZanelloLevelFirstHalf.mul_mem_pol (linForm_mem c) (linForm_mem c))
    fun u hu => ?_
  obtain ⟨d, rfl⟩ := exists_linForm3 hu
  rw [sq_linForm]
  simp only [linForm, Fin.sum_univ_three, smul_eq_C_mul, add_mul, mul_add, map_add, coeff_term,
    add_zero]

omit [CharP k 2] in
theorem coeff_XXX (i j l : Fin 3) : ((X i * (X j * X l) : Sk k)).coeff mxyz =
    if Finsupp.single i 1 + (Finsupp.single j 1 + Finsupp.single l 1) = mxyz then 1 else 0 := by
  rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, coeff_monomial]
  norm_num

omit [CharP k 2] in
theorem coeff_lin_mul (c : Fin 3 → k) (j l : Fin 3) :
    phiXYZ (linForm c * (X j * X l) : Sk k) =
      c 0 * (X 0 * (X j * X l) : Sk k).coeff mxyz + c 1 * (X 1 * (X j * X l) : Sk k).coeff mxyz +
        c 2 * (X 2 * (X j * X l) : Sk k).coeff mxyz := by
  simp only [linForm, Fin.sum_univ_three, add_mul, map_add, smul_mul_assoc, map_smul,
    phiXYZ_apply, smul_eq_mul]

omit [CharP k 2] in
theorem eq_zero_of_linForm_mem {c : Fin 3 → k} (h : linForm c ∈ kerIdeal (phiXYZ : Fun (Fin 3) k)) :
    c = 0 := by
  have h0 := mem_kerIdeal.1 h (X 1 * X 2)
  have h1 := mem_kerIdeal.1 h (X 0 * X 2)
  have h2 := mem_kerIdeal.1 h (X 0 * X 1)
  rw [coeff_lin_mul] at h0 h1 h2
  simp only [coeff_XXX, Finsupp.ext_iff, Fin.forall_fin_succ, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply, mxyz] at h0 h1 h2
  norm_num at h0 h1 h2
  ext t
  fin_cases t <;> simp_all

/-- **Review check.** Over a field of characteristic two the ideal `(x₀², x₁², x₂²)`, given as `kerIdeal phiXYZ`, is
Gorenstein of socle degree three and fails the weak Lefschetz property. -/
theorem not_hasWLP_xyz : ¬ HasWLP (kerIdeal (phiXYZ : Fun (Fin 3) k)) := by
  have hI : IsGorenstein (kerIdeal (phiXYZ : Fun (Fin 3) k)) 3 := kerIdeal_isGorenstein phiXYZ_mem phiXYZ_ne_zero
  rintro ⟨L, hL, h⟩
  have hinj : MulInj (kerIdeal phiXYZ) L 1 := by
    rcases h 1 with h | h
    · exact h
    · exact mulInj_of_mulSurj hI (by rfl) h
  obtain ⟨c, rfl⟩ := exists_linForm3 hL
  have hc := eq_zero_of_linForm_mem (hinj _ (linForm_mem c) (linForm_sq_mem c))
  subst hc
  have hx := hinj (X 0) (isHomogeneous_X _ 0) (by simp [linForm])
  have := mem_kerIdeal.1 hx (X 1 * X 2)
  rw [phiXYZ_apply, coeff_X0X1X2] at this
  exact one_ne_zero this

/-- **Review check.** The hypothesis `GrowthCriteria` is false over every field of characteristic two (for example `ZMod 2`), so every theorem
that assumes it (`sperner_bound`, `hasWLP_of_linRel`) is vacuous in characteristic two. -/
theorem not_growthCriteria_charTwo : ¬ GrowthCriteria k := by
  intro hG
  have hI : IsGorenstein (kerIdeal (phiXYZ : Fun (Fin 3) k)) (2 * 1 + 1) :=
    kerIdeal_isGorenstein phiXYZ_mem phiXYZ_ne_zero
  refine not_hasWLP_xyz (hG.odd_small _ 1 hI le_rfl ?_)
  have h1 := hilb_add_part (kerIdeal (phiXYZ : Fun (Fin 3) k)) 1
  rw [Nat.multichoose_one_right] at h1
  rw [show diff (kerIdeal (phiXYZ : Fun (Fin 3) k)) 1 =
    (hilbertFunction (kerIdeal (phiXYZ : Fun (Fin 3) k)) 1 : ℤ) -
      hilbertFunction (kerIdeal (phiXYZ : Fun (Fin 3) k)) 0 from rfl]
  omega

end CharTwo

end TernaryWeakLefschetz

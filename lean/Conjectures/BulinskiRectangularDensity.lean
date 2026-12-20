import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Order.UpperLower.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Strict growth for lower rectangular density

Formalization of Theorems 1 and 2 of `results/bulinski-rectangular-density/PROOF.md`,
in both the finite version (minima inside a fixed box) and the infinite version
(`liminf` over anchored rectangles):

* `finite_growth`, `infinite_growth`: Theorem 1 (strict growth of `d_R(A + rB)`);
* `finite_comparison`, `infinite_comparison`: the inequality `α ≤ H(s)` of Theorem 2.

Bulinski's truncated Plünnecke inequality (his Theorem 2.1, quoted from Ruzsa) is
*not* proved here: it enters as the explicit hypothesis `TruncatedPlunnecke`, stated
for finite subsets of the abelian group `ℤ × ℤ`. The sharpness half of Theorem 2 and the
variant of Theorem 1 without `0 ∈ B` are not formalized.
-/

open scoped Pointwise
open Finset

namespace BulinskiRectangularDensity

noncomputable section

/-! ## Truncated sumsets in a commutative monoid -/

section Generic

variable {G : Type*} [AddCommMonoid G] [DecidableEq G]

/-- The `j`-fold sumset `jF = F + ⋯ + F`, with `0F = {0}`. -/
def fsum (F : Finset G) : ℕ → Finset G
  | 0 => {0}
  | j + 1 => fsum F j + F

/-- The truncated sumset `(X + jF) \ (E + (j-1)F)`. -/
def trunc (F E X : Finset G) (j : ℕ) : Finset G :=
  (X + fsum F j) \ (E + fsum F (j - 1))

/-- The ratio `|(X + jF) \ (E + (j-1)F)| / |X|`. -/
def ratio (F E : Finset G) (j : ℕ) (X : Finset G) : ℝ :=
  ((trunc F E X j).card : ℝ) / X.card

/-- Bulinski's `D_n(A, B, C) = min_{∅ ≠ A' ⊆ A} |(A' + nB) \ (C + (n-1)B)| / |A'|`. -/
def plunD (A B C : Finset G) (n : ℕ) (hA : A.Nonempty) : ℝ :=
  (A.powerset.filter (·.Nonempty)).inf' ⟨A, by simp [hA]⟩ (ratio B C n)

/-- The value of a cut `X ⊆ P`: `|N_k(X)| + u |P \ X|`. -/
def cutval (F E : Finset G) (k : ℕ) (u : ℝ) (P X : Finset G) : ℝ :=
  ((trunc F E X k).card : ℝ) + u * ((P \ X).card : ℝ)

/-- The minimum cut `m(u) = min_{X ⊆ P} (|N_k(X)| + u |P \ X|)`. -/
def mcut (F E : Finset G) (k : ℕ) (u : ℝ) (P : Finset G) : ℝ :=
  P.powerset.inf' ⟨∅, empty_mem_powerset P⟩ (cutval F E k u P)

lemma fsum_succ_eq (F : Finset G) (j : ℕ) : fsum F (j + 1) = fsum F j + F := rfl

lemma trunc_empty (F E : Finset G) (j : ℕ) : trunc F E ∅ j = ∅ := by
  simp [trunc]

lemma trunc_union (F E Y Z : Finset G) (j : ℕ) :
    trunc F E (Y ∪ Z) j = trunc F E Y j ∪ trunc F E Z j := by
  simp only [trunc, union_add, union_sdiff_distrib]

lemma trunc_mono (F E : Finset G) {Y Z : Finset G} (h : Y ⊆ Z) (j : ℕ) :
    trunc F E Y j ⊆ trunc F E Z j :=
  sdiff_subset_sdiff (add_subset_add_right h) le_rfl

lemma trunc_subset_add (F E X : Finset G) (j : ℕ) : trunc F E X j ⊆ X + fsum F j :=
  sdiff_subset

lemma add_F_fsum (F X : Finset G) {j : ℕ} (hj : 1 ≤ j) :
    X + F + fsum F (j - 1) = X + fsum F j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel, fsum_succ_eq]
  rw [add_assoc, add_comm F]

/-- Excluding the one-step image of `X₁` removes exactly `X₁ + jF` at layer `j`. -/
lemma trunc_res (F E X₁ Z : Finset G) {j : ℕ} (hj : 1 ≤ j) :
    trunc F (E ∪ (X₁ + F)) Z j = trunc F E Z j \ (X₁ + fsum F j) := by
  simp only [trunc, union_add, add_F_fsum F X₁ hj]
  ext z
  simp only [mem_sdiff, mem_union]
  tauto

lemma trunc_split (F E X₁ Z : Finset G) {j : ℕ} (hj : 1 ≤ j) :
    trunc F E (X₁ ∪ Z) j = trunc F E X₁ j ∪ trunc F (E ∪ (X₁ + F)) Z j ∧
      Disjoint (trunc F E X₁ j) (trunc F (E ∪ (X₁ + F)) Z j) := by
  rw [trunc_res F E X₁ Z hj, trunc_union]
  constructor
  · ext z
    have h1 := @trunc_subset_add _ _ _ F E X₁ j
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hz : z ∈ X₁ + fsum F j
        · left
          simp only [trunc, mem_sdiff] at h ⊢
          exact ⟨hz, h.2⟩
        · exact Or.inr ⟨h, hz⟩
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.1
  · rw [Finset.disjoint_left]
    intro z hz hz'
    exact (mem_sdiff.1 hz').2 (trunc_subset_add F E X₁ j hz)

lemma ratio_nonneg (F E : Finset G) (j : ℕ) (X : Finset G) : 0 ≤ ratio F E j X := by
  unfold ratio; positivity

lemma plunD_nonneg (A B C : Finset G) (n : ℕ) (hA : A.Nonempty) : 0 ≤ plunD A B C n hA :=
  le_inf' _ _ (fun _ _ => ratio_nonneg _ _ _ _)

lemma plunD_le_ratio (A B C : Finset G) (n : ℕ) (hA : A.Nonempty) {X : Finset G}
    (hX : X ⊆ A) (hXne : X.Nonempty) : plunD A B C n hA ≤ ratio B C n X :=
  inf'_le _ (by simp [hX, hXne])

lemma mcut_le (F E : Finset G) (k : ℕ) (u : ℝ) {P X : Finset G} (hX : X ⊆ P) :
    mcut F E k u P ≤ cutval F E k u P X :=
  inf'_le _ (mem_powerset.2 hX)

/-- The consequence of the truncated Plünnecke inequality used in the layering. -/
lemma plunnecke_layer (F : Finset G) {r k : ℕ} (hr : 1 ≤ r)
    (hPl : ∀ (A C : Finset G) (hA : A.Nonempty),
      plunD A F C k hA ^ ((1 : ℝ) / k) ≤ plunD A F C r hA ^ ((1 : ℝ) / r))
    (A C : Finset G) (hA : A.Nonempty) {X : Finset G} (hX : X ⊆ A) (hXne : X.Nonempty) :
    plunD A F C k hA ^ ((r : ℝ) / k) * X.card ≤ (trunc F C X r).card := by
  have hD0 := plunD_nonneg A F C k hA
  have hDr0 := plunD_nonneg A F C r hA
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : plunD A F C k hA ^ ((r : ℝ) / k) ≤ plunD A F C r hA := by
    have e1 : plunD A F C k hA ^ ((r : ℝ) / k) =
        (plunD A F C k hA ^ ((1 : ℝ) / k)) ^ (r : ℝ) := by
      rw [← Real.rpow_mul hD0]; congr 1; ring
    have e2 : plunD A F C r hA = (plunD A F C r hA ^ ((1 : ℝ) / r)) ^ (r : ℝ) := by
      rw [← Real.rpow_mul hDr0, one_div, inv_mul_cancel₀ hr'.ne', Real.rpow_one]
    rw [e1, e2]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hD0 _) (hPl A C hA) hr'.le
  have h2 : plunD A F C r hA ≤ ratio F C r X := plunD_le_ratio A F C r hA hX hXne
  have hXc : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
  have h3 : ratio F C r X * X.card = (trunc F C X r).card := by
    unfold ratio; field_simp
  calc plunD A F C k hA ^ ((r : ℝ) / k) * X.card ≤ ratio F C r X * X.card := by
        apply mul_le_mul_of_nonneg_right (h1.trans h2) hXc.le
    _ = _ := h3

/-- **Cut lemma.** The greedy layering argument of Section 2, evaluated against any
two-piece piecewise-linear minorant `e₁ min(z,u₁) + e₂ min(z,u₂) ≤ z^{r/k}`. -/
theorem cut_lemma (F : Finset G) {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    (hPl : ∀ (A C : Finset G) (hA : A.Nonempty),
      plunD A F C k hA ^ ((1 : ℝ) / k) ≤ plunD A F C r hA ^ ((1 : ℝ) / r))
    {u₁ u₂ e₁ e₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hℓ : ∀ z : ℝ, 0 ≤ z → e₁ * min z u₁ + e₂ * min z u₂ ≤ z ^ ((r : ℝ) / k)) :
    ∀ (P E : Finset G),
      e₁ * mcut F E k u₁ P + e₂ * mcut F E k u₂ P ≤ (trunc F E P r).card := by
  have hk : 1 ≤ k := le_trans hr hrk
  intro P
  induction P using Finset.strongInduction with
  | H P ih =>
  intro E
  rcases P.eq_empty_or_nonempty with rfl | hP
  · have hm : ∀ u, mcut F E k u ∅ ≤ 0 := by
      intro u
      have := mcut_le F E k u (P := ∅) (X := ∅) (subset_refl _)
      simpa [cutval, trunc_empty] using this
    have := mul_nonpos_of_nonneg_of_nonpos he₁ (hm u₁)
    have := mul_nonpos_of_nonneg_of_nonpos he₂ (hm u₂)
    have : (0 : ℝ) ≤ (trunc F E ∅ r).card := by positivity
    linarith
  · -- the first greedy layer
    obtain ⟨X₁, hX₁mem, hX₁eq⟩ := Finset.exists_mem_eq_inf'
      (s := P.powerset.filter (·.Nonempty)) ⟨P, by simp [hP]⟩ (ratio F E k)
    simp only [mem_filter, mem_powerset] at hX₁mem
    obtain ⟨hX₁P, hX₁ne⟩ := hX₁mem
    have hlam : plunD P F E k hP = ratio F E k X₁ := hX₁eq
    set lam := ratio F E k X₁ with hlamdef
    have hlam0 : 0 ≤ lam := ratio_nonneg _ _ _ _
    have hX₁c : (0 : ℝ) < X₁.card := by exact_mod_cast hX₁ne.card_pos
    have hlamX : lam * X₁.card = (trunc F E X₁ k).card := by
      rw [hlamdef]; unfold ratio; field_simp
    set P' := P \ X₁ with hP'
    set E' := E ∪ (X₁ + F) with hE'
    have hP'ss : P' ⊂ P := sdiff_ssubset hX₁P hX₁ne
    have hIH := ih P' hP'ss E'
    have hcardP : (P.card : ℝ) = X₁.card + P'.card := by
      have := card_sdiff_add_card_eq_card hX₁P
      rw [hP']; push_cast [← this]; ring
    -- minimality of the first layer, transported to the residual problem
    have hres : ∀ X' ⊆ P', lam * X'.card ≤ (trunc F E' X' k).card := by
      intro X' hX'
      rcases X'.eq_empty_or_nonempty with rfl | hX'ne
      · simp
      have hdisj : Disjoint X₁ X' := by
        rw [Finset.disjoint_left]
        intro a ha ha'
        exact (mem_sdiff.1 (hX' ha')).2 ha
      have hsub : X₁ ∪ X' ⊆ P := union_subset hX₁P (hX'.trans sdiff_subset)
      have hle : lam ≤ ratio F E k (X₁ ∪ X') := by
        rw [← hlam]; exact plunD_le_ratio P F E k hP hsub (hX₁ne.mono subset_union_left)
      obtain ⟨hsplit, hdis⟩ := trunc_split F E X₁ X' hk
      have hc : ((trunc F E (X₁ ∪ X') k).card : ℝ) =
          (trunc F E X₁ k).card + (trunc F E' X' k).card := by
        rw [hsplit, card_union_of_disjoint hdis]; push_cast; ring
      have hcu : ((X₁ ∪ X').card : ℝ) = X₁.card + X'.card := by
        rw [card_union_of_disjoint hdisj]; push_cast; ring
      have hpos : (0 : ℝ) < (X₁ ∪ X').card := by
        exact_mod_cast (hX₁ne.mono subset_union_left).card_pos
      have : lam * (X₁ ∪ X').card ≤ (trunc F E (X₁ ∪ X') k).card := by
        have := mul_le_mul_of_nonneg_right hle hpos.le
        unfold ratio at this
        rwa [div_mul_cancel₀ _ hpos.ne'] at this
      rw [hcu, hc, ← hlamX] at this
      linarith
    -- comparison of minimum cuts
    have hcut : ∀ u, 0 < u → mcut F E k u P ≤ min lam u * X₁.card + mcut F E' k u P' := by
      intro u hu
      obtain ⟨X', hX'mem, hX'eq⟩ := Finset.exists_mem_eq_inf'
        (s := P'.powerset) ⟨∅, empty_mem_powerset _⟩ (cutval F E' k u P')
      rw [mem_powerset] at hX'mem
      have hm' : mcut F E' k u P' = cutval F E' k u P' X' := hX'eq
      rcases le_total lam u with hlu | hul
      · rw [min_eq_left hlu]
        have hsub : X₁ ∪ X' ⊆ P := union_subset hX₁P (hX'mem.trans sdiff_subset)
        have h1 := mcut_le F E k u hsub
        obtain ⟨hsplit, hdis⟩ := trunc_split F E X₁ X' hk
        have hPd : P \ (X₁ ∪ X') = P' \ X' := by
          ext z; simp only [hP', mem_sdiff, mem_union]; tauto
        have : cutval F E k u P (X₁ ∪ X') = lam * X₁.card + cutval F E' k u P' X' := by
          unfold cutval
          rw [hsplit, card_union_of_disjoint hdis, hPd, hlamX]; push_cast; ring
        rw [hm']; linarith
      · rw [min_eq_right hul]
        have h1 := mcut_le F E k u (P := P) (X := ∅) (empty_subset _)
        have h0 : cutval F E k u P ∅ = u * P.card := by
          simp [cutval, trunc_empty]
        have h2 : u * P'.card ≤ mcut F E' k u P' := by
          apply le_inf'
          intro X' hX'
          rw [mem_powerset] at hX'
          have hr := hres X' hX'
          have hcc := card_sdiff_add_card_eq_card hX'
          have hcc' : ((P' \ X').card : ℝ) + X'.card = P'.card := by exact_mod_cast hcc
          unfold cutval
          have : u * X'.card ≤ lam * X'.card :=
            mul_le_mul_of_nonneg_right hul (by positivity)
          nlinarith
        rw [h0, hcardP] at h1
        linarith
    -- the Plünnecke bound for the first layer
    have hPlX := plunnecke_layer F hr hPl P E hP hX₁P hX₁ne
    rw [hlam] at hPlX
    -- the bound for the whole set
    have hPeq : X₁ ∪ P' = P := union_sdiff_of_subset hX₁P
    obtain ⟨hsplitP, hdisP⟩ := trunc_split F E X₁ P' hr
    rw [hPeq] at hsplitP
    have hcP : ((trunc F E P r).card : ℝ) =
        (trunc F E X₁ r).card + (trunc F E' P' r).card := by
      rw [hsplitP, card_union_of_disjoint hdisP]; push_cast; ring
    have hellam := hℓ lam hlam0
    have c1 := hcut u₁ hu₁
    have c2 := hcut u₂ hu₂
    have d1 := mul_le_mul_of_nonneg_left c1 he₁
    have d2 := mul_le_mul_of_nonneg_left c2 he₂
    have d3 := mul_le_mul_of_nonneg_right hellam hX₁c.le
    rw [hcP]
    nlinarith

end Generic

/-! ## The truncated Plünnecke hypothesis and its transfer to `ℕ × ℕ` -/

/-- **Hypothesis (Bulinski, Theorem 2.1, after Ruzsa).** For finite subsets `A, B, C` of
the abelian group `ℤ × ℤ` with `A` nonempty, `D_n(A,B,C)^{1/n}` is decreasing in `n ≥ 1`.
This is assumed, not proved, in this file. -/
def TruncatedPlunnecke : Prop :=
  ∀ (A B C : Finset (ℤ × ℤ)) (hA : A.Nonempty) (n m : ℕ), 1 ≤ n → n ≤ m →
    plunD A B C m hA ^ ((1 : ℝ) / m) ≤ plunD A B C n hA ^ ((1 : ℝ) / n)

/-- The coordinatewise inclusion `ℕ × ℕ → ℤ × ℤ`. -/
def ι : ℕ × ℕ →+ ℤ × ℤ where
  toFun z := ((z.1 : ℤ), (z.2 : ℤ))
  map_zero' := by simp
  map_add' a b := by ext <;> simp

lemma ι_injective : Function.Injective ι := by
  intro a b h
  simp only [ι, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

lemma image_fsum (F : Finset (ℕ × ℕ)) (j : ℕ) :
    (fsum F j).image ι = fsum (F.image ι) j := by
  induction j with
  | zero => simp [fsum]
  | succ j ih => rw [fsum_succ_eq, fsum_succ_eq, image_add, ih]

lemma image_trunc (F E X : Finset (ℕ × ℕ)) (j : ℕ) :
    (trunc F E X j).image ι = trunc (F.image ι) (E.image ι) (X.image ι) j := by
  simp only [trunc]
  rw [image_sdiff _ _ ι_injective, image_add, image_add, image_fsum, image_fsum]

lemma ratio_image (F E X : Finset (ℕ × ℕ)) (j : ℕ) :
    ratio (F.image ι) (E.image ι) j (X.image ι) = ratio F E j X := by
  unfold ratio
  rw [← image_trunc, card_image_of_injective _ ι_injective,
    card_image_of_injective _ ι_injective]

lemma plunD_image (A B C : Finset (ℕ × ℕ)) (n : ℕ) (hA : A.Nonempty) :
    plunD (A.image ι) (B.image ι) (C.image ι) n (hA.image ι) = plunD A B C n hA := by
  apply le_antisymm
  · apply le_inf'
    intro X hX
    simp only [mem_filter, mem_powerset] at hX
    rw [← ratio_image]
    exact plunD_le_ratio _ _ _ _ _ (image_subset_image hX.1) (hX.2.image ι)
  · apply le_inf'
    intro Y hY
    simp only [mem_filter, mem_powerset] at hY
    obtain ⟨X, hXA, rfl⟩ := subset_image_iff.1 hY.1
    rw [ratio_image]
    exact plunD_le_ratio _ _ _ _ _ hXA (by simpa using hY.2)

lemma plunnecke_nat (hPl : TruncatedPlunnecke) {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    (F A C : Finset (ℕ × ℕ)) (hA : A.Nonempty) :
    plunD A F C k hA ^ ((1 : ℝ) / k) ≤ plunD A F C r hA ^ ((1 : ℝ) / r) := by
  have := hPl (A.image ι) (F.image ι) (C.image ι) (hA.image ι) r k hr hrk
  rwa [plunD_image, plunD_image] at this

/-! ## Rectangles, tableaux and the finite densities on `ℕ × ℕ` -/

section Geometry

open Classical

/-- The anchored rectangle `Q(n,m) = [0,n) × [0,m)` of lattice points. -/
def rect (n m : ℕ) : Finset (ℕ × ℕ) := range n ×ˢ range m

/-- The `j`-fold sumset `jB` of a set `B ⊆ ℕ²`, with `0B = {0}`. -/
def iterSum (B : Set (ℕ × ℕ)) : ℕ → Set (ℕ × ℕ)
  | 0 => {0}
  | j + 1 => iterSum B j + B

/-- The number of points of `S` in the finite set `D`. -/
def count (S : Set (ℕ × ℕ)) (D : Finset (ℕ × ℕ)) : ℕ := (D.filter (· ∈ S)).card

lemma mem_cfilter {S : Set (ℕ × ℕ)} {D : Finset (ℕ × ℕ)} {z : ℕ × ℕ} :
    z ∈ D.filter (· ∈ S) ↔ z ∈ D ∧ z ∈ S := mem_filter

/-- Side lengths `(n,m)` of the nonempty anchored subrectangles of the box `Q(N+1,M+1)`. -/
def rectIdx (N M : ℕ) : Finset (ℕ × ℕ) := Icc 1 (N + 1) ×ˢ Icc 1 (M + 1)

/-- Finite lower rectangular density in the box `Q(N+1,M+1)`: the minimum over all
nonempty anchored subrectangles `Q(n,m)` of the occupied fraction. -/
def finRectDensity (N M : ℕ) (S : Set (ℕ × ℕ)) : ℝ :=
  (rectIdx N M).inf' ⟨(1, 1), by simp [rectIdx]⟩
    (fun p => (count S (rect p.1 p.2) : ℝ) / ((p.1 : ℝ) * p.2))

/-- The nonempty finite lower sets (tableaux) contained in the box `Q(N+1,M+1)`. -/
def tableaux (N M : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (rect (N + 1) (M + 1)).powerset.filter
    (fun D => D.Nonempty ∧ IsLowerSet (D : Set (ℕ × ℕ)))

lemma mem_rect {n m : ℕ} {z : ℕ × ℕ} : z ∈ rect n m ↔ z.1 < n ∧ z.2 < m := by
  simp [rect, mem_product]

lemma rect_lower (n m : ℕ) : IsLowerSet (rect n m : Set (ℕ × ℕ)) := by
  intro a b hba ha
  rw [mem_coe, mem_rect] at ha ⊢
  exact ⟨lt_of_le_of_lt hba.1 ha.1, lt_of_le_of_lt hba.2 ha.2⟩

lemma box_mem_tableaux (N M : ℕ) : rect (N + 1) (M + 1) ∈ tableaux N M := by
  simp only [tableaux, mem_filter, mem_powerset, subset_refl, true_and]
  exact ⟨⟨(0, 0), by simp [mem_rect]⟩, rect_lower _ _⟩

/-- Finite lower tableau density in the box `Q(N+1,M+1)`: the minimum over all nonempty
lower sets `D` in the box of the occupied fraction `|S ∩ D| / |D|`. -/
def finTabDensity (N M : ℕ) (S : Set (ℕ × ℕ)) : ℝ :=
  (tableaux N M).inf' ⟨_, box_mem_tableaux N M⟩ (fun D => (count S D : ℝ) / D.card)

lemma le_add_right' (x y : ℕ × ℕ) : x ≤ x + y :=
  ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

lemma le_add_left' (x y : ℕ × ℕ) : y ≤ x + y :=
  ⟨Nat.le_add_left _ _, Nat.le_add_left _ _⟩

/-- Inside a lower set, the finite iterated sumset of the trace agrees with `jB`. -/
lemma mem_fsum_iff {Q : Finset (ℕ × ℕ)} (hQ : IsLowerSet (Q : Set (ℕ × ℕ)))
    (B : Set (ℕ × ℕ)) (j : ℕ) {z : ℕ × ℕ} (hz : z ∈ Q) :
    z ∈ fsum (Q.filter (· ∈ B)) j ↔ z ∈ iterSum B j := by
  induction j generalizing z with
  | zero => simp [fsum, iterSum]
  | succ j ih =>
    simp only [fsum_succ_eq, iterSum, mem_add, Set.mem_add, mem_filter]
    constructor
    · rintro ⟨x, hx, y, ⟨-, hyB⟩, rfl⟩
      have hxQ : x ∈ Q := hQ (le_add_right' x y) hz
      exact ⟨x, (ih hxQ).1 hx, y, hyB, rfl⟩
    · rintro ⟨x, hx, y, hyB, rfl⟩
      have hxQ : x ∈ Q := hQ (le_add_right' x y) hz
      have hyQ : y ∈ Q := hQ (le_add_left' x y) hz
      exact ⟨x, (ih hxQ).2 hx, y, ⟨hyQ, hyB⟩, rfl⟩

lemma mem_add_fsum_iff {Q : Finset (ℕ × ℕ)} (hQ : IsLowerSet (Q : Set (ℕ × ℕ)))
    (A B : Set (ℕ × ℕ)) (j : ℕ) {z : ℕ × ℕ} (hz : z ∈ Q) :
    z ∈ Q.filter (· ∈ A) + fsum (Q.filter (· ∈ B)) j ↔ z ∈ A + iterSum B j := by
  simp only [mem_add, Set.mem_add, mem_filter]
  constructor
  · rintro ⟨x, ⟨-, hxA⟩, y, hy, rfl⟩
    have hyQ : y ∈ Q := hQ (le_add_left' x y) hz
    exact ⟨x, hxA, y, (mem_fsum_iff hQ B j hyQ).1 hy, rfl⟩
  · rintro ⟨x, hxA, y, hy, rfl⟩
    have hxQ : x ∈ Q := hQ (le_add_right' x y) hz
    have hyQ : y ∈ Q := hQ (le_add_left' x y) hz
    exact ⟨x, ⟨hxQ, hxA⟩, y, (mem_fsum_iff hQ B j hyQ).2 hy, rfl⟩

lemma zero_mem_fsum {F : Finset (ℕ × ℕ)} (hF : (0 : ℕ × ℕ) ∈ F) (j : ℕ) :
    (0 : ℕ × ℕ) ∈ fsum F j := by
  induction j with
  | zero => simp [fsum]
  | succ j ih => exact mem_add.2 ⟨0, ih, 0, hF, by simp⟩

lemma fsum_mono {F : Finset (ℕ × ℕ)} (hF : (0 : ℕ × ℕ) ∈ F) {j k : ℕ} (h : j ≤ k) :
    fsum F j ⊆ fsum F k := by
  induction h with
  | refl => exact subset_refl _
  | step _ ih =>
    intro x hx
    exact mem_add.2 ⟨x, ih hx, 0, hF, by simp⟩

/-- The up-closure of `X` inside `Q(n,m)`. -/
def up (n m : ℕ) (X : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (rect n m).filter (fun z => ∃ x ∈ X, x ≤ z)

/-- **Strip covering.** Cover the up-closure of `X` by strips anchored at points of `X`;
each strip is a translate of an anchored rectangle that is a `β` fraction covered by `K`. -/
theorem strip_bound (K : Finset (ℕ × ℕ)) (n m : ℕ) (β : ℝ) (hβ0 : 0 ≤ β)
    (hK : ∀ w h, 1 ≤ w → w ≤ n → 1 ≤ h → h ≤ m →
      β * ((w : ℝ) * h) ≤ ((rect w h).filter (· ∈ K)).card) :
    ∀ n', n' ≤ n → ∀ X ⊆ rect n' m,
      β * (up n' m X).card ≤ ((X + K).filter (· ∈ rect n' m)).card := by
  intro n'
  induction n' using Nat.strong_induction_on with
  | _ n' ih =>
  intro hn' X hX
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp [up]
  obtain ⟨x, hxX, hxmin⟩ := exists_min_image X (fun y : ℕ × ℕ => y.2) hXne
  have hxr := mem_rect.1 (hX hxX)
  set X' := X.filter (fun y => y.1 < x.1) with hX'
  have hX'sub : X' ⊆ rect x.1 m := by
    intro y hy
    rw [hX', mem_filter] at hy
    exact mem_rect.2 ⟨hy.2, (mem_rect.1 (hX hy.1)).2⟩
  have hIH := ih x.1 hxr.1 (by omega) X' hX'sub
  set w := n' - x.1 with hw
  set h := m - x.2 with hh
  set R := (rect w h).image (fun y => x + y) with hR
  have hRcard : R.card = w * h := by
    rw [hR, card_image_of_injective _ (add_right_injective x)]
    simp [rect]
  -- the up-closure splits into the left part and the strip at `x`
  have hup : up n' m X ⊆ up x.1 m X' ∪ R := by
    intro z hz
    simp only [up, mem_filter] at hz
    obtain ⟨hzr, y, hyX, hyz⟩ := hz
    have hzr' := mem_rect.1 hzr
    rw [mem_union]
    by_cases hz1 : z.1 < x.1
    · left
      simp only [up, mem_filter]
      refine ⟨mem_rect.2 ⟨hz1, hzr'.2⟩, y, ?_, hyz⟩
      rw [hX', mem_filter]
      exact ⟨hyX, lt_of_le_of_lt hyz.1 hz1⟩
    · right
      have h2 : x.2 ≤ z.2 := le_trans (hxmin y hyX) hyz.2
      rw [hR, mem_image]
      refine ⟨(z.1 - x.1, z.2 - x.2), mem_rect.2 ⟨by omega, by omega⟩, ?_⟩
      ext <;> simp <;> omega
  -- the sumset contains the left part and the translated covered strip, disjointly
  set S₁ := (X' + K).filter (· ∈ rect x.1 m) with hS₁
  set S₂ := ((rect w h).filter (· ∈ K)).image (fun y => x + y) with hS₂
  have hS : S₁ ∪ S₂ ⊆ (X + K).filter (· ∈ rect n' m) := by
    intro z hz
    rw [mem_union] at hz
    rw [mem_filter]
    rcases hz with hz | hz
    · rw [hS₁, mem_filter] at hz
      refine ⟨add_subset_add_right (filter_subset _ _) hz.1, ?_⟩
      have := mem_rect.1 hz.2
      exact mem_rect.2 ⟨by omega, this.2⟩
    · rw [hS₂, mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [mem_filter] at hy
      have hyr := mem_rect.1 hy.1
      refine ⟨mem_add.2 ⟨x, hxX, y, hy.2, rfl⟩, mem_rect.2 ⟨?_, ?_⟩⟩
      · show x.1 + y.1 < n'; omega
      · show x.2 + y.2 < m; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [hS₁, mem_filter] at hz1
    rw [hS₂, mem_image] at hz2
    obtain ⟨y, -, rfl⟩ := hz2
    have := (mem_rect.1 hz1.2).1
    simp at this
  have hS₂card : S₂.card = ((rect w h).filter (· ∈ K)).card := by
    rw [hS₂, card_image_of_injective _ (add_right_injective x)]
  have hKwh := hK w h (by omega) (by omega) (by omega) (by omega)
  have hc1 : ((up n' m X).card : ℝ) ≤ (up x.1 m X').card + w * h := by
    have := (card_le_card hup).trans (card_union_le _ _)
    rw [hRcard] at this
    exact_mod_cast this
  have hc2 : ((S₁.card : ℝ) + S₂.card) ≤ ((X + K).filter (· ∈ rect n' m)).card := by
    have := card_le_card hS
    rw [card_union_of_disjoint hdisj] at this
    exact_mod_cast this
  rw [hS₂card] at hc2
  calc β * (up n' m X).card ≤ β * ((up x.1 m X').card + w * h) :=
        mul_le_mul_of_nonneg_left hc1 hβ0
    _ = β * (up x.1 m X').card + β * (w * h) := by ring
    _ ≤ S₁.card + ((rect w h).filter (· ∈ K)).card := add_le_add hIH hKwh
    _ ≤ _ := hc2

/-- **Per-rectangle bound.** For every anchored subrectangle `Q(n,m)` of the box, the cut
lemma and the two geometric cut bounds (2) give
`|(A + rB) ∩ Q(n,m)| ≥ (e₁ α + e₂ β) n m`. -/
theorem rect_bound (hPl : TruncatedPlunnecke) {N M r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {A B : Set (ℕ × ℕ)} (hB : (0 : ℕ × ℕ) ∈ B) {α β s e₁ e₂ : ℝ}
    (hs : 0 < s) (hβ0 : 0 < β) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hℓ : ∀ z : ℝ, 0 ≤ z → e₁ * min z 1 + e₂ * min z (β / s) ≤ z ^ ((r : ℝ) / k))
    (hα : ∀ p ∈ rectIdx N M, α ≤ (count A (rect p.1 p.2) : ℝ) / ((p.1 : ℝ) * p.2))
    (hβ : ∀ p ∈ rectIdx N M,
      β ≤ (count (iterSum B k) (rect p.1 p.2) : ℝ) / ((p.1 : ℝ) * p.2))
    (hsD : ∀ D ∈ tableaux N M, s ≤ (count A D : ℝ) / D.card)
    {n m : ℕ} (hnm : (n, m) ∈ rectIdx N M) :
    (e₁ * α + e₂ * β) * ((n : ℝ) * m) ≤ count (A + iterSum B r) (rect n m) := by
  have hk : 1 ≤ k := le_trans hr hrk
  have hnm' : (1 ≤ n ∧ n ≤ N + 1) ∧ (1 ≤ m ∧ m ≤ M + 1) := by
    simpa [rectIdx, mem_product, mem_Icc] using hnm
  obtain ⟨⟨hn1, hnN⟩, ⟨hm1, hmM⟩⟩ := hnm'
  have hnmpos : (0 : ℝ) < (n : ℝ) * m := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    positivity
  set Q := rect n m with hQ
  set P := Q.filter (· ∈ A) with hP
  set F := Q.filter (· ∈ B) with hF
  set K := fsum F k with hK
  obtain ⟨E, hE⟩ : ∃ E, E = (P + K) \ Q := ⟨_, rfl⟩
  have hQl : IsLowerSet (Q : Set (ℕ × ℕ)) := rect_lower n m
  have hF0 : (0 : ℕ × ℕ) ∈ F :=
    mem_filter.2 ⟨mem_rect.2 ⟨show 0 < n by omega, show 0 < m by omega⟩, hB⟩
  have hQcard : ((Q.card : ℕ) : ℝ) = (n : ℝ) * m := by
    rw [hQ]; simp [rect]
  -- the truncated sumsets are the traces of the ordinary sumsets on `Q`
  have htr : ∀ X ⊆ P, ∀ j, 1 ≤ j → j ≤ k →
      trunc F E X j = (X + fsum F j).filter (· ∈ Q) := by
    intro X hX j hj1 hjk
    ext z
    simp only [trunc, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨hz, hzE⟩
      refine ⟨hz, ?_⟩
      by_contra hzQ
      apply hzE
      refine mem_add.2 ⟨z, ?_, 0, zero_mem_fsum hF0 _, add_zero z⟩
      rw [hE, mem_sdiff]
      exact ⟨add_subset_add hX (fsum_mono hF0 hjk) hz, hzQ⟩
    · rintro ⟨hz, hzQ⟩
      refine ⟨hz, ?_⟩
      intro hzE
      obtain ⟨e, he, g, -, rfl⟩ := mem_add.1 hzE
      rw [hE] at he
      exact (mem_sdiff.1 he).2 (hQl (le_add_right' e g) hzQ)
  have hcount : (count (A + iterSum B r) Q : ℝ) = (trunc F E P r).card := by
    rw [htr P (subset_refl _) r hr hrk]
    unfold count
    congr 2
    ext z
    simp only [mem_filter]
    constructor
    · rintro ⟨hzQ, hz⟩
      exact ⟨(mem_add_fsum_iff hQl A B r hzQ).2 hz, hzQ⟩
    · rintro ⟨hz, hzQ⟩
      exact ⟨hzQ, (mem_add_fsum_iff hQl A B r hzQ).1 hz⟩
  -- the cut lemma
  have hL : 0 < β / s := div_pos hβ0 hs
  have hcut := cut_lemma F hr hrk (plunnecke_nat hPl hr hrk F) one_pos hL he₁ he₂ hℓ P E
  -- first cut bound: `m(1) ≥ α |Q|`
  have hm1 : α * ((n : ℝ) * m) ≤ mcut F E k 1 P := by
    apply le_inf'
    intro X hX
    rw [mem_powerset] at hX
    unfold cutval
    rw [htr X hX k hk le_rfl]
    have hXsub : X ⊆ (X + K).filter (· ∈ Q) := by
      intro x hx
      exact mem_filter.2 ⟨mem_add.2 ⟨x, hx, 0, zero_mem_fsum hF0 k, add_zero x⟩,
        (mem_filter.1 (hX hx)).1⟩
    have h1 : (X.card : ℝ) ≤ ((X + K).filter (· ∈ Q)).card := by
      exact_mod_cast card_le_card hXsub
    have h2 : ((P \ X).card : ℝ) + X.card = P.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hX
    have h3 : α * ((n : ℝ) * m) ≤ P.card := by
      have := hα (n, m) hnm
      rwa [le_div_iff₀ hnmpos] at this
    linarith
  -- second cut bound: `m(β/s) ≥ β |Q|`
  have hKbd : ∀ w h, 1 ≤ w → w ≤ n → 1 ≤ h → h ≤ m →
      β * ((w : ℝ) * h) ≤ ((rect w h).filter (· ∈ K)).card := by
    intro w h hw1 hwn hh1 hhm
    have hwh : (w, h) ∈ rectIdx N M := by
      simp only [rectIdx, mem_product, mem_Icc]; omega
    have hwhpos : (0 : ℝ) < (w : ℝ) * h := by
      have : (0 : ℝ) < w := by exact_mod_cast hw1
      have : (0 : ℝ) < h := by exact_mod_cast hh1
      positivity
    have h1 := hβ (w, h) hwh
    rw [le_div_iff₀ hwhpos] at h1
    have hsub : (rect w h).filter (· ∈ iterSum B k) ⊆ (rect w h).filter (· ∈ K) := by
      intro z hz
      rw [mem_filter] at hz ⊢
      have hzQ : z ∈ Q := by
        have := mem_rect.1 hz.1
        exact mem_rect.2 ⟨by omega, by omega⟩
      exact ⟨hz.1, (mem_fsum_iff hQl B k hzQ).2 hz.2⟩
    have h2 : (count (iterSum B k) (rect w h) : ℝ) ≤ ((rect w h).filter (· ∈ K)).card := by
      unfold count; exact_mod_cast card_le_card hsub
    simpa using h1.trans h2
  have hmL : β * ((n : ℝ) * m) ≤ mcut F E k (β / s) P := by
    apply le_inf'
    intro X hX
    rw [mem_powerset] at hX
    unfold cutval
    rw [htr X hX k hk le_rfl]
    have hXQ : X ⊆ rect n m := hX.trans (filter_subset _ _)
    have hstrip := strip_bound K n m β hβ0.le hKbd n le_rfl X hXQ
    set D := Q.filter (fun z => ¬ ∃ x ∈ X, x ≤ z) with hD
    have hsplit : ((up n m X).card : ℝ) + D.card = (n : ℝ) * m := by
      rw [← hQcard]
      exact_mod_cast card_filter_add_card_filter_not (s := Q) (fun z => ∃ x ∈ X, x ≤ z)
    have hPD : D.filter (· ∈ A) ⊆ P \ X := by
      intro z hz
      simp only [hD, mem_filter] at hz
      rw [mem_sdiff]
      exact ⟨mem_filter.2 ⟨hz.1.1, hz.2⟩, fun hzX => hz.1.2 ⟨z, hzX, le_rfl⟩⟩
    have hcD : (count A D : ℝ) ≤ (P \ X).card := by
      unfold count; exact_mod_cast card_le_card hPD
    have hsDc : s * D.card ≤ count A D := by
      rcases D.eq_empty_or_nonempty with hDe | hDne
      · rw [hDe]; simp
      · have hDt : D ∈ tableaux N M := by
          simp only [tableaux, mem_filter, mem_powerset]
          refine ⟨?_, hDne, ?_⟩
          · intro z hz
            have := mem_rect.1 (filter_subset _ _ hz)
            exact mem_rect.2 ⟨by omega, by omega⟩
          · intro a b hba ha
            rw [mem_coe, hD, mem_filter] at ha ⊢
            exact ⟨hQl hba ha.1, fun ⟨x, hxX, hxb⟩ => ha.2 ⟨x, hxX, le_trans hxb hba⟩⟩
        have h1 := hsD D hDt
        have hDpos : (0 : ℝ) < D.card := by exact_mod_cast hDne.card_pos
        rwa [le_div_iff₀ hDpos] at h1
    have h3 : β * (D.card : ℝ) ≤ β / s * (P \ X).card := by
      have : β * (D.card : ℝ) = β / s * (s * D.card) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (hsDc.trans hcD) hL.le
    nlinarith
  rw [hcount]
  nlinarith [mul_le_mul_of_nonneg_left hm1 he₁, mul_le_mul_of_nonneg_left hmL he₂]

lemma rect_mem_tableaux {N M : ℕ} {p : ℕ × ℕ} (hp : p ∈ rectIdx N M) :
    rect p.1 p.2 ∈ tableaux N M := by
  have hp' : (1 ≤ p.1 ∧ p.1 ≤ N + 1) ∧ (1 ≤ p.2 ∧ p.2 ≤ M + 1) := by
    simpa [rectIdx, mem_product, mem_Icc] using hp
  simp only [tableaux, mem_filter, mem_powerset]
  refine ⟨?_, ⟨(0, 0), mem_rect.2 ⟨by simp; omega, by simp; omega⟩⟩, rect_lower _ _⟩
  intro z hz
  have := mem_rect.1 hz
  exact mem_rect.2 ⟨by omega, by omega⟩

/-- The tableau density is at most the rectangular density (rectangles are tableaux). -/
theorem finTabDensity_le_finRectDensity (N M : ℕ) (S : Set (ℕ × ℕ)) :
    finTabDensity N M S ≤ finRectDensity N M S := by
  apply le_inf'
  intro p hp
  have h := inf'_le (fun D : Finset (ℕ × ℕ) => (count S D : ℝ) / D.card) (rect_mem_tableaux hp)
  have hc : ((rect p.1 p.2).card : ℝ) = (p.1 : ℝ) * p.2 := by simp [rect]
  rw [hc] at h
  exact h

/-- In the finite version, positive rectangular density forces positive tableau density:
the origin lies in `A` and in every nonempty lower set. -/
theorem finTabDensity_pos {N M : ℕ} {S : Set (ℕ × ℕ)} (h : 0 < finRectDensity N M S) :
    0 < finTabDensity N M S := by
  have h11 : (1, 1) ∈ rectIdx N M := by simp [rectIdx]
  have h1 := lt_of_lt_of_le h (inf'_le _ h11)
  have h0S : (0 : ℕ × ℕ) ∈ S := by
    simp only [Nat.cast_one, mul_one, div_one, Nat.cast_pos] at h1
    unfold count at h1
    obtain ⟨z, hz⟩ := card_pos.1 h1
    have hzmem := hz
    rw [mem_filter, mem_rect] at hz
    obtain ⟨⟨hz1, hz2⟩, -⟩ := hz
    have : z = 0 := Prod.ext (by simp; omega) (by simp; omega)
    rw [← this]; exact (mem_filter.1 hzmem).2
  apply (lt_inf'_iff _).2
  intro D hD
  simp only [tableaux, mem_filter, mem_powerset] at hD
  obtain ⟨-, ⟨z, hz⟩, hlow⟩ := hD
  have h0D : (0 : ℕ × ℕ) ∈ D := hlow (show (0 : ℕ × ℕ) ≤ z from ⟨Nat.zero_le _, Nat.zero_le _⟩) hz
  have hc : 0 < count S D := by
    unfold count
    exact card_pos.2 ⟨0, mem_filter.2 ⟨h0D, h0S⟩⟩
  have hDc : 0 < D.card := card_pos.2 ⟨z, hz⟩
  positivity

/-- The chord inequality: with `L > 1`, `0 < q < 1`, `e₂ = (L^q - 1)/(L - 1)` and
`e₁ = 1 - e₂`, the function `e₁ min(z,1) + e₂ min(z,L)` lies below `z^q` on `z ≥ 0`. -/
lemma chord_le_rpow {L q : ℝ} (hL : 1 < L) (hq0 : 0 < q) (hq1 : q < 1) (z : ℝ) (hz : 0 ≤ z) :
    (1 - (L ^ q - 1) / (L - 1)) * min z 1 + (L ^ q - 1) / (L - 1) * min z L ≤ z ^ q := by
  have hL1 : 0 < L - 1 := by linarith
  rcases le_total z 1 with hz1 | hz1
  · rw [min_eq_left hz1, min_eq_left (by linarith)]
    have : (1 - (L ^ q - 1) / (L - 1)) * z + (L ^ q - 1) / (L - 1) * z = z := by ring
    rw [this]
    rcases hz.eq_or_lt with hz0 | hz0
    · rw [← hz0, Real.zero_rpow hq0.ne']
    · have := Real.rpow_le_rpow_of_exponent_ge hz0 hz1 hq1.le
      rwa [Real.rpow_one] at this
  rcases le_total z L with hzL | hzL
  · rw [min_eq_right hz1, min_eq_left hzL]
    have ha : (0 : ℝ) ≤ (L - z) / (L - 1) := div_nonneg (by linarith) hL1.le
    have hb : (0 : ℝ) ≤ (z - 1) / (L - 1) := div_nonneg (by linarith) hL1.le
    have hab : (L - z) / (L - 1) + (z - 1) / (L - 1) = 1 := by field_simp; ring
    have hconc := (Real.concaveOn_rpow hq0.le hq1.le).2
      (show (1 : ℝ) ∈ Set.Ici 0 by simp) (show L ∈ Set.Ici 0 by simp; linarith) ha hb hab
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at hconc
    have harg : (L - z) / (L - 1) + (z - 1) / (L - 1) * L = z := by field_simp; ring
    rw [harg] at hconc
    have hlhs : (1 - (L ^ q - 1) / (L - 1)) * 1 + (L ^ q - 1) / (L - 1) * z =
        (L - z) / (L - 1) + (z - 1) / (L - 1) * L ^ q := by field_simp; ring
    rw [hlhs]; exact hconc
  · rw [min_eq_right hz1, min_eq_right hzL]
    have : (1 - (L ^ q - 1) / (L - 1)) * 1 + (L ^ q - 1) / (L - 1) * L = L ^ q := by
      field_simp; ring
    rw [this]
    exact Real.rpow_le_rpow (by linarith) hzL hq0.le

/-- **Theorem 1 (growth), finite version.** Fix the box `Q(N+1,M+1)` and integers
`0 < r < k`, `q = r/k`. Let `A, B ⊆ ℕ²` with `0 ∈ B`. Write `α = d_R(A)`, `β = d_R(kB)`
and `s = d_T(A)` for the finite rectangular and tableau densities (minima over the
nonempty anchored subrectangles, resp. nonempty lower sets, of the box). If
`0 < α < β`, then
`d_R(A + rB) ≥ α + (β - α)/(β - s) · (s^{1-q} β^q - s) > α`.
Bulinski's truncated Plünnecke inequality enters as the hypothesis `hPl`. -/
theorem finite_growth (hPl : TruncatedPlunnecke) (N M r k : ℕ) (hr : 0 < r) (hrk : r < k)
    (A B : Set (ℕ × ℕ)) (hB : (0 : ℕ × ℕ) ∈ B)
    (hα : 0 < finRectDensity N M A)
    (hαβ : finRectDensity N M A < finRectDensity N M (iterSum B k)) :
    finRectDensity N M A + (finRectDensity N M (iterSum B k) - finRectDensity N M A) /
        (finRectDensity N M (iterSum B k) - finTabDensity N M A) *
        (finTabDensity N M A ^ (1 - (r : ℝ) / k) *
          finRectDensity N M (iterSum B k) ^ ((r : ℝ) / k) - finTabDensity N M A)
      ≤ finRectDensity N M (A + iterSum B r) ∧
    finRectDensity N M A <
      finRectDensity N M A + (finRectDensity N M (iterSum B k) - finRectDensity N M A) /
        (finRectDensity N M (iterSum B k) - finTabDensity N M A) *
        (finTabDensity N M A ^ (1 - (r : ℝ) / k) *
          finRectDensity N M (iterSum B k) ^ ((r : ℝ) / k) - finTabDensity N M A) := by
  set α := finRectDensity N M A with hαdef
  set β := finRectDensity N M (iterSum B k) with hβdef
  set s := finTabDensity N M A with hsdef
  set q : ℝ := (r : ℝ) / k with hqdef
  have hs : 0 < s := finTabDensity_pos hα
  have hsα : s ≤ α := finTabDensity_le_finRectDensity N M A
  have hβ0 : 0 < β := lt_trans hα hαβ
  have hsβ : s < β := lt_of_le_of_lt hsα hαβ
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le r) hrk)
  have hq0 : 0 < q := div_pos (by exact_mod_cast hr) hkpos
  have hq1 : q < 1 := by
    rw [hqdef, div_lt_one hkpos]; exact_mod_cast hrk
  set L := β / s with hLdef
  have hL : 1 < L := by rw [hLdef, one_lt_div hs]; exact hsβ
  set e₂ := (L ^ q - 1) / (L - 1) with he₂def
  set e₁ := 1 - e₂ with he₁def
  have hL1 : 0 < L - 1 := by linarith
  have hLq1 : 1 < L ^ q := Real.one_lt_rpow hL hq0
  have hLqL : L ^ q ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le hL.le hq1.le
    rwa [Real.rpow_one] at this
  have he₂0 : 0 < e₂ := div_pos (by linarith) hL1
  have he₁0 : 0 ≤ e₁ := by
    rw [he₁def, he₂def, sub_nonneg, div_le_one hL1]; linarith
  -- the target equals `e₁ α + e₂ β`
  have htarget : α + (β - α) / (β - s) * (s ^ (1 - q) * β ^ q - s) = e₁ * α + e₂ * β := by
    have hsq : 0 < s ^ q := Real.rpow_pos_of_pos hs q
    have h1 : s ^ (1 - q) = s / s ^ q := by rw [Real.rpow_sub hs, Real.rpow_one]
    have h2 : L ^ q = β ^ q / s ^ q := by rw [hLdef, Real.div_rpow hβ0.le hs.le]
    rw [he₁def, he₂def, h1, h2, hLdef]
    have hbs : β - s ≠ 0 := by linarith
    have hbs' : β / s - 1 ≠ 0 := by
      rw [div_sub_one hs.ne']; exact div_ne_zero hbs hs.ne'
    field_simp
    ring
  have hℓ : ∀ z : ℝ, 0 ≤ z → e₁ * min z 1 + e₂ * min z (β / s) ≤ z ^ ((r : ℝ) / k) :=
    fun z hz => chord_le_rpow hL hq0 hq1 z hz
  have hαp : ∀ p ∈ rectIdx N M, α ≤ (count A (rect p.1 p.2) : ℝ) / ((p.1 : ℝ) * p.2) :=
    fun p hp => inf'_le _ hp
  have hβp : ∀ p ∈ rectIdx N M,
      β ≤ (count (iterSum B k) (rect p.1 p.2) : ℝ) / ((p.1 : ℝ) * p.2) :=
    fun p hp => inf'_le _ hp
  have hsD : ∀ D ∈ tableaux N M, s ≤ (count A D : ℝ) / D.card :=
    fun D hD => inf'_le _ hD
  rw [htarget]
  constructor
  · apply le_inf'
    intro p hp
    have hp' : (1 ≤ p.1 ∧ p.1 ≤ N + 1) ∧ (1 ≤ p.2 ∧ p.2 ≤ M + 1) := by
      simpa [rectIdx, mem_product, mem_Icc] using hp
    have hpos : (0 : ℝ) < (p.1 : ℝ) * p.2 := by
      have : (0 : ℝ) < p.1 := by exact_mod_cast hp'.1.1
      have : (0 : ℝ) < p.2 := by exact_mod_cast hp'.2.1
      positivity
    rw [le_div_iff₀ hpos]
    exact rect_bound hPl hr hrk.le hB hs hβ0 he₁0 he₂0.le hℓ hαp hβp hsD hp
  · rw [he₁def]
    have : 0 < e₂ * (β - α) := mul_pos he₂0 (by linarith)
    nlinarith

end Geometry

/-! ## Theorem 2: comparing the rectangular and tableau densities (finite version) -/

section Comparison

open Classical

lemma finRectDensity_le_one (N M : ℕ) (S : Set (ℕ × ℕ)) : finRectDensity N M S ≤ 1 := by
  have h11 : (1, 1) ∈ rectIdx N M := by simp [rectIdx]
  refine (inf'_le _ h11).trans ?_
  simp only [Nat.cast_one, mul_one, div_one]
  unfold count
  have h1 : ((rect 1 1).filter (· ∈ S)).card ≤ (rect 1 1).card := card_filter_le _ _
  have h2 : (rect 1 1).card = 1 := by simp [rect]
  exact_mod_cast h1.trans h2.le

/-- A downward-closed finite set of naturals is an initial segment. -/
lemma eq_range_of_lower (S : Finset ℕ) (h : ∀ a ∈ S, ∀ b ≤ a, b ∈ S) : S = range S.card := by
  have hsub : S ⊆ range S.card := by
    intro a ha
    rw [mem_range]
    have h1 : range (a + 1) ⊆ S := fun b hb => h a ha b (by rw [mem_range] at hb; omega)
    have := card_le_card h1
    simp only [card_range] at this
    omega
  exact eq_of_subset_of_card_le hsub (by simp)

/-- The length `X(v)` of row `v` of a tableau `D` in the box of width `N+1`. -/
def rowLen (N : ℕ) (D : Finset (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((range (N + 1)).filter (fun u => (u, v) ∈ D)).card

variable {N M : ℕ}

lemma rowLen_le (D : Finset (ℕ × ℕ)) (v : ℕ) : rowLen N D v ≤ N + 1 :=
  (card_filter_le _ _).trans (by simp)

lemma mem_iff_lt_rowLen {D : Finset (ℕ × ℕ)} (hD : D ∈ tableaux N M) (u v : ℕ) :
    (u, v) ∈ D ↔ u < rowLen N D v := by
  simp only [tableaux, mem_filter, mem_powerset] at hD
  obtain ⟨hsub, -, hlow⟩ := hD
  have hS := eq_range_of_lower ((range (N + 1)).filter (fun u => (u, v) ∈ D)) (by
    intro a ha b hb
    rw [mem_filter] at ha ⊢
    exact ⟨mem_range.2 (lt_of_le_of_lt hb (mem_range.1 ha.1)),
      hlow (show (b, v) ≤ (a, v) from ⟨hb, le_rfl⟩) ha.2⟩)
  constructor
  · intro h
    have : u ∈ (range (N + 1)).filter (fun u => (u, v) ∈ D) :=
      mem_filter.2 ⟨mem_range.2 (mem_rect.1 (hsub h)).1, h⟩
    rw [hS] at this
    exact mem_range.1 this
  · intro h
    have : u ∈ range (rowLen N D v) := mem_range.2 h
    unfold rowLen at this
    rw [← hS] at this
    exact (mem_filter.1 this).2

lemma rowLen_anti {D : Finset (ℕ × ℕ)} (hD : D ∈ tableaux N M) {v v' : ℕ} (h : v ≤ v') :
    rowLen N D v' ≤ rowLen N D v := by
  have hlow : IsLowerSet (D : Set (ℕ × ℕ)) := by
    simp only [tableaux, mem_filter] at hD; exact hD.2.2
  apply card_le_card
  intro u hu
  rw [mem_filter] at hu ⊢
  exact ⟨hu.1, hlow (show (u, v) ≤ (u, v') from ⟨le_rfl, h⟩) hu.2⟩

/-- Sums over a subset of the box, arranged by rows. -/
lemma sum_by_rows {D : Finset (ℕ × ℕ)} (hD : D ⊆ rect (N + 1) (M + 1)) (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ D, f p = ∑ v ∈ range (M + 1),
      ∑ u ∈ (range (N + 1)).filter (fun u => (u, v) ∈ D), f (u, v) := by
  have h1 : D = (rect (N + 1) (M + 1)).filter (· ∈ D) := by
    ext p; simp only [mem_filter]; exact ⟨fun h => ⟨hD h, h⟩, fun h => h.2⟩
  conv_lhs => rw [h1]
  rw [sum_filter, rect, sum_product, sum_comm]
  refine sum_congr rfl (fun v _ => ?_)
  rw [sum_filter]

/-- The clamp `min(max(y,0),1)`. -/
def clamp01 (y : ℝ) : ℝ := min (max y 0) 1

lemma clamp01_nonneg (y : ℝ) : 0 ≤ clamp01 y := le_min (le_max_right _ _) zero_le_one

lemma clamp01_mono {y z : ℝ} (h : y ≤ z) : clamp01 y ≤ clamp01 z :=
  min_le_min_right _ (max_le_max_right _ h)

/-- **Interpolated rectangle bound.** After filling the plane outside the box, every real
anchored rectangle `[0,x) × [0,y)` with integer height `y` has hole area at most
`(1 - α) x y`. The hole area is a sum of column overlaps. -/
lemma hole_bound (A : Set (ℕ × ℕ)) {x : ℝ} (hx : 0 ≤ x) (y : ℕ) :
    ∑ p ∈ (rect (N + 1) (M + 1)).filter (fun p => p ∉ A ∧ p.2 < y), clamp01 (x - p.1) ≤
      (1 - finRectDensity N M A) * x * y := by
  set α := finRectDensity N M A with hαdef
  have hα1 : α ≤ 1 := finRectDensity_le_one N M A
  set S := (rect (N + 1) (M + 1)).filter (fun p => p ∉ A ∧ p.2 < y) with hS
  have hcnt : ∀ j : ℕ, ((S.filter (fun p => p.1 < j)).card : ℝ) ≤ (1 - α) * j * y := by
    intro j
    set j' := min j (N + 1)
    set y' := min y (M + 1)
    have heq : S.filter (fun p => p.1 < j) = (rect j' y').filter (· ∉ A) := by
      ext p
      simp only [hS, mem_filter, mem_rect, j', y']
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨by omega, by omega⟩, h3, by omega⟩, by omega⟩
    rw [heq]
    have hsplit := card_filter_add_card_filter_not (s := rect j' y') (· ∈ A)
    have hrc : (rect j' y').card = j' * y' := by simp [rect]
    have hjy : ((j' : ℝ) * y') ≤ (j : ℝ) * y := by
      have : (j' : ℝ) ≤ j := by exact_mod_cast min_le_left _ _
      have : (y' : ℝ) ≤ y := by exact_mod_cast min_le_left _ _
      have : (0 : ℝ) ≤ j' := by positivity
      have : (0 : ℝ) ≤ y' := by positivity
      nlinarith
    rcases Nat.eq_zero_or_pos j' with hj0 | hj0
    · have : (rect j' y').filter (· ∉ A) = ∅ := by
        rw [filter_eq_empty_iff]; intro p hp; rw [mem_rect] at hp; omega
      rw [this, card_empty, Nat.cast_zero]
      have : (0 : ℝ) ≤ 1 - α := by linarith
      positivity
    rcases Nat.eq_zero_or_pos y' with hy0 | hy0
    · have : (rect j' y').filter (· ∉ A) = ∅ := by
        rw [filter_eq_empty_iff]; intro p hp; rw [mem_rect] at hp; omega
      rw [this, card_empty, Nat.cast_zero]
      have : (0 : ℝ) ≤ 1 - α := by linarith
      positivity
    have hidx : (j', y') ∈ rectIdx N M := by
      simp only [rectIdx, mem_product, mem_Icc, j', y']; omega
    have hpos : (0 : ℝ) < (j' : ℝ) * y' := by positivity
    have h1 : α ≤ (count A (rect j' y') : ℝ) / ((j' : ℝ) * y') := inf'_le _ hidx
    rw [le_div_iff₀ hpos] at h1
    have h2' : ((rect j' y').filter (· ∉ A)).card + ((rect j' y').filter (· ∈ A)).card =
        j' * y' := by rw [← hrc]; omega
    have h2 : ((rect j' y').filter (· ∉ A)).card + (count A (rect j' y') : ℝ) =
        (j' : ℝ) * y' := by
      unfold count; exact_mod_cast h2'
    have : (0 : ℝ) ≤ 1 - α := by linarith
    nlinarith
  set i := ⌊x⌋₊ with hi
  set θ := x - i with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith [Nat.floor_le hx]
  have hθ1 : θ < 1 := by rw [hθ]; linarith [Nat.lt_floor_add_one x]
  have hpt : ∀ p ∈ S, clamp01 (x - p.1) =
      (1 - θ) * (if p.1 < i then 1 else 0) + θ * (if p.1 < i + 1 then 1 else 0) := by
    intro p _
    unfold clamp01
    rcases lt_trichotomy p.1 i with h | h | h
    · have h' : p.1 < i + 1 := by omega
      have : (p.1 : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [ite_eq_left h, ite_eq_left h', max_eq_left (by linarith), min_eq_right (by linarith)]; ring
    · have h1 : ¬ p.1 < i := by omega
      have h2 : p.1 < i + 1 := by omega
      rw [ite_eq_right h1, ite_eq_left h2, h, ← hθ, max_eq_left hθ0, min_eq_left hθ1.le]; ring
    · have h1 : ¬ p.1 < i := by omega
      have h2 : ¬ p.1 < i + 1 := by omega
      have : (i : ℝ) + 1 ≤ p.1 := by exact_mod_cast h
      rw [ite_eq_right h1, ite_eq_right h2, max_eq_right (by linarith)]; simp
  rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, ← mul_sum, sum_boole, sum_boole]
  have c1 := hcnt i
  have c2 := hcnt (i + 1)
  push_cast at c2
  have : x = i + θ := by rw [hθ]; ring
  rw [this]
  have : (0 : ℝ) ≤ 1 - θ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left c1 this, mul_le_mul_of_nonneg_left c2 hθ0]

/-- The overlap weight of the cell `(u,v)` with the test rectangle
`[0,x) × [0, Y(⌊x/c⌋))`, where `X` is the row length of row `v`. -/
def psi (u X : ℕ) (c x : ℝ) : ℝ := clamp01 (x - u) * (if x ≤ c * X then 1 else 0)

/-- **Pointwise inequality.** At each `x > 0` the holes of `D` met by the test rectangle
`[0,x) × [0, Y(x/c))` have total area at most `(1-α)` times its area. -/
lemma pointwise_bound (A : Set (ℕ × ℕ)) {D : Finset (ℕ × ℕ)} (hD : D ∈ tableaux N M)
    {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    ∑ p ∈ D.filter (· ∉ A), psi p.1 (rowLen N D p.2) c x ≤
      (1 - finRectDensity N M A) * x *
        ((range (M + 1)).filter (fun v => x ≤ c * rowLen N D v)).card := by
  set V := (range (M + 1)).filter (fun v => x ≤ c * rowLen N D v) with hV
  have hVr : V = range V.card := by
    apply eq_range_of_lower
    intro a ha b hb
    rw [hV, mem_filter] at ha ⊢
    refine ⟨mem_range.2 (lt_of_le_of_lt hb (mem_range.1 ha.1)), ?_⟩
    have : (rowLen N D a : ℝ) ≤ rowLen N D b := by exact_mod_cast rowLen_anti hD hb
    nlinarith [ha.2]
  have hDsub : D ⊆ rect (N + 1) (M + 1) := by
    simp only [tableaux, mem_filter, mem_powerset] at hD; exact hD.1
  have h1 : ∑ p ∈ D.filter (· ∉ A), psi p.1 (rowLen N D p.2) c x =
      ∑ p ∈ (D.filter (· ∉ A)).filter (fun p => x ≤ c * rowLen N D p.2), clamp01 (x - p.1) := by
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl (fun p _ => ?_)
    unfold psi
    split_ifs <;> simp
  have h2 : (D.filter (· ∉ A)).filter (fun p => x ≤ c * rowLen N D p.2) ⊆
      (rect (N + 1) (M + 1)).filter (fun p => p ∉ A ∧ p.2 < V.card) := by
    intro p hp
    simp only [mem_filter] at hp ⊢
    obtain ⟨⟨hpD, hpA⟩, hpx⟩ := hp
    refine ⟨hDsub hpD, hpA, ?_⟩
    have : p.2 ∈ V := by
      rw [hV, mem_filter]
      exact ⟨mem_range.2 (mem_rect.1 (hDsub hpD)).2, hpx⟩
    rw [hVr] at this
    exact mem_range.1 this
  rw [h1]
  refine (sum_le_sum_of_subset_of_nonneg h2 (fun p _ _ => clamp01_nonneg _)).trans ?_
  exact hole_bound A hx.le V.card

/-! ### Integration against `dx/x` -/

open MeasureTheory intervalIntegral

lemma measurable_ind (t : ℝ) : Measurable (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma ii_of_bound {f : ℝ → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := K)).mono_fun hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => ?_))
  simp only [Real.norm_eq_abs]
  exact (hK x).trans (le_abs_self K)

lemma abs_div_le_one {n x : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ max x 0) : |n / x| ≤ 1 := by
  rcases le_or_gt x 0 with hx | hx
  · have : n = 0 := le_antisymm (by rw [max_eq_right hx] at h1; exact h1) h0
    simp [this]
  · rw [max_eq_left hx.le] at h1
    rw [abs_of_nonneg (div_nonneg h0 hx.le), div_le_one hx]
    exact h1

lemma ind_nonneg (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by
  split_ifs <;> norm_num

lemma ind_le_one (P : Prop) [Decidable P] : (if P then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

lemma psi_nonneg (u X : ℕ) (c x : ℝ) : 0 ≤ psi u X c x :=
  mul_nonneg (clamp01_nonneg _) (ind_nonneg _)

lemma psi_le (u X : ℕ) (c x : ℝ) : psi u X c x ≤ max x 0 := by
  unfold psi clamp01
  have h1 : min (max (x - u) 0) 1 ≤ max x 0 :=
    (min_le_left _ _).trans (max_le_max_right _ (by have : (0 : ℝ) ≤ u := by positivity
                                                    linarith))
  have h2 := ind_le_one (x ≤ c * X)
  have h3 : 0 ≤ min (max (x - u) 0) 1 := clamp01_nonneg _
  calc min (max (x - ↑u) 0) 1 * (if x ≤ c * ↑X then 1 else 0) ≤ min (max (x - ↑u) 0) 1 * 1 :=
        mul_le_mul_of_nonneg_left h2 h3
    _ ≤ max x 0 := by rw [mul_one]; exact h1

lemma measurable_psi_div (u X : ℕ) (c : ℝ) : Measurable (fun x => psi u X c x / x) := by
  unfold psi clamp01
  refine Measurable.div (Measurable.mul ?_ (measurable_ind _)) measurable_id
  exact Continuous.measurable (by fun_prop)

lemma ii_psi (u X : ℕ) (c a b : ℝ) :
    IntervalIntegrable (fun x => psi u X c x / x) volume a b :=
  ii_of_bound (measurable_psi_div u X c)
    (fun x => abs_div_le_one (psi_nonneg u X c x) (psi_le u X c x)) a b

lemma ii_ind (t a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => if x ≤ t then (1 : ℝ) else 0) volume a b :=
  ii_of_bound (measurable_ind t) (fun x => by
    rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _) a b

lemma int_ind {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫ x in (0 : ℝ)..T, (if x ≤ t then (1 : ℝ) else 0) = t := by
  rw [← integral_add_adjacent_intervals (b := t) (ii_ind _ _ _) (ii_ind _ _ _)]
  have h1 : ∫ x in (0 : ℝ)..t, (if x ≤ t then (1 : ℝ) else 0) = ∫ x in (0 : ℝ)..t, (1 : ℝ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x hx => ?_))
    rw [Set.uIoc_of_le ht] at hx
    simp [hx.2]
  have h2 : ∫ x in t..T, (if x ≤ t then (1 : ℝ) else 0) = ∫ x in t..T, (0 : ℝ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x hx => ?_))
    rw [Set.uIoc_of_le htT] at hx
    simp [not_le.2 hx.1]
  rw [h1, h2]
  simp

lemma clamp_sum (a : ℕ) (x : ℝ) {X : ℕ} (h : a ≤ X) :
    ∑ u ∈ Ico a X, clamp01 (x - u) = min (max (x - a) 0) ((X : ℝ) - a) := by
  induction X, h using Nat.le_induction with
  | base => simp
  | succ X hX ih =>
    rw [sum_Ico_succ_top hX, ih]
    unfold clamp01
    have : (a : ℝ) ≤ X := by exact_mod_cast hX
    push_cast
    simp only [min_def, max_def]
    split_ifs <;> linarith

/-- The integral of the summed weights of the last `X - a` cells of a row of length `X`. -/
lemma int_S (a X : ℕ) (haX : a ≤ X) (hX : 1 ≤ X) {c T : ℝ} (hc : 1 ≤ c) (hT : c * X ≤ T) :
    ∫ x in (0 : ℝ)..T, min (max (x - a) 0) ((X : ℝ) - a) * (if x ≤ c * X then 1 else 0) / x =
      ((X : ℝ) - a) * (1 + Real.log c) + a * Real.log (a / X) := by
  set g : ℝ → ℝ := fun x => min (max (x - a) 0) ((X : ℝ) - a) * (if x ≤ c * X then 1 else 0) / x
    with hg
  have haXr : (a : ℝ) ≤ X := by exact_mod_cast haX
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have hXcX : (X : ℝ) ≤ c * X := by nlinarith
  have hmeas : Measurable g := by
    refine Measurable.div (Measurable.mul ?_ (measurable_ind _)) measurable_id
    exact Continuous.measurable (by fun_prop)
  have hbd : ∀ x, |g x| ≤ 1 := by
    intro x
    refine abs_div_le_one (mul_nonneg (le_min (le_max_right _ _) (by linarith)) (ind_nonneg _)) ?_
    have h1 : min (max (x - a) 0) ((X : ℝ) - a) ≤ max x 0 :=
      (min_le_left _ _).trans (max_le_max_right _ (by linarith))
    have h3 : 0 ≤ min (max (x - a) 0) ((X : ℝ) - a) := le_min (le_max_right _ _) (by linarith)
    calc min (max (x - ↑a) 0) (↑X - ↑a) * (if x ≤ c * ↑X then 1 else 0)
        ≤ min (max (x - ↑a) 0) (↑X - ↑a) * 1 := mul_le_mul_of_nonneg_left (ind_le_one _) h3
      _ ≤ max x 0 := by rw [mul_one]; exact h1
  have hii : ∀ p q : ℝ, IntervalIntegrable g volume p q := ii_of_bound hmeas hbd
  have e1 := integral_add_adjacent_intervals (hii 0 a) (hii a T)
  have e2 := integral_add_adjacent_intervals (hii a X) (hii X T)
  have e3 := integral_add_adjacent_intervals (hii X (c * X)) (hii (c * X) T)
  have I1 : ∫ x in (0 : ℝ)..a, g x = 0 := by
    have : ∫ x in (0 : ℝ)..a, g x = ∫ x in (0 : ℝ)..a, (0 : ℝ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x hx => ?_))
      rw [Set.uIoc_of_le ha0] at hx
      simp only [hg]
      rw [max_eq_right (by linarith [hx.2]), min_eq_left (by linarith)]
      simp
    rw [this, intervalIntegral.integral_zero]
  have I4 : ∫ x in (c * X)..T, g x = 0 := by
    have : ∫ x in (c * X)..T, g x = ∫ x in (c * X)..T, (0 : ℝ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x hx => ?_))
      rw [Set.uIoc_of_le hT] at hx
      simp only [hg]
      rw [ite_eq_right (not_le.2 hx.1)]
      simp
    rw [this, intervalIntegral.integral_zero]
  have I3 : ∫ x in (X : ℝ)..(c * X), g x = ((X : ℝ) - a) * Real.log c := by
    have hcong : ∫ x in (X : ℝ)..(c * X), g x = ∫ x in (X : ℝ)..(c * X), ((X : ℝ) - a) * x⁻¹ := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x hx => ?_))
      rw [Set.uIoc_of_le hXcX] at hx
      simp only [hg]
      rw [max_eq_left (by linarith [hx.1]), min_eq_right (by linarith [hx.1]),
        ite_eq_left hx.2, div_eq_mul_inv]
      ring
    rw [hcong, intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) (by nlinarith)]
    congr 2
    field_simp
  have I2 : ∫ x in (a : ℝ)..X, g x = ((X : ℝ) - a) - a * Real.log (X / a) := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have hcong : ∫ x in ((0 : ℕ) : ℝ)..X, g x = ∫ x in ((0 : ℕ) : ℝ)..X, (1 : ℝ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun x hx => ?_))
        rw [Set.uIoc_of_le (by simp)] at hx
        simp only [hg]
        simp only [Nat.cast_zero, sub_zero] at hx ⊢
        rw [max_eq_left hx.1.le, min_eq_left hx.2, ite_eq_left (by linarith [hx.2]), mul_one]
        exact div_self (ne_of_gt hx.1)
      rw [hcong]
      simp
    · have har : (0 : ℝ) < a := by exact_mod_cast ha
      have hcong : ∫ x in (a : ℝ)..X, g x = ∫ x in (a : ℝ)..X, (1 - a * x⁻¹) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun x hx => ?_))
        rw [Set.uIoc_of_le haXr] at hx
        simp only [hg]
        have hx0 : 0 < x := by linarith [hx.1]
        rw [max_eq_left (by linarith [hx.1]), min_eq_left (by linarith [hx.2]),
          ite_eq_left (by linarith [hx.2])]
        field_simp
      have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (a : ℝ) X :=
        intervalIntegral.intervalIntegrable_inv (f := fun x => x)
          (fun x hx => by
            rw [Set.uIcc_of_le haXr] at hx
            exact (lt_of_lt_of_le har hx.1).ne') continuousOn_id
      rw [hcong, integral_sub intervalIntegrable_const (hinv.const_mul _), intervalIntegral.integral_const_mul,
        integral_inv_of_pos har (by linarith)]
      simp
  rw [← e1, I1, ← e2, I2, ← e3, I3, I4]
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp; ring
  · have har : (0 : ℝ) < a := by exact_mod_cast ha
    rw [Real.log_div (by linarith) har.ne', Real.log_div har.ne' (by linarith)]
    ring

/-- Rearrangement: for a nonincreasing sequence, any `h` indices below `X` carry at least
the weight of the last `h` indices. -/
lemma sum_tail_le {f : ℕ → ℝ} (hf : ∀ u, f (u + 1) ≤ f u) :
    ∀ (X : ℕ) (H : Finset ℕ), H ⊆ range X → ∑ u ∈ Ico (X - H.card) X, f u ≤ ∑ u ∈ H, f u := by
  intro X
  induction X with
  | zero =>
    intro H hH
    have : H = ∅ := by simpa using hH
    subst this; simp
  | succ X ih =>
    intro H hH
    have hcard : H.card ≤ X + 1 := by simpa using card_le_card hH
    by_cases hXH : X ∈ H
    · have hH' : H.erase X ⊆ range X := by
        intro u hu
        rw [mem_erase] at hu
        have := mem_range.1 (hH hu.2)
        exact mem_range.2 (by omega)
      have hc : (H.erase X).card = H.card - 1 := card_erase_of_mem hXH
      have hpos : 1 ≤ H.card := card_pos.2 ⟨X, hXH⟩
      have h1 := ih (H.erase X) hH'
      rw [← add_sum_erase H f hXH]
      have he : X + 1 - H.card = X - (H.erase X).card := by omega
      rw [he, sum_Ico_succ_top (by omega)]
      linarith
    · have hH' : H ⊆ range X := by
        intro u hu
        have := mem_range.1 (hH hu)
        have hne : u ≠ X := fun h => hXH (h ▸ hu)
        exact mem_range.2 (by omega)
      have hcX : H.card ≤ X := by simpa using card_le_card hH'
      have h1 := ih H hH'
      have hshift : ∑ u ∈ Ico (X + 1 - H.card) (X + 1), f u =
          ∑ u ∈ Ico (X - H.card) X, f (u + 1) := by
        rw [sum_Ico_add' f (X - H.card) X 1]
        congr 2
        omega
      rw [hshift]
      exact (sum_le_sum (fun u _ => hf u)).trans h1

/-- **Row bound.** For a row of length `X` with hole set `H`, the total weight of the holes is
at least `X[(1-z)(1+log c) + z log z]`, `z` the occupied fraction of the row; this is the
value for holes placed rightmost. -/
lemma row_bound {c T : ℝ} (hc : 1 ≤ c) (X : ℕ) (hT : c * X ≤ T) (H : Finset ℕ)
    (hH : H ⊆ range X) :
    (H.card : ℝ) * (1 + Real.log c) +
        ((X - H.card : ℕ) : ℝ) * Real.log (((X - H.card : ℕ) : ℝ) / X) ≤
      ∑ u ∈ H, ∫ x in (0 : ℝ)..T, psi u X c x / x := by
  have hcard : H.card ≤ X := by simpa using card_le_card hH
  rcases Nat.eq_zero_or_pos X with hX0 | hX0
  · subst hX0
    have : H = ∅ := by simpa using hH
    subst this; simp
  have hT0 : 0 ≤ T := by
    have : (0 : ℝ) ≤ c * X := by positivity
    linarith
  have hanti : ∀ u, (fun u => ∫ x in (0 : ℝ)..T, psi u X c x / x) (u + 1) ≤
      (fun u => ∫ x in (0 : ℝ)..T, psi u X c x / x) u := by
    intro u
    apply integral_mono_on hT0 (ii_psi _ _ _ _ _) (ii_psi _ _ _ _ _)
    intro x hx
    have : psi (u + 1) X c x ≤ psi u X c x := by
      unfold psi
      apply mul_le_mul_of_nonneg_right _ (ind_nonneg _)
      apply clamp01_mono; push_cast; linarith
    exact div_le_div_of_nonneg_right this hx.1
  have htail := sum_tail_le (f := fun u => ∫ x in (0 : ℝ)..T, psi u X c x / x) hanti X H hH
  refine le_trans ?_ htail
  rw [← intervalIntegral.integral_finsetSum (fun u _ => ii_psi _ _ _ _ _)]
  have hpt : ∀ x, ∑ u ∈ Ico (X - H.card) X, psi u X c x / x =
      min (max (x - ((X - H.card : ℕ) : ℝ)) 0) ((X : ℝ) - ((X - H.card : ℕ) : ℝ)) *
        (if x ≤ c * X then 1 else 0) / x := by
    intro x
    rw [← sum_div]
    congr 1
    unfold psi
    rw [← sum_mul, clamp_sum (X - H.card) x (by omega)]
  simp_rw [hpt]
  rw [int_S (X - H.card) X (by omega) hX0 hc hT]
  have : ((X : ℝ) - ((X - H.card : ℕ) : ℝ)) = H.card := by
    rw [Nat.cast_sub hcard]; ring
  rw [this]

/-- **Integrated comparison.** For a tableau `D` with occupied fraction `t` and any
`c ≥ 1`: `(1-α) c ≥ (1-t)(1 + log c) + t log t`. -/
theorem tab_bound (A : Set (ℕ × ℕ)) {D : Finset (ℕ × ℕ)} (hD : D ∈ tableaux N M) {c : ℝ}
    (hc : 1 ≤ c) :
    (1 - (count A D : ℝ) / D.card) * (1 + Real.log c) +
        (count A D : ℝ) / D.card * Real.log ((count A D : ℝ) / D.card) ≤
      (1 - finRectDensity N M A) * c := by
  set α := finRectDensity N M A with hαdef
  have hα1 : α ≤ 1 := finRectDensity_le_one N M A
  have hDsub : D ⊆ rect (N + 1) (M + 1) := by
    simp only [tableaux, mem_filter, mem_powerset] at hD; exact hD.1
  have hDne : D.Nonempty := by
    simp only [tableaux, mem_filter, mem_powerset] at hD; exact hD.2.1
  have hDc : (0 : ℝ) < D.card := by exact_mod_cast hDne.card_pos
  set T : ℝ := c * ((N : ℝ) + 1) with hTdef
  have hc0 : (0 : ℝ) ≤ c := by linarith
  have hT0 : 0 ≤ T := by positivity
  have hXT : ∀ v, c * (rowLen N D v : ℝ) ≤ T := by
    intro v
    have : (rowLen N D v : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast rowLen_le D v
    exact mul_le_mul_of_nonneg_left this hc0
  -- row data
  set hol : ℕ → Finset ℕ := fun v => (range (N + 1)).filter (fun u => (u, v) ∈ D.filter (· ∉ A))
    with hhol
  set occ : ℕ → Finset ℕ := fun v => (range (N + 1)).filter (fun u => (u, v) ∈ D.filter (· ∈ A))
    with hocc
  have hrow : ∀ v, (hol v).card + (occ v).card = rowLen N D v := by
    intro v
    have h := card_filter_add_card_filter_not
      (s := (range (N + 1)).filter (fun u => (u, v) ∈ D)) (fun u => (u, v) ∈ A)
    rw [filter_filter, filter_filter] at h
    rw [hhol, hocc, rowLen, ← h]
    simp only [mem_filter]
    rw [add_comm]
  have hholsub : ∀ v, hol v ⊆ range (rowLen N D v) := by
    intro v u hu
    simp only [hhol, mem_filter] at hu
    exact mem_range.2 ((mem_iff_lt_rowLen hD u v).1 hu.2.1)
  have hsumX : ∑ v ∈ range (M + 1), (rowLen N D v : ℝ) = D.card := by
    have := sum_by_rows hDsub (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [this]; rfl
  have hsumocc : ∑ v ∈ range (M + 1), ((occ v).card : ℝ) = count A D := by
    have hsub : D.filter (· ∈ A) ⊆ rect (N + 1) (M + 1) := (filter_subset _ _).trans hDsub
    have := sum_by_rows hsub (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    unfold count
    rw [this]
  have hav : ∀ v, rowLen N D v - (hol v).card = (occ v).card := by
    intro v; have := hrow v; omega
  -- the total hole weight
  set W := ∑ p ∈ D.filter (· ∉ A), ∫ x in (0 : ℝ)..T, psi p.1 (rowLen N D p.2) c x / x with hW
  have hup : W ≤ (1 - α) * (c * D.card) := by
    have h1 : W = ∫ x in (0 : ℝ)..T, ∑ p ∈ D.filter (· ∉ A),
        psi p.1 (rowLen N D p.2) c x / x :=
      (intervalIntegral.integral_finsetSum (fun p _ => ii_psi _ _ _ _ _)).symm
    have hiL : IntervalIntegrable (fun x => ∑ p ∈ D.filter (· ∉ A),
        psi p.1 (rowLen N D p.2) c x / x) volume 0 T := by
      have h := IntervalIntegrable.sum (D.filter (· ∉ A))
        (fun p _ => ii_psi p.1 (rowLen N D p.2) c 0 T)
      convert h using 1
      ext x; simp [Finset.sum_apply]
    have hiR : IntervalIntegrable (fun x => (1 - α) * ∑ v ∈ range (M + 1),
        (if x ≤ c * rowLen N D v then (1 : ℝ) else 0)) volume 0 T := by
      have h := IntervalIntegrable.sum (range (M + 1))
        (fun v _ => ii_ind (c * rowLen N D v) 0 T)
      have h' := h.const_mul (1 - α)
      convert h' using 1
      ext x; simp [Finset.sum_apply]
    have h2 : ∫ x in (0 : ℝ)..T, ∑ p ∈ D.filter (· ∉ A), psi p.1 (rowLen N D p.2) c x / x ≤
        ∫ x in (0 : ℝ)..T, (1 - α) * ∑ v ∈ range (M + 1),
          (if x ≤ c * rowLen N D v then (1 : ℝ) else 0) := by
      apply integral_mono_on hT0 hiL hiR
      intro x hx
      have hR : 0 ≤ (1 - α) * ∑ v ∈ range (M + 1),
          (if x ≤ c * rowLen N D v then (1 : ℝ) else 0) :=
        mul_nonneg (by linarith) (sum_nonneg (fun v _ => ind_nonneg _))
      rcases hx.1.eq_or_lt with h0 | hpos
      · rw [← h0] at hR ⊢; simp only [div_zero, sum_const_zero]; exact hR
      · rw [← sum_div, div_le_iff₀ hpos, sum_boole]
        have := pointwise_bound A hD hc0 hpos
        rw [← hαdef] at this
        linarith
    have h3 : ∫ x in (0 : ℝ)..T, (1 - α) * ∑ v ∈ range (M + 1),
        (if x ≤ c * rowLen N D v then (1 : ℝ) else 0) = (1 - α) * (c * D.card) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun v _ => ii_ind _ _ _)]
      congr 1
      rw [sum_congr rfl (fun v _ => int_ind (by positivity) (hXT v)), ← mul_sum, hsumX]
    rw [h1]; linarith
  -- the row-by-row lower bound
  have hlow : ∑ v ∈ range (M + 1), (((hol v).card : ℝ) * (1 + Real.log c) +
      ((occ v).card : ℝ) * Real.log (((occ v).card : ℝ) / rowLen N D v)) ≤ W := by
    have hsub : D.filter (· ∉ A) ⊆ rect (N + 1) (M + 1) := (filter_subset _ _).trans hDsub
    rw [hW, sum_by_rows hsub]
    refine sum_le_sum (fun v _ => ?_)
    have := row_bound hc (rowLen N D v) (hXT v) (hol v) (hholsub v)
    rw [hav v] at this
    exact this
  -- Jensen's inequality for `z log z` over the rows
  have hJ : (count A D : ℝ) / D.card * Real.log ((count A D : ℝ) / D.card) ≤
      ∑ v ∈ range (M + 1), ((occ v).card : ℝ) / D.card *
        Real.log (((occ v).card : ℝ) / rowLen N D v) := by
    have hocc_le : ∀ v, (occ v).card ≤ rowLen N D v := by intro v; have := hrow v; omega
    have h0 : ∀ v ∈ range (M + 1), (0 : ℝ) ≤ (rowLen N D v : ℝ) / D.card :=
      fun v _ => by positivity
    have h1 : ∑ v ∈ range (M + 1), (rowLen N D v : ℝ) / D.card = 1 := by
      rw [← sum_div, hsumX, div_self hDc.ne']
    have hmem : ∀ v ∈ range (M + 1), ((occ v).card : ℝ) / rowLen N D v ∈ Set.Ici (0 : ℝ) :=
      fun v _ => by simp only [Set.mem_Ici]; positivity
    have hJ0 := Real.convexOn_mul_log.map_sum_le h0 h1 hmem
    have e1 : ∀ v ∈ range (M + 1), ((rowLen N D v : ℝ) / D.card) • (((occ v).card : ℝ) /
        rowLen N D v) = ((occ v).card : ℝ) / D.card := by
      intro v _
      rw [smul_eq_mul]
      rcases Nat.eq_zero_or_pos (rowLen N D v) with h | h
      · have : (occ v).card = 0 := by have := hocc_le v; omega
        rw [h, this]; simp
      · have : (0 : ℝ) < rowLen N D v := by exact_mod_cast h
        field_simp
    have e2 : ∀ v ∈ range (M + 1), ((rowLen N D v : ℝ) / D.card) • ((((occ v).card : ℝ) /
        rowLen N D v) * Real.log (((occ v).card : ℝ) / rowLen N D v)) =
        ((occ v).card : ℝ) / D.card * Real.log (((occ v).card : ℝ) / rowLen N D v) := by
      intro v _
      rw [smul_eq_mul]
      rcases Nat.eq_zero_or_pos (rowLen N D v) with h | h
      · have : (occ v).card = 0 := by have := hocc_le v; omega
        rw [h, this]; simp
      · have : (0 : ℝ) < rowLen N D v := by exact_mod_cast h
        field_simp
    rw [sum_congr rfl e1, sum_congr rfl e2, ← sum_div, hsumocc] at hJ0
    exact hJ0
  -- assemble
  have hsumhol : ∑ v ∈ range (M + 1), ((hol v).card : ℝ) = D.card - count A D := by
    rw [← hsumX, ← hsumocc, ← sum_sub_distrib]
    refine sum_congr rfl (fun v _ => ?_)
    have := hrow v
    have h' : ((hol v).card : ℝ) + (occ v).card = rowLen N D v := by exact_mod_cast this
    linarith
  rw [sum_add_distrib, ← sum_mul, hsumhol] at hlow
  have hJ' : (D.card : ℝ) * ((count A D : ℝ) / D.card * Real.log ((count A D : ℝ) / D.card)) ≤
      ∑ v ∈ range (M + 1), ((occ v).card : ℝ) * Real.log (((occ v).card : ℝ) / rowLen N D v) := by
    have := mul_le_mul_of_nonneg_left hJ hDc.le
    rw [mul_sum] at this
    refine this.trans (le_of_eq (sum_congr rfl (fun v _ => ?_)))
    field_simp
  have key : (D.card : ℝ) * ((1 - (count A D : ℝ) / D.card) * (1 + Real.log c) +
      (count A D : ℝ) / D.card * Real.log ((count A D : ℝ) / D.card)) ≤
      (D.card : ℝ) * ((1 - α) * c) := by
    have e : (D.card : ℝ) * (1 - (count A D : ℝ) / D.card) = D.card - count A D := by
      field_simp
    have : (D.card : ℝ) * ((1 - (count A D : ℝ) / D.card) * (1 + Real.log c) +
        (count A D : ℝ) / D.card * Real.log ((count A D : ℝ) / D.card)) =
        (D.card - count A D) * (1 + Real.log c) +
          (D.card : ℝ) * ((count A D : ℝ) / D.card * Real.log ((count A D : ℝ) / D.card)) := by
      rw [mul_add, ← mul_assoc, e]
    rw [this]
    nlinarith
  exact le_of_mul_le_mul_left key hDc

/-- The comparison function: `H(t) = 1 - (1-t) t^{t/(1-t)}` for `0 < t < 1`, `H(0) = 0`,
`H(1) = 1` (and `0` below `0`, `1` above `1`). -/
def Hfun (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 1 - (1 - t) * t ^ (t / (1 - t))

lemma alpha_le_H_of_tableau (A : Set (ℕ × ℕ)) {D : Finset (ℕ × ℕ)} (hD : D ∈ tableaux N M) :
    finRectDensity N M A ≤ Hfun ((count A D : ℝ) / D.card) := by
  set α := finRectDensity N M A with hαdef
  have hα1 : α ≤ 1 := finRectDensity_le_one N M A
  have hDne : D.Nonempty := by
    simp only [tableaux, mem_filter, mem_powerset] at hD; exact hD.2.1
  have hDc : (0 : ℝ) < D.card := by exact_mod_cast hDne.card_pos
  set t := (count A D : ℝ) / D.card with ht
  have ht0 : 0 ≤ t := by positivity
  unfold Hfun
  split_ifs with h0 h1
  · -- `t = 0`: the origin is a hole, so `α = 0`
    have hcnt : count A D = 0 := by
      have : (count A D : ℝ) = 0 := by
        have := le_antisymm h0 ht0
        rw [ht, div_eq_zero_iff] at this
        rcases this with h | h
        · exact h
        · exact absurd h hDc.ne'
      exact_mod_cast this
    have h0D : (0 : ℕ × ℕ) ∈ D := by
      simp only [tableaux, mem_filter, mem_powerset] at hD
      obtain ⟨-, ⟨z, hz⟩, hlow⟩ := hD
      exact hlow (show (0 : ℕ × ℕ) ≤ z from ⟨Nat.zero_le _, Nat.zero_le _⟩) hz
    have h0A : (0 : ℕ × ℕ) ∉ A := by
      intro h
      unfold count at hcnt
      rw [card_eq_zero, filter_eq_empty_iff] at hcnt
      exact hcnt h0D h
    have h11 : (1, 1) ∈ rectIdx N M := by simp [rectIdx]
    refine (inf'_le _ h11).trans (le_of_eq ?_)
    simp only [Nat.cast_one, mul_one, div_one, Nat.cast_eq_zero]
    unfold count
    rw [card_eq_zero, filter_eq_empty_iff]
    intro z hz
    rw [mem_rect] at hz
    have : z = 0 := Prod.ext (by simp; omega) (by simp; omega)
    rw [this]; exact h0A
  · exact hα1
  · rw [not_le] at h0 h1
    have hlog : Real.log t < 0 := Real.log_neg h0 h1
    set e : ℝ := -(t * Real.log t) / (1 - t) with he
    have he0 : 0 ≤ e := by
      rw [he]; apply div_nonneg _ (by linarith)
      have : t * Real.log t < 0 := mul_neg_of_pos_of_neg h0 hlog
      linarith
    set c := Real.exp e with hcdef
    have hc : 1 ≤ c := Real.one_le_exp he0
    have hb := tab_bound A hD hc
    rw [← ht, ← hαdef, hcdef, Real.log_exp] at hb
    have hlhs : (1 - t) * (1 + e) + t * Real.log t = 1 - t := by
      rw [he]; field_simp; ring
    rw [hlhs] at hb
    have hpow : t ^ (t / (1 - t)) * Real.exp e = 1 := by
      rw [Real.rpow_def_of_pos h0, ← Real.exp_add, he]
      have : Real.log t * (t / (1 - t)) + -(t * Real.log t) / (1 - t) = 0 := by
        field_simp; ring
      rw [this, Real.exp_zero]
    have hp0 : 0 ≤ t ^ (t / (1 - t)) := Real.rpow_nonneg ht0 _
    have := mul_le_mul_of_nonneg_right hb hp0
    have e2 : (1 - α) * Real.exp e * t ^ (t / (1 - t)) = 1 - α := by
      rw [mul_assoc, mul_comm (Real.exp e), hpow, mul_one]
    rw [e2] at this
    linarith

/-- **Theorem 2 (sharp comparison), finite version: the inequality.** In the box
`Q(N+1,M+1)`, `d_R(A) ≤ H(d_T(A))` with `H(t) = 1 - (1-t) t^{t/(1-t)}`. -/
theorem finite_comparison (N M : ℕ) (A : Set (ℕ × ℕ)) :
    finRectDensity N M A ≤ Hfun (finTabDensity N M A) := by
  obtain ⟨D, hD, heq⟩ := exists_mem_eq_inf' ⟨_, box_mem_tableaux N M⟩
    (fun D : Finset (ℕ × ℕ) => (count A D : ℝ) / D.card)
  have : finTabDensity N M A = (count A D : ℝ) / D.card := heq
  rw [this]
  exact alpha_le_H_of_tableau A hD

end Comparison

/-! ## The infinite densities -/

section Infinite

open Classical Filter Topology

/-- The occupied fraction of `S` in the anchored rectangle `Q(p.1, p.2)`. -/
def ratioR (S : Set (ℕ × ℕ)) (p : ℕ × ℕ) : ℝ := (count S (rect p.1 p.2) : ℝ) / ((p.1 : ℝ) * p.2)

/-- Lower rectangular density: the `liminf` of the occupied fraction of `Q(n,m)` as both
side lengths tend to infinity independently (`atTop` on `ℕ × ℕ`). -/
def rectDensity (S : Set (ℕ × ℕ)) : ℝ := liminf (ratioR S) atTop

/-- The union of `J` anchored rectangles with side lengths `F j`. -/
def unionRect {J : ℕ} (F : Fin J → ℕ × ℕ) : Finset (ℕ × ℕ) :=
  univ.biUnion (fun j => rect (F j).1 (F j).2)

/-- The occupied fraction `|S ∩ D| / |D|`. -/
def tabFrac (S : Set (ℕ × ℕ)) (D : Finset (ℕ × ℕ)) : ℝ := (count S D : ℝ) / D.card

/-- A sequence of unions of `J` anchored rectangles, each with both sides tending to
infinity. -/
def IsTabSeq {J : ℕ} (F : ℕ → Fin J → ℕ × ℕ) : Prop :=
  ∀ j, Tendsto (fun i => F i j) atTop atTop

/-- The liminfs of the occupied fraction along tableau sequences with a fixed number
`J ≥ 1` of rectangles. -/
def tabValues (S : Set (ℕ × ℕ)) : Set ℝ :=
  {y | ∃ J : ℕ, 0 < J ∧ ∃ F : ℕ → Fin J → ℕ × ℕ, IsTabSeq F ∧
    y = liminf (fun i => tabFrac S (unionRect (F i))) atTop}

/-- Lower tableau density: the infimum of these liminfs. -/
def tabDensity (S : Set (ℕ × ℕ)) : ℝ := sInf (tabValues S)

lemma count_le_card (S : Set (ℕ × ℕ)) (D : Finset (ℕ × ℕ)) : count S D ≤ D.card :=
  card_filter_le _ _

lemma ratioR_nonneg (S : Set (ℕ × ℕ)) (p : ℕ × ℕ) : 0 ≤ ratioR S p := by
  unfold ratioR; positivity

lemma ratioR_le_one (S : Set (ℕ × ℕ)) (p : ℕ × ℕ) : ratioR S p ≤ 1 := by
  unfold ratioR
  have h : (count S (rect p.1 p.2) : ℝ) ≤ (p.1 : ℝ) * p.2 := by
    have := count_le_card S (rect p.1 p.2)
    have hc : (rect p.1 p.2).card = p.1 * p.2 := by simp [rect]
    rw [hc] at this; exact_mod_cast this
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (p.1 : ℝ) * p.2 by positivity) with h0 | h0
  · rw [← h0]; simp
  · exact (div_le_one h0).2 h

lemma tabFrac_nonneg (S : Set (ℕ × ℕ)) (D : Finset (ℕ × ℕ)) : 0 ≤ tabFrac S D := by
  unfold tabFrac; positivity

lemma tabFrac_le_one (S : Set (ℕ × ℕ)) (D : Finset (ℕ × ℕ)) : tabFrac S D ≤ 1 := by
  unfold tabFrac
  rcases D.eq_empty_or_nonempty with h | h
  · simp [h]
  · have : (0 : ℝ) < D.card := by exact_mod_cast h.card_pos
    rw [div_le_one this]; exact_mod_cast count_le_card S D

lemma rectDensity_le_one (S : Set (ℕ × ℕ)) : rectDensity S ≤ 1 :=
  liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall
    (fun p => ratioR_le_one S p))) (isBoundedUnder_of ⟨0, fun p => ratioR_nonneg S p⟩)

lemma rectDensity_nonneg (S : Set (ℕ × ℕ)) : 0 ≤ rectDensity S :=
  le_liminf_of_le (isCoboundedUnder_ge_of_le _ (fun p => ratioR_le_one S p))
    (Eventually.of_forall (fun p => ratioR_nonneg S p))

lemma rectDensity_eventually {S : Set (ℕ × ℕ)} {b : ℝ} (hb : b < rectDensity S) :
    ∃ R : ℕ, ∀ n m : ℕ, R ≤ n → R ≤ m → b < ratioR S (n, m) := by
  have h := eventually_lt_of_lt_liminf hb (isBoundedUnder_of ⟨0, fun p => ratioR_nonneg S p⟩)
  obtain ⟨⟨R₁, R₂⟩, hR⟩ := eventually_atTop.1 h
  refine ⟨max R₁ R₂, fun n m hn hm => hR (n, m) ⟨?_, ?_⟩⟩
  · exact le_trans (le_max_left _ _) hn
  · exact le_trans (le_max_right _ _) hm

lemma liminf_tabFrac_mem {S : Set (ℕ × ℕ)} {J : ℕ} (F : ℕ → Fin J → ℕ × ℕ) :
    0 ≤ liminf (fun i => tabFrac S (unionRect (F i))) atTop ∧
      liminf (fun i => tabFrac S (unionRect (F i))) atTop ≤ 1 := by
  constructor
  · exact le_liminf_of_le (isCoboundedUnder_ge_of_le _ (fun i => tabFrac_le_one S _))
      (Eventually.of_forall (fun i => tabFrac_nonneg S _))
  · exact liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall
      (fun i => tabFrac_le_one S _))) (isBoundedUnder_of ⟨0, fun i => tabFrac_nonneg S _⟩)

lemma tabValues_nonempty (S : Set (ℕ × ℕ)) : (tabValues S).Nonempty := by
  refine ⟨_, 1, one_pos, fun i _ => (i, i), fun j => ?_, rfl⟩
  exact tendsto_atTop_atTop.2 (fun b => ⟨max b.1 b.2, fun i hi =>
    ⟨le_trans (le_max_left _ _) hi, le_trans (le_max_right _ _) hi⟩⟩)

lemma tabValues_bdd (S : Set (ℕ × ℕ)) : BddBelow (tabValues S) := by
  refine ⟨0, fun y hy => ?_⟩
  obtain ⟨J, -, F, -, rfl⟩ := hy
  exact (liminf_tabFrac_mem F).1

lemma tabValues_mem {S : Set (ℕ × ℕ)} {y : ℝ} (hy : y ∈ tabValues S) : 0 ≤ y ∧ y ≤ 1 := by
  obtain ⟨J, -, F, -, rfl⟩ := hy
  exact liminf_tabFrac_mem F

lemma tabDensity_nonneg (S : Set (ℕ × ℕ)) : 0 ≤ tabDensity S :=
  le_csInf (tabValues_nonempty S) (fun _ hy => (tabValues_mem hy).1)

lemma tabDensity_le_one (S : Set (ℕ × ℕ)) : tabDensity S ≤ 1 := by
  obtain ⟨y, hy⟩ := tabValues_nonempty S
  exact (csInf_le (tabValues_bdd S) hy).trans (tabValues_mem hy).2

/-- Bulinski's Lemma 3.4 (one direction): unions of `J` anchored rectangles with all
sides large have occupied fraction close to at least the tableau density. -/
lemma tab_uniform {S : Set (ℕ × ℕ)} {J : ℕ} (hJ : 0 < J) {b : ℝ} (hb : b < tabDensity S) :
    ∃ R : ℕ, ∀ F : Fin J → ℕ × ℕ, (∀ j, R ≤ (F j).1 ∧ R ≤ (F j).2) →
      b < tabFrac S (unionRect F) := by
  by_contra h
  simp only [not_exists, not_forall, not_lt] at h
  choose G hG hGb using h
  have hseq : IsTabSeq G := by
    intro j
    exact tendsto_atTop_atTop.2 (fun c => ⟨max c.1 c.2, fun i hi =>
      ⟨le_trans (le_trans (le_max_left _ _) hi) (hG i j).1,
       le_trans (le_trans (le_max_right _ _) hi) (hG i j).2⟩⟩)
  have hy : liminf (fun i => tabFrac S (unionRect (G i))) atTop ∈ tabValues S :=
    ⟨J, hJ, G, hseq, rfl⟩
  have h1 : liminf (fun i => tabFrac S (unionRect (G i))) atTop ≤ b :=
    liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall hGb))
      (isBoundedUnder_of ⟨0, fun i => tabFrac_nonneg S _⟩)
  have h2 := csInf_le (tabValues_bdd S) hy
  unfold tabDensity at hb
  linarith

/-! ### The comparison function `φ_c(t) = (1-t)(1 + log c) + t log t` -/

/-- `φ_c(t) = (1-t)(1 + log c) + t log t`. -/
def phi (c t : ℝ) : ℝ := (1 - t) * (1 + Real.log c) + t * Real.log t

lemma phi_continuous (c : ℝ) : Continuous (phi c) := by
  unfold phi
  exact ((continuous_const.sub continuous_id).mul continuous_const).add Real.continuous_mul_log

lemma phi_anti {c t₁ t₂ : ℝ} (hc : 1 ≤ c) (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h1 : t₂ ≤ 1) :
    phi c t₂ ≤ phi c t₁ := by
  unfold phi
  have hlc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hl2 : Real.log t₂ ≤ 0 := Real.log_nonpos (by linarith) h1
  have key : t₂ * Real.log t₂ - t₁ * Real.log t₁ ≤ (t₂ - t₁) * (1 + Real.log c) := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      have : t₂ * Real.log t₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hl2
      have : 0 ≤ t₂ * (1 + Real.log c) := mul_nonneg (by linarith) (by linarith)
      simp only [zero_mul, sub_zero, sub_zero]
      linarith
    · have ht2 : 0 < t₂ := lt_of_lt_of_le h h12
      have hdiv : Real.log t₂ - Real.log t₁ ≤ t₂ / t₁ - 1 := by
        rw [← Real.log_div ht2.ne' h.ne']
        exact Real.log_le_sub_one_of_pos (div_pos ht2 h)
      have e : t₂ * Real.log t₂ - t₁ * Real.log t₁ =
          t₁ * (Real.log t₂ - Real.log t₁) + (t₂ - t₁) * Real.log t₂ := by ring
      have e2 : t₁ * (t₂ / t₁ - 1) = t₂ - t₁ := by field_simp
      have i1 : t₁ * (Real.log t₂ - Real.log t₁) ≤ t₂ - t₁ := by
        rw [← e2]; exact mul_le_mul_of_nonneg_left hdiv h.le
      have i2 : (t₂ - t₁) * Real.log t₂ ≤ (t₂ - t₁) * Real.log c :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [e]; linarith
  nlinarith

lemma phi_le_of_right {c t K : ℝ} (ht : t < 1)
    (h : ∀ η, 0 < η → η < 1 - t → phi c (t + η) ≤ K) : phi c t ≤ K := by
  have hT : Tendsto (fun η => phi c (t + η)) (𝓝[>] 0) (𝓝 (phi c t)) := by
    have hc : Continuous (fun η : ℝ => phi c (t + η)) :=
      (phi_continuous c).comp (continuous_const.add continuous_id)
    have := hc.tendsto 0
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hT ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - t by linarith)] with η hη
  exact h η hη.1 hη.2

/-- Optimizing `c` in `φ_c(t) ≤ (1-a)c` gives `a ≤ H(t)` for `0 < t < 1`. -/
lemma le_H_of_phi {a t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hK : ∀ c, 1 ≤ c → phi c t ≤ (1 - a) * c) : a ≤ 1 - (1 - t) * t ^ (t / (1 - t)) := by
  have hlog : Real.log t < 0 := Real.log_neg ht0 ht1
  set e : ℝ := -(t * Real.log t) / (1 - t) with he
  have he0 : 0 ≤ e := by
    rw [he]; apply div_nonneg _ (by linarith)
    have : t * Real.log t < 0 := mul_neg_of_pos_of_neg ht0 hlog
    linarith
  have hb := hK (Real.exp e) (Real.one_le_exp he0)
  unfold phi at hb
  rw [Real.log_exp] at hb
  have hlhs : (1 - t) * (1 + e) + t * Real.log t = 1 - t := by
    rw [he]; field_simp; ring
  rw [hlhs] at hb
  have hpow : t ^ (t / (1 - t)) * Real.exp e = 1 := by
    rw [Real.rpow_def_of_pos ht0, ← Real.exp_add, he]
    have : Real.log t * (t / (1 - t)) + -(t * Real.log t) / (1 - t) = 0 := by
      field_simp; ring
    rw [this, Real.exp_zero]
  have hp0 : 0 ≤ t ^ (t / (1 - t)) := Real.rpow_nonneg ht0.le _
  have := mul_le_mul_of_nonneg_right hb hp0
  have e2 : (1 - a) * Real.exp e * t ^ (t / (1 - t)) = 1 - a := by
    rw [mul_assoc, mul_comm (Real.exp e), hpow, mul_one]
  rw [e2] at this
  linarith

/-! ### Theorem 2, infinite version -/

lemma unionRect_mem_tableaux {J : ℕ} (hJ : 0 < J) (F : Fin J → ℕ × ℕ)
    (hF : ∀ j, 1 ≤ (F j).1 ∧ 1 ≤ (F j).2) :
    unionRect F ∈ tableaux (∑ j, (F j).1) (∑ j, (F j).2) := by
  simp only [tableaux, mem_filter, mem_powerset]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [unionRect, mem_biUnion, mem_univ, true_and] at hz
    obtain ⟨j, hj⟩ := hz
    rw [mem_rect] at hj ⊢
    have h1 : (F j).1 ≤ ∑ j, (F j).1 :=
      single_le_sum (f := fun j => (F j).1) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have h2 : (F j).2 ≤ ∑ j, (F j).2 :=
      single_le_sum (f := fun j => (F j).2) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  · refine ⟨(0, 0), mem_biUnion.2 ⟨⟨0, hJ⟩, mem_univ _, mem_rect.2 ⟨?_, ?_⟩⟩⟩
    · have := (hF ⟨0, hJ⟩).1; simp only; omega
    · have := (hF ⟨0, hJ⟩).2; simp only; omega
  · intro a b hba ha
    simp only [mem_coe, unionRect, mem_biUnion, mem_univ, true_and] at ha ⊢
    obtain ⟨j, hj⟩ := ha
    exact ⟨j, rect_lower _ _ hba hj⟩

/-- The strips `{z : z.1 < L or z.2 < L}`. -/
def strip (L : ℕ) : Set (ℕ × ℕ) := {z | z.1 < L ∨ z.2 < L}

lemma count_union_le (S T : Set (ℕ × ℕ)) (D : Finset (ℕ × ℕ)) :
    count (S ∪ T) D ≤ count S D + count T D := by
  unfold count
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  rw [mem_cfilter] at hz
  rw [mem_union, mem_cfilter, mem_cfilter]
  rcases hz.2 with h | h
  · exact Or.inl ⟨hz.1, h⟩
  · exact Or.inr ⟨hz.1, h⟩

lemma count_mono {S T : Set (ℕ × ℕ)} (h : S ⊆ T) (D : Finset (ℕ × ℕ)) :
    count S D ≤ count T D := by
  unfold count
  exact card_le_card (fun z hz => by
    rw [mem_filter] at hz ⊢; exact ⟨hz.1, h hz.2⟩)

lemma count_strip_rect (L n m : ℕ) : count (strip L) (rect n m) ≤ L * m + n * L := by
  have hsub : (rect n m).filter (· ∈ strip L) ⊆ (range L ×ˢ range m) ∪ (range n ×ˢ range L) := by
    intro z hz
    rw [mem_cfilter, mem_rect] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    simp only [strip, Set.mem_ofPred_eq] at h3
    simp only [mem_union, mem_product, mem_range]
    omega
  unfold count
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  simp

lemma count_unionRect_le (T : Set (ℕ × ℕ)) {J : ℕ} (F : Fin J → ℕ × ℕ) :
    count T (unionRect F) ≤ ∑ j, count T (rect (F j).1 (F j).2) := by
  unfold count unionRect
  rw [filter_biUnion]
  exact card_biUnion_le

lemma card_unionRect_ge {J : ℕ} (F : Fin J → ℕ × ℕ) (j : Fin J) :
    (F j).1 * (F j).2 ≤ (unionRect F).card := by
  have h : rect (F j).1 (F j).2 ⊆ unionRect F :=
    fun z hz => mem_biUnion.2 ⟨j, mem_univ _, hz⟩
  have := card_le_card h
  simpa [rect] using this

lemma finRect_strip {S : Set (ℕ × ℕ)} {a : ℝ} (ha1 : a ≤ 1) {L : ℕ}
    (hL : ∀ n m : ℕ, L ≤ n → L ≤ m → a < ratioR S (n, m)) (N M : ℕ) :
    a ≤ finRectDensity N M (S ∪ strip L) := by
  apply le_inf'
  intro p hp
  have hp' : (1 ≤ p.1 ∧ p.1 ≤ N + 1) ∧ (1 ≤ p.2 ∧ p.2 ≤ M + 1) := by
    simpa [rectIdx, mem_product, mem_Icc] using hp
  have hpos : (0 : ℝ) < (p.1 : ℝ) * p.2 := by
    have : (0 : ℝ) < p.1 := by exact_mod_cast hp'.1.1
    have : (0 : ℝ) < p.2 := by exact_mod_cast hp'.2.1
    positivity
  by_cases hbig : L ≤ p.1 ∧ L ≤ p.2
  · have h1 := hL p.1 p.2 hbig.1 hbig.2
    have h2 : (count S (rect p.1 p.2) : ℝ) ≤ count (S ∪ strip L) (rect p.1 p.2) := by
      exact_mod_cast count_mono Set.subset_union_left _
    exact h1.le.trans (div_le_div_of_nonneg_right h2 hpos.le)
  · have hall : count (S ∪ strip L) (rect p.1 p.2) = p.1 * p.2 := by
      have hc : (rect p.1 p.2).card = p.1 * p.2 := by simp [rect]
      apply le_antisymm
      · rw [← hc]; exact count_le_card _ _
      · rw [← hc]
        unfold count
        apply card_le_card
        intro z hz
        refine mem_cfilter.2 ⟨hz, ?_⟩
        rw [mem_rect] at hz
        right
        simp only [strip, Set.mem_ofPred_eq]
        omega
    rw [hall]
    push_cast
    rw [div_self hpos.ne']
    exact ha1

lemma phi_one (c : ℝ) : phi c 1 = 0 := by simp [phi]

/-- For every tableau sequence, `φ_c(y) ≤ (1-a)c` for its liminf `y`, whenever
`a < d_R(S)` and `c ≥ 1`. -/
lemma phi_bound_tab {S : Set (ℕ × ℕ)} {a c : ℝ} (ha : a < rectDensity S) (hc : 1 ≤ c)
    {y : ℝ} (hy : y ∈ tabValues S) : phi c y ≤ (1 - a) * c := by
  have ha1 : a ≤ 1 := (ha.trans_le (rectDensity_le_one S)).le
  have hK0 : 0 ≤ (1 - a) * c := mul_nonneg (by linarith) (by linarith)
  obtain ⟨hy0, hy1⟩ := tabValues_mem hy
  rcases hy1.lt_or_eq with hy1 | hy1
  swap
  · rw [hy1, phi_one]; exact hK0
  obtain ⟨J, hJ, F, hF, rfl⟩ := hy
  obtain ⟨L, hL⟩ := rectDensity_eventually ha
  set S' := S ∪ strip L with hS'
  have h1 : ∀ i, (∀ j, 1 ≤ (F i j).1 ∧ 1 ≤ (F i j).2) →
      phi c (tabFrac S' (unionRect (F i))) ≤ (1 - a) * c := by
    intro i hi
    have hD := unionRect_mem_tableaux hJ (F i) hi
    have hb := tab_bound S' hD hc
    have hα' := finRect_strip ha1 hL (∑ j, (F i j).1) (∑ j, (F i j).2)
    unfold phi tabFrac
    have : (1 - finRectDensity (∑ j, (F i j).1) (∑ j, (F i j).2) S') * c ≤ (1 - a) * c :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h2 : ∀ i, (∀ j, 1 ≤ (F i j).1 ∧ 1 ≤ (F i j).2) →
      tabFrac S' (unionRect (F i)) ≤ tabFrac S (unionRect (F i)) +
        ∑ j, (L : ℝ) * ((F i j).1 + (F i j).2) / ((F i j).1 * (F i j).2) := by
    intro i hi
    have hne : (unionRect (F i)).Nonempty := by
      have := unionRect_mem_tableaux hJ (F i) hi
      simp only [tableaux, mem_filter] at this; exact this.2.1
    have hDc : (0 : ℝ) < (unionRect (F i)).card := by exact_mod_cast hne.card_pos
    have c1 := count_union_le S (strip L) (unionRect (F i))
    have c2 := count_unionRect_le (strip L) (F i)
    have c3 : ∀ j, (count (strip L) (rect (F i j).1 (F i j).2) : ℝ) ≤
        (L : ℝ) * ((F i j).1 + (F i j).2) := by
      intro j
      have := count_strip_rect L (F i j).1 (F i j).2
      have : (count (strip L) (rect (F i j).1 (F i j).2) : ℝ) ≤
          ((L * (F i j).2 + (F i j).1 * L : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    unfold tabFrac
    have hsum : (count S' (unionRect (F i)) : ℝ) ≤ count S (unionRect (F i)) +
        ∑ j, (L : ℝ) * ((F i j).1 + (F i j).2) := by
      have : (count S' (unionRect (F i)) : ℝ) ≤ count S (unionRect (F i)) +
          ∑ j, (count (strip L) (rect (F i j).1 (F i j).2) : ℝ) := by
        have := c1.trans (Nat.add_le_add_left c2 _)
        exact_mod_cast this
      exact this.trans (by linarith [sum_le_sum (fun j (_ : j ∈ univ) => c3 j)])
    have hterm : ∀ j, (L : ℝ) * ((F i j).1 + (F i j).2) / (unionRect (F i)).card ≤
        (L : ℝ) * ((F i j).1 + (F i j).2) / ((F i j).1 * (F i j).2) := by
      intro j
      have hpos : (0 : ℝ) < ((F i j).1 : ℝ) * (F i j).2 := by
        have : (0 : ℝ) < (F i j).1 := by exact_mod_cast (hi j).1
        have : (0 : ℝ) < (F i j).2 := by exact_mod_cast (hi j).2
        positivity
      apply div_le_div_of_nonneg_left (by positivity) hpos
      exact_mod_cast card_unionRect_ge (F i) j
    calc (count S' (unionRect (F i)) : ℝ) / (unionRect (F i)).card
        ≤ (count S (unionRect (F i)) + ∑ j, (L : ℝ) * ((F i j).1 + (F i j).2)) /
            (unionRect (F i)).card := div_le_div_of_nonneg_right hsum hDc.le
      _ = (count S (unionRect (F i)) : ℝ) / (unionRect (F i)).card +
            ∑ j, (L : ℝ) * ((F i j).1 + (F i j).2) / (unionRect (F i)).card := by
          rw [add_div, sum_div]
      _ ≤ _ := by linarith [sum_le_sum (fun j (_ : j ∈ univ) => hterm j)]
  have h3 : ∀ η, 0 < η → ∀ᶠ i in atTop, (∀ j, 1 ≤ (F i j).1 ∧ 1 ≤ (F i j).2) ∧
      ∑ j, (L : ℝ) * ((F i j).1 + (F i j).2) / ((F i j).1 * (F i j).2) < η := by
    intro η hη
    set R : ℕ := ⌈2 * J * L / η⌉₊ + 1 with hR
    have hR1 : 1 ≤ R := by omega
    have hRr : 2 * (J : ℝ) * L / η < R := by
      rw [hR]; push_cast; linarith [Nat.le_ceil (2 * (J : ℝ) * L / η)]
    have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
    have hev : ∀ᶠ i in atTop, ∀ j, (R, R) ≤ F i j :=
      eventually_all.2 (fun j => (hF j).eventually (eventually_ge_atTop (R, R)))
    filter_upwards [hev] with i hi
    have hside : ∀ j, R ≤ (F i j).1 ∧ R ≤ (F i j).2 := fun j => hi j
    refine ⟨fun j => ⟨le_trans hR1 (hside j).1, le_trans hR1 (hside j).2⟩, ?_⟩
    have hterm : ∀ j, (L : ℝ) * ((F i j).1 + (F i j).2) / ((F i j).1 * (F i j).2) ≤
        2 * L / R := by
      intro j
      have hn : (R : ℝ) ≤ (F i j).1 := by exact_mod_cast (hside j).1
      have hm : (R : ℝ) ≤ (F i j).2 := by exact_mod_cast (hside j).2
      have hn0 : (0 : ℝ) < (F i j).1 := lt_of_lt_of_le hRpos hn
      have hm0 : (0 : ℝ) < (F i j).2 := lt_of_lt_of_le hRpos hm
      have e : (L : ℝ) * ((F i j).1 + (F i j).2) / ((F i j).1 * (F i j).2) =
          L / (F i j).2 + L / (F i j).1 := by field_simp
      rw [e]
      have : (L : ℝ) / (F i j).2 ≤ L / R := div_le_div_of_nonneg_left (by positivity) hRpos hm
      have : (L : ℝ) / (F i j).1 ≤ L / R := div_le_div_of_nonneg_left (by positivity) hRpos hn
      have : (2 : ℝ) * L / R = L / R + L / R := by ring
      linarith
    calc ∑ j, (L : ℝ) * ((F i j).1 + (F i j).2) / ((F i j).1 * (F i j).2)
        ≤ ∑ _j : Fin J, 2 * (L : ℝ) / R := sum_le_sum (fun j _ => hterm j)
      _ = J * (2 * L / R) := by simp
      _ < η := by
          have : 2 * (J : ℝ) * L < R * η := by
            rw [div_lt_iff₀ hη] at hRr; linarith
          rw [show (J : ℝ) * (2 * L / R) = 2 * J * L / R by ring, div_lt_iff₀ hRpos]
          linarith
  apply phi_le_of_right hy1
  intro η hη hη1
  have hfr := frequently_lt_of_liminf_lt
    (isCoboundedUnder_ge_of_le _ (fun i => tabFrac_le_one S (unionRect (F i))))
    (show liminf (fun i => tabFrac S (unionRect (F i))) atTop <
      liminf (fun i => tabFrac S (unionRect (F i))) atTop + η / 2 by linarith)
  obtain ⟨i, hi1, hi2, hi3⟩ := (hfr.and_eventually (h3 (η / 2) (by linarith))).exists
  have hb := h1 i hi2
  have ht' := h2 i hi2
  refine (phi_anti hc (tabFrac_nonneg _ _) (by linarith) (by linarith)).trans hb

lemma phi_bound_s {S : Set (ℕ × ℕ)} {a c : ℝ} (ha : a < rectDensity S) (hc : 1 ≤ c) :
    phi c (tabDensity S) ≤ (1 - a) * c := by
  have ha1 : a ≤ 1 := (ha.trans_le (rectDensity_le_one S)).le
  have hs1 := tabDensity_le_one S
  rcases hs1.lt_or_eq with hs1 | hs1
  · apply phi_le_of_right hs1
    intro η hη hη1
    obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt (tabValues_nonempty S)
      (show tabDensity S < tabDensity S + η by linarith)
    exact (phi_anti hc (tabValues_mem hy).1 hylt.le (by linarith)).trans (phi_bound_tab ha hc hy)
  · rw [hs1, phi_one]
    exact mul_nonneg (by linarith) (by linarith)

/-- **Theorem 2 (sharp comparison), infinite version: the inequality.**
`d_R(A) ≤ H(d_T(A))` with `H(t) = 1 - (1-t) t^{t/(1-t)}`. -/
theorem infinite_comparison (S : Set (ℕ × ℕ)) : rectDensity S ≤ Hfun (tabDensity S) := by
  unfold Hfun
  split_ifs with h0 h1
  · have hs : tabDensity S = 0 := le_antisymm h0 (tabDensity_nonneg S)
    by_contra hpos
    rw [not_le] at hpos
    have := phi_bound_s (S := S) (a := rectDensity S / 2) (by linarith) (le_refl 1)
    rw [hs] at this
    simp [phi] at this
    linarith
  · exact rectDensity_le_one S
  · rw [not_le] at h0 h1
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨a, ha1, ha2⟩ := exists_between hlt
    have := le_H_of_phi h0 h1 (fun c hc => phi_bound_s ha2 hc)
    linarith

/-! ### Theorem 1, infinite version: the per-rectangle cut interface -/

/-- The cut lemma on a single rectangle `Q(n,m)`, with the two cut values left as
hypotheses. -/
theorem rect_cut (hPl : TruncatedPlunnecke) {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {A B : Set (ℕ × ℕ)} (hB : (0 : ℕ × ℕ) ∈ B) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u e₁ e₂ m₁ m₂ : ℝ} (hu : 0 < u) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hℓ : ∀ z : ℝ, 0 ≤ z → e₁ * min z 1 + e₂ * min z u ≤ z ^ ((r : ℝ) / k))
    (h1 : ∀ X ⊆ (rect n m).filter (· ∈ A),
      m₁ ≤ ((X + fsum ((rect n m).filter (· ∈ B)) k).filter (· ∈ rect n m)).card +
        (((rect n m).filter (· ∈ A) \ X).card : ℝ))
    (h2 : ∀ X ⊆ (rect n m).filter (· ∈ A),
      m₂ ≤ ((X + fsum ((rect n m).filter (· ∈ B)) k).filter (· ∈ rect n m)).card +
        u * (((rect n m).filter (· ∈ A) \ X).card : ℝ)) :
    e₁ * m₁ + e₂ * m₂ ≤ count (A + iterSum B r) (rect n m) := by
  have hk : 1 ≤ k := le_trans hr hrk
  set Q := rect n m with hQ
  set P := Q.filter (· ∈ A) with hP
  set F := Q.filter (· ∈ B) with hF
  obtain ⟨E, hE⟩ : ∃ E, E = (P + fsum F k) \ Q := ⟨_, rfl⟩
  have hQl : IsLowerSet (Q : Set (ℕ × ℕ)) := rect_lower n m
  have hF0 : (0 : ℕ × ℕ) ∈ F :=
    mem_filter.2 ⟨mem_rect.2 ⟨show 0 < n by omega, show 0 < m by omega⟩, hB⟩
  have htr : ∀ X ⊆ P, ∀ j, 1 ≤ j → j ≤ k →
      trunc F E X j = (X + fsum F j).filter (· ∈ Q) := by
    intro X hX j hj1 hjk
    ext z
    simp only [trunc, Finset.mem_sdiff, mem_filter]
    constructor
    · rintro ⟨hz, hzE⟩
      refine ⟨hz, ?_⟩
      by_contra hzQ
      apply hzE
      refine mem_add.2 ⟨z, ?_, 0, zero_mem_fsum hF0 _, add_zero z⟩
      rw [hE, Finset.mem_sdiff]
      exact ⟨add_subset_add hX (fsum_mono hF0 hjk) hz, hzQ⟩
    · rintro ⟨hz, hzQ⟩
      refine ⟨hz, ?_⟩
      intro hzE
      obtain ⟨e, he, g, -, rfl⟩ := mem_add.1 hzE
      rw [hE] at he
      exact (Finset.mem_sdiff.1 he).2 (hQl (le_add_right' e g) hzQ)
  have hcount : (count (A + iterSum B r) Q : ℝ) = (trunc F E P r).card := by
    rw [htr P (subset_refl _) r hr hrk]
    unfold count
    congr 2
    ext z
    simp only [mem_filter]
    constructor
    · rintro ⟨hzQ, hz⟩
      exact ⟨(mem_add_fsum_iff hQl A B r hzQ).2 hz, hzQ⟩
    · rintro ⟨hz, hzQ⟩
      exact ⟨hzQ, (mem_add_fsum_iff hQl A B r hzQ).1 hz⟩
  have hcut := cut_lemma F hr hrk (plunnecke_nat hPl hr hrk F) one_pos hu he₁ he₂ hℓ P E
  have hm1 : m₁ ≤ mcut F E k 1 P := by
    apply le_inf'
    intro X hX
    rw [mem_powerset] at hX
    unfold cutval
    rw [htr X hX k hk le_rfl, one_mul]
    exact h1 X hX
  have hm2 : m₂ ≤ mcut F E k u P := by
    apply le_inf'
    intro X hX
    rw [mem_powerset] at hX
    unfold cutval
    rw [htr X hX k hk le_rfl]
    exact h2 X hX
  rw [hcount]
  nlinarith [mul_le_mul_of_nonneg_left hm1 he₁, mul_le_mul_of_nonneg_left hm2 he₂]

/-- **Strip covering with losses.** As `strip_bound`, but only strips with both sides at
least `R₀` are assumed covered; each other strip costs at most `R₀ (n + m)`. -/
theorem strip_bound_loss (K : Finset (ℕ × ℕ)) (n m : ℕ) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (R₀ : ℕ)
    (hK : ∀ w h, R₀ ≤ w → w ≤ n → R₀ ≤ h → h ≤ m →
      β * ((w : ℝ) * h) ≤ ((rect w h).filter (· ∈ K)).card) :
    ∀ n', n' ≤ n → ∀ X ⊆ rect n' m,
      β * (up n' m X).card ≤ ((X + K).filter (· ∈ rect n' m)).card +
        (X.card : ℝ) * (R₀ * ((n : ℝ) + m)) := by
  intro n'
  induction n' using Nat.strong_induction_on with
  | _ n' ih =>
  intro hn' X hX
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp [up]
  obtain ⟨x, hxX, hxmin⟩ := exists_min_image X (fun y : ℕ × ℕ => y.2) hXne
  have hxr := mem_rect.1 (hX hxX)
  set X' := X.filter (fun y => y.1 < x.1) with hX'
  have hX'sub : X' ⊆ rect x.1 m := by
    intro y hy
    rw [hX', mem_filter] at hy
    exact mem_rect.2 ⟨hy.2, (mem_rect.1 (hX hy.1)).2⟩
  have hX'card : X'.card + 1 ≤ X.card := by
    have hss : X' ⊂ X := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      have := h hxX
      rw [hX', mem_filter] at this
      exact lt_irrefl _ this.2
    exact card_lt_card hss
  have hIH := ih x.1 hxr.1 (by omega) X' hX'sub
  set w := n' - x.1 with hw
  set h := m - x.2 with hh
  set R := (rect w h).image (fun y => x + y) with hR
  have hRcard : R.card = w * h := by
    rw [hR, card_image_of_injective _ (add_right_injective x)]
    simp [rect]
  have hup : up n' m X ⊆ up x.1 m X' ∪ R := by
    intro z hz
    simp only [up, mem_filter] at hz
    obtain ⟨hzr, y, hyX, hyz⟩ := hz
    have hzr' := mem_rect.1 hzr
    rw [mem_union]
    by_cases hz1 : z.1 < x.1
    · left
      simp only [up, mem_filter]
      refine ⟨mem_rect.2 ⟨hz1, hzr'.2⟩, y, ?_, hyz⟩
      rw [hX', mem_filter]
      exact ⟨hyX, lt_of_le_of_lt hyz.1 hz1⟩
    · right
      have h2 : x.2 ≤ z.2 := le_trans (hxmin y hyX) hyz.2
      rw [hR, mem_image]
      refine ⟨(z.1 - x.1, z.2 - x.2), mem_rect.2 ⟨by omega, by omega⟩, ?_⟩
      ext <;> simp <;> omega
  set S₁ := (X' + K).filter (· ∈ rect x.1 m) with hS₁
  set S₂ := ((rect w h).filter (· ∈ K)).image (fun y => x + y) with hS₂
  have hS : S₁ ∪ S₂ ⊆ (X + K).filter (· ∈ rect n' m) := by
    intro z hz
    rw [mem_union] at hz
    rw [mem_filter]
    rcases hz with hz | hz
    · rw [hS₁, mem_filter] at hz
      refine ⟨add_subset_add_right (filter_subset _ _) hz.1, ?_⟩
      have := mem_rect.1 hz.2
      exact mem_rect.2 ⟨by omega, this.2⟩
    · rw [hS₂, mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [mem_filter] at hy
      have hyr := mem_rect.1 hy.1
      refine ⟨mem_add.2 ⟨x, hxX, y, hy.2, rfl⟩, mem_rect.2 ⟨?_, ?_⟩⟩
      · show x.1 + y.1 < n'; omega
      · show x.2 + y.2 < m; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [hS₁, mem_filter] at hz1
    rw [hS₂, mem_image] at hz2
    obtain ⟨y, -, rfl⟩ := hz2
    have := (mem_rect.1 hz1.2).1
    simp at this
  have hS₂card : S₂.card = ((rect w h).filter (· ∈ K)).card := by
    rw [hS₂, card_image_of_injective _ (add_right_injective x)]
  have hstrip : β * ((w : ℝ) * h) ≤ ((rect w h).filter (· ∈ K)).card + R₀ * ((n : ℝ) + m) := by
    by_cases hbig : R₀ ≤ w ∧ R₀ ≤ h
    · have := hK w h hbig.1 (by omega) hbig.2 (by omega)
      have : (0 : ℝ) ≤ R₀ * ((n : ℝ) + m) := by positivity
      linarith
    · have hwh : (w : ℝ) * h ≤ R₀ * ((n : ℝ) + m) := by
        have hwn : (w : ℝ) ≤ n := by exact_mod_cast (show w ≤ n by omega)
        have hhm : (h : ℝ) ≤ m := by exact_mod_cast (show h ≤ m by omega)
        rcases not_and_or.1 hbig with hw' | hh'
        · have : (w : ℝ) ≤ R₀ := by exact_mod_cast (le_of_lt (not_le.1 hw'))
          have : (w : ℝ) * h ≤ R₀ * m := by
            apply mul_le_mul this hhm (by positivity) (by positivity)
          have : (0 : ℝ) ≤ R₀ * n := by positivity
          nlinarith
        · have : (h : ℝ) ≤ R₀ := by exact_mod_cast (le_of_lt (not_le.1 hh'))
          have : (w : ℝ) * h ≤ n * R₀ := by
            apply mul_le_mul hwn this (by positivity) (by positivity)
          have : (0 : ℝ) ≤ R₀ * m := by positivity
          nlinarith
      have : β * ((w : ℝ) * h) ≤ (w : ℝ) * h := by
        have : (0 : ℝ) ≤ (w : ℝ) * h := by positivity
        nlinarith
      have : (0 : ℝ) ≤ ((rect w h).filter (· ∈ K)).card := by positivity
      linarith
  have hc1 : ((up n' m X).card : ℝ) ≤ (up x.1 m X').card + w * h := by
    have := (card_le_card hup).trans (card_union_le _ _)
    rw [hRcard] at this
    exact_mod_cast this
  have hc2 : ((S₁.card : ℝ) + S₂.card) ≤ ((X + K).filter (· ∈ rect n' m)).card := by
    have := card_le_card hS
    rw [card_union_of_disjoint hdisj] at this
    exact_mod_cast this
  rw [hS₂card] at hc2
  have hXc : ((X'.card : ℝ) + 1) ≤ X.card := by exact_mod_cast hX'card
  have hR0 : (0 : ℝ) ≤ R₀ * ((n : ℝ) + m) := by positivity
  calc β * (up n' m X).card ≤ β * ((up x.1 m X').card + w * h) :=
        mul_le_mul_of_nonneg_left hc1 hβ0
    _ = β * (up x.1 m X').card + β * (w * h) := by ring
    _ ≤ (S₁.card + X'.card * (R₀ * ((n : ℝ) + m))) +
          (((rect w h).filter (· ∈ K)).card + R₀ * ((n : ℝ) + m)) := add_le_add hIH hstrip
    _ = (S₁.card + ((rect w h).filter (· ∈ K)).card) +
          ((X'.card : ℝ) + 1) * (R₀ * ((n : ℝ) + m)) := by ring
    _ ≤ ((X + K).filter (· ∈ rect n' m)).card + X.card * (R₀ * ((n : ℝ) + m)) := by
        apply add_le_add hc2
        exact mul_le_mul_of_nonneg_right hXc hR0

/-! ### Block approximations -/

lemma key_le_snd {n : ℕ} {x y : ℕ × ℕ} (_hx : x.1 < n)
    (h : x.2 * n + x.1 ≤ y.2 * n + y.1) (hy : y.1 < n) : x.2 ≤ y.2 := by
  by_contra hc
  rw [not_le] at hc
  have : (y.2 + 1) * n ≤ x.2 * n := Nat.mul_le_mul_right n hc
  nlinarith

lemma key_inj {n : ℕ} {x y : ℕ × ℕ} (hx : x.1 < n) (hy : y.1 < n)
    (h : x.2 * n + x.1 = y.2 * n + y.1) : x = y := by
  have h1 := key_le_snd hx h.le hy
  have h2 := key_le_snd hy h.ge hx
  have e : x.2 = y.2 := le_antisymm h1 h2
  rw [e] at h
  exact Prod.ext (by omega) e

lemma div_lt_of_lt_mul' {w0 c b : ℕ} (hw0 : 1 ≤ w0) (h : c / w0 < b) : c < b * w0 :=
  (Nat.div_lt_iff_lt_mul hw0).1 h

lemma lt_succ_block {w0 : ℕ} (hw0 : 1 ≤ w0) (c : ℕ) : c < (c / w0 + 1) * w0 := by
  have := Nat.lt_div_mul_add (a := c) hw0
  rw [add_mul, one_mul]; exact this

/-- **Block selection.** Keeping, in each of the `J` column blocks of width `w₀`, only the
lowest point of `X` loses at most `w₀ m` points of the up-closure. -/
theorem block_select (n m w0 J : ℕ) (hw0 : 1 ≤ w0) (hJ : n ≤ J * w0) (X : Finset (ℕ × ℕ))
    (hX : X ⊆ rect n m) :
    ∃ X' ⊆ X, X'.card ≤ J ∧ (up n m X).card ≤ (up n m X').card + w0 * m := by
  set key : ℕ × ℕ → ℕ := fun y => y.2 * n + y.1 with hkey
  set X' := X.filter (fun x => ∀ y ∈ X, y.1 / w0 = x.1 / w0 → key x ≤ key y) with hX'
  have hX'X : X' ⊆ X := filter_subset _ _
  refine ⟨X', hX'X, ?_, ?_⟩
  · have : X'.card ≤ (range J).card := by
      apply card_le_card_of_injOn (fun x => x.1 / w0)
      · intro x hx
        have hxr := mem_rect.1 (hX (hX'X hx))
        simp only [coe_range, Set.mem_Iio]
        exact (Nat.div_lt_iff_lt_mul hw0).2 (by linarith [hxr.1])
      · intro x hx y hy hxy
        simp only at hxy
        have hx' := (mem_filter.1 hx)
        have hy' := (mem_filter.1 hy)
        have h1 := hx'.2 y hy'.1 hxy.symm
        have h2 := hy'.2 x hx'.1 hxy
        exact key_inj (mem_rect.1 (hX hx'.1)).1 (mem_rect.1 (hX hy'.1)).1 (le_antisymm h1 h2)
    simpa using this
  · have hsub : up n m X' ⊆ up n m X := by
      intro z hz
      simp only [up, mem_filter] at hz ⊢
      obtain ⟨hzr, x, hx, hxz⟩ := hz
      exact ⟨hzr, x, hX'X hx, hxz⟩
    have hcross : ∀ z ∈ up n m X, ∀ z' ∈ rect n m, z.1 / w0 < z'.1 / w0 → z.2 ≤ z'.2 →
        z' ∈ up n m X' := by
      intro z hz z' hz' hlt hle
      simp only [up, mem_filter] at hz
      obtain ⟨-, y, hyX, hyz⟩ := hz
      obtain ⟨x', hx'mem, hx'min⟩ := exists_min_image
        (X.filter (fun x => x.1 / w0 = y.1 / w0)) key ⟨y, mem_filter.2 ⟨hyX, rfl⟩⟩
      rw [mem_filter] at hx'mem
      have hx'X' : x' ∈ X' := by
        rw [hX', mem_filter]
        exact ⟨hx'mem.1, fun y' hy' hb => hx'min y' (mem_filter.2 ⟨hy', hb.trans hx'mem.2⟩)⟩
      have h2 : x'.2 ≤ y.2 :=
        key_le_snd (mem_rect.1 (hX hx'mem.1)).1 (hx'min y (mem_filter.2 ⟨hyX, rfl⟩))
          (mem_rect.1 (hX hyX)).1
      have h1 : x'.1 < z'.1 := by
        have hb : x'.1 / w0 < z'.1 / w0 := by
          rw [hx'mem.2]; exact lt_of_le_of_lt (Nat.div_le_div_right hyz.1) hlt
        by_contra hc
        rw [not_lt] at hc
        exact absurd (Nat.div_le_div_right (c := w0) hc) (not_le.2 hb)
      simp only [up, mem_filter]
      exact ⟨hz', x', hx'X', ⟨h1.le, le_trans h2 (le_trans hyz.2 hle)⟩⟩
    have hZ : (up n m X \ up n m X').card ≤ w0 * m := by
      have : (up n m X \ up n m X').card ≤ (range w0 ×ˢ range m).card := by
        apply card_le_card_of_injOn (fun z => (z.1 % w0, z.2))
        · intro z hz
          have hz1 := Finset.mem_sdiff.1 hz
          have hzr := mem_rect.1 (filter_subset _ _ hz1.1)
          simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
          exact ⟨Nat.mod_lt _ hw0, hzr.2⟩
        · intro z hz z' hz' heq
          simp only [Prod.mk.injEq] at heq
          have hz1 := Finset.mem_sdiff.1 hz
          have hz1' := Finset.mem_sdiff.1 hz'
          rcases lt_trichotomy (z.1 / w0) (z'.1 / w0) with h | h | h
          · exact absurd (hcross z hz1.1 z' (filter_subset _ _ hz1'.1) h heq.2.le) hz1'.2
          · have e1 := Nat.div_add_mod z.1 w0
            have e2 := Nat.div_add_mod z'.1 w0
            rw [h, heq.1] at e1
            exact Prod.ext (by omega) heq.2
          · exact absurd (hcross z' hz1'.1 z (filter_subset _ _ hz1.1) h heq.2.ge) hz1.2
      simpa using this
    have := card_sdiff_add_card_eq_card hsub
    omega

lemma count_le_of_subset (S : Set (ℕ × ℕ)) {D₁ D₂ : Finset (ℕ × ℕ)} (h : D₁ ⊆ D₂) :
    count S D₁ ≤ count S D₂ := by
  unfold count
  exact card_le_card (fun z hz => mem_cfilter.2 ⟨h (mem_cfilter.1 hz).1, (mem_cfilter.1 hz).2⟩)

/-- **Lower-set approximation.** Rounding a lower set down on each of `J` column blocks of
width `w₀` and discarding thin rectangles leaves a union of at most `J` anchored
rectangles with sides at least `R₁`, at a cost of `w₀ m + J R₁ (n + m)` points. -/
theorem lower_bound_tab (A : Set (ℕ × ℕ)) {n m w0 J R₁ : ℕ} (hw0 : 1 ≤ w0)
    (hJ : n ≤ J * w0) (hn : 1 ≤ n) {s' : ℝ} (hs0 : 0 ≤ s') (hs1 : s' ≤ 1)
    (hT : ∀ (I : Finset (Fin J)), I.Nonempty → ∀ G : Fin J → ℕ × ℕ,
      (∀ b ∈ I, R₁ ≤ (G b).1 ∧ R₁ ≤ (G b).2) →
      s' * (I.biUnion (fun b => rect (G b).1 (G b).2)).card ≤
        count A (I.biUnion (fun b => rect (G b).1 (G b).2)))
    {D : Finset (ℕ × ℕ)} (hDQ : D ⊆ rect n m) (hDl : IsLowerSet (D : Set (ℕ × ℕ))) :
    s' * D.card ≤ count A D + ((w0 : ℝ) * m + J * (R₁ * ((n : ℝ) + m))) := by
  set colHt : ℕ → ℕ := fun c => ((range m).filter (fun v => (c, v) ∈ D)).card with hcolHt
  have hcol : ∀ c v, (c, v) ∈ D ↔ v < colHt c := by
    intro c v
    have hS := eq_range_of_lower ((range m).filter (fun v => (c, v) ∈ D)) (by
      intro a ha b hb
      rw [mem_filter] at ha ⊢
      exact ⟨mem_range.2 (lt_of_le_of_lt hb (mem_range.1 ha.1)),
        hDl (show (c, b) ≤ (c, a) from ⟨le_rfl, hb⟩) ha.2⟩)
    constructor
    · intro h
      have : v ∈ (range m).filter (fun v => (c, v) ∈ D) :=
        mem_filter.2 ⟨mem_range.2 (mem_rect.1 (hDQ h)).2, h⟩
      rw [hS] at this
      exact mem_range.1 this
    · intro h
      have : v ∈ range (colHt c) := mem_range.2 h
      rw [hcolHt] at this
      simp only at this
      rw [← hS] at this
      exact (mem_filter.1 this).2
  have hcolm : ∀ c, colHt c ≤ m := fun c => (card_filter_le _ _).trans (by simp)
  set cb : Fin J → ℕ := fun b => min n ((b.1 + 1) * w0) - 1 with hcb
  have hcbn : ∀ b, cb b < n := by intro b; simp only [hcb]; omega
  set G : Fin J → ℕ × ℕ := fun b => (cb b + 1, colHt (cb b)) with hG
  have hRD : ∀ b, rect (G b).1 (G b).2 ⊆ D := by
    intro b z hz
    rw [mem_rect] at hz
    have h1 : (cb b, z.2) ∈ D := (hcol _ _).2 hz.2
    have hGb : (G b).1 = cb b + 1 := rfl
    have hz1 : z.1 ≤ cb b := by have := hz.1; omega
    exact hDl (show z ≤ (cb b, z.2) from ⟨hz1, le_rfl⟩) h1
  set I := univ.filter (fun b : Fin J => R₁ ≤ (G b).1 ∧ R₁ ≤ (G b).2) with hI
  set Ic := univ.filter (fun b : Fin J => ¬ (R₁ ≤ (G b).1 ∧ R₁ ≤ (G b).2)) with hIc
  set Dbig := I.biUnion (fun b => rect (G b).1 (G b).2) with hDbig
  set Dsmall := Ic.biUnion (fun b => rect (G b).1 (G b).2) with hDsmall
  set Z := D.filter (fun z => ∀ b, z ∉ rect (G b).1 (G b).2) with hZ
  have hcover : D ⊆ Dbig ∪ Dsmall ∪ Z := by
    intro z hz
    by_cases h : ∃ b, z ∈ rect (G b).1 (G b).2
    · obtain ⟨b, hb⟩ := h
      by_cases hbig : R₁ ≤ (G b).1 ∧ R₁ ≤ (G b).2
      · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl
          (mem_biUnion.2 ⟨b, mem_filter.2 ⟨mem_univ _, hbig⟩, hb⟩))))
      · exact mem_union.2 (Or.inl (mem_union.2 (Or.inr
          (mem_biUnion.2 ⟨b, mem_filter.2 ⟨mem_univ _, hbig⟩, hb⟩))))
    · push Not at h
      exact mem_union.2 (Or.inr (mem_filter.2 ⟨hz, h⟩))
  have hZcard : Z.card ≤ w0 * m := by
    have hblk : ∀ z ∈ Z, z.1 / w0 < J := by
      intro z hz
      have := mem_rect.1 (hDQ (mem_filter.1 hz).1)
      exact (Nat.div_lt_iff_lt_mul hw0).2 (by linarith [this.1])
    have hnotD : ∀ z (hz : z ∈ Z), (cb ⟨z.1 / w0, hblk z hz⟩, z.2) ∉ D := by
      intro z hz
      have hzD := (mem_filter.1 hz).1
      have hzn := (mem_rect.1 (hDQ hzD)).1
      have hlt := lt_succ_block hw0 z.1
      have hle : z.1 < cb ⟨z.1 / w0, hblk z hz⟩ + 1 := by simp only [hcb]; omega
      intro hmem
      apply (mem_filter.1 hz).2 ⟨z.1 / w0, hblk z hz⟩
      rw [mem_rect]
      exact ⟨hle, (hcol _ _).1 hmem⟩
    have hcross : ∀ z (hz : z ∈ Z), ∀ z' ∈ D, z.1 / w0 < z'.1 / w0 → z.2 = z'.2 → False := by
      intro z hz z' hz' hlt heq
      apply hnotD z hz
      have h1 : cb ⟨z.1 / w0, hblk z hz⟩ ≤ z'.1 := by
        have : (z.1 / w0 + 1) * w0 ≤ z'.1 / w0 * w0 := Nat.mul_le_mul_right _ hlt
        have := Nat.div_mul_le_self z'.1 w0
        simp only [hcb]; omega
      exact hDl (show (cb ⟨z.1 / w0, hblk z hz⟩, z.2) ≤ z' from ⟨h1, heq.le⟩) hz'
    have : Z.card ≤ (range w0 ×ˢ range m).card := by
      apply card_le_card_of_injOn (fun z => (z.1 % w0, z.2))
      · intro z hz
        have hzr := mem_rect.1 (hDQ (mem_filter.1 hz).1)
        simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
        exact ⟨Nat.mod_lt _ hw0, hzr.2⟩
      · intro z hz z' hz' heq
        simp only [Prod.mk.injEq] at heq
        rcases lt_trichotomy (z.1 / w0) (z'.1 / w0) with h | h | h
        · exact (hcross z hz z' (mem_filter.1 hz').1 h heq.2).elim
        · have e1 := Nat.div_add_mod z.1 w0
          have e2 := Nat.div_add_mod z'.1 w0
          rw [h, heq.1] at e1
          exact Prod.ext (by omega) heq.2
        · exact (hcross z' hz' z (mem_filter.1 hz).1 h heq.2.symm).elim
    simpa using this
  have hsmall : (Dsmall.card : ℝ) ≤ J * (R₁ * ((n : ℝ) + m)) := by
    have h1 : Dsmall.card ≤ ∑ b ∈ Ic, (rect (G b).1 (G b).2).card := card_biUnion_le
    have h2 : ∀ b ∈ Ic, (rect (G b).1 (G b).2).card ≤ R₁ * (n + m) := by
      intro b hb
      have hb' := (mem_filter.1 hb).2
      have hc : (rect (G b).1 (G b).2).card = (G b).1 * (G b).2 := by simp [rect]
      rw [hc]
      have hg1 : (G b).1 ≤ n := by simp only [hG]; have := hcbn b; omega
      have hg2 : (G b).2 ≤ m := hcolm _
      rcases not_and_or.1 hb' with h | h
      · rw [not_le] at h
        calc (G b).1 * (G b).2 ≤ R₁ * m := Nat.mul_le_mul h.le hg2
          _ ≤ R₁ * (n + m) := Nat.mul_le_mul_left _ (by omega)
      · rw [not_le] at h
        calc (G b).1 * (G b).2 ≤ n * R₁ := Nat.mul_le_mul hg1 h.le
          _ ≤ R₁ * (n + m) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    have h3 : ∑ b ∈ Ic, (rect (G b).1 (G b).2).card ≤ Ic.card * (R₁ * (n + m)) := by
      have := sum_le_sum h2
      simpa using this
    have h4 : Ic.card ≤ J := (card_filter_le _ _).trans (by simp)
    have h5 : Dsmall.card ≤ J * (R₁ * (n + m)) :=
      h1.trans (h3.trans (Nat.mul_le_mul_right _ h4))
    exact_mod_cast h5
  have hbig : s' * Dbig.card ≤ count A D := by
    rcases I.eq_empty_or_nonempty with hIe | hIne
    · have : Dbig = ∅ := by rw [hDbig, hIe]; simp
      rw [this, card_empty, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
    · have h1 := hT I hIne G (fun b hb => (mem_filter.1 hb).2)
      have hsubD : Dbig ⊆ D := by
        intro z hz
        obtain ⟨b, -, hb⟩ := mem_biUnion.1 hz
        exact hRD b hb
      have h2 : (count A Dbig : ℝ) ≤ count A D := by exact_mod_cast count_le_of_subset A hsubD
      exact h1.trans h2
  have hDcard : (D.card : ℝ) ≤ Dbig.card + Dsmall.card + Z.card := by
    have := (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast this
  have hZr : (Z.card : ℝ) ≤ (w0 : ℝ) * m := by
    have := (Nat.cast_le (α := ℝ)).2 hZcard
    rw [Nat.cast_mul] at this
    exact this
  have hE0 : (0 : ℝ) ≤ Dsmall.card + Z.card := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc s' * D.card ≤ s' * (Dbig.card + Dsmall.card + Z.card) :=
        mul_le_mul_of_nonneg_left hDcard hs0
    _ = s' * Dbig.card + s' * (Dsmall.card + Z.card) := by ring
    _ ≤ count A D + (Dsmall.card + Z.card) := by
        apply add_le_add hbig
        nlinarith
    _ ≤ _ := by linarith

/-- The second cut value on a single rectangle, with explicit error terms. -/
theorem m2_bound (A : Set (ℕ × ℕ)) (K : Finset (ℕ × ℕ)) {n m w0 J R₀ R₁ : ℕ} (hw0 : 1 ≤ w0)
    (hJ : n ≤ J * w0) (hn : 1 ≤ n) {β' s' L c₀ : ℝ} (hβ'0 : 0 ≤ β') (hβ'1 : β' ≤ 1)
    (hs'0 : 0 ≤ s') (hs'1 : s' ≤ 1) (hL0 : 0 ≤ L) (hc₀β : c₀ ≤ β') (hc₀L : c₀ ≤ L * s')
    (hK : ∀ w h, R₀ ≤ w → w ≤ n → R₀ ≤ h → h ≤ m →
      β' * ((w : ℝ) * h) ≤ ((rect w h).filter (· ∈ K)).card)
    (hT : ∀ (I : Finset (Fin J)), I.Nonempty → ∀ G : Fin J → ℕ × ℕ,
      (∀ b ∈ I, R₁ ≤ (G b).1 ∧ R₁ ≤ (G b).2) →
      s' * (I.biUnion (fun b => rect (G b).1 (G b).2)).card ≤
        count A (I.biUnion (fun b => rect (G b).1 (G b).2)))
    (X : Finset (ℕ × ℕ)) (hX : X ⊆ (rect n m).filter (· ∈ A)) :
    c₀ * ((n : ℝ) * m) ≤ ((X + K).filter (· ∈ rect n m)).card +
        L * (((rect n m).filter (· ∈ A) \ X).card : ℝ) +
        ((1 + L) * ((w0 : ℝ) * m) + J * ((R₀ : ℝ) + L * R₁) * ((n : ℝ) + m)) := by
  set Q := rect n m with hQ
  set P := Q.filter (· ∈ A) with hP
  have hQl : IsLowerSet (Q : Set (ℕ × ℕ)) := rect_lower n m
  have hXQ : X ⊆ Q := hX.trans (filter_subset _ _)
  obtain ⟨X', hX'X, hX'J, hupX⟩ := block_select n m w0 J hw0 hJ X hXQ
  have hstrip := strip_bound_loss K n m β' hβ'0 hβ'1 R₀ hK n le_rfl X' (hX'X.trans hXQ)
  have hX'K : (((X' + K).filter (· ∈ Q)).card : ℝ) ≤ ((X + K).filter (· ∈ Q)).card := by
    have : (X' + K).filter (· ∈ Q) ⊆ (X + K).filter (· ∈ Q) := by
      intro z hz
      rw [mem_filter] at hz ⊢
      exact ⟨add_subset_add_right hX'X hz.1, hz.2⟩
    exact_mod_cast card_le_card this
  have hQcard : Q.card = n * m := by simp [hQ, rect]
  set D := Q.filter (fun z => ¬ ∃ x ∈ X, x ≤ z) with hD
  have hsplit : ((up n m X).card : ℝ) + D.card = (n : ℝ) * m := by
    have := card_filter_add_card_filter_not (s := Q) (fun z => ∃ x ∈ X, x ≤ z)
    rw [hQcard] at this
    exact_mod_cast this
  have hPD : D.filter (· ∈ A) ⊆ P \ X := by
    intro z hz
    simp only [hD, mem_filter] at hz
    rw [Finset.mem_sdiff]
    exact ⟨mem_filter.2 ⟨hz.1.1, hz.2⟩, fun hzX => hz.1.2 ⟨z, hzX, le_rfl⟩⟩
  have hcD : (count A D : ℝ) ≤ (P \ X).card := by
    unfold count; exact_mod_cast card_le_card hPD
  have hDl : IsLowerSet (D : Set (ℕ × ℕ)) := by
    intro a b hba ha
    rw [mem_coe, hD, mem_filter] at ha ⊢
    exact ⟨hQl hba ha.1, fun ⟨x, hxX, hxb⟩ => ha.2 ⟨x, hxX, le_trans hxb hba⟩⟩
  have hlow := lower_bound_tab A hw0 hJ hn hs'0 hs'1 hT (filter_subset _ Q) hDl
  have hupX' : ((up n m X).card : ℝ) ≤ (up n m X').card + (w0 : ℝ) * m := by
    exact_mod_cast hupX
  have hX'Jr : (X'.card : ℝ) ≤ J := by exact_mod_cast hX'J
  have hU0 : (0 : ℝ) ≤ (up n m X).card := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D.card := Nat.cast_nonneg _
  have hnm0 : (0 : ℝ) ≤ (R₀ : ℝ) * ((n : ℝ) + m) := by positivity
  have hwm0 : (0 : ℝ) ≤ (w0 : ℝ) * m := by positivity
  have hR10 : (0 : ℝ) ≤ (R₁ : ℝ) * ((n : ℝ) + m) := by positivity
  -- `β' |up X| ≤ |(X+K) ∩ Q| + J R₀ (n+m) + w₀ m`
  have e1 : β' * (up n m X).card ≤ ((X + K).filter (· ∈ Q)).card +
      J * ((R₀ : ℝ) * ((n : ℝ) + m)) + (w0 : ℝ) * m := by
    have a1 : β' * (up n m X).card ≤ β' * (up n m X').card + β' * ((w0 : ℝ) * m) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hupX' hβ'0
    have a2 : (X'.card : ℝ) * ((R₀ : ℝ) * ((n : ℝ) + m)) ≤ J * ((R₀ : ℝ) * ((n : ℝ) + m)) :=
      mul_le_mul_of_nonneg_right hX'Jr hnm0
    have a3 : β' * ((w0 : ℝ) * m) ≤ (w0 : ℝ) * m := by nlinarith
    linarith
  -- `L s' |D| ≤ L |P \ X| + L (w₀ m + J R₁ (n+m))`
  have e2 : L * s' * D.card ≤ L * (P \ X).card +
      L * ((w0 : ℝ) * m + J * ((R₁ : ℝ) * ((n : ℝ) + m))) := by
    rw [mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hlow.trans (by linarith)) hL0
  have e3 : c₀ * ((n : ℝ) * m) ≤ β' * (up n m X).card + L * s' * D.card := by
    rw [← hsplit, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hc₀β hU0)
      (mul_le_mul_of_nonneg_right hc₀L hD0)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  nlinarith

/-! ### Theorem 1, infinite version: assembly -/

lemma unionRect_one (p : ℕ × ℕ) : unionRect (fun _ : Fin 1 => p) = rect p.1 p.2 := by
  simp [unionRect]

/-- `d_T(S) ≤ d_R(S)`: single rectangles are tableaux. -/
theorem tabDensity_le_rectDensity (S : Set (ℕ × ℕ)) : tabDensity S ≤ rectDensity S := by
  by_contra h
  rw [not_le] at h
  obtain ⟨b, hb1, hb2⟩ := exists_between h
  obtain ⟨R, hR⟩ := tab_uniform one_pos hb2
  have hfr : ∃ᶠ p in atTop, ratioR S p < b :=
    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le _ (fun p => ratioR_le_one S p)) hb1
  have hev : ∀ᶠ p : ℕ × ℕ in atTop, (R, R) ≤ p := eventually_ge_atTop _
  obtain ⟨p, hp1, hp2⟩ := (hfr.and_eventually hev).exists
  have := hR (fun _ => p) (fun _ => ⟨hp2.1, hp2.2⟩)
  rw [unionRect_one] at this
  have hc : ((rect p.1 p.2).card : ℝ) = (p.1 : ℝ) * p.2 := by simp [rect]
  unfold tabFrac at this
  rw [hc] at this
  unfold ratioR at hp1
  linarith

/-- Positive rectangular density forces positive tableau density (via Theorem 2). -/
theorem tabDensity_pos {S : Set (ℕ × ℕ)} (h : 0 < rectDensity S) : 0 < tabDensity S := by
  by_contra h0
  rw [not_lt] at h0
  have := infinite_comparison S
  unfold Hfun at this
  rw [ite_eq_left h0] at this
  linarith

/-- Uniform tableau bound for sub-unions of `J` anchored rectangles. -/
lemma tab_uniform_sub {S : Set (ℕ × ℕ)} {J : ℕ} (hJ : 0 < J) {b : ℝ} (hb : b < tabDensity S) :
    ∃ R₁ : ℕ, ∀ (I : Finset (Fin J)), I.Nonempty → ∀ G : Fin J → ℕ × ℕ,
      (∀ j ∈ I, R₁ ≤ (G j).1 ∧ R₁ ≤ (G j).2) →
      b * (I.biUnion (fun j => rect (G j).1 (G j).2)).card ≤
        count S (I.biUnion (fun j => rect (G j).1 (G j).2)) := by
  obtain ⟨R, hR⟩ := tab_uniform hJ hb
  refine ⟨max R 1, fun I hI G hG => ?_⟩
  obtain ⟨j₀, hj₀⟩ := hI
  set F : Fin J → ℕ × ℕ := fun j => if j ∈ I then G j else G j₀ with hF
  have hFG : ∀ j, ∃ j' ∈ I, F j = G j' := by
    intro j
    by_cases hj : j ∈ I
    · exact ⟨j, hj, by simp [hF, hj]⟩
    · exact ⟨j₀, hj₀, by simp [hF, hj]⟩
  have hU : unionRect F = I.biUnion (fun j => rect (G j).1 (G j).2) := by
    ext z
    simp only [unionRect, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨j', hj', he⟩ := hFG j
      rw [he] at hj
      exact ⟨j', hj', hj⟩
    · rintro ⟨j, hj, hz⟩
      exact ⟨j, by simp only [hF, ite_eq_left hj]; exact hz⟩
  have hside : ∀ j, R ≤ (F j).1 ∧ R ≤ (F j).2 := by
    intro j
    obtain ⟨j', hj', he⟩ := hFG j
    rw [he]
    exact ⟨le_trans (le_max_left _ _) (hG j' hj').1, le_trans (le_max_left _ _) (hG j' hj').2⟩
  have h1 := hR F hside
  rw [hU] at h1
  have hpos : 0 < (I.biUnion (fun j => rect (G j).1 (G j).2)).card := by
    apply card_pos.2
    refine ⟨0, mem_biUnion.2 ⟨j₀, hj₀, mem_rect.2 ⟨?_, ?_⟩⟩⟩
    · exact lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (hG j₀ hj₀).1)
    · exact lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (hG j₀ hj₀).2)
  unfold tabFrac at h1
  have hposr : (0 : ℝ) < (I.biUnion (fun j => rect (G j).1 (G j).2)).card := by
    exact_mod_cast hpos
  rw [lt_div_iff₀ hposr] at h1
  exact h1.le

/-- The error terms of `m2_bound` are at most `δ n m` for `n, m` large. -/
lemma error_le {n m J w0 : ℕ} {L δ C : ℝ} (hL0 : 0 ≤ L) (hδ : 0 < δ) (hJr0 : 0 < (J : ℝ))
    (hJδ : (1 + L) / J ≤ δ / 3) (hw0r : (w0 : ℝ) ≤ n / J + 1)
    (hnL : 3 * (1 + L) / δ ≤ (n : ℝ)) (hnC : 6 * C / δ ≤ (n : ℝ)) (hmC : 6 * C / δ ≤ (m : ℝ)) :
    (1 + L) * ((w0 : ℝ) * m) + C * ((n : ℝ) + m) ≤ δ * ((n : ℝ) * m) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hnm : (0 : ℝ) ≤ (n : ℝ) * m := by positivity
  have e1 : (1 + L) * ((w0 : ℝ) * m) ≤ (1 + L) / J * ((n : ℝ) * m) + (1 + L) * m := by
    have : (1 + L) * ((w0 : ℝ) * m) ≤ (1 + L) * (((n : ℝ) / J + 1) * m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw0r hm0) (by linarith)
    have h2 : (1 + L) * (((n : ℝ) / J + 1) * m) =
        (1 + L) / J * ((n : ℝ) * m) + (1 + L) * m := by field_simp
    linarith
  have e2 : (1 + L) / J * ((n : ℝ) * m) ≤ δ / 3 * ((n : ℝ) * m) :=
    mul_le_mul_of_nonneg_right hJδ hnm
  have e3 : (1 + L) * (m : ℝ) ≤ δ / 3 * ((n : ℝ) * m) := by
    rw [div_le_iff₀ hδ] at hnL
    have : 3 * (1 + L) * (m : ℝ) ≤ (n : ℝ) * δ * m := mul_le_mul_of_nonneg_right hnL hm0
    linarith
  have e4 : C * (n : ℝ) ≤ δ / 6 * ((n : ℝ) * m) := by
    rw [div_le_iff₀ hδ] at hmC
    have : 6 * C * (n : ℝ) ≤ (m : ℝ) * δ * n := mul_le_mul_of_nonneg_right hmC hn0
    linarith
  have e5 : C * (m : ℝ) ≤ δ / 6 * ((n : ℝ) * m) := by
    rw [div_le_iff₀ hδ] at hnC
    have : 6 * C * (m : ℝ) ≤ (n : ℝ) * δ * m := mul_le_mul_of_nonneg_right hnC hm0
    linarith
  have : C * ((n : ℝ) + m) = C * n + C * m := by ring
  linarith

/-- Final arithmetic of the asymptotic estimate. -/
lemma final_arith {α β s e₁ e₂ δ V : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (he₁1 : e₁ ≤ 1) (he₂1 : e₂ ≤ 1) (hV : 0 ≤ V) :
    (e₁ * α + e₂ * β - δ * (3 + 1 / s)) * V ≤
      e₁ * ((α - δ) * V) + e₂ * ((β - 2 * δ - δ / s) * V) := by
  have hds : 0 ≤ δ / s := div_nonneg hδ.le hs.le
  have h1 : δ * (3 + 1 / s) = 3 * δ + δ / s := by field_simp
  have a1 : e₁ * δ ≤ δ := mul_le_of_le_one_left hδ.le he₁1
  have a2 : e₂ * δ ≤ δ := mul_le_of_le_one_left hδ.le he₂1
  have a3 : e₂ * (δ / s) ≤ δ / s := mul_le_of_le_one_left hds he₂1
  have : e₁ * α + e₂ * β - δ * (3 + 1 / s) ≤ e₁ * (α - δ) + e₂ * (β - 2 * δ - δ / s) := by
    rw [h1]; linarith
  calc (e₁ * α + e₂ * β - δ * (3 + 1 / s)) * V
      ≤ (e₁ * (α - δ) + e₂ * (β - 2 * δ - δ / s)) * V := mul_le_mul_of_nonneg_right this hV
    _ = _ := by ring

/-- The asymptotic core of Theorem 1 (infinite version): for every `δ ∈ (0, s)` the
occupied fraction of `A + rB` in `Q(n,m)` is eventually at least
`e₁ α + e₂ β - δ (3 + 1/s)`. -/
theorem growth_eventually (hPl : TruncatedPlunnecke) {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {A B : Set (ℕ × ℕ)} (hB : (0 : ℕ × ℕ) ∈ B) {α β s e₁ e₂ δ : ℝ}
    (hαd : α = rectDensity A) (hβd : β = rectDensity (iterSum B k)) (hsd : s = tabDensity A)
    (hs : 0 < s) (hsβ : s < β) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he₁1 : e₁ ≤ 1) (he₂1 : e₂ ≤ 1)
    (hℓ : ∀ z : ℝ, 0 ≤ z → e₁ * min z 1 + e₂ * min z (β / s) ≤ z ^ ((r : ℝ) / k))
    (hδ : 0 < δ) (hδs : δ < s) :
    ∃ N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ n → N₀ ≤ m →
      e₁ * α + e₂ * β - δ * (3 + 1 / s) ≤ ratioR (A + iterSum B r) (n, m) := by
  set L := β / s with hLdef
  have hβ1 : β ≤ 1 := hβd ▸ rectDensity_le_one _
  have hL0 : 0 ≤ L := div_nonneg (by linarith) hs.le
  have hs1 : s ≤ 1 := hsd ▸ tabDensity_le_one _
  obtain ⟨Rα, hRα⟩ := rectDensity_eventually (S := A) (b := α - δ) (by rw [← hαd]; linarith)
  obtain ⟨Rβ, hRβ⟩ := rectDensity_eventually (S := iterSum B k) (b := β - δ)
    (by rw [← hβd]; linarith)
  set J : ℕ := ⌈3 * (1 + L) / δ⌉₊ + 1 with hJdef
  have hJpos : 0 < J := by omega
  have hJr : 3 * (1 + L) / δ ≤ (J : ℝ) := by
    have := Nat.le_ceil (3 * (1 + L) / δ)
    have h2 : ((⌈3 * (1 + L) / δ⌉₊ : ℕ) : ℝ) ≤ J := by exact_mod_cast (show _ ≤ J by omega)
    linarith
  have hJr0 : (0 : ℝ) < J := by exact_mod_cast hJpos
  have hJδ : (1 + L) / J ≤ δ / 3 := by
    rw [div_le_iff₀ hJr0]
    rw [div_le_iff₀ hδ] at hJr
    linarith
  obtain ⟨R₁, hR₁⟩ := tab_uniform_sub (S := A) hJpos (b := s - δ) (by rw [← hsd]; linarith)
  set R₀ := max Rβ 1 with hR₀def
  set C : ℝ := J * ((R₀ : ℝ) + L * R₁) with hCdef
  have hC0 : 0 ≤ C := by positivity
  set N₀ := max (max Rα R₀) (max ⌈3 * (1 + L) / δ⌉₊ ⌈6 * C / δ⌉₊) with hN₀def
  refine ⟨N₀, fun n m hn hm => ?_⟩
  have hnα : Rα ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hmα : Rα ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hn0 : R₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hm0 : R₀ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn0
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm0
  have hnL : 3 * (1 + L) / δ ≤ (n : ℝ) := by
    have := Nat.le_ceil (3 * (1 + L) / δ)
    have h2 : ((⌈3 * (1 + L) / δ⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    linarith
  have hnC : 6 * C / δ ≤ (n : ℝ) := by
    have := Nat.le_ceil (6 * C / δ)
    have h2 : ((⌈6 * C / δ⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    linarith
  have hmC : 6 * C / δ ≤ (m : ℝ) := by
    have := Nat.le_ceil (6 * C / δ)
    have h2 : ((⌈6 * C / δ⌉₊ : ℕ) : ℝ) ≤ m := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    linarith
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hnm : (0 : ℝ) < (n : ℝ) * m := by positivity
  -- block width
  set w0 := n / J + 1 with hw0def
  have hw0 : 1 ≤ w0 := le_add_self
  have hJw : n ≤ J * w0 := by
    have h := Nat.lt_div_mul_add (a := n) hJpos
    calc n ≤ n / J * J + J := h.le
      _ = J * w0 := by rw [hw0def]; ring
  have hw0r : (w0 : ℝ) ≤ n / J + 1 := by
    rw [hw0def]; push_cast
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := J)
    linarith
  -- the error term is at most `δ n m`
  have hE : (1 + L) * ((w0 : ℝ) * m) + C * ((n : ℝ) + m) ≤ δ * ((n : ℝ) * m) :=
    error_le hL0 hδ hJr0 hJδ hw0r hnL hnC hmC
  -- the cut
  set K := fsum ((rect n m).filter (· ∈ B)) k with hK
  have hQl : IsLowerSet ((rect n m : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := rect_lower n m
  have hF0 : (0 : ℕ × ℕ) ∈ (rect n m).filter (· ∈ B) :=
    mem_filter.2 ⟨mem_rect.2 ⟨show 0 < n by omega, show 0 < m by omega⟩, hB⟩
  have hPcard : (α - δ) * ((n : ℝ) * m) ≤ ((rect n m).filter (· ∈ A)).card := by
    have := (hRα n m hnα hmα).le
    unfold ratioR at this
    rw [le_div_iff₀ hnm] at this
    exact this
  have hKbd : ∀ w h, R₀ ≤ w → w ≤ n → R₀ ≤ h → h ≤ m →
      (β - δ) * ((w : ℝ) * h) ≤ ((rect w h).filter (· ∈ K)).card := by
    intro w h hw hwn hh hhm
    have hw1 : 1 ≤ w := le_trans (le_max_right _ _) hw
    have hh1 : 1 ≤ h := le_trans (le_max_right _ _) hh
    have hwhpos : (0 : ℝ) < (w : ℝ) * h := by
      have : (0 : ℝ) < w := by exact_mod_cast hw1
      have : (0 : ℝ) < h := by exact_mod_cast hh1
      positivity
    have h1 := (hRβ w h (le_trans (le_max_left _ _) hw) (le_trans (le_max_left _ _) hh)).le
    unfold ratioR at h1
    rw [le_div_iff₀ hwhpos] at h1
    have hsub : (rect w h).filter (· ∈ iterSum B k) ⊆ (rect w h).filter (· ∈ K) := by
      intro z hz
      rw [mem_filter] at hz ⊢
      have hzQ : z ∈ rect n m := by
        have := mem_rect.1 hz.1
        exact mem_rect.2 ⟨by omega, by omega⟩
      exact ⟨hz.1, (mem_fsum_iff hQl B k hzQ).2 hz.2⟩
    have h2 : (count (iterSum B k) (rect w h) : ℝ) ≤ ((rect w h).filter (· ∈ K)).card := by
      unfold count; exact_mod_cast card_le_card hsub
    simpa using h1.trans h2
  have hcut := rect_cut hPl hr hrk (A := A) (B := B) hB hn1 hm1 (u := L) (e₁ := e₁) (e₂ := e₂)
    (m₁ := (α - δ) * ((n : ℝ) * m)) (m₂ := (β - 2 * δ - δ / s) * ((n : ℝ) * m))
    (div_pos (by linarith) hs) he₁ he₂ hℓ
    (by
      intro X hX
      have hXsub : X ⊆ (X + K).filter (· ∈ rect n m) := by
        intro x hx
        exact mem_filter.2 ⟨mem_add.2 ⟨x, hx, 0, zero_mem_fsum hF0 k, add_zero x⟩,
          (mem_filter.1 (hX hx)).1⟩
      have h1 : (X.card : ℝ) ≤ ((X + K).filter (· ∈ rect n m)).card := by
        exact_mod_cast card_le_card hXsub
      have h2 : ((((rect n m).filter (· ∈ A)) \ X).card : ℝ) + X.card =
          ((rect n m).filter (· ∈ A)).card := by
        exact_mod_cast card_sdiff_add_card_eq_card hX
      linarith)
    (by
      intro X hX
      have hδs' : δ / s ≥ β * δ / s := by
        rw [ge_iff_le, div_le_div_iff_of_pos_right hs]; nlinarith
      have hmb := m2_bound A K (w0 := w0) (J := J) (R₀ := R₀) (R₁ := R₁) hw0 hJw hn1
        (β' := β - δ) (s' := s - δ) (L := L) (c₀ := β - δ - δ / s)
        (by linarith) (by linarith) (by linarith) (by linarith) hL0
        (by have : 0 ≤ δ / s := div_nonneg hδ.le hs.le; linarith)
        (by
          have : L * (s - δ) = β - β * δ / s := by rw [hLdef]; field_simp
          rw [this]; linarith)
        hKbd hR₁ X hX
      rw [← hCdef] at hmb
      have hr2 : (β - 2 * δ - δ / s) * ((n : ℝ) * m) =
          (β - δ - δ / s) * ((n : ℝ) * m) - δ * ((n : ℝ) * m) := by ring
      rw [hr2]
      linarith)
  unfold ratioR
  rw [le_div_iff₀ hnm]
  exact (final_arith hs hδ he₁1 he₂1 hnm.le).trans hcut

/-- **Theorem 1 (growth), infinite version.** Let `0 < r < k`, `q = r/k`, and
`A, B ⊆ ℕ²` with `0 ∈ B`. Write `α = d_R(A)`, `β = d_R(kB)` for the lower rectangular
densities (`liminf` over anchored rectangles `Q(n,m)` as `n, m → ∞` independently) and
`s = d_T(A)` for the lower tableau density. If `0 < α < β`, then
`d_R(A + rB) ≥ α + (β - α)/(β - s) · (s^{1-q} β^q - s) > α`.
Bulinski's truncated Plünnecke inequality enters as the hypothesis `hPl`. -/
theorem infinite_growth (hPl : TruncatedPlunnecke) (r k : ℕ) (hr : 0 < r) (hrk : r < k)
    (A B : Set (ℕ × ℕ)) (hB : (0 : ℕ × ℕ) ∈ B)
    (hα : 0 < rectDensity A) (hαβ : rectDensity A < rectDensity (iterSum B k)) :
    rectDensity A + (rectDensity (iterSum B k) - rectDensity A) /
        (rectDensity (iterSum B k) - tabDensity A) *
        (tabDensity A ^ (1 - (r : ℝ) / k) * rectDensity (iterSum B k) ^ ((r : ℝ) / k) -
          tabDensity A)
      ≤ rectDensity (A + iterSum B r) ∧
    rectDensity A <
      rectDensity A + (rectDensity (iterSum B k) - rectDensity A) /
        (rectDensity (iterSum B k) - tabDensity A) *
        (tabDensity A ^ (1 - (r : ℝ) / k) * rectDensity (iterSum B k) ^ ((r : ℝ) / k) -
          tabDensity A) := by
  set α := rectDensity A with hαdef
  set β := rectDensity (iterSum B k) with hβdef
  set s := tabDensity A with hsdef
  set q : ℝ := (r : ℝ) / k with hqdef
  have hs : 0 < s := tabDensity_pos hα
  have hsα : s ≤ α := tabDensity_le_rectDensity A
  have hβ0 : 0 < β := lt_trans hα hαβ
  have hsβ : s < β := lt_of_le_of_lt hsα hαβ
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le r) hrk)
  have hq0 : 0 < q := div_pos (by exact_mod_cast hr) hkpos
  have hq1 : q < 1 := by
    rw [hqdef, div_lt_one hkpos]; exact_mod_cast hrk
  set L := β / s with hLdef
  have hL : 1 < L := by rw [hLdef, one_lt_div hs]; exact hsβ
  set e₂ := (L ^ q - 1) / (L - 1) with he₂def
  set e₁ := 1 - e₂ with he₁def
  have hL1 : 0 < L - 1 := by linarith
  have hLq1 : 1 < L ^ q := Real.one_lt_rpow hL hq0
  have hLqL : L ^ q ≤ L := by
    have := Real.rpow_le_rpow_of_exponent_le hL.le hq1.le
    rwa [Real.rpow_one] at this
  have he₂0 : 0 < e₂ := div_pos (by linarith) hL1
  have he₂1 : e₂ ≤ 1 := by rw [he₂def, div_le_one hL1]; linarith
  have he₁0 : 0 ≤ e₁ := by rw [he₁def]; linarith
  have he₁1 : e₁ ≤ 1 := by rw [he₁def]; linarith
  have htarget : α + (β - α) / (β - s) * (s ^ (1 - q) * β ^ q - s) = e₁ * α + e₂ * β := by
    have hsq : 0 < s ^ q := Real.rpow_pos_of_pos hs q
    have h1 : s ^ (1 - q) = s / s ^ q := by rw [Real.rpow_sub hs, Real.rpow_one]
    have h2 : L ^ q = β ^ q / s ^ q := by rw [hLdef, Real.div_rpow hβ0.le hs.le]
    rw [he₁def, he₂def, h1, h2, hLdef]
    have hbs : β - s ≠ 0 := by linarith
    have hbs' : β / s - 1 ≠ 0 := by
      rw [div_sub_one hs.ne']; exact div_ne_zero hbs hs.ne'
    field_simp
    ring
  have hℓ : ∀ z : ℝ, 0 ≤ z → e₁ * min z 1 + e₂ * min z (β / s) ≤ z ^ ((r : ℝ) / k) :=
    fun z hz => chord_le_rpow hL hq0 hq1 z hz
  rw [htarget]
  constructor
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hc : (0 : ℝ) < 3 + 1 / s := by positivity
    set δ := min (s / 2) (ε / (3 + 1 / s)) with hδdef
    have hδ : 0 < δ := lt_min (by linarith) (div_pos hε hc)
    have hδs : δ < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδε : δ * (3 + 1 / s) ≤ ε := by
      have := min_le_right (s / 2) (ε / (3 + 1 / s))
      rw [← hδdef, le_div_iff₀ hc] at this
      exact this
    obtain ⟨N₀, hN₀⟩ := growth_eventually hPl (Nat.one_le_iff_ne_zero.2 hr.ne') hrk.le hB hαdef hβdef hsdef hs hsβ
      he₁0 he₂0.le he₁1 he₂1 hℓ hδ hδs
    have hlim : e₁ * α + e₂ * β - δ * (3 + 1 / s) ≤ rectDensity (A + iterSum B r) :=
      le_liminf_of_le (isCoboundedUnder_ge_of_le _ (fun p => ratioR_le_one _ p))
        (eventually_atTop.2 ⟨(N₀, N₀), fun p hp => hN₀ p.1 p.2 hp.1 hp.2⟩)
    linarith
  · rw [he₁def]
    have : 0 < e₂ * (β - α) := mul_pos he₂0 (by linarith)
    nlinarith

end Infinite

end

end BulinskiRectangularDensity

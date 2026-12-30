import Conjectures.FredericksonYepremyanOddAffine.Robust

/-!
# The Exact Kernel Lemma and sequential realizations

Section 4 of `results/frederickson-yepremyan-odd-affine/PROOF.md`: Lemma 4.2
(`lemma_4_2_a`, `lemma_4_2_b`, `lemma_4_2_b_finrank`, `lemma_4_2_c`) and Remark 4.3
(`exists_realization`, `remark_4_3`).
-/

namespace FredericksonYepremyanOddAffine

open Finset
open scoped Classical

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {κ : Type*} [Fintype κ]

/-- `W_{j}`: the span of the base vectors `u` and of all entries of the earlier tuples `Y_{j'}`,
`j' < j`. -/
def prevSpan (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V] {κ : Type*} {r l : ℕ}
    (u : κ → V) (Y : Fin r → Fin l → V) (j : Fin r) : Submodule F V :=
  Submodule.span F (Set.range u ∪ {y | ∃ j' < j, ∃ i, y = Y j' i})

/-- The combined tuple `(u_t), (y_{j,i})`. -/
def combined {r l : ℕ} (u : κ → V) (Y : Fin r → Fin l → V) : κ ⊕ (Fin r × Fin l) → V :=
  Sum.elim u fun p => Y p.1 p.2

/-- The relation `R_j : ∑ i, lam i • y_{j,i} - ∑ t, θ j t • u t = 0`. -/
def stepRel {r l : ℕ} (lam : Fin l → F) (θ : Fin r → κ → F) (j : Fin r) : κ ⊕ (Fin r × Fin l) → F :=
  Sum.elim (fun t => - θ j t) fun p => if p.1 = j then lam p.2 else 0

/-- The hypotheses (1) and (2) of Lemma 4.2, with `z_j = ∑ t, θ j t • u t`. -/
structure Realizes {r l : ℕ} (lam : Fin l → F) (u : κ → V) (θ : Fin r → κ → F)
    (Y : Fin r → Fin l → V) : Prop where
  sum : ∀ j, ∑ i, lam i • Y j i = ∑ t, θ j t • u t
  generic : ∀ j (mu : Fin l → F), (¬ ∃ c : F, mu = c • lam) → ∑ i, mu i • Y j i ∉ prevSpan F u Y j

omit [Fintype κ] in
theorem u_mem_prevSpan {r l : ℕ} (u : κ → V) (Y : Fin r → Fin l → V) (j : Fin r) (t : κ) :
    u t ∈ prevSpan F u Y j := Submodule.subset_span (Or.inl ⟨t, rfl⟩)

omit [Fintype κ] in
theorem Y_mem_prevSpan {r l : ℕ} (u : κ → V) (Y : Fin r → Fin l → V) {j j' : Fin r} (h : j' < j)
    (i : Fin l) : Y j' i ∈ prevSpan F u Y j := Submodule.subset_span (Or.inr ⟨j', h, i, rfl⟩)

/-- A coefficient vector with a zero entry and a nonzero entry is not proportional to a
fully supported one. -/
theorem not_smul_of_zero {ι : Type*} {lam mu : ι → F} (hlam : ∀ i, lam i ≠ 0) {i j : ι}
    (hi : mu i = 0) (hj : mu j ≠ 0) : ¬ ∃ c : F, mu = c • lam := by
  rintro ⟨c, rfl⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hlam, or_false] at hi
  simp [hi] at hj

/-- **Lemma 4.2 (a).** The entries of the combined tuple are pairwise distinct. -/
theorem lemma_4_2_a {r l : ℕ} (hl : 2 ≤ l) {lam : Fin l → F} (hlam : ∀ i, lam i ≠ 0) {u : κ → V}
    (hu : Function.Injective u) {θ : Fin r → κ → F} {Y : Fin r → Fin l → V}
    (hz : ∀ j, ∑ t, θ j t • u t ≠ 0) (hY : Realizes lam u θ Y) :
    Function.Injective (combined u Y) := by
  have hother : ∀ i : Fin l, ∃ i', i' ≠ i := fun i => by
    by_cases h : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
  have hnot : ∀ j i, Y j i ∉ prevSpan F u Y j := by
    intro j i
    obtain ⟨i', hi'⟩ := hother i
    have := hY.generic j (Pi.single i 1)
      (not_smul_of_zero (j := i) hlam (Pi.single_eq_of_ne hi' _) (by simp))
    simpa [Pi.single_apply, ite_smul] using this
  have hsame : ∀ j i i', Y j i = Y j i' → i = i' := by
    intro j i i' h
    by_contra hne
    have hs : ∑ t, (Pi.single i (1 : F) - Pi.single i' 1 : Fin l → F) t • Y j t = 0 := by
      simp [sub_smul, sum_sub_distrib, Pi.single_apply, ite_smul, h]
    have hc : ∃ c : F, (Pi.single i (1 : F) - Pi.single i' 1 : Fin l → F) = c • lam := by
      by_contra hc
      exact hY.generic j _ hc (by rw [hs]; exact zero_mem _)
    obtain ⟨c, hc⟩ := hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      have := congrFun hc i
      simp [Pi.single_eq_of_ne hne] at this
    refine hz j ?_
    rw [← hY.sum j]
    rw [hc] at hs
    simp only [Pi.smul_apply, smul_assoc, ← smul_sum] at hs
    exact (smul_eq_zero.1 hs).resolve_left hc0
  rintro (t | ⟨j, i⟩) (t' | ⟨j', i'⟩) h
  · exact congrArg _ (hu h)
  · change u t = Y j' i' at h
    exact absurd (h ▸ u_mem_prevSpan u Y j' t) (hnot j' i')
  · change Y j i = u t' at h
    exact absurd (h ▸ u_mem_prevSpan u Y j t') (hnot j i)
  · change Y j i = Y j' i' at h
    rcases lt_trichotomy j j' with hj | rfl | hj
    · exact absurd (h ▸ Y_mem_prevSpan u Y hj i : Y j' i' ∈ _) (hnot j' i')
    · rw [hsame j i i' h]
    · exact absurd (h ▸ Y_mem_prevSpan u Y hj i' : Y j i ∈ _) (hnot j i)

theorem sum_combined {r l : ℕ} (u : κ → V) (Y : Fin r → Fin l → V) (R : κ ⊕ (Fin r × Fin l) → F) :
    ∑ x, R x • combined u Y x =
      ∑ t, R (Sum.inl t) • u t + ∑ j, ∑ i, R (Sum.inr (j, i)) • Y j i := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem sum_stepRel {r l : ℕ} {lam : Fin l → F} {u : κ → V} {θ : Fin r → κ → F}
    {Y : Fin r → Fin l → V} (hY : Realizes lam u θ Y) (j : Fin r) :
    ∑ x, stepRel lam θ j x • combined u Y x = 0 := by
  rw [sum_combined, sum_eq_single j]
  · simp [stepRel, hY.sum j]
  · intro j' _ hj'
    simp [stepRel, hj']
  · simp

/-- Assemble a base relation and step coefficients to a relation of the combined tuple. -/
def assemble {r l : ℕ} (lam : Fin l → F) (θ : Fin r → κ → F) (α : κ → F) (c : Fin r → F) :
    κ ⊕ (Fin r × Fin l) → F :=
  Sum.elim α 0 + ∑ j, c j • stepRel lam θ j

omit [Fintype κ] in
theorem assemble_inl {r l : ℕ} (lam : Fin l → F) (θ : Fin r → κ → F) (α : κ → F) (c : Fin r → F)
    (t : κ) : assemble lam θ α c (Sum.inl t) = α t - ∑ j, c j * θ j t := by
  simp [assemble, stepRel, Finset.sum_apply, sub_eq_add_neg]

omit [Fintype κ] in
theorem assemble_inr {r l : ℕ} (lam : Fin l → F) (θ : Fin r → κ → F) (α : κ → F) (c : Fin r → F)
    (j : Fin r) (i : Fin l) : assemble lam θ α c (Sum.inr (j, i)) = c j * lam i := by
  simp [assemble, stepRel, Finset.sum_apply]

theorem sum_assemble {r l : ℕ} {lam : Fin l → F} {u : κ → V} {θ : Fin r → κ → F}
    {Y : Fin r → Fin l → V} (hY : Realizes lam u θ Y) (α : κ → F) (c : Fin r → F) :
    ∑ x, assemble lam θ α c x • combined u Y x = ∑ t, α t • u t := by
  have h : ∀ x, assemble lam θ α c x • combined u Y x = (Sum.elim α 0 : _ → F) x • combined u Y x +
      ∑ j, c j • stepRel lam θ j x • combined u Y x := by
    intro x
    simp only [assemble, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, add_smul, sum_smul, smul_assoc]
  rw [sum_congr rfl fun x _ => h x, sum_add_distrib, sum_comm]
  simp only [← smul_sum, sum_stepRel hY, smul_zero, sum_const_zero, add_zero]
  rw [sum_combined]
  simp

/-- **Lemma 4.2 (b).** Every relation of the combined tuple is, in exactly one way, a relation of the
base tuple plus a combination of `R_1, …, R_r`; explicitly `β_{j,i} = c_j lam_i` and
`α_t = α⁰_t - ∑ j, c_j θ_{j,t}`. -/
theorem lemma_4_2_b {r l : ℕ} (hl : 1 ≤ l) {lam : Fin l → F} (hlam : ∀ i, lam i ≠ 0) {u : κ → V}
    {θ : Fin r → κ → F} {Y : Fin r → Fin l → V} (hY : Realizes lam u θ Y)
    (R : κ ⊕ (Fin r × Fin l) → F) (hR : ∑ x, R x • combined u Y x = 0) :
    ∃! p : (κ → F) × (Fin r → F), ∑ t, p.1 t • u t = 0 ∧ R = Sum.elim p.1 0 + ∑ j, p.2 j • stepRel lam θ j ∧
      (∀ j i, R (Sum.inr (j, i)) = p.2 j * lam i) ∧
      ∀ t, R (Sum.inl t) = p.1 t - ∑ j, p.2 j * θ j t := by
  have hsum := hR
  rw [sum_combined] at hsum
  have hc : ∀ j : Fin r, ∃ c : F, (fun i => R (Sum.inr (j, i))) = c • lam := by
    intro j
    induction j using WellFoundedGT.induction with
    | ind j ih =>
      by_contra hcon
      refine hY.generic j _ hcon ?_
      rw [← add_sum_erase _ _ (mem_univ j)] at hsum
      have : ∑ i, R (Sum.inr (j, i)) • Y j i = - (∑ t, R (Sum.inl t) • u t +
          ∑ j' ∈ univ.erase j, ∑ i, R (Sum.inr (j', i)) • Y j' i) := by
        rw [eq_neg_iff_add_eq_zero, ← hsum]; abel
      rw [this]
      refine neg_mem (add_mem (sum_mem fun t _ => Submodule.smul_mem _ _ (u_mem_prevSpan u Y j t))
        (sum_mem fun j' hj' => ?_))
      rcases lt_or_gt_of_ne (ne_of_mem_erase hj') with h | h
      · exact sum_mem fun i _ => Submodule.smul_mem _ _ (Y_mem_prevSpan u Y h i)
      · obtain ⟨c, hc⟩ := ih j' h
        have h1 : ∑ i, R (Sum.inr (j', i)) • Y j' i = c • ∑ i, lam i • Y j' i := by
          rw [smul_sum]
          refine sum_congr rfl fun i _ => ?_
          have := congrFun hc i
          simp only [Pi.smul_apply, smul_eq_mul] at this
          rw [this, mul_smul]
        rw [h1, hY.sum j']
        exact Submodule.smul_mem _ _ (sum_mem fun t _ =>
          Submodule.smul_mem _ _ (u_mem_prevSpan u Y j t))
  choose c hc using hc
  have hc' : ∀ j i, R (Sum.inr (j, i)) = c j * lam i := fun j i => congrFun (hc j) i
  let α : κ → F := fun t => R (Sum.inl t) + ∑ j, c j * θ j t
  have hRα : R = assemble lam θ α c := by
    funext x
    rcases x with t | ⟨j, i⟩
    · rw [assemble_inl]; simp [α]
    · rw [assemble_inr, hc']
  refine ⟨(α, c), ⟨?_, hRα, hc', fun t => by simp [α]⟩, ?_⟩
  · rw [← sum_assemble hY α c, ← hRα, hR]
  · rintro ⟨α', c'⟩ ⟨-, -, h1, h2⟩
    have hcc : c' = c := by
      funext j
      have := (h1 j ⟨0, by omega⟩).symm.trans (hc' j ⟨0, by omega⟩)
      exact mul_right_cancel₀ (hlam _) this
    subst hcc
    refine Prod.ext (funext fun t => ?_) rfl
    simp only [α, h2 t, sub_add_cancel]

/-- **Lemma 4.2 (b), dimension.** The relation space of the combined tuple has dimension
`dim K₀ + r`, where `K₀` is the relation space of the base tuple. -/
theorem lemma_4_2_b_finrank {r l : ℕ} (hl : 1 ≤ l) {lam : Fin l → F} (hlam : ∀ i, lam i ≠ 0)
    {u : κ → V} {θ : Fin r → κ → F} {Y : Fin r → Fin l → V} (hY : Realizes lam u θ Y) :
    Module.finrank F (LinearMap.ker (Fintype.linearCombination F (combined u Y))) =
      Module.finrank F (LinearMap.ker (Fintype.linearCombination F u)) + r := by
  let f : (LinearMap.ker (Fintype.linearCombination F u)) × (Fin r → F) →ₗ[F]
      LinearMap.ker (Fintype.linearCombination F (combined u Y)) :=
    { toFun := fun p => ⟨assemble lam θ p.1 p.2, by
        rw [LinearMap.mem_ker, Fintype.linearCombination_apply, sum_assemble hY]
        exact p.1.2⟩
      map_add' := fun p q => by
        ext x
        rcases x with t | ⟨j, i⟩
        · simp only [Submodule.coe_add, Pi.add_apply, assemble_inl, Prod.fst_add, Prod.snd_add,
            add_mul, sum_add_distrib]
          ring
        · simp only [Submodule.coe_add, Pi.add_apply, assemble_inr, Prod.snd_add, add_mul]
      map_smul' := fun a p => by
        ext x
        rcases x with t | ⟨j, i⟩
        · simp only [Submodule.coe_smul, Pi.smul_apply, assemble_inl, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, RingHom.id_apply, mul_sub, mul_sum, mul_assoc]
        · simp only [Submodule.coe_smul, Pi.smul_apply, assemble_inr, Prod.smul_snd,
            smul_eq_mul, RingHom.id_apply, mul_assoc] }
  have hbij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨⟨α, hα⟩, c⟩ h
      have h0 : assemble lam θ α c = 0 := congrArg Subtype.val h
      have hc : c = 0 := by
        funext j
        have := congrFun h0 (Sum.inr (j, ⟨0, by omega⟩))
        rw [assemble_inr] at this
        exact (mul_eq_zero.1 this).resolve_right (hlam _)
      subst hc
      have hα0 : α = 0 := by
        funext t
        have := congrFun h0 (Sum.inl t)
        rw [assemble_inl] at this
        simpa using this
      subst hα0
      rfl
    · rintro ⟨R, hR⟩
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hR
      obtain ⟨⟨α, c⟩, ⟨h1, h2, -⟩, -⟩ := lemma_4_2_b hl hlam hY R hR
      exact ⟨(⟨α, by rwa [LinearMap.mem_ker, Fintype.linearCombination_apply]⟩, c),
        Subtype.ext h2.symm⟩
  rw [← (LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

/-- The support criterion behind circuit extraction, for an arbitrary injective family. -/
theorem isCircuit_of_relation [Fintype V] {σ : Type*} [Fintype σ] {x : σ → V}
    (hx : Function.Injective x) {R : σ → F} (hR0 : R ≠ 0) (hR : ∑ t, R t • x t = 0)
    (huniq : ∀ R' : σ → F, ∑ t, R' t • x t = 0 → (∀ t, R t = 0 → R' t = 0) → ∃ c : F, R' = c • R) :
    IsCircuit F ((univ.filter fun t => R t ≠ 0).image x) ∧
      ((univ.filter fun t => R t ≠ 0).image x).card = (univ.filter fun t => R t ≠ 0).card := by
  refine ⟨?_, card_image_of_injective _ hx⟩
  let τ := {t // R t ≠ 0}
  have hτ : Nonempty τ := by
    by_contra h
    refine hR0 (funext fun t => ?_)
    by_contra ht
    exact h ⟨⟨t, ht⟩⟩
  have himg : (univ : Finset τ).image (fun t : τ => x t) = (univ.filter fun t => R t ≠ 0).image x := by
    ext v
    simp [τ]
  rw [← himg]
  have hsum : ∀ g : σ → F, (∀ t, R t = 0 → g t = 0) → ∑ t : τ, g t • x t = ∑ t, g t • x t := by
    intro g hg
    rw [← Fintype.sum_subtype_add_sum_subtype (fun t => R t ≠ 0) fun t => g t • x t]
    have : ∑ i : {t // ¬ R t ≠ 0}, g i • x i = 0 :=
      sum_eq_zero fun i _ => by rw [hg i (not_not.1 i.2), zero_smul]
    rw [this, add_zero]
  have h0 : ∑ t : τ, (fun t : τ => R t) t • x t = 0 := by
    rw [hsum R fun _ h => h, hR]
  refine (isGenericSolution_iff_isCircuit (fun a b h => Subtype.ext (hx h)) (fun t : τ => t.2) h0).1
    ⟨h0, fun mu hmu hs => hmu ?_⟩
  let g : σ → F := fun t => if h : R t ≠ 0 then mu ⟨t, h⟩ else 0
  have hg0 : ∀ t, R t = 0 → g t = 0 := fun t ht => by simp [g, ht]
  have hgτ : ∀ t : τ, g t = mu t := fun t => by simp [g, t.2]
  obtain ⟨c, hc⟩ := huniq g (by
    rw [← hsum g hg0, ← hs]
    exact sum_congr rfl fun t _ => by rw [hgτ]) hg0
  exact ⟨c, funext fun t => by rw [← hgτ, hc]; rfl⟩

/-- **Lemma 4.2 (c), circuit extraction.** If the relations of the combined tuple that vanish on the
base indices `E` form the line spanned by `Rs ≠ 0`, then the vectors indexed by the support of `Rs`
form a circuit with `|supp Rs|` elements. -/
theorem lemma_4_2_c [Fintype V] {r l : ℕ} (hl : 2 ≤ l) {lam : Fin l → F} (hlam : ∀ i, lam i ≠ 0)
    {u : κ → V} (hu : Function.Injective u) {θ : Fin r → κ → F} {Y : Fin r → Fin l → V}
    (hz : ∀ j, ∑ t, θ j t • u t ≠ 0) (hY : Realizes lam u θ Y)
    (E : Finset κ) {Rs : κ ⊕ (Fin r × Fin l) → F} (hRs : Rs ≠ 0)
    (hline : ∀ R : κ ⊕ (Fin r × Fin l) → F,
      (∑ x, R x • combined u Y x = 0 ∧ ∀ t ∈ E, R (Sum.inl t) = 0) ↔ ∃ c : F, R = c • Rs) :
    IsCircuit F ((univ.filter fun x => Rs x ≠ 0).image (combined u Y)) ∧
      ((univ.filter fun x => Rs x ≠ 0).image (combined u Y)).card =
        (univ.filter fun x => Rs x ≠ 0).card := by
  obtain ⟨h1, h2⟩ := (hline Rs).2 ⟨1, by rw [one_smul]⟩
  exact isCircuit_of_relation (lemma_4_2_a hl hlam hu hz hY) hRs h1
    fun R hR hR0 => (hline R).1 ⟨hR, fun t ht => hR0 _ (h2 t ht)⟩

/-! ### Remark 4.3 -/

/-- One step of Remark 4.3: a robust vector has a representation that is generic modulo any
subspace of dimension at most `D`. -/
theorem exists_realization [Fintype F] [Fintype V] {l D : ℕ} (hl : 2 ≤ l) {lam : Fin l → F}
    (hlam : ∀ i, lam i ≠ 0) {δ : ℝ} (hδ : δ ≤ ((Fintype.card F : ℝ) ^ (l + D + 1))⁻¹)
    {B : Finset V} {z : V} (hz : Robust δ lam B z) (W : Submodule F V)
    (hW : Module.finrank F W ≤ D) :
    ∃ y : Fin l → V, (∀ i, y i ∈ B) ∧ ∑ i, lam i • y i = z ∧
      ∀ mu : Fin l → F, (¬ ∃ c : F, mu = c • lam) → ∑ i, mu i • y i ∉ W := by
  set q := Fintype.card F with hq
  have hq2 : (1 : ℝ) < q := by
    have : 1 < Fintype.card F := Fintype.one_lt_card
    exact_mod_cast this
  set w := weight lam B {z} with hw
  have hδw : 0 < δ * w := by
    obtain ⟨mu, hmu⟩ := exists_not_smul hl lam hlam
    exact lt_of_le_of_lt (Nat.cast_nonneg _) (hz 0 mu hmu)
  have hwpos : (0 : ℝ) < w := by
    rcases (Nat.cast_nonneg w : (0 : ℝ) ≤ w).eq_or_lt with h | h
    · rw [← h, mul_zero] at hδw; exact absurd hδw (lt_irrefl _)
    · exact h
  by_contra hcon
  push Not at hcon
  let Mu := (univ : Finset (Fin l → F)).filter fun mu => ¬ ∃ c : F, mu = c • lam
  let WF := (univ : Finset V).filter fun y => y ∈ W
  have hsub : solSet lam B {z} ⊆ Mu.biUnion fun mu => WF.biUnion fun y =>
      (solSet lam B {z}).filter fun x => ∑ i, mu i • x i = y := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_solSet.1 hx
    obtain ⟨mu, hmu, hm⟩ := hcon x h1 (mem_singleton.1 h2)
    exact mem_biUnion.2 ⟨mu, mem_filter.2 ⟨mem_univ _, by push Not; exact hmu⟩,
      mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_univ _, hm⟩, mem_filter.2 ⟨hx, rfl⟩⟩⟩
  have hWF : (WF.card : ℝ) ≤ (q : ℝ) ^ D := by
    have h1 : WF.card = Nat.card W := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, ← hq]
    push_cast
    exact pow_le_pow_right₀ hq2.le hW
  have hMu : (Mu.card : ℝ) ≤ (q : ℝ) ^ l := by
    have h1 : Mu.card ≤ q ^ l := by
      refine (card_filter_le _ _).trans_eq ?_
      rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h1
  have hbound : (w : ℝ) ≤ Mu.card * (WF.card * (δ * w)) := by
    have h1 : (w : ℝ) ≤ ∑ mu ∈ Mu, ∑ y ∈ WF,
        (((solSet lam B {z}).filter fun x => ∑ i, mu i • x i = y).card : ℝ) := by
      have h2 := (card_le_card hsub).trans (card_biUnion_le.trans
        (sum_le_sum fun mu _ => card_biUnion_le))
      exact_mod_cast h2
    refine h1.trans ?_
    rw [← nsmul_eq_mul, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun mu hmu => sum_le_card_nsmul _ _ _ fun y _ => ?_
    exact (hz y mu (mem_filter.1 hmu).2).le
  have h1 : (Mu.card * (WF.card * (δ * w)) : ℝ) ≤ (q : ℝ) ^ l * ((q : ℝ) ^ D * (δ * w)) := by
    gcongr
  have h2 : (q : ℝ) ^ l * ((q : ℝ) ^ D * (δ * w)) ≤
      (q : ℝ) ^ l * ((q : ℝ) ^ D * (((q : ℝ) ^ (l + D + 1))⁻¹ * w)) := by
    gcongr
  have h3 : (q : ℝ) ^ l * ((q : ℝ) ^ D * (((q : ℝ) ^ (l + D + 1))⁻¹ * w)) = w / q := by
    have : (q : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have h4 : (w : ℝ) / q < w := div_lt_self hwpos hq2
  linarith

omit [Fintype κ] in
/-- **Remark 4.3.** Robust vectors `z_1, …, z_r` in the span of the base tuple have sequential
realizations in `B` satisfying the hypotheses of Lemma 4.2, if
`dim W₀ + (r - 1) l ≤ D` and `δ ≤ q ^ (-(l + D + 1))`. -/
theorem remark_4_3 [Fintype κ] [Fintype F] [Fintype V] {r l D : ℕ} (hl : 2 ≤ l) {lam : Fin l → F}
    (hlam : ∀ i, lam i ≠ 0) {δ : ℝ} (hδ : δ ≤ ((Fintype.card F : ℝ) ^ (l + D + 1))⁻¹)
    {B : Finset V} (u : κ → V) (θ : Fin r → κ → F)
    (hrob : ∀ j, Robust δ lam B (∑ t, θ j t • u t))
    (hdim : Module.finrank F (Submodule.span F (Set.range u)) + (r - 1) * l ≤ D) :
    ∃ Y : Fin r → Fin l → V, (∀ j i, Y j i ∈ B) ∧ Realizes lam u θ Y := by
  have key : ∀ m ≤ r, ∃ Y : Fin r → Fin l → V, ∀ j : Fin r, (j : ℕ) < m →
      (∀ i, Y j i ∈ B) ∧ ∑ i, lam i • Y j i = ∑ t, θ j t • u t ∧
      ∀ mu : Fin l → F, (¬ ∃ c : F, mu = c • lam) → ∑ i, mu i • Y j i ∉ prevSpan F u Y j := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨fun _ _ => 0, fun j hj => absurd hj (by omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨Y, hY⟩ := ih (by omega)
      let jm : Fin r := ⟨m, by omega⟩
      have hfin : Module.finrank F (prevSpan F u Y jm) ≤ D := by
        have hset : {y | ∃ j' < jm, ∃ i, y = Y j' i} =
            (((univ.filter fun j' => j' < jm) ×ˢ (univ : Finset (Fin l))).image
              (fun p => Y p.1 p.2) : Finset V) := by
          ext y
          simp only [Set.mem_ofPred_eq, coe_image, coe_product, Set.mem_image, Set.mem_prod,
            mem_coe, mem_filter, mem_univ, true_and, and_true, Prod.exists]
          constructor
          · rintro ⟨j', h, i, rfl⟩; exact ⟨j', i, h, rfl⟩
          · rintro ⟨j', i, h, rfl⟩; exact ⟨j', h, i, rfl⟩
        unfold prevSpan
        rw [Submodule.span_union, hset]
        refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
        refine le_trans (Nat.add_le_add_left (finrank_span_finset_le_card _) _) ?_
        have hc : (((univ.filter fun j' => j' < jm) ×ˢ (univ : Finset (Fin l))).image
              (fun p => Y p.1 p.2)).card ≤ (r - 1) * l := by
          refine card_image_le.trans ?_
          rw [card_product, card_univ, Fintype.card_fin]
          refine Nat.mul_le_mul_right l ?_
          have : (univ.filter fun j' => j' < jm) = Iio jm := by ext; simp
          rw [this, Fin.card_Iio]
          change m ≤ r - 1
          omega
        omega
      obtain ⟨y, hyB, hys, hyg⟩ := exists_realization hl hlam hδ (hrob jm) _ hfin
      have hprev : ∀ j : Fin r, (j : ℕ) ≤ m →
          prevSpan F u (Function.update Y jm y) j = prevSpan F u Y j := by
        intro j hj
        unfold prevSpan
        congr 2
        ext v
        refine exists_congr fun j' => and_congr_right fun hj' => ?_
        have : j' ≠ jm := by
          rintro rfl
          have : (m : ℕ) < j := hj'
          omega
        rw [Function.update_of_ne this]
      refine ⟨Function.update Y jm y, fun j hj => ?_⟩
      rw [hprev j (by omega)]
      by_cases hjm : j = jm
      · subst hjm
        rw [Function.update_self]
        exact ⟨hyB, hys, hyg⟩
      · rw [Function.update_of_ne hjm]
        refine hY j ?_
        have : (j : ℕ) ≠ m := fun h => hjm (Fin.ext h)
        omega
  obtain ⟨Y, hY⟩ := key r le_rfl
  exact ⟨Y, fun j => (hY j j.2).1, fun j => (hY j j.2).2.1, fun j => (hY j j.2).2.2⟩

end FredericksonYepremyanOddAffine

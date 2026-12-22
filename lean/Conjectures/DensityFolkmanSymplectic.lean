import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanDefs

/-!
# Generalized Quadrangle Lifting and Spectral Variance (`lines.md` §§2–3)

Formalizes the geometry, lifting equivalence, and spectral variance bound of
`results/bollobas-erdos-tuza-maximum-sets/lines.md` §§2–3:

1. The standard nondegenerate alternating form `sympForm` on `Fin 4 → K`.
2. Generalized quadrangle incidence structure `GQIncidence` and the concurrence
   theorem: any nonempty set of pairwise intersecting lines is concurrent.
3. Generalized quadrangle lift `gqLiftGraph` of a base graph `F` with BOTH
   directions of the lifting equivalence:
   - `gqLiftGraph_indep_le`: every nonempty independent set lies over a single
     point `P` and maps injectively to an independent set of `F` (so `α(G₀) ≤ α(F)`).
   - `gqLiftGraph_indep_lift`: any independent set of `F` realized in
     `φ_P(W ∩ star(P))` lifts to an independent set of `gqLiftGraph` inside `W`.
4. Elementary Cauchy–Schwarz proof of the spectral variance inequality
   `‖M z‖₂² ≤ 2 q ‖z‖₂²` for mean-zero `z` on any regular GQ incidence structure
   satisfying `M Mᵀ = q I + D` and `D² = q² I + (q + 1) J`, yielding the Markov
   tail `#{P : ∑_{ℓ ∋ P} a_ℓ < ρ d / 2} ≤ 8 q t / (ρ d²)`.
-/

namespace DensityFolkman

open Finset SimpleGraph

noncomputable section

/-! ## 1. Symplectic alternating form on `Fin 4 → K` (`lines.md` §2) -/

/-- The standard nondegenerate alternating bilinear form on `Fin 4 → K`:
`ω(x, y) = x₀ y₁ - x₁ y₀ + x₂ y₃ - x₃ y₂`. -/
def sympForm {K : Type*} [CommRing K] (x y : Fin 4 → K) : K :=
  x 0 * y 1 - x 1 * y 0 + x 2 * y 3 - x 3 * y 2

lemma sympForm_self {K : Type*} [CommRing K] (x : Fin 4 → K) :
    sympForm x x = 0 := by
  simp only [sympForm]
  ring

lemma sympForm_skew {K : Type*} [CommRing K] (x y : Fin 4 → K) :
    sympForm x y = -sympForm y x := by
  simp only [sympForm]
  ring

lemma sympForm_add_left {K : Type*} [CommRing K] (x₁ x₂ y : Fin 4 → K) :
    sympForm (x₁ + x₂) y = sympForm x₁ y + sympForm x₂ y := by
  simp only [sympForm, Pi.add_apply]
  ring

lemma sympForm_add_right {K : Type*} [CommRing K] (x y₁ y₂ : Fin 4 → K) :
    sympForm x (y₁ + y₂) = sympForm x y₁ + sympForm x y₂ := by
  simp only [sympForm, Pi.add_apply]
  ring

lemma sympForm_smul_left {K : Type*} [CommRing K] (c : K) (x y : Fin 4 → K) :
    sympForm (c • x) y = c * sympForm x y := by
  simp only [sympForm, Pi.smul_apply, smul_eq_mul]
  ring

lemma sympForm_smul_right {K : Type*} [CommRing K] (c : K) (x y : Fin 4 → K) :
    sympForm x (c • y) = c * sympForm x y := by
  simp only [sympForm, Pi.smul_apply, smul_eq_mul]
  ring

lemma sympForm_zero_left {K : Type*} [CommRing K] (y : Fin 4 → K) :
    sympForm 0 y = 0 := by
  simp [sympForm]

lemma sympForm_zero_right {K : Type*} [CommRing K] (x : Fin 4 → K) :
    sympForm x 0 = 0 := by
  simp [sympForm]

lemma sympForm_nondegenerate {K : Type*} [CommRing K] (x : Fin 4 → K)
    (h : ∀ y : Fin 4 → K, sympForm x y = 0) : x = 0 := by
  ext i
  fin_cases i
  · have h1 := h (fun j => if j = 1 then 1 else 0)
    simp [sympForm] at h1
    exact h1
  · have h0 := h (fun j => if j = 0 then 1 else 0)
    simp [sympForm] at h0
    exact h0
  · have h3 := h (fun j => if j = 3 then 1 else 0)
    simp [sympForm] at h3
    exact h3
  · have h2 := h (fun j => if j = 2 then 1 else 0)
    simp [sympForm] at h2
    exact h2

/-! ## 2. Generalized quadrangle incidence structure & concurrence (`lines.md` §2) -/

/-- A generalized quadrangle incidence structure (`lines.md` §2):
1. Every line contains at least one point.
2. Two distinct points lie on at most one line.
3. No triangles (GQ property): for any point `P` not on line `ℓ`, there is a
   unique point `Q` on `ℓ` collinear with `P`. -/
structure GQIncidence (Pt Ln : Type*) where
  inc : Pt → Ln → Prop
  line_nonempty : ∀ ℓ : Ln, ∃ P : Pt, inc P ℓ
  unique_line : ∀ {P Q : Pt} {ℓ₁ ℓ₂ : Ln},
    P ≠ Q → inc P ℓ₁ → inc Q ℓ₁ → inc P ℓ₂ → inc Q ℓ₂ → ℓ₁ = ℓ₂
  gq_prop : ∀ {P : Pt} {ℓ : Ln}, ¬ inc P ℓ →
    ∃! Q : Pt, inc Q ℓ ∧ ∃ m : Ln, inc P m ∧ inc Q m

/-- Two distinct lines meet in at most one point. -/
lemma GQIncidence.unique_inter {Pt Ln : Type*} (G : GQIncidence Pt Ln)
    {P Q : Pt} {ℓ₁ ℓ₂ : Ln} (hℓ : ℓ₁ ≠ ℓ₂)
    (hP1 : G.inc P ℓ₁) (hP2 : G.inc P ℓ₂)
    (hQ1 : G.inc Q ℓ₁) (hQ2 : G.inc Q ℓ₂) : P = Q := by
  by_contra hPQ
  exact hℓ (G.unique_line hPQ hP1 hQ1 hP2 hQ2)

/-- Concurrence lemma (`lines.md` §2):
In a generalized quadrangle, any nonempty set `S` of pairwise intersecting lines
is concurrent: there exists a single point `P` incident to every line in `S`. -/
theorem GQIncidence.pairwise_inter_concurrent {Pt Ln : Type*} [DecidableEq Ln]
    (G : GQIncidence Pt Ln) (S : Finset Ln)
    (hne : S.Nonempty)
    (hpair : ∀ ℓ₁ ∈ S, ∀ ℓ₂ ∈ S, ∃ P : Pt, G.inc P ℓ₁ ∧ G.inc P ℓ₂) :
    ∃ P : Pt, ∀ ℓ ∈ S, G.inc P ℓ := by
  by_cases hcard : S.card ≤ 1
  · obtain ⟨ℓ₀, hℓ₀⟩ := hne
    obtain ⟨P, hP, _⟩ := hpair ℓ₀ hℓ₀ ℓ₀ hℓ₀
    refine ⟨P, fun ℓ hℓ => ?_⟩
    have heq : ℓ = ℓ₀ := by
      by_contra hne'
      have hsub : ({ℓ, ℓ₀} : Finset Ln) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hℓ
        · rw [Finset.mem_singleton.mp hx']; exact hℓ₀
      have h2 : 2 ≤ S.card := by
        calc 2 = ({ℓ, ℓ₀} : Finset Ln).card := (Finset.card_pair hne').symm
          _ ≤ S.card := Finset.card_le_card hsub
      omega
    rwa [heq]
  · push Not at hcard
    obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, h12⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨P, hP1, hP2⟩ := hpair ℓ₁ hℓ₁ ℓ₂ hℓ₂
    refine ⟨P, fun ℓ hℓ => ?_⟩
    by_contra hnot
    obtain ⟨Q₁, hQ₁ℓ, hQ₁1⟩ := hpair ℓ hℓ ℓ₁ hℓ₁
    obtain ⟨Q₂, hQ₂ℓ, hQ₂2⟩ := hpair ℓ hℓ ℓ₂ hℓ₂
    obtain ⟨Q, _, hQuniq⟩ := G.gq_prop hnot
    have h1 : Q₁ = Q := hQuniq Q₁ ⟨hQ₁ℓ, ℓ₁, hP1, hQ₁1⟩
    have h2 : Q₂ = Q := hQuniq Q₂ ⟨hQ₂ℓ, ℓ₂, hP2, hQ₂2⟩
    have hQ12 : Q₁ = Q₂ := h1.trans h2.symm
    subst hQ12
    have hPQ : P ≠ Q₁ := fun heq => hnot (heq ▸ hQ₁ℓ)
    exact h12 (G.unique_line hPQ hP1 hQ₁1 hP2 hQ₂2)

/-! ## 3. Generalized-quadrangle lift of a base graph `F` (`lines.md` §2) -/

/-- Lifted graph on `Ln × Fin s` from a GQ `(Pt, Ln)`, a base graph `F` on `VF`,
and maps `φ P ℓ : Fin s → VF` at each incidence `(P, ℓ)`:
- Vertices on the same line are nonadjacent.
- Vertices on disjoint lines are adjacent.
- Vertices on distinct lines meeting at `P` are adjacent iff their images under
  `φ P` coincide or are adjacent in `F`. -/
def gqLiftGraph {Pt Ln VF : Type*} [DecidableEq Ln]
    (G : GQIncidence Pt Ln) (F : SimpleGraph VF) (s : ℕ)
    (φ : Pt → Ln → Fin s → VF) :
    SimpleGraph (Ln × Fin s) where
  Adj u v :=
    u.1 ≠ v.1 ∧
    ((∀ P : Pt, ¬ (G.inc P u.1 ∧ G.inc P v.1)) ∨
     (∃ P : Pt, G.inc P u.1 ∧ G.inc P v.1 ∧
       (φ P u.1 u.2 = φ P v.1 v.2 ∨ F.Adj (φ P u.1 u.2) (φ P v.1 v.2))))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with hdisj | ⟨P, hPu, hPv, himg⟩
    · exact Or.inl (fun P ⟨h1, h2⟩ => hdisj P ⟨h2, h1⟩)
    · refine Or.inr ⟨P, hPv, hPu, ?_⟩
      rcases himg with heq | hadj
      · exact Or.inl heq.symm
      · exact Or.inr hadj.symm⟩
  loopless := ⟨fun u hu => hu.1 rfl⟩

/-- Forward lifting lemma (`lines.md` §2):
Every nonempty independent set `I` of `gqLiftGraph` lies over a single point `P`
and maps injectively under `(ℓ, a) ↦ φ P ℓ a` to an independent set of `F`. -/
theorem gqLiftGraph_indep_le {Pt Ln VF : Type*} [DecidableEq Ln] [DecidableEq VF]
    (G : GQIncidence Pt Ln) (F : SimpleGraph VF) (s : ℕ)
    (φ : Pt → Ln → Fin s → VF)
    (hφ_inj : ∀ P ℓ, G.inc P ℓ → Function.Injective (φ P ℓ))
    (hφ_ind : ∀ P ℓ, G.inc P ℓ → F.IsIndepSet (Set.range (φ P ℓ)))
    (I : Finset (Ln × Fin s))
    (hI : (gqLiftGraph G F s φ).IsIndepSet (I : Set (Ln × Fin s))) :
    I.Nonempty →
    ∃ P : Pt,
      (∀ u ∈ I, G.inc P u.1) ∧
      Set.InjOn (fun u : Ln × Fin s => φ P u.1 u.2) (I : Set (Ln × Fin s)) ∧
      F.IsIndepSet ((I.image (fun u => φ P u.1 u.2) : Finset VF) : Set VF) := by
  intro hne
  let linesI : Finset Ln := I.image Prod.fst
  have hlines_ne : linesI.Nonempty := hne.image Prod.fst
  have hpair : ∀ ℓ₁ ∈ linesI, ∀ ℓ₂ ∈ linesI, ∃ P : Pt, G.inc P ℓ₁ ∧ G.inc P ℓ₂ := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
    rcases Finset.mem_image.mp hℓ₁ with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hℓ₂ with ⟨v, hv, rfl⟩
    by_cases heq : u.1 = v.1
    · rw [← heq]
      obtain ⟨P, hP⟩ := G.line_nonempty u.1
      exact ⟨P, hP, hP⟩
    · by_contra hno
      push Not at hno
      have hne_uv : u ≠ v := fun h => heq (congrArg Prod.fst h)
      exact hI hu hv hne_uv ⟨heq, Or.inl (fun P ⟨h1, h2⟩ => hno P h1 h2)⟩
  obtain ⟨P, hP⟩ := G.pairwise_inter_concurrent linesI hlines_ne hpair
  have hP_I : ∀ u ∈ I, G.inc P u.1 := fun u hu => hP u.1 (Finset.mem_image_of_mem Prod.fst hu)
  refine ⟨P, hP_I, ?_, ?_⟩
  · intro u hu v hv heq
    by_cases hline : u.1 = v.1
    · have h2 : u.2 = v.2 := by
        dsimp only at heq
        apply hφ_inj P u.1 (hP_I u hu)
        rw [heq, hline]
      exact Prod.ext hline h2
    · exfalso
      have hne_uv : u ≠ v := fun h => hline (congrArg Prod.fst h)
      exact hI hu hv hne_uv ⟨hline, Or.inr ⟨P, hP_I u hu, hP_I v hv, Or.inl heq⟩⟩
  · intro x hx y hy hxy hadj
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    by_cases hline : u.1 = v.1
    · rw [hline] at hadj
      exact hφ_ind P v.1 (hP_I v hv)
        ⟨u.2, rfl⟩ ⟨v.2, rfl⟩ (by rwa [hline] at hxy) hadj
    · have hne_uv : u ≠ v := fun h => hline (congrArg Prod.fst h)
      exact hI hu hv hne_uv ⟨hline, Or.inr ⟨P, hP_I u hu, hP_I v hv, Or.inr hadj⟩⟩

/-- Converse lifting lemma (`lines.md` §2):
If at a point `P` every vertex `x ∈ I_F` of an independent set `I_F` of `F` has
a preimage `u ∈ W` on a line through `P`, then `W` contains an independent set of
`gqLiftGraph` of cardinality `I_F.card`. -/
theorem gqLiftGraph_indep_lift {Pt Ln VF : Type*} [DecidableEq Ln] [DecidableEq VF]
    (G : GQIncidence Pt Ln) (F : SimpleGraph VF) (s : ℕ)
    (φ : Pt → Ln → Fin s → VF)
    (P : Pt) (W : Finset (Ln × Fin s)) (I_F : Finset VF)
    (hIF : F.IsIndepSet (I_F : Set VF))
    (hpre : ∀ x ∈ I_F, ∃ u ∈ W, G.inc P u.1 ∧ φ P u.1 u.2 = x) :
    ∃ I : Finset (Ln × Fin s),
      I ⊆ W ∧ (gqLiftGraph G F s φ).IsIndepSet (I : Set (Ln × Fin s)) ∧ I.card = I_F.card := by
  classical
  let pick : {x // x ∈ I_F} → Ln × Fin s := fun x => (hpre x.1 x.2).choose
  have hpick_mem : ∀ x : {x // x ∈ I_F}, pick x ∈ W := fun x =>
    (hpre x.1 x.2).choose_spec.1
  have hpick_inc : ∀ x : {x // x ∈ I_F}, G.inc P (pick x).1 := fun x =>
    (hpre x.1 x.2).choose_spec.2.1
  have hpick_eq : ∀ x : {x // x ∈ I_F}, φ P (pick x).1 (pick x).2 = x.1 := fun x =>
    (hpre x.1 x.2).choose_spec.2.2
  have hpick_inj : Set.InjOn pick (I_F.attach : Set {x // x ∈ I_F}) := by
    intro x _ y _ hxy
    apply Subtype.ext
    rw [← hpick_eq x, ← hpick_eq y, hxy]
  refine ⟨I_F.attach.image pick, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    exact hpick_mem x
  · intro u hu v hv hne hadj
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, _, rfl⟩
    have hxy : x.1 ≠ y.1 := fun h => hne (congrArg pick (Subtype.ext h))
    rcases hadj with ⟨hline, hdisj | ⟨P', hP'1, hP'2, himg⟩⟩
    · exact hdisj P ⟨hpick_inc x, hpick_inc y⟩
    · have hPP' : P' = P := G.unique_inter hline hP'1 hP'2 (hpick_inc x) (hpick_inc y)
      subst hPP'
      rw [hpick_eq x, hpick_eq y] at himg
      rcases himg with heq | hFadj
      · exact hxy heq
      · exact hIF x.2 y.2 hxy hFadj
  · rw [Finset.card_image_of_injOn hpick_inj, Finset.card_attach]

/-! ## 4. Spectral variance estimate via Cauchy–Schwarz (`lines.md` §3) -/

/-- A finite generalized quadrangle of order `q` carrying the exact incidence and
collinearity identities needed for the spectral variance bound (`lines.md` §3). -/
structure SpectralGQ (Pt Ln : Type*) [Fintype Pt] [Fintype Ln] [DecidableEq Pt] [DecidableEq Ln]
    (q : ℕ) extends GQIncidence Pt Ln where
  incDec : DecidableRel inc
  orth : Pt → Pt → Prop
  orthDec : DecidableRel orth
  orth_symm : ∀ P Q, orth P Q ↔ orth Q P
  card_pt : Fintype.card Pt = (q + 1) * (q ^ 2 + 1)
  card_ln : Fintype.card Ln = (q + 1) * (q ^ 2 + 1)
  line_deg : ∀ ℓ : Ln, (Finset.univ.filter (fun P : Pt => inc P ℓ)).card = q + 1
  pt_deg : ∀ P : Pt, (Finset.univ.filter (fun ℓ : Ln => inc P ℓ)).card = q + 1
  /-- `(M Mᵀ)_{P, Q} = q δ_{P, Q} + D_{P, Q}` -/
  mmt_entry : ∀ P Q : Pt,
    (Finset.univ.filter (fun ℓ : Ln => inc P ℓ ∧ inc Q ℓ)).card =
      (if P = Q then q else 0) + (if orth P Q then 1 else 0)
  /-- `(D²)_{P, Q} = q² δ_{P, Q} + (q + 1)` -/
  d2_entry : ∀ P Q : Pt,
    (Finset.univ.filter (fun R : Pt => orth P R ∧ orth Q R)).card =
      (if P = Q then q ^ 2 else 0) + (q + 1)

/-- Elementary Cauchy–Schwarz proof of `‖M z‖₂² ≤ 2 q ‖z‖₂²` for mean-zero `z`
(`lines.md` §3): avoids spectral theory completely using only `M Mᵀ = q I + D`,
`D² = q² I + (q + 1) J`, and `Finset.sum_mul_sq_le_sq_mul_sq`. -/
theorem SpectralGQ.incidence_variance_le
    {Pt Ln : Type*} [Fintype Pt] [Fintype Ln] [DecidableEq Pt] [DecidableEq Ln]
    {q : ℕ} (G : SpectralGQ Pt Ln q) (z : Ln → ℝ) (hmean : ∑ ℓ : Ln, z ℓ = 0) :
    letI := G.incDec
    ∑ P : Pt, (∑ ℓ : Ln, if G.inc P ℓ then z ℓ else 0) ^ 2 ≤
      2 * (q : ℝ) * ∑ ℓ : Ln, (z ℓ) ^ 2 := by
  let _ := G.incDec
  let _ := G.orthDec
  let w : Pt → ℝ := fun P => ∑ ℓ : Ln, if G.inc P ℓ then z ℓ else 0
  let Dw : Pt → ℝ := fun P => ∑ Q : Pt, if G.orth P Q then w Q else 0
  let MTw : Ln → ℝ := fun ℓ => ∑ P : Pt, if G.inc P ℓ then w P else 0
  -- Step 1: `∑_P w P = (q + 1) * ∑_ℓ z ℓ = 0`.
  have hw_sum : ∑ P : Pt, w P = 0 := by
    calc ∑ P : Pt, w P
        = ∑ P : Pt, ∑ ℓ : Ln, (if G.inc P ℓ then z ℓ else 0) := rfl
      _ = ∑ ℓ : Ln, ∑ P : Pt, (if G.inc P ℓ then z ℓ else 0) := Finset.sum_comm
      _ = ∑ ℓ : Ln, ((Finset.univ.filter (fun P : Pt => G.inc P ℓ)).card : ℝ) * z ℓ := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ ℓ : Ln, ((q + 1 : ℕ) : ℝ) * z ℓ := by
          refine Finset.sum_congr rfl fun ℓ _ => by rw [G.line_deg ℓ]
      _ = ((q + 1 : ℕ) : ℝ) * ∑ ℓ : Ln, z ℓ := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hmean, mul_zero]
  -- Step 2: `‖D w‖₂² = q² ‖w‖₂²` from `D² = q² I + (q + 1) J` and `∑ w = 0`.
  have hDw_norm : ∑ R : Pt, (Dw R) ^ 2 = (q : ℝ) ^ 2 * ∑ P : Pt, (w P) ^ 2 := by
    have hsq : ∀ R : Pt, (Dw R) ^ 2 =
        ∑ P : Pt, ∑ Q : Pt, (if G.orth P R ∧ G.orth Q R then w P * w Q else 0) := by
      intro R
      rw [sq]
      dsimp only [Dw]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ => ?_
      split_ifs <;> simp_all [G.orth_symm]
    calc ∑ R : Pt, (Dw R) ^ 2
        = ∑ R : Pt, ∑ P : Pt, ∑ Q : Pt,
            (if G.orth P R ∧ G.orth Q R then w P * w Q else 0) :=
          Finset.sum_congr rfl fun R _ => hsq R
      _ = ∑ P : Pt, ∑ R : Pt, ∑ Q : Pt,
            (if G.orth P R ∧ G.orth Q R then w P * w Q else 0) := Finset.sum_comm
      _ = ∑ P : Pt, ∑ Q : Pt, ∑ R : Pt,
            (if G.orth P R ∧ G.orth Q R then w P * w Q else 0) :=
          Finset.sum_congr rfl fun P _ => Finset.sum_comm
      _ = ∑ P : Pt, ∑ Q : Pt,
            (((Finset.univ.filter (fun R : Pt => G.orth P R ∧ G.orth Q R)).card : ℝ) *
              (w P * w Q)) := by
          refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ P : Pt, ∑ Q : Pt,
            (((if P = Q then (q : ℝ) ^ 2 else 0) + ((q : ℝ) + 1)) * (w P * w Q)) := by
          refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
          rw [G.d2_entry P Q]
          push_cast
          split_ifs <;> ring
      _ = (∑ P : Pt, ∑ Q : Pt, if P = Q then (q : ℝ) ^ 2 * (w P * w Q) else 0) +
          ((q : ℝ) + 1) * (∑ P : Pt, w P) * (∑ Q : Pt, w Q) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
            split_ifs <;> ring
          · simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            congr 1 <;> (refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring)
      _ = (q : ℝ) ^ 2 * ∑ P : Pt, (w P) ^ 2 := by
          rw [hw_sum]
          simp only [mul_zero, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp [sq]
  -- Step 3: `⟨w, D w⟩ ≤ q ‖w‖₂²` by Cauchy–Schwarz.
  have hwDw_le : ∑ P : Pt, w P * Dw P ≤ (q : ℝ) * ∑ P : Pt, (w P) ^ 2 := by
    have hcs : (∑ P : Pt, w P * Dw P) ^ 2 ≤
        (∑ P : Pt, (w P) ^ 2) * (∑ P : Pt, (Dw P) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w Dw
    rw [hDw_norm] at hcs
    have hsq_le : (∑ P : Pt, w P * Dw P) ^ 2 ≤ ((q : ℝ) * ∑ P : Pt, (w P) ^ 2) ^ 2 := by
      nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset Pt))
        (f := fun P => (w P) ^ 2) (fun P _ => sq_nonneg (w P))]
    have hnonneg : 0 ≤ (q : ℝ) * ∑ P : Pt, (w P) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg q)
        (Finset.sum_nonneg fun P _ => sq_nonneg (w P))
    nlinarith
  -- Step 4: `‖Mᵀ w‖₂² = q ‖w‖₂² + ⟨w, D w⟩ ≤ 2 q ‖w‖₂²`.
  have hMTw_norm : ∑ ℓ : Ln, (MTw ℓ) ^ 2 =
      (q : ℝ) * ∑ P : Pt, (w P) ^ 2 + ∑ P : Pt, w P * Dw P := by
    have hsq : ∀ ℓ : Ln, (MTw ℓ) ^ 2 =
        ∑ P : Pt, ∑ Q : Pt, (if G.inc P ℓ ∧ G.inc Q ℓ then w P * w Q else 0) := by
      intro ℓ
      rw [sq]
      dsimp only [MTw]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ => ?_
      split_ifs <;> simp_all
    calc ∑ ℓ : Ln, (MTw ℓ) ^ 2
        = ∑ ℓ : Ln, ∑ P : Pt, ∑ Q : Pt,
            (if G.inc P ℓ ∧ G.inc Q ℓ then w P * w Q else 0) :=
          Finset.sum_congr rfl fun ℓ _ => hsq ℓ
      _ = ∑ P : Pt, ∑ ℓ : Ln, ∑ Q : Pt,
            (if G.inc P ℓ ∧ G.inc Q ℓ then w P * w Q else 0) := Finset.sum_comm
      _ = ∑ P : Pt, ∑ Q : Pt, ∑ ℓ : Ln,
            (if G.inc P ℓ ∧ G.inc Q ℓ then w P * w Q else 0) :=
          Finset.sum_congr rfl fun P _ => Finset.sum_comm
      _ = ∑ P : Pt, ∑ Q : Pt,
            (((Finset.univ.filter (fun ℓ : Ln => G.inc P ℓ ∧ G.inc Q ℓ)).card : ℝ) *
              (w P * w Q)) := by
          refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ P : Pt, ∑ Q : Pt,
            (((if P = Q then (q : ℝ) else 0) + (if G.orth P Q then 1 else 0)) *
              (w P * w Q)) := by
          refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
          rw [G.mmt_entry P Q]
          push_cast
          split_ifs <;> ring
      _ = (∑ P : Pt, ∑ Q : Pt, if P = Q then (q : ℝ) * (w P * w Q) else 0) +
          ∑ P : Pt, ∑ Q : Pt, (if G.orth P Q then w P * w Q else 0) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
            split_ifs <;> ring
          · refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
            split_ifs <;> ring
      _ = (q : ℝ) * ∑ P : Pt, (w P) ^ 2 + ∑ P : Pt, w P * Dw P := by
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun P _ => by simp [sq]
          · refine Finset.sum_congr rfl fun P _ => ?_
            dsimp only [Dw]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Q _ => by split_ifs <;> ring
  have hMTw_le : ∑ ℓ : Ln, (MTw ℓ) ^ 2 ≤ 2 * (q : ℝ) * ∑ P : Pt, (w P) ^ 2 := by
    linarith
  -- Step 5: `‖w‖₂² = ⟨w, M z⟩ = ⟨Mᵀ w, z⟩`, apply Cauchy–Schwarz and cancel `‖w‖₂²`.
  have hinner : ∑ P : Pt, (w P) ^ 2 = ∑ ℓ : Ln, MTw ℓ * z ℓ := by
    calc ∑ P : Pt, (w P) ^ 2
        = ∑ P : Pt, w P * (∑ ℓ : Ln, if G.inc P ℓ then z ℓ else 0) := by
          refine Finset.sum_congr rfl fun P _ => by rw [sq]
      _ = ∑ P : Pt, ∑ ℓ : Ln, (if G.inc P ℓ then w P * z ℓ else 0) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => by split_ifs <;> ring
      _ = ∑ ℓ : Ln, ∑ P : Pt, (if G.inc P ℓ then w P * z ℓ else 0) := Finset.sum_comm
      _ = ∑ ℓ : Ln, MTw ℓ * z ℓ := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          dsimp only [MTw]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun P _ => by split_ifs <;> ring
  have hcs2 : (∑ P : Pt, (w P) ^ 2) ^ 2 ≤
      (∑ ℓ : Ln, (MTw ℓ) ^ 2) * (∑ ℓ : Ln, (z ℓ) ^ 2) := by
    rw [hinner]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ MTw z
  have hz_nonneg : 0 ≤ ∑ ℓ : Ln, (z ℓ) ^ 2 :=
    Finset.sum_nonneg fun ℓ _ => sq_nonneg (z ℓ)
  have hw_nonneg : 0 ≤ ∑ P : Pt, (w P) ^ 2 :=
    Finset.sum_nonneg fun P _ => sq_nonneg (w P)
  have hquart : (∑ P : Pt, (w P) ^ 2) ^ 2 ≤
      (2 * (q : ℝ) * ∑ P : Pt, (w P) ^ 2) * (∑ ℓ : Ln, (z ℓ) ^ 2) :=
    le_trans hcs2 (mul_le_mul_of_nonneg_right hMTw_le hz_nonneg)
  rcases eq_or_lt_of_le hw_nonneg with hw0 | hwpos
  · rw [← hw0]
    exact mul_nonneg (by positivity) hz_nonneg
  · nlinarith

/-- Chebyshev/Markov count bound (`lines.md` §3):
if `∑_P (S P - ρ * d)^2 ≤ 2 * q * ρ * |Pt|` and `0 < ρ`, `0 < d`, then the number
of points with `S P < ρ * d / 2` is at most `8 * q * |Pt| / (ρ * d^2)`. -/
theorem bad_points_card_le {Pt : Type*} [Fintype Pt]
    (S : Pt → ℝ) (q ρ d : ℝ) (hρ : 0 < ρ) (hd : 0 < d)
    (hvar : ∑ P : Pt, (S P - ρ * d) ^ 2 ≤ 2 * q * ρ * (Fintype.card Pt : ℝ)) :
    ((Finset.univ.filter (fun P : Pt => S P < ρ * d / 2)).card : ℝ) ≤
      8 * q * (Fintype.card Pt : ℝ) / (ρ * d ^ 2) := by
  let B := Finset.univ.filter (fun P : Pt => S P < ρ * d / 2)
  have heach : ∀ P ∈ B, (ρ * d / 2) ^ 2 ≤ (S P - ρ * d) ^ 2 := by
    intro P hP
    have hlt : S P < ρ * d / 2 := (Finset.mem_filter.mp hP).2
    have h1 : ρ * d / 2 ≤ ρ * d - S P := by linarith
    have h2 : 0 ≤ ρ * d / 2 := by positivity
    calc (ρ * d / 2) ^ 2 ≤ (ρ * d - S P) ^ 2 := by nlinarith
      _ = (S P - ρ * d) ^ 2 := by ring
  have hsum_le : (B.card : ℝ) * (ρ * d / 2) ^ 2 ≤ ∑ P : Pt, (S P - ρ * d) ^ 2 := by
    calc (B.card : ℝ) * (ρ * d / 2) ^ 2
        = ∑ _P ∈ B, (ρ * d / 2) ^ 2 := by simp
      _ ≤ ∑ P ∈ B, (S P - ρ * d) ^ 2 := Finset.sum_le_sum heach
      _ ≤ ∑ P : Pt, (S P - ρ * d) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun P => sq_nonneg _)
  have hcomb : (B.card : ℝ) * (ρ * d / 2) ^ 2 ≤ 2 * q * ρ * (Fintype.card Pt : ℝ) :=
    le_trans hsum_le hvar
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Combining `SpectralGQ.incidence_variance_le` and `bad_points_card_le` for any
line profile `a : Ln → ℝ` with `0 ≤ a ℓ ≤ 1` and average density `ρ > 0` (`lines.md` §3). -/
theorem SpectralGQ.bad_points_of_profile
    {Pt Ln : Type*} [Fintype Pt] [Fintype Ln] [DecidableEq Pt] [DecidableEq Ln]
    {q : ℕ} (G : SpectralGQ Pt Ln q)
    (a : Ln → ℝ) (ha0 : ∀ ℓ, 0 ≤ a ℓ) (ha1 : ∀ ℓ, a ℓ ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ)
    (havg : ∑ ℓ : Ln, a ℓ = ρ * (Fintype.card Ln : ℝ)) :
    letI := G.incDec
    ((Finset.univ.filter (fun P : Pt =>
        (∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0) < ρ * ((q : ℝ) + 1) / 2)).card : ℝ) ≤
      8 * (q : ℝ) * (Fintype.card Pt : ℝ) / (ρ * ((q : ℝ) + 1) ^ 2) := by
  let _ := G.incDec
  let z : Ln → ℝ := fun ℓ => a ℓ - ρ
  have hmean : ∑ ℓ : Ln, z ℓ = 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hshift : ∀ P : Pt,
      (∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0) - ρ * ((q : ℝ) + 1) =
        ∑ ℓ : Ln, if G.inc P ℓ then z ℓ else 0 := by
    intro P
    have hdeg : ∑ ℓ : Ln, (if G.inc P ℓ then ρ else 0) = ρ * ((q : ℝ) + 1) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, G.pt_deg P]
      push_cast
      ring
    rw [← hdeg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs <;> simp [z]
  have hz_sq : ∑ ℓ : Ln, (z ℓ) ^ 2 ≤ ρ * (Fintype.card Pt : ℝ) := by
    have hcard_eq : (Fintype.card Ln : ℝ) = (Fintype.card Pt : ℝ) := by
      rw [G.card_ln, G.card_pt]
    have h1 : ∑ ℓ : Ln, (z ℓ) ^ 2 =
        (∑ ℓ : Ln, (a ℓ) ^ 2) - ρ ^ 2 * (Fintype.card Ln : ℝ) := by
      have hexp : ∀ ℓ : Ln, (z ℓ) ^ 2 = (a ℓ) ^ 2 - 2 * ρ * a ℓ + ρ ^ 2 := fun ℓ => by
        dsimp only [z]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [havg]
      ring
    have h2 : ∑ ℓ : Ln, (a ℓ) ^ 2 ≤ ∑ ℓ : Ln, a ℓ := by
      refine Finset.sum_le_sum fun ℓ _ => ?_
      nlinarith [ha0 ℓ, ha1 ℓ]
    have h3 : 0 ≤ ρ ^ 2 * (Fintype.card Ln : ℝ) := by positivity
    rw [h1, ← hcard_eq]
    linarith
  have hvar := G.incidence_variance_le z hmean
  have hvar' : ∑ P : Pt,
      ((∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0) - ρ * ((q : ℝ) + 1)) ^ 2 ≤
        2 * (q : ℝ) * ρ * (Fintype.card Pt : ℝ) := by
    calc ∑ P : Pt, ((∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0) - ρ * ((q : ℝ) + 1)) ^ 2
        = ∑ P : Pt, (∑ ℓ : Ln, if G.inc P ℓ then z ℓ else 0) ^ 2 :=
          Finset.sum_congr rfl fun P _ => by rw [hshift P]
      _ ≤ 2 * (q : ℝ) * ∑ ℓ : Ln, (z ℓ) ^ 2 := hvar
      _ ≤ 2 * (q : ℝ) * (ρ * (Fintype.card Pt : ℝ)) :=
          mul_le_mul_of_nonneg_left hz_sq (by positivity)
      _ = 2 * (q : ℝ) * ρ * (Fintype.card Pt : ℝ) := by ring
  exact bad_points_card_le (fun P => ∑ ℓ : Ln, if G.inc P ℓ then a ℓ else 0)
    (q : ℝ) ρ ((q : ℝ) + 1) hρ (by positivity) hvar'

end

end DensityFolkman

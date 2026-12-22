import Conjectures.DensityFolkmanDefs
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Symplectic identities and graph lifting on a generalized quadrangle

The lifting proof takes incidence and the fiber maps as data. The exceptional-point
count takes the second moment as an input.
-/

namespace DensityFolkman

open Finset SimpleGraph

noncomputable section

/-! ## 1. Symplectic alternating form on `K^4` (`lines.md` §2) -/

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

lemma sympForm_smul_left {K : Type*} [CommRing K] (c : K) (x y : Fin 4 → K) :
    sympForm (c • x) y = c * sympForm x y := by
  simp only [sympForm, Pi.smul_apply, smul_eq_mul]
  ring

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

/-- A finite generalized quadrangle of order `(q, q)` (`lines.md` §2):
points `Pt`, lines `Ln`, incidence `inc : Pt → Ln → Prop` satisfying:
1. Two distinct points lie on at most one line (equivalently two distinct lines
   meet in at most one point).
2. GQ axiom (no triangles): for any point `P` not on line `ℓ`, there is a unique
   point `Q` on `ℓ` collinear with `P`. -/
structure GQIncidence (Pt Ln : Type*) where
  inc : Pt → Ln → Prop
  line_nonempty : ∀ ℓ : Ln, ∃ P : Pt, inc P ℓ
  unique_line : ∀ {P Q : Pt} {ℓ₁ ℓ₂ : Ln},
    P ≠ Q → inc P ℓ₁ → inc Q ℓ₁ → inc P ℓ₂ → inc Q ℓ₂ → ℓ₁ = ℓ₂
  gq_axiom : ∀ {P : Pt} {ℓ : Ln}, ¬ inc P ℓ →
    ∃! Q : Pt, inc Q ℓ ∧ ∃ m : Ln, inc P m ∧ inc Q m

/-- Two distinct lines meet in at most one point. -/
lemma GQIncidence.unique_inter {Pt Ln : Type*} (G : GQIncidence Pt Ln)
    {P Q : Pt} {ℓ₁ ℓ₂ : Ln} (hℓ : ℓ₁ ≠ ℓ₂)
    (hP1 : G.inc P ℓ₁) (hP2 : G.inc P ℓ₂)
    (hQ1 : G.inc Q ℓ₁) (hQ2 : G.inc Q ℓ₂) : P = Q := by
  by_contra hPQ
  exact hℓ (G.unique_line hPQ hP1 hQ1 hP2 hQ2)

/-- Concurrence lemma (`lines.md` §2):
In a generalized quadrangle, any set `S` of pairwise intersecting lines is
concurrent: there exists a single point `P` incident to every line in `S`. -/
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
    -- `P ∉ ℓ`, yet `ℓ` meets `ℓ₁` at `Q₁` and `ℓ₂` at `Q₂`, both collinear with `P`.
    obtain ⟨Q₁, hQ₁ℓ, hQ₁1⟩ := hpair ℓ hℓ ℓ₁ hℓ₁
    obtain ⟨Q₂, hQ₂ℓ, hQ₂2⟩ := hpair ℓ hℓ ℓ₂ hℓ₂
    obtain ⟨Q, _, hQuniq⟩ := G.gq_axiom hnot
    have h1 : Q₁ = Q := hQuniq Q₁ ⟨hQ₁ℓ, ℓ₁, hP1, hQ₁1⟩
    have h2 : Q₂ = Q := hQuniq Q₂ ⟨hQ₂ℓ, ℓ₂, hP2, hQ₂2⟩
    have hQ12 : Q₁ = Q₂ := h1.trans h2.symm
    subst hQ12
    -- Now `Q₁` and `P` both lie on `ℓ₁` and `ℓ₂`, and `P ≠ Q₁` since `Q₁ ∈ ℓ` while `P ∉ ℓ`.
    have hPQ : P ≠ Q₁ := fun heq => hnot (heq ▸ hQ₁ℓ)
    exact h12 (G.unique_line hPQ hP1 hQ₁1 hP2 hQ₂2)

/-! ## 3. Generalized-quadrangle lift of a colored graph `F` (`lines.md` §2) -/

/-- Given a GQ incidence structure `(Pt, Ln)`, a base graph `F` on vertex type `VF`,
and for every incidence `(P, ℓ)` a map `φ P ℓ : Fin s → VF` that is injective with
independent image in `F`, construct the lifted graph on `Ln × Fin s`:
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
  symm := by
    constructor
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with hdisj | ⟨P, hPu, hPv, himg⟩
    · exact Or.inl (fun P ⟨h1, h2⟩ => hdisj P ⟨h2, h1⟩)
    · refine Or.inr ⟨P, hPv, hPu, ?_⟩
      rcases himg with heq | hadj
      · exact Or.inl heq.symm
      · exact Or.inr hadj.symm
  loopless := ⟨fun u hu => hu.1 rfl⟩

/-- Core lifting lemma (`lines.md` §2):
Suppose every `φ P ℓ` is injective with independent image in `F`.
1. Every nonempty independent set `I` of `gqLiftGraph` lies over a single point `P`
   (i.e. all lines used by `I` pass through `P`), and maps injectively under
   `(ℓ, a) ↦ φ P ℓ a` to an independent set of `F`.
2. Consequently `α(gqLiftGraph) ≤ α(F)`.
3. Conversely, for any point `P` and subset `W`, if `φ_P(W ∩ star(P))` contains
   an independent set of `F` of size `k`, then `W` contains an independent set of
   `gqLiftGraph` of size `k`. -/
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
  -- Any two lines in `linesI` intersect (otherwise vertices on them are adjacent in `gqLiftGraph`).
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
        apply hφ_inj P u.1 (hP_I u hu)
        dsimp only at heq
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


/-- One available preimage per vertex of an independent set at a point gives
an independent set of the same size in the prescribed part of the lift. -/
theorem gqLiftGraph_section {Pt Ln VF : Type*} [DecidableEq Ln]
    (G : GQIncidence Pt Ln) (F : SimpleGraph VF) (s : ℕ)
    (φ : Pt → Ln → Fin s → VF) (P : Pt) (W : Finset (Ln × Fin s)) (J : Finset VF)
    (havail : ∀ y ∈ J, ∃ u ∈ W, G.inc P u.1 ∧ φ P u.1 u.2 = y)
    (hJ : F.IsIndepSet (J : Set VF)) :
    ∃ I : Finset (Ln × Fin s), I ⊆ W ∧ I.card = J.card ∧
      (gqLiftGraph G F s φ).IsIndepSet (I : Set (Ln × Fin s)) := by
  classical
  let f : J → Ln × Fin s := fun y => (havail y.val y.property).choose
  have hf (y : J) : f y ∈ W ∧ G.inc P (f y).1 ∧ φ P (f y).1 (f y).2 = y.val :=
    (havail y.val y.property).choose_spec
  have hinj : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    rw [← (hf x).2.2, ← (hf y).2.2, heq]
  refine ⟨J.attach.image f, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
    exact (hf y).1
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  · intro u hu v hv huv hadj
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
    have hxy : x.val ≠ y.val := fun h => huv (congrArg f (Subtype.ext h))
    rcases hadj with ⟨hne, hdis | ⟨Q, hQx, hQy, hbad⟩⟩
    · exact hdis P ⟨(hf x).2.1, (hf y).2.1⟩
    · have hPQ := G.unique_inter hne (hf x).2.1 (hf y).2.1 hQx hQy
      subst Q
      rw [(hf x).2.2, (hf y).2.2] at hbad
      exact hbad.elim hxy (hJ x.property y.property hxy)

/-- If the base graph has independence number s and there is a line, then the
lift has independence number s. The vertices of any single line give equality. -/
theorem gqLiftGraph_independence {Pt Ln VF : Type*} [Fintype Ln] [Fintype VF]
    [DecidableEq Ln] [DecidableEq VF] (G : GQIncidence Pt Ln) (F : SimpleGraph VF)
    (s : ℕ) (φ : Pt → Ln → Fin s → VF) (ℓ : Ln) (hF : HasIndepNum F s)
    (hφ_inj : ∀ P m, G.inc P m → Function.Injective (φ P m))
    (hφ_ind : ∀ P m, G.inc P m → F.IsIndepSet (Set.range (φ P m))) :
    HasIndepNum (gqLiftGraph G F s φ) s := by
  constructor
  · refine ⟨Finset.univ.image (fun i : Fin s => (ℓ, i)), ?_, ?_⟩
    · intro a ha b hb _ hadj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      exact hadj.1 rfl
    · rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      simp
  · intro I hI
    rcases I.eq_empty_or_nonempty with he | hne
    · simp [he]
    obtain ⟨P, _, hinj, hind⟩ := gqLiftGraph_indep_le G F s φ hφ_inj hφ_ind I hI hne
    have bound := hF.2 _ hind
    rwa [Finset.card_image_of_injOn hinj] at bound

/-! ## 4. Spectral variance & Markov tail (`lines.md` §3) -/

/-- Chebyshev/Markov count bound (`lines.md` §3):
Given `t` points with values `S_P` (degree-weighted sums `∑_{ℓ ∋ P} a_ℓ`),
if `∑_P (S_P - ρ * d)^2 ≤ 2 * q * ρ * t` and `0 < ρ`, `0 < d`, then the number
of points with `S_P < ρ * d / 2` is at most `8 * q * t / (ρ * d^2)`. -/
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

end

end DensityFolkman

import Mathlib.Tactic
import Mathlib.Data.Finset.Slice
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Sylow

/-!
# Turan density of `k` facets of an `(r+1)`-set, for growing `k`

For every `r`-uniform hypergraph `H` with `k` edges on `r + 1` vertices, `3 ≤ k ≤ r + 1`, we prove
`(k / r) (1 - 100 k^(-1/10)) ≤ π(H) ≤ (k - 1) / (r + 1)`, with no unproved hypothesis.

* For `r ≤ k^2` the construction colors vertices by residues and controls the color sum.
* For `r > k^2` it combines Denniston's maximal arc in an affine plane with a random linear map
  on occurrence slots of colors, and then takes a union of several copies.

Probabilities are counts over explicit finite sample spaces.
-/

namespace TuranGrowingFacets

open Finset
open Filter (Tendsto atTop tendsto_add_atTop_iff_nat eventually_ge_atTop)
open scoped Topology

/-! ### Hypergraphs, containment, Turan numbers and Turan density -/

/-- The `r`-uniform hypergraph on `V` with edge set `F` contains a copy of the hypergraph on `W`
with edge set `H`: some injection of vertices maps every edge of `H` to an edge of `F`. -/
def Contains {W V : Type*} (H : Finset (Finset W)) (F : Finset (Finset V)) : Prop :=
  ∃ f : W ↪ V, ∀ e ∈ H, e.map f ∈ F

/-- `F` is an `r`-uniform hypergraph on `V` which contains no copy of `H`. -/
def IsFree {W V : Type*} (r : ℕ) (H : Finset (Finset W)) (F : Finset (Finset V)) : Prop :=
  (F : Set (Finset V)).Sized r ∧ ¬ Contains H F

open Classical in
/-- The Turan number: the largest number of edges of an `H`-free `r`-uniform hypergraph
on `n` vertices. -/
noncomputable def ex {W : Type*} (r : ℕ) (H : Finset (Finset W)) (n : ℕ) : ℕ :=
  (univ.filter (fun F : Finset (Finset (Fin n)) => IsFree r H F)).sup card

/-- The Turan density `lim ex(n, H) / binom(n, r)`. The limit exists by
`tendsto_turanDensity`. -/
noncomputable def turanDensity {W : Type*} (r : ℕ) (H : Finset (Finset W)) : ℝ :=
  Filter.limUnder atTop (fun n : ℕ => (ex r H n : ℝ) / (n.choose r : ℝ))

theorem card_le_ex {W : Type*} {r n : ℕ} {H : Finset (Finset W)} {F : Finset (Finset (Fin n))}
    (hF : IsFree r H F) : F.card ≤ ex r H n := by
  classical
  unfold ex
  exact le_sup (f := card) (by simpa using hF)

theorem ex_le {W : Type*} {r n b : ℕ} {H : Finset (Finset W)}
    (h : ∀ F : Finset (Finset (Fin n)), IsFree r H F → F.card ≤ b) : ex r H n ≤ b := by
  classical
  unfold ex
  exact Finset.sup_le fun F hF => h F (by simpa using hF)

/-- Delete one vertex and average. -/
theorem ex_succ_mul_le {W : Type*} (r n : ℕ) (H : Finset (Finset W)) :
    ex r H (n + 1) * (n + 1 - r) ≤ (n + 1) * ex r H n := by
  classical
  suffices h : ∀ F : Finset (Finset (Fin (n+1))), IsFree r H F →
      F.card * (n + 1 - r) ≤ (n + 1) * ex r H n by
    rcases Nat.eq_zero_or_pos (n + 1 - r) with h0 | h0
    · simp [h0]
    · rw [← Nat.le_div_iff_mul_le h0]
      exact ex_le fun F hF => (Nat.le_div_iff_mul_le h0).2 (h F hF)
  intro F hF
  let G : Fin (n+1) → Finset (Finset (Fin n)) := fun v =>
    univ.filter fun e => e.map (Fin.succAboveEmb v) ∈ F
  have hG : ∀ v, IsFree r H (G v) := by
    intro v
    constructor
    · intro e he
      have : e.map (Fin.succAboveEmb v) ∈ F := by simpa [G] using he
      simpa using hF.1 this
    · rintro ⟨f, hf⟩
      refine hF.2 ⟨f.trans (Fin.succAboveEmb v), fun e he => ?_⟩
      have := hf e he
      rw [← Finset.map_map]
      simpa [G] using this
  have hcard : ∀ v, (F.filter (fun e => v ∉ e)).card ≤ (G v).card := by
    intro v
    have hsub : F.filter (fun e => v ∉ e) ⊆
        (G v).image (fun e => e.map (Fin.succAboveEmb v)) := by
      intro e he
      rw [mem_filter] at he
      rw [mem_image]
      have key : (univ.filter fun x => v.succAbove x ∈ e).map
          (Fin.succAboveEmb v) = e := by
        ext y
        simp only [mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          have hne : y ≠ v := fun h => he.2 (h ▸ hy)
          obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨x, hy, rfl⟩
      refine ⟨univ.filter fun x => v.succAbove x ∈ e, ?_, key⟩
      simp only [G, mem_filter, mem_univ, true_and]
      rw [key]
      exact he.1
    exact (card_le_card hsub).trans card_image_le
  calc F.card * (n + 1 - r) = ∑ e ∈ F, (univ.filter (fun v => v ∉ e)).card := by
        rw [Finset.sum_const_nat]
        intro e he
        have h1 : e.card = r := hF.1 he
        have : (univ.filter (fun v => v ∉ e)) = eᶜ := by ext; simp
        rw [this, card_compl, h1, Fintype.card_fin]
    _ = ∑ v, (F.filter (fun e => v ∉ e)).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ _v : Fin (n+1), ex r H n := sum_le_sum fun v _ => (hcard v).trans (card_le_ex (hG v))
    _ = (n + 1) * ex r H n := by simp

theorem ex_div_succ_le {W : Type*} (r : ℕ) (H : Finset (Finset W)) {n : ℕ} (hn : r ≤ n) :
    (ex r H (n + 1) : ℝ) / ((n + 1).choose r : ℝ) ≤ (ex r H n : ℝ) / (n.choose r : ℝ) := by
  have h1 : 0 < ((n+1).choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [div_le_div_iff₀ h1 h2]
  have h3 := ex_succ_mul_le r n H
  have h4 : (n+1).choose r * (n + 1 - r) = (n + 1) * n.choose r := by
    rw [mul_comm (n+1)]; exact (Nat.choose_mul_succ_eq n r).symm
  have h5 : 0 < n + 1 - r := by omega
  have h6 : ex r H (n+1) * n.choose r ≤ ex r H n * (n+1).choose r := by
    apply Nat.le_of_mul_le_mul_right (c := (n + 1 - r) * (n+1)) _ (by positivity)
    calc ex r H (n+1) * n.choose r * ((n + 1 - r) * (n+1))
        = (ex r H (n+1) * (n+1-r)) * ((n + 1) * n.choose r) := by ring
      _ ≤ ((n+1) * ex r H n) * ((n + 1) * n.choose r) := Nat.mul_le_mul_right _ h3
      _ = ((n+1) * ex r H n) * ((n+1).choose r * (n + 1 - r)) := by rw [h4]
      _ = _ := by ring
  exact_mod_cast h6

theorem ex_div_antitone {W : Type*} (r : ℕ) (H : Finset (Finset W)) :
    Antitone (fun n : ℕ => (ex r H (n + r) : ℝ) / ((n + r).choose r : ℝ)) := by
  apply antitone_nat_of_succ_le
  intro n
  have := ex_div_succ_le r H (n := n + r) (by omega)
  rwa [show n + 1 + r = n + r + 1 by ring]

/-- The limit defining the Turan density exists, for every forbidden hypergraph. -/
theorem tendsto_turanDensity {W : Type*} (r : ℕ) (H : Finset (Finset W)) :
    Tendsto (fun n : ℕ => (ex r H n : ℝ) / (n.choose r : ℝ)) atTop (𝓝 (turanDensity r H)) := by
  apply tendsto_nhds_limUnder
  refine ⟨_, (tendsto_add_atTop_iff_nat r).1 (tendsto_atTop_ciInf (ex_div_antitone r H) ?_)⟩
  exact ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩

theorem turanDensity_le_div {W : Type*} (r : ℕ) (H : Finset (Finset W)) {n : ℕ} (hn : r ≤ n) :
    turanDensity r H ≤ (ex r H n : ℝ) / (n.choose r : ℝ) := by
  have h := (ex_div_antitone r H).le_of_tendsto
    ((tendsto_add_atTop_iff_nat r).2 (tendsto_turanDensity r H)) (n - r)
  simpa [Nat.sub_add_cancel hn] using h

theorem le_turanDensity {W : Type*} (r : ℕ) (H : Finset (Finset W)) {x : ℝ}
    (h : ∀ n, r ≤ n → x * (n.choose r : ℝ) ≤ ex r H n) : x ≤ turanDensity r H := by
  apply ge_of_tendsto (tendsto_turanDensity r H)
  filter_upwards [eventually_ge_atTop r] with n hn
  have h2 : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [le_div_iff₀ h2]
  exact h n hn

/-! ### Forbidding `k` facets of an `(r+1)`-set -/

/-- An `r`-subset of an `(r+1)`-set is a facet. -/
theorem facet {X : Type*} [DecidableEq X] {r : ℕ} (e U : Finset X) (heU : e ⊆ U)
    (he : e.card = r) (hU : U.card = r + 1) : ∃ v ∈ U, e = U.erase v := by
  obtain ⟨v, hv⟩ := card_eq_one.1 (show (U \ e).card = 1 by
    rw [card_sdiff_of_subset heU]; omega)
  have hv' : v ∈ U \ e := by rw [hv]; exact mem_singleton_self v
  rw [Finset.mem_sdiff] at hv'
  refine ⟨v, hv'.1, eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    exact mem_erase.2 ⟨fun h => hv'.2 (h ▸ hx), heU hx⟩
  · rw [card_erase_of_mem hv'.1]; omega

/-- For an `r`-uniform hypergraph `H` on `r+1` vertices with `k` edges, being `H`-free means
that every `(r+1)`-set of vertices spans fewer than `k` edges. In particular the property
depends only on `k`. -/
theorem not_contains_iff {V : Type*} [DecidableEq V] {r k : ℕ}
    {H : Finset (Finset (Fin (r+1)))} (hH : (H : Set (Finset (Fin (r+1)))).Sized r)
    (hk : H.card = k) {F : Finset (Finset V)} (hF : (F : Set (Finset V)).Sized r) :
    ¬ Contains H F ↔ ∀ U : Finset V, U.card = r + 1 → (F.filter (· ⊆ U)).card < k := by
  classical
  constructor
  · intro hc U hU
    by_contra hlt
    push Not at hlt
    apply hc
    -- vertices whose facets are in `F`, resp. `H`
    let I : Finset (Fin (r+1)) := univ.filter fun i => univ.erase i ∈ H
    let J : Finset V := U.filter fun v => U.erase v ∈ F
    have hI : I.card = k := by
      rw [← hk]
      apply card_bij (fun i _ => univ.erase i)
      · intro i hi; simpa [I] using hi
      · intro i _ j _ hij
        by_contra hne
        have : j ∈ (univ.erase i : Finset (Fin (r+1))) := by simp [Ne.symm hne]
        rw [hij] at this
        simp at this
      · intro e he
        obtain ⟨v, -, hv⟩ := facet e univ (subset_univ _) (hH he) (by simp)
        exact ⟨v, by simpa [I, ← hv] using he, hv.symm⟩
    have hJ : k ≤ J.card := by
      refine hlt.trans ?_
      have : F.filter (· ⊆ U) ⊆ J.image (fun v => U.erase v) := by
        intro e he
        rw [mem_filter] at he
        obtain ⟨v, hvU, hv⟩ := facet e U he.2 (hF he.1) hU
        exact mem_image.2 ⟨v, by simpa [J, ← hv] using ⟨hvU, he.1⟩, hv.symm⟩
      exact (card_le_card this).trans card_image_le
    obtain ⟨J', hJ', hJ'c⟩ := exists_subset_card_eq hJ
    -- bijection `Fin (r+1) ≃ U` sending `I` to `J'`
    have e1 : I ≃ J' := Fintype.equivOfCardEq (by simp [hI, hJ'c])
    have hJU : J' ⊆ U := hJ'.trans (filter_subset _ _)
    have e2 : {x // x ∉ I} ≃ {x : V // x ∈ U \ J'} := Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl]
      simp only [Fintype.card_fin, Fintype.card_coe, card_sdiff_of_subset hJU]
      omega)
    let g : Fin (r+1) → V := fun x => if h : x ∈ I then (e1 ⟨x, h⟩ : V) else (e2 ⟨x, h⟩ : V)
    have g1 : ∀ x (h : x ∈ I), g x = e1 ⟨x, h⟩ := fun x h => by simp [g, h]
    have g2 : ∀ x (h : x ∉ I), g x = e2 ⟨x, h⟩ := fun x h => by simp [g, h]
    have g1' : ∀ x, x ∈ I → g x ∈ J' := fun x h => by rw [g1 x h]; exact (e1 ⟨x, h⟩).2
    have g2' : ∀ x, x ∉ I → g x ∈ U \ J' := fun x h => by rw [g2 x h]; exact (e2 ⟨x, h⟩).2
    have ginj : Function.Injective g := by
      intro x y hxy
      by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
      · rw [g1 x hx, g1 y hy] at hxy
        simpa using e1.injective (Subtype.ext hxy)
      · exact absurd (hxy ▸ g1' x hx) (mem_sdiff.1 (g2' y hy)).2
      · exact absurd (hxy ▸ g1' y hy) (mem_sdiff.1 (g2' x hx)).2
      · rw [g2 x hx, g2 y hy] at hxy
        simpa using e2.injective (Subtype.ext hxy)
    have gU : ∀ x, g x ∈ U := fun x => by
      by_cases hx : x ∈ I
      · exact hJU (g1' x hx)
      · exact (mem_sdiff.1 (g2' x hx)).1
    have himg : univ.map ⟨g, ginj⟩ = U := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, -, rfl⟩ := mem_map.1 hy
        exact gU x
      · simp [hU]
    refine ⟨⟨g, ginj⟩, fun e he => ?_⟩
    obtain ⟨v, -, rfl⟩ := facet e univ (subset_univ _) (hH he) (by simp)
    rw [Finset.map_erase, himg]
    have hv : v ∈ I := by simpa [I] using he
    exact (mem_filter.1 (hJ' (g1' v hv))).2
  · rintro h ⟨f, hf⟩
    have h1 := h (univ.map f) (by simp)
    have h2 : H.map (mapEmbedding f).toEmbedding ⊆ F.filter (· ⊆ univ.map f) := by
      intro e he
      obtain ⟨e', he', rfl⟩ := mem_map.1 he
      rw [mem_filter]
      exact ⟨hf e' he', map_subset_map.2 (subset_univ _)⟩
    have := card_le_card h2
    rw [card_map, hk] at this
    omega

/-- The elementary upper bound, for all `k ≥ 1`. -/
theorem turanDensity_le {r k : ℕ} (hk1 : 1 ≤ k) {H : Finset (Finset (Fin (r+1)))}
    (hH : (H : Set (Finset (Fin (r+1)))).Sized r) (hk : H.card = k) :
    turanDensity r H ≤ ((k : ℝ) - 1) / ((r : ℝ) + 1) := by
  refine (turanDensity_le_div r H (Nat.le_succ r)).trans ?_
  have h1 : ex r H (r+1) ≤ k - 1 := by
    apply ex_le
    intro F hF
    have := (not_contains_iff hH hk hF.1).1 hF.2 univ (by simp)
    simp only [subset_univ, filter_true] at this
    omega
  have h2 : (r+1).choose r = r + 1 := by simp
  rw [h2]
  push_cast
  gcongr
  have h3 : (ex r H (r+1) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_sub hk1] at h3
  simpa using h3

/-! ### From random families to dense free hypergraphs -/

/-- Averaging over a finite sample space and taking a union of `a` choices. -/
theorem exists_union {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] [Nonempty Ω]
    (r b : ℕ) (G : Ω → Finset (Finset V)) (hs : ∀ ω, (G ω : Set (Finset V)).Sized r)
    (hcap : ∀ ω, ∀ U : Finset V, U.card = r + 1 → ((G ω).filter (· ⊆ U)).card ≤ b)
    (p : ℝ) (hp1 : p ≤ 1)
    (hp : ∀ E : Finset V, E.card = r →
      p * Fintype.card Ω ≤ (univ.filter (fun ω => E ∈ G ω)).card) (a : ℕ) :
    ∃ F : Finset (Finset V), (F : Set (Finset V)).Sized r ∧
      (∀ U : Finset V, U.card = r + 1 → (F.filter (· ⊆ U)).card ≤ a * b) ∧
      (1 - (1 - p) ^ a) * ((Fintype.card V).choose r : ℝ) ≤ F.card := by
  classical
  induction a with
  | zero => exact ⟨∅, by simp [Set.Sized], by simp, by simp⟩
  | succ a ih =>
    obtain ⟨F, hF1, hF2, hF3⟩ := ih
    have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    set N : Finset (Finset V) := powersetCard r univ with hN
    have hNc : (N.card : ℝ) = (Fintype.card V).choose r := by simp [hN]
    have hFN : F ⊆ N := fun e he => by simpa [hN, mem_powersetCard] using hF1 he
    have key : ∃ ω, p * ((N \ F).card : ℝ) ≤ ((N \ F).filter (fun E => E ∈ G ω)).card := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ ω, (((N \ F).filter (fun E => E ∈ G ω)).card : ℝ) <
          ∑ _ω : Ω, p * ((N \ F).card : ℝ) :=
        sum_lt_sum_of_nonempty univ_nonempty fun ω _ => hcon ω
      have h2 : ∑ ω, (((N \ F).filter (fun E => E ∈ G ω)).card : ℝ) =
          ∑ E ∈ N \ F, ((univ.filter (fun ω => E ∈ G ω)).card : ℝ) := by
        simp only [card_filter, Nat.cast_sum]
        exact sum_comm
      have h3 : ∑ _E ∈ N \ F, p * (Fintype.card Ω : ℝ) ≤
          ∑ E ∈ N \ F, ((univ.filter (fun ω => E ∈ G ω)).card : ℝ) :=
        sum_le_sum fun E hE => hp E (by
          have := (mem_sdiff.1 hE).1
          simpa [hN, mem_powersetCard] using this)
      rw [h2] at h1
      simp only [sum_const, card_univ, nsmul_eq_mul] at h1 h3
      nlinarith
    obtain ⟨ω, hω⟩ := key
    refine ⟨F ∪ G ω, ?_, ?_, ?_⟩
    · intro e he
      rcases mem_union.1 (mem_coe.1 he) with h | h
      · exact hF1 h
      · exact hs ω h
    · intro U hU
      rw [filter_union]
      refine (card_union_le _ _).trans ?_
      have := hF2 U hU
      have := hcap ω U hU
      rw [Nat.succ_mul]; omega
    · have h1 : F ∪ ((N \ F).filter (fun E => E ∈ G ω)) ⊆ F ∪ G ω := by
        apply union_subset_union_right
        intro e he
        exact (mem_filter.1 he).2
      have h2 : (F ∪ ((N \ F).filter (fun E => E ∈ G ω))).card =
          F.card + ((N \ F).filter (fun E => E ∈ G ω)).card := by
        apply card_union_of_disjoint
        apply disjoint_left.2
        intro e he he'
        exact (mem_sdiff.1 (mem_filter.1 he').1).2 he
      have h3 := card_le_card h1
      rw [h2] at h3
      have h4 : (F.card : ℝ) + ((N \ F).filter (fun E => E ∈ G ω)).card ≤ (F ∪ G ω).card := by
        exact_mod_cast h3
      have h5 : ((N \ F).card : ℝ) = N.card - F.card := by
        rw [card_sdiff_of_subset hFN, Nat.cast_sub (card_le_card hFN)]
      rw [h5, hNc] at hω
      rw [pow_succ]
      nlinarith

/-- A random-family bound gives a lower bound for the Turan density. -/
theorem le_turanDensity_of_random {r k a b : ℕ} {H : Finset (Finset (Fin (r+1)))}
    (hH : (H : Set (Finset (Fin (r+1)))).Sized r) (hk : H.card = k) (hab : a * b < k)
    (p : ℝ) (hp1 : p ≤ 1)
    (h : ∀ n, r ≤ n → ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (G : Ω → Finset (Finset (Fin n))), (∀ ω, (G ω : Set (Finset (Fin n))).Sized r) ∧
      (∀ ω, ∀ U : Finset (Fin n), U.card = r + 1 → ((G ω).filter (· ⊆ U)).card ≤ b) ∧
      ∀ E : Finset (Fin n), E.card = r →
        p * Fintype.card Ω ≤ (Finset.card {ω | E ∈ G ω} : ℝ)) :
    1 - (1 - p) ^ a ≤ turanDensity r H := by
  classical
  apply le_turanDensity
  intro n hn
  obtain ⟨Ω, _, _, G, h1, h2, h3⟩ := h n hn
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_union r b G h1 h2 p hp1 (by
    intro E hE; convert h3 E hE) a
  rw [Fintype.card_fin] at hF3
  refine hF3.trans ?_
  have : IsFree r H F := ⟨hF1, (not_contains_iff hH hk hF1).2 fun U hU =>
    (hF2 U hU).trans_lt hab⟩
  exact_mod_cast card_le_ex this

/-! ### Counting tools -/

/-- The fibres of a surjective homomorphism of finite groups have equal size. -/
theorem card_preimage_mul {G K : Type*} [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K]
    [DecidableEq K] (φ : G →+ K) (hφ : Function.Surjective φ) (T : Finset K) :
    (univ.filter (fun g => φ g ∈ T)).card * Fintype.card K = T.card * Fintype.card G := by
  classical
  have hfib : ∀ k : K, (univ.filter (fun g => φ g = k)).card =
      (univ.filter (fun g => φ g = 0)).card := by
    intro k
    obtain ⟨g0, rfl⟩ := hφ k
    apply card_bij (fun g _ => g - g0)
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      rw [map_sub, hg, sub_self]
    · intro a _ b _ h; simpa using h
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      exact ⟨g + g0, by simp [hg], by simp⟩
  have h1 : ∀ T : Finset K, (univ.filter (fun g => φ g ∈ T)).card =
      T.card * (univ.filter (fun g => φ g = 0)).card := by
    intro T
    rw [card_eq_sum_card_fiberwise (f := φ) (t := T) (by intro g hg; simpa using hg)]
    rw [sum_const_nat]
    intro k hk
    rw [← hfib k]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro rfl; exact ⟨hk, rfl⟩
  have h2 := h1 univ
  simp only [mem_univ, filter_true, card_univ] at h2
  rw [h1 T, h2]; ring

/-- Chernoff bound for the number of coordinates `s ∈ S` with `P s (c s)`, in counting form. -/
theorem chernoff {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (S : Finset ι) (t : ι → Finset α) (P : α → Prop) [DecidablePred P] (q a : ℕ) (hq : 0 < q)
    (ht : ∀ s ∈ S, (t s).card = q) (ha : ∀ s ∈ S, ((t s).filter P).card = a)
    (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (T : ℕ)
    (hT : (S.card : ℝ) * a / q * (1 + 2 * l) ≤ T) :
    (((Fintype.piFinset t).filter (fun c => T ≤ (S.filter (fun s => P (c s))).card)).card : ℝ) ≤
      (Fintype.piFinset t).card * Real.exp (-(T * l ^ 2 / 3)) := by
  classical
  set μ : ℝ := (S.card : ℝ) * a / q with hμ
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let w : ι → α → ℝ := fun s x => if s ∈ S ∧ P x then Real.exp l else 1
  have hw : ∀ c : ι → α, ∏ s, w s (c s) = Real.exp (l * (S.filter (fun s => P (c s))).card) := by
    intro c
    simp only [w]
    rw [prod_ite, prod_const, prod_const_one, mul_one, ← Real.exp_nat_mul]
    congr 1
    rw [mul_comm]
    congr 3
    ext s; simp
  have hs : ∀ s, ∑ x ∈ t s, w s x ≤
      (t s).card * (if s ∈ S then Real.exp ((a : ℝ) / q * (l + l ^ 2)) else 1) := by
    intro s
    by_cases h : s ∈ S
    · simp only [w, h, true_and, ite_true]
      have h1 : ∑ x ∈ t s, (if P x then Real.exp l else 1) =
          q + a * (Real.exp l - 1) := by
        rw [sum_ite, sum_const, sum_const, ha s h]
        have h2 := card_filter_add_card_filter_not (s := t s) P
        rw [ha s h, ht s h] at h2
        have h3 : (a : ℝ) + ((t s).filter (fun x => ¬ P x)).card = q := by exact_mod_cast h2
        simp only [nsmul_eq_mul, mul_one]
        linarith
      rw [h1, ht s h]
      have h4 : Real.exp l - 1 ≤ l + l ^ 2 := by
        have := Real.abs_exp_sub_one_sub_id_le (x := l) (by rw [abs_of_nonneg hl0]; exact hl1)
        have := (abs_le.1 this).2
        linarith
      have h5 := Real.add_one_le_exp ((a : ℝ) / q * (l + l ^ 2))
      calc (q : ℝ) + a * (Real.exp l - 1) ≤ q + a * (l + l ^ 2) := by gcongr
        _ = q * ((a : ℝ) / q * (l + l ^ 2) + 1) := by field_simp; ring
        _ ≤ _ := by gcongr
    · simp [w, h]
  have hsum : ∑ c ∈ Fintype.piFinset t, Real.exp (l * (S.filter (fun s => P (c s))).card) ≤
      (Fintype.piFinset t).card * Real.exp (μ * (l + l ^ 2)) := by
    calc _ = ∑ c ∈ Fintype.piFinset t, ∏ s, w s (c s) := sum_congr rfl fun c _ => (hw c).symm
      _ = ∏ s, ∑ x ∈ t s, w s x := (prod_univ_sum t w).symm
      _ ≤ ∏ s, ((t s).card * (if s ∈ S then Real.exp ((a : ℝ) / q * (l + l ^ 2)) else 1)) := by
          apply prod_le_prod₀
          · intro s _
            apply sum_nonneg
            intro x _
            simp only [w]; split_ifs <;> positivity
          · intro s _; exact hs s
      _ = _ := by
          rw [prod_mul_distrib, Fintype.card_piFinset, prod_ite_mem, univ_inter, prod_const,
            ← Real.exp_nat_mul]
          push_cast
          congr 2
          rw [hμ]; ring
  have hmark : (((Fintype.piFinset t).filter
      (fun c => T ≤ (S.filter (fun s => P (c s))).card)).card : ℝ) * Real.exp (l * T) ≤
      ∑ c ∈ Fintype.piFinset t, Real.exp (l * (S.filter (fun s => P (c s))).card) := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le)
    intro c hc
    apply Real.exp_le_exp.2
    have : (T : ℝ) ≤ (S.filter (fun s => P (c s))).card := by
      exact_mod_cast (mem_filter.1 hc).2
    gcongr
  have h6 := hmark.trans hsum
  have h7 : μ * (l + l ^ 2) - l * T ≤ -(T * l ^ 2 / 3) := by
    have hμ0 : 0 ≤ μ := by positivity
    have e1 : 0 < 1 + 2 * l := by linarith
    have e2 : μ ≤ T / (1 + 2 * l) := by rw [le_div_iff₀ e1]; exact hT
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have e3 : μ * (l + l ^ 2) ≤ T / (1 + 2 * l) * (l + l ^ 2) := by gcongr
    have e4 : T / (1 + 2 * l) * (l + l ^ 2) - l * T + T * l ^ 2 / 3 ≤ 0 := by
      have : T / (1 + 2 * l) * (l + l ^ 2) - l * T + T * l ^ 2 / 3 =
          -(T * l ^ 2 * (2 * (1 - l)) / (3 * (1 + 2 * l))) := by field_simp; ring
      rw [this, neg_nonpos]
      have : 0 ≤ 1 - l := by linarith
      positivity
    linarith
  calc _ = (((Fintype.piFinset t).filter
      (fun c => T ≤ (S.filter (fun s => P (c s))).card)).card : ℝ) * Real.exp (l * T) *
        Real.exp (-(l * T)) := by rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ (Fintype.piFinset t).card * Real.exp (μ * (l + l ^ 2)) * Real.exp (-(l * T)) := by gcongr
    _ = (Fintype.piFinset t).card * Real.exp (μ * (l + l ^ 2) - l * T) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by gcongr

/-! ### The dense range: a coloring by residues -/

/-- Color the vertices by residues modulo `q`. Keep `E` when its color sum lies in `A` and no
translate of `-A` contains more than `k - 2` of its vertices. -/
theorem dense_random {r k q : ℕ} [NeZero q] (hk : 2 ≤ k) (hr : 1 ≤ r) (A : Finset (ZMod q))
    (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hT : (r : ℝ) * A.card / q * (1 + 2 * l) ≤ (k - 1 : ℕ))
    {n : ℕ} :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (G : Ω → Finset (Finset (Fin n))), (∀ ω, (G ω : Set (Finset (Fin n))).Sized r) ∧
      (∀ ω, ∀ U : Finset (Fin n), U.card = r + 1 → ((G ω).filter (· ⊆ U)).card ≤ k - 1) ∧
      ∀ E : Finset (Fin n), E.card = r →
        ((A.card : ℝ) / q - q * Real.exp (-((k - 1 : ℕ) * l ^ 2 / 3))) * Fintype.card Ω ≤
          (Finset.card {ω | E ∈ G ω} : ℝ) := by
  classical
  let Sel : (Fin n → ZMod q) → Finset (Fin n) → Prop := fun χ E =>
    E.card = r ∧ ∑ v ∈ E, χ v ∈ A ∧
      ∀ σ : ZMod q, (E.filter (fun v => σ - χ v ∈ A)).card ≤ k - 2
  refine ⟨Fin n → ZMod q, inferInstance, inferInstance, fun χ => univ.filter (Sel χ), ?_, ?_, ?_⟩
  · intro χ E hE
    have hE : Sel χ E := by simpa using hE
    exact hE.1
  · intro χ U hU
    change ((univ.filter (Sel χ)).filter (· ⊆ U)).card ≤ k - 1
    rcases (((univ.filter (Sel χ)).filter (· ⊆ U))).eq_empty_or_nonempty with h0 | ⟨E, hE⟩
    · rw [h0]; simp
    simp only [mem_filter, mem_univ, true_and] at hE
    obtain ⟨hE, hEU⟩ := hE
    obtain ⟨u, hu, rfl⟩ := facet E U hEU hE.1 hU
    set σ := ∑ v ∈ U, χ v
    have h1 : (univ.filter (Sel χ)).filter (· ⊆ U) ⊆
        (U.filter (fun v => σ - χ v ∈ A)).image (fun v => U.erase v) := by
      intro E' hE'
      simp only [mem_filter, mem_univ, true_and] at hE'
      obtain ⟨v, hv, rfl⟩ := facet E' U hE'.2 hE'.1.1 hU
      refine mem_image.2 ⟨v, mem_filter.2 ⟨hv, ?_⟩, rfl⟩
      have := hE'.1.2.1
      rwa [sum_erase_eq_sub hv] at this
    have h2 : U.filter (fun v => σ - χ v ∈ A) ⊆
        insert u ((U.erase u).filter (fun v => σ - χ v ∈ A)) := by
      intro v hv
      rw [mem_filter] at hv
      by_cases h : v = u
      · simp [h]
      · exact mem_insert_of_mem (mem_filter.2 ⟨mem_erase.2 ⟨h, hv.1⟩, hv.2⟩)
    have h3 := (card_le_card h1).trans card_image_le
    have h4 := (card_le_card h2).trans (card_insert_le _ _)
    have h5 := hE.2.2 σ
    omega
  · intro E hE
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    obtain ⟨e0, he0⟩ : E.Nonempty := card_pos.1 (by omega)
    set N := Fintype.card (Fin n → ZMod q) with hN
    -- colorings with the right sum
    have h1 : ((univ.filter (fun χ : Fin n → ZMod q => ∑ v ∈ E, χ v ∈ A)).card : ℝ) =
        (A.card : ℝ) / q * N := by
      have := card_preimage_mul
        (AddMonoidHom.mk' (fun χ : Fin n → ZMod q => ∑ v ∈ E, χ v)
          (by intro a b; simp [sum_add_distrib])) (by
            intro z
            refine ⟨Pi.single e0 z, ?_⟩
            simp [he0]) A
      rw [ZMod.card] at this
      have h' : ((univ.filter (fun χ : Fin n → ZMod q => ∑ v ∈ E, χ v ∈ A)).card : ℝ) * q =
        A.card * N := by exact_mod_cast this
      field_simp
      linarith
    -- colorings failing concentration for one `σ`
    have h2 : ∀ σ : ZMod q, ((univ.filter (fun χ : Fin n → ZMod q =>
        k - 1 ≤ (E.filter (fun v => σ - χ v ∈ A)).card)).card : ℝ) ≤
        N * Real.exp (-((k - 1 : ℕ) * l ^ 2 / 3)) := by
      intro σ
      have hA : (univ.filter (fun z : ZMod q => σ - z ∈ A)).card = A.card := by
        apply card_bij (fun z _ => σ - z)
        · intro z hz; simpa using hz
        · intro a _ b _ h; simpa using h
        · intro z hz; exact ⟨σ - z, by simpa using hz, by simp⟩
      have := chernoff E (fun _ : Fin n => (univ : Finset (ZMod q))) (fun z => σ - z ∈ A) q A.card
        hq (by simp [ZMod.card]) (by intro _ _; exact hA) l hl0 hl1 (k-1) (by rw [hE]; exact hT)
      simpa [hN] using this
    have h3 : univ.filter (fun χ : Fin n → ZMod q => ∑ v ∈ E, χ v ∈ A) ⊆
        univ.filter (fun χ => E ∈ univ.filter (Sel χ)) ∪
        univ.biUnion (fun σ : ZMod q => univ.filter (fun χ : Fin n → ZMod q =>
          k - 1 ≤ (E.filter (fun v => σ - χ v ∈ A)).card)) := by
      intro χ hχ
      simp only [mem_filter, mem_univ, true_and] at hχ
      by_cases h : ∀ σ : ZMod q, (E.filter (fun v => σ - χ v ∈ A)).card ≤ k - 2
      · apply mem_union_left
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hE, hχ, h⟩
      · push Not at h
        obtain ⟨σ, hσ⟩ := h
        apply mem_union_right
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨σ, by omega⟩
    have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    have h5 : ((univ.filter (fun χ : Fin n → ZMod q => ∑ v ∈ E, χ v ∈ A)).card : ℝ) ≤
        (univ.filter (fun χ => E ∈ univ.filter (Sel χ))).card +
        ∑ σ : ZMod q, ((univ.filter (fun χ : Fin n → ZMod q =>
          k - 1 ≤ (E.filter (fun v => σ - χ v ∈ A)).card)).card : ℝ) := by exact_mod_cast h4
    have h6 := sum_le_sum fun (σ : ZMod q) (_ : σ ∈ univ) => h2 σ
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h6
    rw [h1] at h5
    have h7 : ((univ.filter (fun χ => E ∈ univ.filter (Sel χ))).card : ℝ) =
      (Finset.card {ω | E ∈ univ.filter (Sel ω)} : ℝ) := by congr
    rw [← h7]
    nlinarith

/-! ### Denniston's maximal arc in the affine plane -/

section Arc

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The quadratic form `x^2 + x y + eps y^2`. -/
def qf (eps : F) (p : F × F) : F := p.1 ^ 2 + p.1 * p.2 + eps * p.2 ^ 2

omit [Fintype F] [DecidableEq F] in
theorem qf_eq_zero {eps : F} (he : ∀ z : F, z ^ 2 + z ≠ eps) {p : F × F} (h : qf eps p = 0) :
    p = 0 := by
  obtain ⟨x, y⟩ := p
  simp only [qf] at h
  by_cases hy : y = 0
  · subst hy
    have : x = 0 := by simpa using h
    simp [this]
  · exfalso
    apply he (x / y)
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    field_simp
    linear_combination h - eps * y ^ 2 * h2

omit [CharP F 2] in
theorem exists_eps [CharP F 2] : ∃ eps : F, ∀ z : F, z ^ 2 + z ≠ eps := by
  by_contra hcon
  push Not at hcon
  have hs : Function.Surjective (fun z : F => z ^ 2 + z) := hcon
  have hi := Finite.injective_iff_surjective.2 hs
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have : (0 : F) = 1 := hi (by simp only; linear_combination -h2)
  exact zero_ne_one this

/-- The affine maximal arc attached to an additive subgroup `D`. -/
def arc (eps : F) (D : Finset F) : Finset (F × F) := univ.filter fun p => qf eps p ∈ D

theorem arc_line {eps : F} (he : ∀ z : F, z ^ 2 + z ≠ eps) (D : AddSubgroup F) (D' : Finset F)
    (hD' : ∀ x, x ∈ D' ↔ x ∈ D) (p d : F × F) (hd : d ≠ 0) :
    (univ.filter (fun s : F => p + s • d ∈ arc eps D')).card ≤ D'.card := by
  classical
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  set a := qf eps d with ha
  have ha0 : a ≠ 0 := fun h => hd (qf_eq_zero he h)
  set B := p.1 * d.2 + p.2 * d.1 with hB
  set f : F → F := fun s => qf eps (p + s • d) with hf
  have hfs : ∀ s, f s = qf eps p + (a * s ^ 2 + B * s) := by
    intro s
    simp only [hf, qf, ha, hB, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    linear_combination (p.1 * s * d.1 + eps * p.2 * s * d.2) * h2
  have hset : univ.filter (fun s : F => p + s • d ∈ arc eps D') =
      univ.filter (fun s => f s ∈ D') := by
    ext s; simp [arc, hf]
  rw [hset]
  by_cases hB0 : B = 0
  · apply card_le_card_of_injOn f
    · intro s hs; simpa using hs
    · intro s _ s' _ h
      rw [hfs, hfs, hB0] at h
      have h3 : a * (s - s') ^ 2 = 0 := by linear_combination h - a * s' * (s - s') * h2
      have h4 : (s - s') ^ 2 = 0 := (mul_eq_zero.1 h3).resolve_left ha0
      exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h4)
  · -- `f` never vanishes
    have hne : ∀ s, f s ≠ 0 := by
      intro s h
      have h3 := qf_eq_zero he h
      have h4 : p.1 + s * d.1 = 0 := by simpa using congrArg Prod.fst h3
      have h5 : p.2 + s * d.2 = 0 := by simpa using congrArg Prod.snd h3
      apply hB0
      rw [hB]
      linear_combination d.2 * h4 + d.1 * h5 - s * d.1 * d.2 * h2
    rcases (univ.filter (fun s => f s ∈ D')).eq_empty_or_nonempty with h0 | ⟨s1, hs1⟩
    · rw [h0]; simp
    have hs1 : f s1 ∈ D := by simpa [hD'] using hs1
    let g : F → F := fun s => a * s ^ 2 + B * s
    have hgf : ∀ s, f (s + s1) = g s + f s1 := by
      intro s
      rw [hfs, hfs]; simp only [g]
      linear_combination a * s * s1 * h2
    let Z := univ.filter (fun s => g s ∈ D')
    have hZ : (univ.filter (fun s => f s ∈ D')).card ≤ Z.card := by
      apply card_le_card_of_injOn (fun s => s - s1)
      · intro s hs
        have hs : f s ∈ D := by simpa [hD'] using hs
        have h3 := hgf (s - s1)
        rw [sub_add_cancel] at h3
        have : g (s - s1) = f s - f s1 := by rw [h3]; ring
        simp only [Z, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hD', this]
        exact D.sub_mem hs hs1
      · intro s _ s' _ h; simpa using h
    have h3 : Z.card ≤ 2 * (Z.image g).card := by
      apply card_le_mul_card_image
      intro b hb
      obtain ⟨s0, -, hs0⟩ := mem_image.1 hb
      have : Z.filter (fun s => g s = b) ⊆ {s0, s0 + B / a} := by
        intro s hs
        have h4 : g s = g s0 := by rw [(mem_filter.1 hs).2, hs0]
        simp only [g] at h4
        have h5 : (s - s0) * (a * (s - s0) + B) = 0 := by
          linear_combination h4 - a * s0 * (s - s0) * h2
        rw [mem_insert, mem_singleton]
        rcases mul_eq_zero.1 h5 with h6 | h6
        · left; linear_combination h6
        · right
          field_simp
          linear_combination h6 - B * h2
      exact (card_le_card this).trans card_le_two
    have h4 : 2 * (Z.image g).card ≤ D'.card := by
      have h5 : Disjoint (Z.image g) ((Z.image g).image (· + f s1)) := by
        rw [disjoint_left]
        intro x hx hx'
        obtain ⟨s2, -, rfl⟩ := mem_image.1 hx
        obtain ⟨y, hy, hy'⟩ := mem_image.1 hx'
        obtain ⟨s3, -, rfl⟩ := mem_image.1 hy
        rw [← hgf] at hy'
        apply hne (s2 + (s3 + s1))
        rw [hfs] at hy' ⊢
        simp only [g] at hy'
        linear_combination hy' + (a * s2 ^ 2 + B * s2 + a * s2 * (s3 + s1)) * h2
      have h6 : (Z.image g) ∪ ((Z.image g).image (· + f s1)) ⊆ D' := by
        intro x hx
        rcases mem_union.1 hx with h | h
        · obtain ⟨s, hs, rfl⟩ := mem_image.1 h
          exact (mem_filter.1 hs).2
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
          obtain ⟨s, hs, rfl⟩ := mem_image.1 hy
          rw [hD']
          exact D.add_mem ((hD' _).1 (mem_filter.1 hs).2) hs1
      have h7 := card_le_card h6
      rw [card_union_of_disjoint h5, card_image_of_injective _ (add_left_injective _)] at h7
      omega
    omega

theorem arc_card {eps : F} (he : ∀ z : F, z ^ 2 + z ≠ eps) (D : Finset F) (h0 : 0 ∈ D) :
    (D.card - 1) * Fintype.card F ≤ (arc eps D).card := by
  classical
  set q := Fintype.card F with hq
  let N : F → Finset (F × F) := fun a => univ.filter fun p => qf eps p = a
  have hN : ∀ a : F, a ≠ 0 → (N 1).card ≤ (N a).card := by
    intro a ha
    obtain ⟨s, hs⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) a
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact ha hs
    apply card_le_card_of_injOn (fun p => s • p)
    · intro p hp
      have hp : qf eps p = 1 := by simpa [N] using hp
      simp only [N, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      simp only [qf, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp ⊢
      rw [hs]
      linear_combination s ^ 2 * hp
    · intro p _ p' _ h
      exact smul_right_injective _ hs0 h
  have hN' : ∀ a : F, a ≠ 0 → (N a).card ≤ (N 1).card := by
    intro a ha
    obtain ⟨s, hs⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) a
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact ha hs
    apply card_le_card_of_injOn (fun p => s⁻¹ • p)
    · intro p hp
      have hp : qf eps p = a := by simpa [N] using hp
      simp only [N, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      simp only [qf, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp ⊢
      rw [hs] at hp
      field_simp
      linear_combination hp
    · intro p _ p' _ h
      exact smul_right_injective _ (inv_ne_zero hs0) h
  have htot : q * q = 1 + (q - 1) * (N 1).card := by
    have h1 : (univ : Finset (F × F)).card = ∑ a : F, (N a).card :=
      card_eq_sum_card_fiberwise (f := qf eps) (t := univ) (by intro x _; simp)
    rw [← add_sum_erase _ _ (mem_univ (0 : F))] at h1
    have h2 : N 0 = {0} := by
      ext p
      simp only [N, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨qf_eq_zero he, by rintro rfl; simp [qf]⟩
    rw [h2, card_singleton, sum_const_nat (m := (N 1).card) (by
      intro a ha
      exact le_antisymm (hN' a (ne_of_mem_erase ha)) (hN a (ne_of_mem_erase ha)))] at h1
    simpa [card_erase_of_mem] using h1
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hN1 : q ≤ (N 1).card := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc⟩ : ∃ c, q = c + 1 := ⟨q - 1, by omega⟩
    rw [hc] at htot hlt
    simp only [Nat.add_sub_cancel] at htot
    have : c * (N 1).card ≤ c * c := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have h3 : (arc eps D).card = ∑ a ∈ D, (N a).card := by
    rw [card_eq_sum_card_fiberwise (f := qf eps) (t := D) (by intro p hp; simpa [arc] using hp)]
    apply sum_congr rfl
    intro a ha
    congr 1
    ext p
    simp only [arc, N, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩
  rw [h3, ← add_sum_erase _ _ h0]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [← card_erase_of_mem h0, ← smul_eq_mul]
  apply card_nsmul_le_sum
  intro a ha
  exact hN1.trans (hN a (ne_of_mem_erase ha))

end Arc

/-- A field of order `2^e` whose affine plane has at least `(2^f - 1) 2^e` points forming a set
that meets every line in at most `2^f` points. -/
theorem exists_arc {e f : ℕ} (he : e ≠ 0) (hf : f ≤ e) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (C : Finset (F × F)),
      Fintype.card F = 2 ^ e ∧ (2 ^ f - 1) * 2 ^ e ≤ C.card ∧
      ∀ p d : F × F, d ≠ 0 → (univ.filter (fun s : F => p + s • d ∈ C)).card ≤ 2 ^ f := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 e) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 e) = 2 ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 e he
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative (GaloisField 2 e)) 2
    (n := f) (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, hc]
      exact pow_dvd_pow 2 hf)
  let D : AddSubgroup (GaloisField 2 e) := AddSubgroup.toSubgroup.symm K
  let D' : Finset (GaloisField 2 e) := univ.filter (· ∈ D)
  have hD' : ∀ x, x ∈ D' ↔ x ∈ D := by simp [D']
  have hDc : D'.card = 2 ^ f := by
    rw [← hK, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquiv Multiplicative.ofAdd fun x => hD' x)
  obtain ⟨eps, heps⟩ := exists_eps (F := GaloisField 2 e)
  refine ⟨GaloisField 2 e, inferInstance, inferInstance, inferInstance, arc eps D', hc, ?_, ?_⟩
  · rw [← hDc, ← hc]
    exact arc_card heps D' ((hD' 0).2 D.zero_mem)
  · intro p d hd
    rw [← hDc]
    exact arc_line heps D D' hD' p d hd

/-! ### Random linear maps -/

section Linear

variable {F Z ι : Type*} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup Z] [Module F Z]
  [Fintype Z] [DecidableEq Z] [Fintype ι] [DecidableEq ι]

/-- A choice `K` of a vector for each coordinate, viewed as a linear map. -/
def ev (K : ι → Z) (c : ι → F) : Z := ∑ s, c s • K s

/-- `c` is supported on `S`. -/
def Supp (S : Finset ι) (c : ι → F) : Prop := ∀ s, s ∉ S → c s = 0

omit [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z] [DecidableEq ι] in
theorem ev_sub (K : ι → Z) (c x : ι → F) : ev K (c - x) = ev K c - ev K x := by
  simp [ev, sub_smul]

omit [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z] [DecidableEq ι] in
theorem ev_smul (K : ι → Z) (a : F) (x : ι → F) : ev K (a • x) = a • ev K x := by
  simp [ev, mul_smul, smul_sum]

omit [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] in
theorem Supp.mono {S S' : Finset ι} (h : S ⊆ S') {c : ι → F} (hc : Supp S c) : Supp S' c :=
  fun s hs => hc s fun h' => hs (h h')

omit [Fintype F] [DecidableEq F] in
theorem ev_card_one (c : ι → F) (hc : c ≠ 0) (T : Finset Z) :
    (univ.filter (fun K : ι → Z => ev K c ∈ T)).card * Fintype.card Z =
      T.card * Fintype.card (ι → Z) := by
  apply card_preimage_mul (AddMonoidHom.mk' (fun K : ι → Z => ev K c)
    (by intro a b; simp [ev, sum_add_distrib]))
  obtain ⟨s0, hs0⟩ := Function.ne_iff.1 hc
  intro z
  refine ⟨Pi.single s0 ((c s0)⁻¹ • z), ?_⟩
  simp only [AddMonoidHom.mk'_apply, ev]
  rw [sum_eq_single s0 (by intro s _ hs; simp [hs]) (by simp)]
  simp only [Pi.single_eq_same]
  rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]

omit [Fintype F] [DecidableEq F] in
theorem ev_card_two (c x : ι → F) (hc : c ≠ 0) (hx : ∀ a : F, x ≠ a • c) (T : Finset (Z × Z)) :
    (univ.filter (fun K : ι → Z => (ev K c, ev K x) ∈ T)).card * (Fintype.card Z * Fintype.card Z) =
      T.card * Fintype.card (ι → Z) := by
  rw [← Fintype.card_prod]
  apply card_preimage_mul (AddMonoidHom.mk' (fun K : ι → Z => (ev K c, ev K x))
    (by intro a b; simp [ev, sum_add_distrib]))
  obtain ⟨s0, hs0⟩ := Function.ne_iff.1 hc
  have hs0 : c s0 ≠ 0 := hs0
  set ρ := x s0 / c s0 with hρ
  obtain ⟨s1, hs1⟩ := Function.ne_iff.1 (hx ρ)
  have hs1 : x s1 - ρ * c s1 ≠ 0 := sub_ne_zero.2 hs1
  have hx0 : x s0 = ρ * c s0 := by rw [hρ]; field_simp
  have hne : s1 ≠ s0 := by rintro rfl; exact hs1 (by rw [hx0, sub_self])
  rintro ⟨a, b⟩
  set k1 : Z := (x s1 - ρ * c s1)⁻¹ • (b - ρ • a) with hk1
  set k0 : Z := (c s0)⁻¹ • (a - c s1 • k1) with hk0
  have hk1' : (x s1 - ρ * c s1) • k1 = b - ρ • a := by
    rw [hk1, smul_smul, mul_inv_cancel₀ hs1, one_smul]
  have hk0' : c s0 • k0 = a - c s1 • k1 := by
    rw [hk0, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  have hev : ∀ y : ι → F, ev (Pi.single s0 k0 + Pi.single s1 k1 : ι → Z) y =
      y s0 • k0 + y s1 • k1 := by
    intro y
    simp only [ev, Pi.add_apply, smul_add, sum_add_distrib]
    rw [sum_eq_single s0 (by intro s _ hs; simp [hs]) (by simp),
      sum_eq_single s1 (by intro s _ hs; simp [hs]) (by simp)]
    simp
  refine ⟨Pi.single s0 k0 + Pi.single s1 k1, ?_⟩
  change (ev _ c, ev _ x) = (a, b)
  rw [hev, hev]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [hk0']; abel
  · rw [hx0, mul_smul, hk0']
    have : x s1 • k1 = b - ρ • a + (ρ * c s1) • k1 := by
      rw [← hk1', ← add_smul]; congr 1; ring
    rw [this, smul_sub, mul_smul]; abel

omit [DecidableEq F] in
theorem card_supp (S : Finset ι) [DecidablePred (Supp (F := F) S)] :
    (univ.filter (Supp (F := F) S)).card = Fintype.card F ^ S.card := by
  classical
  have : univ.filter (Supp (F := F) S) =
      Fintype.piFinset (fun s => if s ∈ S then (univ : Finset F) else {0}) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Supp]
    apply forall_congr'
    intro s
    by_cases h : s ∈ S <;> simp [h]
  rw [this, Fintype.card_piFinset]
  simp only [apply_ite card, card_univ, card_singleton]
  rw [prod_ite_mem, univ_inter, prod_const]

end Linear

section Kernel

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- The codomain of the random linear map: `r` equations and a point of the affine plane. -/
abbrev Cod (F : Type*) (r : ℕ) := (Fin r → F) × (F × F)

omit [Field F] [DecidableEq F] in
theorem card_cod : Fintype.card (Cod F r) = Fintype.card F ^ (r + 2) := by
  simp [Cod, Fintype.card_prod]; ring

/-- The counting form of the union bound over possible extra kernel vectors. -/
theorem bad_card (e : Fin r → F) (he : e ≠ 0) (C : Finset (F × F)) (c : ι → F) (hc : c ≠ 0)
    (S : Finset ι) (W : Finset (Cod F r)) (hW : ∀ w ∈ W, w.1 = 0)
    (hW' : ∀ w ∈ W, ∀ a : F, a • w ∈ W) [DecidablePred fun K : ι → Cod F r =>
      ev K c ∈ ({e} ×ˢ C) ∧ ∃ x : ι → F, x ≠ 0 ∧ Supp S x ∧ ev K x ∈ W] :
    (univ.filter (fun K : ι → Cod F r => ev K c ∈ ({e} ×ˢ C) ∧
      ∃ x : ι → F, x ≠ 0 ∧ Supp S x ∧ ev K x ∈ W)).card * (Fintype.card F - 1) *
        (Fintype.card (Cod F r) * Fintype.card (Cod F r)) ≤
      Fintype.card F ^ S.card * (C.card * W.card * Fintype.card (ι → Cod F r)) := by
  classical
  set B := univ.filter (fun K : ι → Cod F r => ev K c ∈ ({e} ×ˢ C) ∧
      ∃ x : ι → F, x ≠ 0 ∧ Supp S x ∧ ev K x ∈ W) with hB
  let X := univ.filter (Supp (F := F) S)
  let R : (ι → Cod F r) → (ι → F) → Prop := fun K x =>
    ev K c ∈ ({e} ×ˢ C) ∧ x ≠ 0 ∧ ev K x ∈ W
  have h1 : B.card * (Fintype.card F - 1) ≤ ∑ K ∈ B, (X.filter (R K)).card := by
    rw [← smul_eq_mul]
    apply card_nsmul_le_sum
    intro K hK
    obtain ⟨hK1, x, hx0, hxS, hxW⟩ := (mem_filter.1 hK).2
    have : Fintype.card F - 1 = (univ.erase (0 : F)).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
    rw [this]
    apply card_le_card_of_injOn (fun a => a • x)
    · intro a ha
      have ha : a ≠ 0 := by simpa using ha
      simp only [coe_filter, Set.mem_ofPred_eq, X, R, mem_filter, mem_univ, true_and]
      refine ⟨fun s hs => by simp [hxS s hs], hK1, smul_ne_zero ha hx0, ?_⟩
      rw [ev_smul]
      exact hW' _ hxW a
    · intro a _ b _ hab
      exact smul_left_injective F hx0 hab
  have h2 : ∑ K ∈ B, (X.filter (R K)).card ≤ ∑ x ∈ X, (univ.filter (fun K => R K x)).card := by
    calc _ ≤ ∑ K, (X.filter (R K)).card :=
          sum_le_sum_of_subset (subset_univ _)
      _ = _ := by simp only [card_filter]; exact sum_comm
  have h3 : ∀ x ∈ X, (univ.filter (fun K => R K x)).card *
      (Fintype.card (Cod F r) * Fintype.card (Cod F r)) ≤
      C.card * W.card * Fintype.card (ι → Cod F r) := by
    intro x _
    by_cases hx : ∃ a : F, x = a • c
    · obtain ⟨a, rfl⟩ := hx
      have : univ.filter (fun K => R K (a • c)) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro K - ⟨h4, h5, h6⟩
        have h7 := hW _ h6
        rw [ev_smul] at h7
        have h8 : (ev K c).1 = e := by simpa using (mem_product.1 h4).1
        rw [Prod.smul_fst, h8] at h7
        rcases smul_eq_zero.1 h7 with h | h
        · exact h5 (by rw [h, zero_smul])
        · exact he h
      rw [this]; simp
    · push Not at hx
      have := ev_card_two (Z := Cod F r) c x hc hx (({e} ×ˢ C) ×ˢ W)
      rw [card_product, card_product, card_singleton, one_mul] at this
      rw [← this]
      apply Nat.mul_le_mul_right
      apply card_le_card
      intro K hK
      rw [mem_filter] at hK ⊢
      exact ⟨mem_univ _, mem_product.2 ⟨hK.2.1, hK.2.2.2⟩⟩
  calc _ ≤ (∑ x ∈ X, (univ.filter (fun K => R K x)).card) *
        (Fintype.card (Cod F r) * Fintype.card (Cod F r)) :=
          Nat.mul_le_mul_right _ (h1.trans h2)
    _ = ∑ x ∈ X, (univ.filter (fun K => R K x)).card *
        (Fintype.card (Cod F r) * Fintype.card (Cod F r)) := sum_mul _ _ _
    _ ≤ X.card • (C.card * W.card * Fintype.card (ι → Cod F r)) := sum_le_card_nsmul _ _ _ h3
    _ = _ := by rw [smul_eq_mul, card_supp]

/-- The conditions placed on a coordinate vector `c` by the random linear map `K`. -/
structure Good {J : Type*} (e : Fin r → F) (C : Finset (F × F)) (h : ℕ) (S : Finset ι)
    (T : J → Finset ι) (K : ι → Cod F r) (c : ι → F) : Prop where
  supp : Supp S c
  zeros : (S.filter (fun s => c s = 0)).card < h
  fst : (ev K c).1 = e
  snd : (ev K c).2 ∈ C
  inj : ∀ x : ι → F, Supp S x → (ev K x).1 = 0 → x = 0
  ext : ∀ (i) (x : ι → F), Supp (T i) x → ev K x = 0 → x = 0

omit [Fintype F] [DecidableEq ι] in
theorem Good.unique {J : Type*} {e : Fin r → F} {C : Finset (F × F)} {h : ℕ} {S : Finset ι}
    {T : J → Finset ι} {K : ι → Cod F r} {c c' : ι → F} (hc : Good e C h S T K c)
    (hc' : Good e C h S T K c') : c = c' := by
  refine sub_eq_zero.1 (hc.inj (c - c') ?_ ?_)
  · intro s hs; simp [hc.supp s hs, hc'.supp s hs]
  · rw [ev_sub, Prod.fst_sub, hc.fst, hc'.fst, sub_self]

open Classical in
/-- For a fixed coordinate vector `c`, a random map is good with probability nearly
`|C| / q^(r+2)`. -/
theorem good_card {J : Type*} [Fintype J] (e : Fin r → F) (he : e ≠ 0) (C : Finset (F × F))
    (h : ℕ) (S : Finset ι) (hS : S.card = r) (T : J → Finset ι) (hT : ∀ i, (T i).card ≤ r + 1)
    (c : ι → F) (hc : c ≠ 0) (hcS : Supp S c) (hcz : (S.filter (fun s => c s = 0)).card < h) :
    (C.card : ℝ) / (Fintype.card F : ℝ) ^ (r + 2) *
      (1 - 1 / ((Fintype.card F : ℝ) - 1) -
        Fintype.card J / ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1))) *
        Fintype.card (ι → Cod F r) ≤
      ((univ.filter (fun K : ι → Cod F r => Good e C h S T K c)).card : ℝ) := by
  set q := Fintype.card F with hq
  set N := Fintype.card (ι → Cod F r) with hN
  have hq2 : 1 < q := Fintype.one_lt_card
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (1 : ℝ) < q := by exact_mod_cast hq2
    linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hqs : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq2.le]; simp
  let A0 := univ.filter (fun K : ι → Cod F r => ev K c ∈ ({e} ×ˢ C))
  let W1 : Finset (Cod F r) := univ.filter (fun w => w.1 = 0)
  let A1 := univ.filter (fun K : ι → Cod F r => ev K c ∈ ({e} ×ˢ C) ∧
      ∃ x : ι → F, x ≠ 0 ∧ Supp S x ∧ ev K x ∈ W1)
  let A2 : J → Finset (ι → Cod F r) := fun i => univ.filter (fun K : ι → Cod F r =>
      ev K c ∈ ({e} ×ˢ C) ∧ ∃ x : ι → F, x ≠ 0 ∧ Supp (T i) x ∧ ev K x ∈ ({0} : Finset (Cod F r)))
  have h0 : (A0.card : ℝ) = C.card / (q : ℝ) ^ (r+2) * N := by
    have := ev_card_one (Z := Cod F r) c hc ({e} ×ˢ C)
    rw [card_product, card_singleton, one_mul, card_cod] at this
    have : (A0.card : ℝ) * (q : ℝ) ^ (r+2) = C.card * N := by exact_mod_cast this
    field_simp; linarith
  have hW1 : W1.card = q ^ 2 := by
    have : W1 = {0} ×ˢ (univ : Finset (F × F)) := by 
      ext w; simp only [W1, mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
    rw [this, card_product, card_singleton, card_univ, Fintype.card_prod]; ring
  have h1 : (A1.card : ℝ) ≤ C.card / (q : ℝ) ^ (r+2) * N * (1 / ((q : ℝ) - 1)) := by
    have := bad_card e he C c hc S W1 (by simp [W1]) (by
      intro w hw a
      simp only [W1, mem_filter, mem_univ, true_and] at hw ⊢
      rw [Prod.smul_fst, hw, smul_zero])
    rw [hW1, hS, card_cod] at this
    have h2 : (A1.card : ℝ) * ((q - 1 : ℕ) : ℝ) * ((q : ℝ) ^ (r+2) * (q : ℝ) ^ (r+2)) ≤
        (q : ℝ) ^ r * (C.card * (q : ℝ) ^ 2 * N) := by exact_mod_cast this
    rw [hqs] at h2
    rw [show (C.card : ℝ) / (q : ℝ) ^ (r+2) * N * (1 / ((q : ℝ) - 1)) =
      ((q : ℝ) ^ r * (C.card * (q : ℝ) ^ 2 * N)) /
        (((q : ℝ) - 1) * ((q : ℝ) ^ (r+2) * (q : ℝ) ^ (r+2))) by
          field_simp; ring, le_div_iff₀ (by positivity)]
    linarith
  have h2 : ∀ i, ((A2 i).card : ℝ) ≤
      C.card / (q : ℝ) ^ (r+2) * N * (1 / ((q : ℝ) * ((q : ℝ) - 1))) := by
    intro i
    have := bad_card e he C c hc (T i) {0} (by simp) (by simp)
    rw [card_singleton, card_cod] at this
    have h2 : ((A2 i).card : ℝ) * ((q - 1 : ℕ) : ℝ) * ((q : ℝ) ^ (r+2) * (q : ℝ) ^ (r+2)) ≤
        (q : ℝ) ^ (T i).card * (C.card * 1 * N) := by exact_mod_cast this
    have h3 : (q : ℝ) ^ (T i).card ≤ (q : ℝ) ^ (r+1) :=
      pow_le_pow_right₀ (by exact_mod_cast hq2.le) (hT i)
    have h4 : (q : ℝ) ^ (T i).card * (C.card * 1 * N) ≤ (q : ℝ) ^ (r+1) * (C.card * 1 * N) := by
      gcongr
    rw [hqs] at h2
    rw [show (C.card : ℝ) / (q : ℝ) ^ (r+2) * N * (1 / ((q : ℝ) * ((q : ℝ) - 1))) =
      ((q : ℝ) ^ (r+1) * (C.card * 1 * N)) /
        (((q : ℝ) - 1) * ((q : ℝ) ^ (r+2) * (q : ℝ) ^ (r+2))) by
          field_simp; ring, le_div_iff₀ (by positivity)]
    linarith
  have h3 : A0 ⊆ (univ.filter (fun K : ι → Cod F r => Good e C h S T K c)) ∪
      (A1 ∪ univ.biUnion A2) := by
    intro K hK
    have hK0 : ev K c ∈ ({e} ×ˢ C) := (mem_filter.1 hK).2
    by_cases hb1 : K ∈ A1
    · exact mem_union_right _ (mem_union_left _ hb1)
    by_cases hb2 : K ∈ univ.biUnion A2
    · exact mem_union_right _ (mem_union_right _ hb2)
    apply mem_union_left
    rw [mem_filter]
    have hK1 := mem_product.1 hK0
    refine ⟨mem_univ _, hcS, hcz, mem_singleton.1 hK1.1, hK1.2, ?_, ?_⟩
    · intro x hx hx0
      by_contra hne
      exact hb1 (mem_filter.2 ⟨mem_univ _, hK0, x, hne, hx, by simp [W1, hx0]⟩)
    · intro i x hx hx0
      by_contra hne
      exact hb2 (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hK0, x, hne, hx,
        by simp [hx0]⟩⟩)
  have h4 := (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)) _))
  have h5 : (A0.card : ℝ) ≤ (univ.filter (fun K : ι → Cod F r => Good e C h S T K c)).card +
    (A1.card + ∑ i, ((A2 i).card : ℝ)) := by exact_mod_cast h4
  have h6 := sum_le_sum fun (i : J) (_ : i ∈ univ) => h2 i
  rw [sum_const, card_univ, nsmul_eq_mul] at h6
  rw [h0] at h5
  have h7 : (Fintype.card J : ℝ) * (C.card / (q : ℝ) ^ (r+2) * N *
      (1 / ((q : ℝ) * ((q : ℝ) - 1)))) = C.card / (q : ℝ) ^ (r+2) * N *
      (Fintype.card J / ((q : ℝ) * ((q : ℝ) - 1))) := by ring
  rw [h7] at h6
  nlinarith

open Classical in
/-- Probability that some coordinate vector is good. -/
theorem exists_good_card {J : Type*} [Fintype J] (e : Fin r → F) (he : e ≠ 0) (C : Finset (F × F))
    (h : ℕ) (hr : h ≤ r) (S : Finset ι) (hS : S.card = r) (T : J → Finset ι)
    (hT : ∀ i, (T i).card ≤ r + 1) (τ β : ℝ)
    (hβ : β ≤ 1 - 1 / ((Fintype.card F : ℝ) - 1) -
        Fintype.card J / ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1))) (hβ0 : 0 ≤ β)
    (hτ : ((univ.filter (fun c : ι → F => Supp S c ∧
      h ≤ (S.filter (fun s => c s = 0)).card)).card : ℝ) ≤ τ * (Fintype.card F : ℝ) ^ r) :
    (C.card : ℝ) / (Fintype.card F : ℝ) ^ 2 * (1 - τ) * β * Fintype.card (ι → Cod F r) ≤
      ((univ.filter (fun K : ι → Cod F r => ∃ c, Good e C h S T K c)).card : ℝ) := by
  set q := Fintype.card F with hq
  set N := Fintype.card (ι → Cod F r) with hN
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  let X := univ.filter (fun c : ι → F => Supp S c ∧ (S.filter (fun s => c s = 0)).card < h)
  have hX : (1 - τ) * (q : ℝ) ^ r ≤ X.card := by
    have h1 := card_supp (F := F) S
    rw [hS] at h1
    have h2 := card_filter_add_card_filter_not (s := univ.filter (Supp (F := F) S))
      (fun c => (S.filter (fun s => c s = 0)).card < h)
    rw [filter_filter, filter_filter, h1] at h2
    simp only [not_lt] at h2
    have h3 : (X.card : ℝ) + ((univ.filter (fun c : ι → F => Supp S c ∧
      h ≤ (S.filter (fun s => c s = 0)).card)).card : ℝ) = (q : ℝ) ^ r := by exact_mod_cast h2
    linarith
  have hdisj : (univ.filter (fun K : ι → Cod F r => ∃ c, Good e C h S T K c)) =
      X.biUnion (fun c => univ.filter (fun K => Good e C h S T K c)) := by
    ext K
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, X]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, ⟨hc.supp, hc.zeros⟩, hc⟩, fun ⟨c, _, hc⟩ => ⟨c, hc⟩⟩
  rw [hdisj, card_biUnion (by
    intro c _ c' _ hne
    refine disjoint_left.2 ?_
    intro K hK hK'
    exact hne ((mem_filter.1 hK).2.unique (mem_filter.1 hK').2))]
  push_cast
  have h1 : ∀ c ∈ X, (C.card : ℝ) / (q : ℝ) ^ (r + 2) * β * N ≤
      ((univ.filter (fun K : ι → Cod F r => Good e C h S T K c)).card : ℝ) := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := (mem_filter.1 hc).2
    refine le_trans ?_ (good_card e he C h S hS T hT c ?_ hc1 hc2)
    · gcongr
    · rintro rfl
      simp [hS] at hc2
      omega
  have h2 := card_nsmul_le_sum X _ _ h1
  refine le_trans ?_ h2
  rw [nsmul_eq_mul]
  calc _ = ((1 - τ) * (q : ℝ) ^ r) * ((C.card : ℝ) / (q : ℝ) ^ (r + 2) * β * N) := by
        field_simp; ring
    _ ≤ _ := by gcongr

omit [Fintype F] in
/-- All solutions attached to one parent lie on a line, so at most `t` of them land in `C`. -/
theorem line_card {t : ℕ} (ht : 1 ≤ t) {e : Fin r → F} {C : Finset (F × F)} [Fintype F]
    (hC : ∀ p d : F × F, d ≠ 0 → (univ.filter (fun s : F => p + s • d ∈ C)).card ≤ t)
    {S S' : Finset ι} {s0 : ι} (hs0 : ∀ s ∈ S', s ≠ s0 → s ∈ S) {K : ι → Cod F r}
    (hA : ∀ x : ι → F, Supp S x → (ev K x).1 = 0 → x = 0) (hB : ∀ x : ι → F, Supp S' x → ev K x = 0 → x = 0)
    (X : Finset (ι → F)) (hX : ∀ y ∈ X, Supp S' y ∧ (ev K y).1 = e ∧ (ev K y).2 ∈ C) :
    X.card ≤ t := by
  have hA' : ∀ x : ι → F, Supp S' x → x s0 = 0 → (ev K x).1 = 0 → x = 0 := by
    intro x hx hx0 hx1
    apply hA x _ hx1
    intro s hs
    by_cases h : s = s0
    · rw [h, hx0]
    · exact hx s fun h' => hs (hs0 s h' h)
  rcases X.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
  · simp
  by_cases hall : ∀ y ∈ X, y = y0
  · have : X ⊆ {y0} := fun y hy => mem_singleton.2 (hall y hy)
    exact (card_le_card this).trans (by simpa using ht)
  push Not at hall
  obtain ⟨y1, hy1, hne⟩ := hall
  obtain ⟨a1, a2, a3⟩ := hX y0 hy0
  have hdiff : ∀ y ∈ X, Supp S' (y - y0) ∧ (ev K (y - y0)).1 = 0 := by
    intro y hy
    obtain ⟨b1, b2, b3⟩ := hX y hy
    refine ⟨fun s hs => by simp [a1 s hs, b1 s hs], ?_⟩
    rw [ev_sub, Prod.fst_sub, a2, b2, sub_self]
  set d := y1 - y0 with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨d1, d2⟩ : Supp S' d ∧ (ev K d).1 = 0 := hdiff y1 hy1
  have hds : d s0 ≠ 0 := fun h => hd0 (hA' d d1 h d2)
  have hδ : (ev K d).2 ≠ 0 := fun h => hd0 (hB d d1 (Prod.ext d2 h))
  have hpar : ∀ y ∈ X, y = y0 + ((y - y0) s0 / d s0) • d := by
    intro y hy
    obtain ⟨b1, b2⟩ := hdiff y hy
    have : (y - y0) - ((y - y0) s0 / d s0) • d = 0 := by
      apply hA'
      · intro s hs
        rw [Pi.sub_apply, b1 s hs, Pi.smul_apply, d1 s hs]; simp
      · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hds, sub_self]
      · rw [ev_sub, ev_smul, Prod.fst_sub, Prod.smul_fst, b2, d2]; simp
    rw [← sub_eq_zero, ← this]; abel
  refine le_trans ?_ (hC (ev K y0).2 (ev K d).2 hδ)
  apply card_le_card_of_injOn (fun y => (y - y0) s0 / d s0)
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    have h1 := (hX y hy).2.2
    have h2 : ev K (y - y0) = ((y - y0) s0 / d s0) • ev K d := by
      rw [← ev_smul]
      congr 1
      exact sub_eq_iff_eq_add'.2 (hpar y hy)
    rw [ev_sub] at h2
    have h3 : (ev K y).2 = (ev K y0).2 + ((y - y0) s0 / d s0) • (ev K d).2 := by
      rw [← Prod.smul_snd, ← h2]; simp
    rwa [← h3]
  · intro y hy y' hy' h
    rw [hpar y hy, hpar y' hy']
    simp only at h
    rw [h]

end Kernel

/-! ### Colors and occurrence slots -/

section Slots

variable {V : Type*} [Fintype V] [DecidableEq V] {m r : ℕ} [NeZero m]

/-- Slots `(i, j)`: the `j`-th occurrence of color `i`. -/
abbrev Slot (m r : ℕ) := ZMod m × Fin (r + 1)

/-- Number of vertices of `W` with color `i`. -/
def cnt (χ : V → ZMod m) (W : Finset V) (i : ZMod m) : ℕ := (W.filter (fun v => χ v = i)).card

/-- The initial segments of slots prescribed by a count vector. -/
def slots (r : ℕ) (a : ZMod m → ℕ) : Finset (Slot m r) := univ.filter (fun s => s.2.val < a s.1)

/-- The counts after adding one more vertex of color `i`. -/
def bump (a : ZMod m → ℕ) (i : ZMod m) : ZMod m → ℕ := fun j => a j + if j = i then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem cnt_sum (χ : V → ZMod m) (W : Finset V) : ∑ i, cnt χ W i = W.card :=
  (card_eq_sum_card_fiberwise (f := χ) (t := univ) (by intro x _; simp)).symm

omit [Fintype V] [DecidableEq V] [NeZero m] in
theorem cnt_le (χ : V → ZMod m) (W : Finset V) (i : ZMod m) : cnt χ W i ≤ W.card :=
  card_le_card (filter_subset _ _)

theorem slots_card (a : ZMod m → ℕ) (ha : ∀ i, a i ≤ r + 1) : (slots r a).card = ∑ i, a i := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by intro x _; simp)]
  apply sum_congr rfl
  intro i _
  have : (slots r a).filter (fun s => s.1 = i) =
      (univ.filter (fun j : Fin (r+1) => j.val < a i)).map ⟨fun j => (i, j), by
        intro x y h; simpa using h⟩ := by
    ext ⟨i', j⟩
    simp only [slots, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨j, h, rfl⟩
    · rintro ⟨j', h, h'⟩; cases h'; exact ⟨h, rfl⟩
  rw [this, card_map]
  have := Fin.card_filter_val_lt (n := r + 1) (m := a i)
  rw [this]; exact min_eq_right (ha i)

omit [Fintype V] [NeZero m] in
theorem cnt_erase (χ : V → ZMod m) (U : Finset V) {v : V} (hv : v ∈ U) :
    cnt χ U = bump (cnt χ (U.erase v)) (χ v) := by
  funext i
  simp only [cnt, bump]
  conv_lhs => rw [← insert_erase hv, filter_insert]
  by_cases h : χ v = i
  · rw [ite_eq_left h, ite_eq_left h.symm, card_insert_of_notMem (by simp)]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_zero]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Selection of an `r`-set `E` from a coloring and a random linear map on slots. -/
def Sel (e : Fin r → F) (C : Finset (F × F)) (h d : ℕ)
    (ω : (V → ZMod m) × (Slot m r → Cod F r)) (E : Finset V) : Prop :=
  E.card = r ∧ r ≤ (E.image ω.1).card + d ∧
    ∃ c, Good e C h (slots r (cnt ω.1 E)) (fun i => slots r (bump (cnt ω.1 E) i)) ω.2 c

omit [Fintype V] in
theorem sel_cap {t h d : ℕ} (ht : 1 ≤ t) (e : Fin r → F) (C : Finset (F × F))
    (hC : ∀ p d : F × F, d ≠ 0 → (univ.filter (fun s : F => p + s • d ∈ C)).card ≤ t)
    (ω : (V → ZMod m) × (Slot m r → Cod F r)) (U : Finset V) (hU : U.card = r + 1)
    (Fam : Finset (Finset V)) (hFam : ∀ E ∈ Fam, E ⊆ U ∧ Sel e C h d ω E) :
    Fam.card ≤ t * h + d + 1 := by
  classical
  obtain ⟨χ, K⟩ := ω
  let Vs := U.filter (fun v => Sel e C h d (χ, K) (U.erase v))
  have h1 : Fam ⊆ Vs.image (fun v => U.erase v) := by
    intro E hE
    obtain ⟨hE1, hE2⟩ := hFam E hE
    obtain ⟨v, hv, rfl⟩ := facet E U hE1 hE2.1 hU
    exact mem_image.2 ⟨v, mem_filter.2 ⟨hv, hE2⟩, rfl⟩
  refine ((card_le_card h1).trans card_image_le).trans ?_
  rcases Vs.eq_empty_or_nonempty with h0 | ⟨v0, hv0⟩
  · rw [h0]; simp
  obtain ⟨hv0U, hv0S⟩ := mem_filter.1 hv0
  -- the vertices whose deletion is selected
  have hVsU : Vs ⊆ U := filter_subset _ _
  have h2 : U.card ≤ (U.image χ).card + (U.card - (U.image χ).card) := by omega
  have h3 : (U.image χ).card ≤ (Vs.image χ).card + (U \ Vs).card := by
    have : U.image χ ⊆ Vs.image χ ∪ (U \ Vs).image χ := by
      rw [← image_union, union_sdiff_of_subset hVsU]
    exact (card_le_card this).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  have h4 : (U \ Vs).card = U.card - Vs.card := card_sdiff_of_subset hVsU
  have h4' : Vs.card ≤ U.card := card_le_card hVsU
  have h5 : r ≤ (U.image χ).card + d := by
    refine hv0S.2.1.trans (Nat.add_le_add_right (card_le_card ?_) _)
    exact image_subset_image (erase_subset _ _)
  suffices h6 : (Vs.image χ).card ≤ t * h by omega
  -- last slots
  have hcU : ∀ i, cnt χ U i ≤ r + 1 := fun i => hU ▸ cnt_le χ U i
  let last : ZMod m → Slot m r := fun i => (i, ⟨cnt χ U i - 1, by have := hcU i; omega⟩)
  have hlast : ∀ v ∈ U, last (χ v) ∈ slots r (cnt χ U) ∧
      last (χ v) ∉ slots r (cnt χ (U.erase v)) ∧
      ∀ s ∈ slots r (cnt χ U), s ≠ last (χ v) → s ∈ slots r (cnt χ (U.erase v)) := by
    intro v hv
    have hb := cnt_erase χ U hv
    have hb1 : cnt χ U (χ v) = cnt χ (U.erase v) (χ v) + 1 := by rw [hb]; simp [bump]
    refine ⟨?_, ?_, ?_⟩
    · simp only [slots, last, mem_filter, mem_univ, true_and]; omega
    · simp only [slots, last, mem_filter, mem_univ, true_and]; omega
    · rintro ⟨i, j⟩ hs hne
      simp only [slots, mem_filter, mem_univ, true_and] at hs ⊢
      by_cases hi : i = χ v
      · subst hi
        have : j.val ≠ cnt χ U (χ v) - 1 := by
          intro hj; apply hne; simp only [last, Prod.mk.injEq, true_and]; exact Fin.ext hj
        omega
      · rw [hb] at hs; simpa [bump, hi] using hs
  have hex : ∀ v : V, ∃ c : Slot m r → F, v ∈ Vs → Good e C h (slots r (cnt χ (U.erase v)))
      (fun i => slots r (bump (cnt χ (U.erase v)) i)) K c := by
    intro v
    by_cases hv : v ∈ Vs
    · obtain ⟨c, hc⟩ := (mem_filter.1 hv).2.2.2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose c hc using hex
  have hsuppU : ∀ v ∈ Vs, Supp (slots r (cnt χ U)) (c v) := by
    intro v hv
    refine (hc v hv).supp.mono ?_
    intro s hs
    have hb := cnt_erase χ U (hVsU hv)
    rw [hb]
    exact mem_filter.2 ⟨mem_univ _, Nat.lt_add_right _ (mem_filter.1 hs).2⟩
  let X := Vs.image c
  have hXcard : X.card ≤ t := by
    refine line_card (e := e) ht hC (hlast v0 hv0U).2.2 (hc v0 hv0).inj
      (S' := slots r (cnt χ U)) (K := K) ?_ X ?_
    · intro x hx
      apply (hc v0 hv0).ext (χ v0) x
      rwa [← cnt_erase χ U hv0U]
    · intro y hy
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
      exact ⟨hsuppU v hv, (hc v hv).fst, (hc v hv).snd⟩
  have hsub : Vs.image χ ⊆ X.biUnion
      (fun y => ((slots r (cnt χ U)).filter (fun s => y s = 0)).image Prod.fst) := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
    refine mem_biUnion.2 ⟨c v, mem_image_of_mem _ hv, mem_image.2 ⟨last (χ v), ?_, rfl⟩⟩
    exact mem_filter.2 ⟨(hlast v (hVsU hv)).1, (hc v hv).supp _ (hlast v (hVsU hv)).2.1⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ h ?_).trans
    (Nat.mul_le_mul_right _ hXcard))
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
  refine card_image_le.trans ?_
  have : (slots r (cnt χ U)).filter (fun s => c v s = 0) ⊆
      insert (last (χ v)) ((slots r (cnt χ (U.erase v))).filter (fun s => c v s = 0)) := by
    intro s hs
    rw [mem_filter] at hs
    by_cases h : s = last (χ v)
    · rw [h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.2 ⟨(hlast v (hVsU hv)).2.2 s hs.1 h, hs.2⟩)
  have h7 := (card_le_card this).trans (card_insert_le _ _)
  have h8 := (hc v hv).zeros
  omega

/-! ### Repeated colors are rare -/

omit [Fintype V] [NeZero m] in
theorem card_le_image_add (χ : V → ZMod m) (E : Finset V) :
    E.card ≤ (E.image χ).card + (E.offDiag.filter (fun p => χ p.1 = χ p.2)).card := by
  classical
  let R := (E.offDiag.filter (fun p => χ p.1 = χ p.2)).image Prod.fst
  have h1 : (E \ R).card ≤ (E.image χ).card := by
    apply card_le_card_of_injOn χ
    · intro v hv; exact mem_image_of_mem _ (mem_sdiff.1 hv).1
    · intro u hu v hv huv
      by_contra hne
      have hu' := mem_sdiff.1 hu
      apply hu'.2
      exact mem_image.2 ⟨(u, v), mem_filter.2 ⟨mem_offDiag.2 ⟨hu'.1, (mem_sdiff.1 hv).1, hne⟩,
        huv⟩, rfl⟩
  have h2 : R.card ≤ _ := card_image_le
  have h3 : E.card ≤ (E \ R).card + R.card := by
    rw [← card_union_of_disjoint sdiff_disjoint]
    exact card_le_card (by rw [sdiff_union_self_eq_union]; exact subset_union_left)
  omega

theorem few_repeats (E : Finset V) (hE : E.card = r) (d : ℕ) :
    (1 - (r : ℝ) ^ 2 / (m * (d + 1))) * Fintype.card (V → ZMod m) ≤
      ((univ.filter (fun χ : V → ZMod m => r ≤ (E.image χ).card + d)).card : ℝ) := by
  classical
  set N := Fintype.card (V → ZMod m) with hN
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let Bad := univ.filter (fun χ : V → ZMod m => ¬ r ≤ (E.image χ).card + d)
  have h1 : (d + 1) * Bad.card ≤
      ∑ χ : V → ZMod m, (E.offDiag.filter (fun p => χ p.1 = χ p.2)).card := by
    calc _ = Bad.card • (d + 1) := by rw [smul_eq_mul, mul_comm]
      _ ≤ ∑ χ ∈ Bad, (E.offDiag.filter (fun p => χ p.1 = χ p.2)).card := by
          apply card_nsmul_le_sum
          intro χ hχ
          have h2 := (mem_filter.1 hχ).2
          have h3 := card_le_image_add χ E
          omega
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have h2 : ∑ χ : V → ZMod m, (E.offDiag.filter (fun p => χ p.1 = χ p.2)).card =
      ∑ p ∈ E.offDiag, (univ.filter (fun χ : V → ZMod m => χ p.1 = χ p.2)).card := by
    simp only [card_filter]; exact sum_comm
  have h3 : ∀ p ∈ E.offDiag, (univ.filter (fun χ : V → ZMod m => χ p.1 = χ p.2)).card * m = N := by
    intro p hp
    have hne := (mem_offDiag.1 hp).2.2
    have := card_preimage_mul (AddMonoidHom.mk' (fun χ : V → ZMod m => χ p.1 - χ p.2)
      (by intro a b; simp only [Pi.add_apply]; ring)) (by
        intro z
        refine ⟨Pi.single p.1 z, ?_⟩
        simp [hne.symm]) {0}
    rw [ZMod.card, card_singleton, one_mul] at this
    rw [hN, ← this]
    congr 2
    ext χ
    simp [sub_eq_zero]
  have h4 : (∑ p ∈ E.offDiag, (univ.filter (fun χ : V → ZMod m => χ p.1 = χ p.2)).card) * m ≤
      r ^ 2 * N := by
    rw [sum_mul, sum_congr rfl h3, sum_const, smul_eq_mul]
    apply Nat.mul_le_mul_right
    rw [offDiag_card, hE, sq]
    exact Nat.sub_le _ _
  have h5 : (d + 1) * Bad.card * m ≤ r ^ 2 * N :=
    (Nat.mul_le_mul_right _ (h1.trans h2.le)).trans h4
  have h6 : (((d : ℝ) + 1) * Bad.card) * m ≤ (r : ℝ) ^ 2 * N := by exact_mod_cast h5
  have h7 : ((univ.filter (fun χ : V → ZMod m => r ≤ (E.image χ).card + d)).card : ℝ) +
      Bad.card = N := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (V → ZMod m)))
      (fun χ => r ≤ (E.image χ).card + d)
    rw [card_univ] at this
    exact_mod_cast this
  have h8 : (Bad.card : ℝ) ≤ (r : ℝ) ^ 2 / (m * (d + 1)) * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  linarith

end Slots

/-- The random construction in the sparse range. The parameters are those of the written proof. -/
theorem sparse_random {r m t h d : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (ht : 1 ≤ t) (hh : h ≤ r)
    {F : Type} [Field F] [Fintype F] [DecidableEq F] (C : Finset (F × F))
    (hC : ∀ p d : F × F, d ≠ 0 → (univ.filter (fun s : F => p + s • d ∈ C)).card ≤ t)
    (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hT : (r : ℝ) / Fintype.card F * (1 + 2 * l) ≤ h) (β : ℝ)
    (hβ : β ≤ 1 - 1 / ((Fintype.card F : ℝ) - 1) -
        m / ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1))) (hβ0 : 0 ≤ β) {n : ℕ} :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (G : Ω → Finset (Finset (Fin n))), (∀ ω, (G ω : Set (Finset (Fin n))).Sized r) ∧
      (∀ ω, ∀ U : Finset (Fin n), U.card = r + 1 →
        ((G ω).filter (· ⊆ U)).card ≤ t * h + d + 1) ∧
      ∀ E : Finset (Fin n), E.card = r →
        ((1 - (r : ℝ) ^ 2 / (m * (d + 1))) * ((C.card : ℝ) / (Fintype.card F : ℝ) ^ 2 *
          (1 - Real.exp (-(h * l ^ 2 / 3))) * β)) * Fintype.card Ω ≤
          (Finset.card {ω | E ∈ G ω} : ℝ) := by
  classical
  have : NeZero m := ⟨by omega⟩
  let e : Fin r → F := fun _ => 1
  have he : e ≠ 0 := fun h0 => one_ne_zero (congrFun h0 ⟨0, hr⟩)
  refine ⟨(Fin n → ZMod m) × (Slot m r → Cod F r), inferInstance, inferInstance,
    fun ω => univ.filter (Sel e C h d ω), ?_, ?_, ?_⟩
  · intro ω E hE
    have hE : Sel e C h d ω E := by simpa using hE
    exact hE.1
  · intro ω U hU
    apply sel_cap ht e C hC ω U hU
    intro E hE
    simp only [mem_filter, mem_univ, true_and] at hE
    exact ⟨hE.2, hE.1⟩
  · intro E hE
    set q := Fintype.card F with hq
    set τ := Real.exp (-(h * l ^ 2 / 3)) with hτdef
    have hq0 : 0 < q := Fintype.card_pos
    have hτ1 : 0 ≤ 1 - τ := by
      rw [sub_nonneg, hτdef, Real.exp_le_one_iff, neg_nonpos]; positivity
    set p2 := (C.card : ℝ) / (q : ℝ) ^ 2 * (1 - τ) * β with hp2
    have hp20 : 0 ≤ p2 := by positivity
    set NK := Fintype.card (Slot m r → Cod F r) with hNK
    have key : ∀ χ : Fin n → ZMod m, r ≤ (E.image χ).card + d →
        p2 * NK ≤ ((univ.filter (fun K : Slot m r → Cod F r => Sel e C h d (χ, K) E)).card : ℝ) := by
      intro χ hχ
      have hcE : ∀ i, cnt χ E i ≤ r := fun i => hE ▸ cnt_le χ E i
      have hS : (slots r (cnt χ E)).card = r := by
        rw [slots_card _ (fun i => (hcE i).trans (Nat.le_succ r)), cnt_sum, hE]
      have hT' : ∀ i, (slots r (bump (cnt χ E) i)).card ≤ r + 1 := by
        intro i
        rw [slots_card _ (by intro j; simp only [bump]; have := hcE j; split_ifs <;> omega)]
        simp only [bump, sum_add_distrib, cnt_sum, hE]
        simp
      have h1 := exists_good_card e he C h hh (slots r (cnt χ E)) hS
        (fun i => slots r (bump (cnt χ E) i)) hT' τ β (by rw [ZMod.card]; exact hβ) hβ0 ?_
      · refine h1.trans ?_
        have : (univ.filter (fun K : Slot m r → Cod F r => ∃ c, Good e C h (slots r (cnt χ E))
          (fun i => slots r (bump (cnt χ E) i)) K c)) ⊆
          univ.filter (fun K : Slot m r → Cod F r => Sel e C h d (χ, K) E) := by
          intro K hK
          exact mem_filter.2 ⟨mem_univ _, hE, hχ, (mem_filter.1 hK).2⟩
        exact_mod_cast card_le_card this
      · -- the zero count
        set S := slots r (cnt χ E) with hSdef
        let tt : Slot m r → Finset F := fun s => if s ∈ S then univ else {0}
        have hpi : Fintype.piFinset tt = univ.filter (Supp (F := F) S) := by
          ext c
          simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Supp, tt]
          apply forall_congr'
          intro s
          by_cases h : s ∈ S <;> simp [h]
        have h2 := chernoff S tt (fun x => x = 0) q 1 hq0
          (by intro s hs; simp [tt, hs, hq])
          (by intro s hs; simp [tt, hs, filter_eq']) l hl0 hl1 h (by
            rw [hS]; simpa using hT)
        rw [hpi, card_supp, hS, filter_filter] at h2
        rw [mul_comm]
        exact_mod_cast h2
    have h1 : ((univ.filter (fun ω : (Fin n → ZMod m) × (Slot m r → Cod F r) =>
        E ∈ univ.filter (Sel e C h d ω))).card : ℝ) =
        ∑ χ : Fin n → ZMod m,
          ((univ.filter (fun K : Slot m r → Cod F r => Sel e C h d (χ, K) E)).card : ℝ) := by
      rw [card_filter, Fintype.sum_prod_type]
      push_cast
      apply sum_congr rfl
      intro χ _
      rw [card_filter]
      push_cast
      simp
    have h2 := few_repeats (m := m) E hE d
    have h3 : (((univ.filter (fun χ : Fin n → ZMod m => r ≤ (E.image χ).card + d)).card : ℝ)) *
        (p2 * NK) ≤ ∑ χ : Fin n → ZMod m,
          ((univ.filter (fun K : Slot m r → Cod F r => Sel e C h d (χ, K) E)).card : ℝ) := by
      rw [← nsmul_eq_mul]
      let g : (Fin n → ZMod m) → ℝ := fun χ =>
        ((univ.filter (fun K : Slot m r → Cod F r => Sel e C h d (χ, K) E)).card : ℝ)
      refine (card_nsmul_le_sum _ g _ fun χ hχ => key χ (mem_filter.1 hχ).2).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun χ _ _ => Nat.cast_nonneg _
    have h4 : (Finset.card {ω : (Fin n → ZMod m) × (Slot m r → Cod F r) |
        E ∈ univ.filter (Sel e C h d ω)} : ℝ) =
        ((univ.filter (fun ω : (Fin n → ZMod m) × (Slot m r → Cod F r) =>
        E ∈ univ.filter (Sel e C h d ω))).card : ℝ) := by congr
    rw [← h4] at h1
    refine le_trans ?_ (h3.trans h1.ge)
    rw [Fintype.card_prod]
    push_cast
    calc _ = ((1 - (r : ℝ) ^ 2 / (m * (d + 1))) * (Fintype.card (Fin n → ZMod m) : ℝ)) *
          (p2 * NK) := by ring
      _ ≤ _ := by gcongr

/-! ### Choice of parameters -/

theorem turanDensity_nonneg {W : Type*} (r : ℕ) (H : Finset (Finset W)) :
    0 ≤ turanDensity r H :=
  le_turanDensity r H fun n _ => by rw [zero_mul]; positivity

theorem dense_lower {r k : ℕ} (v : ℝ) (hv : 100 ≤ v) (hvk : v ^ 10 = k) (hkr : k ≤ r + 1)
    (hrk : r ≤ k ^ 2) {H : Finset (Finset (Fin (r+1)))}
    (hH : (H : Set (Finset (Fin (r+1)))).Sized r) (hk : H.card = k) :
    (k : ℝ) / r * (1 - 100 / v) ≤ turanDensity r H := by
  have hv0 : 0 < v := by linarith
  have hkR : (100 : ℝ) ≤ k := by
    rw [← hvk]
    calc (100 : ℝ) ≤ v := hv
      _ = v ^ 1 := (pow_one v).symm
      _ ≤ v ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hkv : v ≤ k := by
    rw [← hvk]
    calc v = v ^ 1 := (pow_one v).symm
      _ ≤ v ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hk100 : 100 ≤ k := by exact_mod_cast hkR
  have hr1 : 1 ≤ r := by omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr1
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1r : (k : ℝ) - 1 ≤ r := by
    have : (k : ℝ) ≤ r + 1 := by exact_mod_cast hkr
    linarith
  have hrk' : (r : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hrk
  have : NeZero (k ^ 2) := ⟨by positivity⟩
  set l := 1 / v with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 / 100 := by rw [hl]; exact one_div_le_one_div_of_le (by norm_num) hv
  have hkl : 1 / (k : ℝ) ≤ l := one_div_le_one_div_of_le hv0 hkv
  set x := (k : ℝ) ^ 2 * (k - 1) / (r * (1 + 2 * l)) with hx
  have hx0 : 0 ≤ x := by
    have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    positivity
  have hfl := Nat.floor_le hx0
  have hfl' := Nat.lt_floor_add_one x
  have hxle : x ≤ (k : ℝ) ^ 2 := by
    rw [hx, div_le_iff₀ (by positivity)]
    have : (k : ℝ) - 1 ≤ r * (1 + 2 * l) := by nlinarith
    gcongr
  have haq : ⌊x⌋₊ ≤ (univ : Finset (ZMod (k ^ 2))).card := by
    rw [card_univ, ZMod.card]
    have : (⌊x⌋₊ : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq haq
  have hk1c : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  set p := (A.card : ℝ) / ((k ^ 2 : ℕ) : ℝ) -
    ((k ^ 2 : ℕ) : ℝ) * Real.exp (-((k - 1 : ℕ) * l ^ 2 / 3)) with hp
  have hq0 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hp1 : p ≤ 1 := by
    have h1 : (A.card : ℝ) / ((k ^ 2 : ℕ) : ℝ) ≤ 1 := by
      rw [hA]; push_cast; rw [div_le_one hq0]; linarith
    have h2 : 0 ≤ ((k ^ 2 : ℕ) : ℝ) * Real.exp (-((k - 1 : ℕ) * l ^ 2 / 3)) := by positivity
    linarith
  have hT : (r : ℝ) * A.card / ((k ^ 2 : ℕ) : ℝ) * (1 + 2 * l) ≤ (k - 1 : ℕ) := by
    rw [hA, hk1c]
    push_cast
    calc (r : ℝ) * ⌊x⌋₊ / (k : ℝ) ^ 2 * (1 + 2 * l) ≤ (r : ℝ) * x / (k : ℝ) ^ 2 * (1 + 2 * l) := by
          gcongr
      _ = (k : ℝ) - 1 := by rw [hx]; field_simp
  have hmain := le_turanDensity_of_random (a := 1) (b := k - 1) hH hk (by omega) p hp1
    (fun n _ => dense_random (n := n) (by omega) hr1 A l hl0.le (by linarith) hT)
  rw [pow_one, sub_sub_cancel] at hmain
  refine le_trans ?_ hmain
  -- numerical estimate
  set R := (k : ℝ) / r with hR
  have hR0 : 0 < R := by positivity
  have hR1 : 1 ≤ R * k := by
    rw [hR, div_mul_eq_mul_div, le_div_iff₀ hrR]; nlinarith
  have e1 : R * (1 - 3 * l) - R * l ≤ (A.card : ℝ) / ((k ^ 2 : ℕ) : ℝ) := by
    rw [hA]; push_cast
    have h1 : (x - 1) / (k : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ) / (k : ℝ) ^ 2 := by gcongr; linarith
    refine le_trans ?_ h1
    have h2 : (x - 1) / (k : ℝ) ^ 2 = R * ((1 - 1 / k) / (1 + 2 * l)) - 1 / (k : ℝ) ^ 2 := by
      rw [hx, hR]; field_simp
    have h3 : 1 - 3 * l ≤ (1 - 1 / k) / (1 + 2 * l) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h4 : 1 / (k : ℝ) ^ 2 ≤ R * l := by
      calc 1 / (k : ℝ) ^ 2 = 1 * (1 / k) * (1 / k) := by field_simp
        _ ≤ (R * k) * (1 / k) * l := by gcongr
        _ = R * l := by field_simp
    rw [h2]
    have := mul_le_mul_of_nonneg_left h3 hR0.le
    linarith
  have e2 : ((k ^ 2 : ℕ) : ℝ) * Real.exp (-((k - 1 : ℕ) * l ^ 2 / 3)) ≤ R * l := by
    rw [hk1c]
    set y := v ^ 8 / 6 with hy
    have hy0 : 0 < y := by positivity
    have h1 : y ≤ ((k : ℝ) - 1) * l ^ 2 / 3 := by
      have : y = (k : ℝ) / 2 * l ^ 2 / 3 := by rw [hy, hl, ← hvk]; field_simp; norm_num
      rw [this]
      have : (k : ℝ) / 2 ≤ k - 1 := by linarith
      gcongr
    have h2 : y ^ 5 / 120 ≤ Real.exp y := by
      have := Real.pow_div_factorial_le_exp y hy0.le 5
      norm_num [Nat.factorial] at this ⊢
      exact this
    have h3 : Real.exp (-(((k : ℝ) - 1) * l ^ 2 / 3)) ≤ 1 / (y ^ 5 / 120) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact h2.trans (Real.exp_le_exp.2 h1)
    push_cast
    calc (k : ℝ) ^ 2 * Real.exp (-(((k : ℝ) - 1) * l ^ 2 / 3)) ≤
          (k : ℝ) ^ 2 * (1 / (y ^ 5 / 120)) := by gcongr
      _ = 933120 / v ^ 9 * (1 / k) * l := by rw [hy, hl, ← hvk]; field_simp; norm_num
      _ ≤ 1 * R * l := by
          have h5 : 933120 / v ^ 9 ≤ 1 := by
            rw [div_le_one (by positivity)]
            calc (933120 : ℝ) ≤ 100 ^ 9 := by norm_num
              _ ≤ v ^ 9 := by gcongr
          have h6 : 1 / (k : ℝ) ≤ R := by rw [div_le_iff₀ hk0]; exact hR1
          gcongr
      _ = R * l := by ring
  have h7 : (100 : ℝ) / v = 100 * l := by rw [hl]; ring
  rw [h7, hp]
  have : 0 ≤ R * l := by positivity
  nlinarith

theorem prob_estimate {v l Q W r m d h c : ℝ} (hv : 100 ≤ v) (hl : l = 1 / v) (hQ0 : 0 < Q)
    (h9 : v ≤ W) (hr0 : 0 ≤ r) (hrQ : r ≤ Q * v ^ 3) (hm2 : Q ^ 2 / (2 * v) ≤ m)
    (hd1 : v ^ 8 ≤ d) (hh : v ^ 3 / 2 ≤ h) (h7 : (W - 1) * Q ≤ c) :
    W / Q * (1 - 13 * l) ≤ (1 - r ^ 2 / (m * (d + 1))) *
      (c / Q ^ 2 * (1 - Real.exp (-(h * l ^ 2 / 3))) * (1 - 4 * l)) := by
  have hv0 : 0 < v := by linarith
  have hW0 : 0 < W := by linarith
  have hl0 : 0 < l := by rw [hl]; positivity
  have hl1 : l ≤ 1 / 100 := by rw [hl]; exact one_div_le_one_div_of_le (by norm_num) hv
  have hvl : v * l = 1 := by rw [hl]; field_simp
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm2
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd1
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hc0 : 0 ≤ c := le_trans (mul_nonneg (by linarith) hQ0.le) h7
  have h1 : 1 - 2 * l ≤ 1 - r ^ 2 / (m * (d + 1)) := by
    have : r ^ 2 / (m * (d + 1)) ≤ 2 * l := by
      calc r ^ 2 / (m * (d + 1)) ≤ (Q * v ^ 3) ^ 2 / (Q ^ 2 / (2 * v) * v ^ 8) := by
            gcongr; linarith
        _ = 2 * l := by rw [hl]; field_simp
    linarith
  have h2 : 1 - 6 * l ≤ 1 - Real.exp (-(h * l ^ 2 / 3)) := by
    have h3 : v / 6 ≤ h * l ^ 2 / 3 := by
      calc v / 6 = v ^ 3 / 2 * l ^ 2 / 3 := by rw [hl]; field_simp; norm_num
        _ ≤ h * l ^ 2 / 3 := by
            have : v ^ 3 / 2 ≤ h := by linarith
            gcongr
    have h4 : v / 6 ≤ Real.exp (h * l ^ 2 / 3) :=
      h3.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    have h5 : Real.exp (-(h * l ^ 2 / 3)) ≤ 6 * l := by
      rw [Real.exp_neg, ← one_div]
      calc 1 / Real.exp (h * l ^ 2 / 3) ≤ 1 / (v / 6) := by gcongr
        _ = 6 * l := by rw [hl]; field_simp
    linarith
  have h6 : W / Q * (1 - l) ≤ c / Q ^ 2 := by
    have h8 : 1 ≤ W * l := by
      calc 1 = v * l := hvl.symm
        _ ≤ W * l := by gcongr
    calc W / Q * (1 - l) = (W - W * l) * Q / Q ^ 2 := by field_simp
      _ ≤ (W - 1) * Q / Q ^ 2 := by gcongr
      _ ≤ c / Q ^ 2 := by gcongr
  have n1 : 0 ≤ 1 - 2 * l := by linarith
  have n2 : 0 ≤ 1 - 6 * l := by linarith
  have n3 : 0 ≤ 1 - 4 * l := by linarith
  have n4 : 0 ≤ 1 - l := by linarith
  have n5 : 0 ≤ 1 - r ^ 2 / (m * (d + 1)) := n1.trans h1
  calc W / Q * (1 - 13 * l) ≤ W / Q * ((1 - 2 * l) * ((1 - l) * (1 - 6 * l) * (1 - 4 * l))) := by
        have : 1 - 13 * l ≤ (1 - 2 * l) * ((1 - l) * (1 - 6 * l) * (1 - 4 * l)) := by
          have a1 : 1 - 3 * l ≤ (1 - 2 * l) * (1 - l) := by nlinarith
          have a2 : 1 - 10 * l ≤ (1 - 6 * l) * (1 - 4 * l) := by nlinarith
          have a3 : (1 - 3 * l) * (1 - 10 * l) ≤
            ((1 - 2 * l) * (1 - l)) * ((1 - 6 * l) * (1 - 4 * l)) :=
            mul_le_mul a1 a2 (by linarith) (by positivity)
          nlinarith
        gcongr
    _ = (1 - 2 * l) * (W / Q * (1 - l) * (1 - 6 * l) * (1 - 4 * l)) := by ring
    _ ≤ _ := by gcongr

theorem cap_estimate {v l W μ h d b k : ℝ} (hv : 100 ≤ v) (hl : l = 1 / v) (hW1 : v ^ 6 < W)
    (hW2 : W ≤ 2 * v ^ 6) (hvk : v ^ 10 = k) (hμ1 : v ^ 3 / 2 ≤ μ) (hμ2 : μ ≤ v ^ 3)
    (hh1 : μ + 2 * v ^ 2 ≤ h) (hh2 : h < μ + 2 * v ^ 2 + 1) (hd1 : v ^ 8 ≤ d)
    (hd2 : d < v ^ 8 + 1) (hbR : b = W * h + d + 1) :
    W * μ ≤ b ∧ b ≤ W * μ * (1 + 8 * l) ∧ b ≤ 3 * l * k := by
  have hv0 : 0 < v := by linarith
  have hv1 : 1 ≤ v := by linarith
  have pw : ∀ i j : ℕ, i ≤ j → v ^ i ≤ v ^ j := fun i j h => pow_le_pow_right₀ hv1 h
  have hW0 : 0 < W := lt_trans (by positivity) hW1
  have hl0 : 0 < l := by rw [hl]; positivity
  have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv1
  have hv23 : 100 * v ^ 2 ≤ v ^ 3 := by
    calc 100 * v ^ 2 ≤ v * v ^ 2 := by gcongr
      _ = v ^ 3 := by ring
  have hb1 : W * μ ≤ b := by
    rw [hbR]
    have : W * μ ≤ W * h := by
      have : μ ≤ h := by linarith [sq_nonneg v]
      gcongr
    have : 0 ≤ d := le_trans (by positivity) hd1
    linarith
  have hb2 : b ≤ W * (μ + 4 * v ^ 2) := by
    have h1 : W * h ≤ W * (μ + 2 * v ^ 2 + 1) := by gcongr
    have h2 : v ^ 8 ≤ W * v ^ 2 := by
      calc v ^ 8 = v ^ 6 * v ^ 2 := by ring
        _ ≤ W * v ^ 2 := by gcongr
    have h3 : 2 ≤ W := by
      have := pw 1 6 (by norm_num); rw [pow_one] at this; linarith
    have h4 : W ≤ W * v ^ 2 := le_mul_of_one_le_right hW0.le hv2
    have h5 : 2 * W ≤ W * v ^ 2 := by
      have : 2 ≤ v ^ 2 := by nlinarith
      nlinarith
    rw [hbR]
    nlinarith
  have hb3 : b ≤ W * μ * (1 + 8 * l) := by
    refine hb2.trans ?_
    have : 4 * v ^ 2 ≤ 8 * (μ * l) := by
      calc 4 * v ^ 2 = 8 * (v ^ 3 / 2 * l) := by rw [hl]; field_simp; norm_num
        _ ≤ _ := by gcongr
    calc W * (μ + 4 * v ^ 2) ≤ W * (μ + 8 * (μ * l)) := by gcongr
      _ = _ := by ring
  have hb4 : b ≤ 3 * l * k := by
    refine hb2.trans ?_
    calc W * (μ + 4 * v ^ 2) ≤ (2 * v ^ 6) * (v ^ 3 + 4 * v ^ 2) := by
          have : 0 ≤ μ := le_trans (by positivity) hμ1
          gcongr
      _ ≤ (2 * v ^ 6) * (3 / 2 * v ^ 3) := by gcongr; linarith
      _ = 3 * l * k := by rw [hl, ← hvk]; field_simp
  exact ⟨hb1, hb3, hb4⟩

theorem union_estimate {l W Q μ b p R k : ℝ} {a : ℕ} (hl0 : 0 < l) (hl1 : l ≤ 1 / 100)
    (hW0 : 0 < W) (hQ0 : 0 < Q) (hμ0 : 0 < μ) (hp : p = W / Q * (1 - 13 * l))
    (hp0 : 0 ≤ p) (hp1 : p ≤ W / Q) (hWQ1 : W / Q ≤ 1) (hb1 : W * μ ≤ b)
    (hb3 : b ≤ W * μ * (1 + 8 * l)) (hab : a * b ≤ k) (hab' : k * (1 - 3 * l) ≤ a * b)
    (hR0 : 0 < R) (hRl : R ≤ l) (hWμ : W * μ * R = k * (W / Q)) :
    R * (1 - 100 * l) ≤ 1 - (1 - p) ^ a := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hbR0 : 0 < b := lt_of_lt_of_le (by positivity) hb1
  set s := (a : ℝ) * p with hs
  have hs0 : 0 ≤ s := by positivity
  have hsR : s ≤ R := by
    have h1 : s * (W * μ) ≤ R * (W * μ) := by
      calc s * (W * μ) ≤ (a * (W / Q)) * b := by rw [hs]; gcongr
        _ = (a * b) * (W / Q) := by ring
        _ ≤ k * (W / Q) := by
            gcongr
        _ = _ := by rw [← hWμ]; ring
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hsR' : R * (1 - 24 * l) ≤ s := by
    have h1 : R * (1 - 24 * l) * (W * μ * (1 + 8 * l)) ≤ s * (W * μ * (1 + 8 * l)) := by
      calc R * (1 - 24 * l) * (W * μ * (1 + 8 * l)) =
            (W * μ * R) * ((1 - 24 * l) * (1 + 8 * l)) := by ring
        _ ≤ (W * μ * R) * ((1 - 3 * l) * (1 - 13 * l)) := by
            have : (1 - 24 * l) * (1 + 8 * l) ≤ (1 - 3 * l) * (1 - 13 * l) := by nlinarith
            gcongr
        _ = (k * (1 - 3 * l)) * p := by rw [hWμ, hp]; ring
        _ ≤ (a * b) * p := by gcongr
        _ = s * b := by rw [hs]; ring
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hbern : (1 - p) ^ a * (1 + s) ≤ 1 := by
    have h1 : 1 + s ≤ (1 + p) ^ a := one_add_mul_le_pow (by linarith) a
    have h2 : 0 ≤ 1 - p := by linarith
    calc (1 - p) ^ a * (1 + s) ≤ (1 - p) ^ a * (1 + p) ^ a := by gcongr
      _ = (1 - p ^ 2) ^ a := by rw [← mul_pow]; ring
      _ ≤ 1 := by
          apply pow_le_one₀
          · nlinarith
          · nlinarith [sq_nonneg p]
  have hfin : s * (1 - s) ≤ 1 - (1 - p) ^ a := by
    have h1 : 0 ≤ (1 - p) ^ a := pow_nonneg (by linarith) a
    have h2 : (1 - p) ^ a ≤ 1 - s + s ^ 2 := by
      have h3 : 0 < 1 + s := by linarith
      have h4 : (1 - p) ^ a * (1 + s) ≤ (1 - s + s ^ 2) * (1 + s) := by
        have : (1 - s + s ^ 2) * (1 + s) = 1 + s ^ 3 := by ring
        have : 0 ≤ s ^ 3 := by positivity
        linarith
      exact le_of_mul_le_mul_right h4 h3
    linarith
  refine le_trans ?_ hfin
  calc R * (1 - 100 * l) ≤ (R * (1 - 24 * l)) * (1 - l) := by
        have : 1 - 100 * l ≤ (1 - 24 * l) * (1 - l) := by nlinarith
        calc _ ≤ R * ((1 - 24 * l) * (1 - l)) := by gcongr
          _ = _ := by ring
    _ ≤ s * (1 - s) := by
        have : l ≤ 1 := by linarith
        have : s ≤ l := hsR.trans hRl
        gcongr

theorem sparse_lower {r k : ℕ} (v : ℝ) (hv : 100 ≤ v) (hvk : v ^ 10 = k)
    (hrk : k ^ 2 < r) {H : Finset (Finset (Fin (r+1)))}
    (hH : (H : Set (Finset (Fin (r+1)))).Sized r) (hk : H.card = k) :
    (k : ℝ) / r * (1 - 100 / v) ≤ turanDensity r H := by
  have hv0 : 0 < v := by linarith
  have hv1 : 1 ≤ v := by linarith
  have hrv : v ^ 20 < r := by
    have : ((k : ℝ)) ^ 2 < r := by exact_mod_cast hrk
    rw [← hvk] at this
    calc (v ^ 20 : ℝ) = (v ^ 10) ^ 2 := by ring
      _ < r := this
  have hrR : (0 : ℝ) < r := lt_trans (by positivity) hrv
  have hr1 : 1 ≤ r := by exact_mod_cast hrR
  have hk0 : (0 : ℝ) < k := by rw [← hvk]; positivity
  have pw : ∀ i j : ℕ, i ≤ j → v ^ i ≤ v ^ j := fun i j h => pow_le_pow_right₀ hv1 h
  -- the field size
  obtain ⟨e, he1, he2⟩ := exists_nat_pow_near (x := 2 * (r : ℝ) / v ^ 3) (y := 2) (by
    rw [le_div_iff₀ (by positivity)]
    have := pw 3 20 (by norm_num); linarith) (by norm_num)
  obtain ⟨f, hf1, hf2⟩ := exists_nat_pow_near (x := 2 * v ^ 6) (y := (2 : ℝ)) (by
    have := pw 0 6 (by norm_num); rw [pow_zero] at this; linarith) (by norm_num)
  rw [pow_succ (2 : ℝ)] at he2 hf2
  set Q : ℝ := 2 ^ e with hQ
  set W : ℝ := 2 ^ f with hW
  have hQ1 : (r : ℝ) / v ^ 3 < Q := by
    have : 2 * (r : ℝ) / v ^ 3 = 2 * (r / v ^ 3) := by ring
    linarith
  have hW1 : v ^ 6 < W := by linarith
  have hW0 : 0 < W := by positivity
  have hQ0 : 0 < Q := by positivity
  have hrQ : (r : ℝ) < Q * v ^ 3 := by rwa [div_lt_iff₀ (by positivity)] at hQ1
  have hQr : Q * v ^ 3 ≤ 2 * r := by rwa [le_div_iff₀ (by positivity)] at he1
  have hQv : v ^ 17 ≤ Q := by
    have : v ^ 17 * v ^ 3 ≤ Q * v ^ 3 := by
      rw [← pow_add]; norm_num; linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have h2v : 2 * v ^ 6 ≤ v ^ 17 := by
    calc 2 * v ^ 6 ≤ v * v ^ 6 := by gcongr; linarith
      _ = v ^ 7 := by ring
      _ ≤ v ^ 17 := pw _ _ (by norm_num)
  have hWQ : W ≤ Q := by linarith
  have hfe : f ≤ e := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hWQ
  have hvQ : v ≤ Q := by
    have := pw 1 17 (by norm_num); rw [pow_one] at this; linarith
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hQ
    linarith
  obtain ⟨F, _, _, _, C, hF, hC1, hC2⟩ := exists_arc he0 hfe
  have hFQ : (Fintype.card F : ℝ) = Q := by rw [hF, hQ]; push_cast; rfl
  set μ := (r : ℝ) / Q with hμ
  have hμ1 : v ^ 3 / 2 ≤ μ := by rw [hμ, le_div_iff₀ hQ0]; linarith
  have hμ2 : μ ≤ v ^ 3 := by rw [hμ, div_le_iff₀ hQ0]; linarith
  have hμ0 : 0 < μ := by positivity
  set h := ⌈μ + 2 * v ^ 2⌉₊ with hh
  have hh1 : μ + 2 * v ^ 2 ≤ h := Nat.le_ceil _
  have hh2 : (h : ℝ) < μ + 2 * v ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hv23 : 100 * v ^ 2 ≤ v ^ 3 := by
    calc 100 * v ^ 2 ≤ v * v ^ 2 := by gcongr
      _ = v ^ 3 := by ring
  have hv2 : 1 ≤ v ^ 2 := one_le_pow₀ hv1
  have hhr : h ≤ r := by
    have h1 : (h : ℝ) ≤ r := by
      have h2 : 2 * v ^ 3 ≤ v ^ 20 := by
        calc 2 * v ^ 3 ≤ v * v ^ 3 := by gcongr; linarith
          _ = v ^ 4 := by ring
          _ ≤ v ^ 20 := pw _ _ (by norm_num)
      linarith
    exact_mod_cast h1
  set m := ⌊Q ^ 2 / v⌋₊ with hm
  have hm1 : (m : ℝ) ≤ Q ^ 2 / v := Nat.floor_le (by positivity)
  have hm2 : Q ^ 2 / (2 * v) ≤ m := by
    have h1 := Nat.lt_floor_add_one (Q ^ 2 / v)
    have h2 : 1 ≤ Q ^ 2 / (2 * v) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : Q ^ 2 / v = 2 * (Q ^ 2 / (2 * v)) := by field_simp
    rw [← hm] at h1
    linarith
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm2
  have hm1' : 1 ≤ m := by exact_mod_cast hm0
  set d := ⌈v ^ 8⌉₊ with hd
  have hd1 : v ^ 8 ≤ d := Nat.le_ceil _
  have hd2 : (d : ℝ) < v ^ 8 + 1 := Nat.ceil_lt_add_one (by positivity)
  set l := 1 / v with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 / 100 := by rw [hl]; exact one_div_le_one_div_of_le (by norm_num) hv
  have hvl : v * l = 1 := by rw [hl]; field_simp
  have hT : (r : ℝ) / Fintype.card F * (1 + 2 * l) ≤ h := by
    rw [hFQ, ← hμ]
    have : μ * l ≤ v ^ 2 := by
      calc μ * l ≤ v ^ 3 * l := by gcongr
        _ = v ^ 2 := by rw [hl]; field_simp
    linarith
  have hβ : 1 - 4 * l ≤ 1 - 1 / ((Fintype.card F : ℝ) - 1) -
        m / ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) := by
    rw [hFQ]
    have h1 : Q / 2 ≤ Q - 1 := by linarith
    have h2 : 1 / (Q - 1) ≤ 2 * l := by
      calc 1 / (Q - 1) ≤ 1 / (Q / 2) := by gcongr
        _ = 2 * (1 / Q) := by field_simp
        _ ≤ 2 * l := by rw [hl]; gcongr
    have h3 : m / (Q * (Q - 1)) ≤ 2 * l := by
      calc m / (Q * (Q - 1)) ≤ (Q ^ 2 / v) / (Q * (Q / 2)) := by gcongr
        _ = 2 * l := by rw [hl]; field_simp
    linarith
  have hrand := fun n : ℕ => sparse_random (n := n) (d := d) hr1 hm1' (Nat.one_le_two_pow (n := f))
    hhr C hC2 l hl0.le (by linarith) hT (1 - 4 * l) hβ (by linarith)
  set p := W / Q * (1 - 13 * l) with hp
  have hp0 : 0 ≤ p := by
    have : 0 ≤ 1 - 13 * l := by linarith
    positivity
  have hWQ1 : W / Q ≤ 1 := (div_le_one hQ0).2 hWQ
  have hp1 : p ≤ W / Q := by
    rw [hp]; apply mul_le_of_le_one_right (by positivity); linarith
  have hple : p ≤ (1 - (r : ℝ) ^ 2 / (m * (d + 1))) *
      ((C.card : ℝ) / (Fintype.card F : ℝ) ^ 2 *
          (1 - Real.exp (-(h * l ^ 2 / 3))) * (1 - 4 * l)) := by
    rw [hFQ]
    refine prob_estimate hv hl hQ0 ?_ hrR.le hrQ.le hm2 hd1 (by linarith) ?_
    · have := pw 1 6 (by norm_num); rw [pow_one] at this; linarith
    · have : (((2 ^ f - 1) * 2 ^ e : ℕ) : ℝ) ≤ C.card := by exact_mod_cast hC1
      rw [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow] at this
      push_cast at this
      exact this
  -- the capacity
  set b := 2 ^ f * h + d + 1 with hb
  have hbR : (b : ℝ) = W * h + d + 1 := by rw [hb, hW]; push_cast; ring
  obtain ⟨hb1, hb3, hb4⟩ := cap_estimate hv hl hW1 hf1 hvk hμ1 hμ2 hh1 hh2 hd1 hd2 hbR
  have hb0 : 0 < b := by omega
  have hbR0 : (0 : ℝ) < b := by exact_mod_cast hb0
  set a := (k - 1) / b with ha
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hab : a * b < k := by
    have := Nat.div_mul_le_self (k - 1) b
    rw [← ha] at this; omega
  have hab' : (k : ℝ) * (1 - 3 * l) ≤ a * b := by
    have h1 : k ≤ a * b + b := by
      have := Nat.lt_div_mul_add (a := k - 1) hb0
      rw [← ha] at this; omega
    have h2 : (k : ℝ) ≤ a * b + b := by exact_mod_cast h1
    linarith
  have hmain := le_turanDensity_of_random (a := a) (b := b) hH hk hab p (hp1.trans hWQ1)
    (fun n _ => by
      obtain ⟨Ω, i1, i2, G, g1, g2, g3⟩ := hrand n
      refine ⟨Ω, i1, i2, G, g1, g2, fun E hE => le_trans ?_ (g3 E hE)⟩
      gcongr)
  refine le_trans ?_ hmain
  set R := (k : ℝ) / r with hR
  have hR0 : 0 < R := by positivity
  have hRl : R ≤ l := by
    rw [hR, div_le_iff₀ hrR, hl, ← hvk]
    calc v ^ 10 = 1 / v * v ^ 11 := by field_simp
      _ ≤ 1 / v * r := by
          have := pw 11 20 (by norm_num)
          gcongr; linarith
  have hWμ : W * μ * R = k * (W / Q) := by rw [hR, hμ]; field_simp
  have h7 : (100 : ℝ) / v = 100 * l := by rw [hl]; ring
  rw [h7]
  exact union_estimate hl0 hl1 hW0 hQ0 hμ0 hp hp0 hp1 hWQ1 hb1 hb3
    (by exact_mod_cast hab.le) hab' hR0 hRl hWμ

/-! ### Main theorems -/

/-- **Main theorem, quantitative form.** For all `3 ≤ k ≤ r + 1` and every `r`-uniform hypergraph
`H` with `k` edges on `r + 1` vertices,
`(k / r) (1 - 100 k^(-1/10)) ≤ π(H) ≤ (k - 1) / (r + 1)`. -/
theorem turanDensity_facets_bounds {r k : ℕ} (hk3 : 3 ≤ k) (hkr : k ≤ r + 1)
    {H : Finset (Finset (Fin (r+1)))}
    (hH : (H : Set (Finset (Fin (r+1)))).Sized r) (hk : H.card = k) :
    (k : ℝ) / r * (1 - 100 * (k : ℝ) ^ (-(1 / 10) : ℝ)) ≤ turanDensity r H ∧
      turanDensity r H ≤ ((k : ℝ) - 1) / ((r : ℝ) + 1) := by
  refine ⟨?_, turanDensity_le (by omega) hH hk⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set v := (k : ℝ) ^ ((1 / 10 : ℝ)) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hk0 _
  have hvk : v ^ 10 = k := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have hneg : 100 * (k : ℝ) ^ (-(1 / 10) : ℝ) = 100 / v := by
    rw [Real.rpow_neg hk0.le, ← hv]; rfl
  rw [hneg]
  by_cases h100 : 100 ≤ v
  · rcases le_or_gt r (k ^ 2) with h | h
    · exact dense_lower v h100 hvk hkr h hH hk
    · exact sparse_lower v h100 hvk h hH hk
  · refine le_trans ?_ (turanDensity_nonneg r H)
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rw [sub_nonpos, le_div_iff₀ hv0]
    linarith

/-- **Main theorem, epsilon form.** The equivalence `π(H) ~ k / r` holds uniformly in `r`. -/
theorem turanDensity_facets_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k r : ℕ, K ≤ k → k ≤ r + 1 → ∀ H : Finset (Finset (Fin (r+1))),
      (H : Set (Finset (Fin (r+1)))).Sized r → H.card = k →
        (1 - ε) * ((k : ℝ) / r) ≤ turanDensity r H ∧ turanDensity r H ≤ (k : ℝ) / r := by
  have hlim : Filter.Tendsto (fun k : ℕ => 100 * (k : ℝ) ^ (-(1 / 10) : ℝ)) atTop
      (nhds (100 * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop).const_mul 100
  rw [mul_zero] at hlim
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max K 3, fun k r hk hkr H hH hc => ?_⟩
  have hk3 : 3 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨h1, h2⟩ := turanDensity_facets_bounds hk3 hkr hH hc
  have hr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkr' : (k : ℝ) ≤ r + 1 := by exact_mod_cast hkr
  constructor
  · refine le_trans ?_ h1
    rw [mul_comm]
    have := hK k ((le_max_left _ _).trans hk)
    gcongr
  · refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) hr]
    nlinarith

/-- **Main theorem, limit form.** Along every sequence of forbidden hypergraphs with
`k_i → ∞` edges on `r_i + 1` vertices, however slowly `k_i` grows relative to `r_i`, the ratio
of the Turan density to `k_i / r_i` tends to one. -/
theorem turanDensity_facets_tendsto (r k : ℕ → ℕ) (hk : Filter.Tendsto k atTop atTop)
    (H : ∀ i, Finset (Finset (Fin (r i + 1))))
    (hH : ∀ i, (H i : Set (Finset (Fin (r i + 1)))).Sized (r i)) (hc : ∀ i, (H i).card = k i) :
    Filter.Tendsto (fun i => turanDensity (r i) (H i) / ((k i : ℝ) / r i)) atTop (nhds 1) := by
  have hkr : ∀ i, k i ≤ r i + 1 := by
    intro i
    rw [← hc i]
    have h1 : H i ⊆ powersetCard (r i) univ := fun e he => by
      simpa [mem_powersetCard] using hH i he
    simpa using card_le_card h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := turanDensity_facets_uniform (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hk.eventually (Filter.eventually_ge_atTop (max K 3)))
  refine ⟨N, fun i hi => ?_⟩
  have h1 := hN i hi
  have hk3 : 3 ≤ k i := (le_max_right _ _).trans h1
  have h2 := hkr i
  obtain ⟨h3, h4⟩ := hK (k i) (r i) ((le_max_left _ _).trans h1) h2 (H i) (hH i) (hc i)
  have hr : (0 : ℝ) < r i := by exact_mod_cast (by omega : 0 < r i)
  have hk0 : (0 : ℝ) < k i := by exact_mod_cast (by omega : 0 < k i)
  have hR : (0 : ℝ) < (k i : ℝ) / r i := by positivity
  rw [Real.dist_eq, abs_lt]
  have h5 := (le_div_iff₀ hR).2 h3
  have h6 := (div_le_one hR).2 h4
  constructor <;> linarith

/-- The set `H_k^r` exists for each `k ≤ r + 1`, so the theorems are not vacuous. -/
theorem exists_facets {r k : ℕ} (hkr : k ≤ r + 1) :
    ∃ H : Finset (Finset (Fin (r+1))), (H : Set (Finset (Fin (r+1)))).Sized r ∧ H.card = k := by
  obtain ⟨H, h1, h2⟩ := exists_subset_card_eq (s := powersetCard r (univ : Finset (Fin (r+1))))
    (n := k) (by simpa using hkr)
  exact ⟨H, fun e he => (mem_powersetCard.1 (h1 he)).2, h2⟩

end TuranGrowingFacets

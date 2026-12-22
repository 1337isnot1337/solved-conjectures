import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Graph counting, max-cut, min-degree pruning, and bad-edge deletion (`EXACT.md` §2)

Formalizes:
1. Induced-edge and cross-edge counting helpers, maximum-cut lemma (`exists_max_cut`),
   and minimum-degree subgraph pruning (`exists_min_degree_subgraph`).
2. `EXACT.md` §2 bad-edge deletion (`no_even_cycle_edge_bound`, `bad_edge_deletion_odd`,
   `bad_edge_deletion_all_odd`): for odd `9 ≤ ℓ ≤ c₀ n`, deleting at most `ε n²` bad edges
   leaves a subgraph `G' ≤ G` in which any two distinct `7`-compatible edges are `ℓ`-compatible in `G`.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

section GraphCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges of `G` with both endpoints inside `U`. -/
noncomputable def inducedEdgeFinset (G : SimpleGraph V) (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ U)

/-- Edges of `G` with one endpoint in `A` and the other in `B`. -/
noncomputable def crossEdgeFinset (G : SimpleGraph V) (A B : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ a ∈ A, ∃ b ∈ B, e = s(a, b))

lemma inducedEdgeFinset_univ (G : SimpleGraph V) :
    inducedEdgeFinset G Finset.univ = G.edgeFinset := by
  ext e; simp [inducedEdgeFinset]

lemma inducedEdgeFinset_empty (G : SimpleGraph V) :
    inducedEdgeFinset G ∅ = ∅ := by
  ext e
  simp only [inducedEdgeFinset, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro he hall
  induction e using Sym2.ind with
  | _ u v => exact hall u (Sym2.mem_mk_left u v)

lemma inducedEdgeFinset_mono {G : SimpleGraph V} {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    inducedEdgeFinset G U₁ ⊆ inducedEdgeFinset G U₂ := by
  intro e he
  rw [inducedEdgeFinset, Finset.mem_filter] at he ⊢
  exact ⟨he.1, fun u hu => h (he.2 u hu)⟩

lemma crossEdgeFinset_comm (G : SimpleGraph V) (A B : Finset V) :
    crossEdgeFinset G A B = crossEdgeFinset G B A := by
  ext e
  simp only [crossEdgeFinset, Finset.mem_filter]
  constructor
  · rintro ⟨he, a, ha, b, hb, rfl⟩
    exact ⟨he, b, hb, a, ha, Sym2.eq_swap⟩
  · rintro ⟨he, b, hb, a, ha, rfl⟩
    exact ⟨he, a, ha, b, hb, Sym2.eq_swap⟩

/-- Exact cardinality of cross edges between disjoint sets `A` and `B`. -/
lemma card_crossEdgeFinset (G : SimpleGraph V) {A B : Finset V} (hAB : Disjoint A B) :
    (crossEdgeFinset G A B).card = ∑ a ∈ A, (G.neighborFinset a ∩ B).card := by
  let Pset : Finset (V × V) := A.biUnion fun a => (G.neighborFinset a ∩ B).image (fun b => (a, b))
  have hPcard : Pset.card = ∑ a ∈ A, (G.neighborFinset a ∩ B).card := by
    have hdisj : Set.PairwiseDisjoint (A : Set V)
        (fun a => (G.neighborFinset a ∩ B).image (fun b => (a, b))) := by
      intro a₁ _ a₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b₂, _, h2'⟩
      exact hne (congrArg Prod.fst h2').symm
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl; intro a _
    exact Finset.card_image_of_injective _ (fun b₁ b₂ h => congrArg Prod.snd h)
  have hbi : Pset.image (fun p : V × V => s(p.1, p.2)) = crossEdgeFinset G A B := by
    ext e
    simp only [Finset.mem_image, Pset, Finset.mem_biUnion, crossEdgeFinset, Finset.mem_filter,
      Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨a', ha', b', ⟨hab, hb'⟩, hmk⟩, rfl⟩
      cases hmk
      exact ⟨SimpleGraph.mem_edgeFinset.mpr hab, a, ha', b, hb', rfl⟩
    · rintro ⟨he, a, ha, b, hb, rfl⟩
      exact ⟨(a, b), ⟨a, ha, b, ⟨SimpleGraph.mem_edgeFinset.mp he, hb⟩, rfl⟩, rfl⟩
  have hinj : Set.InjOn (fun p : V × V => s(p.1, p.2)) (Pset : Set (V × V)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Finset.mem_coe, Pset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter,
      Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, ha₁, _, ⟨_, hb₁⟩, rfl, rfl⟩
    rcases h2 with ⟨_, ha₂, _, ⟨_, hb₂⟩, rfl, rfl⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hb₂ (Finset.disjoint_left.mp hAB ha₁)
  rw [← hbi, Finset.card_image_of_injOn hinj, hPcard]

/-- Cross edges between disjoint `A` and `B` are bounded by `|A| * |B|`. -/
lemma card_crossEdgeFinset_le (G : SimpleGraph V) {A B : Finset V} (hAB : Disjoint A B) :
    (crossEdgeFinset G A B).card ≤ A.card * B.card := by
  rw [card_crossEdgeFinset G hAB]
  calc
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card ≤ ∑ _a ∈ A, B.card :=
      Finset.sum_le_sum fun a _ => Finset.card_le_card Finset.inter_subset_right
    _ = A.card * B.card := by simp

/-- Handshaking identity inside a vertex subset `U`. -/
lemma sum_inducedDeg_eq_twice_card (G : SimpleGraph V) (U : Finset V) :
    ∑ u ∈ U, (G.neighborFinset u ∩ U).card = 2 * (inducedEdgeFinset G U).card := by
  let Dset : Finset (V × V) := U.biUnion fun u => (G.neighborFinset u ∩ U).image (fun v => (u, v))
  have hDcard : Dset.card = ∑ u ∈ U, (G.neighborFinset u ∩ U).card := by
    have hdisj : Set.PairwiseDisjoint (U : Set V)
        (fun u => (G.neighborFinset u ∩ U).image (fun v => (u, v))) := by
      intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨v₂, _, h2'⟩
      exact hne (congrArg Prod.fst h2').symm
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl; intro u _
    exact Finset.card_image_of_injective _ (fun v₁ v₂ h => congrArg Prod.snd h)
  rw [← hDcard]
  have hmaps : ∀ p ∈ Dset, s(p.1, p.2) ∈ inducedEdgeFinset G U := by
    intro p hp
    simp only [Dset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset] at hp
    rcases hp with ⟨u, hu, v, ⟨huv, hv⟩, rfl⟩
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv, ?_⟩
    intro w hw; rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hfib]
  have htwo : ∀ e ∈ inducedEdgeFinset G U,
      (Dset.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    rw [inducedEdgeFinset, Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he.1
        have huU : u ∈ U := he.2 u (Sym2.mem_mk_left u v)
        have hvU : v ∈ U := he.2 v (Sym2.mem_mk_right u v)
        have hne : (u, v) ≠ (v, u) := fun h => huv.ne (congrArg Prod.fst h)
        have hpair : Dset.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Dset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
            Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨a, huU, b, ⟨huv, hvU⟩, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨a, hvU, b, ⟨huv.symm, huU⟩, rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hpair, Finset.card_pair hne]
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Partition of `inducedEdgeFinset G (A ∪ B)` for disjoint `A, B`. -/
lemma card_inducedEdgeFinset_union (G : SimpleGraph V) {A B : Finset V} (hAB : Disjoint A B) :
    (inducedEdgeFinset G (A ∪ B)).card =
      (inducedEdgeFinset G A).card + (inducedEdgeFinset G B).card + (crossEdgeFinset G A B).card := by
  have hunion : inducedEdgeFinset G (A ∪ B) =
      inducedEdgeFinset G A ∪ inducedEdgeFinset G B ∪ crossEdgeFinset G A B := by
    ext e
    simp only [inducedEdgeFinset, crossEdgeFinset, Finset.mem_union, Finset.mem_filter]
    induction e using Sym2.ind with
    | _ u v =>
        constructor
        · rintro ⟨he, hall⟩
          have hu := hall u (Sym2.mem_mk_left u v)
          have hv := hall v (Sym2.mem_mk_right u v)
          rcases hu with huA | huB <;> rcases hv with hvA | hvB
          · exact Or.inl (Or.inl ⟨he, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩)
          · exact Or.inr ⟨he, u, huA, v, hvB, rfl⟩
          · exact Or.inr ⟨he, v, hvA, u, huB, Sym2.eq_swap⟩
          · exact Or.inl (Or.inr ⟨he, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩)
        · rintro ((⟨he, hA⟩ | ⟨he, hB⟩) | ⟨he, a, ha, b, hb, heq⟩)
          · exact ⟨he, fun w hw => Or.inl (hA w hw)⟩
          · exact ⟨he, fun w hw => Or.inr (hB w hw)⟩
          · refine ⟨he, fun w hw => ?_⟩
            rw [heq] at hw
            rcases Sym2.mem_iff.mp hw with rfl | rfl
            · exact Or.inl ha
            · exact Or.inr hb
  have hdAB : Disjoint (inducedEdgeFinset G A) (inducedEdgeFinset G B) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [inducedEdgeFinset, Finset.mem_filter] at h1 h2
    induction e using Sym2.ind with
    | _ u v => exact Finset.disjoint_left.mp hAB (h1.2 u (Sym2.mem_mk_left u v)) (h2.2 u (Sym2.mem_mk_left u v))
  have hdAC : Disjoint (inducedEdgeFinset G A) (crossEdgeFinset G A B) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [inducedEdgeFinset, Finset.mem_filter] at h1
    rw [crossEdgeFinset, Finset.mem_filter] at h2
    rcases h2.2 with ⟨a, _, b, hb, rfl⟩
    exact Finset.disjoint_left.mp hAB (h1.2 b (Sym2.mem_mk_right a b)) hb
  have hdBC : Disjoint (inducedEdgeFinset G B) (crossEdgeFinset G A B) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [inducedEdgeFinset, Finset.mem_filter] at h1
    rw [crossEdgeFinset, Finset.mem_filter] at h2
    rcases h2.2 with ⟨a, ha, b, _, rfl⟩
    exact Finset.disjoint_left.mp hAB ha (h1.2 a (Sym2.mem_mk_left a b))
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdAC, hdBC⟩),
    Finset.card_union_of_disjoint hdAB]

/-- Partition of `G.edgeFinset` across `(P, Pᶜ)`. -/
lemma card_edgeFinset_cut_partition (G : SimpleGraph V) (P : Finset V) :
    G.edgeFinset.card =
      (inducedEdgeFinset G P).card + (inducedEdgeFinset G Pᶜ).card +
      (crossEdgeFinset G P Pᶜ).card := by
  have h := card_inducedEdgeFinset_union G (disjoint_compl_right (a := P))
  rwa [Finset.union_compl, inducedEdgeFinset_univ] at h

/-- Deleting one vertex `u ∈ U` removes exactly `(G.neighborFinset u ∩ U).card` edges from `G[U]`. -/
lemma card_inducedEdgeFinset_erase (G : SimpleGraph V) {U : Finset V} {u : V} (hu : u ∈ U) :
    (inducedEdgeFinset G (U.erase u)).card + (G.neighborFinset u ∩ U).card =
      (inducedEdgeFinset G U).card := by
  have hpart : U = U.erase u ∪ {u} := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    by_cases hx : x = u
    · subst hx; simp [hu]
    · simp [hx]
  have hdisj : Disjoint (U.erase u) {u} := by
    rw [Finset.disjoint_right]; intro x hx; rw [Finset.mem_singleton.mp hx]; simp
  have hu_eq := card_inducedEdgeFinset_union G hdisj
  rw [← hpart] at hu_eq
  have hsing : (inducedEdgeFinset G {u}).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [inducedEdgeFinset, Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ x y =>
        have hxy := (SimpleGraph.mem_edgeFinset.mp he.1).ne
        have hx := Finset.mem_singleton.mp (he.2 x (Sym2.mem_mk_left x y))
        have hy := Finset.mem_singleton.mp (he.2 y (Sym2.mem_mk_right x y))
        exact hxy (hx.trans hy.symm)
  have hcross : (crossEdgeFinset G (U.erase u) {u}).card = (G.neighborFinset u ∩ U).card := by
    rw [crossEdgeFinset_comm, card_crossEdgeFinset G hdisj.symm, Finset.sum_singleton]
    congr 1; ext x
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    exact ⟨fun ⟨hux, _, hxU⟩ => ⟨hux, hxU⟩, fun ⟨hux, hxU⟩ => ⟨hux, hux.ne.symm, hxU⟩⟩
  omega

/-- Every graph has a maximum cut `(P, Pᶜ)` in which every vertex has at least as many cross
neighbors as internal neighbors, and at least half of all edges cross the cut. -/
theorem exists_max_cut (G : SimpleGraph V) :
    ∃ P : Finset V,
      (∀ P₀ : Finset V, (crossEdgeFinset G P₀ P₀ᶜ).card ≤ (crossEdgeFinset G P Pᶜ).card) ∧
      (∀ x ∈ P, (G.neighborFinset x ∩ P).card ≤ (G.neighborFinset x ∩ Pᶜ).card) ∧
      (∀ y ∈ Pᶜ, (G.neighborFinset y ∩ Pᶜ).card ≤ (G.neighborFinset y ∩ P).card) ∧
      G.edgeFinset.card ≤ 2 * (crossEdgeFinset G P Pᶜ).card := by
  obtain ⟨P, _, hPmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (fun Q => (crossEdgeFinset G Q Qᶜ).card) ⟨∅, Finset.mem_univ _⟩
  have hmax : ∀ P₀ : Finset V, (crossEdgeFinset G P₀ P₀ᶜ).card ≤ (crossEdgeFinset G P Pᶜ).card :=
    fun P₀ => hPmax P₀ (Finset.mem_univ _)
  -- Moving a single vertex `x ∈ Q` to `Qᶜ` changes the cut by `deg_Q(x) - deg_{Qᶜ}(x)`.
  have hflip : ∀ (Q : Finset V) (x : V), x ∈ Q →
      (crossEdgeFinset G (Q.erase x) (Q.erase x)ᶜ).card + (G.neighborFinset x ∩ Qᶜ).card =
        (crossEdgeFinset G Q Qᶜ).card + (G.neighborFinset x ∩ Q).card := by
    intro Q x hxQ
    have h1 := card_edgeFinset_cut_partition G Q
    have h2 := card_edgeFinset_cut_partition G (Q.erase x)
    have hQ_er := card_inducedEdgeFinset_erase G hxQ
    have hxQc : x ∈ (Q.erase x)ᶜ := by simp
    have hQc_er : (Q.erase x)ᶜ.erase x = Qᶜ := by
      ext y; simp only [Finset.mem_erase, Finset.mem_compl]; by_cases hy : y = x <;> simp [hy, hxQ]
    have hQc_sub := card_inducedEdgeFinset_erase G hxQc
    rw [hQc_er] at hQc_sub
    have hnb_eq : (G.neighborFinset x ∩ (Q.erase x)ᶜ).card = (G.neighborFinset x ∩ Qᶜ).card := by
      congr 1; ext y; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_compl,
        Finset.mem_erase]
      constructor
      · rintro ⟨hxy, hnot⟩; exact ⟨hxy, fun hyQ => hnot ⟨hxy.ne.symm, hyQ⟩⟩
      · rintro ⟨hxy, hyQc⟩; exact ⟨hxy, fun h => hyQc h.2⟩
    rw [hnb_eq] at hQc_sub
    omega
  have hP_loc : ∀ x ∈ P, (G.neighborFinset x ∩ P).card ≤ (G.neighborFinset x ∩ Pᶜ).card := by
    intro x hx
    have hf := hflip P x hx
    have hm := hmax (P.erase x)
    omega
  have hPc_loc : ∀ y ∈ Pᶜ, (G.neighborFinset y ∩ Pᶜ).card ≤ (G.neighborFinset y ∩ P).card := by
    intro y hy
    have hf := hflip Pᶜ y hy
    have hcc : Pᶜᶜ = P := compl_compl P
    rw [hcc] at hf
    have hm := hmax (Pᶜ.erase y)
    have hcomm : (crossEdgeFinset G Pᶜ P).card = (crossEdgeFinset G P Pᶜ).card :=
      by rw [crossEdgeFinset_comm]
    rw [hcomm] at hf
    omega
  have hhalf : G.edgeFinset.card ≤ 2 * (crossEdgeFinset G P Pᶜ).card := by
    have hpart := card_edgeFinset_cut_partition G P
    have h2P := sum_inducedDeg_eq_twice_card G P
    have h2Pc := sum_inducedDeg_eq_twice_card G Pᶜ
    have hcr1 := card_crossEdgeFinset G (disjoint_compl_right (a := P))
    have hcr2 := card_crossEdgeFinset G (disjoint_compl_left (a := P))
    rw [crossEdgeFinset_comm] at hcr2
    have hle1 : ∑ x ∈ P, (G.neighborFinset x ∩ P).card ≤ ∑ x ∈ P, (G.neighborFinset x ∩ Pᶜ).card :=
      Finset.sum_le_sum hP_loc
    have hle2 : ∑ y ∈ Pᶜ, (G.neighborFinset y ∩ Pᶜ).card ≤ ∑ y ∈ Pᶜ, (G.neighborFinset y ∩ P).card :=
      Finset.sum_le_sum hPc_loc
    omega
  exact ⟨P, hmax, hP_loc, hPc_loc, hhalf⟩

/-- Minimum-degree subgraph pruning: if `G[U]` has strictly more than `|U| * d` edges,
then some nonempty `W ⊆ U` has minimum induced degree at least `d + 1`. -/
theorem exists_min_degree_subgraph (G : SimpleGraph V) (U : Finset V) (d : ℕ)
    (hcard : U.card * d < (inducedEdgeFinset G U).card) :
    ∃ W ⊆ U, W.Nonempty ∧
      (inducedEdgeFinset G U).card ≤ (inducedEdgeFinset G W).card + (U.card - W.card) * d ∧
      ∀ u ∈ W, d < (G.neighborFinset u ∩ W).card := by
  let S : Finset (Finset V) :=
    U.powerset.filter (fun W =>
      (inducedEdgeFinset G U).card ≤ (inducedEdgeFinset G W).card + (U.card - W.card) * d)
  have hUmem : U ∈ S := by
    simp [S]
  obtain ⟨W, hWmem, hWmin⟩ := Finset.exists_min_image S Finset.card ⟨U, hUmem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hWmem
  rcases hWmem with ⟨hWU, hWineq⟩
  have hWne : W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hWe
    subst hWe
    rw [inducedEdgeFinset_empty, Finset.card_empty, Finset.card_empty, Nat.sub_zero, zero_add] at hWineq
    omega
  refine ⟨W, hWU, hWne, hWineq, ?_⟩
  intro u huW
  by_contra hle
  push Not at hle
  let W' := W.erase u
  have hW'sub : W' ⊆ U := (Finset.erase_subset u W).trans hWU
  have hW'card : W'.card + 1 = W.card := by
    have h1 : W'.card = W.card - 1 := Finset.card_erase_of_mem huW
    have hpos : 0 < W.card := Finset.card_pos.mpr ⟨u, huW⟩
    omega
  have hWleU : W.card ≤ U.card := Finset.card_le_card hWU
  have he : (inducedEdgeFinset G W').card + (G.neighborFinset u ∩ W).card =
      (inducedEdgeFinset G W).card := card_inducedEdgeFinset_erase G huW
  have hW'mem : W' ∈ S := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hW'sub, ?_⟩
    have hsub : U.card - W'.card = (U.card - W.card) + 1 := by omega
    rw [hsub, Nat.add_mul, one_mul]
    omega
  have hmin := hWmin W' hW'mem
  omega

end GraphCounting

/-! ## 2. Even-cycle density bound and bad-edge deletion (`EXACT.md` §2) -/

section BadEdgeDeletion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Greedy simple path of length `L` in a bipartite graph `(A, B)` inside `W ⊆ A ∪ B`
where every vertex of `W` has at least `L + 1` neighbors in `W`. -/
private lemma exists_greedy_bipartite_path (H : SimpleGraph V) (A B W : Finset V)
    (hAB : Disjoint A B) (_hWsub : W ⊆ A ∪ B)
    (hbip : ∀ u ∈ W, ∀ v ∈ W, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {L : ℕ} (hdeg : ∀ u ∈ W, L + 1 ≤ (H.neighborFinset u ∩ W).card)
    {v₀ : V} (hv₀W : v₀ ∈ W) (hv₀B : v₀ ∈ B) :
    ∃ p : Fin (L + 1) → V,
      IsSimplePath H L v₀ (p (Fin.last L)) p ∧
      (∀ i : Fin (L + 1), p i ∈ W) ∧
      (∀ i : Fin (L + 1), (Even i.val → p i ∈ B) ∧ (Odd i.val → p i ∈ A)) := by
  induction L with
  | zero =>
      let p : Fin 1 → V := fun _ => v₀
      refine ⟨p, ⟨fun i j _ => Fin.ext (by omega), rfl, rfl, fun i => Fin.elim0 i⟩,
        fun _ => hv₀W, fun i => ?_⟩
      have hi : i.val = 0 := by omega
      exact ⟨fun _ => hv₀B, fun h => by rw [hi] at h; exact absurd h (by decide)⟩
  | succ m ih =>
      have hdeg' : ∀ u ∈ W, m + 1 ≤ (H.neighborFinset u ∩ W).card :=
        fun u hu => le_trans (by omega) (hdeg u hu)
      obtain ⟨q, ⟨hq_inj, hq0, _, hq_adj⟩, hqW, hqAB⟩ := ih hdeg'
      let u := q (Fin.last m)
      have huW : u ∈ W := hqW (Fin.last m)
      let Used : Finset V := Finset.univ.image q
      have hUsed_card : Used.card ≤ m + 1 :=
        (Finset.card_image_le).trans (by simp)
      have hu_used : u ∈ Used := Finset.mem_image.mpr ⟨Fin.last m, Finset.mem_univ _, rfl⟩
      have hne_avail : ((H.neighborFinset u ∩ W) \ Used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : H.neighborFinset u ∩ W ⊆ Used.erase u := by
          intro x hx
          have hxUsed : x ∈ Used := by
            by_contra hnot
            exact Finset.notMem_empty x (hemp ▸ Finset.mem_sdiff.mpr ⟨hx, hnot⟩)
          have hxu : x ≠ u := by
            have hadj : H.Adj u x := (SimpleGraph.mem_neighborFinset H u x).mp (Finset.mem_inter.mp hx).1
            exact hadj.ne.symm
          exact Finset.mem_erase.mpr ⟨hxu, hxUsed⟩
        have hc1 := Finset.card_le_card hsub
        have hc2 := Finset.card_erase_of_mem hu_used
        have hd := hdeg u huW
        omega
      obtain ⟨v, hv⟩ := hne_avail
      rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
      rcases hv with ⟨⟨huv, hvW⟩, hvUsed⟩
      let p : Fin (m + 2) → V := Fin.snoc q v
      have hp_last : p (Fin.last (m + 1)) = v := by simp [p]
      have hp_cast : ∀ i : Fin (m + 1), p i.castSucc = q i := fun i => by simp [p]
      refine ⟨p, ⟨?_, ?_, rfl, ?_⟩, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' hij' => ?_) j
          rw [hp_last, hp_cast] at hij'
          exact absurd (hij' ▸ Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩) hvUsed
        · refine Fin.lastCases (fun hij' => ?_) (fun j' hij' => ?_) j
          · rw [hp_last, hp_cast] at hij'
            exact absurd (hij'.symm ▸ Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩) hvUsed
          · rw [hp_cast, hp_cast] at hij'
            exact congrArg Fin.castSucc (hq_inj hij')
      · change p (0 : Fin (m + 1)).castSucc = v₀
        rw [hp_cast]; exact hq0
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · have h1 : (Fin.last m).castSucc = Fin.castSucc (Fin.last m) := rfl
          have h2 : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [h1, hp_cast, h2, hp_last]
          exact huv
        · have h1 : i'.castSucc.castSucc = i'.castSucc.castSucc := rfl
          have h2 : i'.castSucc.succ = i'.succ.castSucc := rfl
          rw [h2, hp_cast, hp_cast]
          exact hq_adj i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hp_last]; exact hvW
        · rw [hp_cast]; exact hqW i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · rw [hp_last]
          have hstep := hbip u huW v hvW huv
          have hlast_val : (Fin.last (m + 1)).val = m + 1 := rfl
          rw [hlast_val]
          constructor
          · intro heven
            have hodd : Odd m := by
              rcases heven with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
            have huA : u ∈ A := (hqAB (Fin.last m)).2 hodd
            rcases hstep with ⟨_, hvB⟩ | ⟨huB, _⟩
            · exact hvB
            · exact absurd huB (Finset.disjoint_left.mp hAB huA)
          · intro hodd
            have heven : Even m := by
              rcases hodd with ⟨t, ht⟩; exact ⟨t, by omega⟩
            have huB : u ∈ B := (hqAB (Fin.last m)).1 heven
            rcases hstep with ⟨huA, _⟩ | ⟨_, hvA⟩
            · exact absurd huB (Finset.disjoint_left.mp hAB huA)
            · exact hvA
        · rw [hp_cast]
          exact hqAB i'

/-- Elementary even-cycle density bound (`EXACT.md` §2):
any `n`-vertex graph with no simple cycle of even length `k ≥ 4` has at most
`4 n (√(n k) + 2)` edges. -/
theorem no_even_cycle_edge_bound {n k : ℕ} (hk4 : 4 ≤ k) (hkeven : Even k)
    (H : SimpleGraph (Fin n)) (hnocyc : ∀ c : Fin k → Fin n, ¬ IsSimpleCycle H k c) :
    (H.edgeFinset.card : ℝ) ≤ 4 * (n : ℝ) * (Real.sqrt ((n : ℝ) * (k : ℝ)) + 2) := by
  by_cases hsmall : H.edgeFinset.card ≤ 8 * n
  · have h1 : (H.edgeFinset.card : ℝ) ≤ 8 * (n : ℝ) := by exact_mod_cast hsmall
    have hnn : 0 ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) := Real.sqrt_nonneg _
    nlinarith
  · push Not at hsmall
    have hn_pos : 0 < n := by
      by_contra h0; have hn0 : n = 0 := by omega
      subst hn0
      have : H.edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e _; induction e using Sym2.ind with | _ u _ => exact Fin.elim0 u
      omega
    obtain ⟨P, _, _, _, hhalf⟩ := exists_max_cut H
    -- Bipartite subgraph `H₁` keeping only cross edges between `P` and `Pᶜ` (opaque to preserve Classical `DecidableRel`)
    obtain ⟨H₁, hH1_adj⟩ : ∃ H₁ : SimpleGraph (Fin n),
        ∀ u v, H₁.Adj u v ↔ H.Adj u v ∧ ((u ∈ P ∧ v ∈ Pᶜ) ∨ (u ∈ Pᶜ ∧ v ∈ P)) :=
      ⟨{ Adj := fun u v => H.Adj u v ∧ ((u ∈ P ∧ v ∈ Pᶜ) ∨ (u ∈ Pᶜ ∧ v ∈ P))
         symm := ⟨fun _ _ ⟨h, hp⟩ =>
           ⟨h.symm, hp.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩⟩
         loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩ }, fun _ _ => Iff.rfl⟩
    have hH1_le : H₁ ≤ H := fun u v h => ((hH1_adj u v).mp h).1
    have hH1_edges : H₁.edgeFinset = crossEdgeFinset H P Pᶜ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
          simp only [crossEdgeFinset, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.eq_iff]
          change H₁.Adj u v ↔ H.Adj u v ∧ ∃ a ∈ P, ∃ b ∈ Pᶜ, u = a ∧ v = b ∨ u = b ∧ v = a
          rw [hH1_adj]
          constructor
          · rintro ⟨huv, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
            · exact ⟨huv, u, hu, v, hv, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨huv, v, hv, u, hu, Or.inr ⟨rfl, rfl⟩⟩
          · rintro ⟨huv, a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨huv, Or.inl ⟨ha, hb⟩⟩
            · exact ⟨huv, Or.inr ⟨hb, ha⟩⟩
    have hm1_gt : 4 * n < H₁.edgeFinset.card := by
      rw [hH1_edges]; omega
    let D₁ : ℕ := H₁.edgeFinset.card / (2 * n)
    have hD1_ge2 : 2 ≤ D₁ := by
      dsimp only [D₁]
      exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
    have hprune1_cond : (Finset.univ : Finset (Fin n)).card * (D₁ - 1) <
        (inducedEdgeFinset H₁ Finset.univ).card := by
      rw [inducedEdgeFinset_univ, Finset.card_univ, Fintype.card_fin]
      have hdiv : 2 * (n * D₁) ≤ H₁.edgeFinset.card := by
        simpa [mul_assoc] using Nat.mul_div_le H₁.edgeFinset.card (2 * n)
      have hle : n * (D₁ - 1) ≤ n * D₁ := Nat.mul_le_mul_left n (Nat.sub_le D₁ 1)
      have hpos : 0 < n * D₁ := Nat.mul_pos hn_pos (by omega)
      linarith
    obtain ⟨U, _, hUne, _, hUdeg⟩ := exists_min_degree_subgraph H₁ Finset.univ (D₁ - 1) hprune1_cond
    obtain ⟨w, hwU⟩ := hUne
    -- Let `S_same` be `w`'s part and `B' = N_{H₁}(w) ∩ U` (in the opposite part)
    let S_same : Finset (Fin n) := if w ∈ P then P else Pᶜ
    let S_opp : Finset (Fin n) := if w ∈ P then Pᶜ else P
    have hSdisj : Disjoint S_same S_opp := by
      dsimp only [S_same, S_opp]
      split_ifs
      · exact disjoint_compl_right
      · exact disjoint_compl_left
    have hH1_bip : ∀ u v, H₁.Adj u v → (u ∈ S_same ∧ v ∈ S_opp) ∨ (u ∈ S_opp ∧ v ∈ S_same) := by
      intro u v huv
      have h2 := ((hH1_adj u v).mp huv).2
      dsimp only [S_same, S_opp]
      split_ifs
      · exact h2
      · exact h2.symm
    have hw_same : w ∈ S_same := by
      dsimp only [S_same]; split_ifs with hwP; exact hwP; exact Finset.mem_compl.mpr hwP
    let A' : Finset (Fin n) := (U.erase w) ∩ S_same
    let B' : Finset (Fin n) := H₁.neighborFinset w ∩ U
    have hB'sub : B' ⊆ S_opp := by
      intro y hy
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
      rcases hH1_bip w y hy.1 with ⟨_, hyO⟩ | ⟨hwO, _⟩
      · exact hyO
      · exact absurd hwO (Finset.disjoint_left.mp hSdisj hw_same)
    have hA'B' : Disjoint A' B' :=
      hSdisj.mono Finset.inter_subset_right hB'sub
    have hw_not_A'B' : w ∉ A' ∪ B' := by
      rw [Finset.mem_union, not_or]
      refine ⟨by simp [A'], fun hwB => ?_⟩
      have hadj : H₁.Adj w w := (SimpleGraph.mem_neighborFinset H₁ w w).mp (Finset.mem_inter.mp hwB).1
      exact hadj.ne rfl
    -- Bipartite subgraph `H₂` of `H₁` between `A'` and `B'` (opaque to preserve Classical `DecidableRel`)
    obtain ⟨H₂, hH2_adj⟩ : ∃ H₂ : SimpleGraph (Fin n),
        ∀ u v, H₂.Adj u v ↔ H₁.Adj u v ∧ ((u ∈ A' ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A')) :=
      ⟨{ Adj := fun u v => H₁.Adj u v ∧ ((u ∈ A' ∧ v ∈ B') ∨ (u ∈ B' ∧ v ∈ A'))
         symm := ⟨fun _ _ ⟨h, hp⟩ =>
           ⟨h.symm, hp.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩⟩
         loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩ }, fun _ _ => Iff.rfl⟩
    have hH2_le : H₂ ≤ H := fun u v h => hH1_le ((hH2_adj u v).mp h).1
    have hH2_ind : inducedEdgeFinset H₂ (A' ∪ B') = crossEdgeFinset H₁ A' B' := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
          simp only [inducedEdgeFinset, crossEdgeFinset, Finset.mem_filter,
            SimpleGraph.mem_edgeFinset, Sym2.eq_iff]
          change H₂.Adj u v ∧ (∀ z ∈ s(u, v), z ∈ A' ∪ B') ↔
            H₁.Adj u v ∧ ∃ a ∈ A', ∃ b ∈ B', u = a ∧ v = b ∨ u = b ∧ v = a
          rw [hH2_adj]
          constructor
          · rintro ⟨⟨huv, ⟨huA, hvB⟩ | ⟨huB, hvA⟩⟩, _⟩
            · exact ⟨huv, u, huA, v, hvB, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨huv, v, hvA, u, huB, Or.inr ⟨rfl, rfl⟩⟩
          · rintro ⟨huv, a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨⟨huv, Or.inl ⟨ha, hb⟩⟩, fun z hz => by
                rcases Sym2.mem_iff.mp hz with rfl | rfl
                · exact Finset.mem_union_left B' ha
                · exact Finset.mem_union_right A' hb⟩
            · exact ⟨⟨huv, Or.inr ⟨hb, ha⟩⟩, fun z hz => by
                rcases Sym2.mem_iff.mp hz with rfl | rfl
                · exact Finset.mem_union_right A' hb
                · exact Finset.mem_union_left B' ha⟩
    -- Lower bound `|E(H₂[A' ∪ B'])| ≥ D₁ * (D₁ - 1)`
    have hB'card : D₁ ≤ B'.card := by
      have h1 := hUdeg w hwU; dsimp only [B']; omega
    have hH2_edges : D₁ * (D₁ - 1) ≤ (inducedEdgeFinset H₂ (A' ∪ B')).card := by
      rw [hH2_ind, crossEdgeFinset_comm, card_crossEdgeFinset H₁ hA'B'.symm]
      have hdeg_y : ∀ y ∈ B', D₁ - 1 ≤ (H₁.neighborFinset y ∩ A').card := by
        intro y hy
        have hyU : y ∈ U := (Finset.mem_inter.mp hy).2
        have hyO : y ∈ S_opp := hB'sub hy
        have hdegU : D₁ ≤ (H₁.neighborFinset y ∩ U).card := by
          have h1 := hUdeg y hyU; omega
        have hsub : (H₁.neighborFinset y ∩ U).erase w ⊆ H₁.neighborFinset y ∩ A' := by
          intro x hx
          rw [Finset.mem_erase, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
          refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H₁ y x).mpr hx.2.1,
            Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hx.1, hx.2.2⟩, ?_⟩⟩
          rcases hH1_bip y x hx.2.1 with ⟨hyS, _⟩ | ⟨_, hxS⟩
          · exact absurd hyO (Finset.disjoint_left.mp hSdisj hyS)
          · exact hxS
        have h1 : (H₁.neighborFinset y ∩ U).card - 1 ≤ ((H₁.neighborFinset y ∩ U).erase w).card := by
          by_cases hw_in : w ∈ H₁.neighborFinset y ∩ U
          · rw [Finset.card_erase_of_mem hw_in]
          · rw [Finset.erase_eq_of_notMem hw_in]; omega
        have h2 := Finset.card_le_card hsub
        omega
      calc
        D₁ * (D₁ - 1) ≤ B'.card * (D₁ - 1) := Nat.mul_le_mul_right _ hB'card
        _ = ∑ _y ∈ B', (D₁ - 1) := by simp
        _ ≤ ∑ y ∈ B', (H₁.neighborFinset y ∩ A').card := Finset.sum_le_sum hdeg_y
    -- Show `D₁ * (D₁ - 1) ≤ n * (k - 2)` (otherwise greedy path closes through `w` to a `k`-cycle!)
    have hD1_bound : D₁ * (D₁ - 1) ≤ n * (k - 2) := by
      by_contra hgt
      push Not at hgt
      have hcardAB : (A' ∪ B').card ≤ n := by
        simpa using Finset.card_le_univ (A' ∪ B')
      have hprune2 : (A' ∪ B').card * (k - 2) < (inducedEdgeFinset H₂ (A' ∪ B')).card := by
        calc
          (A' ∪ B').card * (k - 2) ≤ n * (k - 2) := Nat.mul_le_mul_right _ hcardAB
          _ < D₁ * (D₁ - 1) := hgt
          _ ≤ (inducedEdgeFinset H₂ (A' ∪ B')).card := hH2_edges
      obtain ⟨W, hWsub, hWne, _, hWdeg⟩ := exists_min_degree_subgraph H₂ (A' ∪ B') (k - 2) hprune2
      -- Find a starting vertex `v₀ ∈ W ∩ B'`
      have hWB'_ne : (W ∩ B').Nonempty := by
        obtain ⟨u, huW⟩ := hWne
        have huAB := hWsub huW
        rw [Finset.mem_union] at huAB
        rcases huAB with huA | huB
        · have hpos : 0 < (H₂.neighborFinset u ∩ W).card :=
            lt_of_le_of_lt (Nat.zero_le _) (hWdeg u huW)
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
          rcases ((hH2_adj u v).mp hv.1).2 with ⟨_, hvB⟩ | ⟨huB, _⟩
          · exact ⟨v, Finset.mem_inter.mpr ⟨hv.2, hvB⟩⟩
          · exact absurd huB (Finset.disjoint_left.mp hA'B' huA)
        · exact ⟨u, Finset.mem_inter.mpr ⟨huW, huB⟩⟩
      obtain ⟨v₀, hv₀⟩ := hWB'_ne
      rw [Finset.mem_inter] at hv₀
      have hWdeg' : ∀ u ∈ W, (k - 2) + 1 ≤ (H₂.neighborFinset u ∩ W).card :=
        fun u hu => Nat.succ_le_of_lt (hWdeg u hu)
      obtain ⟨p, hp_path, hpW, hpAB⟩ := exists_greedy_bipartite_path H₂ A' B' W hA'B' hWsub
        (fun u _ v _ huv => ((hH2_adj u v).mp huv).2) hWdeg' hv₀.1 hv₀.2
      have hk2_even : Even (k - 2) := by
        rcases hkeven with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
      have hv_end_B : p (Fin.last (k - 2)) ∈ B' := (hpAB (Fin.last (k - 2))).1 hk2_even
      have hne_ends : v₀ ≠ p (Fin.last (k - 2)) := by
        intro heq
        have h0last : (0 : Fin (k - 2 + 1)) = Fin.last (k - 2) :=
          hp_path.1 (hp_path.2.1.trans heq)
        have := congrArg Fin.val h0last
        simp at this; omega
      have hw_adj1 : H.Adj (p (Fin.last (k - 2))) w :=
        (hH1_le ((SimpleGraph.mem_neighborFinset H₁ w _).mp (Finset.mem_inter.mp hv_end_B).1)).symm
      have hw_adj2 : H.Adj w v₀ :=
        hH1_le ((SimpleGraph.mem_neighborFinset H₁ w _).mp (Finset.mem_inter.mp hv₀.2).1)
      let p₂ : Fin 3 → Fin n := ![p (Fin.last (k - 2)), w, v₀]
      have hp₂ : IsSimplePath H 2 (p (Fin.last (k - 2))) v₀ p₂ := by
        refine ⟨?_, rfl, rfl, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp [p₂] at hij ⊢
          · exact absurd hij hw_adj1.ne
          · exact absurd hij.symm hne_ends
          · exact absurd hij.symm hw_adj1.ne
          · exact absurd hij hw_adj2.ne
          · exact absurd hij hne_ends
          · exact absurd hij.symm hw_adj2.ne
        · intro i; fin_cases i
          · exact hw_adj1
          · exact hw_adj2
      have hp_H : IsSimplePath H (k - 2) v₀ (p (Fin.last (k - 2))) p :=
        ⟨hp_path.1, hp_path.2.1, hp_path.2.2.1, fun i => hH2_le (hp_path.2.2.2 i)⟩
      have hdisj_paths : ∀ (i : Fin (k - 2 + 1)) (j : Fin 3),
          i ≠ 0 → i ≠ Fin.last (k - 2) → j ≠ 0 → j ≠ Fin.last 2 → p i ≠ p₂ j := by
        intro i j _ _ hj0 hj2 heq
        fin_cases j
        · exact absurd rfl hj0
        · change p i = w at heq
          exact hw_not_A'B' (hWsub (heq ▸ hpW i))
        · exact absurd rfl hj2
      obtain ⟨c, hc, _, _⟩ := isSimpleCycle_of_two_paths (L₁ := k - 2) (L₂ := 2) (ℓ := k)
        (by omega) (by omega) (by omega) (by omega) hne_ends hp_H hp₂ hdisj_paths
      exact hnocyc c hc
    -- Convert `D₁ * (D₁ - 1) ≤ n * (k - 2)` to real inequality on `H.edgeFinset.card`
    have hreal_D1 : (H.edgeFinset.card : ℝ) / (4 * (n : ℝ)) - 1 < (D₁ : ℝ) := by
      have hm1_r : (H.edgeFinset.card : ℝ) / 2 ≤ (H₁.edgeFinset.card : ℝ) := by
        rw [hH1_edges]
        have : (H.edgeFinset.card : ℝ) ≤ 2 * ((crossEdgeFinset H P Pᶜ).card : ℝ) := by exact_mod_cast hhalf
        linarith
      have hnat_div : H₁.edgeFinset.card < (D₁ + 1) * (2 * n) := by
        have := Nat.lt_div_mul_add (a := H₁.edgeFinset.card) (b := 2 * n) (by omega)
        dsimp only [D₁]; nlinarith
      have hnat_r : (H₁.edgeFinset.card : ℝ) < ((D₁ : ℝ) + 1) * (2 * (n : ℝ)) := by exact_mod_cast hnat_div
      have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have h1 : (H.edgeFinset.card : ℝ) / (4 * (n : ℝ)) ≤ (H₁.edgeFinset.card : ℝ) / (2 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : (H₁.edgeFinset.card : ℝ) / (2 * (n : ℝ)) < (D₁ : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    have hprod_r : ((D₁ : ℝ)) * ((D₁ : ℝ) - 1) ≤ (n : ℝ) * (k : ℝ) := by
      have h1 : (D₁ * (D₁ - 1) : ℕ) ≤ n * k := le_trans hD1_bound (Nat.mul_le_mul_left n (by omega))
      have h2 : ((D₁ * (D₁ - 1) : ℕ) : ℝ) ≤ ((n * k : ℕ) : ℝ) := by exact_mod_cast h1
      have hsub : ((D₁ - 1 : ℕ) : ℝ) = (D₁ : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ D₁ by omega)]; simp
      push_cast at h2
      rwa [hsub] at h2
    set x : ℝ := (H.edgeFinset.card : ℝ) / (4 * (n : ℝ)) - 2
    have hx_le : x ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) := by
      by_contra hgt
      push Not at hgt
      have hx_pos : 0 < x := lt_of_le_of_lt (Real.sqrt_nonneg _) hgt
      have hsq : (n : ℝ) * (k : ℝ) < x ^ 2 := by
        have := mul_lt_mul'' hgt hgt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
      have hle_D1 : x + 1 < (D₁ : ℝ) := by dsimp only [x]; linarith
      have hlt_prod : x ^ 2 < (D₁ : ℝ) * ((D₁ : ℝ) - 1) := by nlinarith
      linarith
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hdiv : (H.edgeFinset.card : ℝ) / (4 * (n : ℝ)) ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) + 2 := by
      dsimp only [x] at hx_le; linarith
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))).mp hdiv
    linarith

/-- Number of subsets `S : Finset (Fin n)` containing `P` and disjoint from `Q`
when `Disjoint P Q` is `2 ^ (n - (P ∪ Q).card)`. -/
private lemma card_subsets_containing_disjoint {n : ℕ} {P Q : Finset (Fin n)} (hPQ : Disjoint P Q) :
    (Finset.univ.filter (fun S : Finset (Fin n) => P ⊆ S ∧ Disjoint S Q)).card =
      2 ^ (n - (P ∪ Q).card) := by
  let R : Finset (Fin n) := (P ∪ Q)ᶜ
  have hbi : R.powerset.image (fun T => P ∪ T) =
      Finset.univ.filter (fun S : Finset (Fin n) => P ⊆ S ∧ Disjoint S Q) := by
    ext S
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨T, hTR, rfl⟩
      refine ⟨Finset.subset_union_left, Finset.disjoint_union_left.mpr ⟨hPQ, ?_⟩⟩
      rw [Finset.disjoint_left]; intro x hxT hxQ
      exact Finset.mem_compl.mp (hTR hxT) (Finset.mem_union_right P hxQ)
    · rintro ⟨hPS, hSQ⟩
      refine ⟨S \ P, ?_, Finset.union_sdiff_of_subset hPS⟩
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_compl, Finset.mem_union, not_or]
      exact ⟨hx.2, Finset.disjoint_left.mp hSQ hx.1⟩
  have hinj : Set.InjOn (fun T => P ∪ T) (R.powerset : Set (Finset (Fin n))) := by
    intro T₁ h1 T₂ h2 heq
    rw [Finset.mem_coe, Finset.mem_powerset] at h1 h2
    have hd1 : Disjoint P T₁ := Finset.disjoint_left.mpr fun x hxP hxT =>
      Finset.mem_compl.mp (h1 hxT) (Finset.mem_union_left Q hxP)
    have hd2 : Disjoint P T₂ := Finset.disjoint_left.mpr fun x hxP hxT =>
      Finset.mem_compl.mp (h2 hxT) (Finset.mem_union_left Q hxP)
    have : (P ∪ T₁) \ P = (P ∪ T₂) \ P := congrArg (· \ P) heq
    rwa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] at this
  rw [← hbi, Finset.card_image_of_injOn hinj, Finset.card_powerset]
  have hRcard : R.card = n - (P ∪ Q).card := by
    simp only [R, Finset.card_compl, Fintype.card_fin]
  rw [hRcard]

/-- A good edge for length `ℓ ≥ 9` (`EXACT.md` §2): for every set `F` of at most 5 other
vertices avoiding the endpoints `u, v`, there exists a simple path of length `ℓ - 6` in `G`
from `u` to `v` avoiding `F`. -/
def IsGoodEdgeForLen {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ : ℕ) (u v : Fin n) : Prop :=
  G.Adj u v ∧
  ∀ F : Finset (Fin n), F.card ≤ 5 → u ∉ F → v ∉ F →
    ∃ p : Fin (ℓ - 6 + 1) → Fin n,
      IsSimplePath G (ℓ - 6) u v p ∧ ∀ i : Fin (ℓ - 6 + 1), p i ∉ F

lemma isGoodEdgeForLen_symm {n : ℕ} {G : SimpleGraph (Fin n)} {ℓ : ℕ} {u v : Fin n}
    (h : IsGoodEdgeForLen G ℓ u v) : IsGoodEdgeForLen G ℓ v u := by
  refine ⟨h.1.symm, fun F hFc hvF huF => ?_⟩
  obtain ⟨p, ⟨hp_inj, hp0, hplast, hp_adj⟩, hpF⟩ := h.2 F hFc huF hvF
  let q : Fin (ℓ - 6 + 1) → Fin n := fun i => p i.rev
  refine ⟨q, ⟨hp_inj.comp Fin.rev_injective, ?_, ?_, ?_⟩, fun i => hpF i.rev⟩
  · simp [q, hplast]
  · simp [q, hp0]
  · intro i
    dsimp only [q]
    have h1 : i.succ.rev = i.rev.castSucc := by ext; simp
    have h2 : i.castSucc.rev = i.rev.succ := by ext; simp; omega
    rw [h1, h2]
    exact (hp_adj i.rev).symm

/-- `EXACT.md` §2 bad-edge deletion for odd `ℓ ≥ 9`:
deleting at most `ε n²` bad edges leaves `G' ≤ G` in which any two distinct `7`-compatible
edges are `ℓ`-compatible in `G`. -/
theorem bad_edge_deletion_odd {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧
      ∀ (n ℓ : ℕ) (G : SimpleGraph (Fin n)),
        n₀ ≤ n → 9 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ c₀ * (n : ℝ) →
        ∃ G' : SimpleGraph (Fin n), G' ≤ G ∧
          ((G.edgeFinset \ G'.edgeFinset).card : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧
          ∀ e₁ e₂ : Sym2 (Fin n), e₁ ≠ e₂ → Compatible G' 7 e₁ e₂ → Compatible G ℓ e₁ e₂ := by
  let c₀ : ℝ := (ε / 1024) ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  let n₀ : ℕ := max 10 (Nat.ceil (2048 / ε))
  refine ⟨c₀, n₀, hc₀_pos, ?_⟩
  intro n ℓ G hn hℓ9 hℓodd hℓc₀
  let G' : SimpleGraph (Fin n) := {
    Adj := fun u v => IsGoodEdgeForLen G ℓ u v
    symm := ⟨fun _ _ h => isGoodEdgeForLen_symm h⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩
  }
  have hG'_le : G' ≤ G := fun _ _ h => h.1
  refine ⟨G', hG'_le, ?_, ?_⟩
  · -- Part 1: Count bad edges `B = G.edgeFinset \ G'.edgeFinset`.
    let B : Finset (Sym2 (Fin n)) := G.edgeFinset \ G'.edgeFinset
    have hbad_block : ∀ e ∈ B, ∃ F : Finset (Fin n), F.card ≤ 5 ∧
        (∀ x ∈ e, x ∉ F) ∧
        ∀ u v : Fin n, e = s(u, v) →
          ∀ p : Fin (ℓ - 6 + 1) → Fin n,
            IsSimplePath G (ℓ - 6) u v p → ∃ i, p i ∈ F := by
      intro e he
      rw [Finset.mem_sdiff] at he
      induction e using Sym2.ind with
      | _ u v =>
          have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he.1
          have hnot : ¬ IsGoodEdgeForLen G ℓ u v := by
            intro hg; exact he.2 (SimpleGraph.mem_edgeFinset.mpr hg)
          unfold IsGoodEdgeForLen at hnot
          push Not at hnot
          obtain ⟨F, hFc, huF, hvF, hnop⟩ := hnot huv
          refine ⟨F, hFc, fun x hx => ?_, fun a b hab => ?_⟩
          · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
          · rw [Sym2.eq_iff] at hab
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnop
            · intro p hp
              let q : Fin (ℓ - 6 + 1) → Fin n := fun i => p i.rev
              have hq : IsSimplePath G (ℓ - 6) u v q := by
                refine ⟨hp.1.comp Fin.rev_injective, by simp [q, hp.2.2.1],
                  by simp [q, hp.2.1], fun i => ?_⟩
                dsimp only [q]
                have h1 : i.succ.rev = i.rev.castSucc := by ext; simp
                have h2 : i.castSucc.rev = i.rev.succ := by ext; simp; omega
                rw [h1, h2]; exact (hp.2.2.2 i.rev).symm
              obtain ⟨i, hi⟩ := hnop q hq
              exact ⟨i.rev, hi⟩
    let blockOf : Sym2 (Fin n) → Finset (Fin n) := fun e =>
      if h : e ∈ B then (hbad_block e h).choose else ∅
    let K : Finset (Fin n) → Finset (Sym2 (Fin n)) := fun S =>
      B.filter (fun e => (∀ x ∈ e, x ∈ S) ∧ Disjoint S (blockOf e))
    -- Averaging over all `S : Finset (Fin n)`: `2^n * |B| ≤ 2^7 * ∑ S, |(K S)|`
    have hsum_ge : 2 ^ n * B.card ≤ 128 * ∑ S : Finset (Fin n), (K S).card := by
      have hswap : ∑ S : Finset (Fin n), (K S).card =
          ∑ e ∈ B, (Finset.univ.filter (fun S : Finset (Fin n) =>
            (∀ x ∈ e, x ∈ S) ∧ Disjoint S (blockOf e))).card := by
        simp_rw [K, Finset.card_filter]
        rw [Finset.sum_comm]
      rw [hswap, Finset.mul_sum]
      have hterm : ∀ e ∈ B, 2 ^ n ≤
          128 * (Finset.univ.filter (fun S : Finset (Fin n) =>
            (∀ x ∈ e, x ∈ S) ∧ Disjoint S (blockOf e))).card := by
        intro e he
        have hspec := (hbad_block e he).choose_spec
        have hblk : blockOf e = (hbad_block e he).choose := by simp only [blockOf, he, ↓reduceDIte]
        induction e using Sym2.ind with
        | _ u v =>
            let P : Finset (Fin n) := {u, v}
            have hPQ : Disjoint P (blockOf s(u, v)) := by
              rw [Finset.disjoint_left]; intro x hxP hxQ
              rw [hblk] at hxQ
              simp only [P, Finset.mem_insert, Finset.mem_singleton] at hxP
              rcases hxP with hxu | hxv
              · rw [hxu] at hxQ; exact hspec.2.1 u (Sym2.mem_mk_left u v) hxQ
              · rw [hxv] at hxQ; exact hspec.2.1 v (Sym2.mem_mk_right u v) hxQ
            have hfilt : Finset.univ.filter (fun S : Finset (Fin n) =>
                (∀ x ∈ s(u, v), x ∈ S) ∧ Disjoint S (blockOf s(u, v))) =
                Finset.univ.filter (fun S : Finset (Fin n) => P ⊆ S ∧ Disjoint S (blockOf s(u, v))) := by
              ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P,
                Finset.insert_subset_iff, Finset.singleton_subset_iff]
              exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1 u (Sym2.mem_mk_left u v), h1 v (Sym2.mem_mk_right u v)⟩, h2⟩,
                fun ⟨⟨huS, hvS⟩, h2⟩ => ⟨fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption, h2⟩⟩
            rw [hfilt, card_subsets_containing_disjoint hPQ]
            have hPUQ : (P ∪ blockOf s(u, v)).card ≤ 7 := by
              have h1 := Finset.card_union_le P (blockOf s(u, v))
              have hP2 : P.card ≤ 2 := by
                calc P.card ≤ ({v} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
                  _ = 2 := by simp
              have hFc : (blockOf s(u, v)).card ≤ 5 := hblk ▸ hspec.1
              omega
            have h7 : n ≤ 7 + (n - (P ∪ blockOf s(u, v)).card) := by omega
            calc
              2 ^ n ≤ 2 ^ (7 + (n - (P ∪ blockOf s(u, v)).card)) := Nat.pow_le_pow_right (by omega) h7
              _ = 128 * 2 ^ (n - (P ∪ blockOf s(u, v)).card) := by rw [pow_add]; norm_num
      calc
        2 ^ n * B.card = ∑ _e ∈ B, 2 ^ n := by simp [mul_comm]
        _ ≤ ∑ e ∈ B, 128 * (Finset.univ.filter (fun S : Finset (Fin n) =>
              (∀ x ∈ e, x ∈ S) ∧ Disjoint S (blockOf e))).card := Finset.sum_le_sum hterm
    -- Pigeonhole: pick `S₀` maximizing `(K S).card`
    obtain ⟨S₀, _, hS₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin n)))
      (fun S => (K S).card) ⟨∅, Finset.mem_univ _⟩
    have hB_le_K : B.card ≤ 128 * (K S₀).card := by
      have hsum_le : ∑ S : Finset (Fin n), (K S).card ≤ 2 ^ n * (K S₀).card := by
        calc
          ∑ S : Finset (Fin n), (K S).card ≤ ∑ _S : Finset (Fin n), (K S₀).card :=
            Finset.sum_le_sum fun S _ => hS₀max S (Finset.mem_univ _)
          _ = 2 ^ n * (K S₀).card := by simp [Fintype.card_finset, Fintype.card_fin]
      have hmul : 2 ^ n * B.card ≤ 2 ^ n * (128 * (K S₀).card) := by nlinarith
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    -- Form graph `H` with edge set `K S₀` (opaque to preserve Classical `DecidableRel`) and show `H` has NO simple `(ℓ - 5)`-cycle!
    obtain ⟨H, hH_adj⟩ : ∃ H : SimpleGraph (Fin n), ∀ u v, H.Adj u v ↔ s(u, v) ∈ K S₀ :=
      ⟨{ Adj := fun u v => s(u, v) ∈ K S₀
         symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
         loopless := ⟨fun u h => by
           have hm := (Finset.mem_filter.mp h).1
           exact (SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp hm).1).ne rfl⟩ },
       fun _ _ => Iff.rfl⟩
    have hH_edges : H.edgeFinset = K S₀ := by
      ext e; induction e using Sym2.ind with | _ u v => simp [SimpleGraph.mem_edgeFinset, hH_adj]
    have hH_le_G : H ≤ G := fun u v huv =>
      SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ((hH_adj u v).mp huv)).1).1
    have hH_nocyc : ∀ c : Fin (ℓ - 5) → Fin n, ¬ IsSimpleCycle H (ℓ - 5) c := by
      intro c hc
      have hk4 : 4 ≤ ℓ - 5 := by omega
      let i0 : Fin (ℓ - 5) := ⟨0, by omega⟩
      let i1 : Fin (ℓ - 5) := finNext i0
      have he0 : s(c i0, c i1) ∈ K S₀ := (hH_adj _ _).mp (hc.2.2 i0)
      have he0_spec := Finset.mem_filter.mp he0
      have he0B : s(c i0, c i1) ∈ B := he0_spec.1
      have hS0_disj : Disjoint S₀ (blockOf s(c i0, c i1)) := he0_spec.2.2
      -- Every vertex `c i` belongs to `S₀`, hence avoids `blockOf s(c i0, c i1)`!
      have hc_in_S0 : ∀ i : Fin (ℓ - 5), c i ∈ S₀ := by
        intro i
        have hei := Finset.mem_filter.mp ((hH_adj _ _).mp (hc.2.2 i))
        exact hei.2.1 (c i) (Sym2.mem_mk_left _ _)
      -- Build the simple `(ℓ - 6)`-path in `G` from `c i0` to `c i1` going backwards along `c`!
      let p : Fin (ℓ - 6 + 1) → Fin n := fun t =>
        c ⟨(ℓ - 5 - t.val) % (ℓ - 5), Nat.mod_lt _ (by omega)⟩
      have hp_idx_inj : Function.Injective (fun t : Fin (ℓ - 6 + 1) =>
          (⟨(ℓ - 5 - t.val) % (ℓ - 5), Nat.mod_lt _ (by omega)⟩ : Fin (ℓ - 5))) := by
        intro t₁ t₂ heq
        have hv : (ℓ - 5 - t₁.val) % (ℓ - 5) = (ℓ - 5 - t₂.val) % (ℓ - 5) := congrArg Fin.val heq
        by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
        · exact Fin.ext (by omega)
        · rw [h1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [h2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          exact Fin.ext (by omega)
      have hp_path : IsSimplePath G (ℓ - 6) (c i0) (c i1) p := by
        refine ⟨hc.2.1.comp hp_idx_inj, ?_, ?_, ?_⟩
        · dsimp only [p, i0]; congr 1; ext; simp
        · dsimp only [p, i1, finNext, i0]
          congr 1; ext
          simp only [Fin.val_last]
          have hsub : ℓ - 5 - (ℓ - 6) = 1 := by omega
          rw [hsub]
        · intro t
          dsimp only [p]
          have hstep : finNext (⟨(ℓ - 5 - t.succ.val) % (ℓ - 5), Nat.mod_lt _ (by omega)⟩ : Fin (ℓ - 5)) =
              ⟨(ℓ - 5 - t.castSucc.val) % (ℓ - 5), Nat.mod_lt _ (by omega)⟩ := by
            ext
            simp only [finNext, Fin.val_succ, Fin.val_castSucc]
            have hlt1 : ℓ - 5 - (t.val + 1) < ℓ - 5 := by omega
            rw [Nat.mod_eq_of_lt hlt1]
            by_cases ht0 : t.val = 0
            · rw [ht0, Nat.sub_zero, Nat.mod_self, show ℓ - 5 - (0 + 1) + 1 = ℓ - 5 by omega, Nat.mod_self]
            · have hlt2 : ℓ - 5 - t.val < ℓ - 5 := by omega
              rw [show ℓ - 5 - (t.val + 1) + 1 = ℓ - 5 - t.val by omega,
                Nat.mod_eq_of_lt hlt2]
          have hadj := hc.2.2 ⟨(ℓ - 5 - t.succ.val) % (ℓ - 5), Nat.mod_lt _ (by omega)⟩
          rw [hstep] at hadj
          exact (hH_le_G hadj).symm
      have hspec := (hbad_block s(c i0, c i1) he0B).choose_spec
      have hblk : blockOf s(c i0, c i1) = (hbad_block s(c i0, c i1) he0B).choose := by
        simp only [blockOf, he0B, ↓reduceDIte]
      obtain ⟨t, htF⟩ := hspec.2.2 (c i0) (c i1) rfl p hp_path
      exact Finset.disjoint_left.mp hS0_disj (hc_in_S0 _) (hblk.symm ▸ htF)
    have hk_even : Even (ℓ - 5) := by
      rcases hℓodd with ⟨t, ht⟩; exact ⟨t - 2, by omega⟩
    have hH_bound := no_even_cycle_edge_bound (n := n) (k := ℓ - 5) (by omega) hk_even H hH_nocyc
    have hH_card : H.edgeFinset.card = (K S₀).card := congrArg Finset.card hH_edges
    rw [hH_card] at hH_bound
    have hB_real : (B.card : ℝ) ≤ 128 * ((K S₀).card : ℝ) := by exact_mod_cast hB_le_K
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 10 ≤ n := le_trans (le_max_left _ _) hn
      exact_mod_cast (by omega : 0 < n)
    have hsqrt_le : Real.sqrt ((n : ℝ) * ((ℓ - 5 : ℕ) : ℝ)) ≤ (ε / 1024) * (n : ℝ) := by
      have h1 : ((ℓ - 5 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : ℓ - 5 ≤ ℓ)
      have h2 : (n : ℝ) * ((ℓ - 5 : ℕ) : ℝ) ≤ ((ε / 1024) * (n : ℝ)) ^ 2 := by
        calc
          (n : ℝ) * ((ℓ - 5 : ℕ) : ℝ) ≤ (n : ℝ) * (ℓ : ℝ) := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
          _ ≤ (n : ℝ) * (c₀ * (n : ℝ)) := mul_le_mul_of_nonneg_left hℓc₀ (le_of_lt hn_pos)
          _ = ((ε / 1024) * (n : ℝ)) ^ 2 := by dsimp only [c₀]; ring
      calc
        Real.sqrt ((n : ℝ) * ((ℓ - 5 : ℕ) : ℝ)) ≤ Real.sqrt (((ε / 1024) * (n : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt h2
        _ = (ε / 1024) * (n : ℝ) := Real.sqrt_sq (by positivity)
    have h2_le : (2 : ℝ) ≤ (ε / 1024) * (n : ℝ) := by
      have hceil : 2048 / ε ≤ (n : ℝ) := by
        have h1 : Nat.ceil (2048 / ε) ≤ n := le_trans (le_max_right _ _) hn
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have hmul : 2048 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hceil
      linarith
    have hfinal : (B.card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by nlinarith
    exact hfinal
  · -- Part 2: Any two distinct 7-compatible edges in `G'` are `ℓ`-compatible in `G`.
    intro e₁ e₂ hne ⟨c, hc, ⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
    -- Pick a third edge index `k : Fin 7` distinct from `i₁` and `i₂`!
    have hex_k : ∃ k : Fin 7, k ≠ i₁ ∧ k ≠ i₂ := by
      have hsub : (Finset.univ \ ({i₁, i₂} : Finset (Fin 7))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        have h2 : ({i₁, i₂} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
        simp at hcard; omega
      obtain ⟨k, hk⟩ := hsub
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ⟨k, hk.2.1, hk.2.2⟩
    obtain ⟨k, hki₁, hki₂⟩ := hex_k
    let u := c k
    let v := c (finNext k)
    have hgood : IsGoodEdgeForLen G ℓ u v := hc.2.2 k
    let F : Finset (Fin n) :=
      (Finset.univ.filter (fun j : Fin 7 => j ≠ k ∧ j ≠ finNext k)).image c
    have hFc : F.card ≤ 5 := by
      have h1 : F.card ≤ (Finset.univ.filter (fun j : Fin 7 => j ≠ k ∧ j ≠ finNext k)).card :=
        Finset.card_image_le
      have h2 : (Finset.univ.filter (fun j : Fin 7 => j ≠ k ∧ j ≠ finNext k)).card = 5 := by
        have hfk : finNext k ≠ k := finNext_ne_self (by omega) k
        have heq : Finset.univ.filter (fun j : Fin 7 => j ≠ k ∧ j ≠ finNext k) =
            Finset.univ \ {k, finNext k} := by
          ext j; simp
        rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_pair hfk.symm]; simp
      omega
    have huF : u ∉ F := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨j, hj, hcj⟩
      have hjk : j = k := hc.2.1 hcj
      exact (Finset.mem_filter.mp hj).2.1 hjk
    have hvF : v ∉ F := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨j, hj, hcj⟩
      have hjk : j = finNext k := hc.2.1 hcj
      exact (Finset.mem_filter.mp hj).2.2 hjk
    obtain ⟨p₂, hp₂, hp₂F⟩ := hgood.2 F hFc huF hvF
    -- Build the 6-edge path `p₁` from `v = c (finNext k)` around the rest of `c` to `u = c k`
    let step7 : ℕ → Fin 7 := fun t => ⟨(k.val + 1 + t) % 7, Nat.mod_lt _ (by omega)⟩
    let p₁ : Fin 7 → Fin n := fun t => c (step7 t.val)
    have hstep_inj : Function.Injective (fun t : Fin 7 => step7 t.val) := by
      intro t₁ t₂ heq
      have hv := congrArg Fin.val heq
      dsimp only [step7] at hv
      have : (k.val + 1 + t₁.val) % 7 = (k.val + 1 + t₂.val) % 7 := hv
      omega
    have hp₁ : IsSimplePath G 6 v u p₁ := by
      refine ⟨hc.2.1.comp hstep_inj, ?_, ?_, ?_⟩
      · simp [p₁, step7, v, finNext]
      · dsimp only [p₁, step7, u]; congr 1; ext
        show (k.val + 1 + 6) % 7 = k.val
        rw [show k.val + 1 + 6 = k.val + 7 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      · intro i
        have hnxt : finNext (step7 i.castSucc.val) = step7 i.succ.val := by
          ext; simp only [finNext, step7, Fin.val_castSucc, Fin.val_succ, Nat.mod_add_mod,
            Nat.add_assoc]
        dsimp only [p₁]
        rw [← hnxt]
        exact hG'_le (hc.2.2 _)
    have huv : v ≠ u := (hG'_le hgood).ne.symm
    have hdisj : ∀ (i : Fin 7) (j : Fin (ℓ - 6 + 1)),
        i ≠ 0 → i ≠ Fin.last 6 → j ≠ 0 → j ≠ Fin.last (ℓ - 6) → p₁ i ≠ p₂ j := by
      intro i j hi0 hi6 _ _ heq
      have hmem : p₁ i ∈ F := by
        refine Finset.mem_image.mpr ⟨step7 i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · intro h
          have hv := congrArg Fin.val h; dsimp only [step7] at hv
          have hi_ne : i.val ≠ 6 := fun h6 => hi6 (Fin.ext h6)
          omega
        · intro h
          have hv := congrArg Fin.val h; dsimp only [step7, finNext] at hv
          have hi_ne : i.val ≠ 0 := fun h0 => hi0 (Fin.ext h0)
          omega
      exact hp₂F j (heq ▸ hmem)
    obtain ⟨c', hc', h1, _⟩ := isSimpleCycle_of_two_paths (L₁ := 6) (L₂ := ℓ - 6) (ℓ := ℓ)
      (by omega) (by omega) (by omega) (by omega) huv hp₁ hp₂ hdisj
    have hfind : ∀ m : Fin 7, m ≠ k → ∃ t : Fin 6,
        s(p₁ t.castSucc, p₁ t.succ) = cycleEdge c m := by
      intro m hmk
      let tv : ℕ := (m.val + 7 - (k.val + 1) % 7) % 7
      have htv_lt6 : tv < 6 := by
        dsimp only [tv]; omega
      refine ⟨⟨tv, htv_lt6⟩, ?_⟩
      have hst : step7 tv = m := by
        ext; dsimp only [step7, tv]; omega
      have hnxt : step7 (tv + 1) = finNext m := by
        ext; simp only [step7, finNext, tv]; omega
      simp only [p₁, cycleEdge, Fin.val_castSucc, Fin.val_succ, hst, hnxt]
    obtain ⟨t₁, ht₁⟩ := hfind i₁ hki₁.symm
    obtain ⟨t₂, ht₂⟩ := hfind i₂ hki₂.symm
    obtain ⟨j₁, hj₁⟩ := h1 t₁
    obtain ⟨j₂, hj₂⟩ := h1 t₂
    exact ⟨c', hc', ⟨j₁, hj₁.trans (ht₁.trans hi₁)⟩, ⟨j₂, hj₂.trans (ht₂.trans hi₂)⟩⟩

/-- Combined bad-edge deletion for ALL odd `ℓ ≥ 7` (trivial `G' = G` when `ℓ = 7`). -/
theorem bad_edge_deletion_all_odd {ε : ℝ} (hε : 0 < ε) :
    ∃ (c₀ : ℝ) (n₀ : ℕ), 0 < c₀ ∧
      ∀ (n ℓ : ℕ) (G : SimpleGraph (Fin n)),
        n₀ ≤ n → 7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ c₀ * (n : ℝ) →
        ∃ G' : SimpleGraph (Fin n), G' ≤ G ∧
          ((G.edgeFinset \ G'.edgeFinset).card : ℝ) ≤ ε * (n : ℝ) ^ 2 ∧
          ∀ e₁ e₂ : Sym2 (Fin n), e₁ ≠ e₂ → Compatible G' 7 e₁ e₂ → Compatible G ℓ e₁ e₂ := by
  obtain ⟨c₀, n₀, hc₀, hodd⟩ := bad_edge_deletion_odd hε
  refine ⟨c₀, n₀, hc₀, ?_⟩
  intro n ℓ G hn hℓ7 hℓodd hℓc₀
  by_cases h7 : ℓ = 7
  · subst h7
    exact ⟨G, le_rfl, by simp; positivity, fun _ _ _ h => h⟩
  · have h9 : 9 ≤ ℓ := by rcases hℓodd with ⟨t, ht⟩; omega
    exact hodd n ℓ G hn h9 hℓodd hℓc₀

end BadEdgeDeletion

end RainbowSevenCycle

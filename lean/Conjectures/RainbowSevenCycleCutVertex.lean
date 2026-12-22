import Conjectures.RainbowSevenCycleDefs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cut-vertex block confinement, exact capacity formulas, and extremal characterization (`EXACT.md` §1)

Proves:
1. `cycle_confined_to_block`: In any graph with a cut vertex `v` separating `A` and `B`,
   every simple `ℓ`-cycle (`ℓ ≥ 3`) lies entirely inside `A ∪ {v}` or entirely inside `B ∪ {v}`.
2. `cut_vertex_minRainbowColors_le`: Coloring the two blocks with a shared palette of size
   `max eA eB` yields a valid rainbow `ℓ`-cycle coloring, so `χ_ℓ(G) ≤ max eA eB`.
3. `twoCliqueBlockGraph`: Two cliques of orders `p + 1, q + 1` sharing a single vertex `v`,
   and the exact family of extremal graphs obtained by deleting `C - E` edges from the larger block.
4. Exact capacity identities for even (`n = 2m`) and odd (`n = 2m + 1`) orders, and the
   one-extra-edge (`j = 1`) closed forms `choose (m + 2) 2 - 1` and `choose (m + 2) 2`.
5. `cut_vertex_lower_bound_and_extremal`: Conditional on the cut-vertex structure of `EXACT.md` §1,
   proves `k_ℓ(G) ≥ E - choose (q + 1) 2` and characterizes equality (`e(G) = E`, `q' = q`,
   full smaller clique, surplus edges deleted from the larger clique).
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

section BlockConfinement

variable {V : Type*}

/-- Stepping `k` times around `Fin ℓ` via `finNext`. -/
def finStep {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) (k : ℕ) : Fin ℓ :=
  ⟨(i.val + k) % ℓ, Nat.mod_lt _ hℓ⟩

lemma finStep_zero {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) : finStep hℓ i 0 = i := by
  ext; simp [finStep, Nat.mod_eq_of_lt i.isLt]

lemma finStep_succ {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) (k : ℕ) :
    finStep hℓ i (k + 1) = finNext (finStep hℓ i k) := by
  ext
  simp [finStep, finNext, Nat.add_assoc, Nat.mod_add_mod]

/-- Along any arc of `c : Fin ℓ → V` from `i` of length `d` whose vertices avoid `v`,
if the start is in `A` then the end is in `A`. -/
private lemma arc_stays_in_A {G : SimpleGraph V} {A B : Set V} {v : V}
    (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (hcov : ∀ x, x ∈ A ∨ x ∈ B ∨ x = v)
    {ℓ : ℕ} {c : Fin ℓ → V} (hc : IsSimpleCycle G ℓ c)
    (i : Fin ℓ) (hiA : c i ∈ A) :
    ∀ d : ℕ, (∀ t ≤ d, c (finStep (by have := hc.1; omega : 0 < ℓ) i t) ≠ v) →
      c (finStep (by have := hc.1; omega : 0 < ℓ) i d) ∈ A := by
  have hℓ : 0 < ℓ := by have := hc.1; omega
  intro d
  induction d with
  | zero =>
      intro _
      simpa [finStep_zero] using hiA
  | succ d ih =>
      intro hnov
      have hdA : c (finStep hℓ i d) ∈ A :=
        ih (fun t ht => hnov t (Nat.le_succ_of_le ht))
      have hadj : G.Adj (c (finStep hℓ i d)) (c (finStep hℓ i (d + 1))) := by
        rw [finStep_succ]
        exact hc.2.2 _
      have hnev : c (finStep hℓ i (d + 1)) ≠ v := hnov (d + 1) le_rfl
      rcases hcov (c (finStep hℓ i (d + 1))) with hA | hB | hEq
      · exact hA
      · exact absurd hadj (hno _ hdA _ hB)
      · exact absurd hEq hnev

/-- In a graph where `v` separates `A` and `B` (disjoint sets covering `V \ {v}` with no `A-B`
edges), every simple `ℓ`-cycle lies completely inside `A ∪ {v}` or completely inside `B ∪ {v}`. -/
theorem cycle_confined_to_block {G : SimpleGraph V} {A B : Set V} {v : V}
    (hAB : Disjoint A B)
    (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (hcov : ∀ x, x ∈ A ∨ x ∈ B ∨ x = v)
    {ℓ : ℕ} {c : Fin ℓ → V} (hc : IsSimpleCycle G ℓ c) :
    (∀ i : Fin ℓ, c i ∈ A ∨ c i = v) ∨ (∀ i : Fin ℓ, c i ∈ B ∨ c i = v) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨j, hjA, hjv⟩, ⟨i, hiB, hiv⟩⟩
  have hiA : c i ∈ A := by
    rcases hcov (c i) with h1 | h2 | h3
    · exact h1
    · exact absurd h2 hiB
    · exact absurd h3 hiv
  have hjB : c j ∈ B := by
    rcases hcov (c j) with h1 | h2 | h3
    · exact absurd h1 hjA
    · exact h2
    · exact absurd h3 hjv
  have hℓ : 0 < ℓ := by have := hc.1; omega
  let d₁ : ℕ := (j.val + ℓ - i.val) % ℓ
  have hd₁_pos : 0 < d₁ := by
    have hij : i ≠ j := fun heq => Set.disjoint_left.mp hAB hiA (heq ▸ hjB)
    have hne : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
    dsimp only [d₁]
    by_cases hlt : i.val < j.val
    · have : j.val + ℓ - i.val = ℓ + (j.val - i.val) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    · have : j.val + ℓ - i.val < ℓ := by omega
      rw [Nat.mod_eq_of_lt this]; omega
  have hd₁_lt : d₁ < ℓ := Nat.mod_lt _ hℓ
  have hstep1 : finStep hℓ i d₁ = j := by
    ext
    dsimp only [finStep, d₁]
    by_cases hlt : i.val < j.val
    · have : (j.val + ℓ - i.val) % ℓ = j.val - i.val := by
        have h1 : j.val + ℓ - i.val = ℓ + (j.val - i.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [this, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    · have hge : j.val ≤ i.val := by omega
      have hne : j.val ≠ i.val := fun heq => Set.disjoint_left.mp hAB hiA ((Fin.ext heq).symm ▸ hjB)
      have : (j.val + ℓ - i.val) % ℓ = j.val + ℓ - i.val := Nat.mod_eq_of_lt (by omega)
      rw [this, show i.val + (j.val + ℓ - i.val) = j.val + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hv1 : ∃ t₁ ≤ d₁, c (finStep hℓ i t₁) = v := by
    by_contra hno1
    push Not at hno1
    have hA : c (finStep hℓ i d₁) ∈ A := arc_stays_in_A hno hcov hc i hiA d₁ hno1
    rw [hstep1] at hA
    exact Set.disjoint_left.mp hAB hA hjB
  let d₂ : ℕ := ℓ - d₁
  have hstep2 : finStep hℓ j d₂ = i := by
    ext
    dsimp only [finStep, d₂]
    have hval : (finStep hℓ i d₁).val = j.val := congrArg Fin.val hstep1
    have : (j.val + (ℓ - d₁)) % ℓ = (i.val + ℓ) % ℓ := by
      rw [← hval]
      dsimp only [finStep]
      rw [Nat.mod_add_mod, show i.val + d₁ + (ℓ - d₁) = i.val + ℓ by omega]
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hno' : ∀ x ∈ B, ∀ y ∈ A, ¬ G.Adj x y := fun x hx y hy hadj => hno y hy x hx hadj.symm
  have hcov' : ∀ x, x ∈ B ∨ x ∈ A ∨ x = v := fun x => by
    rcases hcov x with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3)
  have hv2 : ∃ t₂ ≤ d₂, c (finStep hℓ j t₂) = v := by
    by_contra hno2
    push Not at hno2
    have hB : c (finStep hℓ j d₂) ∈ B := arc_stays_in_A hno' hcov' hc j hjB d₂ hno2
    rw [hstep2] at hB
    exact Set.disjoint_left.mp hAB hiA hB
  obtain ⟨t₁, ht₁_le, hct₁⟩ := hv1
  obtain ⟨t₂, ht₂_le, hct₂⟩ := hv2
  have ht₁_pos : 0 < t₁ := by
    by_contra h0
    have : t₁ = 0 := by omega
    subst this; rw [finStep_zero] at hct₁; exact hiv hct₁
  have ht₁_lt : t₁ < d₁ := by
    by_contra hge
    have : t₁ = d₁ := by omega
    subst this; rw [hstep1] at hct₁; exact hjv hct₁
  have ht₂_pos : 0 < t₂ := by
    by_contra h0
    have : t₂ = 0 := by omega
    subst this; rw [finStep_zero] at hct₂; exact hjv hct₂
  have ht₂_lt : t₂ < d₂ := by
    by_contra hge
    have : t₂ = d₂ := by omega
    subst this; rw [hstep2] at hct₂; exact hiv hct₂
  have heq_idx : finStep hℓ i t₁ = finStep hℓ j t₂ := hc.2.1 (hct₁.trans hct₂.symm)
  have hcombine : finStep hℓ j t₂ = finStep hℓ i (d₁ + t₂) := by
    ext
    rw [← hstep1]
    simp only [finStep, Nat.mod_add_mod, Nat.add_assoc]
  rw [hcombine] at heq_idx
  have hmod : (i.val + t₁) % ℓ = (i.val + (d₁ + t₂)) % ℓ := congrArg Fin.val heq_idx
  have hdiff_lt : d₁ + t₂ - t₁ < ℓ := by omega
  have hdiff_pos : 0 < d₁ + t₂ - t₁ := by omega
  have hcong : ((i.val + t₁) + (d₁ + t₂ - t₁)) % ℓ = (i.val + t₁) % ℓ := by
    rw [show i.val + t₁ + (d₁ + t₂ - t₁) = i.val + (d₁ + t₂) by omega, hmod]
  have hzero : (d₁ + t₂ - t₁) % ℓ = 0 := by
    have h1 : ((i.val + t₁) % ℓ + (d₁ + t₂ - t₁) % ℓ) % ℓ = (i.val + t₁) % ℓ := by
      rwa [← Nat.add_mod]
    have ha : (i.val + t₁) % ℓ < ℓ := Nat.mod_lt _ hℓ
    have hb : (d₁ + t₂ - t₁) % ℓ < ℓ := Nat.mod_lt _ hℓ
    by_cases hsum : (i.val + t₁) % ℓ + (d₁ + t₂ - t₁) % ℓ < ℓ
    · rw [Nat.mod_eq_of_lt hsum] at h1; omega
    · have : ((i.val + t₁) % ℓ + (d₁ + t₂ - t₁) % ℓ) % ℓ =
          (i.val + t₁) % ℓ + (d₁ + t₂ - t₁) % ℓ - ℓ := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this] at h1; omega
  rw [Nat.mod_eq_of_lt hdiff_lt] at hzero
  omega

/-- Edges of `G` with both endpoints inside a vertex set `S : Finset V`. -/
noncomputable def blockEdges [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)

lemma blockEdges_disjoint [Fintype V] {G : SimpleGraph V} {A B : Finset V} {v : V}
    (hAB : Disjoint A B) :
    Disjoint (blockEdges G (insert v A)) (blockEdges G (insert v B)) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [blockEdges, Finset.mem_filter] at h1 h2
  induction e using Sym2.ind with
  | _ x y =>
      have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp h1.1
      have hxA := h1.2 x (Sym2.mem_mk_left x y)
      have hyA := h1.2 y (Sym2.mem_mk_right x y)
      have hxB := h2.2 x (Sym2.mem_mk_left x y)
      have hyB := h2.2 y (Sym2.mem_mk_right x y)
      have hxv : x = v := by
        rw [Finset.mem_insert] at hxA hxB
        rcases hxA with rfl | hxA
        · rfl
        · rcases hxB with rfl | hxB
          · rfl
          · exact absurd hxB (Finset.disjoint_left.mp hAB hxA)
      have hyv : y = v := by
        rw [Finset.mem_insert] at hyA hyB
        rcases hyA with rfl | hyA
        · rfl
        · rcases hyB with rfl | hyB
          · rfl
          · exact absurd hyB (Finset.disjoint_left.mp hAB hyA)
      exact hadj.ne (hxv.trans hyv.symm)

lemma blockEdges_union [Fintype V] {G : SimpleGraph V} {A B : Finset V} {v : V}
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B ∨ x = v)
    (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    blockEdges G (insert v A) ∪ blockEdges G (insert v B) = G.edgeFinset := by
  ext e
  simp only [Finset.mem_union, blockEdges, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro he
    induction e using Sym2.ind with
    | _ x y =>
        have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
        rcases hcov x with hxA | hxB | rfl <;> rcases hcov y with hyA | hyB | rfl
        · exact Or.inl ⟨he, fun u hu => by
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact Finset.mem_insert_of_mem hxA
            · exact Finset.mem_insert_of_mem hyA⟩
        · exact absurd hadj (hno x hxA y hyB)
        · exact Or.inl ⟨he, fun u hu => by
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact Finset.mem_insert_of_mem hxA
            · exact Finset.mem_insert_self _ _⟩
        · exact absurd hadj.symm (hno y hyA x hxB)
        · exact Or.inr ⟨he, fun u hu => by
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact Finset.mem_insert_of_mem hxB
            · exact Finset.mem_insert_of_mem hyB⟩
        · exact Or.inr ⟨he, fun u hu => by
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact Finset.mem_insert_of_mem hxB
            · exact Finset.mem_insert_self _ _⟩
        · exact Or.inl ⟨he, fun u hu => by
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hyA⟩
        · exact Or.inr ⟨he, fun u hu => by
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hyB⟩
        · exact absurd rfl hadj.ne

lemma blockEdges_card_le_choose [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (blockEdges G S).card ≤ S.card.choose 2 := by
  -- Every edge in `blockEdges G S` corresponds to a 2-element subset of `S`.
  let toPair : Sym2 V → Finset V := fun e => S.filter (fun u => u ∈ e)
  have hsub : (blockEdges G S).image toPair ⊆ S.powersetCard 2 := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨e, he, rfl⟩
    rw [blockEdges, Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ x y =>
        have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he.1
        have hxS : x ∈ S := he.2 x (Sym2.mem_mk_left x y)
        have hyS : y ∈ S := he.2 y (Sym2.mem_mk_right x y)
        have heq : toPair s(x, y) = {x, y} := by
          ext u
          simp only [toPair, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨hxS, Or.inl rfl⟩; exact ⟨hyS, Or.inr rfl⟩⟩
        rw [heq, Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair hadj.ne⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
  have hinj : Set.InjOn toPair (blockEdges G S : Set (Sym2 V)) := by
    intro e₁ h1 e₂ h2 heq
    rw [Finset.mem_coe, blockEdges, Finset.mem_filter] at h1 h2
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
          have hx₁ : x₁ ∈ toPair s(x₁, y₁) :=
            Finset.mem_filter.mpr ⟨h1.2 x₁ (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩
          have hy₁ : y₁ ∈ toPair s(x₁, y₁) :=
            Finset.mem_filter.mpr ⟨h1.2 y₁ (Sym2.mem_mk_right _ _), Sym2.mem_mk_right _ _⟩
          have hx₂ : x₂ ∈ toPair s(x₂, y₂) :=
            Finset.mem_filter.mpr ⟨h2.2 x₂ (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩
          have hy₂ : y₂ ∈ toPair s(x₂, y₂) :=
            Finset.mem_filter.mpr ⟨h2.2 y₂ (Sym2.mem_mk_right _ _), Sym2.mem_mk_right _ _⟩
          rw [heq] at hx₁ hy₁
          have h12 : (x₁ = x₂ ∨ x₁ = y₂) ∧ (y₁ = x₂ ∨ y₁ = y₂) := by
            have := (Finset.mem_filter.mp hx₁).2
            have := (Finset.mem_filter.mp hy₁).2
            simp only [Sym2.mem_iff] at *
            exact ⟨‹_›, ‹_›⟩
          have hne1 : x₁ ≠ y₁ := (SimpleGraph.mem_edgeFinset.mp h1.1).ne
          have hne2 : x₂ ≠ y₂ := (SimpleGraph.mem_edgeFinset.mp h2.1).ne
          rw [Sym2.eq_iff]
          rcases h12 with ⟨rfl | rfl, rfl | rfl⟩
          · exact absurd rfl hne1
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hne1
  calc
    (blockEdges G S).card = ((blockEdges G S).image toPair).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S.powersetCard 2).card := Finset.card_le_card hsub
    _ = S.card.choose 2 := Finset.card_powersetCard 2 S

/-- If `v` separates `A` and `B` with no cross edges and `G` has at least one edge,
then `G` admits a rainbow `ℓ`-cycle coloring using at most
`max |E(A ∪ {v})| |E(B ∪ {v})|` colors. -/
theorem cut_vertex_minRainbowColors_le [Fintype V] {G : SimpleGraph V}
    {A B : Finset V} {v : V}
    (hAB : Disjoint A B)
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B ∨ x = v)
    (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (hpos : G.edgeFinset.Nonempty)
    (ℓ : ℕ) :
    minRainbowColors G ℓ ≤
      max (blockEdges G (insert v A)).card (blockEdges G (insert v B)).card := by
  let EA := blockEdges G (insert v A)
  let EB := blockEdges G (insert v B)
  let m := max EA.card EB.card
  have hm_pos : 0 < m := by
    have hU := blockEdges_union hcov hno
    have hcard : 0 < (EA ∪ EB).card := by
      rw [hU]; exact Finset.card_pos.mpr hpos
    have hle : (EA ∪ EB).card ≤ EA.card + EB.card := Finset.card_union_le EA EB
    omega
  let eA_equiv : {e // e ∈ EA} ≃ Fin EA.card := Fintype.equivFinOfCardEq (Fintype.card_coe EA)
  let eB_equiv : {e // e ∈ EB} ≃ Fin EB.card := Fintype.equivFinOfCardEq (Fintype.card_coe EB)
  let col : Sym2 V → Fin m := fun e =>
    if hA : e ∈ EA then Fin.castLE (le_max_left _ _) (eA_equiv ⟨e, hA⟩)
    else if hB : e ∈ EB then Fin.castLE (le_max_right _ _) (eB_equiv ⟨e, hB⟩)
    else ⟨0, hm_pos⟩
  apply minRainbowColors_le_of_coloring (col := col)
  intro c hc i j hij
  have hconf := cycle_confined_to_block (A := (A : Set V)) (B := (B : Set V))
    (Finset.disjoint_coe.mpr hAB) (fun x hx y hy => hno x hx y hy)
    (fun x => hcov x) hc
  have hdisj : Disjoint EA EB := blockEdges_disjoint hAB
  rcases hconf with hAall | hBall
  · have hmem : ∀ k : Fin ℓ, cycleEdge c k ∈ EA := by
      intro k
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hc.2.2 k), fun u hu => ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · rcases hAall k with h | rfl
        · exact Finset.mem_insert_of_mem h
        · exact Finset.mem_insert_self _ _
      · rcases hAall (finNext k) with h | rfl
        · exact Finset.mem_insert_of_mem h
        · exact Finset.mem_insert_self _ _
    simp only [col, dite_eq_left (hmem i), dite_eq_left (hmem j)] at hij
    have hval : (eA_equiv ⟨cycleEdge c i, hmem i⟩) = (eA_equiv ⟨cycleEdge c j, hmem j⟩) :=
      Fin.ext (by simpa using congrArg Fin.val hij)
    have hedge : cycleEdge c i = cycleEdge c j :=
      congrArg Subtype.val (eA_equiv.injective hval)
    exact cycleEdge_injective hc hedge
  · have hmemB : ∀ k : Fin ℓ, cycleEdge c k ∈ EB := by
      intro k
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hc.2.2 k), fun u hu => ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · rcases hBall k with h | rfl
        · exact Finset.mem_insert_of_mem h
        · exact Finset.mem_insert_self _ _
      · rcases hBall (finNext k) with h | rfl
        · exact Finset.mem_insert_of_mem h
        · exact Finset.mem_insert_self _ _
    have hnotA : ∀ k : Fin ℓ, cycleEdge c k ∉ EA :=
      fun k h => Finset.disjoint_left.mp hdisj h (hmemB k)
    simp only [col, dite_eq_right (hnotA i), dite_eq_right (hnotA j),
      dite_eq_left (hmemB i), dite_eq_left (hmemB j)] at hij
    have hval : (eB_equiv ⟨cycleEdge c i, hmemB i⟩) = (eB_equiv ⟨cycleEdge c j, hmemB j⟩) :=
      Fin.ext (by simpa using congrArg Fin.val hij)
    have hedge : cycleEdge c i = cycleEdge c j :=
      congrArg Subtype.val (eB_equiv.injective hval)
    exact cycleEdge_injective hc hedge

end BlockConfinement

section ExactCapacity

/-- Exact capacity of two cliques of orders `p + 1` and `q + 1` sharing one vertex. -/
def twoBlockCapacity (p q : ℕ) : ℕ :=
  (p + 1).choose 2 + (q + 1).choose 2

lemma choose_two_eq (k : ℕ) : k.choose 2 = k * (k - 1) / 2 := Nat.choose_two_right k

/-- Capacity table for even `n = 2m`: `p = m + t, q = m - 1 - t` (`t < m`). -/
theorem exact_capacity_even (m t : ℕ) (ht : t < m) :
    twoBlockCapacity (m + t) (m - 1 - t) = m * m + t * (t + 1) := by
  unfold twoBlockCapacity
  rw [Nat.choose_two_right, Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  have h1 : (m + t + 1) * (m + t) = 2 * ((m + t + 1) * (m + t) / 2) := by
    rcases Nat.even_mul_pred_self (m + t + 1) with ⟨r, hr⟩; simp only [Nat.add_sub_cancel] at hr; omega
  have h2 : (m - 1 - t + 1) * (m - 1 - t) = 2 * ((m - 1 - t + 1) * (m - 1 - t) / 2) := by
    rcases Nat.even_mul_pred_self (m - 1 - t + 1) with ⟨r, hr⟩; simp only [Nat.add_sub_cancel] at hr; omega
  have hsub : m - 1 - t + 1 = m - t := by omega
  have hident : (m + t + 1) * (m + t) + (m - t) * (m - 1 - t) =
      2 * (m * m + t * (t + 1)) := by
    have h1' : t ≤ m := by omega
    have h2' : 1 ≤ m := by omega
    have h3' : t ≤ m - 1 := by omega
    zify [h1', h2', h3']
    ring
  rw [hsub] at h2
  have hsub2 : (m - 1 - t + 1) * (m - 1 - t) / 2 = (m - t) * (m - 1 - t) / 2 := by rw [hsub]
  omega

/-- Capacity table for odd `n = 2m + 1`: `p = m + t, q = m - t` (`t ≤ m`). -/
theorem exact_capacity_odd (m t : ℕ) (ht : t ≤ m) :
    twoBlockCapacity (m + t) (m - t) = m * (m + 1) + t * t := by
  unfold twoBlockCapacity
  rw [Nat.choose_two_right, Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  have h1 : (m + t + 1) * (m + t) = 2 * ((m + t + 1) * (m + t) / 2) := by
    rcases Nat.even_mul_pred_self (m + t + 1) with ⟨r, hr⟩; simp only [Nat.add_sub_cancel] at hr; omega
  have h2 : (m - t + 1) * (m - t) = 2 * ((m - t + 1) * (m - t) / 2) := by
    rcases Nat.even_mul_pred_self (m - t + 1) with ⟨r, hr⟩; simp only [Nat.add_sub_cancel] at hr; omega
  have hident : (m + t + 1) * (m + t) + (m - t + 1) * (m - t) =
      2 * (m * (m + 1) + t * t) := by
    zify [ht]
    ring
  omega

/-- One extra edge (`j = 1`) formula for even `n = 2m` (`m ≥ 2`): `E - choose (q + 1) 2 = choose (m + 2) 2 - 1`. -/
theorem exact_one_extra_edge_even (m : ℕ) (hm : 2 ≤ m) :
    ((2 * m) ^ 2 / 4 + 1) - (m - 1).choose 2 = (m + 2).choose 2 - 1 := by
  have hdiv : (2 * m) ^ 2 / 4 = m * m := by
    have : (2 * m) ^ 2 = 4 * (m * m) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv]
  have hcap := exact_capacity_even m 1 (by omega)
  unfold twoBlockCapacity at hcap
  have hq : m - 1 - 1 + 1 = m - 1 := by omega
  have hp : m + 1 + 1 = m + 2 := by omega
  rw [hq, hp] at hcap
  omega

/-- One extra edge (`j = 1`) formula for odd `n = 2m + 1` (`m ≥ 1`): `E - choose (q + 1) 2 = choose (m + 2) 2`. -/
theorem exact_one_extra_edge_odd (m : ℕ) (hm : 1 ≤ m) :
    ((2 * m + 1) ^ 2 / 4 + 1) - m.choose 2 = (m + 2).choose 2 := by
  have hdiv : (2 * m + 1) ^ 2 / 4 = m * (m + 1) := by
    have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    rw [this]; omega
  rw [hdiv]
  have hcap := exact_capacity_odd m 1 (by omega)
  unfold twoBlockCapacity at hcap
  have hq : m - 1 + 1 = m := by omega
  have hp : m + 1 + 1 = m + 2 := by omega
  rw [hq, hp] at hcap
  omega

/-- Characterization of the extremal graphs in `EXACT.md`:
two cliques of orders `p + 1, q + 1` meeting at a single vertex `v`, with `C - E` edges
deleted from the larger clique (`A ∪ {v}` of order `p + 1`) and no other edges present. -/
def IsExtremalTwoBlockGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (p q E : ℕ) : Prop :=
  G.edgeFinset.card = E ∧
  ∃ (v : V) (A B : Finset V),
    Disjoint A B ∧ v ∉ A ∧ v ∉ B ∧
    (∀ x : V, x ∈ A ∨ x ∈ B ∨ x = v) ∧
    A.card = p ∧ B.card = q ∧
    (∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) ∧
    (∀ x ∈ insert v B, ∀ y ∈ insert v B, x ≠ y → G.Adj x y)

/-- Monotonicity of `twoBlockCapacity p (n - 1 - p)` for `2p ≥ n - 1`:
increasing `p` (while keeping `p + q = n - 1` and `p ≥ q`) strictly increases the capacity. -/
lemma twoBlockCapacity_strictMono {n p₁ p₂ q₁ q₂ : ℕ}
    (hpq1 : p₁ + q₁ = n - 1) (hpq2 : p₂ + q₂ = n - 1)
    (hge1 : q₁ ≤ p₁) (hlt : p₁ < p₂) :
    twoBlockCapacity p₁ q₁ < twoBlockCapacity p₂ q₂ := by
  unfold twoBlockCapacity
  rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  have hev1 : Even ((p₁ + 1) * p₁) := by simpa using Nat.even_mul_pred_self (p₁ + 1)
  have hev2 : Even ((q₁ + 1) * q₁) := by simpa using Nat.even_mul_pred_self (q₁ + 1)
  have hev3 : Even ((p₂ + 1) * p₂) := by simpa using Nat.even_mul_pred_self (p₂ + 1)
  have hev4 : Even ((q₂ + 1) * q₂) := by simpa using Nat.even_mul_pred_self (q₂ + 1)
  rcases hev1 with ⟨a₁, ha₁⟩; rcases hev2 with ⟨b₁, hb₁⟩
  rcases hev3 with ⟨a₂, ha₂⟩; rcases hev4 with ⟨b₂, hb₂⟩
  have hdiff : (p₁ + 1) * p₁ + (q₁ + 1) * q₁ < (p₂ + 1) * p₂ + (q₂ + 1) * q₂ := by
    zify [show q₂ ≤ p₂ by omega]
    have hqeq : (q₁ : ℤ) - q₂ = p₂ - p₁ := by omega
    have hident : ((p₂ : ℤ) + 1) * p₂ + (q₂ + 1) * q₂ - ((p₁ + 1) * p₁ + (q₁ + 1) * q₁) =
        ((p₂ : ℤ) - p₁) * (p₂ + p₁ - q₂ - q₁) := by nlinarith
    nlinarith
  omega

/-- Reduction of `EXACT.md` §1: if a graph `G` on `n` vertices with `e(G) ≥ E` has a cut vertex `v`
splitting `V \ {v}` into `A, B` (`|A| ≥ |B|`) with no cross edges and each block forming an
`ℓ`-compatible family, and `(p, q)` is the minimal balanced split with capacity `≥ E`, then:
1. `k_ℓ(G) ≥ E - choose (q + 1) 2`.
2. Equality `k_ℓ(G) = E - choose (q + 1) 2` holds if and only if `IsExtremalTwoBlockGraph G p q E`
   (assuming `E > choose (q + 1) 2` and the larger block has `≥` edges than the smaller). -/
theorem cut_vertex_lower_bound_and_extremal {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n E p q ℓ : ℕ}
    (hn : Fintype.card V = n)
    (hE : E ≤ G.edgeFinset.card)
    (hpq : p + q = n - 1) (_hqp : q ≤ p)
    (hcap_min : ∀ p' q' : ℕ, p' + q' = n - 1 → q' ≤ p' → E ≤ twoBlockCapacity p' q' → p ≤ p')
    {v : V} {A B : Finset V}
    (hAB : Disjoint A B) (hvA : v ∉ A) (hvB : v ∉ B)
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B ∨ x = v)
    (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (hcard_ge : B.card ≤ A.card)
    (hFA_compat : IsCompatibleFamily G ℓ (blockEdges G (insert v A))) :
    E - (q + 1).choose 2 ≤ maxCompatible G ℓ ∧
    (maxCompatible G ℓ = E - (q + 1).choose 2 →
      (q + 1).choose 2 ≤ E →
      IsExtremalTwoBlockGraph G p q E) := by
  have hsum_card : A.card + B.card = n - 1 := by
    have huniv : insert v (A ∪ B) = Finset.univ := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hcov x with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
      · exact Or.inl h3
    have hvAB : v ∉ A ∪ B := by simp [hvA, hvB]
    have htot := congrArg Finset.card huniv
    rw [Finset.card_insert_of_notMem hvAB, Finset.card_union_of_disjoint hAB,
      Finset.card_univ, hn] at htot
    omega
  have hEA_le : (blockEdges G (insert v A)).card ≤ (A.card + 1).choose 2 := by
    simpa [Finset.card_insert_of_notMem hvA] using blockEdges_card_le_choose G (insert v A)
  have hEB_le : (blockEdges G (insert v B)).card ≤ (B.card + 1).choose 2 := by
    simpa [Finset.card_insert_of_notMem hvB] using blockEdges_card_le_choose G (insert v B)
  have hedge_split :
      (blockEdges G (insert v A)).card + (blockEdges G (insert v B)).card = G.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint (blockEdges_disjoint hAB), blockEdges_union hcov hno]
  have hcap_AB : E ≤ twoBlockCapacity A.card B.card := by
    unfold twoBlockCapacity; omega
  have hp_le_A : p ≤ A.card := hcap_min A.card B.card hsum_card hcard_ge hcap_AB
  have hB_le_q : B.card ≤ q := by omega
  have hchoose_mono : (B.card + 1).choose 2 ≤ (q + 1).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  have hFk : (blockEdges G (insert v A)).card ≤ maxCompatible G ℓ :=
    card_le_maxCompatible hFA_compat
  have hlb : E - (q + 1).choose 2 ≤ maxCompatible G ℓ := by omega
  refine ⟨hlb, ?_⟩
  intro heq hqE
  have hG_eq : G.edgeFinset.card = E := by omega
  have hEB_eq : (blockEdges G (insert v B)).card = (q + 1).choose 2 := by omega
  have hB_eq_q : B.card = q := by
    by_contra hne
    have hlt : B.card < q := by omega
    have hlt_ch : (B.card + 1).choose 2 < (q + 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.choose_two_right]
      simp only [Nat.add_sub_cancel]
      have hev1 : Even ((B.card + 1) * B.card) := by simpa using Nat.even_mul_pred_self (B.card + 1)
      have hev2 : Even ((q + 1) * q) := by simpa using Nat.even_mul_pred_self (q + 1)
      rcases hev1 with ⟨r1, hr1⟩; rcases hev2 with ⟨r2, hr2⟩
      have : (B.card + 1) * B.card < (q + 1) * q := by nlinarith
      omega
    omega
  have hA_eq_p : A.card = p := by omega
  refine ⟨hG_eq, v, A, B, hAB, hvA, hvB, hcov, hA_eq_p, hB_eq_q, hno, ?_⟩
  intro x hx y hy hxy
  by_contra hnotadj
  -- Adding `s(x, y)` to `blockEdges G (insert v B)` contradicts `card ≤ choose (q + 1) 2`!
  have hnotmem : s(x, y) ∉ blockEdges G (insert v B) := fun hm =>
    hnotadj (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hm).1)
  let toPair : Sym2 V → Finset V := fun e => (insert v B).filter (fun u => u ∈ e)
  have hsub : (insert s(x, y) (blockEdges G (insert v B))).image toPair ⊆ (insert v B).powersetCard 2 := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨e, he, rfl⟩
    rcases Finset.mem_insert.mp he with rfl | heG
    · have heq : toPair s(x, y) = {x, y} := by
        ext u; simp only [toPair, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨Finset.mem_insert.mp hx, Or.inl rfl⟩; exact ⟨Finset.mem_insert.mp hy, Or.inr rfl⟩⟩
      rw [heq, Finset.mem_powersetCard]
      refine ⟨fun u hu => ?_, Finset.card_pair hxy⟩
      rcases Finset.mem_insert.mp hu with rfl | hu; exact hx; rw [Finset.mem_singleton.mp hu]; exact hy
    · rw [blockEdges, Finset.mem_filter] at heG
      induction e using Sym2.ind with
      | _ a b =>
          have hne := (SimpleGraph.mem_edgeFinset.mp heG.1).ne
          have haS := heG.2 a (Sym2.mem_mk_left _ _)
          have hbS := heG.2 b (Sym2.mem_mk_right _ _)
          have heq : toPair s(a, b) = {a, b} := by
            ext u; simp only [toPair, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨Finset.mem_insert.mp haS, Or.inl rfl⟩; exact ⟨Finset.mem_insert.mp hbS, Or.inr rfl⟩⟩
          rw [heq, Finset.mem_powersetCard]
          refine ⟨fun u hu => ?_, Finset.card_pair hne⟩
          rcases Finset.mem_insert.mp hu with rfl | hu; exact haS; rw [Finset.mem_singleton.mp hu]; exact hbS
  have hinj : Set.InjOn toPair ((insert s(x, y) (blockEdges G (insert v B)) : Finset (Sym2 V)) : Set (Sym2 V)) := by
    have hprop : ∀ e ∈ insert s(x, y) (blockEdges G (insert v B)),
        (∀ u ∈ e, u ∈ insert v B) ∧ ∀ a b, e = s(a, b) → a ≠ b := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | heG
      · refine ⟨fun u hu => by rcases Sym2.mem_iff.mp hu with rfl | rfl; exact hx; exact hy, fun a b hab => ?_⟩
        rw [Sym2.eq_iff] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
      · rw [blockEdges, Finset.mem_filter] at heG
        refine ⟨heG.2, fun a b hab => ?_⟩
        rw [hab, SimpleGraph.mem_edgeFinset] at heG
        exact heG.1.ne
    intro e₁ h1 e₂ h2 heq
    have hp1 := hprop e₁ h1
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
          have hne1 : a₁ ≠ b₁ := hp1.2 a₁ b₁ rfl
          have ha1 : a₁ ∈ toPair s(a₂, b₂) := heq ▸ Finset.mem_filter.mpr
            ⟨hp1.1 a₁ (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩
          have hb1 : b₁ ∈ toPair s(a₂, b₂) := heq ▸ Finset.mem_filter.mpr
            ⟨hp1.1 b₁ (Sym2.mem_mk_right _ _), Sym2.mem_mk_right _ _⟩
          have h1' := Sym2.mem_iff.mp (Finset.mem_filter.mp ha1).2
          have h2' := Sym2.mem_iff.mp (Finset.mem_filter.mp hb1).2
          rw [Sym2.eq_iff]
          rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
          · exact absurd rfl hne1
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hne1
  have hle' : (insert s(x, y) (blockEdges G (insert v B))).card ≤ (insert v B).card.choose 2 := by
    calc
      (insert s(x, y) (blockEdges G (insert v B))).card
          = ((insert s(x, y) (blockEdges G (insert v B))).image toPair).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((insert v B).powersetCard 2).card := Finset.card_le_card hsub
      _ = (insert v B).card.choose 2 := Finset.card_powersetCard 2 _
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_insert_of_notMem hvB, hB_eq_q] at hle'
  omega

end ExactCapacity

end RainbowSevenCycle

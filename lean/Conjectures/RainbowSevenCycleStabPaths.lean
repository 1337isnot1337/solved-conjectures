import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleBipartite
import Conjectures.RainbowSevenCycleStabCorePaths
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Retained families and §§4–5 compatibility / mate-exclusion lemmas (`PROOF.md` §§4–5, `EXACT.md` §2.4)

Formalizes `strongBothSet`, `retainedSide`, `retainedCross`, and all six compatibility and
mate-exclusion theorems used in the Kőnig matching and charging contradiction.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

section RetainedFamilies

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices of `R = (A ∪ B)ᶜ` strong towards BOTH cores `A` and `B` (`L` in `PROOF.md` §3). -/
noncomputable def strongBothSet (G : SimpleGraph V) (A B : Finset V) (S_min : ℕ) : Finset V :=
  (A ∪ B)ᶜ.filter (fun x => S_min ≤ (A.filter (G.Adj x)).card ∧ S_min ≤ (B.filter (G.Adj x)).card)

lemma strongBothSet_comm (G : SimpleGraph V) (A B : Finset V) (S_min : ℕ) :
    strongBothSet G A B S_min = strongBothSet G B A S_min := by
  ext x; simp [strongBothSet, Finset.union_comm, and_comm]

/-- Retained edge family on side `A` (`F_A` in `PROOF.md` §4):
all internal edges of `A`, plus edges `x - a` (`x ∈ R, a ∈ A`) where `x` is strong towards `A`,
requiring `a` to have at least `10` neighbors in `L` whenever `x ∈ L`. -/
noncomputable def retainedSide (G : SimpleGraph V) (A B : Finset V) (S_min : ℕ) : Finset (Sym2 V) :=
  inducedEdgeFinset G A ∪
  (crossEdgeFinset G (A ∪ B)ᶜ A).filter (fun e =>
    ∃ x ∈ (A ∪ B)ᶜ, ∃ a ∈ A, e = s(x, a) ∧
      S_min ≤ (A.filter (G.Adj x)).card ∧
      (x ∈ strongBothSet G A B S_min → 10 ≤ ((strongBothSet G A B S_min).filter (G.Adj a)).card))

/-- Retained crossing edge family (`T` in `PROOF.md` §4):
edges `u - v` (`u ∈ A, v ∈ B`) where `u` has `≥ 10` neighbors in `B` and `v` has `≥ 10` in `A`. -/
noncomputable def retainedCross (G : SimpleGraph V) (A B : Finset V) : Finset (Sym2 V) :=
  (crossEdgeFinset G A B).filter (fun e =>
    ∃ u ∈ A, ∃ v ∈ B, e = s(u, v) ∧
      10 ≤ (B.filter (G.Adj u)).card ∧ 10 ≤ (A.filter (G.Adj v)).card)

lemma retainedCross_comm (G : SimpleGraph V) (A B : Finset V) :
    retainedCross G A B = retainedCross G B A := by
  ext e
  simp only [retainedCross, crossEdgeFinset_comm G A B, Finset.mem_filter]
  constructor
  · rintro ⟨he, u, hu, v, hv, rfl, h1, h2⟩; exact ⟨he, v, hv, u, hu, Sym2.eq_swap, h2, h1⟩
  · rintro ⟨he, v, hv, u, hu, rfl, h1, h2⟩; exact ⟨he, u, hu, v, hv, Sym2.eq_swap, h2, h1⟩

/-- Helper: every edge `e ∈ retainedSide G A B S_min` can be written `s(x, a)` with `a ∈ A`,
`x ∉ B`, `G.Adj x a`, and `x` strong towards `A`. -/
private lemma mem_retainedSide_decomp {G : SimpleGraph V} {A B : Finset V} {Δ S_min : ℕ}
    (hAB : Disjoint A B)
    (hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    (hSmin_le_A : S_min + Δ + 1 ≤ A.card)
    {e : Sym2 V} (he : e ∈ retainedSide G A B S_min) :
    ∃ x a : V, e = s(x, a) ∧ G.Adj x a ∧ a ∈ A ∧ x ∉ B ∧
      S_min ≤ (A.filter (G.Adj x)).card := by
  rw [retainedSide, Finset.mem_union] at he
  rcases he with hin | hcr
  · simp only [inducedEdgeFinset, Finset.mem_filter] at hin
    induction e using Sym2.ind with
    | _ x a =>
        have hxa := SimpleGraph.mem_edgeFinset.mp hin.1
        have hxA := hin.2 x (Sym2.mem_mk_left _ _)
        have haA := hin.2 a (Sym2.mem_mk_right _ _)
        have hdx := hdenseA x hxA
        exact ⟨x, a, rfl, hxa, haA, Finset.disjoint_left.mp hAB hxA, by omega⟩
  · simp only [Finset.mem_filter] at hcr
    rcases hcr.2 with ⟨x, hxR, a, haA, rfl, hstr, _⟩
    have hxa : G.Adj x a := SimpleGraph.mem_edgeFinset.mp (by
      simp only [crossEdgeFinset, Finset.mem_filter] at hcr; exact hcr.1.1)
    have hxB : x ∉ B := fun h => Finset.mem_compl.mp hxR (Finset.mem_union_right A h)
    exact ⟨x, a, rfl, hxa, haA, hxB, hstr⟩

/-- `PROOF.md` §4 + `EXACT.md` §2.4: `retainedSide G A B S_min` (`F_A`, and by symmetry `F_B`)
is an `ℓ`-compatible edge family. -/
theorem isCompatibleFamily_retainedSide (G : SimpleGraph V) (A B : Finset V) (Δ S_min ℓ : ℕ)
    (hAB : Disjoint A B) (hℓ7 : 7 ≤ ℓ)
    (hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    (hSmin : Δ + 25 ≤ S_min) (hSmin_le_A : S_min + Δ + 1 ≤ A.card)
    (hAsize : 2 * Δ + ℓ + 25 < A.card) :
    IsCompatibleFamily G ℓ (retainedSide G A B S_min) := by
  refine ⟨Finset.union_subset (Finset.filter_subset _ _)
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), ?_⟩
  intro e₁ h1 e₂ h2 hne
  obtain ⟨x₁, a₁, rfl, he1, ha₁A, _, hx₁S⟩ := mem_retainedSide_decomp hAB hdenseA hSmin_le_A h1
  obtain ⟨x₂, a₂, rfl, he2, ha₂A, _, hx₂S⟩ := mem_retainedSide_decomp hAB hdenseA hSmin_le_A h2
  have ha₁S : S_min ≤ (A.filter (G.Adj a₁)).card := by have := hdenseA a₁ ha₁A; omega
  have ha₂S : S_min ≤ (A.filter (G.Adj a₂)).card := by have := hdenseA a₂ ha₂A; omega
  -- Helper for adjacent retained edges `s(u, v)` and `s(v, w)` with `u, w` strong towards `A`:
  have hadj : ∀ {u v w : V}, G.Adj u v → G.Adj v w → u ≠ w →
      S_min ≤ (A.filter (G.Adj u)).card → S_min ≤ (A.filter (G.Adj w)).card →
      Compatible G ℓ s(u, v) s(v, w) := by
    intro u v w huv hvw huw huS hwS
    obtain ⟨p, hp, hpint⟩ := exists_core_path_strong G A {v} Δ S_min hdenseA hSmin
      (L := ℓ - 2) (by omega) (by simp) (by omega) hwS huS huw.symm
    refine compatible_of_adjacent_edges_path (by omega) huv hvw huw hp fun j => ?_
    by_cases h0 : j = 0
    · subst h0; rw [hp.2.1]; exact hvw.ne.symm
    · by_cases hl : j = Fin.last (ℓ - 2)
      · subst hl; rw [hp.2.2.1]; exact huv.ne
      · intro h; exact (hpint j h0 hl).2 (by simp [h])
  by_cases hx12 : x₁ = x₂
  · subst hx12
    have ha12 : a₁ ≠ a₂ := fun h => hne (by rw [h])
    rw [Sym2.eq_swap (a := x₁) (b := a₁)]
    exact hadj he1.symm he2 ha12 ha₁S ha₂S
  · by_cases ha12 : a₁ = a₂
    · subst ha12
      rw [Sym2.eq_swap (a := x₂) (b := a₁)]
      exact hadj he1 he2.symm hx12 hx₁S hx₂S
    · by_cases hx1a2 : x₁ = a₂
      · subst hx1a2
        have ha1x2 : a₁ ≠ x₂ := fun h => hne (by rw [h, Sym2.eq_swap])
        rw [Sym2.eq_swap (a := x₁) (b := a₁), Sym2.eq_swap (a := x₂) (b := x₁)]
        exact hadj he1.symm he2.symm ha1x2 ha₁S hx₂S
      · by_cases ha1x2 : a₁ = x₂
        · subst ha1x2
          exact hadj he1 he2 hx1a2 hx₁S ha₂S
        · -- Disjoint edges `s(x₁, a₁)` and `s(a₂, x₂)`:
          -- `p₁` of len 2 from `a₁` to `a₂` in `A \ {x₁, x₂}`;
          -- `p₂` of len `ℓ - 4` from `x₂` to `x₁` in `A \ {a₁, a₂, p₁ 1}`.
          let F1 : Finset V := {x₁, x₂}
          have hF1 : F1.card ≤ 2 := Finset.card_le_two
          obtain ⟨p₁, hp₁, hp₁int⟩ := exists_core_path_in_core G A F1 Δ hdenseA
            (k := 2) (by omega) (by omega) ha₁A ha₂A ha12
          let F2 : Finset V := {a₁, a₂, p₁ 1}
          have hF2 : F2.card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (by linarith [Finset.card_le_two (a := a₂) (b := p₁ 1)])
          obtain ⟨p₂, hp₂, hp₂int⟩ := exists_core_path_strong G A F2 Δ S_min hdenseA hSmin
            (L := ℓ - 4) (by omega) (by omega) (by omega) hx₂S hx₁S (Ne.symm hx12)
          rw [Sym2.eq_swap (a := x₂) (b := a₂)]
          refine compatible_of_disjoint_edges_paths (L₁ := 2) (L₂ := ℓ - 4) (ℓ := ℓ)
            (by omega) (by omega) (by omega) he1 he2.symm hx1a2 hp₁ ?_ hp₂ ?_ ?_
          · intro i; fin_cases i
            · change p₁ 0 ≠ x₁; rw [hp₁.2.1]; exact he1.ne.symm
            · change p₁ 1 ≠ x₁; intro h; exact (hp₁int 1 (by decide) (by decide)).2 (by simp [F1, h])
            · change p₁ (Fin.last 2) ≠ x₁; rw [hp₁.2.2.1]; exact Ne.symm hx1a2
          · intro j
            by_cases h0 : j = 0
            · subst h0; rw [hp₂.2.1]; exact he2.ne
            · by_cases hl : j = Fin.last (ℓ - 4)
              · subst hl; rw [hp₂.2.2.1]; exact hx1a2
              · intro h; exact (hp₂int j h0 hl).2 (by simp [F2, h])
          · intro i j heq; fin_cases i
            · change p₁ 0 = p₂ j at heq; rw [hp₁.2.1] at heq
              by_cases h0 : j = 0
              · subst h0; rw [hp₂.2.1] at heq; exact ha1x2 heq
              · by_cases hl : j = Fin.last (ℓ - 4)
                · subst hl; rw [hp₂.2.2.1] at heq; exact he1.ne heq.symm
                · exact (hp₂int j h0 hl).2 (heq ▸ by simp [F2])
            · change p₁ 1 = p₂ j at heq
              by_cases h0 : j = 0
              · subst h0; rw [hp₂.2.1] at heq
                exact (hp₁int 1 (by decide) (by decide)).2 (heq ▸ by simp [F1])
              · by_cases hl : j = Fin.last (ℓ - 4)
                · subst hl; rw [hp₂.2.2.1] at heq
                  exact (hp₁int 1 (by decide) (by decide)).2 (heq ▸ by simp [F1])
                · exact (hp₂int j h0 hl).2 (heq ▸ by simp [F2])
            · change p₁ (Fin.last 2) = p₂ j at heq; rw [hp₁.2.2.1] at heq
              by_cases h0 : j = 0
              · subst h0; rw [hp₂.2.1] at heq; exact he2.ne.symm heq
              · by_cases hl : j = Fin.last (ℓ - 4)
                · subst hl; rw [hp₂.2.2.1] at heq; exact hx1a2 heq.symm
                · exact (hp₂int j h0 hl).2 (heq ▸ by simp [F2])

/-- `PROOF.md` §4 + `EXACT.md` §2.4: `retainedCross G A B` (`T`) is an `ℓ`-compatible family. -/
theorem isCompatibleFamily_retainedCross (G : SimpleGraph V) (A B : Finset V) (Δ ℓ : ℕ)
    (hAB : Disjoint A B) (hℓ7 : 7 ≤ ℓ)
    (hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    (hdenseB : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δ + 1)
    (hAsize : 2 * Δ + ℓ + 25 < A.card) (hBsize : 2 * Δ + ℓ + 25 < B.card) :
    IsCompatibleFamily G ℓ (retainedCross G A B) := by
  refine ⟨(Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_⟩
  intro e₁ h1 e₂ h2 hne
  simp only [retainedCross, Finset.mem_filter] at h1 h2
  rcases h1.2 with ⟨u₁, hu₁A, v₁, hv₁B, rfl, _, _⟩
  rcases h2.2 with ⟨u₂, hu₂A, v₂, hv₂B, rfl, _, _⟩
  have he1 : G.Adj u₁ v₁ := SimpleGraph.mem_edgeFinset.mp (by simp only [crossEdgeFinset, Finset.mem_filter] at h1; exact h1.1.1)
  have he2 : G.Adj u₂ v₂ := SimpleGraph.mem_edgeFinset.mp (by simp only [crossEdgeFinset, Finset.mem_filter] at h2; exact h2.1.1)
  have hne_AB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hAB ha (h ▸ hb)
  by_cases hu12 : u₁ = u₂
  · subst hu12
    have hv12 : v₁ ≠ v₂ := fun h => hne (by rw [h])
    obtain ⟨p, hp, hpint⟩ := exists_core_path_in_core G B ∅ Δ hdenseB
      (k := ℓ - 2) (by omega) (by simp; omega) hv₂B hv₁B hv12.symm
    rw [Sym2.eq_swap (a := u₁) (b := v₁)]
    refine compatible_of_adjacent_edges_path (by omega) he1.symm he2 hv12 hp fun j => ?_
    by_cases h0 : j = 0
    · subst h0; rw [hp.2.1]; exact (hne_AB u₁ hu₁A v₂ hv₂B).symm
    · by_cases hl : j = Fin.last (ℓ - 2)
      · subst hl; rw [hp.2.2.1]; exact (hne_AB u₁ hu₁A v₁ hv₁B).symm
      · exact (hne_AB u₁ hu₁A (p j) (hpint j h0 hl).1).symm
  · by_cases hv12 : v₁ = v₂
    · subst hv12
      obtain ⟨p, hp, hpint⟩ := exists_core_path_in_core G A ∅ Δ hdenseA
        (k := ℓ - 2) (by omega) (by simp; omega) hu₂A hu₁A (Ne.symm hu12)
      rw [Sym2.eq_swap (a := u₂) (b := v₁)]
      refine compatible_of_adjacent_edges_path (by omega) he1 he2.symm hu12 hp fun j => ?_
      by_cases h0 : j = 0
      · subst h0; rw [hp.2.1]; exact hne_AB u₂ hu₂A v₁ hv₁B
      · by_cases hl : j = Fin.last (ℓ - 2)
        · subst hl; rw [hp.2.2.1]; exact hne_AB u₁ hu₁A v₁ hv₁B
        · exact hne_AB (p j) (hpint j h0 hl).1 v₁ hv₁B
    · -- Disjoint edges `s(u₁, v₁)` and `s(v₂, u₂)`:
      -- `p₁` of len 2 in `B` from `v₁` to `v₂`; `p₂` of len `ℓ - 4` in `A` from `u₂` to `u₁`.
      obtain ⟨p₁, hp₁, hp₁int⟩ := exists_core_path_in_core G B ∅ Δ hdenseB
        (k := 2) (by omega) (by simp; omega) hv₁B hv₂B hv12
      obtain ⟨p₂, hp₂, hp₂int⟩ := exists_core_path_in_core G A ∅ Δ hdenseA
        (k := ℓ - 4) (by omega) (by simp; omega) hu₂A hu₁A (Ne.symm hu12)
      have hp₁B : ∀ i : Fin 3, p₁ i ∈ B := fun i => by
        fin_cases i
        · change p₁ 0 ∈ B; rw [hp₁.2.1]; exact hv₁B
        · change p₁ 1 ∈ B; exact (hp₁int 1 (by decide) (by decide)).1
        · change p₁ (Fin.last 2) ∈ B; rw [hp₁.2.2.1]; exact hv₂B
      have hp₂A : ∀ j : Fin (ℓ - 4 + 1), p₂ j ∈ A := fun j => by
        by_cases h0 : j = 0
        · subst h0; rw [hp₂.2.1]; exact hu₂A
        · by_cases hl : j = Fin.last (ℓ - 4)
          · subst hl; rw [hp₂.2.2.1]; exact hu₁A
          · exact (hp₂int j h0 hl).1
      rw [Sym2.eq_swap (a := u₂) (b := v₂)]
      exact compatible_of_disjoint_edges_paths (L₁ := 2) (L₂ := ℓ - 4) (ℓ := ℓ)
        (by omega) (by omega) (by omega) he1 he2.symm (hne_AB u₁ hu₁A v₂ hv₂B)
        hp₁ (fun i => (hne_AB u₁ hu₁A (p₁ i) (hp₁B i)).symm)
        hp₂ (fun j => hne_AB (p₂ j) (hp₂A j) v₂ hv₂B)
        (fun i j => (hne_AB (p₂ j) (hp₂A j) (p₁ i) (hp₁B i)).symm)

/-- `PROOF.md` §4 + `EXACT.md` §2.4: every retained crossing edge `t ∈ T` is `ℓ`-compatible
with every edge `e ∈ F_A` (and by symmetry with every `e ∈ F_B`). -/
theorem compatible_retainedCross_side (G : SimpleGraph V) (A B : Finset V) (Δ S_min ℓ : ℕ)
    (hAB : Disjoint A B) (hℓ7 : 7 ≤ ℓ)
    (hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    (hSmin : Δ + 25 ≤ S_min) (hSmin_le_A : S_min + Δ + 1 ≤ A.card)
    (hAsize : 2 * Δ + ℓ + 25 < A.card) :
    ∀ t ∈ retainedCross G A B, ∀ e ∈ retainedSide G A B S_min, Compatible G ℓ t e := by
  intro t ht e he
  simp only [retainedCross, Finset.mem_filter] at ht
  rcases ht.2 with ⟨u, huA, v, hvB, rfl, _, hvAdeg⟩
  have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (by simp only [crossEdgeFinset, Finset.mem_filter] at ht; exact ht.1.1)
  obtain ⟨x, a, rfl, hxa, haA, hxB, hxS⟩ := mem_retainedSide_decomp hAB hdenseA hSmin_le_A he
  have haS : S_min ≤ (A.filter (G.Adj a)).card := by have := hdenseA a haA; omega
  have hne_AB : ∀ y ∈ A, y ≠ v := fun y hy h => Finset.disjoint_left.mp hAB hy (h ▸ hvB)
  have hxv : x ≠ v := fun h => hxB (h ▸ hvB)
  -- Helper for adjacent case `s(w, u)` and `s(u, v)` where `w` is strong towards `A`, `w ≠ v`:
  have hadj : ∀ {w : V}, G.Adj w u → w ≠ v → S_min ≤ (A.filter (G.Adj w)).card →
      Compatible G ℓ s(u, v) s(w, u) := by
    intro w hwu hwv hwS
    let Fv : Finset V := {u, w}
    have hFv : Fv.card ≤ 2 := Finset.card_le_two
    have hne : ((A.filter (G.Adj v)) \ Fv).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨v', hv'⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_filter] at hv'
    have hv'A : v' ∈ A := hv'.1.1
    have hvv' : G.Adj v v' := hv'.1.2
    have hv'u : v' ≠ u := fun h => hv'.2 (by simp [Fv, h])
    have hv'w : v' ≠ w := fun h => hv'.2 (by simp [Fv, h])
    obtain ⟨q_rev, hq_rev, hq_rev_int⟩ := exists_core_path_strong_to_core G A {u, v} Δ S_min
      hdenseA hSmin (L := ℓ - 3) (by omega) (by exact Finset.card_le_two.trans (by omega))
      (by omega) hwS hv'A hv'w.symm
    let q : Fin (ℓ - 3 + 1) → V := fun i => q_rev i.rev
    have hq : IsSimplePath G (ℓ - 3) v' w q := isSimplePath_reverse hq_rev
    have hqint : ∀ i : Fin (ℓ - 3 + 1), i ≠ 0 → i ≠ Fin.last (ℓ - 3) → q i ∈ A ∧ q i ∉ ({u, v} : Finset V) := by
      intro i hi0 hil
      have hr0 : i.rev ≠ 0 := fun h => hil (by have := congrArg Fin.rev h; simpa using this)
      have hrl : i.rev ≠ Fin.last (ℓ - 3) := fun h => hi0 (by have := congrArg Fin.rev h; simpa using this)
      exact hq_rev_int i.rev hr0 hrl
    have hq_no_v : ∀ i : Fin (ℓ - 3 + 1), q i ≠ v := by
      intro i
      by_cases h0 : i = 0
      · subst h0; rw [hq.2.1]; exact hne_AB v' hv'A
      · by_cases hl : i = Fin.last (ℓ - 3)
        · subst hl; rw [hq.2.2.1]; exact hwv
        · exact hne_AB (q i) (hqint i h0 hl).1
    let p : Fin (ℓ - 2 + 1) → V :=
      fun i => Fin.cons (α := fun _ => V) v q (Fin.cast (show ℓ - 2 + 1 = ℓ - 3 + 1 + 1 by omega) i)
    have hpc := isSimplePath_cons hvv' hq hq_no_v
    have hp : IsSimplePath G (ℓ - 2) v w p := by
      refine ⟨hpc.1.comp (Fin.cast_injective _), ?_, ?_, ?_⟩
      · simp [p]
      · have hcast : Fin.cast (show ℓ - 2 + 1 = ℓ - 3 + 1 + 1 by omega) (Fin.last (ℓ - 2)) =
            Fin.last (ℓ - 3 + 1) := by simp
        dsimp only [p]; rw [hcast]; exact hpc.2.2.1
      · intro i
        have hc1 : Fin.cast (show ℓ - 2 + 1 = ℓ - 3 + 1 + 1 by omega) i.castSucc =
            (Fin.cast (show ℓ - 2 = ℓ - 3 + 1 by omega) i).castSucc := by ext; simp
        have hc2 : Fin.cast (show ℓ - 2 + 1 = ℓ - 3 + 1 + 1 by omega) i.succ =
            (Fin.cast (show ℓ - 2 = ℓ - 3 + 1 by omega) i).succ := by ext; simp
        dsimp only [p]; rw [hc1, hc2]; exact hpc.2.2.2 _
    have hp_no_u : ∀ j : Fin (ℓ - 2 + 1), p j ≠ u := by
      intro j
      dsimp only [p]
      generalize Fin.cast (show ℓ - 2 + 1 = ℓ - 3 + 1 + 1 by omega) j = j'
      refine Fin.cases (by simp only [Fin.cons_zero]; exact huv.ne.symm) (fun i => ?_) j'
      simp only [Fin.cons_succ]
      by_cases h0 : i = 0
      · subst h0; rw [hq.2.1]; exact hv'u
      · by_cases hl : i = Fin.last (ℓ - 3)
        · subst hl; rw [hq.2.2.1]; exact hwu.ne
        · intro h; exact (hqint i h0 hl).2 (by simp [h])
    exact (compatible_of_adjacent_edges_path (by omega) hwu huv hwv hp hp_no_u).symm
  by_cases hua : u = a
  · subst hua; exact hadj hxa hxv hxS
  · by_cases hux : u = x
    · subst hux; rw [Sym2.eq_swap (a := u) (b := a)]
      exact hadj hxa.symm (hne_AB a haA) haS
    · -- Disjoint edges `s(a, x)` and `s(u, v)`:
      -- `p₁` of len 2 from `x` to `u` in `A \ {a, v}`;
      -- pick `v' ∈ A` adj to `v` avoiding `{a, x, u, p₁ 1}`;
      -- `p₂'` of len `ℓ - 5` from `v'` to `a` in `A \ {x, u, v, p₁ 1}`, prepend `v - v'`.
      let F1 : Finset V := {a, v}
      have hF1 : F1.card ≤ 2 := Finset.card_le_two
      obtain ⟨p₁, hp₁, hp₁int⟩ := exists_core_path_strong_to_core G A F1 Δ S_min hdenseA hSmin
        (L := 2) (by omega) (by omega) (by omega) hxS huA (Ne.symm hux)
      let Fv : Finset V := {a, x, u, p₁ 1}
      have hFv : Fv.card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (by
          linarith [Finset.card_insert_le x ({u, p₁ 1} : Finset V), Finset.card_le_two (a := u) (b := p₁ 1)])
      have hne : ((A.filter (G.Adj v)) \ Fv).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
      obtain ⟨v', hv'⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_filter] at hv'
      have hv'A : v' ∈ A := hv'.1.1
      have hvv' : G.Adj v v' := hv'.1.2
      have hv'a : v' ≠ a := fun h => hv'.2 (by simp [Fv, h])
      have hv'x : v' ≠ x := fun h => hv'.2 (by simp [Fv, h])
      have hv'u : v' ≠ u := fun h => hv'.2 (by simp [Fv, h])
      have hv'w : v' ≠ p₁ 1 := fun h => hv'.2 (by simp [Fv, h])
      let F2 : Finset V := {x, u, v, p₁ 1}
      have hF2 : F2.card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (by
          linarith [Finset.card_insert_le u ({v, p₁ 1} : Finset V), Finset.card_le_two (a := v) (b := p₁ 1)])
      obtain ⟨p₂', hp₂', hp₂'int⟩ := exists_core_path_in_core G A F2 Δ hdenseA
        (k := ℓ - 5) (by omega) (by omega) hv'A haA hv'a
      have hp₂'_no_v : ∀ i : Fin (ℓ - 5 + 1), p₂' i ≠ v := by
        intro i
        by_cases h0 : i = 0
        · subst h0; rw [hp₂'.2.1]; exact hne_AB v' hv'A
        · by_cases hl : i = Fin.last (ℓ - 5)
          · subst hl; rw [hp₂'.2.2.1]; exact hne_AB a haA
          · exact hne_AB (p₂' i) (hp₂'int i h0 hl).1
      let p₂ : Fin (ℓ - 4 + 1) → V :=
        fun i => Fin.cons (α := fun _ => V) v p₂' (Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) i)
      have hp₂c := isSimplePath_cons hvv' hp₂' hp₂'_no_v
      have hp₂ : IsSimplePath G (ℓ - 4) v a p₂ := by
        refine ⟨hp₂c.1.comp (Fin.cast_injective _), ?_, ?_, ?_⟩
        · simp [p₂]
        · have hcast : Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) (Fin.last (ℓ - 4)) =
              Fin.last (ℓ - 5 + 1) := by simp
          dsimp only [p₂]; rw [hcast]; exact hp₂c.2.2.1
        · intro i
          have hc1 : Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) i.castSucc =
              (Fin.cast (show ℓ - 4 = ℓ - 5 + 1 by omega) i).castSucc := by ext; simp
          have hc2 : Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) i.succ =
              (Fin.cast (show ℓ - 4 = ℓ - 5 + 1 by omega) i).succ := by ext; simp
          dsimp only [p₂]; rw [hc1, hc2]; exact hp₂c.2.2.2 _
      have hp₂_avoid : ∀ z ∈ ({x, u, p₁ 1} : Finset V), ∀ j : Fin (ℓ - 4 + 1), p₂ j ≠ z := by
        intro z hz j
        dsimp only [p₂]
        generalize Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) j = j'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        refine Fin.cases ?_ (fun i => ?_) j'
        · simp only [Fin.cons_zero]
          rcases hz with rfl | rfl | rfl
          · exact hxv.symm
          · exact huv.ne.symm
          · exact (hne_AB (p₁ 1) (hp₁int 1 (by decide) (by decide)).1).symm
        · simp only [Fin.cons_succ]
          by_cases h0 : i = 0
          · subst h0; rw [hp₂'.2.1]
            rcases hz with rfl | rfl | rfl
            · exact hv'x
            · exact hv'u
            · exact hv'w
          · by_cases hl : i = Fin.last (ℓ - 5)
            · subst hl; rw [hp₂'.2.2.1]
              rcases hz with rfl | rfl | rfl
              · exact hxa.ne.symm
              · exact Ne.symm hua
              · intro h; exact (hp₁int 1 (by decide) (by decide)).2 (by simp [F1, h])
            · intro h; apply (hp₂'int i h0 hl).2
              rcases hz with rfl | rfl | rfl <;> simp [F2, h]
      have hcompat : Compatible G ℓ s(a, x) s(u, v) := by
        refine compatible_of_disjoint_edges_paths (L₁ := 2) (L₂ := ℓ - 4) (ℓ := ℓ)
          (by omega) (by omega) (by omega) hxa.symm huv (Ne.symm hua) hp₁ ?_ hp₂ ?_ ?_
        · intro i; fin_cases i
          · change p₁ 0 ≠ a; rw [hp₁.2.1]; exact hxa.ne
          · change p₁ 1 ≠ a; intro h; exact (hp₁int 1 (by decide) (by decide)).2 (by simp [F1, h])
          · change p₁ (Fin.last 2) ≠ a; rw [hp₁.2.2.1]; exact hua
        · exact hp₂_avoid u (by simp)
        · intro i j heq; fin_cases i
          · change p₁ 0 = p₂ j at heq; rw [hp₁.2.1] at heq; exact hp₂_avoid x (by simp) j heq.symm
          · change p₁ 1 = p₂ j at heq; exact hp₂_avoid (p₁ 1) (by simp) j heq.symm
          · change p₁ (Fin.last 2) = p₂ j at heq; rw [hp₁.2.2.1] at heq
            exact hp₂_avoid u (by simp) j heq.symm
      rw [Sym2.eq_swap (a := x) (b := a)]
      exact hcompat.symm

/-- `PROOF.md` §5.1 + `EXACT.md` §2.4: an `L`-to-`A` edge in `F_A` is `ℓ`-compatible with
every internal edge `s(b, c)` of `B`. -/
theorem compatible_L_side_internal_opp (G : SimpleGraph V) (A B : Finset V) (Δ S_min ℓ : ℕ)
    (hAB : Disjoint A B) (hℓ7 : 7 ≤ ℓ)
    (hdenseB : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δ + 1)
    (hSmin : Δ + 25 ≤ S_min) (hBsize : 2 * Δ + ℓ + 25 < B.card)
    {x a b c : V}
    (hxL : x ∈ strongBothSet G A B S_min) (haA : a ∈ A) (hxa : G.Adj x a)
    (haL : 10 ≤ ((strongBothSet G A B S_min).filter (G.Adj a)).card)
    (hbB : b ∈ B) (hcB : c ∈ B) (hbc : G.Adj b c) :
    Compatible G ℓ s(x, a) s(b, c) := by
  have hxR : x ∈ (A ∪ B)ᶜ := (Finset.mem_filter.mp hxL).1
  have hxB : x ∉ B := fun h => Finset.mem_compl.mp hxR (Finset.mem_union_right A h)
  have hxS : S_min ≤ (B.filter (G.Adj x)).card := (Finset.mem_filter.mp hxL).2.2
  have haB : a ∉ B := Finset.disjoint_left.mp hAB haA
  -- `p₁`: len 2 in `B` from `x` to `b` avoiding `{c}`
  obtain ⟨p₁, hp₁, hp₁int⟩ := exists_core_path_strong_to_core G B {c} Δ S_min hdenseB hSmin
    (L := 2) (by omega) (by simp) (by omega) hxS hbB (fun h => hxB (h ▸ hbB))
  have hwB : p₁ 1 ∈ B := (hp₁int 1 (by decide) (by decide)).1
  have hwc : p₁ 1 ≠ c := fun h => (hp₁int 1 (by decide) (by decide)).2 (by simp [h])
  -- Pick `z ∈ L` adj to `a` with `z ≠ x`
  have hne : (((strongBothSet G A B S_min).filter (G.Adj a)).erase x).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h1 : (((strongBothSet G A B S_min).filter (G.Adj a)).erase x).card = 0 := by simp [hemp]
    by_cases hxm : x ∈ (strongBothSet G A B S_min).filter (G.Adj a)
    · rw [Finset.card_erase_of_mem hxm] at h1; omega
    · rw [Finset.erase_eq_of_notMem hxm] at h1; omega
  obtain ⟨z, hz⟩ := hne
  rw [Finset.mem_erase, Finset.mem_filter] at hz
  have hzx : z ≠ x := hz.1
  have hzL : z ∈ strongBothSet G A B S_min := hz.2.1
  have haz : G.Adj a z := hz.2.2
  have hzR : z ∈ (A ∪ B)ᶜ := (Finset.mem_filter.mp hzL).1
  have hzB : z ∉ B := fun h => Finset.mem_compl.mp hzR (Finset.mem_union_right A h)
  have hzS : S_min ≤ (B.filter (G.Adj z)).card := (Finset.mem_filter.mp hzL).2.2
  -- `p₂'`: len `ℓ - 5` in `B` from `z` to `c` avoiding `{b, p₁ 1}`
  let F2 : Finset V := {b, p₁ 1}
  have hF2 : F2.card ≤ 2 := Finset.card_le_two
  obtain ⟨p₂', hp₂', hp₂'int⟩ := exists_core_path_strong_to_core G B F2 Δ S_min hdenseB hSmin
    (L := ℓ - 5) (by omega) (by omega) (by omega) hzS hcB (fun h => hzB (h ▸ hcB))
  have hp₂'_no_a : ∀ i : Fin (ℓ - 5 + 1), p₂' i ≠ a := by
    intro i
    by_cases h0 : i = 0
    · subst h0; rw [hp₂'.2.1]; exact haz.ne.symm
    · by_cases hl : i = Fin.last (ℓ - 5)
      · subst hl; rw [hp₂'.2.2.1]; exact fun h => haB (h ▸ hcB)
      · exact fun h => haB (h ▸ (hp₂'int i h0 hl).1)
  let p₂_fwd : Fin (ℓ - 4 + 1) → V :=
    fun i => Fin.cons (α := fun _ => V) a p₂' (Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) i)
  have hp₂c := isSimplePath_cons haz hp₂' hp₂'_no_a
  have hp₂_fwd : IsSimplePath G (ℓ - 4) a c p₂_fwd := by
    refine ⟨hp₂c.1.comp (Fin.cast_injective _), ?_, ?_, ?_⟩
    · simp [p₂_fwd]
    · have hcast : Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) (Fin.last (ℓ - 4)) =
          Fin.last (ℓ - 5 + 1) := by simp
      dsimp only [p₂_fwd]; rw [hcast]; exact hp₂c.2.2.1
    · intro i
      have hc1 : Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) i.castSucc =
          (Fin.cast (show ℓ - 4 = ℓ - 5 + 1 by omega) i).castSucc := by ext; simp
      have hc2 : Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) i.succ =
          (Fin.cast (show ℓ - 4 = ℓ - 5 + 1 by omega) i).succ := by ext; simp
      dsimp only [p₂_fwd]; rw [hc1, hc2]; exact hp₂c.2.2.2 _
  let p₂ : Fin (ℓ - 4 + 1) → V := fun j => p₂_fwd j.rev
  have hp₂ : IsSimplePath G (ℓ - 4) c a p₂ := isSimplePath_reverse hp₂_fwd
  have hp₂_avoid : ∀ y ∈ ({x, p₁ 1, b} : Finset V), ∀ j : Fin (ℓ - 4 + 1), p₂ j ≠ y := by
    intro y hy j
    dsimp only [p₂, p₂_fwd]
    generalize Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) j.rev = j'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    refine Fin.cases ?_ (fun i => ?_) j'
    · simp only [Fin.cons_zero]
      rcases hy with rfl | rfl | rfl
      · exact hxa.ne.symm
      · exact fun h => haB (h ▸ hwB)
      · exact fun h => haB (h ▸ hbB)
    · simp only [Fin.cons_succ]
      by_cases h0 : i = 0
      · subst h0; rw [hp₂'.2.1]
        rcases hy with rfl | rfl | rfl
        · exact hzx
        · exact fun h => hzB (h ▸ hwB)
        · exact fun h => hzB (h ▸ hbB)
      · by_cases hl : i = Fin.last (ℓ - 5)
        · subst hl; rw [hp₂'.2.2.1]
          rcases hy with rfl | rfl | rfl
          · exact fun h => hxB (h ▸ hcB)
          · exact hwc.symm
          · exact hbc.ne.symm
        · rcases hy with rfl | rfl | rfl
          · exact fun h => hxB (h ▸ (hp₂'int i h0 hl).1)
          · intro h; exact (hp₂'int i h0 hl).2 (by simp [F2, h])
          · intro h; exact (hp₂'int i h0 hl).2 (by simp [F2, h])
  rw [Sym2.eq_swap (a := x) (b := a)]
  refine compatible_of_disjoint_edges_paths (L₁ := 2) (L₂ := ℓ - 4) (ℓ := ℓ)
    (by omega) (by omega) (by omega) hxa.symm hbc (fun h => haB (h ▸ hbB)) hp₁ ?_ hp₂ ?_ ?_
  · intro i; fin_cases i
    · change p₁ 0 ≠ a; rw [hp₁.2.1]; exact hxa.ne
    · change p₁ 1 ≠ a; exact fun h => haB (h ▸ hwB)
    · change p₁ (Fin.last 2) ≠ a; rw [hp₁.2.2.1]; exact fun h => haB (h ▸ hbB)
  · exact hp₂_avoid b (by simp)
  · intro i j heq; fin_cases i
    · change p₁ 0 = p₂ j at heq; rw [hp₁.2.1] at heq; exact hp₂_avoid x (by simp) j heq.symm
    · change p₁ 1 = p₂ j at heq; exact hp₂_avoid (p₁ 1) (by simp) j heq.symm
    · change p₁ (Fin.last 2) = p₂ j at heq; rw [hp₁.2.2.1] at heq
      exact hp₂_avoid b (by simp) j heq.symm

/-- `PROOF.md` §5.2 + `EXACT.md` §2.4: an `L`-to-`A` edge in `F_A` is `ℓ`-compatible with
every `L`-to-`B` edge in `F_B`. -/
theorem compatible_L_side_L_opp (G : SimpleGraph V) (A B : Finset V) (Δ S_min ℓ : ℕ)
    (hAB : Disjoint A B) (hℓ7 : 7 ≤ ℓ)
    (hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    (hdenseB : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δ + 1)
    (hSmin : Δ + 25 ≤ S_min)
    (hAsize : 2 * Δ + ℓ + 25 < A.card) (hBsize : 2 * Δ + ℓ + 25 < B.card)
    {x a y b : V}
    (hxL : x ∈ strongBothSet G A B S_min) (haA : a ∈ A) (hxa : G.Adj x a)
    (haL : 10 ≤ ((strongBothSet G A B S_min).filter (G.Adj a)).card)
    (hyL : y ∈ strongBothSet G A B S_min) (hbB : b ∈ B) (hyb : G.Adj y b) :
    Compatible G ℓ s(x, a) s(y, b) := by
  have hxR : x ∈ (A ∪ B)ᶜ := (Finset.mem_filter.mp hxL).1
  have hyR : y ∈ (A ∪ B)ᶜ := (Finset.mem_filter.mp hyL).1
  have hxA : x ∉ A := fun h => Finset.mem_compl.mp hxR (Finset.mem_union_left B h)
  have hxB : x ∉ B := fun h => Finset.mem_compl.mp hxR (Finset.mem_union_right A h)
  have hyA : y ∉ A := fun h => Finset.mem_compl.mp hyR (Finset.mem_union_left B h)
  have hyB : y ∉ B := fun h => Finset.mem_compl.mp hyR (Finset.mem_union_right A h)
  have haB : a ∉ B := Finset.disjoint_left.mp hAB haA
  have hxSB : S_min ≤ (B.filter (G.Adj x)).card := (Finset.mem_filter.mp hxL).2.2
  have hySA : S_min ≤ (A.filter (G.Adj y)).card := (Finset.mem_filter.mp hyL).2.1
  by_cases hxy : x = y
  · subst hxy
    -- Adjacent edges `s(a, x)` and `s(x, b)`: pick `z ∈ L` adj to `a`, `z ≠ x`,
    -- join `z` to `b` by len `ℓ - 3` in `B`, prepend `a - z`, reverse to `b → a`.
    have hne : (((strongBothSet G A B S_min).filter (G.Adj a)).erase x).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have h1 : (((strongBothSet G A B S_min).filter (G.Adj a)).erase x).card = 0 := by simp [hemp]
      by_cases hxm : x ∈ (strongBothSet G A B S_min).filter (G.Adj a)
      · rw [Finset.card_erase_of_mem hxm] at h1; omega
      · rw [Finset.erase_eq_of_notMem hxm] at h1; omega
    obtain ⟨z, hz⟩ := hne
    rw [Finset.mem_erase, Finset.mem_filter] at hz
    have hzx : z ≠ x := hz.1
    have hzL : z ∈ strongBothSet G A B S_min := hz.2.1
    have haz : G.Adj a z := hz.2.2
    have hzR : z ∈ (A ∪ B)ᶜ := (Finset.mem_filter.mp hzL).1
    have hzB : z ∉ B := fun h => Finset.mem_compl.mp hzR (Finset.mem_union_right A h)
    have hzSB : S_min ≤ (B.filter (G.Adj z)).card := (Finset.mem_filter.mp hzL).2.2
    obtain ⟨p', hp', hp'int⟩ := exists_core_path_strong_to_core G B ∅ Δ S_min hdenseB hSmin
      (L := ℓ - 3) (by omega) (by simp) (by omega) hzSB hbB (fun h => hzB (h ▸ hbB))
    have hp'_no_a : ∀ i : Fin (ℓ - 3 + 1), p' i ≠ a := by
      intro i
      by_cases h0 : i = 0
      · subst h0; rw [hp'.2.1]; exact haz.ne.symm
      · by_cases hl : i = Fin.last (ℓ - 3)
        · subst hl; rw [hp'.2.2.1]; exact fun h => haB (h ▸ hbB)
        · exact fun h => haB (h ▸ (hp'int i h0 hl).1)
    let p_fwd : Fin (ℓ - 2 + 1) → V :=
      fun i => Fin.cons (α := fun _ => V) a p' (Fin.cast (show ℓ - 2 + 1 = ℓ - 3 + 1 + 1 by omega) i)
    have hpc := isSimplePath_cons haz hp' hp'_no_a
    have hp_fwd : IsSimplePath G (ℓ - 2) a b p_fwd := by
      refine ⟨hpc.1.comp (Fin.cast_injective _), ?_, ?_, ?_⟩
      · simp [p_fwd]
      · have hcast : Fin.cast (show ℓ - 2 + 1 = ℓ - 3 + 1 + 1 by omega) (Fin.last (ℓ - 2)) =
            Fin.last (ℓ - 3 + 1) := by simp
        dsimp only [p_fwd]; rw [hcast]; exact hpc.2.2.1
      · intro i
        have hc1 : Fin.cast (show ℓ - 2 + 1 = ℓ - 3 + 1 + 1 by omega) i.castSucc =
            (Fin.cast (show ℓ - 2 = ℓ - 3 + 1 by omega) i).castSucc := by ext; simp
        have hc2 : Fin.cast (show ℓ - 2 + 1 = ℓ - 3 + 1 + 1 by omega) i.succ =
            (Fin.cast (show ℓ - 2 = ℓ - 3 + 1 by omega) i).succ := by ext; simp
        dsimp only [p_fwd]; rw [hc1, hc2]; exact hpc.2.2.2 _
    let p : Fin (ℓ - 2 + 1) → V := fun j => p_fwd j.rev
    have hp : IsSimplePath G (ℓ - 2) b a p := isSimplePath_reverse hp_fwd
    rw [Sym2.eq_swap (a := x) (b := a)]
    refine compatible_of_adjacent_edges_path (by omega) hxa.symm hyb (fun h => haB (h ▸ hbB)) hp fun j => ?_
    dsimp only [p, p_fwd]
    generalize Fin.cast (show ℓ - 2 + 1 = ℓ - 3 + 1 + 1 by omega) j.rev = j'
    refine Fin.cases (by simp only [Fin.cons_zero]; exact hxa.ne.symm) (fun i => ?_) j'
    simp only [Fin.cons_succ]
    by_cases h0 : i = 0
    · subst h0; rw [hp'.2.1]; exact hzx
    · by_cases hl : i = Fin.last (ℓ - 3)
      · subst hl; rw [hp'.2.2.1]; exact fun h => hxB (h ▸ hbB)
      · exact fun h => hxB (h ▸ (hp'int i h0 hl).1)
  · -- Disjoint edges `s(a, x)` and `s(b, y)`:
    -- `p₁`: len 2 in `B` from `x` to `b`; `p₂`: len `ℓ - 4` in `A` from `y` to `a`.
    obtain ⟨p₁, hp₁, hp₁int⟩ := exists_core_path_strong_to_core G B ∅ Δ S_min hdenseB hSmin
      (L := 2) (by omega) (by simp) (by omega) hxSB hbB (fun h => hxB (h ▸ hbB))
    obtain ⟨p₂, hp₂, hp₂int⟩ := exists_core_path_strong_to_core G A ∅ Δ S_min hdenseA hSmin
      (L := ℓ - 4) (by omega) (by simp) (by omega) hySA haA (fun h => hyA (h ▸ haA))
    have hp₁_mem : ∀ i : Fin 3, p₁ i = x ∨ p₁ i ∈ B := fun i => by
      fin_cases i
      · change p₁ 0 = x ∨ p₁ 0 ∈ B; rw [hp₁.2.1]; exact Or.inl rfl
      · change p₁ 1 = x ∨ p₁ 1 ∈ B; exact Or.inr (hp₁int 1 (by decide) (by decide)).1
      · change p₁ (Fin.last 2) = x ∨ p₁ (Fin.last 2) ∈ B; rw [hp₁.2.2.1]; exact Or.inr hbB
    have hp₂_mem : ∀ j : Fin (ℓ - 4 + 1), p₂ j = y ∨ p₂ j ∈ A := fun j => by
      by_cases h0 : j = 0
      · subst h0; rw [hp₂.2.1]; exact Or.inl rfl
      · by_cases hl : j = Fin.last (ℓ - 4)
        · subst hl; rw [hp₂.2.2.1]; exact Or.inr haA
        · exact Or.inr (hp₂int j h0 hl).1
    rw [Sym2.eq_swap (a := x) (b := a), Sym2.eq_swap (a := y) (b := b)]
    refine compatible_of_disjoint_edges_paths (L₁ := 2) (L₂ := ℓ - 4) (ℓ := ℓ)
      (by omega) (by omega) (by omega) hxa.symm hyb.symm (fun h => haB (h ▸ hbB)) hp₁ ?_ hp₂ ?_ ?_
    · intro i heq; rcases hp₁_mem i with h | h
      · exact hxA (h ▸ heq ▸ haA)
      · exact haB (heq ▸ h)
    · intro j heq; rcases hp₂_mem j with h | h
      · exact hyB (h ▸ heq ▸ hbB)
      · exact Finset.disjoint_left.mp hAB h (heq ▸ hbB)
    · intro i j heq
      rcases hp₁_mem i with h1 | h1 <;> rcases hp₂_mem j with h2 | h2
      · exact hxy (h1.symm.trans (heq.trans h2))
      · exact hxA (h1 ▸ heq ▸ h2)
      · exact hyB (h2 ▸ heq ▸ h1)
      · exact Finset.disjoint_left.mp hAB h2 (heq ▸ h1)

/-- `PROOF.md` §5.3 + `EXACT.md` §2.4: if an `L`-to-`A` edge `s(x, a)` (`a` having `≥ 10`
neighbors in `L`) and a `P`-to-`B` edge `s(y, b)` (`y ∈ R \ {x}`) are NOT `ℓ`-compatible,
then `x` and `y` have at most ONE common neighbor in `B`. -/
theorem common_neighbors_le_one_of_incompat (G : SimpleGraph V) (A B : Finset V) (Δ S_min ℓ : ℕ)
    (hAB : Disjoint A B) (hℓ7 : 7 ≤ ℓ)
    (hdenseB : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δ + 1)
    (hSmin : Δ + 25 ≤ S_min) (hBsize : 2 * Δ + ℓ + 25 < B.card)
    {x a y b : V}
    (hxL : x ∈ strongBothSet G A B S_min) (haA : a ∈ A) (hxa : G.Adj x a)
    (haL : 10 ≤ ((strongBothSet G A B S_min).filter (G.Adj a)).card)
    (hyR : y ∈ (A ∪ B)ᶜ) (hbB : b ∈ B) (hyb : G.Adj y b) (hxy : x ≠ y)
    (hnc : ¬ Compatible G ℓ s(x, a) s(y, b)) :
    (B.filter (fun t => G.Adj x t ∧ G.Adj y t)).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hxR : x ∈ (A ∪ B)ᶜ := (Finset.mem_filter.mp hxL).1
  have hxB : x ∉ B := fun h => Finset.mem_compl.mp hxR (Finset.mem_union_right A h)
  have hyB : y ∉ B := fun h => Finset.mem_compl.mp hyR (Finset.mem_union_right A h)
  have haB : a ∉ B := Finset.disjoint_left.mp hAB haA
  -- Pick common neighbor `t ∈ B \ {b}` of `x` and `y`!
  have hne_t : ((B.filter (fun t => G.Adj x t ∧ G.Adj y t)).erase b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h1 : ((B.filter (fun t => G.Adj x t ∧ G.Adj y t)).erase b).card = 0 := by simp [hemp]
    by_cases hbm : b ∈ B.filter (fun t => G.Adj x t ∧ G.Adj y t)
    · rw [Finset.card_erase_of_mem hbm] at h1; omega
    · rw [Finset.erase_eq_of_notMem hbm] at h1; omega
  obtain ⟨t, ht⟩ := hne_t
  rw [Finset.mem_erase, Finset.mem_filter] at ht
  rcases ht with ⟨htb, htB, hxt, hyt⟩
  -- Pick `z ∈ L` adj to `a` avoiding `{x, y}`!
  let Fxy : Finset V := {x, y}
  have hFxy : Fxy.card ≤ 2 := Finset.card_le_two
  have hne_z : (((strongBothSet G A B S_min).filter (G.Adj a)) \ Fxy).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  obtain ⟨z, hz⟩ := hne_z
  rw [Finset.mem_sdiff, Finset.mem_filter] at hz
  have hzL : z ∈ strongBothSet G A B S_min := hz.1.1
  have haz : G.Adj a z := hz.1.2
  have hzx : z ≠ x := fun h => hz.2 (by simp [Fxy, h])
  have hzy : z ≠ y := fun h => hz.2 (by simp [Fxy, h])
  have hzR : z ∈ (A ∪ B)ᶜ := (Finset.mem_filter.mp hzL).1
  have hzB : z ∉ B := fun h => Finset.mem_compl.mp hzR (Finset.mem_union_right A h)
  have hzSB : S_min ≤ (B.filter (G.Adj z)).card := (Finset.mem_filter.mp hzL).2.2
  -- `p₁ = ![x, t, y]` (len 2 from `x` to `y`)
  let p₁ : Fin 3 → V := ![x, t, y]
  have hp₁ : IsSimplePath G 2 x y p₁ := by
    refine ⟨?_, rfl, rfl, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [p₁] at hij ⊢
      · exact absurd hij hxt.ne
      · exact absurd hij hxy
      · exact absurd hij.symm hxt.ne
      · exact absurd hij hyt.ne.symm
      · exact absurd hij.symm hxy
      · exact absurd hij hyt.ne
    · intro i; fin_cases i
      · exact hxt
      · exact hyt.symm
  -- `p₂'`: len `ℓ - 5` in `B` from `z` to `b` avoiding `{t}`, prepend `a - z`, reverse to `b → a`.
  obtain ⟨p₂', hp₂', hp₂'int⟩ := exists_core_path_strong_to_core G B {t} Δ S_min hdenseB hSmin
    (L := ℓ - 5) (by omega) (by simp) (by omega) hzSB hbB (fun h => hzB (h ▸ hbB))
  have hp₂'_no_a : ∀ i : Fin (ℓ - 5 + 1), p₂' i ≠ a := by
    intro i
    by_cases h0 : i = 0
    · subst h0; rw [hp₂'.2.1]; exact haz.ne.symm
    · by_cases hl : i = Fin.last (ℓ - 5)
      · subst hl; rw [hp₂'.2.2.1]; exact fun h => haB (h ▸ hbB)
      · exact fun h => haB (h ▸ (hp₂'int i h0 hl).1)
  let p₂_fwd : Fin (ℓ - 4 + 1) → V :=
    fun i => Fin.cons (α := fun _ => V) a p₂' (Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) i)
  have hp₂c := isSimplePath_cons haz hp₂' hp₂'_no_a
  have hp₂_fwd : IsSimplePath G (ℓ - 4) a b p₂_fwd := by
    refine ⟨hp₂c.1.comp (Fin.cast_injective _), ?_, ?_, ?_⟩
    · simp [p₂_fwd]
    · have hcast : Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) (Fin.last (ℓ - 4)) =
          Fin.last (ℓ - 5 + 1) := by simp
      dsimp only [p₂_fwd]; rw [hcast]; exact hp₂c.2.2.1
    · intro i
      have hc1 : Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) i.castSucc =
          (Fin.cast (show ℓ - 4 = ℓ - 5 + 1 by omega) i).castSucc := by ext; simp
      have hc2 : Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) i.succ =
          (Fin.cast (show ℓ - 4 = ℓ - 5 + 1 by omega) i).succ := by ext; simp
      dsimp only [p₂_fwd]; rw [hc1, hc2]; exact hp₂c.2.2.2 _
  let p₂ : Fin (ℓ - 4 + 1) → V := fun j => p₂_fwd j.rev
  have hp₂ : IsSimplePath G (ℓ - 4) b a p₂ := isSimplePath_reverse hp₂_fwd
  have hp₂_avoid : ∀ w ∈ ({x, t, y} : Finset V), ∀ j : Fin (ℓ - 4 + 1), p₂ j ≠ w := by
    intro w hw j
    dsimp only [p₂, p₂_fwd]
    generalize Fin.cast (show ℓ - 4 + 1 = ℓ - 5 + 1 + 1 by omega) j.rev = j'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    refine Fin.cases ?_ (fun i => ?_) j'
    · simp only [Fin.cons_zero]
      rcases hw with rfl | rfl | rfl
      · exact hxa.ne.symm
      · exact fun h => haB (h ▸ htB)
      · exact fun h => Finset.mem_compl.mp hyR (h ▸ Finset.mem_union_left B haA)
    · simp only [Fin.cons_succ]
      by_cases h0 : i = 0
      · subst h0; rw [hp₂'.2.1]
        rcases hw with rfl | rfl | rfl
        · exact hzx
        · exact fun h => hzB (h ▸ htB)
        · exact hzy
      · by_cases hl : i = Fin.last (ℓ - 5)
        · subst hl; rw [hp₂'.2.2.1]
          rcases hw with rfl | rfl | rfl
          · exact fun h => hxB (h ▸ hbB)
          · exact htb.symm
          · exact fun h => hyB (h ▸ hbB)
        · rcases hw with rfl | rfl | rfl
          · exact fun h => hxB (h ▸ (hp₂'int i h0 hl).1)
          · intro h; exact (hp₂'int i h0 hl).2 (by simp [h])
          · exact fun h => hyB (h ▸ (hp₂'int i h0 hl).1)
  have hcompat : Compatible G ℓ s(a, x) s(y, b) := by
    refine compatible_of_disjoint_edges_paths (L₁ := 2) (L₂ := ℓ - 4) (ℓ := ℓ)
      (by omega) (by omega) (by omega) hxa.symm hyb
      (fun h => Finset.mem_compl.mp hyR (h ▸ Finset.mem_union_left B haA)) hp₁ ?_ hp₂ ?_ ?_
    · intro i; fin_cases i
      · change x ≠ a; exact hxa.ne
      · change t ≠ a; exact fun h => haB (h ▸ htB)
      · change y ≠ a; exact fun h => Finset.mem_compl.mp hyR (h ▸ Finset.mem_union_left B haA)
    · exact hp₂_avoid y (by simp)
    · intro i j heq; fin_cases i
      · change x = p₂ j at heq; exact hp₂_avoid x (by simp) j heq.symm
      · change t = p₂ j at heq; exact hp₂_avoid t (by simp) j heq.symm
      · change y = p₂ j at heq; exact hp₂_avoid y (by simp) j heq.symm
  rw [Sym2.eq_swap (a := a) (b := x)] at hcompat
  exact hnc hcompat

end RetainedFamilies

end RainbowSevenCycle

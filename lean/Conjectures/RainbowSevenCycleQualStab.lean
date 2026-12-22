import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleWalkCore
import Conjectures.RainbowSevenCycleBipartite
import Conjectures.RainbowSevenCycleStabVar
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-edge path split and unified qualitative stability (`PROOF.md` §2, `EXACT.md` §2.3)

Combines `degree_variance_small`, `min_degree_pruning_variance`, and `nearly_bipartite_gap`
to prove `unified_qualitative_stability_of_cleaning`: for every `ε > 0`, eventually
`twoCliqueEditDist G ≤ ε n²` for all odd `7 ≤ ℓ ≤ c₀ n`.
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

section QualitativeStability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Greedy simple path of length `m` inside `U` starting at `x ∈ U` whose vertices after `0`
avoid `Forb`, provided every vertex of `U` has strictly more than `Forb.card + m` neighbors in `U`. -/
private lemma exists_greedy_path_avoiding (G : SimpleGraph V) (U Forb : Finset V) (m : ℕ)
    (hdeg : ∀ u ∈ U, Forb.card + m < (G.neighborFinset u ∩ U).card)
    {x : V} (hxU : x ∈ U) :
    ∃ p : Fin (m + 1) → V,
      IsSimplePath G m x (p (Fin.last m)) p ∧
      (∀ i : Fin (m + 1), p i ∈ U) ∧
      (∀ i : Fin (m + 1), i ≠ 0 → p i ∉ Forb) := by
  induction m with
  | zero =>
      let p : Fin 1 → V := fun _ => x
      refine ⟨p, ⟨fun i j _ => Fin.ext (by omega), rfl, rfl, fun i => Fin.elim0 i⟩,
        fun _ => hxU, fun i hi => absurd (Fin.ext (by omega)) hi⟩
  | succ k ih =>
      obtain ⟨q, hq, hqU, hqF⟩ := ih (fun u hu => lt_trans (by omega) (hdeg u hu))
      let u := q (Fin.last k)
      have huU : u ∈ U := hqU (Fin.last k)
      let Used : Finset V := Finset.univ.image q
      have hUsed_card : Used.card ≤ k + 1 := (Finset.card_image_le).trans (by simp)
      have hu_used : u ∈ Used := Finset.mem_image.mpr ⟨Fin.last k, Finset.mem_univ _, rfl⟩
      have hne : ((G.neighborFinset u ∩ U) \ (Forb ∪ Used)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hsub : G.neighborFinset u ∩ U ⊆ Forb ∪ (Used.erase u) := by
          intro v hv
          have hvFU : v ∈ Forb ∪ Used := by
            by_contra hnot
            exact Finset.notMem_empty v (hemp ▸ Finset.mem_sdiff.mpr ⟨hv, hnot⟩)
          rw [Finset.mem_union] at hvFU ⊢
          rcases hvFU with hF | hU
          · exact Or.inl hF
          · have hvu : v ≠ u := ((SimpleGraph.mem_neighborFinset G u v).mp (Finset.mem_inter.mp hv).1).ne.symm
            exact Or.inr (Finset.mem_erase.mpr ⟨hvu, hU⟩)
        have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hc2 := Finset.card_erase_of_mem hu_used
        have hd := hdeg u huU
        omega
      obtain ⟨v, hv⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union,
        not_or] at hv
      rcases hv with ⟨⟨huv, hvU⟩, hvF, hvUsed⟩
      let p : Fin (k + 2) → V := Fin.snoc q v
      have hp_last : p (Fin.last (k + 1)) = v := by simp [p]
      have hp_cast : ∀ i : Fin (k + 1), p i.castSucc = q i := fun i => by simp [p]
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
            exact congrArg Fin.castSucc (hq.1 hij')
      · change p (0 : Fin (k + 1)).castSucc = x
        rw [hp_cast]; exact hq.2.1
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · have h1 : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
          have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [h1, hp_cast, h2, hp_last]; exact huv
        · have h2 : i'.castSucc.succ = i'.succ.castSucc := rfl
          rw [h2, hp_cast, hp_cast]; exact hq.2.2.2 i'
      · intro i
        refine Fin.lastCases (by rw [hp_last]; exact hvU) (fun i' => by rw [hp_cast]; exact hqU i') i
      · intro i
        refine Fin.lastCases (fun _ => by rw [hp_last]; exact hvF) (fun i' hi0 => ?_) i
        rw [hp_cast]
        exact hqF i' (fun h => hi0 (by rw [h]; rfl))

/-- Case A of the split (`PROOF.md` §2 + `EXACT.md` §2.3):
if every two distinct vertices of `U` admit a 3-edge path in `G[U]` avoiding any `≤ ℓ` vertices,
then for any `p ∈ U` with `W = N_U(p)`, all edges in `G[U]` incident with `W` except those at `p`
form an `ℓ`-compatible family. -/
private lemma star_neighborhood_compatible_family (G : SimpleGraph V) (U : Finset V) {ℓ : ℕ}
    (hℓ7 : 7 ≤ ℓ)
    (hdeg : ∀ u ∈ U, ℓ + 4 < (G.neighborFinset u ∩ U).card)
    (h3path : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ F : Finset V, F.card ≤ ℓ →
      ∃ q : Fin 4 → V, IsSimplePath G 3 x y q ∧
        (∀ i : Fin 4, i ≠ 0 → i ≠ Fin.last 3 → q i ∈ U \ F))
    {p : V} (_hpU : p ∈ U) :
    let W := G.neighborFinset p ∩ U
    let Fp := (inducedEdgeFinset G U).filter (fun e => (∃ u ∈ W, u ∈ e) ∧ p ∉ e)
    IsCompatibleFamily G ℓ Fp := by
  intro W Fp
  refine ⟨(Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_⟩
  intro e₁ h1 e₂ h2 hne
  rw [Finset.mem_filter] at h1 h2
  rcases h1 with ⟨h1U, ⟨u₁, hu₁W, hu₁e1⟩, hp_not_e1⟩
  rcases h2 with ⟨h2U, ⟨u₂, hu₂W, hu₂e2⟩, hp_not_e2⟩
  rw [inducedEdgeFinset, Finset.mem_filter] at h1U h2U
  -- Extract endpoints `e₁ = s(u₁, v₁)` and `e₂ = s(u₂, v₂)`
  have hex_other : ∀ {e : Sym2 V} {u : V}, u ∈ e → e ∈ G.edgeFinset → (∀ z ∈ e, z ∈ U) → p ∉ e →
      ∃ v ∈ U, e = s(u, v) ∧ G.Adj u v ∧ v ≠ p := by
    intro e u hue heG heU hpe
    induction e using Sym2.ind with
    | _ a b =>
        have hab := SimpleGraph.mem_edgeFinset.mp heG
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact ⟨b, heU b (Sym2.mem_mk_right _ _), rfl, hab, fun h => hpe (h ▸ Sym2.mem_mk_right _ _)⟩
        · exact ⟨a, heU a (Sym2.mem_mk_left _ _), Sym2.eq_swap, hab.symm, fun h => hpe (h ▸ Sym2.mem_mk_left _ _)⟩
  obtain ⟨v₁, hv₁U, he1_eq, huv1, hv₁p⟩ := hex_other hu₁e1 h1U.1 h1U.2 hp_not_e1
  obtain ⟨v₂, hv₂U, he2_eq, huv2, hv₂p⟩ := hex_other hu₂e2 h2U.1 h2U.2 hp_not_e2
  subst he1_eq; subst he2_eq
  have hu₁U : u₁ ∈ U := (Finset.mem_inter.mp hu₁W).2
  have hu₂U : u₂ ∈ U := (Finset.mem_inter.mp hu₂W).2
  have hpu₁ : G.Adj p u₁ := (SimpleGraph.mem_neighborFinset G p u₁).mp (Finset.mem_inter.mp hu₁W).1
  have hpu₂ : G.Adj p u₂ := (SimpleGraph.mem_neighborFinset G p u₂).mp (Finset.mem_inter.mp hu₂W).1
  -- Helper for adjacent edges `s(a, b)` and `s(b, c)` in `U` (`a ≠ c`):
  -- extend `c` greedily by `ℓ - 5` steps avoiding `{a, b}`, then close by 3-edge path to `a`!
  have hadj_case : ∀ (a b c : V), a ∈ U → b ∈ U → c ∈ U →
      G.Adj a b → G.Adj b c → a ≠ c → Compatible G ℓ s(a, b) s(b, c) := by
    intro a b c haU hbU hcU hab hbc hac
    let F0 : Finset V := {a, b}
    have hF0 : F0.card ≤ 2 := Finset.card_le_two
    obtain ⟨q, hq, hqU, hqF⟩ := exists_greedy_path_avoiding G U F0 (ℓ - 5)
      (fun u hu => by have := hdeg u hu; omega) hcU
    have hq_no_b : ∀ i : Fin (ℓ - 5 + 1), q i ≠ b := by
      intro i heq
      by_cases h0 : i = 0
      · subst h0; rw [hq.2.1] at heq; exact hbc.ne.symm heq
      · exact hqF i h0 (heq ▸ by simp [F0])
    have hq_no_a : ∀ i : Fin (ℓ - 5 + 1), q i ≠ a := by
      intro i heq
      by_cases h0 : i = 0
      · subst h0; rw [hq.2.1] at heq; exact hac.symm heq
      · exact hqF i h0 (heq ▸ by simp [F0])
    have hp1a := isSimplePath_cons hbc hq hq_no_b
    have hp1a_no_a : ∀ i : Fin (ℓ - 5 + 1 + 1), Fin.cons (α := fun _ => V) b q i ≠ a := by
      intro i; refine Fin.cases hab.ne.symm hq_no_a i
    let p₁ : Fin (ℓ - 3 + 1) → V := fun i =>
      Fin.cons (α := fun _ => V) a (Fin.cons (α := fun _ => V) b q)
        (Fin.cast (show ℓ - 3 + 1 = ℓ - 5 + 1 + 1 + 1 by omega) i)
    have hp₁ : IsSimplePath G (ℓ - 3) a (q (Fin.last (ℓ - 5))) p₁ := by
      have hp1b := isSimplePath_cons hab hp1a hp1a_no_a
      refine ⟨hp1b.1.comp (Fin.cast_injective _), ?_, ?_, ?_⟩
      · simp [p₁]
      · have hcast : Fin.cast (show ℓ - 3 + 1 = ℓ - 5 + 1 + 1 + 1 by omega) (Fin.last (ℓ - 3)) =
            Fin.last (ℓ - 5 + 1 + 1) := by simp
        simp [p₁, hcast]
      · intro i
        have hc1 : Fin.cast (show ℓ - 3 + 1 = ℓ - 5 + 1 + 1 + 1 by omega) i.castSucc =
            (Fin.cast (show ℓ - 3 = ℓ - 5 + 1 + 1 by omega) i).castSucc := by ext; simp
        have hc2 : Fin.cast (show ℓ - 3 + 1 = ℓ - 5 + 1 + 1 + 1 by omega) i.succ =
            (Fin.cast (show ℓ - 3 = ℓ - 5 + 1 + 1 by omega) i).succ := by ext; simp
        dsimp only [p₁]; rw [hc1, hc2]; exact hp1b.2.2.2 _
    let Fint : Finset V := Finset.univ.image p₁
    have hFint_card : Fint.card ≤ ℓ :=
      (Finset.card_image_le).trans (by simp; omega)
    have hend_ne_a : q (Fin.last (ℓ - 5)) ≠ a := hq_no_a (Fin.last (ℓ - 5))
    obtain ⟨p₂, hp₂, hp₂int⟩ := h3path (q (Fin.last (ℓ - 5))) (hqU _) a haU hend_ne_a Fint hFint_card
    have hdisj : ∀ (i : Fin (ℓ - 3 + 1)) (j : Fin 4),
        i ≠ 0 → i ≠ Fin.last (ℓ - 3) → j ≠ 0 → j ≠ Fin.last 3 → p₁ i ≠ p₂ j := by
      intro i j _ _ hj0 hj3 heq
      have hmem : p₁ i ∈ Fint := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_sdiff.mp (hp₂int j hj0 hj3)).2 (heq ▸ hmem)
    obtain ⟨cyc, hcyc, h1c, _⟩ := isSimpleCycle_of_two_paths (L₁ := ℓ - 3) (L₂ := 3) (ℓ := ℓ)
      (by omega) (by omega) (by omega) (by omega) hend_ne_a.symm hp₁ hp₂ hdisj
    have he1 : s(p₁ (⟨0, by omega⟩ : Fin (ℓ - 3)).castSucc, p₁ (⟨0, by omega⟩ : Fin (ℓ - 3)).succ) = s(a, b) := by
      simp [p₁]
    have he2 : s(p₁ (⟨1, by omega⟩ : Fin (ℓ - 3)).castSucc, p₁ (⟨1, by omega⟩ : Fin (ℓ - 3)).succ) = s(b, c) := by
      have h1 : Fin.cast (show ℓ - 3 + 1 = ℓ - 5 + 1 + 1 + 1 by omega)
          (⟨1, by omega⟩ : Fin (ℓ - 3)).castSucc = (0 : Fin (ℓ - 5 + 1 + 1)).succ := by
        ext; simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
      have h2 : Fin.cast (show ℓ - 3 + 1 = ℓ - 5 + 1 + 1 + 1 by omega)
          (⟨1, by omega⟩ : Fin (ℓ - 3)).succ = (0 : Fin (ℓ - 5 + 1)).succ.succ := by
        ext; simp only [Fin.val_cast, Fin.val_succ, Fin.val_zero]
      dsimp only [p₁]; rw [h1, h2]; simp only [Fin.cons_succ, Fin.cons_zero, hq.2.1]
    obtain ⟨k₁, hk₁⟩ := h1c ⟨0, by omega⟩
    obtain ⟨k₂, hk₂⟩ := h1c ⟨1, by omega⟩
    exact ⟨cyc, hcyc, ⟨k₁, hk₁.trans he1⟩, ⟨k₂, hk₂.trans he2⟩⟩
  -- Check whether `s(u₁, v₁)` and `s(u₂, v₂)` share an endpoint or are disjoint!
  by_cases hu12 : u₁ = u₂
  · subst hu12
    have hv12 : v₁ ≠ v₂ := fun h => hne (by rw [h])
    rw [Sym2.eq_swap (a := u₁) (b := v₁)]
    exact hadj_case v₁ u₁ v₂ hv₁U hu₁U hv₂U huv1.symm huv2 hv12
  · by_cases hv12 : v₁ = v₂
    · subst hv12
      rw [Sym2.eq_swap (a := u₂) (b := v₁)]
      exact hadj_case u₁ v₁ u₂ hu₁U hv₁U hu₂U huv1 huv2.symm hu12
    · by_cases hu1v2 : u₁ = v₂
      · subst hu1v2
        have hv1u2 : v₁ ≠ u₂ := fun h => hne (by rw [h, Sym2.eq_swap])
        rw [Sym2.eq_swap (a := u₁) (b := v₁), Sym2.eq_swap (a := u₂) (b := u₁)]
        exact hadj_case v₁ u₁ u₂ hv₁U hu₁U hu₂U huv1.symm huv2.symm hv1u2
      · by_cases hv1u2 : v₁ = u₂
        · subst hv1u2
          exact hadj_case u₁ v₁ v₂ hu₁U hv₁U hv₂U huv1 huv2 hu1v2
        · -- Disjoint edges `s(u₁, v₁)` and `s(u₂, v₂)`!
          -- Build path `v₁ - u₁ - p - u₂ - (greedy path q of len ℓ - 7 from v₂)` of length `ℓ - 3`,
          -- then close by a 3-edge path from `q_end` to `v₁` avoiding all vertices of `p₁`!
          let F0 : Finset V := {v₁, u₁, p, u₂}
          have hF0 : F0.card ≤ 4 :=
            (Finset.card_insert_le _ _).trans (by
              linarith [Finset.card_insert_le u₁ ({p, u₂} : Finset V), Finset.card_le_two (a := p) (b := u₂)])
          obtain ⟨q, hq, hqU, hqF⟩ := exists_greedy_path_avoiding G U F0 (ℓ - 7)
            (fun u hu => by have := hdeg u hu; omega) hv₂U
          have hq_no : ∀ z ∈ F0, ∀ i : Fin (ℓ - 7 + 1), q i ≠ z := by
            intro z hz i heq
            by_cases h0 : i = 0
            · subst h0; rw [hq.2.1] at heq
              simp only [F0, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact hv12 heq.symm
              · exact hu1v2 heq.symm
              · exact hv₂p heq
              · exact huv2.ne.symm heq
            · exact hqF i h0 (heq ▸ hz)
          have hpa := isSimplePath_cons huv2 hq (hq_no u₂ (by simp [F0]))
          have hpb := isSimplePath_cons hpu₂ hpa (fun i => Fin.cases hpu₂.ne.symm (hq_no p (by simp [F0])) i)
          have hpb_no_u1 : ∀ i : Fin (ℓ - 7 + 1 + 1 + 1),
              Fin.cons (α := fun _ => V) p (Fin.cons (α := fun _ => V) u₂ q) i ≠ u₁ := by
            intro i
            refine Fin.cases hpu₁.ne (fun i' => ?_) i
            refine Fin.cases (Ne.symm hu12) (hq_no u₁ (by simp [F0])) i'
          have hpc := isSimplePath_cons hpu₁.symm hpb hpb_no_u1
          have hpc_no_v1 : ∀ i : Fin (ℓ - 7 + 1 + 1 + 1 + 1),
              Fin.cons (α := fun _ => V) u₁ (Fin.cons (α := fun _ => V) p (Fin.cons (α := fun _ => V) u₂ q)) i ≠ v₁ := fun i =>
            Fin.cases huv1.ne (fun i' =>
              Fin.cases hv₁p.symm (fun i'' =>
                Fin.cases (Ne.symm hv1u2) (hq_no v₁ (by simp [F0])) i'') i') i
          have hpd := isSimplePath_cons huv1.symm hpc hpc_no_v1
          let p₁ : Fin (ℓ - 3 + 1) → V := fun i =>
            Fin.cons (α := fun _ => V) v₁
              (Fin.cons (α := fun _ => V) u₁
                (Fin.cons (α := fun _ => V) p (Fin.cons (α := fun _ => V) u₂ q)))
              (Fin.cast (show ℓ - 3 + 1 = ℓ - 7 + 1 + 1 + 1 + 1 + 1 by omega) i)
          have hp₁ : IsSimplePath G (ℓ - 3) v₁ (q (Fin.last (ℓ - 7))) p₁ := by
            refine ⟨hpd.1.comp (Fin.cast_injective _), ?_, ?_, ?_⟩
            · simp [p₁]
            · have hcast : Fin.cast (show ℓ - 3 + 1 = ℓ - 7 + 1 + 1 + 1 + 1 + 1 by omega)
                  (Fin.last (ℓ - 3)) = Fin.last (ℓ - 7 + 1 + 1 + 1 + 1) := by simp
              simp [p₁, hcast]
            · intro i
              have hc1 : Fin.cast (show ℓ - 3 + 1 = ℓ - 7 + 1 + 1 + 1 + 1 + 1 by omega) i.castSucc =
                  (Fin.cast (show ℓ - 3 = ℓ - 7 + 1 + 1 + 1 + 1 by omega) i).castSucc := by ext; simp
              have hc2 : Fin.cast (show ℓ - 3 + 1 = ℓ - 7 + 1 + 1 + 1 + 1 + 1 by omega) i.succ =
                  (Fin.cast (show ℓ - 3 = ℓ - 7 + 1 + 1 + 1 + 1 by omega) i).succ := by ext; simp
              dsimp only [p₁]; rw [hc1, hc2]; exact hpd.2.2.2 _
          let Fint : Finset V := Finset.univ.image p₁
          have hFint_card : Fint.card ≤ ℓ := (Finset.card_image_le).trans (by simp; omega)
          have hend_ne : q (Fin.last (ℓ - 7)) ≠ v₁ := hq_no v₁ (by simp [F0]) (Fin.last (ℓ - 7))
          obtain ⟨p₂, hp₂, hp₂int⟩ := h3path (q (Fin.last (ℓ - 7))) (hqU _) v₁ hv₁U hend_ne Fint hFint_card
          have hdisj : ∀ (i : Fin (ℓ - 3 + 1)) (j : Fin 4),
              i ≠ 0 → i ≠ Fin.last (ℓ - 3) → j ≠ 0 → j ≠ Fin.last 3 → p₁ i ≠ p₂ j := by
            intro i j _ _ hj0 hj3 heq
            have hmem : p₁ i ∈ Fint := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
            exact (Finset.mem_sdiff.mp (hp₂int j hj0 hj3)).2 (heq ▸ hmem)
          obtain ⟨cyc, hcyc, h1c, _⟩ := isSimpleCycle_of_two_paths (L₁ := ℓ - 3) (L₂ := 3) (ℓ := ℓ)
            (by omega) (by omega) (by omega) (by omega) hend_ne.symm hp₁ hp₂ hdisj
          have he1 : s(p₁ (⟨0, by omega⟩ : Fin (ℓ - 3)).castSucc, p₁ (⟨0, by omega⟩ : Fin (ℓ - 3)).succ) = s(u₁, v₁) := by
            simp [p₁, Sym2.eq_swap]
          have he2 : s(p₁ (⟨3, by omega⟩ : Fin (ℓ - 3)).castSucc, p₁ (⟨3, by omega⟩ : Fin (ℓ - 3)).succ) = s(u₂, v₂) := by
            have h3 : Fin.cast (show ℓ - 3 + 1 = ℓ - 7 + 1 + 1 + 1 + 1 + 1 by omega)
                (⟨3, by omega⟩ : Fin (ℓ - 3)).castSucc =
                (0 : Fin (ℓ - 7 + 1 + 1)).succ.succ.succ := by
              ext; simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
            have h4 : Fin.cast (show ℓ - 3 + 1 = ℓ - 7 + 1 + 1 + 1 + 1 + 1 by omega)
                (⟨3, by omega⟩ : Fin (ℓ - 3)).succ =
                (0 : Fin (ℓ - 7 + 1)).succ.succ.succ.succ := by
              ext; simp only [Fin.val_cast, Fin.val_succ, Fin.val_zero]
            dsimp only [p₁]; rw [h3, h4]; simp only [Fin.cons_succ, Fin.cons_zero, hq.2.1]
          obtain ⟨k₁, hk₁⟩ := h1c ⟨0, by omega⟩
          obtain ⟨k₂, hk₂⟩ := h1c ⟨3, by omega⟩
          exact ⟨cyc, hcyc, ⟨k₁, hk₁.trans he1⟩, ⟨k₂, hk₂.trans he2⟩⟩

/-- Exact cardinality identity for the star-neighborhood family `Fp`:
`Fp.card + e(G[W]) + W.card = ∑ u ∈ W, deg_U(u)`. -/
private lemma card_star_neighborhood_family (G : SimpleGraph V) (U : Finset V) {p : V} (hpU : p ∈ U) :
    let W := G.neighborFinset p ∩ U
    let Fp := (inducedEdgeFinset G U).filter (fun e => (∃ u ∈ W, u ∈ e) ∧ p ∉ e)
    Fp.card + (inducedEdgeFinset G W).card + W.card = ∑ u ∈ W, (G.neighborFinset u ∩ U).card := by
  intro W Fp
  have hWU : W ⊆ U := Finset.inter_subset_right
  have hp_not_W : p ∉ W := fun h => ((SimpleGraph.mem_neighborFinset G p p).mp (Finset.mem_inter.mp h).1).ne rfl
  have hp_UW : p ∈ U \ W := Finset.mem_sdiff.mpr ⟨hpU, hp_not_W⟩
  have hFp_eq : Fp = inducedEdgeFinset G W ∪ crossEdgeFinset G W ((U \ W).erase p) := by
    ext e
    simp only [Fp, inducedEdgeFinset, crossEdgeFinset, Finset.mem_union, Finset.mem_filter]
    induction e using Sym2.ind with
    | _ a b =>
        constructor
        · rintro ⟨⟨heG, heU⟩, ⟨u, huW, hue⟩, hpe⟩
          have haU := heU a (Sym2.mem_mk_left a b)
          have hbU := heU b (Sym2.mem_mk_right a b)
          have hap : a ≠ p := fun h => hpe (h ▸ Sym2.mem_mk_left a b)
          have hbp : b ≠ p := fun h => hpe (h ▸ Sym2.mem_mk_right a b)
          by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W
          · exact Or.inl ⟨heG, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
          · exact Or.inr ⟨heG, a, haW, b, Finset.mem_erase.mpr ⟨hbp, Finset.mem_sdiff.mpr ⟨hbU, hbW⟩⟩, rfl⟩
          · exact Or.inr ⟨heG, b, hbW, a, Finset.mem_erase.mpr ⟨hap, Finset.mem_sdiff.mpr ⟨haU, haW⟩⟩, Sym2.eq_swap⟩
          · rcases Sym2.mem_iff.mp hue with rfl | rfl <;> contradiction
        · rintro (⟨heG, hall⟩ | ⟨heG, x, hxW, y, hyUW, heq⟩)
          · refine ⟨⟨heG, fun z hz => hWU (hall z hz)⟩,
              ⟨a, hall a (Sym2.mem_mk_left a b), Sym2.mem_mk_left a b⟩,
              fun hp => hp_not_W (hall p hp)⟩
          · rw [Finset.mem_erase, Finset.mem_sdiff] at hyUW
            rw [heq] at heG ⊢
            refine ⟨⟨heG, fun z hz => by
              rcases Sym2.mem_iff.mp hz with rfl | rfl; exact hWU hxW; exact hyUW.2.1⟩,
              ⟨x, hxW, Sym2.mem_mk_left x y⟩, ?_⟩
            intro hp; rcases Sym2.mem_iff.mp hp with rfl | rfl
            · exact hp_not_W hxW
            · exact hyUW.1 rfl
  have hdisj_Fp : Disjoint (inducedEdgeFinset G W) (crossEdgeFinset G W ((U \ W).erase p)) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [inducedEdgeFinset, Finset.mem_filter] at h1
    rw [crossEdgeFinset, Finset.mem_filter] at h2
    rcases h2.2 with ⟨x, _, y, hy, rfl⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hy).2).2 (h1.2 y (Sym2.mem_mk_right x y))
  have hdisj_W : Disjoint W ((U \ W).erase p) :=
    Finset.disjoint_sdiff.mono_right (Finset.erase_subset _ _)
  rw [hFp_eq, Finset.card_union_of_disjoint hdisj_Fp, card_crossEdgeFinset G hdisj_W]
  -- Also `∑ u ∈ W, deg_U(u) = 2 * e(G[W]) + ∑ u ∈ W, deg_{U\W}(u)` and `deg_{U\W}(u) = deg_{(U\W).erase p}(u) + 1`!
  have hdeg_split : ∀ u ∈ W,
      (G.neighborFinset u ∩ U).card =
        (G.neighborFinset u ∩ W).card + (G.neighborFinset u ∩ ((U \ W).erase p)).card + 1 := by
    intro u huW
    have hpu : G.Adj u p := ((SimpleGraph.mem_neighborFinset G p u).mp (Finset.mem_inter.mp huW).1).symm
    have hpart : G.neighborFinset u ∩ U =
        (G.neighborFinset u ∩ W) ∪ (G.neighborFinset u ∩ ((U \ W).erase p)) ∪ {p} := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_erase, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨huv, hvU⟩
        by_cases hvp : v = p
        · exact Or.inr hvp
        · by_cases hvW : v ∈ W
          · exact Or.inl (Or.inl ⟨huv, hvW⟩)
          · exact Or.inl (Or.inr ⟨huv, hvp, hvU, hvW⟩)
      · rintro ((⟨huv, hvW⟩ | ⟨huv, _, hvU, _⟩) | rfl)
        · exact ⟨huv, hWU hvW⟩
        · exact ⟨huv, hvU⟩
        · exact ⟨hpu, hpU⟩
    have hd1 : Disjoint (G.neighborFinset u ∩ W) (G.neighborFinset u ∩ ((U \ W).erase p)) :=
      hdisj_W.mono Finset.inter_subset_right Finset.inter_subset_right
    have hd2 : Disjoint ((G.neighborFinset u ∩ W) ∪ (G.neighborFinset u ∩ ((U \ W).erase p))) {p} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union, not_or]
      exact ⟨fun h => hp_not_W (Finset.mem_inter.mp h).2, fun h => (Finset.mem_erase.mp (Finset.mem_inter.mp h).2).1 rfl⟩
    rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton]
  have hsum : ∑ u ∈ W, (G.neighborFinset u ∩ U).card =
      ∑ u ∈ W, (G.neighborFinset u ∩ W).card +
      ∑ u ∈ W, (G.neighborFinset u ∩ ((U \ W).erase p)).card + W.card := by
    rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp
  have h2W := sum_inducedDeg_eq_twice_card G W
  omega

/-- Case A of the three-edge path split (`PROOF.md` §2). -/
private lemma qual_stab_caseA {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    {ε δ h : ℝ} (hh_pos : 0 < h) (hh_leε : h ≤ ε / 100) (hδ_le_ε : δ ≤ ε / 16)
    (hh_le100 : h ≤ 1 / 100) (hhn : 1000 ≤ h * (n : ℝ)) (hn1000 : 1000 ≤ n)
    (hℓ7 : 7 ≤ ℓ) (hℓ_le_hn : (ℓ : ℝ) ≤ h * (n : ℝ))
    (hk_le : (maxCompatible G ℓ : ℝ) ≤ (1 / 8 + δ) * (n : ℝ) ^ 2)
    (hUcard_ge : (1 - h) * (n : ℝ) ≤ (U.card : ℝ))
    (hUdeg : ∀ u ∈ U, (U.card : ℝ) / 2 - h * (n : ℝ) ≤ ((G.neighborFinset u ∩ U).card : ℝ))
    (hU_e_le : ((inducedEdgeFinset G U).card : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 1)
    (h3p : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ F : Finset (Fin n), F.card ≤ ℓ →
      ∃ q : Fin 4 → Fin n, IsSimplePath G 3 x y q ∧
        (∀ i : Fin 4, i ≠ 0 → i ≠ Fin.last 3 → q i ∈ U \ F)) :
    (twoCliqueEditDist G : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hUle_n : U.card ≤ n := by simpa using Finset.card_le_univ U
  have hUle_r : (U.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hUle_n
  have hUne : U.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (U.card : ℝ) := by nlinarith only [hUcard_ge, hh_le100, hn_pos]
    exact_mod_cast this)
  obtain ⟨p, hpU, hpmin⟩ := Finset.exists_min_image U (fun u => (G.neighborFinset u ∩ U).card) hUne
  let W : Finset (Fin n) := G.neighborFinset p ∩ U
  have hWU : W ⊆ U := Finset.inter_subset_right
  have hdeg_gt : ∀ u ∈ U, ℓ + 4 < (G.neighborFinset u ∩ U).card := by
    intro u hu
    have : ((ℓ + 4 : ℕ) : ℝ) < ((G.neighborFinset u ∩ U).card : ℝ) := by
      have hu1 := hUdeg u hu
      have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      push_cast; nlinarith only [hu1, hUcard_ge, hh_le100, hℓ_le_hn, hn_r, hn_pos]
    exact_mod_cast this
  have hfam := star_neighborhood_compatible_family G U hℓ7 hdeg_gt h3p hpU
  dsimp only at hfam
  have hFp_id := card_star_neighborhood_family G U hpU
  dsimp only at hFp_id
  have hk_Fp_nat := card_le_maxCompatible hfam
  have hhn_nn : 0 ≤ h * (n : ℝ) := mul_nonneg (le_of_lt hh_pos) (le_of_lt hn_pos)
  have hW_lo : (1 / 2 - 2 * h) * (n : ℝ) ≤ (W.card : ℝ) := by
    have hp1 := hUdeg p hpU; dsimp only [W]; linarith only [hp1, hUcard_ge, hhn_nn]
  have hW_hi : (W.card : ℝ) ≤ (1 / 2 + 2 * h) * (n : ℝ) := by
    have hsum_ge : U.card * W.card ≤ 2 * (inducedEdgeFinset G U).card := by
      rw [← sum_inducedDeg_eq_twice_card G U]
      calc
        U.card * W.card = ∑ _u ∈ U, W.card := by simp
        _ ≤ ∑ u ∈ U, (G.neighborFinset u ∩ U).card := Finset.sum_le_sum fun u hu => hpmin u hu
    have hsr : (U.card : ℝ) * (W.card : ℝ) ≤ 2 * ((inducedEdgeFinset G U).card : ℝ) := by
      exact_mod_cast hsum_ge
    have hUW : ((1 - h) * (n : ℝ)) * (W.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 + 2 := by
      have h1 := mul_le_mul_of_nonneg_right hUcard_ge (Nat.cast_nonneg (α := ℝ) W.card)
      linarith only [h1, hsr, hU_e_le]
    have hcoeff : 1 / 2 + h ≤ (1 - h) * (1 / 2 + 2 * h) := by nlinarith only [hh_pos, hh_le100]
    have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
    have h2_lt : (2 : ℝ) ≤ h * (n : ℝ) ^ 2 := by
      have h1 : 1000 * (n : ℝ) ≤ h * (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hhn (le_of_lt hn_pos)
      nlinarith only [h1, hn_r]
    have hprod_le : ((1 - h) * (n : ℝ)) * (W.card : ℝ) ≤ ((1 - h) * (n : ℝ)) * ((1 / 2 + 2 * h) * (n : ℝ)) := by
      have hmul : (1 / 2 + h) * (n : ℝ) ^ 2 ≤ ((1 - h) * (1 / 2 + 2 * h)) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      have hid : ((1 - h) * (n : ℝ)) * ((1 / 2 + 2 * h) * (n : ℝ)) =
          ((1 - h) * (1 / 2 + 2 * h)) * (n : ℝ) ^ 2 := by ring
      linarith only [hUW, h2_lt, hmul, hid]
    exact le_of_mul_le_mul_left hprod_le (by nlinarith only [hh_le100, hn_pos])
  have hsumW_lo : (1 / 4 - 3 * h) * (n : ℝ) ^ 2 ≤
      (∑ u ∈ W, ((G.neighborFinset u ∩ U).card : ℝ)) := by
    have h1 : (W.card : ℝ) * ((1 / 2 - 2 * h) * (n : ℝ)) ≤
        ∑ u ∈ W, ((G.neighborFinset u ∩ U).card : ℝ) := by
      calc
        (W.card : ℝ) * ((1 / 2 - 2 * h) * (n : ℝ)) = ∑ _u ∈ W, ((1 / 2 - 2 * h) * (n : ℝ)) := by simp
        _ ≤ ∑ u ∈ W, ((G.neighborFinset u ∩ U).card : ℝ) := Finset.sum_le_sum fun u hu => by
            have hu1 := hUdeg u (hWU hu); linarith only [hu1, hUcard_ge, hhn_nn]
    have h2 : ((1 / 2 - 2 * h) * (n : ℝ)) * ((1 / 2 - 2 * h) * (n : ℝ)) ≤
        (W.card : ℝ) * ((1 / 2 - 2 * h) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hW_lo (by nlinarith only [hh_le100, hn_pos])
    have hcoeff : 1 / 4 - 3 * h ≤ (1 / 2 - 2 * h) * (1 / 2 - 2 * h) := by nlinarith only [hh_pos, sq_nonneg h]
    have h3 : (1 / 4 - 3 * h) * (n : ℝ) ^ 2 ≤ ((1 / 2 - 2 * h) * (n : ℝ)) * ((1 / 2 - 2 * h) * (n : ℝ)) := by
      have hid : ((1 / 2 - 2 * h) * (n : ℝ)) * ((1 / 2 - 2 * h) * (n : ℝ)) =
          ((1 / 2 - 2 * h) * (1 / 2 - 2 * h)) * (n : ℝ) ^ 2 := by ring
      rw [hid]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    linarith only [h1, h2, h3]
  have heW_lo : (1 / 8 - δ - 4 * h) * (n : ℝ) ^ 2 ≤ ((inducedEdgeFinset G W).card : ℝ) := by
    have hnat : ∑ u ∈ W, (G.neighborFinset u ∩ U).card ≤
        maxCompatible G ℓ + (inducedEdgeFinset G W).card + W.card := by
      dsimp only [W]; omega
    have hid_r : ∑ u ∈ W, ((G.neighborFinset u ∩ U).card : ℝ) ≤
        (maxCompatible G ℓ : ℝ) + ((inducedEdgeFinset G W).card : ℝ) + (W.card : ℝ) := by
      have hcast : ((∑ u ∈ W, (G.neighborFinset u ∩ U).card : ℕ) : ℝ) ≤
          ((maxCompatible G ℓ + (inducedEdgeFinset G W).card + W.card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa using hcast
    have hW_le_hn2 : (W.card : ℝ) ≤ h * (n : ℝ) ^ 2 := by
      have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      have h1 : (W.card : ℝ) ≤ (n : ℝ) := by nlinarith only [hW_hi, hh_le100, hn_pos]
      have h2 : (n : ℝ) ≤ h * (n : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hhn (le_of_lt hn_pos)
        nlinarith only [this, hn_pos]
      linarith only [h1, h2]
    linarith only [hid_r, hk_le, hsumW_lo, hW_le_hn2]
  have hUW_card : (U \ W).card = U.card - W.card := Finset.card_sdiff_of_subset hWU
  have hWleU : W.card ≤ U.card := Finset.card_le_card hWU
  have hUW_lo : (1 / 2 - 3 * h) * (n : ℝ) ≤ ((U \ W).card : ℝ) := by
    have h1 : ((U \ W).card : ℝ) = (U.card : ℝ) - (W.card : ℝ) := by
      rw [hUW_card, Nat.cast_sub hWleU]
    linarith only [h1, hUcard_ge, hW_hi]
  have hUW_hi : ((U \ W).card : ℝ) ≤ (1 / 2 + 2 * h) * (n : ℝ) := by
    have h1 : ((U \ W).card : ℝ) = (U.card : ℝ) - (W.card : ℝ) := by
      rw [hUW_card, Nat.cast_sub hWleU]
    linarith only [h1, hUle_r, hW_lo]
  have hsumUW_lo : (1 / 4 - 4 * h) * (n : ℝ) ^ 2 ≤
      ∑ v ∈ U \ W, ((G.neighborFinset v ∩ U).card : ℝ) := by
    have h1 : ((U \ W).card : ℝ) * ((1 / 2 - 2 * h) * (n : ℝ)) ≤
        ∑ v ∈ U \ W, ((G.neighborFinset v ∩ U).card : ℝ) := by
      calc
        ((U \ W).card : ℝ) * ((1 / 2 - 2 * h) * (n : ℝ)) =
            ∑ _v ∈ U \ W, ((1 / 2 - 2 * h) * (n : ℝ)) := by simp
        _ ≤ ∑ v ∈ U \ W, ((G.neighborFinset v ∩ U).card : ℝ) := Finset.sum_le_sum fun v hv => by
            have hv1 := hUdeg v (Finset.mem_sdiff.mp hv).1; linarith only [hv1, hUcard_ge, hhn_nn]
    have h2 : ((1 / 2 - 3 * h) * (n : ℝ)) * ((1 / 2 - 2 * h) * (n : ℝ)) ≤
        ((U \ W).card : ℝ) * ((1 / 2 - 2 * h) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hUW_lo (by nlinarith only [hh_le100, hn_pos])
    have hcoeff : 1 / 4 - 4 * h ≤ (1 / 2 - 3 * h) * (1 / 2 - 2 * h) := by nlinarith only [hh_pos, sq_nonneg h]
    have h3 : (1 / 4 - 4 * h) * (n : ℝ) ^ 2 ≤ ((1 / 2 - 3 * h) * (n : ℝ)) * ((1 / 2 - 2 * h) * (n : ℝ)) := by
      have hid : ((1 / 2 - 3 * h) * (n : ℝ)) * ((1 / 2 - 2 * h) * (n : ℝ)) =
          ((1 / 2 - 3 * h) * (1 / 2 - 2 * h)) * (n : ℝ) ^ 2 := by ring
      rw [hid]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    linarith only [h1, h2, h3]
  have hsum_tot : (∑ u ∈ W, ((G.neighborFinset u ∩ U).card : ℝ)) +
      (∑ v ∈ U \ W, ((G.neighborFinset v ∩ U).card : ℝ)) =
      2 * ((inducedEdgeFinset G U).card : ℝ) := by
    have h1 : ∑ u ∈ W, (G.neighborFinset u ∩ U).card +
        ∑ v ∈ U \ W, (G.neighborFinset v ∩ U).card =
        ∑ u ∈ U, (G.neighborFinset u ∩ U).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hWU]
    rw [sum_inducedDeg_eq_twice_card G U] at h1
    have h1r : ((∑ u ∈ W, (G.neighborFinset u ∩ U).card +
        ∑ v ∈ U \ W, (G.neighborFinset v ∩ U).card : ℕ) : ℝ) =
        ((2 * (inducedEdgeFinset G U).card : ℕ) : ℝ) := by exact_mod_cast h1
    simpa using h1r
  have hW_deg_id : ∑ u ∈ W, ((G.neighborFinset u ∩ U).card : ℝ) =
      2 * ((inducedEdgeFinset G W).card : ℝ) + ((crossEdgeFinset G W (U \ W)).card : ℝ) := by
    have h1 : ∀ u ∈ W, (G.neighborFinset u ∩ U).card =
        (G.neighborFinset u ∩ W).card + (G.neighborFinset u ∩ (U \ W)).card := by
      intro u _
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right)]
      congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hv : v ∈ W
      · simp [hv, hWU hv]
      · simp [hv]
    have h2 : ∑ u ∈ W, (G.neighborFinset u ∩ U).card =
        2 * (inducedEdgeFinset G W).card + (crossEdgeFinset G W (U \ W)).card := by
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
        sum_inducedDeg_eq_twice_card G W, card_crossEdgeFinset G Finset.disjoint_sdiff]
    have h2r : ((∑ u ∈ W, (G.neighborFinset u ∩ U).card : ℕ) : ℝ) =
        ((2 * (inducedEdgeFinset G W).card + (crossEdgeFinset G W (U \ W)).card : ℕ) : ℝ) := by
      exact_mod_cast h2
    simpa using h2r
  have hUW_deg_id : ∑ v ∈ U \ W, ((G.neighborFinset v ∩ U).card : ℝ) =
      2 * ((inducedEdgeFinset G (U \ W)).card : ℝ) + ((crossEdgeFinset G W (U \ W)).card : ℝ) := by
    have h1 : ∀ v ∈ U \ W, (G.neighborFinset v ∩ U).card =
        (G.neighborFinset v ∩ (U \ W)).card + (G.neighborFinset v ∩ W).card := by
      intro v _
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_sdiff.symm.mono Finset.inter_subset_right Finset.inter_subset_right)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hx : x ∈ W
      · simp [hx, hWU hx]
      · simp [hx]
    have h2 : ∑ v ∈ U \ W, (G.neighborFinset v ∩ U).card =
        2 * (inducedEdgeFinset G (U \ W)).card + (crossEdgeFinset G W (U \ W)).card := by
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
        sum_inducedDeg_eq_twice_card G (U \ W), ← card_crossEdgeFinset G Finset.disjoint_sdiff.symm,
        crossEdgeFinset_comm]
    have h2r : ((∑ v ∈ U \ W, (G.neighborFinset v ∩ U).card : ℕ) : ℝ) =
        ((2 * (inducedEdgeFinset G (U \ W)).card + (crossEdgeFinset G W (U \ W)).card : ℕ) : ℝ) := by
      exact_mod_cast h2
    simpa using h2r
  have hcross_hi : ((crossEdgeFinset G W (U \ W)).card : ℝ) ≤ (2 * δ + 13 * h) * (n : ℝ) ^ 2 := by
    have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
    have h2_le : (2 : ℝ) ≤ h * (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hhn (le_of_lt hn_pos)
      nlinarith only [this, hn_r]
    linarith only [hsum_tot, hW_deg_id, hsumUW_lo, heW_lo, hU_e_le, h2_le]
  have heUW_lo : (1 / 8 - δ - 9 * h) * (n : ℝ) ^ 2 ≤ ((inducedEdgeFinset G (U \ W)).card : ℝ) := by
    have hhn2_nn : (0 : ℝ) ≤ h * (n : ℝ) ^ 2 := mul_nonneg (le_of_lt hh_pos) (sq_nonneg _)
    linarith only [hUW_deg_id, hsumUW_lo, hcross_hi, hhn2_nn]
  have hed_le := editDist_of_subgraph_partition G hWU
  have hed_r : (twoCliqueEditDist G : ℝ) ≤
      (((W.card.choose 2 : ℕ) : ℝ) - ((inducedEdgeFinset G W).card : ℝ)) +
      ((((U \ W).card.choose 2 : ℕ) : ℝ) - ((inducedEdgeFinset G (U \ W)).card : ℝ)) +
      ((crossEdgeFinset G W (U \ W)).card : ℝ) + 2 * ((n : ℝ) - (U.card : ℝ)) * (n : ℝ) := by
    have h1 : twoCliqueEditDist G ≤ editDistToTwoCliques G W := twoCliqueEditDist_le G W
    have h2 : twoCliqueEditDist G ≤
        (W.card.choose 2 - (inducedEdgeFinset G W).card) +
        ((U \ W).card.choose 2 - (inducedEdgeFinset G (U \ W)).card) +
        (crossEdgeFinset G W (U \ W)).card + 2 * (n - U.card) * n := le_trans h1 hed_le
    have h2r : (twoCliqueEditDist G : ℝ) ≤
        ((W.card.choose 2 - (inducedEdgeFinset G W).card : ℕ) : ℝ) +
        (((U \ W).card.choose 2 - (inducedEdgeFinset G (U \ W)).card : ℕ) : ℝ) +
        ((crossEdgeFinset G W (U \ W)).card : ℝ) + 2 * ((n - U.card : ℕ) : ℝ) * (n : ℝ) := by
      exact_mod_cast h2
    rw [Nat.cast_sub (card_inducedEdgeFinset_le_choose G W),
      Nat.cast_sub (card_inducedEdgeFinset_le_choose G (U \ W)),
      Nat.cast_sub hUle_n] at h2r
    exact h2r
  rw [choose_two_cast, choose_two_cast] at hed_r
  have hchW : (W.card : ℝ) * ((W.card : ℝ) - 1) / 2 ≤ (1 / 8 + 2 * h) * (n : ℝ) ^ 2 := by
    have hsq : (W.card : ℝ) ^ 2 ≤ ((1 / 2 + 2 * h) * (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hW_hi 2
    have hcoeff : (1 / 2 + 2 * h) ^ 2 / 2 ≤ 1 / 8 + 2 * h := by nlinarith only [hh_pos, hh_le100]
    have h1 : ((1 / 2 + 2 * h) * (n : ℝ)) ^ 2 / 2 ≤ (1 / 8 + 2 * h) * (n : ℝ) ^ 2 := by
      rw [mul_pow, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    nlinarith only [hsq, h1, Nat.cast_nonneg (α := ℝ) W.card]
  have hchUW : ((U \ W).card : ℝ) * (((U \ W).card : ℝ) - 1) / 2 ≤ (1 / 8 + 2 * h) * (n : ℝ) ^ 2 := by
    have hsq : ((U \ W).card : ℝ) ^ 2 ≤ ((1 / 2 + 2 * h) * (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hUW_hi 2
    have hcoeff : (1 / 2 + 2 * h) ^ 2 / 2 ≤ 1 / 8 + 2 * h := by nlinarith only [hh_pos, hh_le100]
    have h1 : ((1 / 2 + 2 * h) * (n : ℝ)) ^ 2 / 2 ≤ (1 / 8 + 2 * h) * (n : ℝ) ^ 2 := by
      rw [mul_pow, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    nlinarith only [hsq, h1, Nat.cast_nonneg (α := ℝ) (U \ W).card]
  have hU_diff : 2 * ((n : ℝ) - (U.card : ℝ)) * (n : ℝ) ≤ 2 * h * (n : ℝ) ^ 2 := by
    have h1 : (n : ℝ) - (U.card : ℝ) ≤ h * (n : ℝ) := by linarith only [hUcard_ge]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
    linarith only [h2]
  have hcoeff_fin : (2 * δ + 13 * h) + (2 * h + 4 * h + δ) + (2 * h + 9 * h + δ) + 2 * h ≤ ε := by
    linarith only [hh_pos, hh_leε, hδ_le_ε]
  have hfin : ((2 * δ + 13 * h) + (2 * h + 4 * h + δ) + (2 * h + 9 * h + δ) + 2 * h) * (n : ℝ) ^ 2 ≤
      ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcoeff_fin (sq_nonneg _)
  linarith only [hed_r, hchW, hchUW, heW_lo, heUW_lo, hcross_hi, hU_diff, hfin]

/-- Case B of the three-edge path split (`PROOF.md` §2). -/
private lemma qual_stab_caseB {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    {ε δ h δ_bip : ℝ} (hh_pos : 0 < h) (hh_leε : h ≤ ε / 100) (hh_leδb : h ≤ δ_bip / 100)
    (hh_le100 : h ≤ 1 / 100) (hδ_le_96 : δ ≤ 1 / 96)
    (hhn : 1000 ≤ h * (n : ℝ)) (hn1000 : 1000 ≤ n)
    (hℓ_le_hn : (ℓ : ℝ) ≤ h * (n : ℝ))
    (hedge : G.edgeFinset.card = n ^ 2 / 4 + 1)
    (hk_le : (maxCompatible G ℓ : ℝ) ≤ (1 / 8 + δ) * (n : ℝ) ^ 2)
    (hUcard_ge : (1 - h) * (n : ℝ) ≤ (U.card : ℝ))
    (hUdeg : ∀ u ∈ U, (U.card : ℝ) / 2 - h * (n : ℝ) ≤ ((G.neighborFinset u ∩ U).card : ℝ))
    (hbip_inst : ∀ A : Finset (Fin n),
      (((inducedEdgeFinset G A).card + (inducedEdgeFinset G Aᶜ).card : ℕ) : ℝ) ≤ δ_bip * (n : ℝ) ^ 2 →
      (1 / 6 - 1 / 48) * (n : ℝ) ^ 2 ≤ (maxCompatible G ℓ : ℝ))
    (hno3_ex : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ∃ F : Finset (Fin n), F.card ≤ ℓ ∧
      ∀ q : Fin 4 → Fin n, IsSimplePath G 3 x y q →
        ¬ ∀ i : Fin 4, i ≠ 0 → i ≠ Fin.last 3 → q i ∈ U \ F) :
    (twoCliqueEditDist G : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hUle_n : U.card ≤ n := by simpa using Finset.card_le_univ U
  have hUle_r : (U.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hUle_n
  rcases hno3_ex with ⟨x, hxU, y, hyU, hxy, F, hFc, hno3⟩
  let A : Finset (Fin n) := ((G.neighborFinset x ∩ U) \ F).erase y
  let B : Finset (Fin n) := ((G.neighborFinset y ∩ U) \ F).erase x
  have hAU : A ⊆ U := (Finset.erase_subset _ _).trans (Finset.sdiff_subset.trans Finset.inter_subset_right)
  have hBU : B ⊆ U := (Finset.erase_subset _ _).trans (Finset.sdiff_subset.trans Finset.inter_subset_right)
  have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hab
    simp only [A, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha
    simp only [B, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb
    have hxa : x ≠ a := ha.2.1.1.ne
    have hxb : x ≠ b := hb.1.symm
    have hay : a ≠ y := ha.1
    have hby : b ≠ y := hb.2.1.1.ne.symm
    let q : Fin 4 → Fin n := ![x, a, b, y]
    have hq : IsSimplePath G 3 x y q := by
      refine ⟨?_, rfl, rfl, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [q] at hij ⊢
        · exact absurd hij hxa
        · exact absurd hij hxb
        · exact absurd hij hxy
        · exact absurd hij.symm hxa
        · exact absurd hij hab.ne
        · exact absurd hij hay
        · exact absurd hij.symm hxb
        · exact absurd hij.symm hab.ne
        · exact absurd hij hby
        · exact absurd hij.symm hxy
        · exact absurd hij.symm hay
        · exact absurd hij.symm hby
      · intro i; fin_cases i
        · exact ha.2.1.1
        · exact hab
        · exact hb.2.1.1.symm
    refine hno3 q hq fun i hi0 hi3 => ?_
    fin_cases i
    · exact absurd rfl hi0
    · exact Finset.mem_sdiff.mpr ⟨ha.2.1.2, ha.2.2⟩
    · exact Finset.mem_sdiff.mpr ⟨hb.2.1.2, hb.2.2⟩
    · exact absurd rfl hi3
  have hA_lo : (1 / 2 - 3 * h) * (n : ℝ) ≤ (A.card : ℝ) := by
    have h1 : (G.neighborFinset x ∩ U).card ≤ A.card + F.card + 1 := by
      have ha1 : (G.neighborFinset x ∩ U).card ≤ ((G.neighborFinset x ∩ U) \ F).card + F.card := by
        have := Finset.card_sdiff_add_card_inter (G.neighborFinset x ∩ U) F
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x ∩ U) (s₂ := F))
        omega
      have ha2 : ((G.neighborFinset x ∩ U) \ F).card ≤ A.card + 1 := by
        dsimp only [A]
        by_cases hm : y ∈ (G.neighborFinset x ∩ U) \ F
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      omega
    have h1r : ((G.neighborFinset x ∩ U).card : ℝ) ≤ (A.card : ℝ) + (F.card : ℝ) + 1 := by exact_mod_cast h1
    have hFc_r : (F.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hFc
    have hxu := hUdeg x hxU
    nlinarith only [h1r, hFc_r, hxu, hUcard_ge, hℓ_le_hn, hhn, hh_pos]
  have hB_lo : (1 / 2 - 3 * h) * (n : ℝ) ≤ (B.card : ℝ) := by
    have h1 : (G.neighborFinset y ∩ U).card ≤ B.card + F.card + 1 := by
      have hb1 : (G.neighborFinset y ∩ U).card ≤ ((G.neighborFinset y ∩ U) \ F).card + F.card := by
        have := Finset.card_sdiff_add_card_inter (G.neighborFinset y ∩ U) F
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset y ∩ U) (s₂ := F))
        omega
      have hb2 : ((G.neighborFinset y ∩ U) \ F).card ≤ B.card + 1 := by
        dsimp only [B]
        by_cases hm : x ∈ (G.neighborFinset y ∩ U) \ F
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      omega
    have h1r : ((G.neighborFinset y ∩ U).card : ℝ) ≤ (B.card : ℝ) + (F.card : ℝ) + 1 := by exact_mod_cast h1
    have hFc_r : (F.card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hFc
    have hyu := hUdeg y hyU
    nlinarith only [h1r, hFc_r, hyu, hUcard_ge, hℓ_le_hn, hhn, hh_pos]
  by_cases hAB_disj : Disjoint A B
  · have hAB_card : A.card + B.card ≤ U.card := by
      rw [← Finset.card_union_of_disjoint hAB_disj]
      exact Finset.card_le_card (Finset.union_subset hAU hBU)
    have hRem_le : ((U \ (A ∪ B)).card : ℝ) ≤ 6 * h * (n : ℝ) := by
      have h1 : (U \ (A ∪ B)).card = U.card - (A.card + B.card) := by
        rw [Finset.card_sdiff_of_subset (Finset.union_subset hAU hBU),
          Finset.card_union_of_disjoint hAB_disj]
      have h1r : ((U \ (A ∪ B)).card : ℝ) = (U.card : ℝ) - ((A.card : ℝ) + (B.card : ℝ)) := by
        rw [h1, Nat.cast_sub hAB_card]; push_cast; rfl
      linarith only [h1r, hUle_r, hA_lo, hB_lo]
    have hA_hi : (A.card : ℝ) ≤ (1 / 2 + 3 * h) * (n : ℝ) := by
      have h1r : (A.card : ℝ) + (B.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hAB_card
      linarith
    have hB_hi : (B.card : ℝ) ≤ (1 / 2 + 3 * h) * (n : ℝ) := by
      have h1r : (A.card : ℝ) + (B.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hAB_card
      linarith
    have hdegA : ∀ a ∈ A, ((G.neighborFinset a ∩ U).card : ℝ) - ((U \ (A ∪ B)).card : ℝ) ≤
        ((G.neighborFinset a ∩ A).card : ℝ) := by
      intro a ha
      have hsub : (G.neighborFinset a ∩ U) \ (G.neighborFinset a ∩ A) ⊆ U \ (A ∪ B) := by
        intro v hv
        rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
        refine Finset.mem_sdiff.mpr ⟨hv.1.2, ?_⟩
        rw [Finset.mem_union, not_or]
        exact ⟨fun hvA => hv.2 ⟨hv.1.1, hvA⟩,
          fun hvB => hnoAB a ha v hvB hv.1.1⟩
      have hle := Finset.card_le_card hsub
      have hsub' : G.neighborFinset a ∩ A ⊆ G.neighborFinset a ∩ U := Finset.inter_subset_inter_left hAU
      rw [Finset.card_sdiff_of_subset hsub'] at hle
      have hcl := Finset.card_le_card hsub'
      have hr : ((G.neighborFinset a ∩ U).card : ℝ) - ((G.neighborFinset a ∩ A).card : ℝ) ≤
          ((U \ (A ∪ B)).card : ℝ) := by rw [← Nat.cast_sub hcl]; exact_mod_cast hle
      linarith
    have hdegB : ∀ b ∈ B, ((G.neighborFinset b ∩ U).card : ℝ) - ((U \ (A ∪ B)).card : ℝ) ≤
        ((G.neighborFinset b ∩ B).card : ℝ) := by
      intro b hb
      have hsub : (G.neighborFinset b ∩ U) \ (G.neighborFinset b ∩ B) ⊆ U \ (A ∪ B) := by
        intro v hv
        rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
        refine Finset.mem_sdiff.mpr ⟨hv.1.2, ?_⟩
        rw [Finset.mem_union, not_or]
        exact ⟨fun hvA => hnoAB v hvA b hb hv.1.1.symm,
          fun hvB => hv.2 ⟨hv.1.1, hvB⟩⟩
      have hle := Finset.card_le_card hsub
      have hsub' : G.neighborFinset b ∩ B ⊆ G.neighborFinset b ∩ U := Finset.inter_subset_inter_left hBU
      rw [Finset.card_sdiff_of_subset hsub'] at hle
      have hcl := Finset.card_le_card hsub'
      have hr : ((G.neighborFinset b ∩ U).card : ℝ) - ((G.neighborFinset b ∩ B).card : ℝ) ≤
          ((U \ (A ∪ B)).card : ℝ) := by rw [← Nat.cast_sub hcl]; exact_mod_cast hle
      linarith
    have hhn_nn : 0 ≤ h * (n : ℝ) := mul_nonneg (le_of_lt hh_pos) (le_of_lt hn_pos)
    have heA_lo : (1 / 8 - 6 * h) * (n : ℝ) ^ 2 ≤ ((inducedEdgeFinset G A).card : ℝ) := by
      have hsum : (A.card : ℝ) * ((1 / 2 - 8 * h) * (n : ℝ)) ≤ 2 * ((inducedEdgeFinset G A).card : ℝ) := by
        have h2A : (∑ a ∈ A, ((G.neighborFinset a ∩ A).card : ℝ)) = 2 * ((inducedEdgeFinset G A).card : ℝ) := by
          have := sum_inducedDeg_eq_twice_card G A
          have hr : ((∑ a ∈ A, (G.neighborFinset a ∩ A).card : ℕ) : ℝ) =
              ((2 * (inducedEdgeFinset G A).card : ℕ) : ℝ) := by exact_mod_cast this
          simpa using hr
        rw [← h2A]
        calc
          (A.card : ℝ) * ((1 / 2 - 8 * h) * (n : ℝ)) = ∑ _a ∈ A, ((1 / 2 - 8 * h) * (n : ℝ)) := by simp
          _ ≤ ∑ a ∈ A, ((G.neighborFinset a ∩ A).card : ℝ) := Finset.sum_le_sum fun a ha => by
              have h1 := hUdeg a (hAU ha); have h2 := hdegA a ha
              linarith only [h1, h2, hUcard_ge, hRem_le, hhn_nn]
      have h1 : ((1 / 2 - 3 * h) * (n : ℝ)) * ((1 / 2 - 8 * h) * (n : ℝ)) ≤
          (A.card : ℝ) * ((1 / 2 - 8 * h) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hA_lo (by nlinarith only [hh_le100, hn_pos])
      have hcoeff : 1 / 4 - 12 * h ≤ (1 / 2 - 3 * h) * (1 / 2 - 8 * h) := by nlinarith only [hh_pos, sq_nonneg h]
      have h2 : (1 / 4 - 12 * h) * (n : ℝ) ^ 2 ≤ ((1 / 2 - 3 * h) * (n : ℝ)) * ((1 / 2 - 8 * h) * (n : ℝ)) := by
        have hid : ((1 / 2 - 3 * h) * (n : ℝ)) * ((1 / 2 - 8 * h) * (n : ℝ)) =
            ((1 / 2 - 3 * h) * (1 / 2 - 8 * h)) * (n : ℝ) ^ 2 := by ring
        rw [hid]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      linarith only [hsum, h1, h2]
    have heB_lo : (1 / 8 - 6 * h) * (n : ℝ) ^ 2 ≤ ((inducedEdgeFinset G B).card : ℝ) := by
      have hsum : (B.card : ℝ) * ((1 / 2 - 8 * h) * (n : ℝ)) ≤ 2 * ((inducedEdgeFinset G B).card : ℝ) := by
        have h2B : (∑ b ∈ B, ((G.neighborFinset b ∩ B).card : ℝ)) = 2 * ((inducedEdgeFinset G B).card : ℝ) := by
          have := sum_inducedDeg_eq_twice_card G B
          have hr : ((∑ b ∈ B, (G.neighborFinset b ∩ B).card : ℕ) : ℝ) =
              ((2 * (inducedEdgeFinset G B).card : ℕ) : ℝ) := by exact_mod_cast this
          simpa using hr
        rw [← h2B]
        calc
          (B.card : ℝ) * ((1 / 2 - 8 * h) * (n : ℝ)) = ∑ _b ∈ B, ((1 / 2 - 8 * h) * (n : ℝ)) := by simp
          _ ≤ ∑ b ∈ B, ((G.neighborFinset b ∩ B).card : ℝ) := Finset.sum_le_sum fun b hb => by
              have h1 := hUdeg b (hBU hb); have h2 := hdegB b hb
              linarith only [h1, h2, hUcard_ge, hRem_le, hhn_nn]
      have h1 : ((1 / 2 - 3 * h) * (n : ℝ)) * ((1 / 2 - 8 * h) * (n : ℝ)) ≤
          (B.card : ℝ) * ((1 / 2 - 8 * h) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hB_lo (by nlinarith only [hh_le100, hn_pos])
      have hcoeff : 1 / 4 - 12 * h ≤ (1 / 2 - 3 * h) * (1 / 2 - 8 * h) := by nlinarith only [hh_pos, sq_nonneg h]
      have h2 : (1 / 4 - 12 * h) * (n : ℝ) ^ 2 ≤ ((1 / 2 - 3 * h) * (n : ℝ)) * ((1 / 2 - 8 * h) * (n : ℝ)) := by
        have hid : ((1 / 2 - 3 * h) * (n : ℝ)) * ((1 / 2 - 8 * h) * (n : ℝ)) =
            ((1 / 2 - 3 * h) * (1 / 2 - 8 * h)) * (n : ℝ) ^ 2 := by ring
        rw [hid]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      linarith only [hsum, h1, h2]
    have hAB_le_n : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
    have hed := editDist_of_subgraph_partition G (U := A ∪ B) (W := A) Finset.subset_union_left
    have hdiff_AB : (A ∪ B) \ A = B := Finset.union_sdiff_cancel_left hAB_disj
    rw [hdiff_AB] at hed
    have hcross0 : (crossEdgeFinset G A B).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he; simp only [crossEdgeFinset, Finset.mem_filter] at he
      rcases he with ⟨heG, a, ha, b, hb, rfl⟩
      exact hnoAB a ha b hb (SimpleGraph.mem_edgeFinset.mp heG)
    rw [hcross0] at hed
    have hed_r : (twoCliqueEditDist G : ℝ) ≤
        (((A.card.choose 2 : ℕ) : ℝ) - ((inducedEdgeFinset G A).card : ℝ)) +
        (((B.card.choose 2 : ℕ) : ℝ) - ((inducedEdgeFinset G B).card : ℝ)) +
        2 * ((n : ℝ) - ((A ∪ B).card : ℝ)) * (n : ℝ) := by
      have h1 : twoCliqueEditDist G ≤ editDistToTwoCliques G A := twoCliqueEditDist_le G A
      have h2 : twoCliqueEditDist G ≤
          (A.card.choose 2 - (inducedEdgeFinset G A).card) +
          (B.card.choose 2 - (inducedEdgeFinset G B).card) + 2 * (n - (A ∪ B).card) * n := by omega
      have h2r : (twoCliqueEditDist G : ℝ) ≤
          ((A.card.choose 2 - (inducedEdgeFinset G A).card : ℕ) : ℝ) +
          ((B.card.choose 2 - (inducedEdgeFinset G B).card : ℕ) : ℝ) +
          2 * ((n - (A ∪ B).card : ℕ) : ℝ) * (n : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_sub (card_inducedEdgeFinset_le_choose G A),
        Nat.cast_sub (card_inducedEdgeFinset_le_choose G B),
        Nat.cast_sub hAB_le_n] at h2r
      exact h2r
    rw [choose_two_cast, choose_two_cast] at hed_r
    have hAUB_r : ((A ∪ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      rw [Finset.card_union_of_disjoint hAB_disj]; push_cast; rfl
    rw [hAUB_r] at hed_r
    have hchA : (A.card : ℝ) * ((A.card : ℝ) - 1) / 2 ≤ (1 / 8 + 2 * h) * (n : ℝ) ^ 2 := by
      have hsq : (A.card : ℝ) ^ 2 ≤ ((1 / 2 + 3 * h) * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hA_hi 2
      have hcoeff : (1 / 2 + 3 * h) ^ 2 / 2 ≤ 1 / 8 + 2 * h := by nlinarith only [hh_pos, hh_le100]
      have h1 : ((1 / 2 + 3 * h) * (n : ℝ)) ^ 2 / 2 ≤ (1 / 8 + 2 * h) * (n : ℝ) ^ 2 := by
        rw [mul_pow, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      nlinarith only [hsq, h1, Nat.cast_nonneg (α := ℝ) A.card]
    have hchB : (B.card : ℝ) * ((B.card : ℝ) - 1) / 2 ≤ (1 / 8 + 2 * h) * (n : ℝ) ^ 2 := by
      have hsq : (B.card : ℝ) ^ 2 ≤ ((1 / 2 + 3 * h) * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hB_hi 2
      have hcoeff : (1 / 2 + 3 * h) ^ 2 / 2 ≤ 1 / 8 + 2 * h := by nlinarith only [hh_pos, hh_le100]
      have h1 : ((1 / 2 + 3 * h) * (n : ℝ)) ^ 2 / 2 ≤ (1 / 8 + 2 * h) * (n : ℝ) ^ 2 := by
        rw [mul_pow, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      nlinarith only [hsq, h1, Nat.cast_nonneg (α := ℝ) B.card]
    have hdiff_n : 2 * ((n : ℝ) - ((A.card : ℝ) + (B.card : ℝ))) * (n : ℝ) ≤ 12 * h * (n : ℝ) ^ 2 := by
      have h1 : (n : ℝ) - ((A.card : ℝ) + (B.card : ℝ)) ≤ 6 * h * (n : ℝ) := by linarith only [hA_lo, hB_lo]
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
      linarith only [h2]
    have hfin : (28 * h) * (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hh_pos, hh_leε]) (sq_nonneg _)
    linarith only [hed_r, hchA, hchB, heA_lo, heB_lo, hdiff_n, hfin]
  · rw [Finset.not_disjoint_iff] at hAB_disj
    obtain ⟨w, hwA, hwB⟩ := hAB_disj
    have hAUB_hi : ((A ∪ B).card : ℝ) ≤ (1 / 2 + h) * (n : ℝ) := by
      have hdisj_w : Disjoint (G.neighborFinset w ∩ U) (A ∪ B) := by
        rw [Finset.disjoint_left]; intro v hv hvAB
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
        rw [Finset.mem_union] at hvAB
        rcases hvAB with hvA | hvB
        · exact hnoAB v hvA w hwB hv.1.symm
        · exact hnoAB w hwA v hvB hv.1
      have hcard_le : (G.neighborFinset w ∩ U).card + (A ∪ B).card ≤ U.card := by
        rw [← Finset.card_union_of_disjoint hdisj_w]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right (Finset.union_subset hAU hBU))
      have hcr : ((G.neighborFinset w ∩ U).card : ℝ) + ((A ∪ B).card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hcard_le
      have hw := hUdeg w (hAU hwA)
      linarith only [hcr, hw, hUle_r]
    have hAB_diff_le : ((A \ B).card : ℝ) ≤ 4 * h * (n : ℝ) := by
      have h1 : (A \ B).card + B.card = (A ∪ B).card := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
      have h1r : ((A \ B).card : ℝ) + (B.card : ℝ) = ((A ∪ B).card : ℝ) := by exact_mod_cast h1
      linarith
    have heA_le : ((inducedEdgeFinset G A).card : ℝ) ≤ (4 * h * (n : ℝ)) ^ 2 := by
      have hsub : inducedEdgeFinset G A ⊆ inducedEdgeFinset G (A \ B) := by
        intro e he; simp only [inducedEdgeFinset, Finset.mem_filter] at he ⊢
        refine ⟨he.1, fun z hz => Finset.mem_sdiff.mpr ⟨he.2 z hz, fun hzB => ?_⟩⟩
        induction e using Sym2.ind with
        | _ u v =>
            have huv := SimpleGraph.mem_edgeFinset.mp he.1
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact hnoAB v (he.2 v (Sym2.mem_mk_right _ _)) z hzB huv.symm
            · exact hnoAB u (he.2 u (Sym2.mem_mk_left _ _)) z hzB huv
      have hc : (inducedEdgeFinset G A).card ≤ (A \ B).card * (A \ B).card := by
        calc
          (inducedEdgeFinset G A).card ≤ (inducedEdgeFinset G (A \ B)).card := Finset.card_le_card hsub
          _ ≤ (A \ B).card.choose 2 := card_inducedEdgeFinset_le_choose G (A \ B)
          _ ≤ (A \ B).card * (A \ B).card := by
              rw [Nat.choose_two_right]
              exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have hcr : ((inducedEdgeFinset G A).card : ℝ) ≤ ((A \ B).card : ℝ) ^ 2 := by
        have : ((inducedEdgeFinset G A).card : ℝ) ≤ (((A \ B).card * (A \ B).card : ℕ) : ℝ) := by
          exact_mod_cast hc
        simpa [sq] using this
      nlinarith only [hcr, hAB_diff_le, Nat.cast_nonneg (α := ℝ) (A \ B).card, hh_pos, hn_pos]
    have hcross_A_lo : (1 / 4 - 4 * h) * (n : ℝ) ^ 2 ≤ ((crossEdgeFinset G A Aᶜ).card : ℝ) := by
      have hdeg_split : ∀ a ∈ A,
          (G.neighborFinset a ∩ U).card ≤
            (G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ Aᶜ).card := by
        intro a _
        rw [← Finset.card_union_of_disjoint
          (disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right)]
        apply Finset.card_le_card; intro v hv
        rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter, Finset.mem_compl]
        rw [Finset.mem_inter] at hv
        by_cases hvA : v ∈ A
        · exact Or.inl ⟨hv.1, hvA⟩
        · exact Or.inr ⟨hv.1, hvA⟩
      have hsum_nat : ∑ a ∈ A, (G.neighborFinset a ∩ U).card ≤
          2 * (inducedEdgeFinset G A).card + (crossEdgeFinset G A Aᶜ).card := by
        calc
          ∑ a ∈ A, (G.neighborFinset a ∩ U).card
              ≤ ∑ a ∈ A, ((G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ Aᶜ).card) :=
            Finset.sum_le_sum hdeg_split
          _ = ∑ a ∈ A, (G.neighborFinset a ∩ A).card + ∑ a ∈ A, (G.neighborFinset a ∩ Aᶜ).card :=
            Finset.sum_add_distrib
          _ = 2 * (inducedEdgeFinset G A).card + (crossEdgeFinset G A Aᶜ).card := by
            rw [sum_inducedDeg_eq_twice_card G A, card_crossEdgeFinset G disjoint_compl_right]
      have hsum_lo : (A.card : ℝ) * ((1 / 2 - 2 * h) * (n : ℝ)) ≤
          2 * ((inducedEdgeFinset G A).card : ℝ) + ((crossEdgeFinset G A Aᶜ).card : ℝ) := by
        have hsr : (∑ a ∈ A, ((G.neighborFinset a ∩ U).card : ℝ)) ≤
            2 * ((inducedEdgeFinset G A).card : ℝ) + ((crossEdgeFinset G A Aᶜ).card : ℝ) := by
          have : ((∑ a ∈ A, (G.neighborFinset a ∩ U).card : ℕ) : ℝ) ≤
              ((2 * (inducedEdgeFinset G A).card + (crossEdgeFinset G A Aᶜ).card : ℕ) : ℝ) := by
            exact_mod_cast hsum_nat
          simpa using this
        have h1 : (A.card : ℝ) * ((1 / 2 - 2 * h) * (n : ℝ)) ≤
            ∑ a ∈ A, ((G.neighborFinset a ∩ U).card : ℝ) := by
          have hhn_nn : 0 ≤ h * (n : ℝ) := mul_nonneg (le_of_lt hh_pos) (le_of_lt hn_pos)
          calc
            (A.card : ℝ) * ((1 / 2 - 2 * h) * (n : ℝ)) = ∑ _a ∈ A, ((1 / 2 - 2 * h) * (n : ℝ)) := by simp
            _ ≤ ∑ a ∈ A, ((G.neighborFinset a ∩ U).card : ℝ) := Finset.sum_le_sum fun a ha => by
                have h1 := hUdeg a (hAU ha); linarith only [h1, hUcard_ge, hhn_nn]
        linarith only [hsr, h1]
      have h1 : ((1 / 2 - 3 * h) * (n : ℝ)) * ((1 / 2 - 2 * h) * (n : ℝ)) ≤
          (A.card : ℝ) * ((1 / 2 - 2 * h) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hA_lo (by nlinarith only [hh_le100, hn_pos])
      have hcoeff : 1 / 4 - 4 * h ≤ (1 / 2 - 3 * h) * (1 / 2 - 2 * h) - 32 * h ^ 2 := by
        nlinarith only [hh_pos, hh_le100]
      have h2 : (1 / 4 - 4 * h) * (n : ℝ) ^ 2 ≤
          ((1 / 2 - 3 * h) * (n : ℝ)) * ((1 / 2 - 2 * h) * (n : ℝ)) - 2 * (4 * h * (n : ℝ)) ^ 2 := by
        have hid : ((1 / 2 - 3 * h) * (n : ℝ)) * ((1 / 2 - 2 * h) * (n : ℝ)) - 2 * (4 * h * (n : ℝ)) ^ 2 =
            ((1 / 2 - 3 * h) * (1 / 2 - 2 * h) - 32 * h ^ 2) * (n : ℝ) ^ 2 := by ring
        rw [hid]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      linarith only [hsum_lo, heA_le, h1, h2]
    have hint_le : (((inducedEdgeFinset G A).card + (inducedEdgeFinset G Aᶜ).card : ℕ) : ℝ) ≤
        δ_bip * (n : ℝ) ^ 2 := by
      have hpart := card_edgeFinset_cut_partition G A
      have hpr : (G.edgeFinset.card : ℝ) =
          (((inducedEdgeFinset G A).card + (inducedEdgeFinset G Aᶜ).card : ℕ) : ℝ) +
          ((crossEdgeFinset G A Aᶜ).card : ℝ) := by
        have : G.edgeFinset.card =
            ((inducedEdgeFinset G A).card + (inducedEdgeFinset G Aᶜ).card) +
            (crossEdgeFinset G A Aᶜ).card := by omega
        exact_mod_cast this
      have hG_le : (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 1 := by
        rw [hedge]
        have h2 : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le _ _
        have h2r : 4 * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2
        push_cast; linarith only [h2r]
      have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      have h1_le : (1 : ℝ) ≤ h * (n : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hhn (le_of_lt hn_pos)
        nlinarith only [this, hn_r]
      have h5h : 5 * h * (n : ℝ) ^ 2 ≤ δ_bip * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hh_pos, hh_leδb]) (sq_nonneg _)
      linarith only [hpr, hG_le, hcross_A_lo, h1_le, h5h]
    have hgap := hbip_inst A hint_le
    have h1 : (1 / 8 + δ) * (n : ℝ) ^ 2 ≤ (13 / 96) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hδ_le_96]) (sq_nonneg _)
    linarith only [hgap, hk_le, h1, sq_pos_of_pos hn_pos]

/-- **Unified Qualitative Stability Theorem (`PROOF.md` §2 + `EXACT.md` §2.2–2.3)**:
assuming `hclean : WalkToCycleCleaningProp`, for every `ε > 0`, there exist `δ > 0`, `c₀ > 0`,
and `n₀ : ℕ` such that for all `n ≥ n₀`, odd `ℓ` with `7 ≤ ℓ` and `(ℓ : ℝ) ≤ c₀ * n`,
and every `G : SimpleGraph (Fin n)` with `G.edgeFinset.card = n ^ 2 / 4 + 1` and
`(maxCompatible G ℓ : ℝ) ≤ (1 / 8 + δ) * n ^ 2`, we have `(twoCliqueEditDist G : ℝ) ≤ ε * n ^ 2`. -/
theorem unified_qualitative_stability_of_cleaning (hclean : WalkToCycleCleaningProp) :
    ∀ ε : ℝ, 0 < ε → ∃ (δ c₀ : ℝ) (n₀ : ℕ), 0 < δ ∧ 0 < c₀ ∧
      ∀ (n ℓ : ℕ) (G : SimpleGraph (Fin n)),
        n₀ ≤ n → 7 ≤ ℓ → Odd ℓ → (ℓ : ℝ) ≤ c₀ * (n : ℝ) →
        G.edgeFinset.card = n ^ 2 / 4 + 1 →
        (maxCompatible G ℓ : ℝ) ≤ (1 / 8 + δ) * (n : ℝ) ^ 2 →
        (twoCliqueEditDist G : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨δ_bip, c₀_bip, n₀_bip, hδ_bip_pos, hc₀_bip_pos, hbip⟩ :=
    nearly_bipartite_gap (η := (1 : ℝ) / 48) (by norm_num)
  let h : ℝ := min (1 / 100) (min (ε / 100) (δ_bip / 100))
  have hh_pos : 0 < h := by positivity
  have hh_le100 : h ≤ 1 / 100 := min_le_left _ _
  have hh_leε : h ≤ ε / 100 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hh_leδb : h ≤ δ_bip / 100 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨δ_var, c₀_var, n₀_var, hδ_var_pos, hc₀_var_pos, hvar_thm⟩ :=
    degree_variance_small hclean (v := h ^ 4 / 64) (by positivity)
  let δ : ℝ := min (1 / 96) (min δ_var (ε / 16))
  have hδ_pos : 0 < δ := by positivity
  let c₀ : ℝ := min (min c₀_bip c₀_var) h
  have hc₀_pos : 0 < c₀ := by positivity
  let n₀ : ℕ := max (max n₀_bip n₀_var) (max 1000 (Nat.ceil (1000 / h)))
  refine ⟨δ, c₀, n₀, hδ_pos, hc₀_pos, ?_⟩
  intro n ℓ G hn hℓ7 hℓodd hℓc₀ hedge hk_le
  have hn_bip : n₀_bip ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_var : n₀_var ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1000 : 1000 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnh : 1000 / h ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hhn : 1000 ≤ h * (n : ℝ) := by linarith [(div_le_iff₀ hh_pos).mp hnh]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc₀_le_bip : c₀ ≤ c₀_bip := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc₀_le_var : c₀ ≤ c₀_var := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc₀_le_h : c₀ ≤ h := min_le_right _ _
  have hℓ_le_hn : (ℓ : ℝ) ≤ h * (n : ℝ) :=
    le_trans hℓc₀ (mul_le_mul_of_nonneg_right hc₀_le_h (le_of_lt hn_pos))
  have hδ_le_96 : δ ≤ 1 / 96 := min_le_left _ _
  have hδ_le_var : δ ≤ δ_var := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_ε : δ ≤ ε / 16 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hvar : normDegVar G ≤ h ^ 4 / 64 :=
    hvar_thm n ℓ G hn_var hℓ7 hℓodd
      (le_trans hℓc₀ (mul_le_mul_of_nonneg_right hc₀_le_var (le_of_lt hn_pos))) hedge
      (le_trans hk_le (mul_le_mul_of_nonneg_right (by linarith only [hδ_le_var]) (sq_nonneg _)))
  obtain ⟨U, hUcard_ge, _, hUdeg⟩ :=
    min_degree_pruning_variance G hedge hh_pos (by linarith)
      (by have : (100 : ℝ) / h ≤ 1000 / h := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hh_pos)
          linarith only [this, hnh]) hvar
  have hU_e_le : ((inducedEdgeFinset G U).card : ℝ) ≤ (n : ℝ) ^ 2 / 4 + 1 := by
    have h1 : (inducedEdgeFinset G U).card ≤ G.edgeFinset.card :=
      Finset.card_le_card (fun e he => by simp only [inducedEdgeFinset, Finset.mem_filter] at he; exact he.1)
    rw [hedge] at h1
    have h2 : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le _ _
    have h1r : ((inducedEdgeFinset G U).card : ℝ) ≤ ((n ^ 2 / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2r : 4 * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2
    push_cast at h1r; linarith
  by_cases h3p : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ F : Finset (Fin n), F.card ≤ ℓ →
      ∃ q : Fin 4 → Fin n, IsSimplePath G 3 x y q ∧
        (∀ i : Fin 4, i ≠ 0 → i ≠ Fin.last 3 → q i ∈ U \ F)
  · exact qual_stab_caseA G U hh_pos hh_leε hδ_le_ε hh_le100 hhn hn1000 hℓ7 hℓ_le_hn
      hk_le hUcard_ge hUdeg hU_e_le h3p
  · push Not at h3p
    have h3p' : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ∃ F : Finset (Fin n), F.card ≤ ℓ ∧
        ∀ q : Fin 4 → Fin n, IsSimplePath G 3 x y q →
          ¬ ∀ i : Fin 4, i ≠ 0 → i ≠ Fin.last 3 → q i ∈ U \ F := by
      rcases h3p with ⟨x, hx, y, hy, hxy, F, hFc, hq⟩
      exact ⟨x, hx, y, hy, hxy, F, hFc, fun q hqp hall => by
        rcases hq q hqp with ⟨i, hi0, hi3, hnot⟩; exact hnot (hall i hi0 hi3)⟩
    exact qual_stab_caseB G U hh_pos hh_leε hh_leδb hh_le100 hδ_le_96 hhn hn1000 hℓ_le_hn
      hedge hk_le hUcard_ge hUdeg
      (fun A hint => hbip n ℓ G A hn_bip hℓ7 hℓodd
        (le_trans hℓc₀ (mul_le_mul_of_nonneg_right hc₀_le_bip (le_of_lt hn_pos)))
        (by rw [hedge]; omega) hint) h3p'

end QualitativeStability

end RainbowSevenCycle

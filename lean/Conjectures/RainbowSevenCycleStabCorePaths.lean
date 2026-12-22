import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Conjectures.RainbowSevenCycleBipartite
import Conjectures.RainbowSevenCycleQualStab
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
# Path builders, larger-part bound, dyadic threshold, and §§4–5 compatibility lemmas

Formalizes the graph-theoretic core of `PROOF.md` §§3–5 and `EXACT.md` §2.4 for ALL odd `7 ≤ ℓ`:
1. `isSimplePath_reverse`, `exists_core_path_strong_to_core`, `exists_core_path_strong`:
   paths of any length `L ≥ 2` (or `L ≥ 3`) inside a dense core `C` from strong terminals,
   avoiding any bounded set `Forb` of size `≤ 10`.
2. `larger_part_compatible_bound` (`PROOF.md` §3):
   in any partition `(A₀, A₀ᶜ)` with imbalance `d = |(|A₀| - n/2)|`,
   `maxCompatible G ℓ ≥ n²/8 + n d / 2 - 42 D - 2 n`.
3. `exists_dyadic_threshold` (`PROOF.md` §3):
   dyadic pigeonhole finding `τ = τ₀ / 2^k` (`0 ≤ k < K`) with `|R_τ| * τ * n ≤ (4 / K) * D`.
4. Retained families `retainedSide`, `retainedCross` (`FA, FB, T` of `PROOF.md` §4) and ALL
   compatibility / mate-exclusion lemmas of `PROOF.md` §§4–5 and `EXACT.md` §2.4:
   - `isCompatibleFamily_retainedSide` (`FA, FB` are `ℓ`-compatible)
   - `isCompatibleFamily_retainedCross` (`T` is `ℓ`-compatible)
   - `compatible_retainedCross_side` (`T` is compatible with every edge of `FA` and `FB`)
   - `compatible_L_side_internal_opp` (§5.1: `L`-to-`A` edge compatible with internal `B` edge)
   - `compatible_L_side_L_opp` (§5.2: `L`-to-`A` edge compatible with `L`-to-`B` edge)
   - `common_neighbors_le_one_of_incompat` (§5.3: incompatible `(L→A, P→B)` pair shares `≤ 1` neighbor in `B`).
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-! ## 1. Path reversal and strong-terminal core path builders (`PROOF.md` §4, `EXACT.md` §2.4) -/

section CorePaths

variable {V : Type*}

/-- Wrapper around `exists_common_neighbor_avoiding` with no `Finset.sdiff` in the return type,
so callers with any `[DecidableEq V]` instance incur zero instance mismatch. -/
lemma exists_common_neighbor_notMem (G : SimpleGraph V) (S F : Finset V) (u v : V)
    (hcard : S.card + F.card < (S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card) :
    ∃ w ∈ S, w ∉ F ∧ G.Adj u w ∧ G.Adj v w := by
  obtain ⟨w, hw, h1, h2⟩ := exists_common_neighbor_avoiding G S F u v hcard
  rw [Finset.mem_sdiff] at hw
  exact ⟨w, hw.1, hw.2, h1, h2⟩

/-- Wrapper around `exists_simple_path_in_core` with `p i ∈ C ∧ p i ∉ Forb` (no `DecidableEq` in type). -/
theorem exists_core_path_in_core (G : SimpleGraph V) (C Forb : Finset V) (Δ : ℕ)
    (hdense : ∀ z ∈ C, C.card ≤ (C.filter (G.Adj z)).card + Δ + 1)
    {k : ℕ} (hk : 2 ≤ k)
    (hsize : 2 * Δ + Forb.card + k + 2 < C.card)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ∃ p : Fin (k + 1) → V,
      IsSimplePath G k x y p ∧
      ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → p i ∈ C ∧ p i ∉ Forb := by
  obtain ⟨p, hp, hint⟩ := exists_simple_path_in_core G C Forb Δ hdense hk hsize hx hy hxy
  exact ⟨p, hp, fun i h0 hl => Finset.mem_sdiff.mp (hint i h0 hl)⟩

/-- Reversing a simple path of length `k` from `u` to `v` gives a simple path from `v` to `u`. -/
lemma isSimplePath_reverse {G : SimpleGraph V} {k : ℕ} {u v : V} {p : Fin (k + 1) → V}
    (hp : IsSimplePath G k u v p) :
    IsSimplePath G k v u (fun i => p i.rev) := by
  refine ⟨hp.1.comp Fin.rev_injective, ?_, ?_, ?_⟩
  · simp [hp.2.2.1]
  · simp [hp.2.1]
  · intro i
    have h1 : i.succ.rev = i.rev.castSucc := by ext; simp
    have h2 : i.castSucc.rev = i.rev.succ := by ext; simp; omega
    dsimp only
    rw [h1, h2]
    exact (hp.2.2.2 i.rev).symm

/-- `PROOF.md` §4 + `EXACT.md` §2.4 path observation (one terminal strong towards `C`, one in `C`):
any length `L ≥ 2` avoiding `Forb` (`Forb.card ≤ 12`). -/
theorem exists_core_path_strong_to_core (G : SimpleGraph V) (C Forb : Finset V) (Δ S_min : ℕ)
    (hdense : ∀ z ∈ C, C.card ≤ (C.filter (G.Adj z)).card + Δ + 1)
    (hSmin : Δ + 25 ≤ S_min)
    {L : ℕ} (hL2 : 2 ≤ L)
    (hForb : Forb.card ≤ 12)
    (hCsize : 2 * Δ + L + 25 < C.card)
    {x y : V} (hx : S_min ≤ (C.filter (G.Adj x)).card) (hy : y ∈ C) (hxy : x ≠ y) :
    ∃ p : Fin (L + 1) → V,
      IsSimplePath G L x y p ∧
      ∀ i : Fin (L + 1), i ≠ 0 → i ≠ Fin.last L → p i ∈ C ∧ p i ∉ Forb := by
  by_cases hL : L = 2
  · subst hL
    let F' : Finset V := insert x (insert y Forb)
    have hF' : F'.card ≤ Forb.card + 2 :=
      (Finset.card_insert_le _ _).trans (by linarith [Finset.card_insert_le y Forb])
    have hdy := hdense y hy
    obtain ⟨w, hwC, hwF', hxw, hyw⟩ := exists_common_neighbor_notMem G C F' x y (by omega)
    have hwx : w ≠ x := fun h => hwF' (by simp [F', h])
    have hwy : w ≠ y := fun h => hwF' (by simp [F', h])
    have hwF : w ∉ Forb := fun h => hwF' (by simp [F', h])
    let p : Fin 3 → V := ![x, w, y]
    refine ⟨p, ⟨?_, rfl, rfl, ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
      · exact absurd hij.symm hwx
      · exact absurd hij hxy
      · exact absurd hij hwx
      · exact absurd hij hwy
      · exact absurd hij.symm hxy
      · exact absurd hij.symm hwy
    · intro i; fin_cases i
      · exact hxw
      · exact hyw.symm
    · intro i hi0 hi2
      fin_cases i
      · exact absurd rfl hi0
      · exact ⟨hwC, hwF⟩
      · exact absurd rfl hi2
  · have hL3 : 3 ≤ L := by omega
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    let F' : Finset V := insert x (insert y Forb)
    have hF' : F'.card ≤ Forb.card + 2 :=
      (Finset.card_insert_le _ _).trans (by linarith [Finset.card_insert_le y Forb])
    have hne : ((C.filter (G.Adj x)) \ F').Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨x', hx'⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_filter] at hx'
    have hx'C : x' ∈ C := hx'.1.1
    have hxx' : G.Adj x x' := hx'.1.2
    have hx'x : x' ≠ x := fun h => hx'.2 (by simp [F', h])
    have hx'y : x' ≠ y := fun h => hx'.2 (by simp [F', h])
    have hx'F : x' ∉ Forb := fun h => hx'.2 (by simp [F', h])
    let Forb' : Finset V := insert x Forb
    have hForb' : Forb'.card ≤ Forb.card + 1 := Finset.card_insert_le _ _
    obtain ⟨q, hq, hqint⟩ := exists_core_path_in_core G C Forb' Δ hdense
      (k := m) (by omega) (by omega) hx'C hy hx'y
    have hq_no_x : ∀ i : Fin (m + 1), q i ≠ x := by
      intro i heq
      by_cases h0 : i = 0
      · subst h0; rw [hq.2.1] at heq; exact hx'x heq
      · by_cases hl : i = Fin.last m
        · subst hl; rw [hq.2.2.1] at heq; exact hxy heq.symm
        · exact (hqint i h0 hl).2 (heq ▸ Finset.mem_insert_self x Forb)
    refine ⟨Fin.cons (α := fun _ => V) x q, isSimplePath_cons hxx' hq hq_no_x, ?_⟩
    intro i hi0 hil
    revert hi0 hil
    refine Fin.cases (fun h _ => absurd rfl h) (fun i' _ hil => ?_) i
    simp only [Fin.cons_succ]
    by_cases hi'0 : i' = 0
    · subst hi'0; rw [hq.2.1]; exact ⟨hx'C, hx'F⟩
    · have hi'l : i' ≠ Fin.last m := fun h => hil (by subst h; rfl)
      have hm := hqint i' hi'0 hi'l
      exact ⟨hm.1, fun h => hm.2 (Finset.mem_insert_of_mem h)⟩

/-- `PROOF.md` §4 + `EXACT.md` §2.4 path observation (both terminals strong towards `C`):
any length `L ≥ 3` avoiding `Forb` (`Forb.card ≤ 11`). -/
theorem exists_core_path_strong (G : SimpleGraph V) (C Forb : Finset V) (Δ S_min : ℕ)
    (hdense : ∀ z ∈ C, C.card ≤ (C.filter (G.Adj z)).card + Δ + 1)
    (hSmin : Δ + 25 ≤ S_min)
    {L : ℕ} (hL3 : 3 ≤ L)
    (hForb : Forb.card ≤ 11)
    (hCsize : 2 * Δ + L + 25 < C.card)
    {x y : V} (hx : S_min ≤ (C.filter (G.Adj x)).card)
    (hy : S_min ≤ (C.filter (G.Adj y)).card) (hxy : x ≠ y) :
    ∃ p : Fin (L + 1) → V,
      IsSimplePath G L x y p ∧
      ∀ i : Fin (L + 1), i ≠ 0 → i ≠ Fin.last L → p i ∈ C ∧ p i ∉ Forb := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  let F' : Finset V := insert x (insert y Forb)
  have hF' : F'.card ≤ Forb.card + 2 :=
    (Finset.card_insert_le _ _).trans (by linarith [Finset.card_insert_le y Forb])
  have hne : ((C.filter (G.Adj x)) \ F').Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  obtain ⟨x', hx'⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_filter] at hx'
  have hx'C : x' ∈ C := hx'.1.1
  have hxx' : G.Adj x x' := hx'.1.2
  have hx'x : x' ≠ x := fun h => hx'.2 (by simp [F', h])
  have hx'y : x' ≠ y := fun h => hx'.2 (by simp [F', h])
  have hx'F : x' ∉ Forb := fun h => hx'.2 (by simp [F', h])
  let Forb' : Finset V := insert x Forb
  have hForb' : Forb'.card ≤ 12 := (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨q_rev, hq_rev, hq_rev_int⟩ := exists_core_path_strong_to_core G C Forb' Δ S_min
    hdense hSmin (L := m) (by omega) hForb' (by omega) hy hx'C hx'y.symm
  let q : Fin (m + 1) → V := fun i => q_rev i.rev
  have hq : IsSimplePath G m x' y q := isSimplePath_reverse hq_rev
  have hqint : ∀ i : Fin (m + 1), i ≠ 0 → i ≠ Fin.last m → q i ∈ C ∧ q i ∉ Forb' := by
    intro i hi0 hil
    have hr0 : i.rev ≠ 0 := fun h => hil (by have := congrArg Fin.rev h; simpa using this)
    have hrl : i.rev ≠ Fin.last m := fun h => hi0 (by have := congrArg Fin.rev h; simpa using this)
    exact hq_rev_int i.rev hr0 hrl
  have hq_no_x : ∀ i : Fin (m + 1), q i ≠ x := by
    intro i heq
    by_cases h0 : i = 0
    · subst h0; rw [hq.2.1] at heq; exact hx'x heq
    · by_cases hl : i = Fin.last m
      · subst hl; rw [hq.2.2.1] at heq; exact hxy heq.symm
      · exact (hqint i h0 hl).2 (heq ▸ Finset.mem_insert_self x Forb)
  refine ⟨Fin.cons (α := fun _ => V) x q, isSimplePath_cons hxx' hq hq_no_x, ?_⟩
  intro i hi0 hil
  revert hi0 hil
  refine Fin.cases (fun h _ => absurd rfl h) (fun i' _ hil => ?_) i
  simp only [Fin.cons_succ]
  by_cases hi'0 : i' = 0
  · subst hi'0; rw [hq.2.1]; exact ⟨hx'C, hx'F⟩
  · have hi'l : i' ≠ Fin.last m := fun h => hil (by subst h; rfl)
    have hm := hqint i' hi'0 hi'l
    exact ⟨hm.1, fun h => hm.2 (Finset.mem_insert_of_mem h)⟩

end CorePaths

/-! ## 2. Larger-part compatible family bound (`PROOF.md` §3 + `EXACT.md` §2.4) -/

section LargerPartBound

/-- In any dense set `C` where every vertex misses at most `Δ` others (`2 * Δ + ℓ + 10 < C.card`),
ALL edges inside `C` form an `ℓ`-compatible family (`7 ≤ ℓ`). -/
theorem isCompatibleFamily_dense_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) (Δ ℓ : ℕ)
    (hℓ7 : 7 ≤ ℓ)
    (hdense : ∀ z ∈ C, C.card ≤ (C.filter (G.Adj z)).card + Δ + 1)
    (hCsize : 2 * Δ + ℓ + 10 < C.card) :
    IsCompatibleFamily G ℓ (inducedEdgeFinset G C) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro e₁ h1 e₂ h2 hne
  simp only [inducedEdgeFinset, Finset.mem_filter] at h1 h2
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
        have he1 : G.Adj u₁ v₁ := SimpleGraph.mem_edgeFinset.mp h1.1
        have he2 : G.Adj u₂ v₂ := SimpleGraph.mem_edgeFinset.mp h2.1
        have hu1 : u₁ ∈ C := h1.2 u₁ (Sym2.mem_mk_left _ _)
        have hv1 : v₁ ∈ C := h1.2 v₁ (Sym2.mem_mk_right _ _)
        have hu2 : u₂ ∈ C := h2.2 u₂ (Sym2.mem_mk_left _ _)
        have hv2 : v₂ ∈ C := h2.2 v₂ (Sym2.mem_mk_right _ _)
        have hadj : ∀ (a b c : V), a ∈ C → b ∈ C → c ∈ C →
            G.Adj a b → G.Adj b c → a ≠ c → Compatible G ℓ s(a, b) s(b, c) := by
          intro a b c ha hb hc hab hbc hac
          obtain ⟨p, hp, hpint⟩ := exists_core_path_in_core G C {b} Δ hdense
            (k := ℓ - 2) (by omega) (by simp; omega) hc ha hac.symm
          refine compatible_of_adjacent_edges_path (by omega) hab hbc hac hp fun j => ?_
          by_cases h0 : j = 0
          · subst h0; rw [hp.2.1]; exact hbc.ne.symm
          · by_cases hl : j = Fin.last (ℓ - 2)
            · subst hl; rw [hp.2.2.1]; exact hab.ne
            · intro h; exact (hpint j h0 hl).2 (by simp [h])
        by_cases hu12 : u₁ = u₂
        · subst hu12
          have hv12 : v₁ ≠ v₂ := fun h => hne (by rw [h])
          rw [Sym2.eq_swap (a := u₁) (b := v₁)]
          exact hadj v₁ u₁ v₂ hv1 hu1 hv2 he1.symm he2 hv12
        · by_cases hv12 : v₁ = v₂
          · subst hv12
            rw [Sym2.eq_swap (a := u₂) (b := v₁)]
            exact hadj u₁ v₁ u₂ hu1 hv1 hu2 he1 he2.symm hu12
          · by_cases hu1v2 : u₁ = v₂
            · subst hu1v2
              have hv1u2 : v₁ ≠ u₂ := fun h => hne (by rw [h, Sym2.eq_swap])
              rw [Sym2.eq_swap (a := u₁) (b := v₁), Sym2.eq_swap (a := u₂) (b := u₁)]
              exact hadj v₁ u₁ u₂ hv1 hu1 hu2 he1.symm he2.symm hv1u2
            · by_cases hv1u2 : v₁ = u₂
              · subst hv1u2
                exact hadj u₁ v₁ v₂ hu1 hv1 hv2 he1 he2 hu1v2
              · -- Disjoint edges: length 2 from `v₁` to `u₂` avoiding `{u₁, v₂}`,
                -- length `ℓ - 4` from `v₂` to `u₁` avoiding `{v₁, u₂, p₁ 1}`!
                let F1 : Finset V := {u₁, v₂}
                have hF1 : F1.card ≤ 2 := Finset.card_le_two
                obtain ⟨p₁, hp₁, hp₁int⟩ := exists_core_path_in_core G C F1 Δ hdense
                  (k := 2) (by omega) (by omega) hv1 hu2 hv1u2
                let F2 : Finset V := {v₁, u₂, p₁ 1}
                have hF2 : F2.card ≤ 3 :=
                  (Finset.card_insert_le _ _).trans (by linarith [Finset.card_le_two (a := u₂) (b := p₁ 1)])
                obtain ⟨p₂, hp₂, hp₂int⟩ := exists_core_path_in_core G C F2 Δ hdense
                  (k := ℓ - 4) (by omega) (by omega) hv2 hu1 (Ne.symm hu1v2)
                refine compatible_of_disjoint_edges_paths (L₁ := 2) (L₂ := ℓ - 4) (ℓ := ℓ)
                  (by omega) (by omega) (by omega) he1 he2 hu12 hp₁ ?_ hp₂ ?_ ?_
                · intro i
                  fin_cases i
                  · change p₁ 0 ≠ u₁; rw [hp₁.2.1]; exact he1.ne.symm
                  · change p₁ 1 ≠ u₁; intro h; exact (hp₁int 1 (by decide) (by decide)).2 (by simp [F1, h])
                  · change p₁ (Fin.last 2) ≠ u₁; rw [hp₁.2.2.1]; exact Ne.symm hu12
                · intro j
                  by_cases h0 : j = 0
                  · subst h0; rw [hp₂.2.1]; exact he2.ne.symm
                  · by_cases hl : j = Fin.last (ℓ - 4)
                    · subst hl; rw [hp₂.2.2.1]; exact hu12
                    · intro h; exact (hp₂int j h0 hl).2 (by simp [F2, h])
                · intro i j heq
                  fin_cases i
                  · change p₁ 0 = p₂ j at heq; rw [hp₁.2.1] at heq
                    by_cases h0 : j = 0
                    · subst h0; rw [hp₂.2.1] at heq; exact hv12 heq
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
                    · subst h0; rw [hp₂.2.1] at heq; exact he2.ne heq
                    · by_cases hl : j = Fin.last (ℓ - 4)
                      · subst hl; rw [hp₂.2.2.1] at heq; exact hu12 heq.symm
                      · exact (hp₂int j h0 hl).2 (heq ▸ by simp [F2])

/-- **`PROOF.md` §3 + `EXACT.md` §2.4 Larger-Part Bound**:
for any partition `(A₀, A₀ᶜ)` with `editDistToTwoCliques G A₀ ≤ n²/10000`,
`n ≥ 400`, and `7 ≤ ℓ ≤ n/40`, we have
`n²/8 + n * |(|A₀| - n/2)| / 2 - 42 * D - 2 * n ≤ maxCompatible G ℓ`. -/
theorem larger_part_compatible_bound {n ℓ : ℕ} (G : SimpleGraph (Fin n)) (A₀ : Finset (Fin n))
    (hn : 400 ≤ n) (hℓ7 : 7 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (n : ℝ) / 40)
    (hD_small : (editDistToTwoCliques G A₀ : ℝ) ≤ (n : ℝ) ^ 2 / 10000) :
    (n : ℝ) ^ 2 / 8 + (n : ℝ) * |(A₀.card : ℝ) - (n : ℝ) / 2| / 2 -
      42 * (editDistToTwoCliques G A₀ : ℝ) - 2 * (n : ℝ) ≤ (maxCompatible G ℓ : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let P : Finset (Fin n) := if A₀ᶜ.card ≤ A₀.card then A₀ else A₀ᶜ
  have hP_card : (P.card : ℝ) = (n : ℝ) / 2 + |(A₀.card : ℝ) - (n : ℝ) / 2| := by
    have hsum : (A₀.card : ℝ) + (A₀ᶜ.card : ℝ) = (n : ℝ) := by
      have h1 : A₀.card + A₀ᶜ.card = n := by simp
      exact_mod_cast h1
    dsimp only [P]
    split_ifs with hle
    · have hge : (n : ℝ) / 2 ≤ (A₀.card : ℝ) := by
        have hr : (A₀ᶜ.card : ℝ) ≤ (A₀.card : ℝ) := by exact_mod_cast hle
        linarith
      rw [abs_of_nonneg (by linarith)]; linarith
    · push Not at hle
      have hlt : (A₀.card : ℝ) < (n : ℝ) / 2 := by
        have hr : (A₀.card : ℝ) < (A₀ᶜ.card : ℝ) := by exact_mod_cast hle
        linarith
      rw [abs_of_neg (by linarith)]; linarith
  have hP_miss_le_D : P.card.choose 2 - (inducedEdgeFinset G P).card ≤ editDistToTwoCliques G A₀ := by
    rw [stab_editDistToTwoCliques_eq G A₀]
    dsimp only [P]
    split_ifs <;> omega
  let Δ₀ : ℕ := n / 20
  let Bad : Finset (Fin n) := P.filter (fun u => (P.filter (G.Adj u)).card + Δ₀ + 1 < P.card)
  let P' : Finset (Fin n) := P \ Bad
  -- Bound `Bad.card * (Δ₀ + 1) ≤ 2 * (P.card.choose 2 - e(G[P])) ≤ 2 * D`
  have hBad_bound : Bad.card * (Δ₀ + 1) ≤ 2 * editDistToTwoCliques G A₀ := by
    have hsum_miss : ∑ u ∈ P, (P.card - 1 - (P.filter (G.Adj u)).card) =
        2 * (P.card.choose 2 - (inducedEdgeFinset G P).card) := by
      have hfilt_eq : ∀ u ∈ P, (P.filter (G.Adj u)).card = (G.neighborFinset u ∩ P).card := by
        intro u _; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
      have hdeg_le : ∀ u ∈ P, (G.neighborFinset u ∩ P).card ≤ P.card - 1 := by
        intro u hu
        have hsub : G.neighborFinset u ∩ P ⊆ P.erase u := by
          intro v hv; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
          exact Finset.mem_erase.mpr ⟨hv.1.ne.symm, hv.2⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hu] at h1; exact h1
      have h2ch : 2 * P.card.choose 2 = P.card * (P.card - 1) := by
        rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self P.card with ⟨r, hr⟩; omega
      have hadd : ∑ u ∈ P, (P.card - 1 - (P.filter (G.Adj u)).card) +
          ∑ u ∈ P, (G.neighborFinset u ∩ P).card = P.card * (P.card - 1) := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ u ∈ P, (P.card - 1 - (P.filter (G.Adj u)).card) + (G.neighborFinset u ∩ P).card =
            P.card - 1 := by
          intro u hu; rw [hfilt_eq u hu]; have := hdeg_le u hu; omega
        rw [Finset.sum_congr rfl hpt]; simp
      rw [sum_inducedDeg_eq_twice_card G P] at hadd
      have hle := card_inducedEdgeFinset_le_choose G P
      omega
    have h1 : Bad.card * (Δ₀ + 1) ≤ ∑ u ∈ Bad, (P.card - 1 - (P.filter (G.Adj u)).card) := by
      calc
        Bad.card * (Δ₀ + 1) = ∑ _u ∈ Bad, (Δ₀ + 1) := by simp
        _ ≤ ∑ u ∈ Bad, (P.card - 1 - (P.filter (G.Adj u)).card) := Finset.sum_le_sum fun u hu => by
            have := (Finset.mem_filter.mp hu).2; omega
    have h2 : ∑ u ∈ Bad, (P.card - 1 - (P.filter (G.Adj u)).card) ≤
        ∑ u ∈ P, (P.card - 1 - (P.filter (G.Adj u)).card) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have hBad_r : (Bad.card : ℝ) * (n : ℝ) ≤ 40 * (editDistToTwoCliques G A₀ : ℝ) := by
    have hΔ : (n : ℝ) / 20 < ((Δ₀ + 1 : ℕ) : ℝ) := by
      have hnat : n < 20 * (n / 20 + 1) := by omega
      have hr : (n : ℝ) < 20 * ((Δ₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have h1 : (Bad.card : ℝ) * ((Δ₀ + 1 : ℕ) : ℝ) ≤ 2 * (editDistToTwoCliques G A₀ : ℝ) := by
      exact_mod_cast hBad_bound
    have h2 : (Bad.card : ℝ) * ((n : ℝ) / 20) ≤ (Bad.card : ℝ) * ((Δ₀ + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hΔ) (Nat.cast_nonneg _)
    linarith
  -- Every vertex in `P'` misses at most `Δ₀` other vertices of `P'`!
  have hP'_dense : ∀ z ∈ P', P'.card ≤ (P'.filter (G.Adj z)).card + Δ₀ + 1 := by
    intro z hz
    simp only [P', Bad, Finset.mem_sdiff, Finset.mem_filter] at hz
    have hnot : P.card ≤ (P.filter (G.Adj z)).card + Δ₀ + 1 := by
      by_contra hlt; push Not at hlt; exact hz.2 ⟨hz.1, hlt⟩
    have hsub : P' \ P'.filter (G.Adj z) ⊆ P \ P.filter (G.Adj z) := by
      intro w hw; rw [Finset.mem_sdiff, Finset.mem_filter] at hw ⊢
      exact ⟨Finset.sdiff_subset hw.1, fun h => hw.2 ⟨hw.1, h.2⟩⟩
    have hle := Finset.card_le_card hsub
    have hcs1 : (P' \ P'.filter (G.Adj z)).card = P'.card - (P'.filter (G.Adj z)).card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hcs2 : (P \ P.filter (G.Adj z)).card = P.card - (P.filter (G.Adj z)).card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have h1 : (P'.filter (G.Adj z)).card ≤ P'.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (P.filter (G.Adj z)).card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hP'_size : 2 * Δ₀ + ℓ + 10 < P'.card := by
    have h1 : P.card = P'.card + Bad.card := by
      have hBad_sub : Bad ⊆ P := Finset.filter_subset _ _
      have hcs : P'.card = P.card - Bad.card := Finset.card_sdiff_of_subset hBad_sub
      have hle : Bad.card ≤ P.card := Finset.card_le_card hBad_sub
      omega
    have h1r : (P.card : ℝ) = (P'.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast h1
    have hBad_n : (Bad.card : ℝ) ≤ (n : ℝ) / 250 := by nlinarith
    have hΔ_le : (Δ₀ : ℝ) ≤ (n : ℝ) / 20 := by
      have : 20 * Δ₀ ≤ n := Nat.mul_div_le n 20
      have hr : 20 * (Δ₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hP_ge : (n : ℝ) / 2 ≤ (P.card : ℝ) := by linarith [abs_nonneg ((A₀.card : ℝ) - (n : ℝ) / 2)]
    have hn_r : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : ((2 * Δ₀ + ℓ + 10 : ℕ) : ℝ) < (P'.card : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hfam := isCompatibleFamily_dense_core G P' Δ₀ ℓ hℓ7 hP'_dense hP'_size
  have hk_ge : (inducedEdgeFinset G P').card ≤ maxCompatible G ℓ := card_le_maxCompatible hfam
  -- Edges lost by deleting `Bad` from `P` number at most `Bad.card * n`!
  have hloss : (inducedEdgeFinset G P).card ≤ (inducedEdgeFinset G P').card + Bad.card * n := by
    have hsub : inducedEdgeFinset G P \ inducedEdgeFinset G P' ⊆
        Bad.biUnion (fun u => P.image (fun v => s(u, v))) := by
      intro e he
      simp only [Finset.mem_sdiff, inducedEdgeFinset, Finset.mem_filter] at he
      induction e using Sym2.ind with
      | _ u v =>
          have huP := he.1.2 u (Sym2.mem_mk_left _ _)
          have hvP := he.1.2 v (Sym2.mem_mk_right _ _)
          have hor : u ∈ Bad ∨ v ∈ Bad := by
            by_contra hnor; push Not at hnor
            refine he.2 ⟨he.1.1, fun z hz => ?_⟩
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨huP, hnor.1⟩
            · exact Finset.mem_sdiff.mpr ⟨hvP, hnor.2⟩
          rcases hor with huB | hvB
          · exact Finset.mem_biUnion.mpr ⟨u, huB, Finset.mem_image.mpr ⟨v, hvP, rfl⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨v, hvB, Finset.mem_image.mpr ⟨u, huP, Sym2.eq_swap⟩⟩
    have hc : (inducedEdgeFinset G P \ inducedEdgeFinset G P').card ≤ Bad.card * n := by
      have hPle : P.card ≤ n := by simpa using Finset.card_le_univ P
      calc
        (inducedEdgeFinset G P \ inducedEdgeFinset G P').card
            ≤ (Bad.biUnion (fun u => P.image (fun v => s(u, v)))).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ Bad, (P.image (fun v => s(u, v))).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ Bad, P.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = Bad.card * P.card := by simp
        _ ≤ Bad.card * n := Nat.mul_le_mul_left _ hPle
    have hmono : inducedEdgeFinset G P' ⊆ inducedEdgeFinset G P := inducedEdgeFinset_mono Finset.sdiff_subset
    rw [Finset.card_sdiff_of_subset hmono] at hc
    omega
  have hk_r : ((P.card.choose 2 : ℕ) : ℝ) - (editDistToTwoCliques G A₀ : ℝ) -
      (Bad.card : ℝ) * (n : ℝ) ≤ (maxCompatible G ℓ : ℝ) := by
    have hnat : P.card.choose 2 ≤ maxCompatible G ℓ + editDistToTwoCliques G A₀ + Bad.card * n := by omega
    have hr : ((P.card.choose 2 : ℕ) : ℝ) ≤ (maxCompatible G ℓ : ℝ) +
        (editDistToTwoCliques G A₀ : ℝ) + (Bad.card : ℝ) * (n : ℝ) := by exact_mod_cast hnat
    linarith
  rw [choose_two_cast, hP_card] at hk_r
  have hd_le : |(A₀.card : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) / 2 := by
    rw [abs_le]
    have hAle : (A₀.card : ℝ) ≤ (n : ℝ) := by
      have : A₀.card ≤ n := by simpa using Finset.card_le_univ A₀
      exact_mod_cast this
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) A₀.card]
  nlinarith [sq_nonneg |(A₀.card : ℝ) - (n : ℝ) / 2|]

end LargerPartBound

/-! ## 3. Dyadic threshold selection (`PROOF.md` §3) -/

section DyadicThreshold

/-- **`PROOF.md` §3 Dyadic Threshold Selection**:
given a partition `(A₀, A₀ᶜ)`, integer `K ≥ 1`, and starting scale `τ₀ > 0`,
there exists `k < K` such that for `τ = τ₀ * (1/2)^k` and
`R = {x | τ * n < missOwn x}`, we have `|R| * τ * n ≤ (4 / K) * editDistToTwoCliques G A₀`. -/
theorem exists_dyadic_threshold {n : ℕ} (G : SimpleGraph (Fin n)) (A₀ : Finset (Fin n))
    (K : ℕ) (hK : 1 ≤ K) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    let missOwn : Fin n → ℕ := fun x =>
      if x ∈ A₀ then A₀.card - 1 - (G.neighborFinset x ∩ A₀).card
      else A₀ᶜ.card - 1 - (G.neighborFinset x ∩ A₀ᶜ).card
    ∃ k < K,
      let τ : ℝ := τ₀ * ((1 / 2 : ℝ) ^ k)
      let R : Finset (Fin n) := Finset.univ.filter (fun x => τ * (n : ℝ) < (missOwn x : ℝ))
      (R.card : ℝ) * τ * (n : ℝ) ≤ (4 / (K : ℝ)) * (editDistToTwoCliques G A₀ : ℝ) := by
  intro missOwn
  let t : ℕ → ℝ := fun k => τ₀ * ((1 / 2 : ℝ) ^ k) * (n : ℝ)
  let R : ℕ → Finset (Fin n) := fun k => Finset.univ.filter (fun x => t k < (missOwn x : ℝ))
  -- Step 1: For each `x`, `∑ k < K, (if t k < missOwn x then t k else 0) ≤ 2 * missOwn x`!
  have hpt : ∀ x : Fin n,
      ∑ k ∈ Finset.range K, (if t k < (missOwn x : ℝ) then t k else 0) ≤ 2 * (missOwn x : ℝ) := by
    intro x
    rw [← Finset.sum_filter]
    let Sx : Finset ℕ := (Finset.range K).filter (fun k => t k < (missOwn x : ℝ))
    by_cases hne : Sx.Nonempty
    · let k₀ := Sx.min' hne
      have hk₀_mem : k₀ ∈ Sx := Finset.min'_mem Sx hne
      have hk₀_lt : t k₀ < (missOwn x : ℝ) := (Finset.mem_filter.mp hk₀_mem).2
      have hsub : Sx ⊆ Finset.Ico k₀ K := by
        intro k hk
        rw [Finset.mem_Ico]
        exact ⟨Finset.min'_le Sx k hk, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩
      have hnn : ∀ k, 0 ≤ t k := fun k => by dsimp only [t]; positivity
      have hsum_ico : ∑ k ∈ Finset.Ico k₀ K, t k ≤ 2 * t k₀ := by
        have hk₀_le_K : k₀ ≤ K := le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1)
        have hbi : (Finset.range (K - k₀)).image (fun j => k₀ + j) = Finset.Ico k₀ K := by
          ext k; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
          exact ⟨fun ⟨j, hj, hkj⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨k - k₀, by omega, by omega⟩⟩
        rw [← hbi, Finset.sum_image (fun _ _ _ _ h => by omega)]
        have hfac : ∀ j ∈ Finset.range (K - k₀), t (k₀ + j) = t k₀ * ((1 / 2 : ℝ) ^ j) := by
          intro j _; dsimp only [t]; rw [pow_add]; ring
        rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
        have hgeom : ∑ j ∈ Finset.range (K - k₀), ((1 / 2 : ℝ) ^ j) ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hdiv : ((1 / 2 : ℝ) ^ (K - k₀) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (K - k₀) := by ring
          have hpow : 0 ≤ (1 / 2 : ℝ) ^ (K - k₀) := by positivity
          linarith
        nlinarith [hnn k₀]
      calc
        ∑ k ∈ Sx, t k ≤ ∑ k ∈ Finset.Ico k₀ K, t k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn k
        _ ≤ 2 * t k₀ := hsum_ico
        _ ≤ 2 * (missOwn x : ℝ) := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp only [Sx] at hne; rw [hne, Finset.sum_empty]; positivity
  -- Step 2: `∑ x, missOwn x ≤ 2 * editDistToTwoCliques G A₀`!
  have hsum_miss : ∑ x : Fin n, missOwn x ≤ 2 * editDistToTwoCliques G A₀ := by
    have hside : ∀ S : Finset (Fin n),
        ∑ x ∈ S, (S.card - 1 - (G.neighborFinset x ∩ S).card) =
          2 * (S.card.choose 2 - (inducedEdgeFinset G S).card) := by
      intro S
      have hdeg_le : ∀ x ∈ S, (G.neighborFinset x ∩ S).card ≤ S.card - 1 := by
        intro x hx
        have hsub : G.neighborFinset x ∩ S ⊆ S.erase x := by
          intro v hv; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
          exact Finset.mem_erase.mpr ⟨hv.1.ne.symm, hv.2⟩
        have h1 := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem hx] at h1
      have h2ch : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
        rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self S.card with ⟨r, hr⟩; omega
      have hadd : ∑ x ∈ S, (S.card - 1 - (G.neighborFinset x ∩ S).card) +
          ∑ x ∈ S, (G.neighborFinset x ∩ S).card = S.card * (S.card - 1) := by
        rw [← Finset.sum_add_distrib]
        have hpt' : ∀ x ∈ S, (S.card - 1 - (G.neighborFinset x ∩ S).card) +
            (G.neighborFinset x ∩ S).card = S.card - 1 := fun x hx => by have := hdeg_le x hx; omega
        rw [Finset.sum_congr rfl hpt']; simp
      rw [sum_inducedDeg_eq_twice_card G S] at hadd
      have hle := card_inducedEdgeFinset_le_choose G S
      omega
    have hsplit : ∑ x : Fin n, missOwn x = ∑ x ∈ A₀, missOwn x + ∑ x ∈ A₀ᶜ, missOwn x := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have sA : ∑ x ∈ A₀, missOwn x = ∑ x ∈ A₀, (A₀.card - 1 - (G.neighborFinset x ∩ A₀).card) :=
      Finset.sum_congr rfl fun x hx => by simp only [missOwn, hx, ↓reduceIte]
    have sB : ∑ x ∈ A₀ᶜ, missOwn x = ∑ x ∈ A₀ᶜ, (A₀ᶜ.card - 1 - (G.neighborFinset x ∩ A₀ᶜ).card) :=
      Finset.sum_congr rfl fun x hx => by
        have hxA : x ∉ A₀ := Finset.mem_compl.mp hx
        simp only [missOwn, hxA, ↓reduceIte]
    rw [hsplit, sA, sB, hside A₀, hside A₀ᶜ, stab_editDistToTwoCliques_eq G A₀]
    omega
  -- Step 3: Swap sums and take minimum over `k ∈ Finset.range K`!
  have hsum_K : ∑ k ∈ Finset.range K, ((R k).card : ℝ) * t k ≤
      4 * (editDistToTwoCliques G A₀ : ℝ) := by
    have hterm_eq : ∀ k ∈ Finset.range K,
        ((R k).card : ℝ) * t k = ∑ x : Fin n, (if t k < (missOwn x : ℝ) then t k else 0) := by
      intro k _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
    calc
      ∑ x : Fin n, ∑ k ∈ Finset.range K, (if t k < (missOwn x : ℝ) then t k else 0)
          ≤ ∑ x : Fin n, (2 * (missOwn x : ℝ)) := Finset.sum_le_sum fun x _ => hpt x
      _ = 2 * ((∑ x : Fin n, missOwn x : ℕ) : ℝ) := by rw [← Finset.mul_sum]; push_cast; rfl
      _ ≤ 4 * (editDistToTwoCliques G A₀ : ℝ) := by
          have hr : ((∑ x : Fin n, missOwn x : ℕ) : ℝ) ≤ 2 * (editDistToTwoCliques G A₀ : ℝ) := by
            exact_mod_cast hsum_miss
          linarith
  have hneK : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨k, hkmem, hkmin⟩ := Finset.exists_min_image (Finset.range K) (fun k => ((R k).card : ℝ) * t k) hneK
  have hkK : k < K := Finset.mem_range.mp hkmem
  refine ⟨k, hkK, ?_⟩
  have hmul : (K : ℝ) * (((R k).card : ℝ) * t k) ≤ 4 * (editDistToTwoCliques G A₀ : ℝ) := by
    calc
      (K : ℝ) * (((R k).card : ℝ) * t k) = ∑ _j ∈ Finset.range K, (((R k).card : ℝ) * t k) := by
        simp [Finset.card_range]
      _ ≤ ∑ j ∈ Finset.range K, (((R j).card : ℝ) * t j) := Finset.sum_le_sum fun j hj => hkmin j hj
      _ ≤ 4 * (editDistToTwoCliques G A₀ : ℝ) := hsum_K
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hdiv : ((R k).card : ℝ) * t k ≤ (4 / (K : ℝ)) * (editDistToTwoCliques G A₀ : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hKpos]; linarith
  simpa only [t, R, mul_assoc] using hdiv

end DyadicThreshold

end RainbowSevenCycle

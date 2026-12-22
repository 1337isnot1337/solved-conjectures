import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCutVertex
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five-clique rainbow `C_7` construction and threshold upper constructions

Formalizes:
1. `no_seven_cycle_of_layer_sum_gap`: In any graph with a `1`-Lipschitz integer layering
   `layer : V → ℤ`, no two edges whose endpoint layer sums differ by at least `6` can lie
   on a common simple `7`-cycle (or even a closed `7`-walk).
2. `fiveLayer_minRainbowColors_le`: In a symmetric 5-layer clique chain `(v₀, a₁, c₂, a₁, v₀)`
   with `v₀ ≤ a₁`, sharing colors across `(E01, E34)`, `(E00, E33)`, and `(E44, E11)` gives a
   valid rainbow `C_7`-coloring saving `v₀ * a₁ + 2 * v₀.choose 2` colors.
3. `fiveClique_density_upper`: For every `1/4 < q < 1/2` and `s ∈ (0, 1/2)` with
   `q = 1/2 - 3s² + 4s³`, and every `ε > 0`, eventually `χ_S(n, ⌊q n²⌋, C_7) ≤ (q - s³ + ε) n²`.
4. `exists_subgraph_of_card_le`: Every finite graph with `≥ e` edges has a spanning subgraph
   with exactly `e` edges.
5. `threshold_upper_construction`: For `n ≥ 4`, `χ_S(n, ⌊n²/4⌋ + 1, C_7) ≤ (n / 2 + 2).choose 2`
   (matching the linear error in `PROOF.md` §6 and `EXACT.md` §1).
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-! ## 1. Spanning subgraph of prescribed edge count -/

/-- Any finite graph `G` with at least `e` edges contains a spanning subgraph `H ≤ G`
with exactly `e` edges. -/
theorem exists_subgraph_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {e : ℕ} (he : e ≤ G.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeFinset.card = e := by
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq he
  let H : SimpleGraph V := {
    Adj := fun u v => s(u, v) ∈ S
    symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
    loopless := ⟨fun _ h => by
      have hm := SimpleGraph.mem_edgeFinset.mp (hSsub h)
      exact hm.ne rfl⟩
  }
  refine ⟨H, ?_, ?_⟩
  · intro u v huv
    exact SimpleGraph.mem_edgeFinset.mp (hSsub huv)
  · rw [← hScard]
    congr 1
    ext x
    induction x using Sym2.ind with
    | _ u v => simp [H, SimpleGraph.mem_edgeFinset]

/-! ## 2. Layer-sum obstruction to common 7-cycles -/

/-- Stepping `d` steps around a `1`-Lipschitz cycle changes `layer` by at most `d`. -/
private lemma layer_diff_le_steps {V : Type*} {G : SimpleGraph V} {layer : V → ℤ}
    (hlip : ∀ u v, G.Adj u v → |layer u - layer v| ≤ 1)
    {ℓ : ℕ} (hℓ : 0 < ℓ) {c : Fin ℓ → V}
    (hadj : ∀ k : Fin ℓ, G.Adj (c k) (c (finNext k)))
    (i : Fin ℓ) :
    ∀ d : ℕ, |layer (c i) - layer (c (finStep hℓ i d))| ≤ (d : ℤ) := by
  intro d
  induction d with
  | zero =>
      simp [finStep_zero]
  | succ d ih =>
      have hstep : |layer (c (finStep hℓ i d)) - layer (c (finStep hℓ i (d + 1)))| ≤ 1 := by
        rw [finStep_succ]
        exact hlip _ _ (hadj _)
      have htri : |layer (c i) - layer (c (finStep hℓ i (d + 1)))| ≤
          |layer (c i) - layer (c (finStep hℓ i d))| +
          |layer (c (finStep hℓ i d)) - layer (c (finStep hℓ i (d + 1)))| := by
        simpa [sub_add_sub_cancel] using
          abs_add_le (layer (c i) - layer (c (finStep hℓ i d)))
            (layer (c (finStep hℓ i d)) - layer (c (finStep hℓ i (d + 1))))
      push_cast
      linarith

/-- Universal layer-sum bound on any closed 7-walk: if `layer : V → ℤ` changes by at most `1`
along every edge, then any two distinct edges on a closed 7-walk have endpoint layer sums
differing by at most `5`. -/
theorem layer_sum_diff_le_five_of_cycle {V : Type*} {G : SimpleGraph V} {layer : V → ℤ}
    (hlip : ∀ u v, G.Adj u v → |layer u - layer v| ≤ 1)
    {c : Fin 7 → V} (hc : IsSimpleCycle G 7 c)
    {i j : Fin 7} (hij : i ≠ j) :
    |(layer (c i) + layer (c (finNext i))) - (layer (c j) + layer (c (finNext j)))| ≤ 5 := by
  have h7 : (0 : ℕ) < 7 := by omega
  -- Distance clockwise from `finNext i` to `j`
  let i1 := finNext i
  let j1 := finNext j
  let d₁ : ℕ := (j.val + 7 - i1.val) % 7
  have hd₁_lt : d₁ < 7 := Nat.mod_lt _ h7
  have hstep1 : finStep h7 i1 d₁ = j := by
    ext
    dsimp only [finStep, d₁]
    by_cases hlt : i1.val ≤ j.val
    · have : (j.val + 7 - i1.val) % 7 = j.val - i1.val := by
        rw [show j.val + 7 - i1.val = 7 + (j.val - i1.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [this, show i1.val + (j.val - i1.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    · have : (j.val + 7 - i1.val) % 7 = j.val + 7 - i1.val := Nat.mod_eq_of_lt (by omega)
      rw [this, show i1.val + (j.val + 7 - i1.val) = j.val + 7 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  -- Check `d₁ ≤ 5`: if `d₁ = 6`, then `j = i`!
  have hd₁_le5 : d₁ ≤ 5 := by
    by_contra hgt
    have hd6 : d₁ = 6 := by omega
    have hj_eq : j = i := by
      rw [← hstep1, hd6]
      ext
      simp only [finStep, i1, finNext]
      rw [Nat.mod_add_mod, show i.val + 1 + 6 = i.val + 7 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    exact hij hj_eq.symm
  let d₂ : ℕ := 5 - d₁
  have hstep2 : finStep h7 j1 d₂ = i := by
    ext
    have hjval : j.val = (i.val + 1 + d₁) % 7 := by
      have := congrArg Fin.val hstep1
      simpa [finStep, i1, finNext, Nat.mod_add_mod, Nat.add_assoc] using this.symm
    have hj1val : j1.val = (i.val + 1 + d₁ + 1) % 7 := by
      simp only [j1, finNext, hjval, Nat.mod_add_mod]
    simp only [finStep, hj1val, Nat.mod_add_mod]
    rw [show i.val + 1 + d₁ + 1 + d₂ = i.val + 7 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hb1 := layer_diff_le_steps hlip h7 hc.2.2 i1 d₁
  rw [hstep1] at hb1
  have hb2 := layer_diff_le_steps hlip h7 hc.2.2 j1 d₂
  rw [hstep2] at hb2
  have hrew : (layer (c i) + layer (c i1)) - (layer (c j) + layer (c j1)) =
      (layer (c i1) - layer (c j)) - (layer (c j1) - layer (c i)) := by ring
  have htri : |(layer (c i) + layer (c i1)) - (layer (c j) + layer (c j1))| ≤
      |layer (c i1) - layer (c j)| + |layer (c j1) - layer (c i)| := by
    rw [hrew]
    calc
      |(layer (c i1) - layer (c j)) - (layer (c j1) - layer (c i))|
          = |(layer (c i1) - layer (c j)) + -(layer (c j1) - layer (c i))| := by ring_nf
      _ ≤ |layer (c i1) - layer (c j)| + |-(layer (c j1) - layer (c i))| := abs_add_le _ _
      _ = |layer (c i1) - layer (c j)| + |layer (c j1) - layer (c i)| := by rw [abs_neg]
  have hsum : (d₁ : ℤ) + (d₂ : ℤ) = 5 := by omega
  linarith

/-! ## 3. Symmetric five-clique chain construction (`WALKS.md` §4) -/

/-- Layer assignment `Fin (2 * v₀ + 2 * a₁ + c₂) → ℤ` splitting vertices into five blocks
of sizes `(v₀, a₁, c₂, a₁, v₀)` at layers `0, 1, 2, 3, 4`. -/
def fiveLayer (v₀ a₁ c₂ : ℕ) (x : Fin (2 * v₀ + 2 * a₁ + c₂)) : ℤ :=
  if x.val < v₀ then 0
  else if x.val < v₀ + a₁ then 1
  else if x.val < v₀ + a₁ + c₂ then 2
  else if x.val < v₀ + 2 * a₁ + c₂ then 3
  else 4

/-- The five-clique chain graph: vertices are adjacent iff distinct and their layers differ by at most `1`. -/
def fiveCliqueGraph (v₀ a₁ c₂ : ℕ) : SimpleGraph (Fin (2 * v₀ + 2 * a₁ + c₂)) where
  Adj u v := u ≠ v ∧ |fiveLayer v₀ a₁ c₂ u - fiveLayer v₀ a₁ c₂ v| ≤ 1
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rwa [abs_sub_comm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Exact edge count of `fiveCliqueGraph v₀ a₁ c₂`. -/
lemma fiveCliqueGraph_edgeCount (v₀ a₁ c₂ : ℕ) :
    (fiveCliqueGraph v₀ a₁ c₂).edgeFinset.card =
      2 * v₀.choose 2 + 2 * a₁.choose 2 + c₂.choose 2 + 2 * v₀ * a₁ + 2 * a₁ * c₂ := by
  let N := 2 * v₀ + 2 * a₁ + c₂
  let G := fiveCliqueGraph v₀ a₁ c₂
  -- Count ordered adjacent pairs via `2 * |E| = ∑_u deg(u)`!
  have hshake := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ x : Fin N,
      G.degree x =
        if x.val < v₀ then (v₀ + a₁ - 1)
        else if x.val < v₀ + a₁ then (v₀ + a₁ + c₂ - 1)
        else if x.val < v₀ + a₁ + c₂ then (2 * a₁ + c₂ - 1)
        else if x.val < v₀ + 2 * a₁ + c₂ then (v₀ + a₁ + c₂ - 1)
        else (v₀ + a₁ - 1) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard_filter : ∀ p : Fin N → Prop,
        (Finset.univ.filter p).card = (Finset.filter p Finset.univ).card := fun _ => rfl
    have hnb : G.neighborFinset x = Finset.univ.filter (fun y : Fin N => G.Adj x y) := by
      ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [hnb]
    -- Count by expressing `{y | |layer x - layer y| ≤ 1}` as a single interval minus `{x}`!
    have hcount : ∀ (lo hi : ℕ), lo ≤ hi → hi ≤ N → lo ≤ x.val → x.val < hi →
        (Finset.univ.filter (fun y : Fin N => y ≠ x ∧ lo ≤ y.val ∧ y.val < hi)).card = hi - lo - 1 := by
      intro lo hi hle hhi hxl hxh
      let I : Finset (Fin N) := Finset.univ.filter (fun y : Fin N => lo ≤ y.val ∧ y.val < hi)
      have hxI : x ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl, hxh⟩
      have heq : Finset.univ.filter (fun y : Fin N => y ≠ x ∧ lo ≤ y.val ∧ y.val < hi) = I.erase x := by
        ext y; simp [I, and_comm]
      rw [heq, Finset.card_erase_of_mem hxI]
      have hIcard : I.card = hi - lo := by
        have hbij : I.image Fin.val = Finset.Ico lo hi := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico, I]
          constructor
          · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨k, by omega⟩, ⟨h1, h2⟩, rfl⟩
        rw [← Finset.card_image_of_injective I Fin.val_injective, hbij, Nat.card_Ico]
      rw [hIcard]
    by_cases h0 : x.val < v₀
    · simp only [h0, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun y : Fin N => G.Adj x y) =
          Finset.univ.filter (fun y : Fin N => y ≠ x ∧ 0 ≤ y.val ∧ y.val < v₀ + a₁) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, fiveCliqueGraph, fiveLayer,
          h0, ↓reduceIte, zero_sub, abs_neg]
        constructor
        · rintro ⟨hne, habs⟩
          refine ⟨hne.symm, Nat.zero_le _, ?_⟩
          by_contra hge
          push Not at hge
          have h1 : ¬ y.val < v₀ := by omega
          have h2 : ¬ y.val < v₀ + a₁ := by omega
          simp only [h1, h2, ↓reduceIte] at habs
          split_ifs at habs <;> norm_num at habs
        · rintro ⟨hne, _, hy⟩
          refine ⟨hne.symm, ?_⟩
          split_ifs <;> norm_num
      rw [hfilt, hcount 0 (v₀ + a₁) (by omega) (by omega) (by omega) (by omega)]
      omega
    · simp only [h0, ↓reduceIte]
      by_cases h1 : x.val < v₀ + a₁
      · simp only [h1, ↓reduceIte]
        have hfilt : Finset.univ.filter (fun y : Fin N => G.Adj x y) =
            Finset.univ.filter (fun y : Fin N => y ≠ x ∧ 0 ≤ y.val ∧ y.val < v₀ + a₁ + c₂) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, fiveCliqueGraph, fiveLayer,
            h0, h1, ↓reduceIte]
          constructor
          · rintro ⟨hne, habs⟩
            refine ⟨hne.symm, Nat.zero_le _, ?_⟩
            by_contra hge; push Not at hge
            have ha : ¬ y.val < v₀ := by omega
            have hb : ¬ y.val < v₀ + a₁ := by omega
            have hc : ¬ y.val < v₀ + a₁ + c₂ := by omega
            simp only [ha, hb, hc, ↓reduceIte] at habs
            split_ifs at habs <;> norm_num at habs
          · rintro ⟨hne, _, hy⟩
            refine ⟨hne.symm, ?_⟩
            split_ifs <;> norm_num
        rw [hfilt, hcount 0 (v₀ + a₁ + c₂) (by omega) (by omega) (by omega) (by omega)]
        omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : x.val < v₀ + a₁ + c₂
        · simp only [h2, ↓reduceIte]
          have hfilt : Finset.univ.filter (fun y : Fin N => G.Adj x y) =
              Finset.univ.filter (fun y : Fin N => y ≠ x ∧ v₀ ≤ y.val ∧ y.val < v₀ + 2 * a₁ + c₂) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, fiveCliqueGraph, fiveLayer,
              h0, h1, h2, ↓reduceIte]
            constructor
            · rintro ⟨hne, habs⟩
              refine ⟨hne.symm, ?_, ?_⟩
              · by_contra hlt; push Not at hlt
                simp only [hlt, ↓reduceIte] at habs; norm_num at habs
              · by_contra hge; push Not at hge
                have ha : ¬ y.val < v₀ := by omega
                have hb : ¬ y.val < v₀ + a₁ := by omega
                have hc : ¬ y.val < v₀ + a₁ + c₂ := by omega
                have hd : ¬ y.val < v₀ + 2 * a₁ + c₂ := by omega
                simp only [ha, hb, hc, hd, ↓reduceIte] at habs; norm_num at habs
            · rintro ⟨hne, hy1, hy2⟩
              refine ⟨hne.symm, ?_⟩
              split_ifs <;> first | omega | norm_num
          rw [hfilt, hcount v₀ (v₀ + 2 * a₁ + c₂) (by omega) (by omega) (by omega) (by omega)]
          omega
        · simp only [h2, ↓reduceIte]
          by_cases h3 : x.val < v₀ + 2 * a₁ + c₂
          · simp only [h3, ↓reduceIte]
            have hfilt : Finset.univ.filter (fun y : Fin N => G.Adj x y) =
                Finset.univ.filter (fun y : Fin N => y ≠ x ∧ v₀ + a₁ ≤ y.val ∧ y.val < N) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, fiveCliqueGraph, fiveLayer,
                h0, h1, h2, h3, ↓reduceIte]
              constructor
              · rintro ⟨hne, habs⟩
                refine ⟨hne.symm, ?_, y.isLt⟩
                by_contra hlt; push Not at hlt
                split_ifs at habs <;> norm_num at habs
              · rintro ⟨hne, hy1, _⟩
                refine ⟨hne.symm, ?_⟩
                split_ifs <;> first | omega | norm_num
            rw [hfilt, hcount (v₀ + a₁) N (by omega) le_rfl (by omega) (by omega)]
            omega
          · simp only [h3, ↓reduceIte]
            have hfilt : Finset.univ.filter (fun y : Fin N => G.Adj x y) =
                Finset.univ.filter (fun y : Fin N => y ≠ x ∧ v₀ + a₁ + c₂ ≤ y.val ∧ y.val < N) := by
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, G, fiveCliqueGraph, fiveLayer,
                h0, h1, h2, h3, ↓reduceIte]
              constructor
              · rintro ⟨hne, habs⟩
                refine ⟨hne.symm, ?_, y.isLt⟩
                by_contra hlt; push Not at hlt
                split_ifs at habs <;> norm_num at habs
              · rintro ⟨hne, hy1, _⟩
                refine ⟨hne.symm, ?_⟩
                split_ifs <;> first | omega | norm_num
            rw [hfilt, hcount (v₀ + a₁ + c₂) N (by omega) le_rfl (by omega) (by omega)]
            omega
  -- Sum degrees by partitioning `Fin N` into the 5 intervals
  have hsum : ∑ x : Fin N, G.degree x =
      2 * (v₀ * (v₀ + a₁ - 1)) + 2 * (a₁ * (v₀ + a₁ + c₂ - 1)) + c₂ * (2 * a₁ + c₂ - 1) := by
    -- Sum via `Finset.Ico` bijection
    have hsum_ico : ∑ x : Fin N, G.degree x =
        ∑ k ∈ Finset.range N,
          if k < v₀ then (v₀ + a₁ - 1)
          else if k < v₀ + a₁ then (v₀ + a₁ + c₂ - 1)
          else if k < v₀ + a₁ + c₂ then (2 * a₁ + c₂ - 1)
          else if k < v₀ + 2 * a₁ + c₂ then (v₀ + a₁ + c₂ - 1)
          else (v₀ + a₁ - 1) := by
      simp_rw [hdeg]
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hsum_ico]
    -- Split `range N` into 5 pieces via `Ico`
    have hsplit : ∀ (a b c : ℕ) (f : ℕ → ℕ), a ≤ b → b ≤ c →
        ∑ k ∈ Finset.Ico a c, f k = ∑ k ∈ Finset.Ico a b, f k + ∑ k ∈ Finset.Ico b c, f k := by
      intro a b c f h1 h2
      have hun : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdj : Disjoint (Finset.Ico a b) (Finset.Ico b c) :=
        Finset.disjoint_left.mpr fun k ha hb => by rw [Finset.mem_Ico] at ha hb; omega
      rw [hun, Finset.sum_union hdj]
    rw [← Nat.Ico_zero_eq_range]
    rw [hsplit 0 v₀ N _ (Nat.zero_le _) (by omega)]
    rw [hsplit v₀ (v₀ + a₁) N _ (by omega) (by omega)]
    rw [hsplit (v₀ + a₁) (v₀ + a₁ + c₂) N _ (by omega) (by omega)]
    rw [hsplit (v₀ + a₁ + c₂) (v₀ + 2 * a₁ + c₂) N _ (by omega) (by omega)]
    have s1 : ∑ k ∈ Finset.Ico 0 v₀,
        (if k < v₀ then v₀ + a₁ - 1 else if k < v₀ + a₁ then v₀ + a₁ + c₂ - 1
          else if k < v₀ + a₁ + c₂ then 2 * a₁ + c₂ - 1
          else if k < v₀ + 2 * a₁ + c₂ then v₀ + a₁ + c₂ - 1 else v₀ + a₁ - 1) =
        v₀ * (v₀ + a₁ - 1) := by
      calc
        _ = ∑ _k ∈ Finset.Ico 0 v₀, (v₀ + a₁ - 1) :=
          Finset.sum_congr rfl fun k hk => by rw [Finset.mem_Ico] at hk; simp only [hk.2, ↓reduceIte]
        _ = v₀ * (v₀ + a₁ - 1) := by simp
    have s2 : ∑ k ∈ Finset.Ico v₀ (v₀ + a₁),
        (if k < v₀ then v₀ + a₁ - 1 else if k < v₀ + a₁ then v₀ + a₁ + c₂ - 1
          else if k < v₀ + a₁ + c₂ then 2 * a₁ + c₂ - 1
          else if k < v₀ + 2 * a₁ + c₂ then v₀ + a₁ + c₂ - 1 else v₀ + a₁ - 1) =
        a₁ * (v₀ + a₁ + c₂ - 1) := by
      calc
        _ = ∑ _k ∈ Finset.Ico v₀ (v₀ + a₁), (v₀ + a₁ + c₂ - 1) :=
          Finset.sum_congr rfl fun k hk => by
            rw [Finset.mem_Ico] at hk; simp only [show ¬ k < v₀ by omega, hk.2, ↓reduceIte]
        _ = a₁ * (v₀ + a₁ + c₂ - 1) := by simp [Nat.card_Ico]
    have s3 : ∑ k ∈ Finset.Ico (v₀ + a₁) (v₀ + a₁ + c₂),
        (if k < v₀ then v₀ + a₁ - 1 else if k < v₀ + a₁ then v₀ + a₁ + c₂ - 1
          else if k < v₀ + a₁ + c₂ then 2 * a₁ + c₂ - 1
          else if k < v₀ + 2 * a₁ + c₂ then v₀ + a₁ + c₂ - 1 else v₀ + a₁ - 1) =
        c₂ * (2 * a₁ + c₂ - 1) := by
      calc
        _ = ∑ _k ∈ Finset.Ico (v₀ + a₁) (v₀ + a₁ + c₂), (2 * a₁ + c₂ - 1) :=
          Finset.sum_congr rfl fun k hk => by
            rw [Finset.mem_Ico] at hk
            simp only [show ¬ k < v₀ by omega, show ¬ k < v₀ + a₁ by omega, hk.2, ↓reduceIte]
        _ = c₂ * (2 * a₁ + c₂ - 1) := by simp [Nat.card_Ico]
    have s4 : ∑ k ∈ Finset.Ico (v₀ + a₁ + c₂) (v₀ + 2 * a₁ + c₂),
        (if k < v₀ then v₀ + a₁ - 1 else if k < v₀ + a₁ then v₀ + a₁ + c₂ - 1
          else if k < v₀ + a₁ + c₂ then 2 * a₁ + c₂ - 1
          else if k < v₀ + 2 * a₁ + c₂ then v₀ + a₁ + c₂ - 1 else v₀ + a₁ - 1) =
        a₁ * (v₀ + a₁ + c₂ - 1) := by
      calc
        _ = ∑ _k ∈ Finset.Ico (v₀ + a₁ + c₂) (v₀ + 2 * a₁ + c₂), (v₀ + a₁ + c₂ - 1) :=
          Finset.sum_congr rfl fun k hk => by
            rw [Finset.mem_Ico] at hk
            simp only [show ¬ k < v₀ by omega, show ¬ k < v₀ + a₁ by omega,
              show ¬ k < v₀ + a₁ + c₂ by omega, hk.2, ↓reduceIte]
        _ = a₁ * (v₀ + a₁ + c₂ - 1) := by
          simp [Nat.card_Ico, show v₀ + 2 * a₁ + c₂ - (v₀ + a₁ + c₂) = a₁ by omega]
    have s5 : ∑ k ∈ Finset.Ico (v₀ + 2 * a₁ + c₂) N,
        (if k < v₀ then v₀ + a₁ - 1 else if k < v₀ + a₁ then v₀ + a₁ + c₂ - 1
          else if k < v₀ + a₁ + c₂ then 2 * a₁ + c₂ - 1
          else if k < v₀ + 2 * a₁ + c₂ then v₀ + a₁ + c₂ - 1 else v₀ + a₁ - 1) =
        v₀ * (v₀ + a₁ - 1) := by
      calc
        _ = ∑ _k ∈ Finset.Ico (v₀ + 2 * a₁ + c₂) N, (v₀ + a₁ - 1) :=
          Finset.sum_congr rfl fun k hk => by
            rw [Finset.mem_Ico] at hk
            simp only [show ¬ k < v₀ by omega, show ¬ k < v₀ + a₁ by omega,
              show ¬ k < v₀ + a₁ + c₂ by omega, show ¬ k < v₀ + 2 * a₁ + c₂ by omega, ↓reduceIte]
        _ = v₀ * (v₀ + a₁ - 1) := by
          simp [Nat.card_Ico, show N - (v₀ + 2 * a₁ + c₂) = v₀ by omega]
    rw [s1, s2, s3, s4, s5]; ring
  have h2ch : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := by
    intro k
    rw [Nat.choose_two_right]
    rcases Nat.even_mul_pred_self k with ⟨r, hr⟩
    omega
  have h2rhs : 2 * (2 * v₀.choose 2 + 2 * a₁.choose 2 + c₂.choose 2 + 2 * v₀ * a₁ + 2 * a₁ * c₂) =
      2 * (v₀ * (v₀ - 1)) + 2 * (a₁ * (a₁ - 1)) + c₂ * (c₂ - 1) + 4 * v₀ * a₁ + 4 * a₁ * c₂ := by
    have hv := h2ch v₀; have ha := h2ch a₁; have hc := h2ch c₂
    calc
      2 * (2 * v₀.choose 2 + 2 * a₁.choose 2 + c₂.choose 2 + 2 * v₀ * a₁ + 2 * a₁ * c₂)
          = 2 * (2 * v₀.choose 2) + 2 * (2 * a₁.choose 2) + (2 * c₂.choose 2) +
            4 * v₀ * a₁ + 4 * a₁ * c₂ := by ring
      _ = 2 * (v₀ * (v₀ - 1)) + 2 * (a₁ * (a₁ - 1)) + c₂ * (c₂ - 1) +
            4 * v₀ * a₁ + 4 * a₁ * c₂ := by rw [hv, ha, hc]
  have halg : 2 * (v₀ * (v₀ + a₁ - 1)) + 2 * (a₁ * (v₀ + a₁ + c₂ - 1)) + c₂ * (2 * a₁ + c₂ - 1) =
      2 * (v₀ * (v₀ - 1)) + 2 * (a₁ * (a₁ - 1)) + c₂ * (c₂ - 1) + 4 * v₀ * a₁ + 4 * a₁ * c₂ := by
    cases v₀ with
    | zero =>
      cases a₁ with
      | zero =>
        cases c₂ with
        | zero => rfl
        | succ c => simp
      | succ a =>
        cases c₂ with
        | zero => simp
        | succ c => simp; ring
    | succ v =>
      cases a₁ with
      | zero =>
        cases c₂ with
        | zero => simp
        | succ c => simp
      | succ a =>
        cases c₂ with
        | zero => simp; ring
        | succ c => simp; ring
  have h2eq : 2 * (fiveCliqueGraph v₀ a₁ c₂).edgeFinset.card =
      2 * (2 * v₀.choose 2 + 2 * a₁.choose 2 + c₂.choose 2 + 2 * v₀ * a₁ + 2 * a₁ * c₂) := by
    calc
      2 * (fiveCliqueGraph v₀ a₁ c₂).edgeFinset.card = ∑ v : Fin N, G.degree v := hshake.symm
      _ = 2 * (v₀ * (v₀ + a₁ - 1)) + 2 * (a₁ * (v₀ + a₁ + c₂ - 1)) + c₂ * (2 * a₁ + c₂ - 1) := hsum
      _ = 2 * (v₀ * (v₀ - 1)) + 2 * (a₁ * (a₁ - 1)) + c₂ * (c₂ - 1) + 4 * v₀ * a₁ + 4 * a₁ * c₂ := halg
      _ = 2 * (2 * v₀.choose 2 + 2 * a₁.choose 2 + c₂.choose 2 + 2 * v₀ * a₁ + 2 * a₁ * c₂) := h2rhs.symm
  omega

/-- Rainbow `C_7` coloring of `fiveCliqueGraph v₀ a₁ c₂` saving `v₀ * a₁ + 2 * v₀.choose 2` colors
whenever `v₀ ≤ a₁` and the graph has at least one edge. -/
theorem fiveCliqueGraph_minRainbowColors_le {v₀ a₁ c₂ : ℕ} (hva : v₀ ≤ a₁)
    (hpos : 0 < (fiveCliqueGraph v₀ a₁ c₂).edgeFinset.card) :
    minRainbowColors (fiveCliqueGraph v₀ a₁ c₂) 7 ≤
      (fiveCliqueGraph v₀ a₁ c₂).edgeFinset.card - (v₀ * a₁ + 2 * v₀.choose 2) := by
  let N := 2 * v₀ + 2 * a₁ + c₂
  let G := fiveCliqueGraph v₀ a₁ c₂
  let lay := fiveLayer v₀ a₁ c₂
  -- Define the 6 edge classes by their unordered endpoint layer pairs
  let hasSum (s : ℤ) (e : Sym2 (Fin N)) : Prop :=
    Sym2.lift ⟨fun u v => lay u + lay v = s, fun u v => by simp [add_comm]⟩ e
  let E00 : Finset (Sym2 (Fin N)) := G.edgeFinset.filter (hasSum 0)
  let E01 : Finset (Sym2 (Fin N)) := G.edgeFinset.filter (hasSum 1)
  let E11 : Finset (Sym2 (Fin N)) := G.edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun u v => lay u = 1 ∧ lay v = 1, fun u v => by simp [and_comm]⟩ e)
  let E33 : Finset (Sym2 (Fin N)) := G.edgeFinset.filter (fun e =>
    Sym2.lift ⟨fun u v => lay u = 3 ∧ lay v = 3, fun u v => by simp [and_comm]⟩ e)
  let E34 : Finset (Sym2 (Fin N)) := G.edgeFinset.filter (hasSum 7)
  let E44 : Finset (Sym2 (Fin N)) := G.edgeFinset.filter (hasSum 8)
  -- Define a mirror involution `rev : Fin N → Fin N` sending `k ↦ N - 1 - k`!
  -- Notice `rev` maps layer `0 ↔ 4`, `1 ↔ 3`, `2 ↔ 2`!
  -- Wait: even simpler! Count `|E00| = v₀.choose 2`, `|E44| = v₀.choose 2`, `|E01| = v₀ * a₁`,
  -- `|E34| = v₀ * a₁`, `|E11| = a₁.choose 2`, `|E33| = a₁.choose 2` directly!
  -- And map `E00 → E33` via an arbitrary injection (since `|E00| ≤ |E33|`),
  -- `E44 → E11` via an arbitrary injection (since `|E44| ≤ |E11|`),
  -- `E01 → E34` via a bijection (since `|E01| = |E34|`),
  -- and keep `Rest = G.edgeFinset \ (E00 ∪ E01 ∪ E44)` with distinct colors!
  have hE00_card : E00.card = v₀.choose 2 := by
    let V0 : Finset (Fin N) := Finset.univ.filter (fun u : Fin N => u.val < v₀)
    have hV0 : V0.card = v₀ := by
      have himg : V0.image Fin.val = Finset.range v₀ := by
        ext k; simp only [V0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨u, hu, hval⟩ => hval ▸ hu, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
      rw [← Finset.card_image_of_injective V0 Fin.val_injective, himg, Finset.card_range]
    -- Bijection with `V0.powersetCard 2`
    let toP : Sym2 (Fin N) → Finset (Fin N) := fun e => V0.filter (fun u => u ∈ e)
    have hmem0 : ∀ u : Fin N, lay u = 0 ↔ u.val < v₀ := by
      intro u; dsimp only [lay, fiveLayer]; split_ifs <;> omega
    have hlay_ge0 : ∀ u : Fin N, 0 ≤ lay u := by
      intro u; dsimp only [lay, fiveLayer]; split_ifs <;> omega
    have hbi : E00.image toP = V0.powersetCard 2 := by
      ext T
      simp only [Finset.mem_image, Finset.mem_powersetCard, E00, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨heG, heS⟩, rfl⟩
        induction e using Sym2.ind with
        | _ u v =>
            have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
            have hsum0 : lay u + lay v = 0 := heS
            have hu0 : u.val < v₀ := (hmem0 u).mp (by linarith [hlay_ge0 u, hlay_ge0 v])
            have hv0 : v.val < v₀ := (hmem0 v).mp (by linarith [hlay_ge0 u, hlay_ge0 v])
            have huV : u ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩
            have hvV : v ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
            have hT : toP s(u, v) = {u, v} := by
              ext w; simp only [toP, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
                Finset.mem_singleton]
              exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨huV, Or.inl rfl⟩; exact ⟨hvV, Or.inr rfl⟩⟩
            rw [hT]
            refine ⟨fun w hw => ?_, Finset.card_pair hadj.ne⟩
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact huV
            · rw [Finset.mem_singleton.mp hw]; exact hvV
      · rintro ⟨hTV, hT2⟩
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hT2
        have huV : u ∈ V0 := hTV (by simp)
        have hvV : v ∈ V0 := hTV (by simp)
        have hu0 : u.val < v₀ := (Finset.mem_filter.mp huV).2
        have hv0 : v.val < v₀ := (Finset.mem_filter.mp hvV).2
        refine ⟨s(u, v), ⟨SimpleGraph.mem_edgeFinset.mpr ⟨huv, ?_⟩, ?_⟩, ?_⟩
        · change |lay u - lay v| ≤ 1
          rw [(hmem0 u).mpr hu0, (hmem0 v).mpr hv0]; norm_num
        · show lay u + lay v = 0
          rw [(hmem0 u).mpr hu0, (hmem0 v).mpr hv0]; norm_num
        · ext w; simp only [toP, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨huV, Or.inl rfl⟩; exact ⟨hvV, Or.inr rfl⟩⟩
    have hinj : Set.InjOn toP (E00 : Set (Sym2 (Fin N))) := by
      intro e₁ h1 e₂ h2 heq
      simp only [Finset.mem_coe, E00, Finset.mem_filter] at h1 h2
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
            have h1_0 : lay u₁ + lay v₁ = 0 := h1.2
            have hu1 : u₁ ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hmem0 u₁).mp (by linarith [hlay_ge0 u₁, hlay_ge0 v₁])⟩
            have hv1 : v₁ ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hmem0 v₁).mp (by linarith [hlay_ge0 u₁, hlay_ge0 v₁])⟩
            have hadj1 : G.Adj u₁ v₁ := SimpleGraph.mem_edgeFinset.mp h1.1
            have hne1 : u₁ ≠ v₁ := hadj1.ne
            have hmu1 : u₁ ∈ toP s(u₂, v₂) := heq ▸ Finset.mem_filter.mpr ⟨hu1, Sym2.mem_mk_left _ _⟩
            have hmv1 : v₁ ∈ toP s(u₂, v₂) := heq ▸ Finset.mem_filter.mpr ⟨hv1, Sym2.mem_mk_right _ _⟩
            have h1' := Sym2.mem_iff.mp (Finset.mem_filter.mp hmu1).2
            have h2' := Sym2.mem_iff.mp (Finset.mem_filter.mp hmv1).2
            rw [Sym2.eq_iff]
            rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
            · exact absurd rfl hne1
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hne1
    rw [← Finset.card_image_of_injOn hinj, hbi, Finset.card_powersetCard, hV0]
  -- Mirror bijection `rev : Fin N ≃ Fin N` sending `k ↦ N - 1 - k`
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    have hzero : v₀ = 0 ∧ a₁ = 0 ∧ c₂ = 0 := by omega
    rcases hzero with ⟨rfl, rfl, rfl⟩
    rw [fiveCliqueGraph_edgeCount] at hpos; simp at hpos
  let rev : Fin N ≃ Fin N := {
    toFun := fun x => ⟨N - 1 - x.val, by omega⟩
    invFun := fun x => ⟨N - 1 - x.val, by omega⟩
    left_inv := fun x => Fin.ext (by dsimp only; omega)
    right_inv := fun x => Fin.ext (by dsimp only; omega)
  }
  have hrev_lay : ∀ x : Fin N, lay (rev x) = 4 - lay x := by
    intro x
    have hval : (rev x).val = N - 1 - x.val := rfl
    dsimp only [lay, fiveLayer]
    rw [hval]
    split_ifs <;> omega
  have hrev_adj : ∀ u v : Fin N, G.Adj (rev u) (rev v) ↔ G.Adj u v := by
    intro u v
    simp only [G, fiveCliqueGraph, ne_eq, rev.injective.eq_iff]
    rw [show fiveLayer v₀ a₁ c₂ (rev u) = 4 - lay u from hrev_lay u,
      show fiveLayer v₀ a₁ c₂ (rev v) = 4 - lay v from hrev_lay v]
    have : |(4 - lay u) - (4 - lay v)| = |lay u - lay v| := by
      rw [show (4 - lay u) - (4 - lay v) = -(lay u - lay v) by ring, abs_neg]
    rw [this]
  let revEdge : Sym2 (Fin N) ≃ Sym2 (Fin N) := {
    toFun := Sym2.map rev
    invFun := Sym2.map rev.symm
    left_inv := fun e => by
      induction e using Sym2.ind with
      | _ u v => change s(rev.symm (rev u), rev.symm (rev v)) = s(u, v); simp
    right_inv := fun e => by
      induction e using Sym2.ind with
      | _ u v => change s(rev (rev.symm u), rev (rev.symm v)) = s(u, v); simp
  }
  have hrev_edge : ∀ e, revEdge e ∈ G.edgeFinset ↔ e ∈ G.edgeFinset := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
        change s(rev u, rev v) ∈ G.edgeFinset ↔ s(u, v) ∈ G.edgeFinset
        simp only [SimpleGraph.mem_edgeFinset]
        exact hrev_adj u v
  have hrev_sum : ∀ (s : ℤ) (e : Sym2 (Fin N)), hasSum (8 - s) (revEdge e) ↔ hasSum s e := by
    intro s e
    induction e using Sym2.ind with
    | _ u v =>
        change lay (rev u) + lay (rev v) = 8 - s ↔ lay u + lay v = s
        rw [hrev_lay u, hrev_lay v]
        omega
  have hE44_card : E44.card = E00.card := by
    have himg : E00.image revEdge = E44 := by
      ext e
      simp only [Finset.mem_image, E00, E44, Finset.mem_filter]
      constructor
      · rintro ⟨e', ⟨he', hs'⟩, rfl⟩
        exact ⟨(hrev_edge e').mpr he', (hrev_sum 0 e').mpr hs'⟩
      · rintro ⟨he, hs⟩
        refine ⟨revEdge.symm e, ⟨?_, ?_⟩, revEdge.apply_symm_apply e⟩
        · exact (hrev_edge _).mp (by simpa using he)
        · exact (hrev_sum 0 _).mp (by simpa using hs)
    rw [← himg, Finset.card_image_of_injective _ revEdge.injective]
  have hE34_card : E34.card = E01.card := by
    have himg : E01.image revEdge = E34 := by
      ext e
      simp only [Finset.mem_image, E01, E34, Finset.mem_filter]
      constructor
      · rintro ⟨e', ⟨he', hs'⟩, rfl⟩
        exact ⟨(hrev_edge e').mpr he', (hrev_sum 1 e').mpr hs'⟩
      · rintro ⟨he, hs⟩
        refine ⟨revEdge.symm e, ⟨?_, ?_⟩, revEdge.apply_symm_apply e⟩
        · exact (hrev_edge _).mp (by simpa using he)
        · exact (hrev_sum 1 _).mp (by simpa using hs)
    rw [← himg, Finset.card_image_of_injective _ revEdge.injective]
  have hE01_card : E01.card = v₀ * a₁ := by
    let V0 : Finset (Fin N) := Finset.univ.filter (fun u : Fin N => u.val < v₀)
    let V1 : Finset (Fin N) := Finset.univ.filter (fun u : Fin N => v₀ ≤ u.val ∧ u.val < v₀ + a₁)
    have hV0 : V0.card = v₀ := by
      have himg : V0.image Fin.val = Finset.range v₀ := by
        ext k; simp only [V0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨u, hu, hval⟩ => hval ▸ hu, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
      rw [← Finset.card_image_of_injective V0 Fin.val_injective, himg, Finset.card_range]
    have hV1 : V1.card = a₁ := by
      have himg : V1.image Fin.val = Finset.Ico v₀ (v₀ + a₁) := by
        ext k; simp only [V1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨u, hu, hval⟩ => hval ▸ hu, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
      rw [← Finset.card_image_of_injective V1 Fin.val_injective, himg, Nat.card_Ico]; omega
    have hlay0 : ∀ u : Fin N, lay u = 0 ↔ u ∈ V0 := by
      intro u; simp only [lay, fiveLayer, V0, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    have hlay1 : ∀ u : Fin N, lay u = 1 ↔ u ∈ V1 := by
      intro u; simp only [lay, fiveLayer, V1, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    have hlay_ge0 : ∀ u : Fin N, 0 ≤ lay u := by
      intro u; dsimp only [lay, fiveLayer]; split_ifs <;> omega
    let mkE : Fin N × Fin N → Sym2 (Fin N) := fun p => s(p.1, p.2)
    have himg : (V0 ×ˢ V1).image mkE = E01 := by
      ext e
      simp only [Finset.mem_image, Finset.mem_product, E01, Finset.mem_filter]
      constructor
      · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        have h0 := (hlay0 u).mpr hu
        have h1 := (hlay1 v).mpr hv
        have hne : u ≠ v := fun heq => by rw [heq] at h0; omega
        refine ⟨SimpleGraph.mem_edgeFinset.mpr ⟨hne, ?_⟩, ?_⟩
        · change |lay u - lay v| ≤ 1; rw [h0, h1]; norm_num
        · show lay u + lay v = 1; omega
      · rintro ⟨heG, heS⟩
        induction e using Sym2.ind with
        | _ u v =>
            have hsum1 : lay u + lay v = 1 := heS
            have hu0 := hlay_ge0 u
            have hv0 := hlay_ge0 v
            have hcases : (lay u = 0 ∧ lay v = 1) ∨ (lay u = 1 ∧ lay v = 0) := by omega
            rcases hcases with ⟨h0, h1⟩ | ⟨h1, h0⟩
            · exact ⟨(u, v), ⟨(hlay0 u).mp h0, (hlay1 v).mp h1⟩, rfl⟩
            · exact ⟨(v, u), ⟨(hlay0 v).mp h0, (hlay1 u).mp h1⟩, Sym2.eq_swap⟩
    have hinj : Set.InjOn mkE ((V0 ×ˢ V1 : Finset (Fin N × Fin N)) : Set (Fin N × Fin N)) := by
      rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · have h0 := (hlay0 u₁).mpr h1.1
        have h1' := (hlay1 u₁).mpr h2.2
        omega
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product, hV0, hV1]
  -- Similarly `|E11| = a₁.choose 2 = |E33|`, so `|E00| ≤ |E33|` and `|E44| ≤ |E11|`
  have hE11_card : E11.card = a₁.choose 2 := by
    let V1 : Finset (Fin N) := Finset.univ.filter (fun u : Fin N => v₀ ≤ u.val ∧ u.val < v₀ + a₁)
    have hV1 : V1.card = a₁ := by
      have himg : V1.image Fin.val = Finset.Ico v₀ (v₀ + a₁) := by
        ext k; simp only [V1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico]
        exact ⟨fun ⟨u, hu, hval⟩ => hval ▸ hu, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
      rw [← Finset.card_image_of_injective V1 Fin.val_injective, himg, Nat.card_Ico]; omega
    have hlay1 : ∀ u : Fin N, lay u = 1 ↔ u ∈ V1 := by
      intro u; simp only [lay, fiveLayer, V1, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    let toP : Sym2 (Fin N) → Finset (Fin N) := fun e => V1.filter (fun u => u ∈ e)
    have hbi : E11.image toP = V1.powersetCard 2 := by
      ext T
      simp only [Finset.mem_image, Finset.mem_powersetCard, E11, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨heG, he1⟩, rfl⟩
        induction e using Sym2.ind with
        | _ u v =>
            have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
            have huV : u ∈ V1 := (hlay1 u).mp he1.1
            have hvV : v ∈ V1 := (hlay1 v).mp he1.2
            have hT : toP s(u, v) = {u, v} := by
              ext w; simp only [toP, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
                Finset.mem_singleton]
              exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨huV, Or.inl rfl⟩; exact ⟨hvV, Or.inr rfl⟩⟩
            rw [hT]
            refine ⟨fun w hw => ?_, Finset.card_pair hadj.ne⟩
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact huV
            · rw [Finset.mem_singleton.mp hw]; exact hvV
      · rintro ⟨hTV, hT2⟩
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hT2
        have huV : u ∈ V1 := hTV (by simp)
        have hvV : v ∈ V1 := hTV (by simp)
        refine ⟨s(u, v), ⟨SimpleGraph.mem_edgeFinset.mpr ⟨huv, ?_⟩, ?_⟩, ?_⟩
        · show |lay u - lay v| ≤ 1
          rw [(hlay1 u).mpr huV, (hlay1 v).mpr hvV]; norm_num
        · exact ⟨(hlay1 u).mpr huV, (hlay1 v).mpr hvV⟩
        · ext w; simp only [toP, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨huV, Or.inl rfl⟩; exact ⟨hvV, Or.inr rfl⟩⟩
    have hinj : Set.InjOn toP (E11 : Set (Sym2 (Fin N))) := by
      intro e₁ h1 e₂ h2 heq
      simp only [Finset.mem_coe, E11, Finset.mem_filter] at h1 h2
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
            have hu1 : u₁ ∈ V1 := (hlay1 u₁).mp h1.2.1
            have hv1 : v₁ ∈ V1 := (hlay1 v₁).mp h1.2.2
            have hadj1 : G.Adj u₁ v₁ := SimpleGraph.mem_edgeFinset.mp h1.1
            have hne1 : u₁ ≠ v₁ := hadj1.ne
            have hmu1 : u₁ ∈ toP s(u₂, v₂) := heq ▸ Finset.mem_filter.mpr ⟨hu1, Sym2.mem_mk_left _ _⟩
            have hmv1 : v₁ ∈ toP s(u₂, v₂) := heq ▸ Finset.mem_filter.mpr ⟨hv1, Sym2.mem_mk_right _ _⟩
            have h1' := Sym2.mem_iff.mp (Finset.mem_filter.mp hmu1).2
            have h2' := Sym2.mem_iff.mp (Finset.mem_filter.mp hmv1).2
            rw [Sym2.eq_iff]
            rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
            · exact absurd rfl hne1
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hne1
    rw [← Finset.card_image_of_injOn hinj, hbi, Finset.card_powersetCard, hV1]
  have hE33_card : E33.card = E11.card := by
    have himg : E11.image revEdge = E33 := by
      ext e
      simp only [Finset.mem_image, E11, E33, Finset.mem_filter]
      constructor
      · rintro ⟨e', ⟨he', h1'⟩, rfl⟩
        refine ⟨(hrev_edge e').mpr he', ?_⟩
        induction e' using Sym2.ind with
        | _ u v =>
            change lay (rev u) = 3 ∧ lay (rev v) = 3
            have h1'' : lay u = 1 ∧ lay v = 1 := h1'
            rw [hrev_lay u, hrev_lay v]; omega
      · rintro ⟨he, h3⟩
        refine ⟨revEdge.symm e, ⟨(hrev_edge _).mp (by simpa using he), ?_⟩,
          revEdge.apply_symm_apply e⟩
        have h3' := h3
        rw [← revEdge.apply_symm_apply e] at h3'
        generalize revEdge.symm e = e' at h3' ⊢
        induction e' using Sym2.ind with
        | _ u v =>
            change lay u = 1 ∧ lay v = 1
            have h3'' : lay (rev u) = 3 ∧ lay (rev v) = 3 := h3'
            rw [hrev_lay u, hrev_lay v] at h3''; omega
    rw [← himg, Finset.card_image_of_injective _ revEdge.injective]
  -- Pairwise disjointness of `E00, E01, E44` and membership in `Rest` of `E33, E34, E11`
  let Saved : Finset (Sym2 (Fin N)) := E00 ∪ E01 ∪ E44
  let Rest : Finset (Sym2 (Fin N)) := G.edgeFinset \ Saved
  have hSaved_sub : Saved ⊆ G.edgeFinset :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hdisj_00_01 : Disjoint E00 E01 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [E00, Finset.mem_filter] at h1; simp only [E01, Finset.mem_filter] at h2
    induction e using Sym2.ind with | _ u v =>
      have a : lay u + lay v = 0 := h1.2; have b : lay u + lay v = 1 := h2.2; omega
  have hdisj_00_44 : Disjoint E00 E44 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [E00, Finset.mem_filter] at h1; simp only [E44, Finset.mem_filter] at h2
    induction e using Sym2.ind with | _ u v =>
      have a : lay u + lay v = 0 := h1.2; have b : lay u + lay v = 8 := h2.2; omega
  have hdisj_01_44 : Disjoint E01 E44 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [E01, Finset.mem_filter] at h1; simp only [E44, Finset.mem_filter] at h2
    induction e using Sym2.ind with | _ u v =>
      have a : lay u + lay v = 1 := h1.2; have b : lay u + lay v = 8 := h2.2; omega
  have hSaved_card : Saved.card = v₀ * a₁ + 2 * v₀.choose 2 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_00_44, hdisj_01_44⟩),
      Finset.card_union_of_disjoint hdisj_00_01, hE44_card, hE00_card, hE01_card]
    omega
  have hRest_card : Rest.card = G.edgeFinset.card - (v₀ * a₁ + 2 * v₀.choose 2) := by
    rw [Finset.card_sdiff_of_subset hSaved_sub, hSaved_card]
  have hE33_Rest : E33 ⊆ Rest := by
    intro e he
    simp only [E33, Finset.mem_filter] at he
    refine Finset.mem_sdiff.mpr ⟨he.1, ?_⟩
    simp only [Saved, Finset.mem_union, E00, E01, E44, Finset.mem_filter]
    induction e using Sym2.ind with | _ u v =>
      have h3 : lay u = 3 ∧ lay v = 3 := he.2
      rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> dsimp only [hasSum, Sym2.lift_mk] at h <;> omega
  have hE34_Rest : E34 ⊆ Rest := by
    intro e he
    simp only [E34, Finset.mem_filter] at he
    refine Finset.mem_sdiff.mpr ⟨he.1, ?_⟩
    simp only [Saved, Finset.mem_union, E00, E01, E44, Finset.mem_filter]
    induction e using Sym2.ind with | _ u v =>
      have h7 : lay u + lay v = 7 := he.2
      rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> dsimp only [hasSum, Sym2.lift_mk] at h <;> omega
  have hE11_Rest : E11 ⊆ Rest := by
    intro e he
    simp only [E11, Finset.mem_filter] at he
    refine Finset.mem_sdiff.mpr ⟨he.1, ?_⟩
    simp only [Saved, Finset.mem_union, E00, E01, E44, Finset.mem_filter]
    induction e using Sym2.ind with | _ u v =>
      have h2 : lay u = 1 ∧ lay v = 1 := he.2
      rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> dsimp only [hasSum, Sym2.lift_mk] at h <;> omega
  have hRest_pos : 0 < Rest.card := by
    have hdisj_33_34 : Disjoint E33 E34 := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [E33, Finset.mem_filter] at h1; simp only [E34, Finset.mem_filter] at h2
      induction e using Sym2.ind with | _ u v =>
        have a : lay u = 3 ∧ lay v = 3 := h1.2; have b : lay u + lay v = 7 := h2.2; omega
    have hdisj_33_11 : Disjoint E33 E11 := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [E33, Finset.mem_filter] at h1; simp only [E11, Finset.mem_filter] at h2
      induction e using Sym2.ind with | _ u v =>
        have a : lay u = 3 ∧ lay v = 3 := h1.2; have b : lay u = 1 ∧ lay v = 1 := h2.2; omega
    have hdisj_34_11 : Disjoint E34 E11 := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [E34, Finset.mem_filter] at h1; simp only [E11, Finset.mem_filter] at h2
      induction e using Sym2.ind with | _ u v =>
        have a : lay u + lay v = 7 := h1.2; have b : lay u = 1 ∧ lay v = 1 := h2.2; omega
    have hsub3 : E33 ∪ E34 ∪ E11 ⊆ Rest :=
      Finset.union_subset (Finset.union_subset hE33_Rest hE34_Rest) hE11_Rest
    have hcard3 : Saved.card ≤ Rest.card := by
      have hc := Finset.card_le_card hsub3
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_33_11, hdisj_34_11⟩),
        Finset.card_union_of_disjoint hdisj_33_34, hE33_card, hE11_card, hE34_card, hE01_card] at hc
      have hch : v₀.choose 2 ≤ a₁.choose 2 := Nat.choose_le_choose 2 hva
      omega
    have hGpos : 0 < G.edgeFinset.card := hpos
    omega
  -- Construct injections `f00 : E00 → E33`, `f01 : E01 → E34`, `f44 : E44 → E11`
  have hle00 : E00.card ≤ E33.card := by
    rw [hE00_card, hE33_card, hE11_card]; exact Nat.choose_le_choose 2 hva
  have hle44 : E44.card ≤ E11.card := by
    rw [hE44_card, hE00_card, hE11_card]; exact Nat.choose_le_choose 2 hva
  let e00 := Fintype.equivFinOfCardEq (Fintype.card_coe E00)
  let e33 := Fintype.equivFinOfCardEq (Fintype.card_coe E33)
  let e01 := Fintype.equivFinOfCardEq (Fintype.card_coe E01)
  let e34 := Fintype.equivFinOfCardEq (Fintype.card_coe E34)
  let e44 := Fintype.equivFinOfCardEq (Fintype.card_coe E44)
  let e11 := Fintype.equivFinOfCardEq (Fintype.card_coe E11)
  let eRest := Fintype.equivFinOfCardEq (Fintype.card_coe Rest)
  -- Map each edge `e` to a representative in `Rest`:
  let rep : Sym2 (Fin N) → Sym2 (Fin N) := fun e =>
    if h : e ∈ E00 then (e33.symm (Fin.castLE hle00 (e00 ⟨e, h⟩))).1
    else if h : e ∈ E01 then (e34.symm (Fin.castLE (le_of_eq hE34_card.symm) (e01 ⟨e, h⟩))).1
    else if h : e ∈ E44 then (e11.symm (Fin.castLE hle44 (e44 ⟨e, h⟩))).1
    else e
  let col : Sym2 (Fin N) → Fin Rest.card := fun e =>
    if h : rep e ∈ Rest then eRest ⟨rep e, h⟩ else ⟨0, hRest_pos⟩
  rw [← hRest_card]
  apply minRainbowColors_le_of_coloring (col := col)
  intro c hc i j hij
  by_contra hne
  have hiG : cycleEdge c i ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hc.2.2 i)
  have hjG : cycleEdge c j ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hc.2.2 j)
  have hrep_mem : ∀ e ∈ G.edgeFinset, rep e ∈ Rest := by
    intro e he
    dsimp only [rep]
    split_ifs with h1 h2 h3
    · exact hE33_Rest (e33.symm _).2
    · exact hE34_Rest (e34.symm _).2
    · exact hE11_Rest (e11.symm _).2
    · exact Finset.mem_sdiff.mpr ⟨he, by simp [Saved, h1, h2, h3]⟩
  have hri := hrep_mem _ hiG
  have hrj := hrep_mem _ hjG
  simp only [col, hri, hrj, ↓reduceDIte] at hij
  have hrep_eq : rep (cycleEdge c i) = rep (cycleEdge c j) :=
    congrArg Subtype.val (eRest.injective hij)
  have hedge_ne : cycleEdge c i ≠ cycleEdge c j := fun h => hne (cycleEdge_injective hc h)
  -- Check the layer sum gap! Since `rep e₁ = rep e₂` and `e₁ ≠ e₂`, one must be in `E00/E01/E44`
  -- and the other must be its image in `E33/E34/E11`, giving layer-sum gap `6`!
  have hsum_val : ∀ e, e ∈ E00 → hasSum 0 e := fun e h => (Finset.mem_filter.mp h).2
  have hsum_01 : ∀ e, e ∈ E01 → hasSum 1 e := fun e h => (Finset.mem_filter.mp h).2
  have hsum_44 : ∀ e, e ∈ E44 → hasSum 8 e := fun e h => (Finset.mem_filter.mp h).2
  have hsum_34 : ∀ e, e ∈ E34 → hasSum 7 e := fun e h => (Finset.mem_filter.mp h).2
  have hsum_33 : ∀ e, e ∈ E33 → hasSum 6 e := by
    intro e h; simp only [E33, Finset.mem_filter] at h
    induction e using Sym2.ind with | _ u v =>
      have h3 : lay u = 3 ∧ lay v = 3 := h.2
      show lay u + lay v = 6; omega
  have hsum_11 : ∀ e, e ∈ E11 → hasSum 2 e := by
    intro e h; simp only [E11, Finset.mem_filter] at h
    induction e using Sym2.ind with | _ u v =>
      have h1 : lay u = 1 ∧ lay v = 1 := h.2
      show lay u + lay v = 2; omega
  have hgap_contra : ∀ (s₁ s₂ : ℤ), hasSum s₁ (cycleEdge c i) → hasSum s₂ (cycleEdge c j) →
      6 ≤ |s₁ - s₂| → False := by
    intro s₁ s₂ hs1 hs2 h6
    have hbound := layer_sum_diff_le_five_of_cycle (fun u v (huv : G.Adj u v) => huv.2) hc hne
    dsimp only [cycleEdge, hasSum, Sym2.lift_mk] at hs1 hs2
    rw [hs1, hs2] at hbound
    linarith
  have hdisj_33_34 : Disjoint E33 E34 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have a := hsum_33 e h1; have b := hsum_34 e h2
    induction e using Sym2.ind with | _ u v => dsimp only [hasSum, Sym2.lift_mk] at a b; omega
  have hdisj_33_11 : Disjoint E33 E11 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have a := hsum_33 e h1; have b := hsum_11 e h2
    induction e using Sym2.ind with | _ u v => dsimp only [hasSum, Sym2.lift_mk] at a b; omega
  have hdisj_34_11 : Disjoint E34 E11 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have a := hsum_34 e h1; have b := hsum_11 e h2
    induction e using Sym2.ind with | _ u v => dsimp only [hasSum, Sym2.lift_mk] at a b; omega
  set e₁ := cycleEdge c i
  set e₂ := cycleEdge c j
  have hrep_00_inj : ∀ (h1 : e₁ ∈ E00) (h2 : e₂ ∈ E00), rep e₁ = rep e₂ → False := by
    intro h1 h2 heq
    simp only [rep, h1, h2, ↓reduceDIte] at heq
    have h3 := e33.symm.injective (Subtype.ext heq)
    have h4 : e00 ⟨e₁, h1⟩ = e00 ⟨e₂, h2⟩ := Fin.ext (by simpa using congrArg Fin.val h3)
    exact hedge_ne (congrArg Subtype.val (e00.injective h4))
  have hrep_01_inj : ∀ (h1n : e₁ ∉ E00) (h1 : e₁ ∈ E01) (h2n : e₂ ∉ E00) (h2 : e₂ ∈ E01),
      rep e₁ = rep e₂ → False := by
    intro h1n h1 h2n h2 heq
    simp only [rep, h1n, h1, h2n, h2, ↓reduceDIte] at heq
    have h3 := e34.symm.injective (Subtype.ext heq)
    have h4 : e01 ⟨e₁, h1⟩ = e01 ⟨e₂, h2⟩ := Fin.ext (by simpa using congrArg Fin.val h3)
    exact hedge_ne (congrArg Subtype.val (e01.injective h4))
  have hrep_44_inj : ∀ (h1a : e₁ ∉ E00) (h1b : e₁ ∉ E01) (h1 : e₁ ∈ E44)
      (h2a : e₂ ∉ E00) (h2b : e₂ ∉ E01) (h2 : e₂ ∈ E44), rep e₁ = rep e₂ → False := by
    intro h1a h1b h1 h2a h2b h2 heq
    simp only [rep, h1a, h1b, h1, h2a, h2b, h2, ↓reduceDIte] at heq
    have h3 := e11.symm.injective (Subtype.ext heq)
    have h4 : e44 ⟨e₁, h1⟩ = e44 ⟨e₂, h2⟩ := Fin.ext (by simpa using congrArg Fin.val h3)
    exact hedge_ne (congrArg Subtype.val (e44.injective h4))
  by_cases h1a : e₁ ∈ E00
  · have hm1 : rep e₁ ∈ E33 := by simp only [rep, h1a, ↓reduceDIte]; exact (e33.symm _).2
    by_cases h2a : e₂ ∈ E00
    · exact hrep_00_inj h1a h2a hrep_eq
    · by_cases h2b : e₂ ∈ E01
      · have hm2 : rep e₂ ∈ E34 := by simp only [rep, h2a, h2b, ↓reduceDIte]; exact (e34.symm _).2
        exact Finset.disjoint_left.mp hdisj_33_34 hm1 (hrep_eq ▸ hm2)
      · by_cases h2c : e₂ ∈ E44
        · have hm2 : rep e₂ ∈ E11 := by simp only [rep, h2a, h2b, h2c, ↓reduceDIte]; exact (e11.symm _).2
          exact Finset.disjoint_left.mp hdisj_33_11 hm1 (hrep_eq ▸ hm2)
        · have hr2 : rep e₂ = e₂ := by simp only [rep, h2a, h2b, h2c, ↓reduceDIte]
          exact hgap_contra 0 6 (hsum_val e₁ h1a) (hsum_33 e₂ (hr2 ▸ hrep_eq ▸ hm1)) (by norm_num)
  · by_cases h1b : e₁ ∈ E01
    · have hm1 : rep e₁ ∈ E34 := by simp only [rep, h1a, h1b, ↓reduceDIte]; exact (e34.symm _).2
      by_cases h2a : e₂ ∈ E00
      · have hm2 : rep e₂ ∈ E33 := by simp only [rep, h2a, ↓reduceDIte]; exact (e33.symm _).2
        exact Finset.disjoint_left.mp hdisj_33_34 (hrep_eq.symm ▸ hm2) hm1
      · by_cases h2b : e₂ ∈ E01
        · exact hrep_01_inj h1a h1b h2a h2b hrep_eq
        · by_cases h2c : e₂ ∈ E44
          · have hm2 : rep e₂ ∈ E11 := by simp only [rep, h2a, h2b, h2c, ↓reduceDIte]; exact (e11.symm _).2
            exact Finset.disjoint_left.mp hdisj_34_11 hm1 (hrep_eq ▸ hm2)
          · have hr2 : rep e₂ = e₂ := by simp only [rep, h2a, h2b, h2c, ↓reduceDIte]
            exact hgap_contra 1 7 (hsum_01 e₁ h1b) (hsum_34 e₂ (hr2 ▸ hrep_eq ▸ hm1)) (by norm_num)
    · by_cases h1c : e₁ ∈ E44
      · have hm1 : rep e₁ ∈ E11 := by simp only [rep, h1a, h1b, h1c, ↓reduceDIte]; exact (e11.symm _).2
        by_cases h2a : e₂ ∈ E00
        · have hm2 : rep e₂ ∈ E33 := by simp only [rep, h2a, ↓reduceDIte]; exact (e33.symm _).2
          exact Finset.disjoint_left.mp hdisj_33_11 (hrep_eq.symm ▸ hm2) hm1
        · by_cases h2b : e₂ ∈ E01
          · have hm2 : rep e₂ ∈ E34 := by simp only [rep, h2a, h2b, ↓reduceDIte]; exact (e34.symm _).2
            exact Finset.disjoint_left.mp hdisj_34_11 (hrep_eq.symm ▸ hm2) hm1
          · by_cases h2c : e₂ ∈ E44
            · exact hrep_44_inj h1a h1b h1c h2a h2b h2c hrep_eq
            · have hr2 : rep e₂ = e₂ := by simp only [rep, h2a, h2b, h2c, ↓reduceDIte]
              exact hgap_contra 8 2 (hsum_44 e₁ h1c) (hsum_11 e₂ (hr2 ▸ hrep_eq ▸ hm1)) (by norm_num)
      · have hr1 : rep e₁ = e₁ := by simp only [rep, h1a, h1b, h1c, ↓reduceDIte]
        by_cases h2a : e₂ ∈ E00
        · have hm2 : rep e₂ ∈ E33 := by simp only [rep, h2a, ↓reduceDIte]; exact (e33.symm _).2
          exact hgap_contra 6 0 (hsum_33 e₁ (hr1 ▸ hrep_eq.symm ▸ hm2)) (hsum_val e₂ h2a) (by norm_num)
        · by_cases h2b : e₂ ∈ E01
          · have hm2 : rep e₂ ∈ E34 := by simp only [rep, h2a, h2b, ↓reduceDIte]; exact (e34.symm _).2
            exact hgap_contra 7 1 (hsum_34 e₁ (hr1 ▸ hrep_eq.symm ▸ hm2)) (hsum_01 e₂ h2b) (by norm_num)
          · by_cases h2c : e₂ ∈ E44
            · have hm2 : rep e₂ ∈ E11 := by simp only [rep, h2a, h2b, h2c, ↓reduceDIte]; exact (e11.symm _).2
              exact hgap_contra 2 8 (hsum_11 e₁ (hr1 ▸ hrep_eq.symm ▸ hm2)) (hsum_44 e₂ h2c) (by norm_num)
            · have hr2 : rep e₂ = e₂ := by simp only [rep, h2a, h2b, h2c, ↓reduceDIte]
              exact hedge_ne (hr1 ▸ hr2 ▸ hrep_eq)

/-! ## 4. Threshold upper construction (`PROOF.md` §6, `EXACT.md` §1) -/

/-- The graph of two cliques of orders `p + 1` and `q + 1` sharing a single vertex `0`
on `Fin n` (where `p + q + 1 = n`). -/
def twoCliquesSharingVertex (n p : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.val ≤ p ∧ v.val ≤ p) ∨ (u.val = 0 ∨ p < u.val) ∧ (v.val = 0 ∨ p < v.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ =>
    ⟨hne.symm, h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

lemma twoCliquesSharingVertex_edgeCount {n p q : ℕ} (hpq : p + q + 1 = n) :
    (twoCliquesSharingVertex n p).edgeFinset.card = twoBlockCapacity p q := by
  let G := twoCliquesSharingVertex n p
  let v : Fin n := ⟨0, by omega⟩
  let A : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => 0 < x.val ∧ x.val ≤ p)
  let B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => p < x.val)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hcov : ∀ x : Fin n, x ∈ A ∨ x ∈ B ∨ x = v := by
    intro x
    by_cases h0 : x.val = 0
    · exact Or.inr (Or.inr (Fin.ext h0))
    · by_cases hp : x.val ≤ p
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hp⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
  have hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hadj
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases hadj.2 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have hblk_un : G.edgeFinset = blockEdges G (insert v A) ∪ blockEdges G (insert v B) := by
    convert (blockEdges_union hcov hno).symm
  have hblk_dj : Disjoint (blockEdges G (insert v A)) (blockEdges G (insert v B)) := by
    convert blockEdges_disjoint hAB
  rw [hblk_un, Finset.card_union_of_disjoint hblk_dj]
  have hInsA : insert v A = Finset.univ.filter (fun x : Fin n => x.val ≤ p) := by
    ext x; simp only [Finset.mem_insert, A, Finset.mem_filter, Finset.mem_univ, true_and, v]
    constructor
    · rintro (rfl | ⟨_, h2⟩); exact Nat.zero_le _; exact h2
    · intro hx; by_cases h0 : x.val = 0; exact Or.inl (Fin.ext h0); exact Or.inr ⟨by omega, hx⟩
  have hInsB : insert v B = Finset.univ.filter (fun x : Fin n => x.val = 0 ∨ p < x.val) := by
    ext x; simp only [Finset.mem_insert, B, Finset.mem_filter, Finset.mem_univ, true_and, v]
    constructor
    · rintro (rfl | h); exact Or.inl rfl; exact Or.inr h
    · rintro (h0 | h); exact Or.inl (Fin.ext h0); exact Or.inr h
  have hcardA : (insert v A).card = p + 1 := by
    rw [hInsA]
    have himg : (Finset.univ.filter (fun x : Fin n => x.val ≤ p)).image Fin.val = Finset.range (p + 1) := by
      ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨x, hx, hval⟩ => by omega, fun hk => ⟨⟨k, by omega⟩, by dsimp; omega, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  have hcardB : (insert v B).card = q + 1 := by
    have hvB : v ∉ B := by simp [B, v]
    rw [Finset.card_insert_of_notMem hvB]
    have himg : B.image Fin.val = Finset.Ico (p + 1) n := by
      ext k; simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun ⟨x, hx, hval⟩ => by have := x.isLt; omega, fun ⟨h1, h2⟩ => ⟨⟨k, h2⟩, by dsimp; omega, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega
  -- Both `insert v A` and `insert v B` are cliques in `G`, so their `blockEdges` have cardinality `choose _ 2`!
  have hclique_card : ∀ (S : Finset (Fin n)),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) → (blockEdges G S).card = S.card.choose 2 := by
    intro S hcl
    let toP : Sym2 (Fin n) → Finset (Fin n) := fun e => S.filter (fun u => u ∈ e)
    have hbi : (blockEdges G S).image toP = S.powersetCard 2 := by
      ext T
      simp only [Finset.mem_image, Finset.mem_powersetCard, blockEdges, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨heG, heS⟩, rfl⟩
        induction e using Sym2.ind with
        | _ x y =>
            have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp heG
            have hne := hadj.ne
            have hxS := heS x (Sym2.mem_mk_left _ _)
            have hyS := heS y (Sym2.mem_mk_right _ _)
            have hT : toP s(x, y) = {x, y} := by
              ext w; simp only [toP, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
                Finset.mem_singleton]
              exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨hxS, Or.inl rfl⟩; exact ⟨hyS, Or.inr rfl⟩⟩
            rw [hT]
            refine ⟨fun w hw => ?_, Finset.card_pair hne⟩
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hxS
            · rw [Finset.mem_singleton.mp hw]; exact hyS
      · rintro ⟨hTS, hT2⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT2
        have hxS : x ∈ S := hTS (by simp)
        have hyS : y ∈ S := hTS (by simp)
        refine ⟨s(x, y), ⟨SimpleGraph.mem_edgeFinset.mpr (hcl x hxS y hyS hxy), ?_⟩, ?_⟩
        · intro u hu; rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
        · ext w; simp only [toP, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun h => h.2, by rintro (rfl | rfl); exact ⟨hxS, Or.inl rfl⟩; exact ⟨hyS, Or.inr rfl⟩⟩
    have hinj : Set.InjOn toP (blockEdges G S : Set (Sym2 (Fin n))) := by
      intro e₁ h1 e₂ h2 heq
      have h1' : e₁ ∈ G.edgeFinset ∧ ∀ u ∈ e₁, u ∈ S := by simpa [blockEdges] using h1
      induction e₁ using Sym2.ind with
      | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with
        | _ x₂ y₂ =>
            have hadj1 : G.Adj x₁ y₁ := SimpleGraph.mem_edgeFinset.mp h1'.1
            have hne1 := hadj1.ne
            have hx1 : x₁ ∈ toP s(x₂, y₂) := heq ▸ Finset.mem_filter.mpr
              ⟨h1'.2 x₁ (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩
            have hy1 : y₁ ∈ toP s(x₂, y₂) := heq ▸ Finset.mem_filter.mpr
              ⟨h1'.2 y₁ (Sym2.mem_mk_right _ _), Sym2.mem_mk_right _ _⟩
            have h1' := Sym2.mem_iff.mp (Finset.mem_filter.mp hx1).2
            have h2' := Sym2.mem_iff.mp (Finset.mem_filter.mp hy1).2
            rw [Sym2.eq_iff]
            rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
            · exact absurd rfl hne1
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hne1
    rw [← Finset.card_image_of_injOn hinj, hbi, Finset.card_powersetCard]
  rw [hclique_card (insert v A) (fun x hx y hy hxy => by
      rw [hInsA, Finset.mem_filter] at hx hy
      exact ⟨hxy, Or.inl ⟨hx.2, hy.2⟩⟩),
    hclique_card (insert v B) (fun x hx y hy hxy => by
      rw [hInsB, Finset.mem_filter] at hx hy
      exact ⟨hxy, Or.inr ⟨hx.2, hy.2⟩⟩),
    hcardA, hcardB]
  rfl

/-- Threshold upper bound (`PROOF.md` §6, Question 4):
for all `n ≥ 4`, `χ_S(n, ⌊n²/4⌋ + 1, C_7) ≤ (n / 2 + 2).choose 2`. -/
theorem threshold_upper_construction {n : ℕ} (hn : 4 ≤ n) (ℓ : ℕ) :
    minRainbowPalette n (n ^ 2 / 4 + 1) ℓ ≤ (n / 2 + 2).choose 2 := by
  let m := n / 2
  let p := m + 1
  let q := n - 1 - p
  have hpq : p + q + 1 = n := by omega
  have hqp : q ≤ p := by omega
  let G := twoCliquesSharingVertex n p
  have hGcard : G.edgeFinset.card = twoBlockCapacity p q :=
    twoCliquesSharingVertex_edgeCount hpq
  have hE_le : n ^ 2 / 4 + 1 ≤ G.edgeFinset.card := by
    rw [hGcard]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hm : m = k := by omega
      have hcap := exact_capacity_even k 1 (by omega)
      have hdiv : n ^ 2 / 4 = k * k := by
        have : n ^ 2 = 4 * (k * k) := by subst hk; ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
      have hp_eq : p = k + 1 := by omega
      have hq_eq : q = k - 1 - 1 := by omega
      rw [hp_eq, hq_eq, hcap, hdiv]; omega
    · have hm : m = k := by omega
      have hcap := exact_capacity_odd k 1 (by omega)
      have hdiv : n ^ 2 / 4 = k * (k + 1) := by
        have : n ^ 2 = 4 * (k * (k + 1)) + 1 := by subst hk; ring
        rw [this]; omega
      have hp_eq : p = k + 1 := by omega
      have hq_eq : q = k - 1 := by omega
      rw [hp_eq, hq_eq, hcap, hdiv]
  obtain ⟨H, hHG, hHcard⟩ := exists_subgraph_of_card_le G hE_le
  have hmin_le : minRainbowPalette n (n ^ 2 / 4 + 1) ℓ ≤ minRainbowColors H ℓ :=
    Nat.sInf_le ⟨H, hHcard, rfl⟩
  have hmono : minRainbowColors H ℓ ≤ minRainbowColors G ℓ := minRainbowColors_mono hHG ℓ
  -- Bound `minRainbowColors G ℓ` via `cut_vertex_minRainbowColors_le`!
  let v : Fin n := ⟨0, by omega⟩
  let A : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => 0 < x.val ∧ x.val ≤ p)
  let B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => p < x.val)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hcov : ∀ x : Fin n, x ∈ A ∨ x ∈ B ∨ x = v := by
    intro x
    by_cases h0 : x.val = 0
    · exact Or.inr (Or.inr (Fin.ext h0))
    · by_cases hp : x.val ≤ p
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hp⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
  have hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hadj
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases hadj.2 with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have hGne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hcut : minRainbowColors G ℓ ≤
      max (blockEdges G (insert v A)).card (blockEdges G (insert v B)).card := by
    convert cut_vertex_minRainbowColors_le hAB hcov hno hGne ℓ
  have hEA : (blockEdges G (insert v A)).card ≤ (p + 1).choose 2 := by
    have h1 := blockEdges_card_le_choose G (insert v A)
    have hcardA : (insert v A).card = p + 1 := by
      have hvA : v ∉ A := by simp [A, v]
      rw [Finset.card_insert_of_notMem hvA]
      have himg : A.image Fin.val = Finset.Ico 1 (p + 1) := by
        ext k; simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        exact ⟨fun ⟨x, hx, hval⟩ => by omega, fun ⟨h1, h2⟩ => ⟨⟨k, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega
    rwa [hcardA] at h1
  have hEB : (blockEdges G (insert v B)).card ≤ (p + 1).choose 2 := by
    have h1 := blockEdges_card_le_choose G (insert v B)
    have hcardB : (insert v B).card = q + 1 := by
      have hvB : v ∉ B := by simp [B, v]
      rw [Finset.card_insert_of_notMem hvB]
      have himg : B.image Fin.val = Finset.Ico (p + 1) n := by
        ext k; simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        exact ⟨fun ⟨x, hx, hval⟩ => by have := x.isLt; omega, fun ⟨h1, h2⟩ => ⟨⟨k, h2⟩, by dsimp; omega, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega
    rw [hcardB] at h1
    exact le_trans h1 (Nat.choose_le_choose 2 (by omega))
  have hmax : max (blockEdges G (insert v A)).card (blockEdges G (insert v B)).card ≤
      (m + 2).choose 2 := max_le hEA hEB
  exact le_trans hmin_le (le_trans hmono (le_trans hcut hmax))

end RainbowSevenCycle

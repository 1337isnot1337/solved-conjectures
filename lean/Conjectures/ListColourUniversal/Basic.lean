import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.Compactness
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Countable.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Encodable.Basic

/-!
# List colouring, universal graphs and two general tools

The definitions of the problem, the compactness argument for infinite graphs, the greedy bound for
degenerate graphs, and a counting lemma that produces lists without a proper colouring.
-/

namespace ListColourUniversal

open Finset
open scoped SimpleGraph

variable {V : Type*}

/-- `G` is `d`-choosable (`d`-list-colourable): for all lists `L v` of exactly `d` colours there is
a proper colouring that takes the colour of every vertex `v` from `L v`. The colours are natural
numbers; `Choosable.of_colours` shows that on a countable graph any other set of colours gives the
same notion. -/
def Choosable (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = d) → ∃ f : G.Coloring ℕ, ∀ v, f v ∈ L v

/-- `U` is universal for the countable `d`-choosable graphs: it is `d`-choosable and contains every
finite or countably infinite `d`-choosable graph as a subgraph, not necessarily induced. -/
def IsUniversal {V : Type} (U : SimpleGraph V) (d : ℕ) : Prop :=
  Choosable U d ∧ ∀ (W : Type) [Countable W] (G : SimpleGraph W), Choosable G d → G ⊑ U

/-- There is a finite or countably infinite graph that is universal for the class of finite or
countably infinite `d`-choosable graphs. -/
def HasUniversalGraph (d : ℕ) : Prop :=
  ∃ (V : Type) (_ : Countable V) (U : SimpleGraph V), IsUniversal U d

/-- Every nonempty finite set `S` of vertices has a member with at most `D` neighbours in `S`. -/
def Degenerate (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, {u ∈ (S : Set V) | G.Adj v u}.ncard ≤ D

/-- On a countable graph the choice of the colour set does not matter. -/
theorem Choosable.of_colours [Countable V] {G : SimpleGraph V} {d : ℕ} (h : Choosable G d)
    {α : Type*} (L : V → Finset α) (hL : ∀ v, (L v).card = d) :
    ∃ f : G.Coloring α, ∀ v, f v ∈ L v := by
  classical
  let C : Set α := ⋃ v, (L v : Set α)
  have hC : C.Countable := Set.countable_iUnion fun v => (L v).countable_toSet
  obtain ⟨e, he⟩ := Set.countable_iff_exists_injOn.1 hC
  have hsub : ∀ v, ∀ a ∈ L v, a ∈ C := fun v a ha => Set.mem_iUnion.2 ⟨v, ha⟩
  obtain ⟨f, hf⟩ := h (fun v => (L v).image e) (fun v => by
    rw [card_image_of_injOn (he.mono fun a ha => hsub v a ha), hL v])
  choose g hg hge using fun v => mem_image.1 (hf v)
  exact ⟨SimpleGraph.Coloring.mk g fun {u v} huv hEq => f.valid huv (by
    rw [← hge u, ← hge v, hEq]), hg⟩

/-- A subgraph of a `d`-choosable graph is `d`-choosable. -/
theorem Choosable.of_hom {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : Choosable G d) (φ : H →g G) (hφ : Function.Injective φ) : Choosable H d := by
  classical
  intro L hL
  obtain ⟨f, hf⟩ := h (fun v => if hv : ∃ w, φ w = v then L hv.choose else range d) (fun v => by
    split_ifs
    · exact hL _
    · simp)
  refine ⟨f.comp φ, fun w => ?_⟩
  have hw : ∃ w', φ w' = φ w := ⟨w, rfl⟩
  have := hf (φ w)
  rw [dite_eq_left hw, hφ hw.choose_spec] at this
  exact this

/-- Lists with at least `d` colours also suffice. -/
theorem Choosable.of_le_card {G : SimpleGraph V} {d : ℕ} (h : Choosable G d)
    (L : V → Finset ℕ) (hL : ∀ v, d ≤ (L v).card) : ∃ f : G.Coloring ℕ, ∀ v, f v ∈ L v := by
  choose M hM hMd using fun v => exists_subset_card_eq (hL v)
  obtain ⟨f, hf⟩ := h M hMd
  exact ⟨f, fun v => hM v (hf v)⟩

/-- **Compactness.** If every finite set of vertices can be properly coloured from the given finite
lists, then so can the whole graph. -/
theorem exists_coloring_of_finite {G : SimpleGraph V} (L : V → Finset ℕ)
    (h : ∀ S : Finset V, ∃ f : V → ℕ, (∀ v, f v ∈ L v) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v) :
    ∃ f : G.Coloring ℕ, ∀ v, f v ∈ L v := by
  classical
  choose g hg hgp using h
  obtain ⟨χ, hχ⟩ := Finset.rado_selection (β := fun v => {a // a ∈ L v})
    (fun S v => ⟨g S v, hg S v⟩)
  refine ⟨SimpleGraph.Coloring.mk (fun v => (χ v : ℕ)) fun {u v} huv hEq => ?_, fun v => (χ v).2⟩
  obtain ⟨t, hst, ht⟩ := hχ {u, v}
  have hu : (χ u : ℕ) = g t u := congrArg Subtype.val (ht u (by simp))
  have hv : (χ v : ℕ) = g t v := congrArg Subtype.val (ht v (by simp))
  exact hgp t u (hst (by simp)) v (hst (by simp)) huv (by rw [← hu, ← hv, hEq])

/-- A graph is `d`-choosable if and only if all its finite induced subgraphs are. -/
theorem choosable_iff_finite {G : SimpleGraph V} {d : ℕ} :
    Choosable G d ↔ ∀ S : Finset V, Choosable (G.induce (S : Set V)) d := by
  classical
  refine ⟨fun h S => h.of_hom (SimpleGraph.Embedding.induce (S : Set V)).toHom
    Subtype.val_injective, fun h L hL => exists_coloring_of_finite L fun S => ?_⟩
  have hex : ∀ v, ∃ c, c ∈ L v := fun v => by
    obtain ⟨f, hf⟩ := h {v} (fun u => L u) fun u => hL u
    exact ⟨_, hf ⟨v, by simp⟩⟩
  choose g hg using hex
  obtain ⟨f, hf⟩ := h S (fun u => L u) fun u => hL u
  refine ⟨fun v => if hv : v ∈ S then f ⟨v, hv⟩ else g v, fun v => ?_, fun u hu v hv huv => ?_⟩
  · beta_reduce
    split_ifs with hv
    · exact hf ⟨v, hv⟩
    · exact hg v
  · beta_reduce
    rw [dite_eq_left hu, dite_eq_left hv]
    exact f.valid (show (G.induce (S : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)

/-- A graph whose finite subgraphs all have a vertex of degree at most `D` is
`(D + 1)`-choosable. -/
theorem Degenerate.choosable {G : SimpleGraph V} {D : ℕ} (h : Degenerate G D) :
    Choosable G (D + 1) := by
  classical
  intro L hL
  refine exists_coloring_of_finite L fun S => ?_
  induction hn : S.card generalizing S with
  | zero =>
    choose f hf using fun v => card_pos.1 (by rw [hL v]; omega : 0 < (L v).card)
    rw [card_eq_zero] at hn
    subst hn
    exact ⟨f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨v, hvS, hv⟩ := h S (card_pos.1 (by omega))
    obtain ⟨f, hf, hfp⟩ := ih (S.erase v) (by rw [card_erase_of_mem hvS]; omega)
    have hN : (({u ∈ S | G.Adj v u}).image f).card < (L v).card := by
      refine card_image_le.trans_lt ?_
      rw [hL v, ← Set.ncard_coe_finset]
      simpa using Nat.lt_succ_of_le hv
    obtain ⟨c, hc, hcN⟩ := exists_mem_notMem_of_card_lt_card hN
    have key : ∀ u ∈ S, G.Adj v u → c ≠ f u := fun u hu huv hEq =>
      hcN (mem_image.2 ⟨u, mem_filter.2 ⟨hu, huv⟩, hEq.symm⟩)
    refine ⟨Function.update f v c, fun u => ?_, fun u hu w hw huw => ?_⟩
    · rcases eq_or_ne u v with rfl | hne
      · simpa using hc
      · simpa [hne] using hf u
    · rcases eq_or_ne u v with rfl | hne
      · simpa [huw.ne'] using key w hw huw
      · rcases eq_or_ne w v with rfl | hne'
        · simpa [hne] using (key u hu huw.symm).symm
        · simpa [hne, hne'] using hfp u (mem_erase.2 ⟨hne, hu⟩) w (mem_erase.2 ⟨hne', hw⟩) huw

/-- **Counting lemma.** Let `W` be a finite set of vertices with fixed lists `L₀`, and let `Z k` be
pairwise disjoint sets outside `W`. For each `k` there are lists `ℓ k γ` on `Z k` for every `γ` in
the finite set `Γ`, such that every colouring of `W` is blocked by some `γ`: it does not extend to
`Z k`. If there are many sets `Z k`, then some choice of the `γ`s blocks all colourings of `W` at
once, so the graph is not `d`-choosable. -/
theorem not_choosable_of_blocked {G : SimpleGraph V} {d : ℕ} (W : Finset V)
    {κ Γ : Type*} [Fintype κ] [Fintype Γ] (Z : κ → Finset V)
    (hZW : ∀ k, ∀ z ∈ Z k, z ∉ W) (hZ : ∀ k l, ∀ z ∈ Z k, z ∈ Z l → k = l)
    (L₀ : V → Finset ℕ) (hL₀ : ∀ v, (L₀ v).card = d)
    (ℓ : κ → Γ → V → Finset ℕ) (hℓ : ∀ k γ, ∀ v ∈ Z k, d ≤ (ℓ k γ v).card)
    (hbl : ∀ k, ∀ f : V → ℕ, (∀ w ∈ W, f w ∈ L₀ w) → ∃ γ, ∀ g : G.Coloring ℕ,
      (∀ w ∈ W, g w = f w) → ¬ ∀ z ∈ Z k, g z ∈ ℓ k γ z)
    (hcount : d ^ W.card * (Fintype.card Γ - 1) ^ Fintype.card κ <
      Fintype.card Γ ^ Fintype.card κ) : ¬ Choosable G d := by
  classical
  intro hG
  let L : (κ → Γ) → V → Finset ℕ := fun γ v =>
    if h : ∃ k, v ∈ Z k then ℓ h.choose (γ h.choose) v else L₀ v
  have hLW : ∀ γ, ∀ w ∈ W, L γ w = L₀ w := fun γ w hw =>
    dite_eq_right fun ⟨k, hk⟩ => hZW k w hk hw
  have hLZ : ∀ γ k, ∀ z ∈ Z k, L γ z = ℓ k (γ k) z := fun γ k z hz => by
    have h : ∃ k, z ∈ Z k := ⟨k, hz⟩
    have hk : h.choose = k := hZ _ _ z h.choose_spec hz
    simp only [L, dite_eq_left h, hk]
  have hLd : ∀ γ v, d ≤ (L γ v).card := fun γ v => by
    by_cases h : ∃ k, v ∈ Z k
    · obtain ⟨k, hk⟩ := h
      rw [hLZ γ k v hk]
      exact hℓ _ _ _ hk
    · simp only [L, dite_eq_right h, hL₀, le_refl]
  choose f hf using fun γ => hG.of_le_card (L γ) (hLd γ)
  let r : (κ → Γ) → (W → ℕ) := fun γ w => f γ w
  have hr : ∀ γ ∈ (univ : Finset (κ → Γ)), r γ ∈ Fintype.piFinset fun w : W => L₀ w :=
    fun γ _ => Fintype.mem_piFinset.2 fun w => by
      have := hf γ w
      rwa [hLW γ w w.2] at this
  have hfib : ∀ b ∈ Fintype.piFinset fun w : W => L₀ w,
      (univ.filter fun γ => r γ = b).card ≤ (Fintype.card Γ - 1) ^ Fintype.card κ := by
    intro b hb
    let f₀ : V → ℕ := fun v => if h : v ∈ W then b ⟨v, h⟩ else 0
    have hf₀ : ∀ w (hw : w ∈ W), f₀ w = b ⟨w, hw⟩ := fun w hw => dite_eq_left hw
    choose γ₀ hγ₀ using fun k => hbl k f₀ fun w hw => by
      rw [hf₀ w hw]; exact Fintype.mem_piFinset.1 hb ⟨w, hw⟩
    calc _ ≤ (Fintype.piFinset fun k => univ.erase (γ₀ k)).card := by
          refine card_le_card fun γ hγ => Fintype.mem_piFinset.2 fun k => ?_
          refine mem_erase.2 ⟨fun hk => hγ₀ k (f γ) (fun w hw => ?_) (fun z hz => ?_), mem_univ _⟩
          · rw [hf₀ w hw, ← (mem_filter.1 hγ).2]
          · rw [← hk, ← hLZ γ k z hz]
            exact hf γ z
      _ = _ := by simp [Fintype.card_piFinset, card_erase_of_mem]
  have := card_le_mul_card_image_of_maps_to hr _ hfib
  rw [Fintype.card_piFinset] at this
  simp only [hL₀, prod_const, card_univ, Fintype.card_coe, Fintype.card_fun] at this
  rw [mul_comm] at this
  omega

end ListColourUniversal

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Fernandes et al.'s two-token chromatic conjecture is false

Conjecture A.1 of Fernandes, Lintzmayer, Peña, Santos, Trujillo-Negrete and
Zamora (*A study on token digraphs*, Discrete Math. 349 (2026) 114951) predicts
that the two-token graph `F₂(G)` of a finite graph `G` has smaller chromatic
number than `G` only if `G` is a complete graph of even order.

This file formalizes the counterexample in
`results/fernandes-two-token-chromatic/PROOF.md`: an eleven-vertex graph `G`,
not complete, with `χ(G) = 6` and `χ(F₂(G)) = 5`.

The `k`-token graph `F_k(G)` has the `k`-element vertex subsets as vertices;
two of them are adjacent when their symmetric difference is `{u, v}` for an
edge `uv` of `G`.

The base graph is built from the five cycle factors of the written proof.
Every unordered pair of vertices appears exactly once as consecutive entries of
a listed cycle, which gives the token colour of that pair. The graph `H` of
pairs two steps apart along a listed cycle is triangle-free, and `G` is its
complement.
-/

namespace FernandesTwoToken

open SimpleGraph Finset

/-! ## Token graphs -/

section TokenGraph

variable {V : Type*} [DecidableEq V]

/-- The `k`-token graph of `G`: vertices are the `k`-element subsets of `V`,
and `A ~ B` when `A ∆ B = {u, v}` for an edge `uv` of `G`. -/
def tokenGraph (k : ℕ) (G : SimpleGraph V) : SimpleGraph {A : Finset V // A.card = k} where
  Adj A B := ∃ u v, G.Adj u v ∧ symmDiff A.1 B.1 = {u, v}
  symm := ⟨by
    rintro A B ⟨u, v, huv, h⟩
    exact ⟨v, u, huv.symm, by rw [symmDiff_comm, h, Finset.pair_comm]⟩⟩
  loopless := ⟨by
    rintro A ⟨u, v, -, h⟩
    rw [symmDiff_self] at h
    exact Finset.insert_ne_empty u {v} h.symm⟩

end TokenGraph

/-- Conjecture A.1 (the direction refuted here): for every finite simple graph,
a strict decrease of the chromatic number under the two-token operation forces
the graph to be a complete graph of even order. -/
def ConjectureA1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (tokenGraph 2 G).chromaticNumber < G.chromaticNumber →
      G = ⊤ ∧ Even (Fintype.card V)

/-- The two-sided classification as literally stated: strict decrease happens
exactly for complete graphs of even order. -/
def ConjectureA1Iff : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (tokenGraph 2 G).chromaticNumber < G.chromaticNumber ↔
      (G = ⊤ ∧ Even (Fintype.card V))

/-! ## The certificate -/

/-- The five cycle factors of `PROOF.md`, one list of cycles per colour. -/
def factors : List (List (List ℕ)) :=
  [ [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]],
    [[0, 2, 10, 8, 5, 9, 7, 3, 1, 6, 4]],
    [[0, 3, 6, 9], [1, 8, 4, 2, 5, 7, 10]],
    [[0, 5, 10, 4, 1, 9, 3, 8, 6, 2, 7]],
    [[0, 6, 10, 3, 5, 1, 7, 4, 9, 2, 8]] ]

/-- Pairs of entries `s` steps apart along a cyclic list, with wraparound. -/
def steps (s : ℕ) (c : List ℕ) : List (ℕ × ℕ) := c.zip (c.rotate s)

/-- Whether `p` is the unordered pair `{u, v}`. -/
def isPair (u v : ℕ) (p : ℕ × ℕ) : Bool :=
  (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

/-- `H`: pairs two steps apart along some listed cycle. -/
def shadow (u v : ℕ) : Bool :=
  factors.any fun F => F.any fun c => (steps 2 c).any (isPair u v)

/-- The colour (factor index) of the pair `{u, v}`. -/
def pairColor (u v : ℕ) : ℕ :=
  factors.findIdx fun F => F.any fun c => (steps 1 c).any (isPair u v)

/-- The counterexample `G`: the complement of the two-step graph `H`. -/
def G : SimpleGraph (Fin 11) where
  Adj u v := u ≠ v ∧ shadow u.val v.val = false
  symm := ⟨by
    rintro u v ⟨huv, h⟩
    refine ⟨huv.symm, ?_⟩
    have key : ∀ a b : Fin 11, shadow a.val b.val = shadow b.val a.val := by decide +kernel
    rw [key]; exact h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel G.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ shadow u.val v.val = false))

/-- Token colour of a pair of vertices, in `Fin 5`. -/
def col (u v : Fin 11) : Fin 5 := ⟨pairColor u.val v.val % 5, Nat.mod_lt _ (by decide)⟩

/-! ### Finite facts checked by the kernel -/

theorem pairColor_lt : ∀ u v : Fin 11, u ≠ v → pairColor u.val v.val < 5 := by
  decide +kernel

theorem col_comm : ∀ u v : Fin 11, col u v = col v u := by
  decide +kernel

/-- Two pairs through a common vertex `a` with the same colour have their other
endpoints a two-step pair, hence non-adjacent in `G`. -/
theorem col_proper : ∀ a u v : Fin 11, a ≠ u → a ≠ v → G.Adj u v → col a u ≠ col a v := by
  decide +kernel

/-- The two-step graph `H` is triangle-free. -/
theorem shadow_triangleFree : ∀ a b c : Fin 11,
    a ≠ b → a ≠ c → b ≠ c → ¬ (G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) → False := by
  decide +kernel

theorem G_ne_top : G ≠ ⊤ := by
  intro h
  have : G.Adj 0 2 := by rw [h]; decide
  revert this
  decide

/-- A proper six-colouring of `G`: the row of colours at vertex `0`, plus a new
colour for `0`. -/
def six (v : Fin 11) : Fin 6 := if v = 0 then 5 else Fin.castSucc (col 0 v)

theorem six_proper : ∀ u v : Fin 11, G.Adj u v → six u ≠ six v := by
  decide +kernel

/-! ## Chromatic number of `G` -/

theorem G_colorable_six : G.Colorable 6 :=
  ⟨Coloring.mk six fun {u v} h => six_proper u v h⟩

theorem G_not_colorable_five : ¬ G.Colorable 5 := by
  rintro ⟨C⟩
  -- Pigeonhole: some colour class has at least three vertices.
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (Fin 11))) (t := (Finset.univ : Finset (Fin 5)))
    (f := fun v => C v) (n := 2) (fun _ _ => Finset.mem_univ _) (by decide)
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hd
  refine shadow_triangleFree a b d hab had hbd ?_
  rintro (h | h | h)
  · exact C.valid h (ha.trans hb.symm)
  · exact C.valid h (ha.trans hd.symm)
  · exact C.valid h (hb.trans hd.symm)

theorem chromaticNumber_G : G.chromaticNumber = 6 := by
  rw [show (6 : ℕ∞) = ((5 : ℕ) : ℕ∞) + 1 by rfl, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨G_colorable_six, G_not_colorable_five⟩

/-! ## Chromatic number of `F₂(G)` -/

/-- The five-colouring of the two-token graph: a pair gets the colour of the
cycle factor in which it is consecutive. -/
noncomputable def tokCol (A : {A : Finset (Fin 11) // A.card = 2}) : Fin 5 :=
  have h := Finset.card_eq_two.mp A.2
  col h.choose h.choose_spec.choose

theorem col_congr {x y x' y' : Fin 11} (hne : x' ≠ y')
    (hxy : ({x, y} : Finset (Fin 11)) = {x', y'}) : col x' y' = col x y := by
  have hx : x ∈ ({x', y'} : Finset (Fin 11)) := hxy ▸ by simp
  have hy : y ∈ ({x', y'} : Finset (Fin 11)) := hxy ▸ by simp
  have hx' : x' ∈ ({x, y} : Finset (Fin 11)) := hxy.symm ▸ by simp
  have hy' : y' ∈ ({x, y} : Finset (Fin 11)) := hxy.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hx' hy'
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rcases hy' with h' | h' <;> exact absurd h'.symm hne
  · rfl
  · exact col_comm _ _
  · rcases hx' with h' | h' <;> exact absurd h' hne

theorem tokCol_eq {A : {A : Finset (Fin 11) // A.card = 2}} {x y : Fin 11}
    (hA : A.1 = {x, y}) : tokCol A = col x y := by
  have h := Finset.card_eq_two.mp A.2
  exact col_congr h.choose_spec.choose_spec.1 (hA.symm.trans h.choose_spec.choose_spec.2)

/-- Two adjacent two-token configurations share one vertex `a`; their other
vertices form the moving edge. -/
theorem adj_structure {A B : Finset (Fin 11)} (hA : A.card = 2) (hB : B.card = 2)
    {u v : Fin 11} (huv : u ≠ v) (h : symmDiff A B = {u, v}) :
    ∃ a p q, A = {a, p} ∧ B = {a, q} ∧ a ≠ p ∧ a ≠ q ∧
      ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) := by
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := symmDiff_def A B
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hcard : (A \ B).card + (B \ A).card = 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hsd, h, Finset.card_pair huv]
  have h1 : (A \ B).card + (A ∩ B).card = 2 := by
    rw [Finset.card_sdiff_add_card_inter, hA]
  have h2 : (B \ A).card + (A ∩ B).card = 2 := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hB]
  have e1 : (A \ B).card = 1 := by omega
  have e2 : (B \ A).card = 1 := by omega
  have e3 : (A ∩ B).card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp e1
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp e2
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp e3
  have hpA : p ∈ A ∧ p ∉ B := by
    have : p ∈ A \ B := by rw [hp]; simp
    simpa using this
  have hqB : q ∈ B ∧ q ∉ A := by
    have : q ∈ B \ A := by rw [hq]; simp
    simpa using this
  have haAB : a ∈ A ∧ a ∈ B := by
    have : a ∈ A ∩ B := by rw [ha]; simp
    simpa using this
  have hAeq : A = {a, p} := by
    rw [← Finset.sdiff_union_inter A B, hp, ha]
    exact Finset.pair_comm p a ▸ rfl
  have hBeq : B = {a, q} := by
    rw [← Finset.sdiff_union_inter B A, hq, Finset.inter_comm, ha]
    exact Finset.pair_comm q a ▸ rfl
  have hpq : ({p, q} : Finset (Fin 11)) = {u, v} := by
    rw [← h, hsd, hp, hq]; rfl
  refine ⟨a, p, q, hAeq, hBeq, ?_, ?_, ?_⟩
  · rintro rfl; exact hpA.2 haAB.2
  · rintro rfl; exact hqB.2 haAB.1
  · have hpne : p ≠ q := by rintro rfl; exact hpA.2 hqB.1
    have hu : u ∈ ({p, q} : Finset (Fin 11)) := hpq ▸ by simp
    have hp' : p ∈ ({u, v} : Finset (Fin 11)) := hpq ▸ by simp
    have hq' : q ∈ ({u, v} : Finset (Fin 11)) := hpq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hp' hq'
    rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
    · exact absurd rfl hpne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hpne

theorem tokCol_proper {A B : {A : Finset (Fin 11) // A.card = 2}}
    (h : (tokenGraph 2 G).Adj A B) : tokCol A ≠ tokCol B := by
  obtain ⟨u, v, huv, hsd⟩ := h
  obtain ⟨a, p, q, hA, hB, hap, haq, hpq⟩ :=
    adj_structure A.2 B.2 huv.1 hsd
  rw [tokCol_eq hA, tokCol_eq hB]
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact col_proper a p q hap haq huv
  · exact col_proper a p q hap haq huv.symm

theorem token_colorable_five : (tokenGraph 2 G).Colorable 5 :=
  ⟨Coloring.mk tokCol fun h => tokCol_proper h⟩

/-- Fixing a token at `0` embeds `G - 0` in `F₂(G)`, so a four-colouring of
`F₂(G)` would give a five-colouring of `G`. -/
theorem token_not_colorable_four : ¬ (tokenGraph 2 G).Colorable 4 := by
  rintro ⟨D⟩
  have hpair : ∀ v : Fin 11, v ≠ 0 → ({0, v} : Finset (Fin 11)).card = 2 :=
    fun v hv => Finset.card_pair (Ne.symm hv)
  let g : Fin 11 → Fin 5 := fun v =>
    if hv : v = 0 then 4 else Fin.castSucc (D ⟨{0, v}, hpair v hv⟩)
  apply G_not_colorable_five
  refine ⟨Coloring.mk g fun {u v} huv => ?_⟩
  by_cases hu : u = 0
  · subst hu
    have hv : v ≠ 0 := fun h => huv.1 h.symm
    simp only [g, ↓reduceDIte, hv]
    exact fun h => (Fin.castSucc_lt_last _).ne h.symm
  by_cases hv : v = 0
  · subst hv
    simp only [g, ↓reduceDIte, hu]
    exact fun h => (Fin.castSucc_lt_last _).ne h
  simp only [g, hu, hv, ↓reduceDIte]
  intro heq
  have hadj : (tokenGraph 2 G).Adj ⟨{0, u}, hpair u hu⟩ ⟨{0, v}, hpair v hv⟩ := by
    refine ⟨u, v, huv, ?_⟩
    ext t
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    have := huv.1
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> tauto
    · rintro (rfl | rfl)
      · exact Or.inl ⟨Or.inr rfl, by tauto⟩
      · exact Or.inr ⟨Or.inr rfl, by tauto⟩
  exact D.valid hadj (Fin.castSucc_injective _ heq)

theorem chromaticNumber_tokenGraph : (tokenGraph 2 G).chromaticNumber = 5 := by
  rw [show (5 : ℕ∞) = ((4 : ℕ) : ℕ∞) + 1 by rfl, chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨token_colorable_five, token_not_colorable_four⟩

/-! ## `G` is connected

This is not needed for the refutation; it rules out any reading of the
conjecture restricted to connected base graphs. -/

theorem G_diameter_two : ∀ u v : Fin 11, u ≠ v → G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v := by
  decide +kernel

theorem G_connected : G.Connected := by
  refine Connected.mk fun u v => ?_
  by_cases huv : u = v
  · exact huv ▸ Reachable.refl u
  rcases G_diameter_two u v huv with h | ⟨w, h1, h2⟩
  · exact h.reachable
  · exact h1.reachable.trans h2.reachable

/-! ## The conjecture is false -/

/-- A connected eleven-vertex graph, not complete, with `χ(G) = 6` and `χ(F₂(G)) = 5`. -/
theorem counterexample :
    G ≠ ⊤ ∧ G.Connected ∧ G.chromaticNumber = 6 ∧ (tokenGraph 2 G).chromaticNumber = 5 :=
  ⟨G_ne_top, G_connected, chromaticNumber_G, chromaticNumber_tokenGraph⟩

/-- Conjecture A.1 of Fernandes et al. is false. -/
theorem not_conjectureA1 : ¬ ConjectureA1 := by
  intro h
  have hlt : (tokenGraph 2 G).chromaticNumber < G.chromaticNumber := by
    rw [chromaticNumber_G, chromaticNumber_tokenGraph]; decide
  exact G_ne_top (h (Fin 11) G hlt).1

/-- The two-sided classification fails as well. -/
theorem not_conjectureA1Iff : ¬ ConjectureA1Iff := fun h =>
  not_conjectureA1 fun V _ _ G hlt => (h V G).mp hlt

end FernandesTwoToken

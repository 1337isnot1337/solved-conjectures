import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-!
# The one-vertex interval for Simonovits's deletion parameter (Erdős problem 1011)

This file formalizes part of Section 1 of `results/erdos-1011/PROOF.md`: the Mycielskian
preserves triangle-freeness and raises the chromatic number by one, and
`h (r - 2) ≤ g r ≤ h (r - 2) + 1` for `r ≥ 3`, where `h k` is the least order of a
triangle-free graph of chromatic number at least `k`, and `g r` is the least number of
vertices whose removal makes some triangle-free graph of chromatic number at least `r`
bipartite.

The edge-count bound on `M_r(n)` stated in the same section is not formalized.
-/

namespace Erdos1011Mycielskian

open SimpleGraph

variable {V : Type*}

/-! ### The Mycielskian -/

/-- Vertices of the Mycielskian: originals, shadows and one apex. -/
abbrev MycVertex (V : Type*) := V ⊕ V ⊕ Unit

/-- Adjacency of the Mycielskian: the originals keep the edges of `G`, the shadow of `v`
is joined to the original neighbours of `v`, and the apex is joined to all shadows. -/
def mycAdj (G : SimpleGraph V) : MycVertex V → MycVertex V → Prop
  | .inl u, .inl v => G.Adj u v
  | .inl u, .inr (.inl v) => G.Adj u v
  | .inr (.inl u), .inl v => G.Adj u v
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => True
  | _, _ => False

/-- The Mycielskian `μ(G)`. -/
def mycielskian (G : SimpleGraph V) : SimpleGraph (MycVertex V) where
  Adj := mycAdj G
  symm := ⟨by
    rintro (u | u | u) (v | v | v) h <;> simp only [mycAdj] at h ⊢ <;> exact h.symm⟩
  loopless := ⟨by
    rintro (u | u | u) h <;> simp only [mycAdj] at h
    exact G.loopless.irrefl _ h⟩

/-- The Mycielskian of a triangle-free graph is triangle-free. -/
theorem mycielskian_cliqueFree_three (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    (mycielskian G).CliqueFree 3 := by
  classical
  have tri : ∀ a b c : V, G.Adj a b → G.Adj a c → G.Adj b c → False := fun a b c hab hac hbc =>
    hG {a, b, c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
  change mycAdj G a b at hab
  change mycAdj G a c at hac
  change mycAdj G b c at hbc
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c <;>
    simp only [mycAdj] at hab hac hbc <;> exact tri _ _ _ hab hac hbc

/-- A `k`-coloring of `G` gives a `(k + 1)`-coloring of `μ(G)`. -/
theorem mycielskian_colorable_succ {G : SimpleGraph V} {k : ℕ} (hG : G.Colorable k) :
    (mycielskian G).Colorable (k + 1) := by
  obtain ⟨c⟩ := hG
  let col : MycVertex V → Fin (k + 1)
    | .inl v => (c v).castSucc
    | .inr (.inl v) => (c v).castSucc
    | .inr (.inr _) => Fin.last k
  refine ⟨Coloring.mk col ?_⟩
  intro a b hab
  change mycAdj G a b at hab
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp only [mycAdj] at hab
  all_goals simp only [col, ne_eq]
  all_goals first
    | exact fun h => c.valid hab (Fin.castSucc_injective _ h)
    | exact Fin.castSucc_ne_last _
    | exact (Fin.castSucc_ne_last _).symm

/-- A `(k + 1)`-coloring of `μ(G)` gives a `k`-coloring of `G`. -/
theorem colorable_of_mycielskian_colorable_succ {G : SimpleGraph V} {k : ℕ}
    (hG : (mycielskian G).Colorable (k + 1)) : G.Colorable k := by
  classical
  obtain ⟨c⟩ := hG
  set x : Fin (k + 1) := c (.inr (.inr ())) with hx
  have hsh : ∀ v : V, c (.inr (.inl v)) ≠ x := fun v =>
    c.valid (show mycAdj G (.inr (.inl v)) (.inr (.inr ())) from trivial)
  let d : V → Fin (k + 1) := fun v => if c (.inl v) = x then c (.inr (.inl v)) else c (.inl v)
  have hd : ∀ v, d v ≠ x := by
    intro v
    simp only [d]
    split
    · exact hsh v
    · assumption
  have hvalid : ∀ u v, G.Adj u v → d u ≠ d v := by
    intro u v huv
    have h1 : c (.inl u) ≠ c (.inl v) :=
      c.valid (show mycAdj G (.inl u) (.inl v) from huv)
    have h2 : c (.inr (.inl u)) ≠ c (.inl v) :=
      c.valid (show mycAdj G (.inr (.inl u)) (.inl v) from huv)
    have h3 : c (.inl u) ≠ c (.inr (.inl v)) :=
      c.valid (show mycAdj G (.inl u) (.inr (.inl v)) from huv)
    simp only [d]
    split <;> split
    · rename_i hu hv
      exact absurd (hu.trans hv.symm) h1
    · exact h2
    · exact h3
    · exact h1
  have : (G.Coloring {y : Fin (k + 1) // y ≠ x}) :=
    Coloring.mk (fun v => ⟨d v, hd v⟩) fun huv h => hvalid _ _ huv (Subtype.ext_iff.1 h)
  have hcard : Fintype.card {y : Fin (k + 1) // y ≠ x} = k := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  exact hcard ▸ this.colorable

theorem mycielskian_colorable_succ_iff (G : SimpleGraph V) (k : ℕ) :
    (mycielskian G).Colorable (k + 1) ↔ G.Colorable k :=
  ⟨colorable_of_mycielskian_colorable_succ, mycielskian_colorable_succ⟩

/-- The Mycielskian raises the chromatic number by exactly one. -/
theorem mycielskian_chromaticNumber (G : SimpleGraph V) :
    (mycielskian G).chromaticNumber = G.chromaticNumber + 1 := by
  refine le_antisymm ?_ ?_
  · cases h : G.chromaticNumber using ENat.recTopCoe with
    | top => simp
    | coe k =>
      have hk : G.Colorable k := chromaticNumber_le_iff_colorable.1 h.le
      exact_mod_cast chromaticNumber_le_iff_colorable.2 (mycielskian_colorable_succ hk)
  · cases h : (mycielskian G).chromaticNumber using ENat.recTopCoe with
    | top => simp
    | coe m =>
      have hm : (mycielskian G).Colorable m := chromaticNumber_le_iff_colorable.1 h.le
      cases m with
      | zero =>
        obtain ⟨c⟩ := hm
        exact (c (.inr (.inr ()))).elim0
      | succ k =>
        have hk := chromaticNumber_le_iff_colorable.2
          (colorable_of_mycielskian_colorable_succ hm)
        push_cast
        gcongr

/-! ### The two parameters -/

/-- The least number of vertices whose removal from `G` leaves a bipartite graph. -/
noncomputable def tau (G : SimpleGraph V) : ℕ :=
  sInf {t | ∃ S : Finset V, S.card = t ∧ (G.induce (↑S : Set V)ᶜ).Colorable 2}

/-- The least order of a triangle-free graph with chromatic number at least `k`. -/
noncomputable def h (k : ℕ) : ℕ :=
  sInf {n | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ (k : ℕ∞) ≤ G.chromaticNumber}

/-- Simonovits's parameter: the least value of `tau G` over triangle-free graphs `G` with
chromatic number at least `r`. -/
noncomputable def g (r : ℕ) : ℕ :=
  sInf {t | ∃ n, ∃ G : SimpleGraph (Fin n),
    G.CliqueFree 3 ∧ (r : ℕ∞) ≤ G.chromaticNumber ∧ tau G = t}

/-- Transport of the two hypotheses to the vertex type `Fin (card V)`. -/
private lemma overFin_spec [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3) {k : ℕ}
    (hk : (k : ℕ∞) ≤ G.chromaticNumber) :
    (G.overFin rfl).CliqueFree 3 ∧ (k : ℕ∞) ≤ (G.overFin rfl).chromaticNumber := by
  let e := G.overFinIso (rfl : Fintype.card V = Fintype.card V)
  refine ⟨hG.comap ⟨e.symm.toEmbedding.toCopy⟩, hk.trans ?_⟩
  exact chromaticNumber_mono_of_hom e.toHom

/-- `h k` is at most the order of any finite triangle-free graph with chromatic number at
least `k`. -/
theorem h_le_card [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3) {k : ℕ}
    (hk : (k : ℕ∞) ≤ G.chromaticNumber) : h k ≤ Fintype.card V :=
  Nat.sInf_le ⟨G.overFin rfl, overFin_spec G hG hk⟩

/-- Iterating the Mycielskian from the empty graph gives a triangle-free graph on
`2 ^ k - 1` vertices with chromatic number at least `k`. -/
theorem exists_witness (k : ℕ) :
    ∃ G : SimpleGraph (Fin (2 ^ k - 1)), G.CliqueFree 3 ∧ (k : ℕ∞) ≤ G.chromaticNumber := by
  induction k with
  | zero => exact ⟨⊥, cliqueFree_bot (by norm_num), by simp⟩
  | succ k ih =>
    obtain ⟨G, hG, hk⟩ := ih
    have hk' : ((k + 1 : ℕ) : ℕ∞) ≤ (mycielskian G).chromaticNumber := by
      rw [mycielskian_chromaticNumber]
      push_cast
      gcongr
    have hcard : Fintype.card (MycVertex (Fin (2 ^ k - 1))) = 2 ^ (k + 1) - 1 := by
      have := Nat.one_le_two_pow (n := k)
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, pow_succ]
      omega
    have := overFin_spec _ (mycielskian_cliqueFree_three G hG) hk'
    rw [← hcard]
    exact ⟨_, this⟩

theorem h_le_two_pow_sub_one (k : ℕ) : h k ≤ 2 ^ k - 1 :=
  Nat.sInf_le (exists_witness k)

/-- The infimum defining `h k` is attained. -/
theorem h_spec (k : ℕ) :
    ∃ G : SimpleGraph (Fin (h k)), G.CliqueFree 3 ∧ (k : ℕ∞) ≤ G.chromaticNumber :=
  Nat.sInf_mem (s := {n | ∃ G : SimpleGraph (Fin n),
    G.CliqueFree 3 ∧ (k : ℕ∞) ≤ G.chromaticNumber}) ⟨_, exists_witness k⟩

/-- A finite graph has a deletion set of size `tau G` leaving a bipartite graph. -/
theorem tau_spec [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = tau G ∧ (G.induce (↑S : Set V)ᶜ).Colorable 2 := by
  refine Nat.sInf_mem (s := {t | ∃ S : Finset V, S.card = t ∧
    (G.induce (↑S : Set V)ᶜ).Colorable 2}) ⟨_, Finset.univ, rfl, ?_⟩
  exact ⟨Coloring.mk (fun _ => 0) fun {v} _ => absurd (Finset.mem_univ v.1) v.2⟩

theorem tau_le_card_of_colorable (G : SimpleGraph V) (S : Finset V)
    (hS : (G.induce (↑S : Set V)ᶜ).Colorable 2) : tau G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- `g r` is at most `tau G` for every finite triangle-free graph `G` with chromatic number
at least `r`. -/
theorem g_le_tau [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3) {r : ℕ}
    (hr : (r : ℕ∞) ≤ G.chromaticNumber) : g r ≤ tau G := by
  classical
  obtain ⟨S, hcard, hS⟩ := tau_spec G
  let e := G.overFinIso (rfl : Fintype.card V = Fintype.card V)
  have htau : tau (G.overFin rfl) ≤ S.card := by
    refine (tau_le_card_of_colorable _ (S.map e.toEquiv.toEmbedding) ?_).trans_eq
      (Finset.card_map _)
    have hmaps : ∀ v ∈ (↑(S.map e.toEquiv.toEmbedding) : Set _)ᶜ, e.symm v ∈ (↑S : Set V)ᶜ :=
      fun v hv hmem => hv (Finset.mem_coe.2 (Finset.mem_map.2 ⟨_, hmem, e.apply_symm_apply v⟩))
    let φ : (G.overFin rfl).induce (↑(S.map e.toEquiv.toEmbedding) : Set _)ᶜ →g
        G.induce (↑S : Set V)ᶜ :=
      { toFun := fun v => ⟨e.symm v.1, hmaps v.1 v.2⟩
        map_rel' := fun huv => e.symm.map_adj_iff.2 huv }
    exact hS.of_hom φ
  have hspec := overFin_spec G hG hr
  have hmem : tau (G.overFin rfl) ∈ {t | ∃ n, ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 3 ∧ (r : ℕ∞) ≤ G.chromaticNumber ∧ tau G = t} :=
    ⟨_, G.overFin rfl, hspec.1, hspec.2, rfl⟩
  exact (Nat.sInf_le hmem).trans (hcard ▸ htau)

/-- The infimum defining `g r` is attained. -/
theorem g_spec (r : ℕ) : ∃ n, ∃ G : SimpleGraph (Fin n),
    G.CliqueFree 3 ∧ (r : ℕ∞) ≤ G.chromaticNumber ∧ tau G = g r := by
  obtain ⟨G, hG, hr⟩ := exists_witness r
  exact Nat.sInf_mem (s := {t | ∃ n, ∃ G : SimpleGraph (Fin n),
    G.CliqueFree 3 ∧ (r : ℕ∞) ≤ G.chromaticNumber ∧ tau G = t}) ⟨_, _, G, hG, hr, rfl⟩

/-! ### Lower bound -/

/-- If deleting `S` leaves a bipartite graph and `G[S]` is `k`-colorable, then `G` is
`(k + 2)`-colorable. -/
theorem colorable_add_two (G : SimpleGraph V) (S : Set V) {k : ℕ}
    (hS : (G.induce S).Colorable k) (hT : (G.induce Sᶜ).Colorable 2) :
    G.Colorable (k + 2) := by
  classical
  obtain ⟨a⟩ := hS
  obtain ⟨b⟩ := hT
  let col : V → Fin k ⊕ Fin 2 := fun v =>
    if hv : v ∈ S then .inl (a ⟨v, hv⟩) else .inr (b ⟨v, hv⟩)
  have C : G.Coloring (Fin k ⊕ Fin 2) := by
    refine Coloring.mk col fun {u v} huv => ?_
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp only [col, hu, hv, dite_true, dite_false, ne_eq, reduceCtorEq, not_false_eq_true,
        Sum.inl.injEq, Sum.inr.injEq]
    · exact a.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv
    · exact b.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv
  simpa using C.colorable

/-- Every bipartizing deletion set of a triangle-free graph with chromatic number at least
`r` has at least `h (r - 2)` vertices. -/
theorem h_le_card_of_colorable (G : SimpleGraph V) (hG : G.CliqueFree 3) {r : ℕ} (hr3 : 3 ≤ r)
    (hr : (r : ℕ∞) ≤ G.chromaticNumber) (S : Finset V)
    (hS : (G.induce (↑S : Set V)ᶜ).Colorable 2) : h (r - 2) ≤ S.card := by
  have hchi : ((r - 2 : ℕ) : ℕ∞) ≤ (G.induce (↑S : Set V)).chromaticNumber := by
    by_contra hlt
    rw [not_le] at hlt
    have h3 : (G.induce (↑S : Set V)).chromaticNumber ≤ (r - 3 : ℕ) := by
      have : r - 2 = r - 3 + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one] at hlt
      exact (ENat.lt_add_one_iff (ENat.natCast_ne_top _)).1 hlt
    have hcol := colorable_add_two G _ (chromaticNumber_le_iff_colorable.1 h3) hS
    have := hr.trans (chromaticNumber_le_iff_colorable.2 hcol)
    rw [Nat.cast_le] at this
    omega
  have hfree : (G.induce (↑S : Set V)).CliqueFree 3 :=
    hG.comap ⟨(Embedding.induce (↑S : Set V)).toCopy⟩
  have := h_le_card (V := (↑S : Set V)) _ hfree hchi
  simpa using this

/-! ### Upper bound -/

/-- In `μ(μ(H))`, deleting the original vertices of `H` and the first apex leaves a
bipartite graph. -/
theorem exists_deletion_mycielskian_twice [Fintype V] (H : SimpleGraph V) :
    ∃ S : Finset (MycVertex (MycVertex V)), S.card = Fintype.card V + 1 ∧
      ((mycielskian (mycielskian H)).induce (↑S : Set _)ᶜ).Colorable 2 := by
  classical
  let f : V ⊕ Unit → MycVertex (MycVertex V) :=
    Sum.elim (fun v => .inl (.inl v)) (fun _ => .inl (.inr (.inr ())))
  have hf : Function.Injective f := by
    rintro (a | a) (b | b) hab <;> simp [f] at hab ⊢
    exact hab
  refine ⟨Finset.univ.map ⟨f, hf⟩, by simp, ?_⟩
  -- colour the second shadows `1` and everything else `0`
  let col : MycVertex (MycVertex V) → Fin 2
    | .inr (.inl _) => 1
    | _ => 0
  refine ⟨Coloring.mk (fun v => col v.1) ?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hmem : ∀ x : V ⊕ Unit, f x ∈ (↑(Finset.univ.map ⟨f, hf⟩) : Set _) := fun x => by simp
  have ha1 : ∀ x, a ≠ f x := fun x hx => ha (hx ▸ hmem x)
  have hb1 : ∀ x, b ≠ f x := fun x hx => hb (hx ▸ hmem x)
  change mycAdj (mycielskian H) a b at hab
  change col a ≠ col b
  rcases a with (a | a | a) | a | a <;> rcases b with (b | b | b) | b | b <;>
    first
    | exact absurd rfl (ha1 (.inl _))
    | exact absurd rfl (hb1 (.inl _))
    | exact absurd rfl (ha1 (.inr ()))
    | exact absurd rfl (hb1 (.inr ()))
    | (simp [col]; done)
    | exact (show False from hab).elim

/-! ### The interval -/

/-- Lower bound: `h (r - 2) ≤ g r` for `r ≥ 3`. -/
theorem h_le_g (r : ℕ) (hr3 : 3 ≤ r) : h (r - 2) ≤ g r := by
  obtain ⟨n, G, hG, hr, htau⟩ := g_spec r
  obtain ⟨S, hcard, hS⟩ := tau_spec G
  rw [← htau, ← hcard]
  exact h_le_card_of_colorable G hG hr3 hr S hS

/-- Upper bound: `g r ≤ h (r - 2) + 1` for `r ≥ 2`. -/
theorem g_le_h_add_one (r : ℕ) (hr2 : 2 ≤ r) : g r ≤ h (r - 2) + 1 := by
  obtain ⟨H, hH, hchi⟩ := h_spec (r - 2)
  have hr : (r : ℕ∞) ≤ (mycielskian (mycielskian H)).chromaticNumber := by
    rw [mycielskian_chromaticNumber, mycielskian_chromaticNumber]
    have : r = r - 2 + 1 + 1 := by omega
    conv_lhs => rw [this]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    gcongr
  obtain ⟨S, hcard, hS⟩ := exists_deletion_mycielskian_twice H
  refine (g_le_tau _ (mycielskian_cliqueFree_three _ (mycielskian_cliqueFree_three _ hH))
    hr).trans ((tau_le_card_of_colorable _ S hS).trans ?_)
  rw [hcard, Fintype.card_fin]

/-- **The one-vertex interval**: `h (r - 2) ≤ g r ≤ h (r - 2) + 1` for every `r ≥ 3`. -/
theorem g_mem_interval (r : ℕ) (hr : 3 ≤ r) : h (r - 2) ≤ g r ∧ g r ≤ h (r - 2) + 1 :=
  ⟨h_le_g r hr, g_le_h_add_one r (by omega)⟩

end Erdos1011Mycielskian

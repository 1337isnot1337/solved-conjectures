import Conjectures.FaithfulUniversalGraphs.Separation

/-!
# Isomorphism classes

`numClasses t n` is the number `g(n)` of graphs with `n` vertices and without a `K_t` minor, up to isomorphism.

* `numClasses_le_of_arcs`: the bound from the number of edges.
* `numClasses_le_sum`: the recursion from a balanced separation.
* `exists_universal`: there is a graph without a `K_t` minor on `g(n) n` vertices that contains all these graphs.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass ApexForestBlowups

variable {t n : ℕ}

/-- Isomorphism of graphs on `Fin n` without a `K_t` minor. -/
def isoSetoid (t n : ℕ) : Setoid {G : SimpleGraph (Fin n) // NoMinor t G} where
  r G H := Nonempty (G.1 ≃g H.1)
  iseqv := ⟨fun _ => ⟨Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-- The isomorphism classes of graphs with `n` vertices and without a `K_t` minor. -/
abbrev Classes (t n : ℕ) := Quotient (isoSetoid t n)

/-- The number `g(n)` of isomorphism classes. -/
noncomputable def numClasses (t n : ℕ) : ℕ := Nat.card (Classes t n)

/-- A graph in the class. -/
noncomputable def rep (c : Classes t n) : SimpleGraph (Fin n) := c.out.1

lemma noMinor_rep (c : Classes t n) : NoMinor t (rep c) := c.out.2

lemma exists_iso_rep {G : SimpleGraph (Fin n)} (hG : NoMinor t G) :
    ∃ c : Classes t n, Nonempty (rep c ≃g G) :=
  ⟨Quotient.mk _ ⟨G, hG⟩, Quotient.exact (Quotient.out_eq (Quotient.mk (isoSetoid t n) ⟨G, hG⟩))⟩

lemma eq_of_iso_rep {c d : Classes t n} (h : Nonempty (rep c ≃g rep d)) : c = d := by
  rw [← Quotient.out_eq c, ← Quotient.out_eq d]
  exact Quotient.sound h

/-- To bound the number of classes it suffices to describe the graphs up to isomorphism. -/
lemma numClasses_le {D : Type*} [Finite D] (R : D → SimpleGraph (Fin n) → Prop)
    (h1 : ∀ G, NoMinor t G → ∃ d, R d G) (h2 : ∀ d G H, R d G → R d H → Nonempty (G ≃g H)) :
    numClasses t n ≤ Nat.card D := by
  choose f hf using fun c : Classes t n => h1 (rep c) (noMinor_rep c)
  exact Nat.card_le_card_of_injective f fun c d h => eq_of_iso_rep (h2 _ _ _ (hf c) (h ▸ hf d))

lemma numClasses_mono {s : ℕ} (h : s ≤ t) : numClasses s n ≤ numClasses t n :=
  numClasses_le (fun c G => Nonempty (rep c ≃g G)) (fun _ hG => exists_iso_rep (noMinor_mono hG h))
    fun _ _ _ ⟨e⟩ ⟨e'⟩ => ⟨e.symm.trans e'⟩

/-- A finite set with at most `m` elements is given by a map from `Fin m`. -/
lemma exists_list {α : Type*} {T : Finset α} {m : ℕ} (h : T.card ≤ m) :
    ∃ c : Fin m → Option α, ∀ x, x ∈ T ↔ ∃ i, c i = some x := by
  refine ⟨fun i => if h : i.1 < T.card then some (T.equivFin.symm ⟨i, h⟩).1 else none, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · refine ⟨⟨T.equivFin ⟨x, hx⟩, (T.equivFin ⟨x, hx⟩).2.trans_le h⟩, ?_⟩
    simp
  · rintro ⟨i, hi⟩
    dsimp only at hi
    split_ifs at hi with h'
    exact Option.some.inj hi ▸ (T.equivFin.symm ⟨i, h'⟩).2

/-- **The bound from the number of edges.** -/
theorem numClasses_le_of_arcs {m : ℕ} (h : ∀ G : SimpleGraph (Fin n), NoMinor t G → arcs G ≤ m) :
    numClasses t n ≤ (n ^ 2 + 1) ^ m := by
  refine (numClasses_le (D := Fin m → Option (Fin n × Fin n))
    (fun c G => ∀ x y, G.Adj x y ↔ ∃ i, c i = some (x, y)) (fun G hG => ?_) fun c G H hG hH => ?_).trans ?_
  · obtain ⟨c, hc⟩ := exists_list (h G hG)
    exact ⟨c, fun x y => by rw [← hc]; simp⟩
  · have : G = H := by ext x y; rw [hG, hH]
    exact ⟨this ▸ Iso.refl⟩
  · simp [sq]

/-- `G` arises from `H₁` and `H₂` if the pairs of vertices in the list `c` are identified. -/
structure Glued {V : Type u} {n₁ n₂ σ : ℕ} (H₁ : SimpleGraph (Fin n₁)) (H₂ : SimpleGraph (Fin n₂))
    (c : Fin σ → Option (Fin n₁ × Fin n₂)) (G : SimpleGraph V) (α : Fin n₁ → V) (β : Fin n₂ → V) : Prop where
  injα : Function.Injective α
  injβ : Function.Injective β
  cover : ∀ v, (∃ i, α i = v) ∨ ∃ j, β j = v
  adjα : ∀ i i', H₁.Adj i i' ↔ G.Adj (α i) (α i')
  adjβ : ∀ j j', H₂.Adj j j' ↔ G.Adj (β j) (β j')
  adj : ∀ v w, G.Adj v w → (∃ i i', α i = v ∧ α i' = w) ∨ ∃ j j', β j = v ∧ β j' = w
  list : ∀ i j, α i = β j ↔ ∃ k, c k = some (i, j)

section Glue

variable {V W : Type u} {n₁ n₂ σ : ℕ} {H₁ : SimpleGraph (Fin n₁)} {H₂ : SimpleGraph (Fin n₂)}
  {c : Fin σ → Option (Fin n₁ × Fin n₂)} {G : SimpleGraph V} {α : Fin n₁ → V} {β : Fin n₂ → V}
  {G' : SimpleGraph W} {α' : Fin n₁ → W} {β' : Fin n₂ → W}

lemma Glued.exists_map (h : Glued H₁ H₂ c G α β) (h' : Glued H₁ H₂ c G' α' β') :
    ∃ f : V → W, (∀ i, f (α i) = α' i) ∧ ∀ j, f (β j) = β' j := by
  have key : ∀ v, ∃ w, (∀ i, α i = v → w = α' i) ∧ ∀ j, β j = v → w = β' j := by
    intro v
    rcases h.cover v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨α' i, fun i' hi' => by rw [h.injα hi'], fun j hj => (h'.list i j).2 ((h.list i j).1 hj.symm)⟩
    · exact ⟨β' j, fun i hi => ((h'.list i j).2 ((h.list i j).1 hi)).symm, fun j' hj' => by rw [h.injβ hj']⟩
  choose f h1 h2 using key
  exact ⟨f, fun i => h1 _ i rfl, fun j => h2 _ j rfl⟩

/-- The two graphs and the list determine the glued graph up to isomorphism. -/
lemma Glued.iso (h : Glued H₁ H₂ c G α β) (h' : Glued H₁ H₂ c G' α' β') : Nonempty (G ≃g G') := by
  obtain ⟨f, hf1, hf2⟩ := h.exists_map h'
  obtain ⟨g, hg1, hg2⟩ := h'.exists_map h
  refine ⟨⟨⟨f, g, fun v => ?_, fun w => ?_⟩, fun {v w} => ⟨fun hvw => ?_, fun hvw => ?_⟩⟩⟩
  · rcases h.cover v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [by rw [hf1, hg1], by rw [hf2, hg2]]
  · rcases h'.cover w with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [by rw [hg1, hf1], by rw [hg2, hf2]]
  · have hgf : ∀ v, g (f v) = v := fun v => by
      rcases h.cover v with ⟨i, rfl⟩ | ⟨j, rfl⟩
      exacts [by rw [hf1, hg1], by rw [hf2, hg2]]
    rw [← hgf v, ← hgf w]
    change G'.Adj (f v) (f w) at hvw
    rcases h'.adj _ _ hvw with ⟨i, i', hi, hi'⟩ | ⟨i, i', hi, hi'⟩
    · rw [← hi, ← hi', hg1, hg1]; rw [← hi, ← hi'] at hvw
      exact (h.adjα _ _).1 ((h'.adjα _ _).2 hvw)
    · rw [← hi, ← hi', hg2, hg2]; rw [← hi, ← hi'] at hvw
      exact (h.adjβ _ _).1 ((h'.adjβ _ _).2 hvw)
  · change G'.Adj (f v) (f w)
    rcases h.adj _ _ hvw with ⟨i, i', rfl, rfl⟩ | ⟨i, i', rfl, rfl⟩
    · rw [hf1, hf1]; exact (h'.adjα _ _).1 ((h.adjα _ _).2 hvw)
    · rw [hf2, hf2]; exact (h'.adjβ _ _).1 ((h.adjβ _ _).2 hvw)

end Glue

/-- An induced subgraph is a copy of the graph that represents its class. -/
lemma exists_param {V : Type u} {G : SimpleGraph V} (hG : NoMinor t G) (A : Finset V) :
    ∃ (c : Classes t A.card) (α : Fin A.card → V), Function.Injective α ∧ (∀ v, v ∈ A ↔ ∃ i, α i = v) ∧
      ∀ i i', (rep c).Adj i i' ↔ G.Adj (α i) (α i') := by
  let γ : Fin A.card → V := fun i => (A.equivFin.symm i).1
  have hγ : Function.Injective γ := Subtype.val_injective.comp A.equivFin.symm.injective
  obtain ⟨c, ⟨e⟩⟩ := exists_iso_rep (t := t) (G := G.comap γ)
    (noMinor_of_isContained hG ⟨⟨⟨γ, fun h => h⟩, hγ⟩⟩)
  refine ⟨c, γ ∘ e, hγ.comp e.injective, fun v => ⟨fun hv => ?_, ?_⟩, fun i i' => (e.map_rel_iff).symm⟩
  · exact ⟨e.symm (A.equivFin ⟨v, hv⟩), by simp [γ]⟩
  · rintro ⟨i, rfl⟩
    exact (A.equivFin.symm (e i)).2

/-- The pairs `(n₁, n₂)` of orders of the two parts of a balanced separation with at most `σ` common vertices. -/
noncomputable def pairs (n σ : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter fun p =>
    n ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ n + σ ∧ 3 * p.1 ≤ 2 * n + 3 * σ ∧ 3 * p.2 ≤ 2 * n + 3 * σ

/-- A balanced separation describes a graph as two glued graphs. -/
lemma exists_glued {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : NoMinor t G) {σ : ℕ}
    (hn : Fintype.card V = n) (h0 : 0 < n) (hσ : ((t : ℝ) + 1) ^ 2 * √n < σ + 1) :
    ∃ p ∈ pairs n σ, ∃ (c₁ : Classes t p.1) (c₂ : Classes t p.2) (l : Fin σ → Option (Fin p.1 × Fin p.2)),
      ∃ α β, Glued (rep c₁) (rep c₂) l G α β := by
  obtain ⟨A, B, hAB, hsep, hs, hA, hB⟩ := exists_separation hG (by omega)
  rw [hn] at hs hA hB
  have hs' : (A ∩ B).card ≤ σ := by
    have : ((A ∩ B).card : ℝ) < (σ + 1 : ℕ) := by push_cast; exact hs.trans_lt hσ
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have h1 := card_union_add_card_inter A B
  rw [hAB, card_univ, hn] at h1
  have h2 := card_sdiff_add_card_inter A B
  have h3 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h3
  have h4 : A.card ≤ n := hn ▸ card_le_univ A
  have h5 : B.card ≤ n := hn ▸ card_le_univ B
  obtain ⟨c₁, α, hα, hα', hα''⟩ := exists_param hG A
  obtain ⟨c₂, β, hβ, hβ', hβ''⟩ := exists_param hG B
  obtain ⟨l, hl⟩ := exists_list (T := univ.filter fun x : Fin A.card × Fin B.card => α x.1 = β x.2) (m := σ) (by
    refine le_trans (card_le_card_of_injOn (fun x => α x.1) (t := A ∩ B) (fun x hx => ?_) fun x hx y hy hxy => ?_) hs'
    · have hx := (mem_filter.1 hx).2
      exact mem_coe.2 (mem_inter.2 ⟨(hα' _).2 ⟨_, rfl⟩, (hβ' _).2 ⟨_, hx.symm⟩⟩)
    · have hx := (mem_filter.1 hx).2
      have hy := (mem_filter.1 hy).2
      exact Prod.ext (hα hxy) (hβ (hx.symm.trans (Eq.trans hxy hy))))
  have hcov : ∀ v, v ∈ A ∨ v ∈ B := fun v => mem_union.1 (hAB ▸ mem_univ v)
  refine ⟨(A.card, B.card), mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (by change A.card < _; omega),
    mem_range.2 (by change B.card < _; omega)⟩, by dsimp only; omega⟩, c₁, c₂, l, α, β, hα, hβ,
    fun v => ?_, hα'', hβ'', fun v w hvw => ?_, fun i j => ?_⟩
  · exact (hcov v).imp (hα' v).1 (hβ' v).1
  · have key : (v ∈ A ∧ w ∈ A) ∨ (v ∈ B ∧ w ∈ B) := by
      by_contra! hc
      rcases hcov v with hv | hv
      · have hw := hc.1 hv
        have hw' := (hcov w).resolve_left hw
        exact hsep v hv (fun h => hc.2 h hw') w hw' hw hvw
      · have hw := hc.2 hv
        have hw' := (hcov w).resolve_right hw
        exact hsep w hw' hw v hv (fun h => hc.1 h hw') hvw.symm
    rcases key with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨i, hi⟩ := (hα' v).1 h
      obtain ⟨i', hi'⟩ := (hα' w).1 h'
      exact .inl ⟨i, i', hi, hi'⟩
    · obtain ⟨i, hi⟩ := (hβ' v).1 h
      obtain ⟨i', hi'⟩ := (hβ' w).1 h'
      exact .inr ⟨i, i', hi, hi'⟩
  · rw [← hl]; simp

/-- **The recursion.** -/
theorem numClasses_le_sum {σ : ℕ} (hn : 0 < n) (hσ : ((t : ℝ) + 1) ^ 2 * √n < σ + 1) :
    numClasses t n ≤ ∑ p ∈ pairs n σ, numClasses t p.1 * (numClasses t p.2 * (p.1 * p.2 + 1) ^ σ) := by
  have hcard : Nat.card ((p : pairs n σ) × (Classes t p.1.1 × (Classes t p.1.2 ×
      (Fin σ → Option (Fin p.1.1 × Fin p.1.2))))) =
      ∑ p ∈ pairs n σ, numClasses t p.1 * (numClasses t p.2 * (p.1 * p.2 + 1) ^ σ) := by
    rw [Nat.card_sigma, ← sum_coe_sort (pairs n σ)]
    refine sum_congr rfl fun p _ => ?_
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin σ → _)]
    simp [numClasses]
  rw [← hcard]
  refine numClasses_le (fun d G => ∃ α β, Glued (rep d.2.1) (rep d.2.2.1) d.2.2.2 G α β) (fun G hG => ?_)
    fun d G H ⟨_, _, h⟩ ⟨_, _, h'⟩ => h.iso h'
  obtain ⟨p, hp, c₁, c₂, l, α, β, h⟩ := exists_glued hG (Fintype.card_fin n) hn hσ
  exact ⟨⟨⟨p, hp⟩, c₁, c₂, l⟩, α, β, h⟩

/-- The disjoint union of the graphs that represent the classes. -/
def unionGraph (t n : ℕ) : SimpleGraph (Classes t n × Fin n) where
  Adj p q := p.1 = q.1 ∧ (rep p.1).Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.1 ▸ h.2.symm⟩⟩
  loopless := ⟨fun p h => (rep p.1).loopless.irrefl _ h.2⟩

lemma noMinor_unionGraph (ht : 0 < t) : NoMinor t (unionGraph t n) := by
  rintro ⟨B, hB⟩
  obtain ⟨⟨c, x⟩, hx⟩ := Conn.nonempty (hB.connected ⟨0, ht⟩)
  have hfib : ∀ i, (∃ p ∈ B i, p.1 = c) → ∀ p ∈ B i, p.1 = c := by
    rintro i hi p hp
    by_contra hne
    obtain ⟨a, -, ha, b, -, hb, hab⟩ := Conn.exists_adj (hB.connected i) (A := {p | p.1 = c}) hi ⟨p, hp, hne⟩
    exact hb (hab.1.symm.trans ha)
  have hall : ∀ i, ∀ p ∈ B i, p.1 = c := by
    intro i
    by_cases hi : i = ⟨0, ht⟩
    · exact hi ▸ hfib _ ⟨_, hx, rfl⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := hB.edge ⟨0, ht⟩ i (Ne.symm hi)
      exact hfib i ⟨b, hb, hab.1 ▸ hfib _ ⟨_, hx, rfl⟩ a ha⟩
  refine noMinor_rep c ⟨fun i => {x | (c, x) ∈ B i}, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · refine (connected_iff_cut _ _).2 ⟨?_, fun A ha hb => ?_⟩
    · obtain ⟨⟨d, y⟩, hy⟩ := Conn.nonempty (hB.connected i)
      obtain rfl : d = c := hall i _ hy
      exact ⟨y, hy⟩
    · obtain ⟨a, ha, ha'⟩ := ha
      obtain ⟨b, hb, hb'⟩ := hb
      obtain ⟨⟨d, y⟩, hy, hyA, ⟨e, z⟩, hz, hzA, hyz⟩ := Conn.exists_adj (hB.connected i) (A := {p | p.2 ∈ A})
        ⟨_, ha, ha'⟩ ⟨_, hb, hb'⟩
      obtain rfl : d = c := hall i _ hy
      obtain rfl : e = d := hall i _ hz
      exact ⟨y, hy, hyA, z, hz, hzA, hyz.2⟩
  · exact Set.disjoint_left.2 fun y hy hy' => Set.disjoint_left.1 (hB.disjoint i j hij) hy hy'
  · obtain ⟨⟨d, y⟩, hy, ⟨e, z⟩, hz, hyz⟩ := hB.edge i j hij
    obtain rfl : d = c := hall i _ hy
    obtain rfl : e = d := hall j _ hz
    exact ⟨y, hy, z, hz, hyz.2⟩

/-- **The universal graph.** -/
theorem exists_universal (ht : 0 < t) (n : ℕ) : ∃ U : SimpleGraph (Fin (numClasses t n * n)), NoMinor t U ∧
    ∀ G : SimpleGraph (Fin n), NoMinor t G → G ⊑ U := by
  have h1 : Nat.card (Classes t n × Fin n) = numClasses t n * n := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]; rfl
  let e : Classes t n × Fin n ≃ Fin (numClasses t n * n) := Finite.equivFinOfCardEq h1
  have i : (unionGraph t n).map e.toEmbedding ≃g unionGraph t n := (Iso.map e (unionGraph t n)).symm
  refine ⟨(unionGraph t n).map e.toEmbedding, noMinor_of_isContained (noMinor_unionGraph ht) ⟨i.toCopy⟩,
    fun G hG => ?_⟩
  obtain ⟨c, ⟨f⟩⟩ := exists_iso_rep hG
  let φ : G →g unionGraph t n := ⟨fun x => (c, f.symm x), fun h => And.intro rfl (f.symm.map_rel_iff.2 h)⟩
  exact IsContained.trans ⟨⟨φ, fun x y h => f.symm.injective (Prod.mk.inj h).2⟩⟩ ⟨i.symm.toCopy⟩

end FaithfulUniversalGraphs

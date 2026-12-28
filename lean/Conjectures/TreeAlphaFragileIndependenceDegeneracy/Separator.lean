import Conjectures.BallTouchingBlowups.Treewidth
import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Decomposition
import Conjectures.TreeAlphaFragileIndependenceDegeneracy.MapGraph

/-!
# Clique-based separators of map graphs

* `exists_balanced`: a balanced separator of a graph on a surface, from the tree-decomposition of
  `exists_decomposition` and a breadth-first layering.
* `IsMapGraph.exists_cliqueSeparator`: Corollary 4 with the constant `15`.
* `IsMapGraph.corollary_4`: Corollary 4 as stated in the written proof.
-/

namespace TreeAlphaFragileIndependenceDegeneracy

open SimpleGraph Relation
open scoped Classical

universe u

/-- The vertex `w` can be reached from `v` in `P` without entering `S`. -/
def Reach {V : Type*} (P : SimpleGraph V) (S : Finset V) : V → V → Prop :=
  ReflTransGen fun a b => P.Adj a b ∧ b ∉ S

lemma Reach.mono {V : Type*} {P : SimpleGraph V} {S S' : Finset V} (h : S ⊆ S') {v w : V}
    (h' : Reach P S' v w) : Reach P S v w :=
  ReflTransGen.mono (r := fun a b => P.Adj a b ∧ b ∉ S') (fun _ _ h1 => ⟨h1.1, fun h2 => h1.2 (h h2)⟩)
    _ _ h'

lemma div_eq_of_adj {k a b : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) (ha : ¬ k ∣ a) (hb : ¬ k ∣ b) :
    a / k = b / k := by
  rcases (by omega : a = b ∨ a = b + 1 ∨ b = a + 1) with rfl | rfl | rfl
  · rfl
  · rw [Nat.succ_div, ite_eq_right ha, add_zero]
  · rw [Nat.succ_div, ite_eq_right hb, add_zero]

/-- Let `P` be a graph of Euler genus at most `g`, let `I` contain all vertices that are not isolated, and
let `X` be a set of vertices. For every `k ≥ 1` there is a set `S` of at most `|I| / k + (2 g + 3) k` vertices
such that every component of `P - S` contains at most two thirds of `X`. -/
theorem exists_balanced {V : Type*} [Finite V] {P : SimpleGraph V} {g : ℕ} (hP : EulerGenusAtMost P g)
    (hV : ∃ x y : V, x ≠ y) {I : Finset V} (hI : ∀ x y, P.Adj x y → x ∈ I) (X : Finset V) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ S : Finset V, k * S.card ≤ I.card + k * ((2 * g + 3) * k) ∧
      ∀ v ∉ S, 3 * (X.filter (Reach P S v)).card ≤ 2 * X.card := by
  have := Fintype.ofFinite V
  obtain ⟨N, B, E, hB, ⟨φ, hφ⟩, hE⟩ := hP
  have hφ : Function.Injective φ := hφ
  obtain ⟨T⟩ := exists_search hB
  have : Nontrivial (Fin N) := by
    obtain ⟨x, y, h⟩ := hV
    exact ⟨φ x, φ y, fun h' => h (hφ h')⟩
  obtain ⟨J, tops, hJ, ht, hne, hconn, hadj⟩ := exists_decomposition E T
    (fun v => hB.preconnected.exists_adj_of_nontrivial v) (by rwa [Nat.card_fin])
  by_contra hcon
  push Not at hcon
  -- the removed layers
  let L : ℕ → Finset V := fun c => I.filter fun v => T.dep (φ v) % k = c
  obtain ⟨c, hc, hmin⟩ := (Finset.range k).exists_min_image (fun c => (L c).card)
    ⟨0, Finset.mem_range.2 hk⟩
  have hc := Finset.mem_range.1 hc
  have hL : k * (L c).card ≤ I.card := by
    have h1 := Finset.card_nsmul_le_sum (Finset.range k) (fun c => (L c).card) _ hmin
    have h2 := Finset.card_eq_sum_card_fiberwise (s := I) (t := Finset.range k)
      (f := fun v => T.dep (φ v) % k) fun v _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hk))
    rw [Finset.card_range, smul_eq_mul] at h1
    exact h1.trans h2.ge
  -- the window of a vertex
  let q : V → ℕ := fun v => (T.dep (φ v) + (k - c)) / k
  have hq : ∀ a b, P.Adj a b → a ∉ L c → b ∉ L c → q a = q b := by
    have h1 : ∀ a b, P.Adj a b → a ∉ L c → ¬ k ∣ T.dep (φ a) + (k - c) := by
      intro a b hab ha hd
      refine ha (Finset.mem_filter.2 ⟨hI a b hab, ?_⟩)
      have h2 := (Nat.modEq_zero_iff_dvd.2 hd).add_right c
      rw [add_assoc, Nat.sub_add_cancel hc.le, zero_add] at h2
      have h3 : (T.dep (φ a) + k) % k = c % k := h2
      rwa [Nat.add_mod_right, Nat.mod_eq_of_lt hc] at h3
    intro a b hab ha hb
    have h2 := T.dep_adj _ _ (φ.map_adj hab)
    have h3 := T.dep_adj _ _ (φ.map_adj hab.symm)
    exact div_eq_of_adj (by omega) (by omega) (h1 a b hab ha) (h1 b a hab.symm hb)
  have hq' : ∀ S : Finset V, L c ⊆ S → ∀ v ∉ S, ∀ w, Reach P S v w → w ∉ S ∧ q w = q v := by
    intro S hS v hv w h
    induction h with
    | refl => exact ⟨hv, rfl⟩
    | tail _ h ih =>
      exact ⟨h.2, (hq _ _ h.1 (fun h' => ih.1 (hS h')) fun h' => h.2 (hS h')).symm.trans ih.2⟩
  -- two heavy sets meet
  have hmeet : ∀ p p' : V → Prop, 2 * X.card < 3 * (X.filter p).card →
      2 * X.card < 3 * (X.filter p').card → ∃ w, p w ∧ p' w := by
    intro p p' h1 h2
    by_contra h
    push Not at h
    have h3 : Disjoint (X.filter p) (X.filter p') := Finset.disjoint_left.2 fun w h4 h5 =>
      h w (Finset.mem_filter.1 h4).2 (Finset.mem_filter.1 h5).2
    have h4 := Finset.card_le_card (Finset.union_subset (Finset.filter_subset p X)
      (Finset.filter_subset p' X))
    rw [Finset.card_union_of_disjoint h3] at h4
    omega
  obtain ⟨v₀, hv₀, h₀⟩ := hcon (L c) (by omega)
  -- the bags in this window
  let U : Flag B → Finset V := fun t =>
    Finset.univ.filter fun v => (∃ w ∈ tops t, T.Anc (φ v) w) ∧ q v = q v₀
  have hU : ∀ t, (U t).card ≤ (2 * g + 3) * k := by
    intro t
    let Uw : Fin N → Finset V := fun w => Finset.univ.filter fun v => T.Anc (φ v) w ∧ q v = q v₀
    have h1 : U t ⊆ (tops t).biUnion Uw := by
      intro v hv
      obtain ⟨-, ⟨w, hw, h1⟩, h2⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
    have h2 : ∀ w ∈ tops t, (Uw w).card ≤ k := by
      intro w _
      have h3 : (Finset.Ico (k * q v₀) (k * q v₀ + k)).card = k := by simp
      rw [← h3]
      refine Finset.card_le_card_of_injOn (fun v => T.dep (φ v) + (k - c)) ?_ ?_
      · intro v hv
        obtain ⟨-, -, h4⟩ := Finset.mem_filter.1 hv
        have h5 := Nat.div_add_mod (T.dep (φ v) + (k - c)) k
        have h6 := Nat.mod_lt (T.dep (φ v) + (k - c)) hk
        rw [show (T.dep (φ v) + (k - c)) / k = q v₀ from h4] at h5
        exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨by dsimp only; omega, by dsimp only; omega⟩)
      · intro v hv v' hv' h
        obtain ⟨-, h4, -⟩ := Finset.mem_filter.1 hv
        obtain ⟨-, h5, -⟩ := Finset.mem_filter.1 hv'
        exact hφ (h4.eq h5 (Nat.add_right_cancel h))
    exact (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ _ h2).trans
      (Nat.mul_le_mul_right _ (ht t)))
  have key : ∀ t, ∃ v, 2 * X.card < 3 * (X.filter (Reach P (L c ∪ U t) v)).card ∧
      (¬ ∃ w ∈ tops t, T.Anc (φ v) w) ∧ ∀ u, Reach P (L c ∪ U t) v u →
        ReflTransGen (fun a b => P.Adj a b ∧ t ∉ {f | ∃ w ∈ tops f, T.Anc (φ b) w}) v u := by
    intro t
    obtain ⟨v, hv, h1⟩ := hcon (L c ∪ U t) (by
      have h1 := Nat.mul_le_mul_left k (Finset.card_union_le (L c) (U t))
      have h2 := Nat.mul_le_mul_left k (hU t)
      rw [mul_add] at h1
      omega)
    have h2 := hq' _ Finset.subset_union_left v hv
    obtain ⟨w, h3, h4⟩ := hmeet _ _ h₀ h1
    have h5 : q v = q v₀ := (h2 w h4).2.symm.trans (hq' _ subset_rfl v₀ hv₀ w h3).2
    have h6 : ∀ u, Reach P (L c ∪ U t) v u → ¬ ∃ w ∈ tops t, T.Anc (φ u) w := fun u hu h =>
      (h2 u hu).1 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h,
        (h2 u hu).2.trans h5⟩))
    refine ⟨v, h1, h6 v .refl, fun u hu => ?_⟩
    induction hu with
    | refl => exact .refl
    | tail hu h ih => exact ih.tail ⟨h.1, h6 _ (hu.tail h)⟩
  choose p hp1 hp2 hp3 using key
  have := Fintype.ofFinite (Flag B)
  obtain ⟨t, t', h⟩ := BallTouchingBlowups.exists_bag_of_tree hJ (G := P)
    (S := fun v => {f | ∃ w ∈ tops f, T.Anc (φ v) w}) (fun v => hne _) (fun v => hconn _)
    (fun u v huv => hadj _ _ (φ.map_adj huv)) p hp2
  obtain ⟨w, h1, h2⟩ := hmeet _ _ (hp1 t) (hp1 t')
  exact h w ⟨hp3 t w h1, hp3 t' w h2⟩

variable {V : Type u} {G : SimpleGraph V} {g : ℕ}

/-- A family of cliques can be made disjoint without a change of the union. -/
lemma exists_disjoint_cliques (𝒦 : Finset (Finset V)) (h : ∀ K ∈ 𝒦, G.IsClique (K : Set V)) :
    ∃ 𝒮 : Finset (Finset V), (∀ K ∈ 𝒮, G.IsClique (K : Set V)) ∧
      (∀ K ∈ 𝒮, ∀ L ∈ 𝒮, K ≠ L → Disjoint K L) ∧ 𝒮.card ≤ 𝒦.card ∧
      ∀ v, (∃ K ∈ 𝒮, v ∈ K) ↔ ∃ K ∈ 𝒦, v ∈ K := by
  induction 𝒦 using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, le_rfl, by simp⟩
  | insert K 𝒦 hK ih =>
    obtain ⟨𝒮, h1, h2, h3, h4⟩ := ih fun L hL => h L (Finset.mem_insert_of_mem hL)
    have hd : ∀ L ∈ 𝒮, Disjoint (K \ 𝒮.biUnion id) L := fun L hL =>
      Finset.disjoint_left.2 fun v hv hv' =>
        (Finset.mem_sdiff.1 hv).2 (Finset.mem_biUnion.2 ⟨L, hL, hv'⟩)
    refine ⟨insert (K \ 𝒮.biUnion id) 𝒮, ?_, ?_, ?_, fun v => ?_⟩
    · intro L hL
      rcases Finset.mem_insert.1 hL with rfl | hL
      · exact (h K (Finset.mem_insert_self _ _)).subset (Finset.coe_subset.2 Finset.sdiff_subset)
      · exact h1 L hL
    · intro L hL L' hL' hne
      rcases Finset.mem_insert.1 hL with rfl | hL <;> rcases Finset.mem_insert.1 hL' with rfl | hL'
      · exact absurd rfl hne
      · exact hd L' hL'
      · exact (hd L hL).symm
      · exact h2 L hL L' hL' hne
    · rw [Finset.card_insert_of_notMem hK]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right h3 1)
    · rw [Finset.exists_mem_insert, Finset.exists_mem_insert, ← h4]
      refine ⟨fun h => h.imp_left fun h => (Finset.mem_sdiff.1 h).1, ?_⟩
      rintro (h5 | h5)
      · by_cases h6 : ∃ K ∈ 𝒮, v ∈ K
        · exact Or.inr h6
        · refine Or.inl (Finset.mem_sdiff.2 ⟨h5, fun h7 => h6 ?_⟩)
          obtain ⟨L, h8, h9⟩ := Finset.mem_biUnion.1 h7
          exact ⟨L, h8, h9⟩
      · exact Or.inr h5

/-- A clique-based separator of `G`: a finite family of pairwise disjoint cliques such that every component
of the graph that remains after deletion of their union has at most two thirds of the vertices of `G`. -/
structure IsCliqueSeparator (G : SimpleGraph V) (𝒮 : Finset (Finset V)) : Prop where
  clique : ∀ K ∈ 𝒮, G.IsClique (K : Set V)
  disjoint : ∀ K ∈ 𝒮, ∀ L ∈ 𝒮, K ≠ L → Disjoint K L
  balanced : ∀ c : (G.induce {v | ∀ K ∈ 𝒮, v ∉ K}).ConnectedComponent,
    (Nat.card c.supp : ℝ) ≤ 2 / 3 * Nat.card V

/-- Corollary 4 with a better constant: every nonempty `g`-map graph with `n` vertices has a clique-based
separator with at most `15 √((g + 1) n)` cliques. -/
theorem IsMapGraph.exists_cliqueSeparator [Finite V] [Nonempty V] (hG : IsMapGraph g G) :
    ∃ 𝒮, IsCliqueSeparator G 𝒮 ∧ (𝒮.card : ℝ) ≤ 15 * √((g + 1) * Nat.card V) := by
  have := Fintype.ofFinite V
  set n := Nat.card V with hn
  have hn1 : 1 ≤ n := Nat.card_pos
  by_cases hng : n ≤ g + 1
  · -- all vertices as single cliques
    refine ⟨Finset.univ.image fun v => {v}, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro K hK
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hK
      simp
    · intro K hK L hL h
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hK
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hL
      exact Finset.disjoint_singleton.2 fun h' => h (by rw [h'])
    · intro c
      obtain ⟨⟨v, hv⟩, -⟩ := c.exists_rep
      exact absurd (Finset.mem_singleton_self v)
        (hv {v} (Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩))
    · have h1 : ((Finset.univ.image fun v : V => ({v} : Finset V)).card : ℝ) ≤ n := by
        rw [hn, Nat.card_eq_fintype_card]
        exact_mod_cast Finset.card_image_le
      have h2 : (n : ℝ) ≤ √((g + 1) * n) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hng) (Nat.cast_nonneg _)
      have h3 := Real.sqrt_nonneg ((g + 1) * (n : ℝ))
      linarith
  push Not at hng
  obtain ⟨m, A, -, -, hA, hadj⟩ := hG
  obtain ⟨Y₁, h1, h2⟩ := exists_irredundant A (Finset.univ : Finset V)
  have hcard : (Finset.univ : Finset V).card = n := by rw [hn, Nat.card_eq_fintype_card]; rfl
  have hY := h1.card_le hA
  rw [hcard] at hY
  -- the number of layers
  set x : ℝ := √(n / (g + 1)) with hx
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have hx2 : (g + 1) * (x * x) = n := by
    rw [hx, Real.mul_self_sqrt (by positivity)]; field_simp
  have hx1 : 1 ≤ x := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [one_pow, le_div_iff₀ hg0, one_mul]
    exact_mod_cast hng.le
  have hs : √((g + 1) * (n : ℝ)) = (g + 1) * x := by
    rw [← hx2, show (g + 1 : ℝ) * ((g + 1) * (x * x)) = ((g + 1) * x) * ((g + 1) * x) by ring]
    exact Real.sqrt_mul_self (by positivity)
  set k := ⌈x⌉₊ with hk
  have hk1 : x ≤ k := Nat.le_ceil x
  have hk2 : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk0 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := hx1.trans hk1
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ : ∃ a b : V, a ≠ b := by
    have : 1 < Nat.card V := by omega
    exact (Finite.one_lt_card_iff_nontrivial.1 this).exists_pair_ne
  let I : Finset (V ⊕ Fin m) := Finset.univ.image .inl ∪ Y₁.image .inr
  have hI : I.card ≤ 9 * n := by
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans ?_)
    omega
  obtain ⟨S, hS, hbal⟩ := exists_balanced (P := between A Finset.univ Y₁) (g := g) (I := I)
    (hA.mono (IsContained.of_le (between_le ..))) ⟨.inl a, .inl b, fun h => hab (Sum.inl_injective h)⟩ (by
      rintro p q ⟨-, ⟨x, hx, y, hy, rfl, rfl⟩ | ⟨x, hx, y, hy, rfl, rfl⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
    (Finset.univ.image .inl) hk0
  -- the cliques
  let K : V ⊕ Fin m → Finset V := Sum.elim (fun v => {v}) fun y =>
    Finset.univ.filter fun v => A.Adj (.inl v) (.inr y)
  obtain ⟨𝒮, h3, h4, h5, h6⟩ := exists_disjoint_cliques (G := G) (S.image K) (by
    intro L hL
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hL
    rcases p with v | y
    · simp [K]
    · intro u hu v hv huv
      exact (hadj u v).2 ⟨huv, y, (Finset.mem_filter.1 hu).2, (Finset.mem_filter.1 hv).2⟩)
  refine ⟨𝒮, ⟨h3, h4, fun c => ?_⟩, ?_⟩
  · -- a component stays inside a component of the bipartite graph
    obtain ⟨v, rfl⟩ := c.exists_rep
    have hout : ∀ w : {v | ∀ K ∈ 𝒮, v ∉ K}, ∀ p ∈ S, (w : V) ∉ K p := fun w p hp hw => by
      obtain ⟨L, hL, hw'⟩ := (h6 w).2 ⟨K p, Finset.mem_image_of_mem _ hp, hw⟩
      exact w.2 L hL hw'
    have hreach : ∀ w, (G.induce {v | ∀ K ∈ 𝒮, v ∉ K}).Reachable v w →
        Reach (between A Finset.univ Y₁) S (.inl v) (.inl w) := by
      rintro w ⟨W⟩
      induction W with
      | nil => exact .refl
      | @cons u w _ h _ ih =>
        refine ReflTransGen.trans ?_ ih
        obtain ⟨h7, h8⟩ := (hadj u w).1 h
        obtain ⟨y, hy, h9, h10⟩ := h2 u (Finset.mem_univ _) w (Finset.mem_univ _) h7 h8
        refine (ReflTransGen.single ⟨⟨h9, Or.inl ⟨u, Finset.mem_univ _, y, hy, rfl, rfl⟩⟩, ?_⟩).tail
          ⟨⟨h10.symm, Or.inr ⟨w, Finset.mem_univ _, y, hy, rfl, rfl⟩⟩, ?_⟩
        · exact fun h => hout w _ h (Finset.mem_singleton_self _)
        · exact fun h => hout u _ h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h9⟩)
    have h7 := hbal (.inl v) fun h => hout v _ h (Finset.mem_singleton_self _)
    rw [Finset.card_image_of_injective _ Sum.inl_injective, hcard] at h7
    have h8 : Nat.card (connectedComponentMk (G.induce {v | ∀ K ∈ 𝒮, v ∉ K}) v).supp ≤
        ((Finset.univ.image (.inl : V → V ⊕ Fin m)).filter
          (Reach (between A Finset.univ Y₁) S (.inl v))).card := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_le_card_of_injective (fun w => ⟨.inl w.1.1, Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hreach _ ?_⟩⟩) fun w w' h => ?_
      · exact (ConnectedComponent.exact w.2).symm
      · exact Subtype.ext (Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)))
    have h9 : (3 : ℝ) * Nat.card (connectedComponentMk (G.induce {v | ∀ K ∈ 𝒮, v ∉ K}) v).supp ≤
        2 * n := by exact_mod_cast (Nat.mul_le_mul_left 3 h8).trans h7
    change (Nat.card (connectedComponentMk (G.induce {v | ∀ K ∈ 𝒮, v ∉ K}) v).supp : ℝ) ≤ _
    linarith
  · -- the number of cliques
    have h7 : (𝒮.card : ℝ) ≤ S.card := by exact_mod_cast h5.trans Finset.card_image_le
    have h8 : (k : ℝ) * S.card ≤ 9 * n + k * ((2 * g + 3) * k) := by
      exact_mod_cast hS.trans (Nat.add_le_add_right hI _)
    rw [hs]
    refine h7.trans (le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < k))
    have h9 : (9 : ℝ) * n ≤ k * (9 * ((g + 1) * x)) := by
      rw [← hx2]
      have := mul_le_mul_of_nonneg_right hk1 (by positivity : 0 ≤ 9 * ((g + 1 : ℝ) * x))
      linarith
    have h10 : (2 * g + 3 : ℝ) * k ≤ 6 * ((g + 1) * x) := by
      have h11 : (2 * g + 3 : ℝ) ≤ 3 * (g + 1) := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
      have h12 : (k : ℝ) ≤ 2 * x := by linarith
      have := mul_le_mul h11 h12 (Nat.cast_nonneg _) (by positivity)
      linarith
    have h11 := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith

/-- **Corollary 4.** Every `g`-map graph with `n ≥ 1` vertices has a clique-based separator of at most
`97 √((g + 1) n)` cliques. -/
theorem IsMapGraph.corollary_4 [Finite V] [Nonempty V] (hG : IsMapGraph g G) :
    ∃ 𝒮, IsCliqueSeparator G 𝒮 ∧ (𝒮.card : ℝ) ≤ 97 * √((g + 1) * Nat.card V) := by
  obtain ⟨𝒮, h1, h2⟩ := hG.exists_cliqueSeparator
  refine ⟨𝒮, h1, h2.trans ?_⟩
  linarith [Real.sqrt_nonneg ((g + 1) * (Nat.card V : ℝ))]

end TreeAlphaFragileIndependenceDegeneracy

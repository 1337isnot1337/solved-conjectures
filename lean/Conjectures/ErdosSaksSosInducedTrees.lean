import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic

/-!
# Maximum induced trees at the Erdős–Saks–Sós transition

Erdős, Saks and Sós (*Maximum induced trees in graphs*, 1986, p. 79) asked about the largest
induced tree forced in a connected graph with `n` vertices and `n - 1 + ρ` edges when `ρ` is of
order `n / log log n`. All logarithms have base two.

* `sharp_induced_tree_limit`: if `ρ n * log log n / n → c > 0`, the minimax order divided by
  `log log n` tends to `2 + 2 / c`.
* `sharp_induced_tree_bounds`: for `0 < a ≤ r * log log n / n ≤ b` and all large `n`, the minimax
  order is `2 log log n + 2 n / r`, up to an error `C (1 + log log log log n)` below and
  `2 log log log n + C` above.

The proof follows `results/erdos-saks-sos-induced-trees/PROOF.md`. It includes Fan Chung's
theorem that a connected graph of radius at least `r` has an induced path on `2 r - 1` vertices
(`exists_induced_path_of_radius`), the deletion of end trees of the two-core
(`card_le_excess_mul`), and the line graph of a tree given by its level sizes
(`lineG`, `exists_levels`). The level sizes are a variant of the written construction.
-/

namespace ErdosSaksSosInducedTrees

open SimpleGraph Finset

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

section Basic

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The edges of `G` with both ends in `S`. -/
def edgesIn (S : Finset V) : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ S

/-- Reachability inside `S`. -/
def Rch (S : Finset V) : V → V → Prop :=
  Relation.ReflTransGen fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S

/-- `S` is nonempty and induces a connected graph. -/
def Conn (S : Finset V) : Prop := S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, Rch G S x y

/-- `S` induces a tree. -/
def Tr (S : Finset V) : Prop := Conn G S ∧ (edgesIn G S).card + 1 = S.card

variable {G}

lemma mem_edgesIn {S : Finset V} {x y : V} :
    s(x, y) ∈ edgesIn G S ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S := by
  simp [edgesIn]

lemma Rch.mono {S T : Finset V} (h : S ⊆ T) {x y : V} (hxy : Rch G S x y) : Rch G T x y :=
  Relation.ReflTransGen.mono (fun _ _ hab => ⟨hab.1, h hab.2.1, h hab.2.2⟩) _ _ hxy

lemma Rch.symm {S : Finset V} {x y : V} (hxy : Rch G S x y) : Rch G S y x :=
by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact (Relation.ReflTransGen.single ⟨h.1.symm, h.2.2, h.2.1⟩).trans ih

lemma Rch.adj {S : Finset V} {x y : V} (h : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S) :
    Rch G S x y :=
  Relation.ReflTransGen.single ⟨h, hx, hy⟩

/-- A map sending adjacent vertices of `S` to equal or adjacent vertices of `T`
preserves reachability. -/
lemma Rch.project {S T : Finset V} (f : V → V)
    (h : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → f a = f b ∨ (G.Adj (f a) (f b) ∧ f a ∈ T ∧ f b ∈ T))
    {x y : V} (hxy : Rch G S x y) : Rch G T (f x) (f y) := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases h _ hbc.2.1 _ hbc.2.2 hbc.1 with he | hadj
    · rwa [← he]
    · exact ih.tail hadj

lemma conn_singleton (x : V) : Conn G {x} := by
  refine ⟨singleton_nonempty x, fun a ha b hb => ?_⟩
  rw [mem_singleton] at ha hb
  subst ha hb
  exact Relation.ReflTransGen.refl

lemma tr_singleton (x : V) : Tr G {x} := by
  refine ⟨conn_singleton x, ?_⟩
  have : edgesIn G {x} = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgesIn, mem_singleton, mem_singleton] at he
      exact he.1.ne (he.2.1.trans he.2.2.symm)
  simp [this]

/-- Two disjoint induced trees joined by exactly one edge form an induced tree. -/
lemma Tr.glue {A B : Finset V} (hA : Tr G A) (hB : Tr G B) (hd : Disjoint A B) {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b)
    (huniq : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → x = a ∧ y = b) : Tr G (A ∪ B) := by
  have hAU : A ⊆ A ∪ B := subset_union_left
  have hBU : B ⊆ A ∪ B := subset_union_right
  have key : ∀ x ∈ A ∪ B, Rch G (A ∪ B) x a := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · exact (hA.1.2 x h a ha).mono hAU
    · exact ((hB.1.2 x h b hb).mono hBU).trans (Rch.adj hab.symm (hBU hb) (hAU ha))
  refine ⟨⟨⟨a, hAU ha⟩, fun x hx y hy => (key x hx).trans (key y hy).symm⟩, ?_⟩
  have hE : edgesIn G (A ∪ B) = insert s(a, b) (edgesIn G A ∪ edgesIn G B) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_insert, mem_union, mem_edgesIn, mem_edgesIn, mem_edgesIn]
      constructor
      · rintro ⟨hxy, hx, hy⟩
        rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
        · exact Or.inr (Or.inl ⟨hxy, hx, hy⟩)
        · obtain ⟨rfl, rfl⟩ := huniq x hx y hy hxy
          exact Or.inl rfl
        · obtain ⟨rfl, rfl⟩ := huniq y hy x hx hxy.symm
          exact Or.inl Sym2.eq_swap
        · exact Or.inr (Or.inr ⟨hxy, hx, hy⟩)
      · rintro (h | h | h)
        · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hab, hAU ha, hBU hb⟩
          · exact ⟨hab.symm, hBU hb, hAU ha⟩
        · exact ⟨h.1, hAU h.2.1, hAU h.2.2⟩
        · exact ⟨h.1, hBU h.2.1, hBU h.2.2⟩
  have hdis : Disjoint (edgesIn G A) (edgesIn G B) := by
    refine disjoint_left.2 fun e he he' => ?_
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgesIn] at he he'
      exact disjoint_left.1 hd he.2.1 he'.2.1
  have hnot : s(a, b) ∉ edgesIn G A ∪ edgesIn G B := by
    rw [mem_union, mem_edgesIn, mem_edgesIn]
    rintro (h | h)
    · exact disjoint_left.1 hd h.2.2 hb
    · exact disjoint_left.1 hd ha h.2.1
  rw [hE, card_insert_of_notMem hnot, card_union_of_disjoint hdis, card_union_of_disjoint hd]
  have h1 := hA.2
  have h2 := hB.2
  omega

/-- Adding a vertex with exactly one neighbour to an induced tree. -/
lemma Tr.pendant {A : Finset V} (hA : Tr G A) {a b : V} (ha : a ∈ A) (hb : b ∉ A)
    (hab : G.Adj a b) (huniq : ∀ x ∈ A, G.Adj x b → x = a) : Tr G (A ∪ {b}) := by
  refine hA.glue (tr_singleton b) (disjoint_singleton_right.2 hb) ha (mem_singleton_self b) hab ?_
  intro x hx y hy hxy
  rw [mem_singleton] at hy
  subst hy
  exact ⟨huniq x hx hxy, rfl⟩

/-- A star with independent leaves is an induced tree. -/
lemma tr_star (z : V) (B : Finset V) (hz : ∀ y ∈ B, G.Adj z y)
    (hind : ∀ y ∈ B, ∀ y' ∈ B, ¬ G.Adj y y') : Tr G (insert z B) := by
  induction B using Finset.induction with
  | empty => simpa using tr_singleton (G := G) z
  | insert b B hb ih =>
    have h := ih (fun y hy => hz y (mem_insert_of_mem hy))
      (fun y hy y' hy' => hind y (mem_insert_of_mem hy) y' (mem_insert_of_mem hy'))
    have hzb : G.Adj z b := hz b (mem_insert_self _ _)
    have hbn : b ∉ insert z B := by
      rw [mem_insert, not_or]
      exact ⟨hzb.ne', hb⟩
    have h' := h.pendant (mem_insert_self _ _) hbn hzb (by
      intro x hx hxb
      rcases mem_insert.1 hx with rfl | hx
      · rfl
      · exact absurd hxb (hind x (mem_insert_of_mem hx) b (mem_insert_self _ _)))
    rwa [union_singleton, Finset.insert_comm] at h'

/-! ### Induced paths -/

variable (G) in
/-- `p 0, …, p (k - 1)` is an induced path on `k` vertices. -/
def IndPath (k : ℕ) (p : ℕ → V) : Prop :=
  (∀ i < k, ∀ j < k, p i = p j → i = j) ∧
    ∀ i < k, ∀ j < k, (G.Adj (p i) (p j) ↔ i + 1 = j ∨ j + 1 = i)

lemma IndPath.mono {k l : ℕ} {p : ℕ → V} (h : IndPath G k p) (hl : l ≤ k) : IndPath G l p :=
  ⟨fun i hi j hj => h.1 i (hi.trans_le hl) j (hj.trans_le hl),
    fun i hi j hj => h.2 i (hi.trans_le hl) j (hj.trans_le hl)⟩

lemma IndPath.reverse {k : ℕ} {p : ℕ → V} (h : IndPath G k p) :
    IndPath G k fun i => p (k - 1 - i) := by
  refine ⟨fun i hi j hj he => ?_, fun i hi j hj => ?_⟩
  · have := h.1 _ (by omega) _ (by omega) he
    omega
  · rw [h.2 _ (by omega) _ (by omega)]
    omega

lemma IndPath.card_image {k : ℕ} {p : ℕ → V} (h : IndPath G k p) :
    ((range k).image p).card = k := by
  rw [card_image_of_injOn, card_range]
  intro i hi j hj he
  exact h.1 i (mem_range.1 hi) j (mem_range.1 hj) he

lemma IndPath.tr {p : ℕ → V} : ∀ {k : ℕ}, IndPath G (k + 1) p → Tr G ((range (k + 1)).image p)
  | 0, _ => by simpa using tr_singleton (G := G) (p 0)
  | k + 1, h => by
    have ih := IndPath.tr (k := k) (h.mono (by omega))
    have h' := ih.pendant (a := p k) (b := p (k + 1))
      (mem_image_of_mem _ (mem_range.2 (by omega))) (by
        intro hm
        obtain ⟨i, hi, he⟩ := mem_image.1 hm
        have := mem_range.1 hi
        have := h.1 i (by omega) (k + 1) (by omega) he
        omega)
      ((h.2 k (by omega) (k + 1) (by omega)).2 (Or.inl rfl)) (by
        intro x hx hxb
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        have := mem_range.1 hi
        have := (h.2 i (by omega) (k + 1) (by omega)).1 hxb
        obtain rfl : i = k := by omega
        rfl)
    rwa [range_add_one (n := k + 1), image_insert, insert_eq, union_comm]

/-! ### Shortest paths and Chung's radius lemma -/

/-- The vertices of a shortest walk are at the expected distances. -/
lemma dist_getVert (hG : G.Connected) {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have step : ∀ a b : ℕ, a ≤ b → b ≤ p.length → G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have h1 := hG.dist_triangle (u := p.getVert a) (v := p.getVert b) (w := p.getVert (b + 1))
      have h2 : G.dist (p.getVert b) (p.getVert (b + 1)) = 1 :=
        dist_eq_one_iff_adj.2 (p.adj_getVert_succ (by omega))
      have := ih (by omega)
      omega
  have h1 := step 0 i (Nat.zero_le _) (hij.trans hj)
  have h2 := step i j hij hj
  have h3 := step j p.length hj le_rfl
  rw [p.getVert_zero] at h1
  rw [p.getVert_length] at h3
  have h4 := hG.dist_triangle (u := u) (v := p.getVert i) (w := p.getVert j)
  have h5 := hG.dist_triangle (u := u) (v := p.getVert j) (w := v)
  omega

lemma indPath_geodesic (hG : G.Connected) {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) : IndPath G (p.length + 1) p.getVert := by
  have key : ∀ i ≤ p.length, ∀ j ≤ p.length, i ≤ j →
      G.dist (p.getVert i) (p.getVert j) = j - i :=
    fun i _ j hj h => dist_getVert hG p hp h hj
  refine ⟨fun i hi j hj he => ?_, fun i hi j hj => ?_⟩
  · rcases le_total i j with h | h
    · have := key i (by omega) j (by omega) h
      rw [he, dist_self] at this
      omega
    · have := key j (by omega) i (by omega) h
      rw [he, dist_self] at this
      omega
  · rw [← dist_eq_one_iff_adj]
    rcases le_total i j with h | h
    · rw [key i (by omega) j (by omega) h]
      omega
    · rw [dist_comm, key j (by omega) i (by omega) h]
      omega

/-- Join the induced path `u s, …, u a` to the induced path `v 1, …, v r` when the only edge
between the two pieces is `u a – v 1`. It is used with `a = 0` for two paths from a common vertex,
and with `a = 1` to drop that vertex in favour of an edge `u 1 – v 1`. -/
lemma indPath_join {s r a : ℕ} {u v : ℕ → V} (ha : a ≤ 1) (has : a ≤ s)
    (hu : IndPath G (s + 1) u) (hv : IndPath G (r + 1) v)
    (hne : ∀ i j, a ≤ i → i ≤ s → 1 ≤ j → j ≤ r → u i ≠ v j)
    (hadj : ∀ i j, a ≤ i → i ≤ s → 1 ≤ j → j ≤ r →
      (G.Adj (u i) (v j) ↔ i = a ∧ j = 1)) :
    IndPath G (s + 1 - a + r) fun m => if m ≤ s - a then u (s - m) else v (m - (s - a)) := by
  refine ⟨fun i hi j hj he => ?_, fun i hi j hj => ?_⟩
  · by_cases h1 : i ≤ s - a <;> by_cases h2 : j ≤ s - a <;>
      simp only [h1, h2, ite_true, ite_false] at he
    · have := hu.1 _ (by omega) _ (by omega) he
      omega
    · exact absurd he (hne _ _ (by omega) (by omega) (by omega) (by omega))
    · exact absurd he.symm (hne _ _ (by omega) (by omega) (by omega) (by omega))
    · have := hv.1 _ (by omega) _ (by omega) he
      omega
  · have cross : ∀ i j, i ≤ s - a → ¬ j ≤ s - a → j < s + 1 - a + r →
        (G.Adj (u (s - i)) (v (j - (s - a))) ↔ i + 1 = j ∨ j + 1 = i) := by
      intro i j h1 h2 hj
      rw [hadj _ _ (by omega) (by omega) (by omega) (by omega)]
      omega
    by_cases h1 : i ≤ s - a <;> by_cases h2 : j ≤ s - a <;> simp only [h1, h2, ite_true, ite_false]
    · rw [hu.2 _ (by omega) _ (by omega)]
      omega
    · exact cross i j h1 h2 hj
    · rw [adj_comm, cross j i h2 h1 hi]
      omega
    · rw [hv.2 _ (by omega) _ (by omega)]
      omega

end Basic

/-- **Chung's lemma.** A finite connected graph of radius at least `r` has an induced path on
`2 r - 1` vertices. -/
theorem exists_induced_path_of_radius : ∀ (N : ℕ) (W : Type) [Fintype W] (K : SimpleGraph W),
    Fintype.card W = N → K.Connected → ∀ r : ℕ, (∀ v, ∃ w, r ≤ K.dist v w) →
    ∃ p, IndPath K (2 * r - 1) p := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro W _ K hN hK r hr
  obtain ⟨x0⟩ := hK.nonempty
  rcases le_or_gt r 1 with hr1 | hr2
  · refine ⟨fun _ => x0, fun i hi j hj _ => by omega, fun i hi j hj => ?_⟩
    simp only [SimpleGraph.irrefl, false_iff]
    omega
  have hnt : Nontrivial W := by
    obtain ⟨w, hw⟩ := hr x0
    refine ⟨⟨x0, w, ?_⟩⟩
    rintro rfl
    rw [dist_self] at hw
    omega
  obtain ⟨z, hz⟩ := hK.exists_connected_induce_compl_singleton_of_finite_nontrivial
  set K' := K.induce ({z}ᶜ : Set W) with hK'
  by_cases hbig : ∀ v, ∃ w, r ≤ K'.dist v w
  · have hlt : Fintype.card ({z}ᶜ : Set W) < N := by
      rw [← hN]
      exact Fintype.card_subtype_lt (x := z) (by simp)
    obtain ⟨p, hp⟩ := IH _ hlt _ K' rfl hz r hbig
    refine ⟨fun i => (p i).1, fun i hi j hj he => hp.1 i hi j hj (Subtype.ext he),
      fun i hi j hj => ?_⟩
    exact hp.2 i hi j hj
  push Not at hbig
  obtain ⟨⟨v0, hv0⟩, hcen⟩ := hbig
  have hnear : ∀ x, x ≠ z → K.dist v0 x ≤ r - 1 := by
    intro x hx
    have h1 := hcen ⟨x, hx⟩
    obtain ⟨q, hq⟩ := hz.exists_walk_length_eq_dist ⟨v0, hv0⟩ ⟨x, hx⟩
    have h2 := dist_le (q.map (Embedding.induce (G := K) ({z}ᶜ : Set W)).toHom)
    rw [Walk.length_map, hq] at h2
    have h3 : K.dist v0 x ≤ K'.dist ⟨v0, hv0⟩ ⟨x, hx⟩ := h2
    omega
  have hvz : K.dist v0 z = r := by
    have h1 : r ≤ K.dist v0 z := by
      obtain ⟨w, hw⟩ := hr v0
      by_cases h : w = z
      · exact h ▸ hw
      · have := hnear w h
        omega
    obtain ⟨y, hy⟩ := hK.preconnected.exists_adj_of_nontrivial z
    have h2 := hK.dist_triangle (u := v0) (v := y) (w := z)
    have h3 : K.dist y z = 1 := dist_eq_one_iff_adj.2 hy.symm
    have h4 := hnear y hy.ne'
    omega
  obtain ⟨pv, hpv⟩ := hK.exists_walk_length_eq_dist v0 z
  rw [hvz] at hpv
  set v := pv.getVert with hvdef
  have hv : IndPath K (r + 1) v := hpv ▸ indPath_geodesic hK pv (by omega)
  have dv : ∀ i j, i ≤ j → j ≤ r → K.dist (v i) (v j) = j - i :=
    fun i j h h' => dist_getVert hK pv (by omega) h (by omega)
  have hv0' : v 0 = v0 := pv.getVert_zero
  have hvr : v r = z := by rw [hvdef, ← hpv, pv.getVert_length]
  obtain ⟨w, hw⟩ := hr (v 2)
  have hwz : w ≠ z := by
    rintro rfl
    have := dv 2 r (by omega) le_rfl
    rw [hvr] at this
    omega
  set s := K.dist v0 w with hs
  have hsr : s ≤ r - 1 := hnear w hwz
  have h20 : K.dist (v 2) v0 = 2 := by
    rw [dist_comm, ← hv0', dv 0 2 (by omega) (by omega)]
  have hsr' : r ≤ 2 + s := by
    have := hK.dist_triangle (u := v 2) (v := v0) (w := w)
    omega
  obtain ⟨pu, hpu⟩ := hK.exists_walk_length_eq_dist v0 w
  rw [← hs] at hpu
  set u := pu.getVert with hudef
  have hu : IndPath K (s + 1) u := hpu ▸ indPath_geodesic hK pu (by omega)
  have du : ∀ i j, i ≤ j → j ≤ s → K.dist (u i) (u j) = j - i :=
    fun i j h h' => dist_getVert hK pu (by omega) h (by omega)
  have hu0 : u 0 = v0 := pu.getVert_zero
  have hus : u s = w := by rw [hudef, ← hpu, pu.getVert_length]
  have hdv : ∀ j, j ≤ r → K.dist v0 (v j) = j := by
    intro j hj
    rw [← hv0', dv 0 j (Nat.zero_le _) hj, Nat.sub_zero]
  have hdu : ∀ j, j ≤ s → K.dist v0 (u j) = j := by
    intro j hj
    rw [← hu0, du 0 j (Nat.zero_le _) hj, Nat.sub_zero]
  have h2i : ∀ i, 1 ≤ i → i ≤ r → K.dist (v 2) (v i) + 2 ≤ max i 2 + (2 - min i 2) := by
    intro i hi hir
    rcases le_or_gt i 2 with h | h
    · rw [dist_comm, dv i 2 h (by omega)]
      omega
    · rw [dv 2 i h.le hir]
      omega
  have hne : ∀ i j, 1 ≤ i → i ≤ s → 1 ≤ j → j ≤ r → u i ≠ v j := by
    intro i j hi his hj hjr he
    have hij : i = j := by
      have h1 := hdu i his
      rw [he, hdv j hjr] at h1
      omega
    subst hij
    have h1 := hK.dist_triangle (u := v 2) (v := v i) (w := w)
    have h2 := du i s his le_rfl
    rw [hus, he] at h2
    have h3 := h2i i hi hjr
    omega
  have hcross : ∀ i j, 1 ≤ i → i ≤ s → 1 ≤ j → j ≤ r → K.Adj (u i) (v j) →
      i = 1 ∧ j = 1 ∧ s = r - 1 := by
    intro i j hi his hj hjr hij
    have e1 : K.dist (v j) (u i) = 1 := dist_eq_one_iff_adj.2 hij.symm
    have e2 := du i s his le_rfl
    rw [hus] at e2
    have h1 := hK.dist_triangle (u := v 2) (v := v j) (w := w)
    have h2 := hK.dist_triangle (u := v j) (v := u i) (w := w)
    have h3 := hK.dist_triangle (u := v0) (v := v j) (w := u i)
    have h4 := hK.dist_triangle (u := v0) (v := u i) (w := v j)
    have e3 : K.dist (u i) (v j) = 1 := dist_eq_one_iff_adj.2 hij
    rw [hdu i his, hdv j hjr, e1] at h3
    rw [hdu i his, hdv j hjr, e3] at h4
    have h5 := h2i j hj hjr
    omega
  by_cases he : 1 ≤ s ∧ s = r - 1 ∧ K.Adj (u 1) (v 1)
  · have := indPath_join (G := K) (s := s) (r := r) (a := 1) le_rfl he.1 hu hv
      (fun i j hi his hj hjr => hne i j hi his hj hjr)
      (fun i j hi his hj hjr => by
        constructor
        · intro h
          have := hcross i j hi his hj hjr h
          omega
        · rintro ⟨rfl, rfl⟩
          exact he.2.2)
    exact ⟨_, this.mono (by omega)⟩
  · have hno : ∀ i j, 1 ≤ i → i ≤ s → 1 ≤ j → j ≤ r → ¬ K.Adj (u i) (v j) := by
      intro i j hi his hj hjr h
      obtain ⟨rfl, rfl, h'⟩ := hcross i j hi his hj hjr h
      exact he ⟨his, h', h⟩
    have h00 : u 0 = v 0 := by rw [hu0, hv0']
    have := indPath_join (G := K) (s := s) (r := r) (a := 0) (by omega) (by omega) hu hv
      (fun i j _ his hj hjr h => by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [h00] at h
          have := hv.1 0 (by omega) j (by omega) h
          omega
        · exact hne i j hi his hj hjr h)
      (fun i j _ his hj hjr => by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [h00, hv.2 0 (by omega) j (by omega)]
          omega
        · constructor
          · intro h
            exact absurd h (hno i j hi his hj hjr)
          · omega)
    exact ⟨_, this.mono (by omega)⟩

/-! ### Independent sets and distance layers -/

section Layers

variable {W : Type*} [Fintype W] (K : SimpleGraph W)

/-- The Caro–Wei bound inside a finite set of vertices. -/
lemma exists_indep (S : Finset W) :
    ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ K.Adj x y) ∧
      ∑ x ∈ S, (1 : ℝ) / (1 + (S.filter (K.Adj x)).card) ≤ I.card := by
  induction S using Finset.strongInduction with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨∅, Subset.refl _, by simp, by simp⟩
  obtain ⟨v, hv, hmin⟩ := exists_min_image S (fun x => (S.filter (K.Adj x)).card) hS
  set N := insert v (S.filter (K.Adj v)) with hN
  have hNS : N ⊆ S := insert_subset hv (filter_subset _ _)
  obtain ⟨I, hI, hind, hsum⟩ := ih (S \ N) (by
    refine ⟨sdiff_subset, fun h => ?_⟩
    exact (mem_sdiff.1 (h hv)).2 (mem_insert_self _ _))
  have hvI : v ∉ I := fun h => (mem_sdiff.1 (hI h)).2 (mem_insert_self _ _)
  have hnadj : ∀ y ∈ I, ¬ K.Adj v y := by
    intro y hy h
    have := mem_sdiff.1 (hI hy)
    exact this.2 (mem_insert_of_mem (mem_filter.2 ⟨this.1, h⟩))
  refine ⟨insert v I, insert_subset hv (hI.trans sdiff_subset), ?_, ?_⟩
  · intro x hx y hy h
    rcases mem_insert.1 hx with hx' | hx' <;> rcases mem_insert.1 hy with hy' | hy'
    · exact h.ne (hx'.trans hy'.symm)
    · exact hnadj y hy' (hx' ▸ h)
    · exact hnadj x hx' (hy' ▸ h.symm)
    · exact hind x hx' y hy' h
  · rw [card_insert_of_notMem hvI, ← sum_sdiff hNS]
    push_cast
    refine add_le_add ((sum_le_sum fun x hx => ?_).trans hsum) ?_
    · apply one_div_le_one_div_of_le (by positivity)
      have : ((S \ N).filter (K.Adj x)).card ≤ (S.filter (K.Adj x)).card :=
        card_le_card (filter_subset_filter _ sdiff_subset)
      exact_mod_cast Nat.add_le_add_left this 1
    · have hcard : N.card = (S.filter (K.Adj v)).card + 1 := by
        rw [hN, card_insert_of_notMem]
        simp
      calc ∑ x ∈ N, (1 : ℝ) / (1 + (S.filter (K.Adj x)).card)
          ≤ ∑ _x ∈ N, (1 : ℝ) / (1 + (S.filter (K.Adj v)).card) := by
            refine sum_le_sum fun x hx => ?_
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast Nat.add_le_add_left (hmin x (hNS hx)) 1
        _ = 1 := by
            rw [sum_const, hcard, nsmul_eq_mul]
            push_cast
            rw [add_comm (1 : ℝ)]
            field_simp

/-- The vertices at distance `i` from `c`. -/
def layer (c : W) (i : ℕ) : Finset W := univ.filter fun x => K.dist c x = i

variable {K}

/-- If induced trees have at most `t` vertices, consecutive layers satisfy
`x_i ^ 2 ≤ 5 n t x_{i-1}`. -/
lemma layer_sq_le (hK : K.Connected) (c : W) {n t : ℕ} (htr : ∀ S, Tr K S → S.card ≤ t)
    (hW : Fintype.card W ≤ n) (hE : K.edgeFinset.card ≤ 2 * n) (i : ℕ) :
    ((layer K c (i + 1)).card : ℝ) ^ 2 ≤ 5 * n * t * (layer K c i).card := by
  set S := layer K c (i + 1) with hS
  obtain ⟨I, hIS, hind, hsum⟩ := exists_indep K S
  have hpar : ∀ y : W, ∃ z, y ∈ S → z ∈ layer K c i ∧ K.Adj z y := by
    intro y
    by_cases hy : y ∈ S
    · rw [hS, layer, mem_filter] at hy
      obtain ⟨p, hp⟩ := hK.exists_walk_length_eq_dist c y
      have h1 := dist_getVert hK p hp (i := 0) (j := i) (Nat.zero_le _) (by omega)
      rw [p.getVert_zero, Nat.sub_zero] at h1
      refine ⟨p.getVert i, fun _ => ⟨mem_filter.2 ⟨mem_univ _, h1⟩, ?_⟩⟩
      have h2 := p.adj_getVert_succ (i := i) (by omega)
      rwa [← hy.2, ← hp, p.getVert_length] at h2
    · exact ⟨c, fun h => absurd h hy⟩
  choose f hf using hpar
  have hI : I.card ≤ t * (layer K c i).card := by
    refine card_le_mul_card_image_of_maps_to (fun y hy => (hf y (hIS hy)).1) t fun z _ => ?_
    have hstar := tr_star (G := K) z (I.filter fun y => f y = z)
      (fun y hy => by
        rw [mem_filter] at hy
        exact hy.2 ▸ (hf y (hIS hy.1)).2)
      (fun y hy y' hy' => hind y (mem_filter.1 hy).1 y' (mem_filter.1 hy').1)
    exact (card_le_card (subset_insert _ _)).trans (htr _ hstar)
  have hdeg : ∑ x ∈ S, (1 + (S.filter (K.Adj x)).card) ≤ 5 * n := by
    have h1 : ∑ x ∈ S, (S.filter (K.Adj x)).card ≤ ∑ x, K.degree x := by
      refine (sum_le_sum fun x _ => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => Nat.zero_le _)
      rw [← card_neighborFinset_eq_degree]
      exact card_le_card fun y hy => (mem_neighborFinset _ _ _).2 (mem_filter.1 hy).2
    rw [sum_degrees_eq_twice_card_edges] at h1
    have h2 : S.card ≤ n := (card_le_univ S).trans hW
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    omega
  have hcs : (S.card : ℝ) ^ 2 ≤
      (∑ x ∈ S, (1 + (S.filter (K.Adj x)).card : ℝ)) *
        ∑ x ∈ S, (1 : ℝ) / (1 + (S.filter (K.Adj x)).card) := by
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    have h1 := sq_sum_div_le_sum_sq_div S (fun _ => (1 : ℝ))
      (g := fun x => (1 + (S.filter (K.Adj x)).card : ℝ)) (fun _ _ => by positivity)
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one] at h1
    have h2 : 0 < ∑ x ∈ S, (1 + (S.filter (K.Adj x)).card : ℝ) :=
      sum_pos (fun _ _ => by positivity) h
    rwa [div_le_iff₀ h2, mul_comm] at h1
  have hdeg' : (∑ x ∈ S, (1 + (S.filter (K.Adj x)).card : ℝ)) ≤ 5 * n := by
    exact_mod_cast hdeg
  calc (S.card : ℝ) ^ 2 ≤ (5 * n) * (I.card : ℝ) :=
        hcs.trans (mul_le_mul hdeg' hsum (sum_nonneg fun _ _ => by positivity) (by positivity))
    _ ≤ (5 * n) * (t * (layer K c i).card) := by
        gcongr
        exact_mod_cast hI
    _ = 5 * n * t * (layer K c i).card := by ring

/-- Summing the layer bounds. -/
lemma card_le_of_dist_le (hK : K.Connected) (c : W) {n t r : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (htr : ∀ S, Tr K S → S.card ≤ t) (hW : Fintype.card W ≤ n)
    (hE : K.edgeFinset.card ≤ 2 * n) (hr : ∀ x, K.dist c x ≤ r) :
    (Fintype.card W : ℝ) ≤ (r + 1) * (5 * n * t : ℝ) ^ (1 - (1 / 2 : ℝ) ^ r) := by
  set M : ℝ := 5 * n * t with hM
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith
  have hx : ∀ i, ((layer K c i).card : ℝ) ≤ M ^ (1 - (1 / 2 : ℝ) ^ i) := by
    intro i
    induction i with
    | zero =>
      have : layer K c 0 = {c} := by
        ext x
        simp only [layer, mem_filter, mem_univ, true_and, mem_singleton]
        rw [(hK.preconnected c x).dist_eq_zero_iff, eq_comm]
      simp [this]
    | succ i ih =>
      have h1 := layer_sq_le hK c htr hW hE i
      have h2 : ((layer K c (i + 1)).card : ℝ) ^ 2 ≤
          (M ^ (1 - (1 / 2 : ℝ) ^ (i + 1))) ^ 2 := by
        refine h1.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
        rw [← hM, ← Real.rpow_natCast (M ^ _), ← Real.rpow_mul (by positivity)]
        nth_rewrite 1 [← Real.rpow_one M]
        rw [← Real.rpow_add (by positivity)]
        congr 1
        push_cast
        ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2
  have hsum : Fintype.card W = ∑ i ∈ range (r + 1), (layer K c i).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := fun x => K.dist c x)
      (fun x _ => mem_range.2 (Nat.lt_succ_of_le (hr x)))
  rw [hsum]
  push_cast
  refine (sum_le_card_nsmul (range (r + 1)) _ (M ^ (1 - (1 / 2 : ℝ) ^ r)) fun i hi => ?_).trans_eq
    (by rw [card_range, nsmul_eq_mul]; push_cast; ring)
  refine (hx i).trans (Real.rpow_le_rpow_of_exponent_le hM1 ?_)
  have : (1 / 2 : ℝ) ^ r ≤ (1 / 2) ^ i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_succ_iff.1 (mem_range.1 hi))
  linarith

/-- A large connected graph with few edges and no large induced tree has a long induced path. -/
lemma exists_long_path {W : Type} [Fintype W] {K : SimpleGraph W} (hK : K.Connected)
    {n t : ℕ} (hn : 2 ≤ n) (htr : ∀ S, Tr K S → S.card ≤ t) (hW : Fintype.card W ≤ n)
    (hE : K.edgeFinset.card ≤ 2 * n) {κ L : ℝ} (hL : 1 ≤ L) (htK : (t : ℝ) ≤ κ * L)
    (hbig : (n : ℝ) / L ^ 3 ≤ Fintype.card W) :
    ∃ k p, IndPath K k p ∧
      2 * Real.logb 2 (Real.logb 2 n)
        - 2 * Real.logb 2 (Real.logb 2 (5 * κ ^ 2 * L ^ 5)) - 1 ≤ k := by
  obtain ⟨x0⟩ := hK.nonempty
  have he : ∀ v : W, ∃ w, ∀ x, K.dist v x ≤ K.dist v w := by
    intro v
    obtain ⟨w, _, hw⟩ := exists_max_image univ (fun x => K.dist v x) ⟨x0, mem_univ _⟩
    exact ⟨w, fun x => hw x (mem_univ _)⟩
  choose far hfar using he
  obtain ⟨c, _, hc⟩ := exists_min_image univ (fun v => K.dist v (far v)) ⟨x0, mem_univ _⟩
  set r := K.dist c (far c) with hr
  have hrad : ∀ v, ∃ w, r ≤ K.dist v w := fun v => ⟨far v, hc v (mem_univ _)⟩
  obtain ⟨p, hp⟩ := exists_induced_path_of_radius _ W K rfl hK r hrad
  refine ⟨_, p, hp, ?_⟩
  have htree : r + 1 ≤ t := by
    obtain ⟨q, hq⟩ := hK.exists_walk_length_eq_dist c (far c)
    have h1 := indPath_geodesic hK q hq
    have h2 := htr _ h1.tr
    rw [h1.card_image] at h2
    omega
  have ht1 : 1 ≤ t := by omega
  have hcard := card_le_of_dist_le hK c (r := r) (by omega : 1 ≤ n) ht1 htr hW hE (hfar c)
  set M : ℝ := 5 * n * t with hM
  set Y : ℝ := 5 * κ ^ 2 * L ^ 5 with hY
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hnM : (n : ℝ) ≤ M := by
    rw [hM]
    nlinarith
  have hM0 : 0 < M := by linarith
  have hr1 : (r : ℝ) + 1 ≤ t := by exact_mod_cast htree
  have hM2 : M ^ ((1 / 2 : ℝ) ^ r) ≤ Y := by
    have h1 := hbig.trans hcard
    rw [Real.rpow_sub hM0, Real.rpow_one] at h1
    have hq : 0 < M ^ ((1 / 2 : ℝ) ^ r) := Real.rpow_pos_of_pos hM0 _
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < L ^ 3), mul_div_assoc', div_mul_eq_mul_div,
      le_div_iff₀ hq] at h1
    have h2 : M ^ ((1 / 2 : ℝ) ^ r) ≤ 5 * t * (r + 1) * L ^ 3 := by
      have hn0 : (0 : ℝ) < n := by linarith
      refine le_of_mul_le_mul_left ?_ hn0
      refine h1.trans_eq ?_
      rw [hM]
      ring
    have h3 : (t : ℝ) * (r + 1) ≤ (κ * L) ^ 2 := by
      rw [sq]
      exact mul_le_mul htK (hr1.trans htK) (by positivity) (le_trans (by positivity) htK)
    refine h2.trans ?_
    rw [hY]
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 5 * L ^ 3)
    nlinarith
  have hlog : (1 / 2 : ℝ) ^ r * Real.logb 2 M ≤ Real.logb 2 Y := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos hM0 _) hM2
    rwa [Real.logb_rpow_eq_mul_logb_of_pos hM0] at h1
  have hln : 1 ≤ Real.logb 2 n := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) two_pos hn2
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hlnM : Real.logb 2 n ≤ Real.logb 2 M :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hnM
  have h4 : Real.logb 2 n ≤ 2 ^ r * Real.logb 2 Y := by
    have h1 : (1 / 2 : ℝ) ^ r * Real.logb 2 n ≤ Real.logb 2 Y :=
      (mul_le_mul_of_nonneg_left hlnM (by positivity)).trans hlog
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ r)
    rwa [← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul] at h2
  have hY0 : 0 < Real.logb 2 Y := by
    by_contra h
    have : (2 : ℝ) ^ r * Real.logb 2 Y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  have h5 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h4
  rw [Real.logb_mul (by positivity) hY0.ne', Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at h5
  have h6 : (2 * r : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) + 1 := by
    have h : 2 * r ≤ 2 * r - 1 + 1 := by omega
    exact_mod_cast h
  linarith

end Layers

/-! ### The two-core and the attached trees -/

section Core

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The two-core of the graph induced on `F`: the largest subset of minimum degree two. -/
def core (F : Finset V) : Finset V :=
  (F.powerset.filter fun H => ∀ v ∈ H, 2 ≤ (H.filter (G.Adj v)).card).sup id

variable {G}

lemma mem_core {F : Finset V} {x : V} :
    x ∈ core G F ↔ ∃ H ⊆ F, (∀ v ∈ H, 2 ≤ (H.filter (G.Adj v)).card) ∧ x ∈ H := by
  simp [core, Finset.mem_sup, and_assoc]

lemma core_subset (F : Finset V) : core G F ⊆ F := fun x hx => by
  obtain ⟨H, hH, _, hxH⟩ := mem_core.1 hx
  exact hH hxH

lemma two_le_core_degree {F : Finset V} {v : V} (hv : v ∈ core G F) :
    2 ≤ ((core G F).filter (G.Adj v)).card := by
  obtain ⟨H, hH, hd, hvH⟩ := mem_core.1 hv
  refine (hd v hvH).trans (card_le_card (filter_subset_filter _ fun x hx => ?_))
  exact mem_core.2 ⟨H, hH, hd, hx⟩

/-- A connected set splits into induced trees rooted at the vertices of its two-core; if the
core is empty, the set itself induces a tree. -/
lemma core_decomp (F : Finset V) (hF : Conn G F) :
    (core G F = ∅ → Tr G F) ∧
    ((core G F).Nonempty → ∃ root : V → V, (∀ x ∈ F, root x ∈ core G F) ∧
      (∀ h ∈ core G F, root h = h) ∧ (∀ v ∈ core G F, Tr G (F.filter fun x => root x = v)) ∧
      (∀ x ∈ F, ∀ y ∈ F, G.Adj x y → root x = root y ∨ (root x = x ∧ root y = y))) := by
  induction F using Finset.strongInduction with
  | _ F ih =>
  by_cases hmin : ∀ x ∈ F, 2 ≤ (F.filter (G.Adj x)).card
  · have hcF : core G F = F :=
      (core_subset F).antisymm fun x hx => mem_core.2 ⟨F, Subset.refl _, hmin, hx⟩
    refine ⟨fun h => ?_, fun _ => ⟨id, ?_, fun _ _ => rfl, ?_, ?_⟩⟩
    · exact absurd (hcF ▸ h) hF.1.ne_empty
    · intro x hx
      rwa [hcF]
    · intro v hv
      rw [hcF] at hv
      have : (F.filter fun x => id x = v) = {v} := by
        ext x
        simp only [mem_filter, id, mem_singleton, and_iff_right_iff_imp]
        rintro rfl
        exact hv
      rw [this]
      exact tr_singleton v
    · exact fun x _ y _ _ => Or.inr ⟨rfl, rfl⟩
  push Not at hmin
  obtain ⟨x, hxF, hx⟩ := hmin
  have hxc : x ∉ core G F := fun h => by
    have h1 := two_le_core_degree h
    have h2 := card_le_card (filter_subset_filter (G.Adj x) (core_subset (G := G) F))
    omega
  rcases (F.erase x).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · have hFx : F = {x} := by rw [← insert_erase hxF, h0, insert_empty]
    have hc : core G F = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have h1 := core_subset F hy
      rw [hFx, mem_singleton] at h1
      exact hxc (h1 ▸ hy)
    refine ⟨fun _ => hFx ▸ tr_singleton x, fun h => absurd hc h.ne_empty⟩
  obtain ⟨y, hy⟩ : ∃ y, F.filter (G.Adj x) = {y} := by
    refine card_eq_one.1 (le_antisymm (by omega) (card_pos.2 ?_))
    rcases Relation.ReflTransGen.cases_head (hF.2 x hxF z (mem_of_mem_erase hz)) with
      h | ⟨c, hc, _⟩
    · exact absurd h.symm (ne_of_mem_erase hz)
    · exact ⟨c, mem_filter.2 ⟨hc.2.2, hc.1⟩⟩
  have hym : y ∈ F.filter (G.Adj x) := hy ▸ mem_singleton_self y
  rw [mem_filter] at hym
  obtain ⟨hyF, hxy⟩ := hym
  have huniq : ∀ a ∈ F, G.Adj x a → a = y := by
    intro a ha h
    have : a ∈ F.filter (G.Adj x) := mem_filter.2 ⟨ha, h⟩
    rwa [hy, mem_singleton] at this
  have hyF' : y ∈ F.erase x := mem_erase.2 ⟨hxy.ne', hyF⟩
  have hF' : Conn G (F.erase x) := by
    refine ⟨⟨y, hyF'⟩, fun a ha b hb => ?_⟩
    have := Rch.project (G := G) (S := F) (T := F.erase x) (fun w => if w = x then y else w)
      (fun c hc d hd hcd => by
        by_cases h1 : c = x <;> by_cases h2 : d = x <;> simp only [h1, h2, ite_true, ite_false]
        · exact Or.inl trivial
        · exact Or.inl (huniq d hd (h1 ▸ hcd)).symm
        · exact Or.inl (huniq c hc (h2 ▸ hcd.symm))
        · exact Or.inr ⟨hcd, mem_erase.2 ⟨h1, hc⟩, mem_erase.2 ⟨h2, hd⟩⟩)
      (hF.2 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    simpa only [ite_eq_right (ne_of_mem_erase ha), ite_eq_right (ne_of_mem_erase hb)] using this
  have hcore : core G (F.erase x) = core G F := by
    refine Subset.antisymm (fun a ha => ?_) fun a ha => ?_
    · obtain ⟨H, hH, hd, haH⟩ := mem_core.1 ha
      exact mem_core.2 ⟨H, hH.trans (erase_subset _ _), hd, haH⟩
    · refine mem_core.2 ⟨core G F, fun b hb => ?_, fun v hv => two_le_core_degree hv, ha⟩
      exact mem_erase.2 ⟨fun h => hxc (h ▸ hb), core_subset F hb⟩
  have hFins : F = F.erase x ∪ {x} := by
    rw [union_singleton, insert_erase hxF]
  have pend : ∀ A ⊆ F.erase x, y ∈ A → Tr G A → Tr G (A ∪ {x}) := by
    intro A hA hyA hTr
    refine hTr.pendant hyA (fun h => (mem_erase.1 (hA h)).1 rfl) hxy.symm fun a ha h => ?_
    exact huniq a (mem_of_mem_erase (hA ha)) h.symm
  have IH := ih (F.erase x) (erase_ssubset hxF) hF'
  rw [hcore] at IH
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hFins]
    exact pend _ (Subset.refl _) hyF' (IH.1 h)
  obtain ⟨root, hr1, hr2, hr3, hr4⟩ := IH.2 h
  set root' : V → V := fun a => if a = x then root y else root a with hroot'
  have hne : ∀ a, a ≠ x → root' a = root a := fun a ha => ite_eq_right ha
  have hrx : root' x = root y := ite_eq_left rfl
  have hcx : ∀ h ∈ core G F, h ≠ x := fun a ha hax => hxc (hax ▸ ha)
  refine ⟨root', ?_, ?_, ?_, ?_⟩
  · intro a ha
    by_cases hax : a = x
    · rw [hax, hrx]
      exact hr1 y hyF'
    · rw [hne a hax]
      exact hr1 a (mem_erase.2 ⟨hax, ha⟩)
  · intro a ha
    rw [hne a (hcx a ha), hr2 a ha]
  · intro v hv
    have hfil : (F.erase x).filter (fun a => root' a = v) =
        (F.erase x).filter (fun a => root a = v) :=
      filter_congr fun a ha => by rw [hne a (ne_of_mem_erase ha)]
    by_cases hyv : root y = v
    · have : F.filter (fun a => root' a = v) =
          (F.erase x).filter (fun a => root a = v) ∪ {x} := by
        conv_lhs => rw [hFins]
        rw [filter_union, hfil, filter_singleton, ite_eq_left (by rw [hrx, hyv])]
      rw [this]
      exact pend _ (filter_subset _ _) (mem_filter.2 ⟨hyF', hyv⟩) (hr3 v hv)
    · have : F.filter (fun a => root' a = v) = (F.erase x).filter (fun a => root a = v) := by
        conv_lhs => rw [hFins]
        rw [filter_union, hfil, filter_singleton, ite_eq_right (by rwa [hrx]), union_empty]
      rw [this]
      exact hr3 v hv
  · intro a ha b hb hab
    by_cases hax : a = x
    · subst hax
      have hby := huniq b hb hab
      subst hby
      exact Or.inl (by rw [hrx, hne b hxy.ne'])
    by_cases hbx : b = x
    · subst hbx
      have hay := huniq a ha hab.symm
      subst hay
      exact Or.inl (by rw [hrx, hne a hxy.ne'])
    rw [hne a hax, hne b hbx]
    exact hr4 a (mem_erase.2 ⟨hax, ha⟩) b (mem_erase.2 ⟨hbx, hb⟩) hab

end Core

/-! ### Deleting end trees -/

section Deletion

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A tree of the induced subgraph on `H` is a tree of `G`. -/
lemma tr_map (H : Set V) [Fintype H] {S : Finset H} (h : Tr (G.induce H) S) :
    Tr G (S.map (Function.Embedding.subtype _)) := by
  set e := Function.Embedding.subtype (· ∈ H)
  have hR : ∀ a b : H, Rch (G.induce H) S a b → Rch G (S.map e) a.1 b.1 := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      exact ih.tail ⟨hbc.1, mem_map_of_mem e hbc.2.1, mem_map_of_mem e hbc.2.2⟩
  refine ⟨⟨h.1.1.map, fun x hx y hy => ?_⟩, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_map.1 (show x ∈ S.map e from hx)
    obtain ⟨b, hb, rfl⟩ := mem_map.1 (show y ∈ S.map e from hy)
    exact hR a b (h.1.2 a ha b hb)
  have hE : edgesIn G (S.map e) = (edgesIn (G.induce H) S).map e.sym2Map := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      rw [mem_edgesIn]
      constructor
      · rintro ⟨hxy, hx, hy⟩
        obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
        obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
        exact mem_map.2 ⟨s(a, b), mem_edgesIn.2 ⟨hxy, ha, hb⟩, rfl⟩
      · intro h'
        obtain ⟨w, hw, hwe⟩ := mem_map.1 h'
        induction w using Sym2.ind with
        | _ a b =>
          rw [mem_edgesIn] at hw
          rcases Sym2.eq_iff.1 hwe with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]
            exact ⟨hw.1, mem_map_of_mem e hw.2.1, mem_map_of_mem e hw.2.2⟩
          · rw [← h1, ← h2]
            exact ⟨hw.1.symm, mem_map_of_mem e hw.2.2, mem_map_of_mem e hw.2.1⟩
  rw [hE, card_map, card_map]
  exact h.2

lemma conn_induce {H : Finset V} (hH : Conn G H) : (G.induce (H : Set V)).Connected := by
  have key : ∀ x y, Rch G H x y → ∀ (hx : x ∈ H) (hy : y ∈ H),
      (G.induce (H : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | refl => exact fun _ _ => Reachable.refl _
    | tail _ hbc ih =>
      intro hx hy
      exact (ih hx hbc.2.1).trans (Adj.reachable (show (G.induce (H : Set V)).Adj
        ⟨_, hbc.2.1⟩ ⟨_, hy⟩ from hbc.1))
  have : Nonempty (H : Set V) := hH.1.to_subtype
  exact ⟨fun a b => key _ _ (hH.2 _ a.2 _ b.2) a.2 b.2⟩

/-- A long induced path inside a large connected set with a sparse induced graph. -/
lemma exists_path_in {H : Finset V} (hH : Conn G H) {n t : ℕ} (hn : 2 ≤ n)
    (htr : ∀ S, Tr G S → S.card ≤ t) (hV : Fintype.card V ≤ n) (hE : G.edgeFinset.card ≤ 2 * n)
    {κ L : ℝ} (hL : 1 ≤ L) (htK : (t : ℝ) ≤ κ * L) (hbig : (n : ℝ) / L ^ 3 ≤ H.card) :
    ∃ k p, IndPath G k p ∧ (∀ i < k, p i ∈ H) ∧
      2 * Real.logb 2 (Real.logb 2 n)
        - 2 * Real.logb 2 (Real.logb 2 (5 * κ ^ 2 * L ^ 5)) - 1 ≤ k := by
  have hcard : Fintype.card (H : Set V) = H.card := by simp
  have htr' : ∀ S, Tr (G.induce (H : Set V)) S → S.card ≤ t := by
    intro S hS
    have := htr (S.map (Function.Embedding.subtype _)) (tr_map (G := G) (H : Set V) (S := S) hS)
    rwa [card_map] at this
  have hE' : (G.induce (H : Set V)).edgeFinset.card ≤ 2 * n := by
    refine le_trans ?_ hE
    refine card_le_card_of_injOn (Sym2.map Subtype.val) (fun z hz => ?_)
      (Sym2.map.injective Subtype.val_injective).injOn
    induction z using Sym2.ind with
    | _ a b =>
      rw [mem_coe, mem_edgeFinset] at hz
      rw [Sym2.map_mk, mem_coe, mem_edgeFinset]
      exact hz
  obtain ⟨k, p, hp, hk⟩ := exists_long_path (conn_induce hH) hn htr'
    (hcard ▸ (card_le_univ H).trans hV) hE' hL htK (by rwa [hcard])
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨a, ha⟩ := hH.1
    exact ⟨0, fun _ => a, ⟨fun i hi => by omega, fun i hi => by omega⟩,
      fun i hi => by omega, hk⟩
  refine ⟨k, fun i => (p i).1, ⟨fun i hi j hj he => hp.1 i hi j hj (Subtype.ext he),
    fun i hi j hj => hp.2 i hi j hj⟩, fun i _ => (p i).2, hk⟩

/-- The deletion argument: the number of vertices is at most the excess times the largest
possible end tree, plus the size of the final remainder. -/
lemma card_le_excess_mul {n t : ℕ} (hn : 2 ≤ n) (htr : ∀ S, Tr G S → S.card ≤ t)
    (hV : Fintype.card V ≤ n) (hE : G.edgeFinset.card ≤ 2 * n) {κ L w D : ℝ} (hL : 1 ≤ L)
    (hnL : L ^ 3 ≤ n) (htK : (t : ℝ) ≤ κ * L)
    (hD : D = Real.logb 2 (Real.logb 2 (5 * κ ^ 2 * L ^ 5)) + 3 / 2)
    (hw : w = (t : ℝ) / 2 - Real.logb 2 (Real.logb 2 n) + D)
    (F : Finset V) (hF : Conn G F) :
    (F.card : ℝ) ≤ (((edgesIn G F).card : ℝ) + 1 - F.card) * max w 0 + t * n / L ^ 3 := by
  induction F using Finset.strongInduction with
  | _ F ih =>
  have hbig : (1 : ℝ) ≤ n / L ^ 3 := by
    rwa [le_div_iff₀ (by positivity), one_mul]
  have hrem : (t : ℝ) ≤ t * n / L ^ 3 := by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_right (by positivity) hbig
  have hdec := core_decomp F hF
  have hsplit : ∀ root : V → V, (∀ x ∈ F, root x ∈ core G F) →
      F.card = ∑ v ∈ core G F, (F.filter fun x => root x = v).card :=
    fun root h => card_eq_sum_card_fiberwise h
  -- the excess of a connected set is nonnegative
  have hex : ∀ A : Finset V, Conn G A → (0 : ℝ) ≤ ((edgesIn G A).card : ℝ) + 1 - A.card := by
    intro A hA
    have : Nonempty (A : Set V) := hA.1.to_subtype
    have h1 := (conn_induce hA).card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card (α := (A : Set V))] at h1
    have h2 : Nat.card (G.induce (A : Set V)).edgeSet ≤ (edgesIn G A).card := by
      rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
      refine card_le_card_of_injOn (Sym2.map Subtype.val) (fun z hz => ?_)
        (Sym2.map.injective Subtype.val_injective).injOn
      induction z using Sym2.ind with
      | _ a b =>
        rw [mem_coe, mem_edgeFinset] at hz
        rw [Sym2.map_mk, mem_coe, mem_edgesIn]
        exact ⟨hz, a.2, b.2⟩
    have h3 : Fintype.card (A : Set V) = A.card := by simp
    have : A.card ≤ (edgesIn G A).card + 1 := by omega
    have : (A.card : ℝ) ≤ (edgesIn G A).card + 1 := by exact_mod_cast this
    linarith
  have h0 := mul_nonneg (hex F hF) (le_max_right w 0)
  rcases (core G F).eq_empty_or_nonempty with hc | hc
  · have h1 : (F.card : ℝ) ≤ t := by exact_mod_cast htr _ (hdec.1 hc)
    linarith
  obtain ⟨root, hr1, hr2, hr3, hr4⟩ := hdec.2 hc
  have hmemfib : ∀ v a, a ∈ F.filter (fun x => root x = v) ↔ a ∈ F ∧ root a = v :=
    fun v a => mem_filter
  have hproj : ∀ a ∈ F, ∀ b ∈ F, G.Adj a b → root a = root b ∨
      (G.Adj (root a) (root b) ∧ root a ∈ core G F ∧ root b ∈ core G F) := by
    intro a ha b hb hab
    rcases hr4 a ha b hb hab with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by rwa [h1, h2], hr1 a ha, hr1 b hb⟩
  have hcF : core G F ⊆ F := core_subset F
  have hHconn : Conn G (core G F) := by
    refine ⟨hc, fun x hx y hy => ?_⟩
    have := Rch.project root hproj (hF.2 x (hcF hx) y (hcF hy))
    rwa [hr2 x hx, hr2 y hy] at this
  by_cases hsmall : ((core G F).card : ℝ) < n / L ^ 3
  · have h1 : F.card ≤ (core G F).card * t := by
      rw [hsplit root hr1]
      exact (sum_le_card_nsmul _ _ t fun v hv => htr _ (hr3 v hv)).trans_eq (smul_eq_mul _ _)
    have h2 : (F.card : ℝ) ≤ (core G F).card * t := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_right hsmall.le (show (0 : ℝ) ≤ t by positivity)
    have h4 : (n : ℝ) / L ^ 3 * t = t * n / L ^ 3 := by ring
    linarith
  -- a longest induced path in the core
  set H := core G F with hHdef
  let P : ℕ → Prop := fun k => ∃ p, IndPath G k p ∧ ∀ i < k, p i ∈ H
  obtain ⟨k0, p0, hp0, hp0H, hk0⟩ :=
    exists_path_in hHconn hn htr hV hE hL htK (not_lt.1 hsmall)
  have hPbound : ∀ k, P k → k ≤ H.card := by
    rintro k ⟨p, hp, hpH⟩
    rw [← hp.card_image]
    refine card_le_card fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
    exact hpH i (mem_range.1 hi)
  have hP2 : P 2 := by
    obtain ⟨a, ha⟩ := hc
    obtain ⟨b, hb⟩ := card_pos.1
      (lt_of_lt_of_le two_pos (two_le_core_degree (hHdef ▸ ha)))
    rw [mem_filter] at hb
    refine ⟨fun i => if i = 0 then a else b, ⟨fun i hi j hj he => ?_, fun i hi j hj => ?_⟩,
      fun i _ => ?_⟩
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        simp [hb.2.ne, hb.2.ne'] at he ⊢
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        simp [hb.2, hb.2.symm]
    · dsimp only
      split
      · exact ha
      · exact hb.1
  set k := Nat.findGreatest P H.card with hkdef
  have hk2 : 2 ≤ k := Nat.le_findGreatest (hPbound 2 hP2) hP2
  have hPk : P k := Nat.findGreatest_spec (hPbound 2 hP2) hP2
  have hmax : ∀ m, P m → m ≤ k := fun m hm => Nat.le_findGreatest (hPbound m hm) hm
  have hklong : 2 * Real.logb 2 (Real.logb 2 n) - 2 * D + 2 ≤ k := by
    have : (k0 : ℝ) ≤ k := by exact_mod_cast hmax k0 ⟨p0, hp0, hp0H⟩
    rw [hD]
    linarith
  obtain ⟨p, hp, hpH⟩ := hPk
  -- deleting the tree at an end of the path keeps the set connected
  have hstep : ∀ q : ℕ → V, IndPath G k q → (∀ i < k, q i ∈ H) →
      (F.filter fun x => root x = q 0).card ≤ (F.filter fun x => root x = q (k - 1)).card →
      (F.card : ℝ) ≤ (((edgesIn G F).card : ℝ) + 1 - F.card) * max w 0 + t * n / L ^ 3 := by
    intro q hq hqH hle
    have h0H : q 0 ∈ H := hqH 0 (by omega)
    have h1H : q (k - 1) ∈ H := hqH _ (by omega)
    have hqne : ∀ i < k, ∀ j < k, i ≠ j → q i ≠ q j := fun i hi j hj h he => h (hq.1 i hi j hj he)
    set Tu := F.filter fun x => root x = q 0 with hTu
    set Tv := F.filter fun x => root x = q (k - 1) with hTv
    -- the two end trees joined by the path form an induced tree
    have hcross : ∀ a ∈ F, ∀ b ∈ F, root a ≠ root b → G.Adj a b → a = root a ∧ b = root b := by
      intro a ha b hb h hab
      rcases hr4 a ha b hb hab with h' | ⟨h1, h2⟩
      · exact absurd h' h
      · exact ⟨h1.symm, h2.symm⟩
    have hjoin : ∀ j, j + 2 ≤ k →
        Tr G (Tu ∪ (Ico 1 (j + 1)).image q) := by
      intro j
      induction j with
      | zero =>
        intro _
        simpa using hr3 _ h0H
      | succ j ihj =>
        intro hj
        have h1 := ihj (by omega)
        have hstepeq : Tu ∪ (Ico 1 (j + 1 + 1)).image q =
            (Tu ∪ (Ico 1 (j + 1)).image q) ∪ {q (j + 1)} := by
          rw [← insert_Ico_right_eq_Ico_add_one (show 1 ≤ j + 1 by omega), image_insert,
            union_insert, union_comm _ {_}, ← insert_eq]
        have hbH : q (j + 1) ∈ H := hqH _ (by omega)
        rw [hstepeq]
        have hqjmem : q j ∈ Tu ∪ (Ico 1 (j + 1)).image q := by
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · exact mem_union_left _ ((hmemfib _ _).2 ⟨hcF h0H, hr2 _ h0H⟩)
          · exact mem_union_right _ (mem_image_of_mem q (mem_Ico.2 ⟨hj0, by omega⟩))
        refine h1.pendant hqjmem ?_ ((hq.2 j (by omega) (j + 1) (by omega)).2 (Or.inl rfl)) ?_
        · rw [mem_union, not_or]
          constructor
          · intro h
            have h2 := ((hmemfib _ _).1 h).2
            rw [hr2 _ hbH] at h2
            exact hqne _ (by omega) _ (by omega) (by omega) h2
          · intro h
            obtain ⟨i, hi, he⟩ := mem_image.1 h
            rw [mem_Ico] at hi
            exact hqne _ (by omega) _ (by omega) (by omega) he
        · intro a ha hab
          rcases mem_union.1 ha with ha | ha
          · obtain ⟨haF, hra⟩ := (hmemfib _ _).1 ha
            have hne : root a ≠ root (q (j + 1)) := by
              rw [hra, hr2 _ hbH]
              exact hqne _ (by omega) _ (by omega) (by omega)
            have h2 := (hcross a haF _ (hcF hbH) hne hab).1
            rw [hra] at h2
            rw [h2] at hab ⊢
            have := (hq.2 0 (by omega) (j + 1) (by omega)).1 hab
            rw [show j = 0 by omega]
          · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
            rw [mem_Ico] at hi
            have := (hq.2 i (by omega) (j + 1) (by omega)).1 hab
            rw [show i = j by omega]
    have hmid : ((Ico 1 (k - 1)).image q).card = k - 2 := by
      rw [card_image_of_injOn, Nat.card_Ico]
      · omega
      intro i hi j hj he
      rw [coe_Ico, Set.mem_Ico] at hi hj
      exact hq.1 i (by omega) j (by omega) he
    have hdis1 : Disjoint Tu ((Ico 1 (k - 1)).image q) := by
      refine disjoint_left.2 fun a ha h => ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      rw [mem_Ico] at hi
      have h2 := ((hmemfib _ _).1 ha).2
      rw [hr2 _ (hqH i (by omega))] at h2
      exact hqne i (by omega) 0 (by omega) (by omega) h2
    have htree : Tr G ((Tu ∪ (Ico 1 (k - 1)).image q) ∪ Tv) := by
      have hbase := hjoin (k - 2) (by omega)
      rw [show k - 2 + 1 = k - 1 by omega] at hbase
      have hmemA : q (k - 2) ∈ Tu ∪ (Ico 1 (k - 1)).image q := by
        rcases Nat.eq_zero_or_pos (k - 2) with h | h
        · rw [h]
          exact mem_union_left _ ((hmemfib _ _).2 ⟨hcF h0H, hr2 _ h0H⟩)
        · exact mem_union_right _ (mem_image_of_mem q (mem_Ico.2 ⟨h, by omega⟩))
      refine hbase.glue (hr3 _ h1H) ?_ hmemA ((hmemfib _ _).2 ⟨hcF h1H, hr2 _ h1H⟩)
        ((hq.2 (k - 2) (by omega) (k - 1) (by omega)).2 (Or.inl (by omega))) ?_
      · rw [disjoint_union_left]
        constructor
        · refine disjoint_left.2 fun a ha h => ?_
          have h2 := ((hmemfib _ _).1 ha).2
          rw [((hmemfib _ _).1 h).2] at h2
          exact hqne _ (by omega) 0 (by omega) (by omega) h2
        · refine disjoint_left.2 fun a ha h => ?_
          obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
          rw [mem_Ico] at hi
          have h2 := ((hmemfib _ _).1 h).2
          rw [hr2 _ (hqH i (by omega))] at h2
          exact hqne i (by omega) _ (by omega) (by omega) h2
      · intro a ha b hb hab
        obtain ⟨hbF, hrb⟩ := (hmemfib _ _).1 hb
        rcases mem_union.1 ha with ha | ha
        · obtain ⟨haF, hra⟩ := (hmemfib _ _).1 ha
          have hne : root a ≠ root b := by
            rw [hra, hrb]
            exact hqne _ (by omega) _ (by omega) (by omega)
          obtain ⟨h2, h3⟩ := hcross a haF b hbF hne hab
          rw [hra] at h2
          rw [hrb] at h3
          rw [h2, h3] at hab
          have := (hq.2 0 (by omega) (k - 1) (by omega)).1 hab
          refine ⟨?_, h3⟩
          rw [h2, show k - 2 = 0 by omega]
        · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
          rw [mem_Ico] at hi
          have hiH := hqH i (by omega)
          have hne : root (q i) ≠ root b := by
            rw [hr2 _ hiH, hrb]
            exact hqne _ (by omega) _ (by omega) (by omega)
          have h3 := (hcross _ (hcF hiH) b hbF hne hab).2
          rw [hrb] at h3
          rw [h3] at hab
          have := (hq.2 i (by omega) (k - 1) (by omega)).1 hab
          exact ⟨by rw [show i = k - 2 by omega], h3⟩
    have hsize : Tu.card + (k - 2) + Tv.card ≤ t := by
      have h1 := htr _ htree
      have hdis2 : Disjoint (Tu ∪ (Ico 1 (k - 1)).image q) Tv := by
        rw [disjoint_union_left]
        constructor
        · refine disjoint_left.2 fun a ha h => ?_
          have h2 := ((hmemfib _ _).1 ha).2
          rw [((hmemfib _ _).1 h).2] at h2
          exact hqne _ (by omega) 0 (by omega) (by omega) h2
        · refine disjoint_left.2 fun a ha h => ?_
          obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
          rw [mem_Ico] at hi
          have h2 := ((hmemfib _ _).1 h).2
          rw [hr2 _ (hqH i (by omega))] at h2
          exact hqne i (by omega) _ (by omega) (by omega) h2
      rwa [card_union_of_disjoint hdis2, card_union_of_disjoint hdis1, hmid] at h1
    -- the smaller end tree is small
    have hTuw : (Tu.card : ℝ) ≤ w := by
      have h1 : 2 * Tu.card + k ≤ t + 2 := by omega
      have h2 : 2 * (Tu.card : ℝ) + k ≤ t + 2 := by exact_mod_cast h1
      rw [hw]
      linarith
    have huTu : q 0 ∈ Tu := (hmemfib _ _).2 ⟨hcF h0H, hr2 _ h0H⟩
    -- the core stays connected without the end vertex
    have h1u : q 1 ∈ H.erase (q 0) :=
      mem_erase.2 ⟨hqne _ (by omega) _ (by omega) one_ne_zero, hqH 1 (by omega)⟩
    have hHu : ∀ x ∈ H.erase (q 0), Rch G (H.erase (q 0)) x (q 1) := by
      intro x hx
      by_contra hxn
      have hpath : ∀ i, 1 ≤ i → i < k → Rch G (H.erase (q 0)) (q 1) (q i) := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => exact fun _ => Relation.ReflTransGen.refl
        | succ i hi ihi =>
          intro hik
          refine (ihi (by omega)).trans (Rch.adj ((hq.2 i (by omega) (i + 1) hik).2 (Or.inl rfl))
            (mem_erase.2 ⟨hqne _ (by omega) _ (by omega) (by omega), hqH i (by omega)⟩)
            (mem_erase.2 ⟨hqne _ hik _ (by omega) (by omega), hqH _ hik⟩))
      have hfind : ∀ a, Rch G H a (q 0) → a ∈ H.erase (q 0) →
          ∃ y ∈ H.erase (q 0), Rch G (H.erase (q 0)) a y ∧ G.Adj y (q 0) := by
        intro a ha
        induction ha using Relation.ReflTransGen.head_induction_on with
        | refl => exact fun h => absurd rfl (mem_erase.1 h).1
        | @head a c hac _ ih2 =>
          intro ha
          by_cases hcu : c = q 0
          · exact ⟨a, ha, Relation.ReflTransGen.refl, hcu ▸ hac.1⟩
          have hc' : c ∈ H.erase (q 0) := mem_erase.2 ⟨hcu, hac.2.2⟩
          obtain ⟨y, hy, hcy, hyu⟩ := ih2 hc'
          exact ⟨y, hy, (Rch.adj hac.1 ha hc').trans hcy, hyu⟩
      obtain ⟨y, hy, hxy, hyu⟩ := hfind x (hHconn.2 x (mem_of_mem_erase hx) _ h0H) hx
      have hyn : ¬ Rch G (H.erase (q 0)) y (q 1) := fun h => hxn (hxy.trans h)
      have hyq : ∀ i < k, y ≠ q i := by
        intro i hi h
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact (mem_erase.1 hy).1 h
        · exact hyn (h ▸ (hpath i hi0 hi).symm)
      have hyadj : ∀ i < k, G.Adj y (q i) → i = 0 := by
        intro i hi h
        by_contra hi0
        have hqi : q i ∈ H.erase (q 0) :=
          mem_erase.2 ⟨hqne _ hi _ (by omega) hi0, hqH i hi⟩
        exact hyn ((Rch.adj h hy hqi).trans (hpath i (by omega) hi).symm)
      have hext : P (k + 1) := by
        set q'' : ℕ → V := fun i => if i = 0 then y else q (i - 1) with hq''
        have h0 : q'' 0 = y := ite_eq_left rfl
        have hs : ∀ i, i ≠ 0 → q'' i = q (i - 1) := fun i h => ite_eq_right h
        have hzero : ∀ j < k + 1, j ≠ 0 → (G.Adj y (q'' j) ↔ j = 1) := by
          intro j hj hj0
          rw [hs j hj0]
          constructor
          · intro h
            have := hyadj (j - 1) (by omega) h
            omega
          · rintro rfl
            exact hyu
        refine ⟨q'', ⟨fun i hi j hj he => ?_, fun i hi j hj => ?_⟩, fun i hi => ?_⟩
        · by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
          · rw [hi0, hj0]
          · rw [hi0, h0, hs j hj0] at he
            exact absurd he (hyq _ (by omega))
          · rw [hj0, h0, hs i hi0] at he
            exact absurd he.symm (hyq _ (by omega))
          · rw [hs i hi0, hs j hj0] at he
            have := hq.1 _ (by omega) _ (by omega) he
            omega
        · by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
          · rw [hi0, hj0]
            simp
          · rw [hi0, h0, hzero j hj hj0]
            omega
          · rw [hj0, h0, adj_comm, hzero i hi hi0]
            omega
          · rw [hs i hi0, hs j hj0, hq.2 _ (by omega) _ (by omega)]
            omega
        · by_cases hi0 : i = 0
          · rw [hi0, h0]
            exact mem_of_mem_erase hy
          · rw [hs i hi0]
            exact hqH _ (by omega)
      have := hmax _ hext
      omega
    have hHu' : Conn G (H.erase (q 0)) :=
      ⟨⟨_, h1u⟩, fun x hx y hy => (hHu x hx).trans (hHu y hy).symm⟩
    -- the remainder
    set F' := F \ Tu with hF'
    have hF'ss : F' ⊂ F := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.1 (h (hcF h0H))).2 huTu
    have hsubF' : H.erase (q 0) ⊆ F' := by
      intro a ha
      obtain ⟨hau, haH⟩ := mem_erase.1 ha
      refine mem_sdiff.2 ⟨hcF haH, fun h => hau ?_⟩
      have h2 := ((hmemfib _ _).1 h).2
      rwa [hr2 a haH] at h2
    have hroot : ∀ a ∈ F', Rch G F' a (root a) := by
      intro a ha
      obtain ⟨haF, haT⟩ := mem_sdiff.1 ha
      have hrT : root a ≠ q 0 := fun h => haT ((hmemfib _ _).2 ⟨haF, h⟩)
      have haf : a ∈ F.filter (fun x => root x = root a) := (hmemfib _ _).2 ⟨haF, rfl⟩
      have hrf : root a ∈ F.filter (fun x => root x = root a) :=
        (hmemfib _ _).2 ⟨hcF (hr1 a haF), hr2 _ (hr1 a haF)⟩
      refine ((hr3 _ (hr1 a haF)).1.2 a haf _ hrf).mono fun b hb => ?_
      obtain ⟨hbF, hrb⟩ := (hmemfib _ _).1 hb
      refine mem_sdiff.2 ⟨hbF, fun h => hrT ?_⟩
      rw [← hrb]
      exact ((hmemfib _ _).1 h).2
    have hF'conn : Conn G F' := by
      refine ⟨⟨q 1, hsubF' h1u⟩, fun a ha b hb => ?_⟩
      have hmem : ∀ a ∈ F', root a ∈ H.erase (q 0) := by
        intro a ha
        obtain ⟨haF, haT⟩ := mem_sdiff.1 ha
        exact mem_erase.2 ⟨fun h => haT ((hmemfib _ _).2 ⟨haF, h⟩), hr1 a haF⟩
      have h1 := (hHu'.2 _ (hmem a ha) _ (hmem b hb)).mono hsubF'
      exact ((hroot a ha).trans h1).trans (hroot b hb).symm
    -- the excess drops
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.1 (two_le_core_degree (hHdef ▸ h0H))
    rw [← hHdef, mem_filter] at hx1 hx2
    have hxF' : ∀ x, x ∈ H → G.Adj (q 0) x → x ∈ F' ∧ x ∉ Tu := by
      intro x hx hadj
      have h := hsubF' (mem_erase.2 ⟨hadj.ne', hx⟩)
      exact ⟨h, (mem_sdiff.1 h).2⟩
    have hnew : ∀ x, x ∈ H → G.Adj (q 0) x →
        s(q 0, x) ∉ edgesIn G F' ∧ s(q 0, x) ∉ edgesIn G Tu := by
      intro x hx hadj
      rw [mem_edgesIn, mem_edgesIn]
      exact ⟨fun h => (mem_sdiff.1 h.2.1).2 huTu, fun h => (hxF' x hx hadj).2 h.2.2⟩
    have hedges : (edgesIn G F').card + (edgesIn G Tu).card + 2 ≤ (edgesIn G F).card := by
      have hsub : insert s(q 0, x1) (insert s(q 0, x2) (edgesIn G F' ∪ edgesIn G Tu)) ⊆
          edgesIn G F := by
        have hmono : ∀ A ⊆ F, edgesIn G A ⊆ edgesIn G F := by
          intro A hA e he
          induction e using Sym2.ind with
          | _ a b =>
            rw [mem_edgesIn] at he ⊢
            exact ⟨he.1, hA he.2.1, hA he.2.2⟩
        refine insert_subset ?_ (insert_subset ?_
          (union_subset (hmono _ sdiff_subset) (hmono _ (filter_subset _ _))))
        · exact mem_edgesIn.2 ⟨hx1.2, hcF h0H, hcF hx1.1⟩
        · exact mem_edgesIn.2 ⟨hx2.2, hcF h0H, hcF hx2.1⟩
      have hdis : Disjoint (edgesIn G F') (edgesIn G Tu) := by
        refine disjoint_left.2 fun e he he' => ?_
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgesIn] at he he'
          exact (mem_sdiff.1 he.2.1).2 he'.2.1
      have h2 : s(q 0, x2) ∉ edgesIn G F' ∪ edgesIn G Tu := by
        rw [mem_union, not_or]
        exact hnew x2 hx2.1 hx2.2
      have h1 : s(q 0, x1) ∉ insert s(q 0, x2) (edgesIn G F' ∪ edgesIn G Tu) := by
        rw [mem_insert, mem_union, not_or, not_or]
        exact ⟨fun h => hx12 (Sym2.congr_right.1 h), hnew x1 hx1.1 hx1.2⟩
      have := card_le_card hsub
      rwa [card_insert_of_notMem h1, card_insert_of_notMem h2,
        card_union_of_disjoint hdis] at this
    have hcardF : F'.card + Tu.card = F.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have hTutree := (hr3 _ h0H).2
    rw [← hTu] at hTutree
    have hdrop : (edgesIn G F').card + 1 + F.card + 1 ≤
        (edgesIn G F).card + 1 + F'.card := by omega
    have hdrop' : ((edgesIn G F').card : ℝ) + 1 + F.card + 1 ≤
        (edgesIn G F).card + 1 + F'.card := by exact_mod_cast hdrop
    have hIH := ih F' hF'ss hF'conn
    have hFr : (F.card : ℝ) = F'.card + Tu.card := by exact_mod_cast hcardF.symm
    have hmul := mul_le_mul_of_nonneg_right
      (show ((edgesIn G F').card : ℝ) + 1 - F'.card + 1 ≤ (edgesIn G F).card + 1 - F.card by
        linarith) (le_max_right w 0)
    have hle' : (Tu.card : ℝ) ≤ max w 0 := hTuw.trans (le_max_left _ _)
    nlinarith
  have hrev : IndPath G k (fun i => p (k - 1 - i)) := hp.reverse
  have hrevH : ∀ i < k, p (k - 1 - i) ∈ H := fun i hi => hpH _ (by omega)
  rcases le_total (F.filter fun x => root x = p 0).card
      (F.filter fun x => root x = p (k - 1)).card with h | h
  · exact hstep p hp hpH h
  · refine hstep _ hrev hrevH ?_
    simpa using h

end Deletion

/-! ### The line graph of a tree given by its level sizes -/

section Construction

variable (W : ℕ → ℕ) (D : ℕ)

/-- Edges of the underlying tree: `⟨d, j⟩` joins node `j` of level `d + 1` to its parent,
node `j % W d` of level `d`. -/
abbrev Node : Type := Σ d : Fin D, Fin (W (d.val + 1))

/-- The line graph of the level tree. -/
def lineG : SimpleGraph (Node W D) :=
  SimpleGraph.fromRel fun x y =>
    (x.1.val = y.1.val ∧ x.2.val % W x.1.val = y.2.val % W x.1.val) ∨
      (y.1.val = x.1.val + 1 ∧ y.2.val % W y.1.val = x.2.val)

variable {W D}

lemma lineG_adj {x y : Node W D} : (lineG W D).Adj x y ↔ x ≠ y ∧
    ((x.1.val = y.1.val ∧ x.2.val % W x.1.val = y.2.val % W x.1.val) ∨
      (y.1.val = x.1.val + 1 ∧ y.2.val % W y.1.val = x.2.val) ∨
      (x.1.val = y.1.val + 1 ∧ x.2.val % W x.1.val = y.2.val)) := by
  rw [lineG, fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ((h | h) | (⟨h1, h2⟩ | h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inl ⟨h1.symm, ?_⟩
      rw [show W x.1.val = W y.1.val by rw [h1]]
      exact h2.symm
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

lemma node_ext {x y : Node W D} (h1 : x.1.val = y.1.val) (h2 : x.2.val = y.2.val) : x = y := by
  obtain ⟨d, j⟩ := x
  obtain ⟨e, i⟩ := y
  obtain rfl : d = e := Fin.ext h1
  obtain rfl : j = i := Fin.ext h2
  rfl

variable (hW0 : W 0 = 1) (hW : ∀ d, 1 ≤ d → d ≤ D → 1 ≤ W d)

include hW in
lemma lineG_parent {x : Node W D} (hx : 1 ≤ x.1.val) :
    ∃ y : Node W D, y.1.val + 1 = x.1.val ∧ y.2.val = x.2.val % W x.1.val ∧
      (lineG W D).Adj y x := by
  have hD := x.1.isLt
  have hpos : 0 < W x.1.val := hW _ hx (by omega)
  have h1 : x.1.val - 1 + 1 = x.1.val := by omega
  refine ⟨⟨⟨x.1.val - 1, by omega⟩, ⟨x.2.val % W x.1.val, by
    change _ < W (x.1.val - 1 + 1)
    rw [h1]
    exact Nat.mod_lt _ hpos⟩⟩, h1, rfl, ?_⟩
  refine lineG_adj.2 ⟨fun h => ?_, Or.inr (Or.inl ⟨h1.symm, rfl⟩)⟩
  have : x.1.val - 1 = x.1.val := congrArg (fun z : Node W D => z.1.val) h
  omega

include hW0 hW in
lemma lineG_connected (hD : 1 ≤ D) : (lineG W D).Connected := by
  have h1 : 0 < W (0 + 1) := hW 1 le_rfl hD
  set z : Node W D := ⟨⟨0, hD⟩, ⟨0, h1⟩⟩
  have key : ∀ m, ∀ x : Node W D, x.1.val = m → (lineG W D).Reachable x z := by
    intro m
    induction m with
    | zero =>
      intro x hx
      by_cases h : x = z
      · rw [h]
      refine Adj.reachable (lineG_adj.2 ⟨h, Or.inl ⟨hx, ?_⟩⟩)
      rw [show W x.1.val = 1 by rw [hx, hW0]]
      simp [Nat.mod_one]
    | succ m ih =>
      intro x hx
      obtain ⟨y, hy, _, hadj⟩ := lineG_parent hW (x := x) (by omega)
      exact hadj.symm.reachable.trans (ih y (by omega))
  have : Nonempty (Node W D) := ⟨z⟩
  exact ⟨fun x y => (key _ x rfl).trans (key _ y rfl).symm⟩

/-- `y` lies in `S` together with a chain of its ancestors, ending at level `d0` with a child of
node `m`. -/
inductive Chain (W : ℕ → ℕ) (D : ℕ) (S : Finset (Node W D)) (d0 m : ℕ) : Node W D → Prop
  | top {y : Node W D} : y ∈ S → y.1.val = d0 → y.2.val % W d0 = m → Chain W D S d0 m y
  | step {y : Node W D} : y ∈ S → ∀ z : Node W D, Chain W D S d0 m z → y.1.val = z.1.val + 1 →
      y.2.val % W y.1.val = z.2.val → Chain W D S d0 m y

lemma Chain.mem {S : Finset (Node W D)} {d0 m : ℕ} {y : Node W D} (h : Chain W D S d0 m y) :
    y ∈ S := by
  cases h <;> assumption

/-- A set inducing a tree in the line graph has at most two vertices per level. -/
lemma lineG_tree_card (S : Finset (Node W D)) (hS : ((lineG W D).induce (S : Set (Node W D))).IsTree) :
    S.card ≤ 2 * D := by
  have tri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (lineG W D).Adj a b → (lineG W D).Adj a c →
      (lineG W D).Adj b c → False := by
    intro a ha b hb c hc hab hac hbc
    exact hS.isAcyclic.cliqueFree le_rfl _ (is3Clique_triple_iff.2
      (show ((lineG W D).induce (S : Set (Node W D))).Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧
        ((lineG W D).induce (S : Set (Node W D))).Adj ⟨a, ha⟩ ⟨c, hc⟩ ∧
        ((lineG W D).induce (S : Set (Node W D))).Adj ⟨b, hb⟩ ⟨c, hc⟩ from ⟨hab, hac, hbc⟩))
  have hne : S.Nonempty := by
    obtain ⟨⟨a, ha⟩⟩ := hS.connected.nonempty
    exact ⟨a, ha⟩
  obtain ⟨x0, hx0, hmin⟩ := exists_min_image S (fun x => x.1.val) hne
  set d0 := x0.1.val with hd0
  set m := x0.2.val % W d0 with hm
  have hsib : ∀ a b : Node W D, a.1.val = b.1.val →
      a.2.val % W a.1.val = b.2.val % W a.1.val → a ≠ b → (lineG W D).Adj a b :=
    fun a b h1 h2 h => lineG_adj.2 ⟨h, Or.inl ⟨h1, h2⟩⟩
  have hchild : ∀ a b : Node W D, b.1.val = a.1.val + 1 → b.2.val % W b.1.val = a.2.val →
      (lineG W D).Adj a b := by
    intro a b h1 h2
    refine lineG_adj.2 ⟨fun h => ?_, Or.inr (Or.inl ⟨h1, h2⟩)⟩
    rw [h] at h1
    omega
  -- every vertex of `S` has a chain of parents in `S` ending at a sibling of `x0`
  have hgood : ∀ y ∈ S, Chain W D S d0 m y := by
    have key : ∀ a b : S, ((lineG W D).induce (S : Set (Node W D))).Reachable a b →
        Chain W D S d0 m a.1 → Chain W D S d0 m b.1 := by
      intro a b hab
      rw [reachable_iff_reflTransGen] at hab
      induction hab with
      | refl => exact id
      | @tail b c _ hbc ih =>
        intro ha
        have hb := ih ha
        have hbc' : (lineG W D).Adj b.1 c.1 := hbc
        have hc0 : d0 ≤ c.1.1.val := hmin c.1 c.2
        rcases (lineG_adj.1 hbc').2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · cases hb with
          | top _ h3 h4 =>
            refine Chain.top c.2 (by omega) ?_
            rw [show W b.1.1.val = W d0 by rw [h3]] at h2
            rw [← h2]
            exact h4
          | step h3 z hz hz1 hz2 =>
            refine Chain.step c.2 z hz (by omega) ?_
            rw [show W c.1.1.val = W b.1.1.val by rw [h1], ← h2, hz2]
        · exact Chain.step c.2 b.1 hb h1 h2
        · cases hb with
          | top _ h3 _ => omega
          | step _ z hz hz1 hz2 =>
            have : z = c.1 := node_ext (by omega) (by rw [← hz2, h2])
            exact this ▸ hz
    intro y hy
    exact key ⟨x0, hx0⟩ ⟨y, hy⟩ (hS.connected.preconnected _ _) (Chain.top hx0 rfl rfl)
  have hlevel : ∀ k, (S.filter fun y => y.1.val = k).card ≤ 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    by_contra hk
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hk)
    rw [mem_filter] at ha hb hc
    have hge : d0 ≤ k := ha.2 ▸ hmin a ha.1
    rcases hge.eq_or_lt with heq | hlt
    · have htop : ∀ y ∈ S, y.1.val = k → y.2.val % W d0 = m := by
        intro y hy hyk
        cases hgood y hy with
        | top _ _ h => exact h
        | step _ z hz hz1 _ =>
          have := hmin z (Chain.mem hz)
          omega
      have adj : ∀ y ∈ S, ∀ z ∈ S, y.1.val = k → z.1.val = k → y ≠ z → (lineG W D).Adj y z := by
        intro y hy z hz hyk hzk h
        refine hsib y z (by omega) ?_ h
        rw [show W y.1.val = W d0 by rw [show y.1.val = d0 by omega], htop y hy hyk, htop z hz hzk]
      exact tri a ha.1 b hb.1 c hc.1 (adj a ha.1 b hb.1 ha.2 hb.2 hab)
        (adj a ha.1 c hc.1 ha.2 hc.2 hac) (adj b hb.1 c hc.1 hb.2 hc.2 hbc)
    · have hpar : ∀ y ∈ S.filter (fun y => y.1.val = k), ∃ z ∈ S, z.1.val + 1 = y.1.val ∧
          y.2.val % W y.1.val = z.2.val := by
        intro y hy
        rw [mem_filter] at hy
        cases hgood y hy.1 with
        | top _ h _ => omega
        | step _ z hz hz1 hz2 => exact ⟨z, Chain.mem hz, hz1.symm, hz2⟩
      have hpar' : ∀ y : Node W D, ∃ z, y ∈ S.filter (fun y => y.1.val = k) →
          z ∈ S ∧ z.1.val + 1 = y.1.val ∧ y.2.val % W y.1.val = z.2.val := by
        intro y
        by_cases hy : y ∈ S.filter (fun y => y.1.val = k)
        · obtain ⟨z, hz⟩ := hpar y hy
          exact ⟨z, fun _ => hz⟩
        · exact ⟨y, fun h => absurd h hy⟩
      choose f hf using hpar'
      have hcard : (S.filter fun y => y.1.val = k).card ≤
          (S.filter fun y => y.1.val = k - 1).card := by
        refine card_le_card_of_injOn f (fun y hy => ?_) (fun y hy y' hy' he => ?_)
        · have h := hf y hy
          have hyk := (mem_filter.1 hy).2
          exact mem_filter.2 ⟨h.1, by omega⟩
        · by_contra hne'
          have h := hf y hy
          have h' := hf y' hy'
          have hyk := (mem_filter.1 hy).2
          have hyk' := (mem_filter.1 hy').2
          rw [← he] at h'
          refine tri (f y) h.1 y (mem_filter.1 hy).1 y' (mem_filter.1 hy').1
            (hchild _ _ h.2.1.symm h.2.2) (hchild _ _ h'.2.1.symm h'.2.2)
            (hsib _ _ (by omega) ?_ hne')
          rw [h.2.2, show y.1.val = y'.1.val by omega, h'.2.2]
      exact hk (hcard.trans (ih (k - 1) (by omega)))
  have hsum : S.card = ∑ k ∈ range D, (S.filter fun y => y.1.val = k).card :=
    card_eq_sum_card_fiberwise (f := fun y : Node W D => y.1.val)
      (fun y _ => mem_range.2 y.1.isLt)
  rw [hsum]
  exact (sum_le_card_nsmul _ _ 2 fun k _ => hlevel k).trans_eq (by simp [mul_comm])

/-! ### Counting the edges of the line graph -/

/-- The number of edges is the number of pairs "vertex, earlier neighbour". -/
lemma card_edges_eq_sum_lower {X : Type*} [Fintype X] (H : SimpleGraph X) (rk : X → ℕ)
    (hrk : Function.Injective rk) :
    H.edgeFinset.card = ∑ y, (univ.filter fun x => H.Adj y x ∧ rk x < rk y).card := by
  have h2 := H.sum_degrees_eq_twice_card_edges
  have hsplit : ∀ y, H.degree y = (univ.filter fun x => H.Adj y x ∧ rk x < rk y).card +
      (univ.filter fun x => H.Adj y x ∧ rk y < rk x).card := by
    intro y
    rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint]
    · congr 1
      ext x
      rw [mem_neighborFinset, mem_union, mem_filter, mem_filter]
      constructor
      · intro h
        rcases lt_or_gt_of_ne (hrk.ne h.ne') with h' | h'
        · exact Or.inl ⟨mem_univ _, h, h'⟩
        · exact Or.inr ⟨mem_univ _, h, h'⟩
      · rintro (h | h) <;> exact h.2.1
    · refine disjoint_filter.2 fun x _ h h' => ?_
      omega
  have hswap : ∑ y, (univ.filter fun x => H.Adj y x ∧ rk y < rk x).card =
      ∑ y, (univ.filter fun x => H.Adj y x ∧ rk x < rk y).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [H.adj_comm]
  rw [sum_congr rfl fun y _ => hsplit y, sum_add_distrib, hswap] at h2
  omega

/-- The number of earlier siblings, summed over `b` children spread evenly over `a` parents. -/
def sib (a b : ℕ) : ℕ := ∑ j ∈ range b, j / a

lemma card_earlier (a j : ℕ) (ha : 0 < a) :
    ((range j).filter fun i => i % a = j % a).card = j / a := by
  have h := Nat.count_modEq_card j ha j
  rw [Nat.count_eq_card_filter_range] at h
  simp only [Nat.ModEq] at h
  simp only [lt_irrefl, ite_false, add_zero] at h
  rw [← h]
  congr 1

include hW0 hW in
lemma card_edges_lineG (hD : 1 ≤ D) :
    (lineG W D).edgeFinset.card + W 1 =
      (∑ d ∈ range D, sib (W d) (W (d + 1))) + Fintype.card (Node W D) := by
  set e := finSigmaFinEquiv (m := D) (n := fun d : Fin D => W (d.val + 1)) with he
  -- order the vertices level by level
  set B : ℕ := (∑ d : Fin D, W (d.val + 1)) + 1 with hB
  set rk : Node W D → ℕ := fun x => x.1.val * B + x.2.val with hrk
  have hlt : ∀ x : Node W D, x.2.val < B := by
    intro x
    have := single_le_sum (f := fun d : Fin D => W (d.val + 1)) (fun _ _ => Nat.zero_le _)
      (mem_univ x.1)
    have := x.2.isLt
    omega
  have hmono : ∀ x y : Node W D, x.1.val < y.1.val → rk x < rk y := by
    intro x y h
    have h1 := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
    have h2 := hlt x
    rw [Nat.succ_mul] at h1
    simp only [hrk]
    omega
  have hinj : Function.Injective rk := by
    intro x y h
    rcases lt_trichotomy x.1.val y.1.val with h' | h' | h'
    · exact absurd h (hmono x y h').ne
    · refine node_ext h' ?_
      simp only [hrk, h'] at h
      omega
    · exact absurd h (hmono y x h').ne'
  have hlow : ∀ y : Node W D, (univ.filter fun x => (lineG W D).Adj y x ∧ rk x < rk y).card =
      y.2.val / W y.1.val + if y.1.val = 0 then 0 else 1 := by
    intro y
    have hpos : 0 < W y.1.val := by
      rcases Nat.eq_zero_or_pos y.1.val with h | h
      · rw [h, hW0]
        exact one_pos
      · exact hW _ h y.1.isLt.le
    have hsplit : (univ.filter fun x => (lineG W D).Adj y x ∧ rk x < rk y) =
        (univ.filter fun x : Node W D => x.1.val = y.1.val ∧
          x.2.val % W y.1.val = y.2.val % W y.1.val ∧ x.2.val < y.2.val) ∪
        (univ.filter fun x : Node W D =>
          x.1.val + 1 = y.1.val ∧ y.2.val % W y.1.val = x.2.val) := by
      ext x
      rw [mem_union, mem_filter, mem_filter, mem_filter]
      simp only [mem_univ, true_and]
      constructor
      · rintro ⟨h, hr⟩
        rcases (lineG_adj.1 h).2 with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
        · refine Or.inl ⟨h1.symm, h2.symm, ?_⟩
          simp only [hrk, h1] at hr
          omega
        · have := hmono y x (by omega)
          omega
        · exact Or.inr ⟨h1.symm, h2⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
        · refine ⟨lineG_adj.2 ⟨fun h => ?_, Or.inl ⟨h1.symm, h2.symm⟩⟩, ?_⟩
          · rw [h] at h3
            omega
          · simp only [hrk, h1]
            omega
        · refine ⟨lineG_adj.2 ⟨fun h => ?_, Or.inr (Or.inr ⟨h1.symm, h2⟩)⟩, hmono x y (by omega)⟩
          rw [h] at h1
          omega
    have hdis : Disjoint (univ.filter fun x : Node W D => x.1.val = y.1.val ∧
          x.2.val % W y.1.val = y.2.val % W y.1.val ∧ x.2.val < y.2.val)
        (univ.filter fun x : Node W D =>
          x.1.val + 1 = y.1.val ∧ y.2.val % W y.1.val = x.2.val) := by
      refine disjoint_filter.2 fun x _ h h' => ?_
      omega
    have hsibs : (univ.filter fun x : Node W D => x.1.val = y.1.val ∧
          x.2.val % W y.1.val = y.2.val % W y.1.val ∧ x.2.val < y.2.val).card =
        y.2.val / W y.1.val := by
      rw [← card_earlier _ _ hpos]
      have hy := y.2.isLt
      refine card_bij (fun x _ => x.2.val) (fun x hx => ?_) (fun a ha b hb h => ?_)
        (fun i hi => ?_)
      · rw [mem_filter] at hx ⊢
        exact ⟨mem_range.2 hx.2.2.2, hx.2.2.1⟩
      · rw [mem_filter] at ha hb
        exact node_ext (ha.2.1.trans hb.2.1.symm) h
      · rw [mem_filter, mem_range] at hi
        exact ⟨⟨y.1, ⟨i, hi.1.trans hy⟩⟩, mem_filter.2 ⟨mem_univ _, rfl, hi.2, hi.1⟩, rfl⟩
    have hparent : (univ.filter fun x : Node W D =>
        x.1.val + 1 = y.1.val ∧ y.2.val % W y.1.val = x.2.val).card =
        if y.1.val = 0 then 0 else 1 := by
      split_ifs with h0
      · rw [card_eq_zero]
        refine filter_eq_empty_iff.2 fun x _ h => ?_
        omega
      · obtain ⟨p, hp1, hp2, _⟩ := lineG_parent hW (x := y) (by omega)
        refine card_eq_one.2 ⟨p, ?_⟩
        ext x
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact node_ext (by omega) (by rw [hp2, h2])
        · rintro rfl
          exact ⟨mem_univ _, hp1, hp2.symm⟩
    rw [hsplit, card_union_of_disjoint hdis, hsibs, hparent]
  rw [card_edges_eq_sum_lower _ rk hinj, sum_congr rfl fun y _ => hlow y, sum_add_distrib]
  have h1 : ∑ y : Node W D, y.2.val / W y.1.val = ∑ d ∈ range D, sib (W d) (W (d + 1)) := by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun d => sib (W d) (W (d + 1)))]
    exact sum_congr rfl fun d _ => Fin.sum_univ_eq_sum_range (fun j => j / W d.val) _
  have h2 : (∑ y : Node W D, if y.1.val = 0 then 0 else 1) + W 1 = Fintype.card (Node W D) := by
    rw [Fintype.sum_sigma, Fintype.card_sigma]
    obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [add_comm]
  omega

end Construction

/-! ### The level sizes -/

section Sizes

lemma two_mul_sib_mul (a c : ℕ) (ha : 0 < a) : 2 * sib a (c * a) = a * c * (c - 1) := by
  induction c with
  | zero => simp [sib]
  | succ c ih =>
    have hstep : sib a ((c + 1) * a) = sib a (c * a) + a * c := by
      rw [sib, sib, show (c + 1) * a = c * a + a by ring, sum_range_add]
      congr 1
      rw [sum_congr rfl (g := fun _ => c), sum_const, card_range, smul_eq_mul]
      intro j hj
      rw [mem_range] at hj
      rw [add_comm, Nat.add_mul_div_right _ _ ha, Nat.div_eq_of_lt hj, zero_add]
    rw [hstep, mul_add, ih, Nat.add_sub_cancel]
    rcases c with _ | c
    · simp
    · rw [Nat.add_sub_cancel]
      ring

lemma sib_eq_zero {a b : ℕ} (h : b ≤ a) : sib a b = 0 :=
  sum_eq_zero fun _ hj => Nat.div_eq_of_lt (lt_of_lt_of_le (mem_range.1 hj) h)

lemma sib_eq_sub {a b : ℕ} (h1 : a ≤ b) (h2 : b ≤ 2 * a) : sib a b = b - a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1
  have h0 : ∑ j ∈ range a, j / a = 0 := sib_eq_zero le_rfl
  rw [sib, sum_range_add, h0, zero_add, Nat.add_sub_cancel_left,
    sum_congr rfl (g := fun _ => 1), sum_const, card_range, smul_eq_mul, mul_one]
  intro j hj
  rw [mem_range] at hj
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

lemma sum_two_pow_sub {M : ℕ} : ∀ {h : ℕ}, h ≤ M + 1 →
    (∑ i ∈ range h, 2 ^ (M - i)) + 2 ^ (M + 1 - h) = 2 ^ (M + 1)
  | 0, _ => by simp
  | h + 1, hh => by
    rw [sum_range_succ, ← sum_two_pow_sub (M := M) (h := h) (by omega), add_assoc,
      show M + 1 - h = M - h + 1 by omega, show M + 1 - (h + 1) = M - h by omega, pow_succ]
    ring

/-- The number of nodes at depth `d` of the doubly exponential part of the tree. -/
def top (M h d : ℕ) : ℕ := 2 ^ (M - (2 ^ (h - d) + (h - d) - 1))

lemma top_pos (M h d : ℕ) : 0 < top M h d := pow_pos two_pos _

lemma sum_top {M h : ℕ} (hh : h ≤ M) : ∑ d ∈ range h, top M h (d + 1) ≤ 2 * 2 ^ M := by
  rw [← sum_range_reflect]
  have h1 := sum_two_pow_sub (M := M) (h := h) (by omega)
  rw [pow_succ'] at h1
  refine le_trans (sum_le_sum fun i hi => ?_) (Nat.le.intro h1)
  rw [mem_range] at hi
  rw [top, show h - (h - 1 - i + 1) = i by omega]
  have := Nat.one_le_two_pow (n := i)
  exact Nat.pow_le_pow_right two_pos (by omega)

lemma sum_sib_top {M h : ℕ} (hh : h ≤ M) :
    ∑ d ∈ range h, sib (top M h d) (top M h (d + 1)) ≤ 4 * 2 ^ M := by
  rw [← sum_range_reflect]
  have h1 := sum_two_pow_sub (M := M + 1) (h := h) (by omega)
  rw [show (2 : ℕ) ^ (M + 1 + 1) = 4 * 2 ^ M by rw [pow_succ, pow_succ]; ring] at h1
  refine le_trans (sum_le_sum fun i hi => ?_) (Nat.le.intro h1)
  rw [mem_range] at hi
  rw [top, top, show h - (h - 1 - i + 1) = i by omega, show h - (h - 1 - i) = i + 1 by omega]
  set E := M - (2 ^ i + i - 1) with hE
  set E' := M - (2 ^ (i + 1) + (i + 1) - 1) with hE'
  have h2i : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
  have hpos := Nat.one_le_two_pow (n := i)
  have hle : E' ≤ E := by omega
  have hdiff : E - E' ≤ 2 ^ i + 1 := by omega
  have hchild : 2 ^ E = 2 ^ (E - E') * 2 ^ E' := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hsib := two_mul_sib_mul (2 ^ E') (2 ^ (E - E')) (pow_pos two_pos _)
  rw [← hchild] at hsib
  rcases Nat.eq_zero_or_pos E with h0 | h0
  · rw [show E - E' = 0 by omega] at hsib
    simp only [pow_zero, Nat.sub_self, mul_zero] at hsib
    have := Nat.one_le_two_pow (n := M + 1 - i)
    omega
  have h3 : 2 * sib (2 ^ E') (2 ^ E) ≤ 2 ^ (E + (E - E')) := by
    rw [hsib, pow_add, hchild, mul_comm (2 ^ (E - E'))]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h4 : 2 ^ (E + (E - E')) ≤ 2 * 2 ^ (M + 1 - i) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right two_pos (by omega)
  omega

/-- Level sizes with a prescribed number of non-root nodes and excess. -/
lemma exists_levels {M ρ n : ℕ} (hM : 1 ≤ M) (hρ : 4 * 2 ^ M ≤ ρ) (hn : 10 * ρ ≤ n) :
    ∃ (W : ℕ → ℕ) (D h k Q m' : ℕ), W 0 = 1 ∧ (∀ d, 1 ≤ d → d ≤ D → 1 ≤ W d) ∧ 1 ≤ D ∧
      ∑ d ∈ range D, W (d + 1) = n ∧
      ∑ d ∈ range D, sib (W d) (W (d + 1)) + 1 = ρ + W 1 ∧
      D ≤ h + k + Q + 1 ∧ h ≤ M ∧ (2 ≤ h → 2 ^ (h - 1) ≤ M) ∧
      (1 ≤ k → 2 ^ (k - 1) * 2 ^ M < m') ∧
      ρ ≤ m' + 3 * 2 ^ M ∧ m' ≤ ρ + 2 ^ M ∧ Q * m' ≤ n := by
  set m := 2 ^ M with hm
  have hex : ∃ h, M ≤ 2 ^ h + h - 1 := ⟨M, by
    have := Nat.one_le_two_pow (n := M)
    omega⟩
  set h := Nat.find hex with hh
  have hspec : M ≤ 2 ^ h + h - 1 := Nat.find_spec hex
  have hhM : h ≤ M := Nat.find_min' hex (by
    have := Nat.one_le_two_pow (n := M)
    omega)
  have h1h : 1 ≤ h := by
    by_contra h0
    rw [show h = 0 by omega] at hspec
    simp at hspec
    omega
  have h2h : 2 ≤ h → 2 ^ (h - 1) ≤ M := by
    intro h2
    have := Nat.find_min hex (show h - 1 < Nat.find hex by omega)
    omega
  have htop0 : top M h 0 = 1 := by
    rw [top, Nat.sub_zero, Nat.sub_eq_zero_of_le hspec, pow_zero]
  have htoph : top M h h = m := by
    rw [top, Nat.sub_self]
    simp [hm]
  set p := ∑ d ∈ range h, sib (top M h d) (top M h (d + 1)) + 1 - top M h 1 with hp
  have hp1 : top M h 1 ≤ ∑ d ∈ range h, sib (top M h d) (top M h (d + 1)) + 1 := by
    have h1 : top M h 1 ≤ sib 1 (top M h 1) + 1 := by
      have h2 := top_pos M h 1
      have h3 := single_le_sum (f := fun j => j / 1) (s := range (top M h 1))
        (fun _ _ => Nat.zero_le _) (mem_range.2 (show top M h 1 - 1 < top M h 1 by omega))
      simp only [Nat.div_one] at h3
      simp only [sib, Nat.div_one]
      omega
    have h4 := single_le_sum (f := fun d => sib (top M h d) (top M h (d + 1))) (s := range h)
      (fun _ _ => Nat.zero_le _) (mem_range.2 (show 0 < h by omega))
    simp only [htop0, zero_add] at h4
    omega
  have hp4 : p ≤ 4 * m := by
    have h1 := sum_sib_top (M := M) (h := h) hhM
    have h2 := top_pos M h 1
    omega
  set m' := m + (ρ - p) with hm'
  have hm'ρ : ρ ≤ m' + 3 * m := by omega
  have hm'le : m' ≤ ρ + m := by omega
  have hmm' : m ≤ m' := by omega
  have hm0 : 0 < m := pow_pos two_pos _
  have hex2 : ∃ k, m' ≤ 2 ^ k * m := ⟨m', le_trans (Nat.lt_two_pow_self (n := m')).le
    (Nat.le_mul_of_pos_right _ hm0)⟩
  set k := Nat.find hex2 with hk
  have hkspec : m' ≤ 2 ^ k * m := Nat.find_spec hex2
  have hkmin : 1 ≤ k → 2 ^ (k - 1) * m < m' := by
    intro h1
    exact not_le.1 (Nat.find_min hex2 (show k - 1 < Nat.find hex2 by omega))
  set V : ℕ → ℕ := fun d => if d ≤ h then top M h d else min (2 ^ (d - h) * m) m' with hV
  have hVlow : ∀ d ≤ h, V d = top M h d := fun d hd => ite_eq_left hd
  have hVmid : ∀ d, h ≤ d → V d = min (2 ^ (d - h) * m) m' := by
    intro d hd
    rcases hd.eq_or_lt with rfl | hlt
    · rw [hVlow _ le_rfl, htoph, Nat.sub_self, pow_zero, one_mul, min_eq_left hmm']
    · exact ite_eq_right (by omega)
  have hVhigh : ∀ d, h + k ≤ d → V d = m' := by
    intro d hd
    rw [hVmid d (by omega), min_eq_right]
    exact hkspec.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega)))
  have hVpos : ∀ d, 0 < V d := by
    intro d
    simp only [hV]
    split
    · exact top_pos _ _ _
    · exact lt_min (Nat.mul_pos (pow_pos two_pos _) hm0) (by omega)
  set N1 := ∑ d ∈ range (h + k), V (d + 1) with hN1
  have hN1n : N1 ≤ n := by
    have h1 : ∑ d ∈ range h, V (d + 1) ≤ 2 * m := by
      rw [sum_congr rfl fun d hd => hVlow (d + 1) (by rw [mem_range] at hd; omega)]
      exact sum_top hhM
    have h2 : ∑ i ∈ range k, V (h + i + 1) ≤ 4 * m' := by
      have h3 : ∀ j, ∑ i ∈ range j, V (h + i + 1) + 2 * m ≤ 2 ^ (j + 1) * m := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have h4 : V (h + j + 1) ≤ 2 ^ (j + 1) * m := by
            rw [hVmid _ (by omega), show h + j + 1 - h = j + 1 by omega]
            exact min_le_left _ _
          rw [sum_range_succ, pow_succ' 2 (j + 1), mul_assoc]
          omega
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · simp [h0]
      · have h4 := h3 k
        have h5 := hkmin h0
        rw [show k + 1 = k - 1 + 2 by omega, pow_add, mul_assoc,
          mul_comm (2 ^ 2) m, ← mul_assoc] at h4
        omega
    rw [hN1, sum_range_add]
    omega
  set Q := (n - N1) / m' with hQ
  set R := (n - N1) % m' with hR
  have hm'0 : 0 < m' := by omega
  have hRlt : R < m' := Nat.mod_lt _ hm'0
  have hQR : Q * m' + R = n - N1 := by
    rw [hQ, hR, mul_comm]
    exact Nat.div_add_mod _ _
  clear_value Q R
  set W : ℕ → ℕ := fun d => if d ≤ h + k + Q then V d else R with hW
  have hWlow : ∀ d ≤ h + k + Q, W d = V d := fun d hd => ite_eq_left hd
  set D := h + k + Q + (if R = 0 then 0 else 1) with hD
  have hDge : h + k + Q ≤ D := by omega
  have hDle : D ≤ h + k + Q + 1 := by
    rw [hD]
    split <;> omega
  -- splitting a sum over all levels
  have hsplit : ∀ F : ℕ → ℕ, ∑ d ∈ range D, F d =
      ∑ d ∈ range h, F d + ∑ i ∈ range k, F (h + i) + ∑ i ∈ range Q, F (h + k + i) +
        if R = 0 then 0 else F (h + k + Q) := by
    intro F
    rw [hD]
    split_ifs
    · rw [add_zero, add_zero, sum_range_add, sum_range_add]
    · rw [sum_range_succ, sum_range_add, sum_range_add]
  have hsum : ∑ d ∈ range D, W (d + 1) = n := by
    rw [hsplit, ← sum_range_add (fun d => W (d + 1))]
    have h1 : ∑ d ∈ range (h + k), W (d + 1) = N1 :=
      sum_congr rfl fun d hd => hWlow (d + 1) (by rw [mem_range] at hd; omega)
    have h2 : ∑ i ∈ range Q, W (h + k + i + 1) = Q * m' := by
      rw [sum_congr rfl (g := fun _ => m'), sum_const, card_range, smul_eq_mul]
      intro i hi
      rw [mem_range] at hi
      rw [hWlow _ (by omega), hVhigh _ (by omega)]
    have h3 : (if R = 0 then 0 else W (h + k + Q + 1)) = R := by
      split_ifs with h0
      · exact h0.symm
      · exact ite_eq_right (by omega)
    rw [h1, h2, h3]
    omega
  have hW1 : W 1 = top M h 1 := by
    rw [hWlow 1 (by omega), hVlow 1 h1h]
  have hexc : ∑ d ∈ range D, sib (W d) (W (d + 1)) + 1 = ρ + W 1 := by
    have h1 : ∑ d ∈ range h, sib (W d) (W (d + 1)) =
        ∑ d ∈ range h, sib (top M h d) (top M h (d + 1)) := by
      refine sum_congr rfl fun d hd => ?_
      rw [mem_range] at hd
      rw [hWlow d (by omega), hWlow (d + 1) (by omega), hVlow d hd.le, hVlow (d + 1) hd]
    have h2 : ∑ i ∈ range k, sib (W (h + i)) (W (h + i + 1)) = m' - m := by
      have h3 : ∀ j ≤ k, ∑ i ∈ range j, sib (W (h + i)) (W (h + i + 1)) + m = V (h + j) := by
        intro j
        induction j with
        | zero =>
          intro _
          rw [sum_range_zero, zero_add, add_zero, hVlow h le_rfl, htoph]
        | succ j ih =>
          intro hj
          have ih' := ih (by omega)
          have e1 : V (h + j) = min (2 ^ j * m) m' := by
            rw [hVmid _ (by omega), Nat.add_sub_cancel_left]
          have e2 : V (h + (j + 1)) = min (2 * (2 ^ j * m)) m' := by
            rw [hVmid _ (by omega), Nat.add_sub_cancel_left, pow_succ', mul_assoc]
          have hle : V (h + j) ≤ V (h + (j + 1)) := by omega
          have hle2 : V (h + (j + 1)) ≤ 2 * V (h + j) := by omega
          rw [sum_range_succ, hWlow (h + j) (by omega), hWlow (h + j + 1) (by omega),
            add_assoc h j 1, sib_eq_sub hle hle2]
          omega
      have h4 := h3 k le_rfl
      rw [hVhigh _ le_rfl] at h4
      omega
    have h3 : ∑ i ∈ range Q, sib (W (h + k + i)) (W (h + k + i + 1)) = 0 := by
      refine sum_eq_zero fun i hi => sib_eq_zero ?_
      rw [mem_range] at hi
      rw [hWlow (h + k + i) (by omega), hWlow (h + k + i + 1) (by omega),
        hVhigh (h + k + i) (by omega), hVhigh (h + k + i + 1) (by omega)]
    have h4 : (if R = 0 then 0 else sib (W (h + k + Q)) (W (h + k + Q + 1))) = 0 := by
      split_ifs with h0
      · rfl
      refine sib_eq_zero ?_
      rw [hWlow (h + k + Q) le_rfl, hVhigh _ (by omega),
        show W (h + k + Q + 1) = R from ite_eq_right (by omega)]
      exact hRlt.le
    rw [hsplit, h1, h2, h3, h4, hW1]
    omega
  refine ⟨W, D, h, k, Q, m', ?_, ?_, by omega, hsum, hexc, hDle, hhM, h2h, hkmin, hm'ρ, hm'le,
    ?_⟩
  · rw [hWlow 0 (by omega), hVlow 0 (by omega), htop0]
  · intro d _ hdD
    by_cases hd : d ≤ h + k + Q
    · rw [hWlow d hd]
      exact hVpos d
    · have hR0 : R ≠ 0 := by
        intro h0
        rw [hD, ite_eq_left h0] at hdD
        omega
      rw [show W d = R from ite_eq_right hd]
      exact Nat.pos_of_ne_zero hR0
  · omega

end Sizes

/-! ### The asymptotic bounds -/

/-- `log₂ log₂ n`. -/
def logLogTwo (n : ℕ) : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))

/-- A connected graph on `n` labelled vertices with exactly `n - 1 + r` edges. -/
def IsExcessGraph {n : ℕ} (r : ℤ) (G : SimpleGraph (Fin n)) : Prop :=
  1 ≤ n ∧ 0 ≤ r ∧ r ≤ (Nat.choose (n - 1) 2 : ℤ) ∧
  G.Connected ∧ (G.edgeSet.ncard : ℤ) = (n : ℤ) - 1 + r

/-- `k` is the minimum, over the connected graphs with excess `r` on `n` vertices, of the
largest order of an induced tree. -/
def IsMinimaxOrder (n : ℕ) (r : ℤ) (k : ℕ) : Prop :=
  (∀ G : SimpleGraph (Fin n), IsExcessGraph r G →
    ∃ S : Set (Fin n), (G.induce S).IsTree ∧ k ≤ S.ncard) ∧
  (∃ G : SimpleGraph (Fin n), IsExcessGraph r G ∧
    ∀ S : Set (Fin n), (G.induce S).IsTree → S.ncard ≤ k)

lemma isTree_of_tr {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} (h : Tr G S) :
    (G.induce (S : Set V)).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨conn_induce h.1, ?_⟩
  have h1 : Nat.card (G.induce (S : Set V)).edgeSet = (edgesIn G S).card := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
    refine card_bij (fun z _ => Sym2.map Subtype.val z) (fun z hz => ?_)
      (fun a _ b _ hab => Sym2.map.injective Subtype.val_injective hab) (fun z hz => ?_)
    · induction z using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset] at hz
        rw [Sym2.map_mk, mem_edgesIn]
        exact ⟨hz, a.2, b.2⟩
    · induction z using Sym2.ind with
      | _ a b =>
        rw [mem_edgesIn] at hz
        refine ⟨s(⟨a, hz.2.1⟩, ⟨b, hz.2.2⟩), ?_, rfl⟩
        rw [mem_edgeFinset]
        exact hz.1
  have h2 : Nat.card (S : Set V) = S.card := by simp
  rw [h1, h2]
  exact h.2

lemma tendsto_logLogTwo : Filter.Tendsto logLogTwo Filter.atTop Filter.atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)

lemma logb_two_le {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ x := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
  have h := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hx
  rw [one_add_one_eq_two, mul_one] at h
  linarith

lemma eventually_pow_logLogTwo_le :
    ∀ᶠ n : ℕ in Filter.atTop, logLogTwo n ^ 3 ≤ n := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound
    (c := Real.log 2 ^ 3) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1,
    tendsto_logLogTwo.eventually_ge_atTop 1, Filter.eventually_ge_atTop 2] with n hn hL hn2
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlog : 1 ≤ Real.logb 2 n := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) two_pos hn2'
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hLlog : logLogTwo n ≤ Real.logb 2 n := logb_two_le hlog
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  simp only [id, Real.norm_eq_abs] at hn
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hn
  have h2 : Real.logb 2 n ^ 3 ≤ n := by
    rw [Real.logb, div_pow, div_le_iff₀ (by positivity), mul_comm]
    exact hn
  exact (pow_le_pow_left₀ (by linarith) hLlog 3).trans h2

/-- The lower bound: every admissible graph has a large induced tree. -/
theorem eventually_lower_bound (a b : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ρ : ℕ,
      a ≤ ρ * logLogTwo n / n → ρ * logLogTwo n / n ≤ b →
      ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeFinset.card + 1 = n + ρ →
      ∃ S : Finset (Fin n), (G.induce (S : Set (Fin n))).IsTree ∧
        2 * logLogTwo n + 2 * n / ρ
          - 11 * (1 + Real.logb 2 (Real.logb 2 (logLogTwo n))) ≤ S.card := by
  set κ : ℝ := 4 + 2 / a with hκ
  have hκ4 : 4 ≤ κ := by
    have : (0 : ℝ) ≤ 2 / a := by positivity
    linarith
  filter_upwards [tendsto_logLogTwo.eventually_ge_atTop
      (max (max (max 4 b) (5 * κ ^ 2)) (max (2 * κ / a) κ)),
    eventually_pow_logLogTwo_le, Filter.eventually_ge_atTop 2] with n hL hnL hn2
  intro ρ ha' hb' G hG hE
  set L := logLogTwo n with hLdef
  simp only [max_le_iff] at hL
  obtain ⟨⟨⟨hL4, hLb⟩, hL5⟩, hLa, hLκ⟩ := hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL0 : 0 < L := by linarith
  have haρ : a * n ≤ ρ * L := (le_div_iff₀ hn0).1 ha'
  have hbρ : ρ * L ≤ b * n := (div_le_iff₀ hn0).1 hb'
  have hρ0 : (0 : ℝ) < ρ := by
    refine lt_of_le_of_ne (by positivity) fun h => ?_
    rw [← h, zero_mul] at haρ
    exact absurd haρ (not_le.2 (by positivity))
  have hnρ : (n : ℝ) / ρ ≤ L / a := by
    rw [div_le_div_iff₀ hρ0 ha]
    linarith
  have hρn : ρ ≤ n := by
    have h1 : (ρ : ℝ) * L ≤ n * L := by
      refine hbρ.trans ?_
      rw [mul_comm (n : ℝ)]
      exact mul_le_mul_of_nonneg_right hLb hn0.le
    exact_mod_cast le_of_mul_le_mul_right h1 hL0
  have hlL : 1 ≤ Real.logb 2 L := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) two_pos (show (2 : ℝ) ≤ L by linarith)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hllL : 0 ≤ Real.logb 2 (Real.logb 2 L) := Real.logb_nonneg (by norm_num) hlL
  -- a largest induced tree
  have hne : ((univ : Finset (Fin n)).powerset.filter (Tr G)).Nonempty :=
    ⟨{⟨0, by omega⟩}, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), tr_singleton _⟩⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image _ card hne
  have hTr : Tr G T := (mem_filter.1 hT).2
  refine ⟨T, isTree_of_tr hTr, ?_⟩
  set t := T.card with ht
  have htr : ∀ S, Tr G S → S.card ≤ t := fun S hS =>
    hmax S (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hS⟩)
  by_cases htK : (t : ℝ) ≤ κ * L
  swap
  · have h1 : 2 * (n : ℝ) / ρ ≤ 2 * (L / a) := by
      rw [mul_div_assoc]
      linarith
    have h2 : κ * L = 4 * L + 2 * (L / a) := by
      rw [hκ]
      ring
    push Not at htK
    linarith
  have hE2 : G.edgeFinset.card ≤ 2 * n := by omega
  set D : ℝ := Real.logb 2 (Real.logb 2 (5 * κ ^ 2 * L ^ 5)) + 3 / 2 with hD
  set w : ℝ := (t : ℝ) / 2 - L + D with hw
  have hconn : Conn G univ := by
    refine ⟨⟨⟨0, by omega⟩, mem_univ _⟩, fun x _ y _ => ?_⟩
    have h := (reachable_iff_reflTransGen x y).1 (hG.preconnected x y)
    exact Relation.ReflTransGen.mono (fun _ _ h => ⟨h, mem_univ _, mem_univ _⟩) _ _ h
  have hmain := card_le_excess_mul (G := G) (t := t) hn2 htr (by simp) hE2
    (κ := κ) (L := L) (w := w) (D := D) (by linarith) hnL htK hD hw univ hconn
  have hEu : edgesIn G univ = G.edgeFinset := by
    simp [edgesIn]
  have hex : ((edgesIn G univ).card : ℝ) + 1 - (univ : Finset (Fin n)).card = ρ := by
    rw [hEu, card_univ, Fintype.card_fin]
    have : (G.edgeFinset.card : ℝ) + 1 = n + ρ := by exact_mod_cast hE
    linarith
  rw [hex, card_univ, Fintype.card_fin] at hmain
  have hDle : D ≤ Real.logb 2 (Real.logb 2 L) + 9 / 2 := by
    have h1 : Real.logb 2 (5 * κ ^ 2 * L ^ 5) ≤ 6 * Real.logb 2 L := by
      have h2 : 5 * κ ^ 2 * L ^ 5 ≤ L ^ 6 := by
        rw [pow_succ' L 5]
        exact mul_le_mul_of_nonneg_right hL5 (by positivity)
      have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
      rwa [Real.logb_pow] at h3
    have h4 : 1 ≤ Real.logb 2 (5 * κ ^ 2 * L ^ 5) := by
      have h5 : (2 : ℝ) ≤ 5 * κ ^ 2 * L ^ 5 := by
        have h6 : 1 ≤ L ^ 5 := one_le_pow₀ (by linarith)
        have h7 : (2 : ℝ) ≤ 5 * κ ^ 2 := by nlinarith
        nlinarith
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) two_pos h5
      rwa [Real.logb_self_eq_one (by norm_num)] at this
    have h8 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h1
    rw [Real.logb_mul (by norm_num : (6 : ℝ) ≠ 0)
      (by linarith : Real.logb 2 L ≠ 0)] at h8
    have h9 : Real.logb 2 6 ≤ 3 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
    rw [hD]
    linarith
  have hrem : (t : ℝ) * n / L ^ 3 ≤ κ * n / L ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right htK (show (0 : ℝ) ≤ n * L ^ 2 by positivity)
    nlinarith
  have hremn : (t : ℝ) * n / L ^ 3 < n := by
    refine hrem.trans_lt ?_
    rw [div_lt_iff₀ (by positivity), mul_comm (n : ℝ)]
    refine mul_lt_mul_of_pos_right ?_ hn0
    nlinarith
  have hw0 : 0 < w := by
    by_contra h
    rw [max_eq_right (not_lt.1 h), mul_zero, zero_add] at hmain
    linarith
  rw [max_eq_left hw0.le] at hmain
  have h1 : (n : ℝ) / ρ ≤ w + κ * n / L ^ 2 / ρ := by
    rw [div_le_iff₀ hρ0, add_mul, div_mul_cancel₀ _ hρ0.ne', mul_comm w]
    linarith
  have h2 : κ * n / L ^ 2 / ρ ≤ 1 / 2 := by
    have h3 : κ * n / L ^ 2 / ρ = κ / L ^ 2 * (n / ρ) := by ring
    rw [h3]
    refine (mul_le_mul_of_nonneg_left hnρ (by positivity)).trans ?_
    have h4 : κ / L ^ 2 * (L / a) = κ / a / L := by
      field_simp
    rw [h4, div_le_iff₀ hL0]
    have h5 : 2 * κ / a = 2 * (κ / a) := by ring
    linarith
  rw [mul_div_assoc]
  rw [hw] at h1
  linarith

/-- The upper bound: some admissible graph has only small induced trees. -/
theorem eventually_upper_bound (a b : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ρ : ℕ,
      a ≤ ρ * logLogTwo n / n → ρ * logLogTwo n / n ≤ b →
      ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard + 1 = n + ρ ∧
        ∀ S : Set (Fin n), (G.induce S).IsTree →
          (S.ncard : ℝ) ≤ 2 * logLogTwo n + 2 * n / ρ + 2 * Real.logb 2 (logLogTwo n)
            + (10 + 12 / a) := by
  filter_upwards [tendsto_logLogTwo.eventually_ge_atTop (max (max 8 (10 * b)) (2 / a)),
    eventually_pow_logLogTwo_le, Filter.eventually_ge_atTop 2] with n hL hnL hn2
  intro ρ ha' hb'
  set L := logLogTwo n with hLdef
  simp only [max_le_iff] at hL
  obtain ⟨⟨hL8, hLb⟩, hLa⟩ := hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL0 : 0 < L := by linarith
  have haρ : a * n ≤ ρ * L := (le_div_iff₀ hn0).1 ha'
  have hbρ : ρ * L ≤ b * n := (div_le_iff₀ hn0).1 hb'
  have hρ0 : (0 : ℝ) < ρ := by
    refine lt_of_le_of_ne (by positivity) fun h => ?_
    rw [← h, zero_mul] at haρ
    exact absurd haρ (not_le.2 (by positivity))
  have h10 : 10 * ρ ≤ n := by
    have h1 : (10 * ρ : ℝ) * L ≤ n * L := by
      have := mul_le_mul_of_nonneg_left hLb hn0.le
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h1 hL0
  have hρn : (ρ : ℝ) ≤ n := by exact_mod_cast (show ρ ≤ n by omega)
  set x : ℝ := ρ / L with hx
  have hx2 : 2 ≤ x := by
    rw [hx, le_div_iff₀ hL0]
    have h1 : 2 * L ^ 2 ≤ a * n := by
      have h2 : 2 ≤ a * L := by
        rw [div_le_iff₀ ha] at hLa
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ L ^ 2 by positivity)
      have h4 := mul_le_mul_of_nonneg_left hnL ha.le
      nlinarith
    have h5 : (2 * L) * L ≤ ρ * L := by nlinarith
    exact le_of_mul_le_mul_right h5 hL0
  set y := ⌊x⌋₊ with hy
  have hy2 : 2 ≤ y := Nat.le_floor (by exact_mod_cast hx2)
  set M := Nat.log 2 y with hM
  have hM1 : 1 ≤ M := Nat.le_log_of_pow_le one_lt_two (by simpa using hy2)
  set m := 2 ^ M with hm
  have hmy : m ≤ y := Nat.pow_log_le_self 2 (by omega)
  have hym : y < 2 * m := by
    rw [hm, ← pow_succ']
    exact Nat.lt_pow_succ_log_self one_lt_two y
  have hmx : (m : ℝ) ≤ x :=
    le_trans (by exact_mod_cast hmy) (Nat.floor_le (by linarith : (0 : ℝ) ≤ x))
  have hxm : x ≤ 2 * m := by
    have h1 := Nat.lt_floor_add_one x
    have h2 : (y : ℝ) + 1 ≤ 2 * m := by exact_mod_cast hym
    rw [← hy] at h1
    linarith
  have hmL : (m : ℝ) * L ≤ ρ := (le_div_iff₀ hL0).1 hmx
  have hρmL : (ρ : ℝ) ≤ 2 * m * L := (div_le_iff₀ hL0).1 hxm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from pow_pos two_pos _)
  have h4m : 4 * m ≤ ρ := by
    have h1 : (4 * m : ℝ) ≤ ρ := by
      have := mul_le_mul_of_nonneg_left (show 4 ≤ L by linarith) hm0.le
      linarith
    exact_mod_cast h1
  obtain ⟨W, D, h, k, Q, m', hW0, hW, hD1, hsum, hexc, hDle, hhM, hh2, hk, hρm', hm'ρ, hQ⟩ :=
    exists_levels hM1 h4m h10
  have hcard : Fintype.card (Node W D) = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun d => W (d + 1)), hsum]
  set e : Node W D ≃ Fin n := Fintype.equivFinOfCardEq hcard
  set G : SimpleGraph (Fin n) := (lineG W D).comap e.symm with hG
  have iso : G ≃g lineG W D := Iso.comap e.symm (lineG W D)
  have hconn : G.Connected := iso.connected_iff.2 (lineG_connected hW0 hW hD1)
  have hedges : G.edgeSet.ncard + 1 = n + ρ := by
    have h1 : G.edgeSet.ncard = (lineG W D).edgeFinset.card := by
      rw [← Nat.card_coe_set_eq, edgeFinset_card, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr iso.mapEdgeSet
    have h2 := card_edges_lineG hW0 hW hD1
    omega
  refine ⟨G, hconn, hedges, fun S hS => ?_⟩
  have hbound : S.ncard ≤ 2 * D := by
    set T : Finset (Node W D) := S.toFinset.map e.symm.toEmbedding with hT
    have hmem : ∀ z : Fin n, z ∈ S ↔ e.symm z ∈ (T : Set (Node W D)) := by
      intro z
      exact ((mem_map' e.symm.toEmbedding).trans Set.mem_toFinset).symm
    have iso' : G.induce S ≃g (lineG W D).induce (T : Set (Node W D)) :=
      { toEquiv := e.symm.subtypeEquiv hmem
        map_rel_iff' := Iff.rfl }
    have h1 := lineG_tree_card T (iso'.isTree_iff.1 hS)
    rwa [hT, card_map, ← Set.ncard_eq_toFinset_card'] at h1
  -- the depth of the tree
  have hmn : (m : ℝ) ≤ n := by
    refine le_trans ?_ hρn
    exact_mod_cast (show m ≤ ρ by omega)
  have hMn : (M : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn0, Real.rpow_natCast]
    exact_mod_cast hmn
  have hlL : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two (by linarith)
  have hhL : (h : ℝ) ≤ L + 1 := by
    rcases le_or_gt 2 h with h2 | h2
    · have h1 : ((2 : ℝ) ^ (h - 1)) ≤ Real.logb 2 n := by
        refine le_trans ?_ hMn
        exact_mod_cast hh2 h2
      have h3 := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
        Nat.cast_sub (by omega : 1 ≤ h)] at h3
      change (h : ℝ) - ((1 : ℕ) : ℝ) ≤ L at h3
      push_cast at h3
      linarith
    · have : (h : ℝ) ≤ 1 := by exact_mod_cast (show h ≤ 1 by omega)
      linarith
  have hkL : (k : ℝ) ≤ Real.logb 2 L + 3 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.cast_zero]
      linarith
    have h1 : ((2 : ℝ) ^ (k - 1)) * m < m' := by exact_mod_cast hk h0
    have h2 : (m' : ℝ) ≤ ρ + m := by exact_mod_cast hm'ρ
    have h3 : (2 : ℝ) ^ (k - 1) < 4 * L := by
      refine lt_of_mul_lt_mul_right (h1.trans_le (h2.trans ?_)) hm0.le
      have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * L by linarith) hm0.le
      nlinarith
    have h4 := Real.logb_le_logb_of_le one_lt_two (by positivity) h3.le
    have h5 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
      norm_num
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Real.logb_mul (by norm_num) hL0.ne', h5, Nat.cast_sub (by omega : 1 ≤ k)] at h4
    push_cast at h4
    linarith
  have hQn : (Q : ℝ) ≤ n / ρ + 6 / a := by
    have h1 : (ρ : ℝ) ≤ m' + 3 * m := by exact_mod_cast hρm'
    have h2 : (Q : ℝ) * m' ≤ n := by exact_mod_cast hQ
    have h3 : (ρ : ℝ) * (L - 3) ≤ m' * L := by
      have := mul_le_mul_of_nonneg_right h1 hL0.le
      nlinarith
    have h4 : (Q : ℝ) * ρ * (L - 3) ≤ n * L := by
      have h5 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) Q)
      have h6 := mul_le_mul_of_nonneg_right h2 hL0.le
      nlinarith
    have h7 : (Q : ℝ) * ρ * L ≤ n * L + 6 * n := by
      have h8 : (0 : ℝ) ≤ (L - 6) * (3 * n) := mul_nonneg (by linarith) (by positivity)
      have h9 : (Q : ℝ) * ρ * L * (L - 3) ≤ (n * L + 6 * n) * (L - 3) := by
        have := mul_le_mul_of_nonneg_right h4 hL0.le
        nlinarith
      exact le_of_mul_le_mul_right h9 (by linarith)
    have h10' : (n : ℝ) / ρ / L ≤ 1 / a := by
      rw [div_div, div_le_div_iff₀ (by positivity) ha]
      linarith
    have h11 : (Q : ℝ) ≤ n / ρ + 6 * (n / ρ / L) := by
      have e1 : (n : ℝ) / ρ + 6 * (n / ρ / L) = (n * L + 6 * n) / (ρ * L) := by
        field_simp
      rw [e1, le_div_iff₀ (by positivity), ← mul_assoc]
      exact h7
    have h12 : (6 : ℝ) / a = 6 * (1 / a) := by ring
    linarith only [h11, h10', h12]
  have hDR : (D : ℝ) ≤ h + k + Q + 1 := by exact_mod_cast hDle
  have hSD : (S.ncard : ℝ) ≤ 2 * D := by exact_mod_cast hbound
  have h12 : (12 : ℝ) / a = 2 * (6 / a) := by ring
  rw [mul_div_assoc]
  linarith only [hSD, hDR, hhL, hkL, hQn, h12]

lemma excess_graph_of_card {n ρ : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (hE : G.edgeSet.ncard + 1 = n + ρ) : IsExcessGraph (ρ : ℤ) G := by
  refine ⟨hn, Int.natCast_nonneg _, ?_, hG, by omega⟩
  have h1 := G.card_edgeFinset_le_card_choose_two
  have h3 : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [Fintype.card_fin] at h1
  have h2 : n.choose 2 = (n - 1) + (n - 1).choose 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel]
  exact_mod_cast (show ρ ≤ (n - 1).choose 2 by omega)

lemma exists_minimaxOrder {n : ℕ} {r : ℤ} (h : ∃ G : SimpleGraph (Fin n), IsExcessGraph r G) :
    ∃ k, IsMinimaxOrder n r k := by
  have hmax : ∀ G : SimpleGraph (Fin n), IsExcessGraph r G →
      ∃ k, (∃ S : Set (Fin n), (G.induce S).IsTree ∧ S.ncard = k) ∧
        ∀ S : Set (Fin n), (G.induce S).IsTree → S.ncard ≤ k := by
    intro G hG
    have hne : ((univ : Finset (Set (Fin n))).filter fun S => (G.induce S).IsTree).Nonempty := by
      have h0 : Tr G {⟨0, hG.1⟩} := tr_singleton _
      exact ⟨_, mem_filter.2 ⟨mem_univ _, isTree_of_tr h0⟩⟩
    obtain ⟨S, hS, hm⟩ := exists_max_image _ Set.ncard hne
    exact ⟨S.ncard, ⟨S, (mem_filter.1 hS).2, rfl⟩,
      fun T hT => hm T (mem_filter.2 ⟨mem_univ _, hT⟩)⟩
  have hex : ∃ k, ∃ G : SimpleGraph (Fin n), IsExcessGraph r G ∧
      ∀ S : Set (Fin n), (G.induce S).IsTree → S.ncard ≤ k := by
    obtain ⟨G, hG⟩ := h
    obtain ⟨k, _, hk⟩ := hmax G hG
    exact ⟨k, G, hG, hk⟩
  refine ⟨Nat.find hex, fun G hG => ?_, Nat.find_spec hex⟩
  obtain ⟨k, ⟨S, hS, hSk⟩, hk⟩ := hmax G hG
  exact ⟨S, hS, hSk ▸ Nat.find_min' hex ⟨G, hG, hk⟩⟩

lemma IsMinimaxOrder.unique {n : ℕ} {r : ℤ} {k l : ℕ} (hk : IsMinimaxOrder n r k)
    (hl : IsMinimaxOrder n r l) : k = l := by
  have key : ∀ k l, IsMinimaxOrder n r k → IsMinimaxOrder n r l → k ≤ l := by
    intro k l hk hl
    obtain ⟨G, hG, h⟩ := hl.2
    obtain ⟨S, hS, hkS⟩ := hk.1 G hG
    exact hkS.trans (h S hS)
  exact le_antisymm (key k l hk hl) (key l k hl hk)

/-- **The quantitative theorem.** For excess `r` of order `n / log log n`, the minimax order of
the largest induced tree is `2 log log n + 2 n / r`, with an error of at most a constant times
`1 + log log log log n` below and `2 log log log n` plus a constant above. -/
theorem sharp_induced_tree_bounds (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℤ,
      a ≤ r * logLogTwo n / n → r * logLogTwo n / n ≤ b →
      ∃ k : ℕ, IsMinimaxOrder n r k ∧
        2 * logLogTwo n + 2 * n / r
          - C * (1 + Real.logb 2 (Real.logb 2 (logLogTwo n))) ≤ k ∧
        (k : ℝ) ≤ 2 * logLogTwo n + 2 * n / r + 2 * Real.logb 2 (logLogTwo n) + C := by
  refine ⟨11 + 12 / a, ?_⟩
  filter_upwards [eventually_lower_bound a b ha, eventually_upper_bound a b ha,
    tendsto_logLogTwo.eventually_ge_atTop 4, Filter.eventually_ge_atTop 1] with n hlow hup hL hn
  intro r har hbr
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr0 : 0 < r := by
    by_contra h
    have h1 : (r : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
    have h2 : (r : ℝ) * logLogTwo n / n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h1 (by linarith)) hn0.le
    linarith
  obtain ⟨ρ, rfl⟩ := Int.eq_ofNat_of_zero_le hr0.le
  rw [Int.cast_natCast] at har hbr ⊢
  obtain ⟨G0, hG0, hE0, hsmall⟩ := hup ρ har hbr
  have hadm := excess_graph_of_card hn hG0 hE0
  obtain ⟨k, hk⟩ := exists_minimaxOrder ⟨G0, hadm⟩
  have h12 : (0 : ℝ) ≤ 12 / a := by positivity
  have hllL : 0 ≤ Real.logb 2 (Real.logb 2 (logLogTwo n)) := by
    refine Real.logb_nonneg one_lt_two ?_
    have := Real.logb_le_logb_of_le one_lt_two two_pos (show (2 : ℝ) ≤ logLogTwo n by linarith)
    rwa [Real.logb_self_eq_one one_lt_two] at this
  refine ⟨k, hk, ?_, ?_⟩
  · obtain ⟨G1, hG1, hmax⟩ := hk.2
    have hE1 : G1.edgeFinset.card + 1 = n + ρ := by
      have := hG1.2.2.2.2
      have h3 : G1.edgeSet.ncard = G1.edgeFinset.card := by
        rw [← coe_edgeFinset, Set.ncard_coe_finset]
      omega
    obtain ⟨S, hS, hbig⟩ := hlow ρ har hbr G1 hG1.2.2.2.1 hE1
    have h1 := hmax _ hS
    rw [Set.ncard_coe_finset] at h1
    have h2 : (S.card : ℝ) ≤ k := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_right (show (11 : ℝ) ≤ 11 + 12 / a by linarith)
      (show 0 ≤ 1 + Real.logb 2 (Real.logb 2 (logLogTwo n)) by linarith)
    linarith
  · obtain ⟨S, hS, hkS⟩ := hk.1 G0 hadm
    have h1 := hsmall S hS
    have h2 : (k : ℝ) ≤ S.ncard := by exact_mod_cast hkS
    linarith

/-- **The Erdős–Saks–Sós transition.** If `ρ n * log log n / n` tends to `c > 0`, the minimax
order of the largest induced tree at excess `ρ n` is `(2 + 2 / c + o(1)) log log n`. -/
theorem sharp_induced_tree_limit (c : ℝ) (hc : 0 < c) (ρ : ℕ → ℤ)
    (hρ : Filter.Tendsto (fun n : ℕ => (ρ n : ℝ) * logLogTwo n / (n : ℝ))
      Filter.atTop (nhds c)) :
    ∃ f : ℕ → ℕ,
      (∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → IsMinimaxOrder n (ρ n) (f n)) ∧
      Filter.Tendsto (fun n : ℕ => (f n : ℝ) / logLogTwo n)
        Filter.atTop (nhds (2 + 2 / c)) := by
  obtain ⟨C, hC⟩ := sharp_induced_tree_bounds (c / 2) (2 * c) (by positivity)
  set f : ℕ → ℕ := fun n => if h : ∃ k, IsMinimaxOrder n (ρ n) k then h.choose else 0 with hf
  have hmain : ∀ᶠ n : ℕ in Filter.atTop, IsMinimaxOrder n (ρ n) (f n) ∧
      2 * logLogTwo n + 2 * n / ρ n
        - C * (1 + Real.logb 2 (Real.logb 2 (logLogTwo n))) ≤ f n ∧
      (f n : ℝ) ≤ 2 * logLogTwo n + 2 * n / ρ n + 2 * Real.logb 2 (logLogTwo n) + C := by
    filter_upwards [hC, hρ.eventually_const_le (show c / 2 < c by linarith),
      hρ.eventually_le_const (show c < 2 * c by linarith)] with n h h1 h2
    obtain ⟨k, hk, hlow, hup⟩ := h (ρ n) h1 h2
    have hex : ∃ k, IsMinimaxOrder n (ρ n) k := ⟨k, hk⟩
    have hfk : f n = k := by
      simp only [hf, dite_eq_left hex]
      exact hex.choose_spec.unique hk
    rw [hfk]
    exact ⟨hk, hlow, hup⟩
  refine ⟨f, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hmain
    exact ⟨max N 3, le_max_right _ _, fun n hn => (hN n (le_trans (le_max_left _ _) hn)).1⟩
  have hL := tendsto_logLogTwo
  have hlog : Filter.Tendsto (fun x : ℝ => Real.logb 2 x / x) Filter.atTop (nhds 0) := by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 := h1.div_const (Real.log 2)
    rw [zero_div] at h2
    refine h2.congr fun x => ?_
    simp only [id, Real.logb]
    ring
  have hinv : Filter.Tendsto (fun n => (logLogTwo n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hL
  have herr : Filter.Tendsto
      (fun n => (1 + Real.logb 2 (logLogTwo n)) / logLogTwo n) Filter.atTop (nhds 0) := by
    have := hinv.add (hlog.comp hL)
    rw [add_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]
    ring
  have hmid : Filter.Tendsto (fun n : ℕ => 2 + 2 * ((ρ n : ℝ) * logLogTwo n / n)⁻¹)
      Filter.atTop (nhds (2 + 2 / c)) := by
    rw [div_eq_mul_inv]
    exact ((hρ.inv₀ hc.ne').const_mul 2).const_add 2
  have hlo := hmid.sub (herr.const_mul |C|)
  have hhi := hmid.add (herr.const_mul (2 + |C|))
  rw [mul_zero, sub_zero] at hlo
  rw [mul_zero, add_zero] at hhi
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (2 + 2 * ((ρ n : ℝ) * logLogTwo n / n)⁻¹
          - |C| * ((1 + Real.logb 2 (logLogTwo n)) / logLogTwo n) ≤ f n / logLogTwo n) ∧
        (f n : ℝ) / logLogTwo n ≤ 2 + 2 * ((ρ n : ℝ) * logLogTwo n / n)⁻¹
          + (2 + |C|) * ((1 + Real.logb 2 (logLogTwo n)) / logLogTwo n) := by
    filter_upwards [hmain, hL.eventually_ge_atTop 4] with n h hL4
    obtain ⟨_, hlow, hup⟩ := h
    set L := logLogTwo n with hLdef
    have hL0 : 0 < L := by linarith
    have hlL : 1 ≤ Real.logb 2 L := by
      have := Real.logb_le_logb_of_le one_lt_two two_pos (show (2 : ℝ) ≤ L by linarith)
      rwa [Real.logb_self_eq_one one_lt_two] at this
    have hllL : 0 ≤ Real.logb 2 (Real.logb 2 L) := Real.logb_nonneg one_lt_two hlL
    have hll : Real.logb 2 (Real.logb 2 L) ≤ Real.logb 2 L :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (logb_two_le (by linarith))
    have e1 : ∀ E : ℝ, 2 + 2 * ((ρ n : ℝ) * L / n)⁻¹ + E / L = (2 * L + 2 * n / ρ n + E) / L := by
      intro E
      rw [inv_div]
      field_simp
    have hCa := le_abs_self C
    have hC0 := abs_nonneg C
    constructor
    · rw [sub_eq_add_neg, ← mul_div_assoc, ← neg_div, e1]
      refine div_le_div_of_nonneg_right ?_ hL0.le
      have h1 := mul_le_mul_of_nonneg_right hCa
        (show 0 ≤ 1 + Real.logb 2 (Real.logb 2 L) by linarith)
      have h2 := mul_le_mul_of_nonneg_left
        (show 1 + Real.logb 2 (Real.logb 2 L) ≤ 1 + Real.logb 2 L by linarith) hC0
      linarith
    · rw [← mul_div_assoc, e1]
      refine div_le_div_of_nonneg_right ?_ hL0.le
      have h1 := mul_nonneg hC0 (show 0 ≤ Real.logb 2 L by linarith)
      nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hev.mono fun _ h => h.1)
    (hev.mono fun _ h => h.2)

end

/-! ### Further claims of the written pages -/

section Further
open SimpleGraph Finset

/-- The extra clauses of `IsExcessGraph` are automatic. -/
lemma isExcessGraph_iff {n : ℕ} (r : ℤ) (G : SimpleGraph (Fin n)) :
    IsExcessGraph r G ↔ G.Connected ∧ (G.edgeSet.ncard : ℤ) = (n : ℤ) - 1 + r := by
  refine ⟨fun h => ⟨h.2.2.2.1, h.2.2.2.2⟩, fun ⟨hc, he⟩ => ?_⟩
  have hn : 1 ≤ n := by
    obtain ⟨x⟩ := hc.nonempty
    exact Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact x.elim0
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at h1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, r = ρ := Int.eq_ofNat_of_zero_le (by omega)
  subst hρ
  exact excess_graph_of_card hn hc (by omega)

/-- Any choice of minimax orders has the limit. -/
theorem limit_of_any (c : ℝ) (hc : 0 < c) (ρ : ℕ → ℤ)
    (hρ : Filter.Tendsto (fun n : ℕ => (ρ n : ℝ) * logLogTwo n / (n : ℝ))
      Filter.atTop (nhds c)) (g : ℕ → ℕ)
    (hg : ∀ᶠ n : ℕ in Filter.atTop, IsMinimaxOrder n (ρ n) (g n)) :
    Filter.Tendsto (fun n : ℕ => (g n : ℝ) / logLogTwo n)
      Filter.atTop (nhds (2 + 2 / c)) := by
  obtain ⟨f, ⟨N, _, hN⟩, hf⟩ := sharp_induced_tree_limit c hc ρ hρ
  refine hf.congr' ?_
  filter_upwards [hg, Filter.eventually_ge_atTop N] with n h1 h2
  rw [(hN n h2).unique h1]

/-- The hypothesis of the limit theorem is satisfiable. -/
lemma exists_excess_seq (c : ℝ) :
    Filter.Tendsto (fun n : ℕ => ((⌈c * n / logLogTwo n⌉ : ℤ) : ℝ) * logLogTwo n / (n : ℝ))
      Filter.atTop (nhds c) := by
  have h0 : Filter.Tendsto (fun n : ℕ => logLogTwo n / n) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (g := fun n : ℕ => (logLogTwo n ^ 3 / n) * (logLogTwo n ^ 2)⁻¹) ?_ ?_ ?_
    · filter_upwards [tendsto_logLogTwo.eventually_ge_atTop 1] with n h
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    · filter_upwards [tendsto_logLogTwo.eventually_ge_atTop 1] with n h
      have : logLogTwo n ≠ 0 := by linarith
      exact le_of_eq (by field_simp)
    · have h2 : Filter.Tendsto (fun n : ℕ => (logLogTwo n ^ 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_logLogTwo)
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [tendsto_logLogTwo.eventually_ge_atTop 1] with n h
        exact mul_nonneg (div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))
          (by positivity)
      · filter_upwards [eventually_pow_logLogTwo_le, Filter.eventually_ge_atTop 1] with n h hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hn0).2 h)
  have hup := (tendsto_const_nhds (x := c)).add h0
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [tendsto_logLogTwo.eventually_ge_atTop 1, Filter.eventually_ge_atTop 1]
      with n h hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : 0 < logLogTwo n := by linarith
    have := (div_le_iff₀ hL).1 (Int.le_ceil (c * n / logLogTwo n))
    exact (le_div_iff₀ hn0).2 this
  · filter_upwards [tendsto_logLogTwo.eventually_ge_atTop 1, Filter.eventually_ge_atTop 1]
      with n h hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : 0 < logLogTwo n := by linarith
    have h1 := (Int.ceil_lt_add_one (c * n / logLogTwo n)).le
    have h2 := mul_le_mul_of_nonneg_right h1 hL.le
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h2
    rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
    exact h2

/-- The README example: at `ρ = ⌈n / L⌉` the coefficient is `4`. -/
theorem example_four : ∃ f : ℕ → ℕ,
    (∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → IsMinimaxOrder n ⌈(n : ℝ) / logLogTwo n⌉ (f n)) ∧
    Filter.Tendsto (fun n : ℕ => (f n : ℝ) / logLogTwo n) Filter.atTop (nhds 4) := by
  have h := exists_excess_seq 1
  simp only [one_mul] at h
  have := sharp_induced_tree_limit 1 one_pos _ h
  norm_num at this ⊢
  exact this

/-! ### `lineG` is the line graph of a tree -/

section Line
variable {W : ℕ → ℕ} {D : ℕ} (hW0 : W 0 = 1) (hW : ∀ d, 1 ≤ d → d ≤ D → 1 ≤ W d)

/-- The parent of the lower endpoint of the edge `x`; `none` is the root. -/
def par (x : Node W D) : Option (Node W D) :=
  if h : x.1.val = 0 then none else
    some ⟨⟨x.1.val - 1, by omega⟩, ⟨x.2.val % W x.1.val, by
      have h1 : x.1.val - 1 + 1 = x.1.val := by omega
      show x.2.val % W x.1.val < W (x.1.val - 1 + 1)
      rw [h1]
      exact Nat.mod_lt _ (hW _ (by omega) (by omega))⟩⟩

def levelTree : SimpleGraph (Option (Node W D)) :=
  SimpleGraph.fromRel fun u v => ∃ x, u = some x ∧ v = par hW x

def rank : Option (Node W D) → ℕ
  | none => 0
  | some x => x.1.val + 1

lemma rank_par (x : Node W D) : rank (par hW x) = x.1.val := by
  unfold par
  split
  · simp [rank, *]
  · simp only [rank]
    omega

lemma par_ne (x : Node W D) : some x ≠ par hW x := by
  intro h
  have := congrArg rank h
  rw [rank_par] at this
  simp [rank] at this

lemma adj_par (x : Node W D) : (levelTree hW).Adj (some x) (par hW x) :=
  (fromRel_adj ..).2 ⟨par_ne hW x, Or.inl ⟨x, rfl, rfl⟩⟩

def toEdge (x : Node W D) : (levelTree hW).edgeSet := ⟨s(some x, par hW x), adj_par hW x⟩

lemma toEdge_bij : Function.Bijective (toEdge hW) := by
  constructor
  · intro x y h
    have h' : s(some x, par hW x) = s(some y, par hW y) := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 h' with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Option.some.inj h1
    · have a := congrArg rank h1
      have b := congrArg rank h2
      rw [rank_par] at a b
      simp only [rank] at a b
      omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨_, ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩⟩ := (fromRel_adj ..).1 (show (levelTree hW).Adj u v from he)
      · exact ⟨x, rfl⟩
      · exact ⟨x, Subtype.ext Sym2.eq_swap⟩

theorem levelTree_isTree : (levelTree hW).IsTree := by
  rw [isTree_iff_connected_and_card]
  have key : ∀ k, ∀ u : Option (Node W D), rank u = k → (levelTree hW).Reachable u none := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro u hu
      cases u with
      | none => exact Reachable.refl _
      | some x =>
        refine (adj_par hW x).reachable.trans (ih x.1.val ?_ _ (rank_par hW x))
        simp only [rank] at hu
        omega
  refine ⟨⟨fun u v => (key _ u rfl).trans (key _ v rfl).symm⟩, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ (toEdge_bij hW)), Finite.card_option]

include hW0 in
lemma par_eq_iff (x y : Node W D) : par hW x = par hW y ↔
    x.1.val = y.1.val ∧ x.2.val % W x.1.val = y.2.val % W x.1.val := by
  constructor
  · intro h
    have h1 := congrArg rank h
    rw [rank_par, rank_par] at h1
    refine ⟨h1, ?_⟩
    by_cases h0 : x.1.val = 0
    · simp [h0, hW0, Nat.mod_one]
    · have h0' : ¬ y.1.val = 0 := by omega
      simp only [par, dite_eq_right h0, dite_eq_right h0', Option.some.injEq] at h
      have h2 := congrArg (fun z : Node W D => z.2.val) h
      simpa [h1] using h2
  · rintro ⟨h1, h2⟩
    unfold par
    by_cases h0 : x.1.val = 0
    · rw [dite_eq_left h0, dite_eq_left (by omega : y.1.val = 0)]
    · rw [dite_eq_right h0, dite_eq_right (by omega : ¬ y.1.val = 0)]
      refine congrArg some (node_ext ?_ ?_)
      · show x.1.val - 1 = y.1.val - 1
        rw [h1]
      · show x.2.val % W x.1.val = y.2.val % W y.1.val
        rw [h2, h1]

lemma par_eq_some_iff (x y : Node W D) : par hW y = some x ↔
    y.1.val = x.1.val + 1 ∧ y.2.val % W y.1.val = x.2.val := by
  unfold par
  by_cases h0 : y.1.val = 0
  · rw [dite_eq_left h0]
    simp [h0]
  · rw [dite_eq_right h0, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨(Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)).symm, rfl⟩
    · rintro ⟨h1, h2⟩
      exact node_ext (show y.1.val - 1 = x.1.val by omega) h2

include hW0 in
/-- The upper construction `lineG` really is the line graph of a tree. -/
theorem lineG_iso_lineGraph :
    (levelTree hW).IsTree ∧ Nonempty (lineG W D ≃g (levelTree hW).lineGraph) := by
  refine ⟨levelTree_isTree hW, ⟨⟨Equiv.ofBijective _ (toEdge_bij hW), ?_⟩⟩⟩
  intro x y
  show (levelTree hW).lineGraph.Adj (toEdge hW x) (toEdge hW y) ↔ (lineG W D).Adj x y
  have hne : toEdge hW x ≠ toEdge hW y ↔ x ≠ y := (toEdge_bij hW).1.ne_iff
  rw [lineGraph_adj_iff_exists, hne, lineG_adj]
  refine and_congr_right fun hxy => ?_
  rw [← par_eq_iff hW0 hW, ← par_eq_some_iff hW]
  have e3 : (x.1.val = y.1.val + 1 ∧ x.2.val % W x.1.val = y.2.val) ↔ par hW x = some y :=
    (par_eq_some_iff hW y x).symm
  rw [e3]
  simp only [toEdge, Sym2.mem_iff]
  constructor
  · rintro ⟨v, (rfl | h1), (h2 | h2)⟩
    · exact absurd (Option.some.inj h2) hxy
    · exact Or.inr (Or.inl h2.symm)
    · exact Or.inr (Or.inr (h1.symm.trans h2))
    · exact Or.inl (h1.symm.trans h2)
  · rintro (h | h | h)
    · exact ⟨par hW x, Or.inr rfl, Or.inr h⟩
    · exact ⟨some x, Or.inl rfl, Or.inr h.symm⟩
    · exact ⟨some y, Or.inr h.symm, Or.inl rfl⟩

end Line

/-- In any line graph an induced tree has maximum degree at most two (so it is a path). -/
theorem lineGraph_induced_tree_degree {V : Type*} (T : SimpleGraph V) (S : Set T.edgeSet)
    (hS : (T.lineGraph.induce S).IsTree) (v a b c : S)
    (ha : (T.lineGraph.induce S).Adj v a) (hb : (T.lineGraph.induce S).Adj v b)
    (hc : (T.lineGraph.induce S).Adj v c) : a = b ∨ a = c ∨ b = c := by
  classical
  by_contra hcon
  simp only [not_or] at hcon
  have tri : ∀ x y, (T.lineGraph.induce S).Adj v x → (T.lineGraph.induce S).Adj v y →
      ¬ (T.lineGraph.induce S).Adj x y := fun x y h1 h2 h3 =>
    hS.isAcyclic.cliqueFree le_rfl _ (is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)
  obtain ⟨p, q, hv⟩ : ∃ p q, v.1.1 = s(p, q) := by
    induction h : v.1.1 using Sym2.ind with
    | _ p q => exact ⟨p, q, rfl⟩
  have get : ∀ x : S, (T.lineGraph.induce S).Adj v x → p ∈ x.1.1 ∨ q ∈ x.1.1 := by
    intro x h
    obtain ⟨_, w, hw1, hw2⟩ := lineGraph_adj_iff_exists.1 h
    change w ∈ v.1.1 at hw1
    change w ∈ x.1.1 at hw2
    rw [hv, Sym2.mem_iff] at hw1
    rcases hw1 with rfl | rfl
    exacts [Or.inl hw2, Or.inr hw2]
  have share : ∀ (w : V) (x y : S), x ≠ y → w ∈ x.1.1 → w ∈ y.1.1 →
      (T.lineGraph.induce S).Adj x y := fun w x y hne hx hy =>
    show T.lineGraph.Adj x.1 y.1 from
      lineGraph_adj_iff_exists.2 ⟨fun h => hne (Subtype.ext h), w, hx, hy⟩
  rcases get a ha with h1 | h1 <;> rcases get b hb with h2 | h2 <;> rcases get c hc with h3 | h3
  all_goals first
    | exact tri a b ha hb (share _ a b hcon.1 h1 h2)
    | exact tri a c ha hc (share _ a c hcon.2.1 h1 h3)
    | exact tri b c hb hc (share _ b c hcon.2.2 h2 h3)

end Further

end ErdosSaksSosInducedTrees

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The homomorphism threshold of the gem: definitions and `P₄`-free graphs

The gem, the two homomorphism thresholds, and Lemma 1 of the written proof: the components of a
`P₄`-free graph are stars and triangles. The definitions of the thresholds are the same as in
`Conjectures.K123HomThreshold`.
-/

namespace GemHomThreshold

open Finset

/-! ## Definitions -/

/-- The path `P₄` on four vertices. -/
abbrev P4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4

/-- The gem `P₄⁺`: the path `P₄` and one more vertex joined to all four. -/
def gem : SimpleGraph (Unit ⊕ Fin 4) :=
  ((⊥ : SimpleGraph Unit) ⊕g P4) ⊔ completeBipartiteGraph Unit (Fin 4)

/-- The numbers `α ≥ 0` for which one finite `H`-free graph `F` receives a homomorphism from every
finite `H`-free graph `G` with minimum degree at least `α |G|`. -/
def homSet {W : Type} (H : SimpleGraph W) : Set ℝ :=
  {α | 0 ≤ α ∧ ∃ (X : Type) (_ : Fintype X) (F : SimpleGraph X), H.Free F ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], H.Free G →
      α * Fintype.card V ≤ G.minDegree → Nonempty (G →g F)}

/-- The homomorphism threshold `δ_hom(H)`. -/
noncomputable def homThreshold {W : Type} (H : SimpleGraph W) : ℝ := sInf (homSet H)

open Classical in
/-- The VC-dimension of a finite graph: that of the family of its neighbourhoods. -/
noncomputable def graphVCDim {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (univ.image fun v : V => univ.filter fun u => G.Adj v u).vcDim

/-- The numbers `α ≥ 0` such that for every `D` one finite `H`-free graph `F` receives a
homomorphism from every finite `H`-free graph `G` of VC-dimension at most `D` with minimum degree
at least `α |G|`. -/
def vcHomSet {W : Type} (H : SimpleGraph W) : Set ℝ :=
  {α | 0 ≤ α ∧ ∀ D : ℕ, ∃ (X : Type) (_ : Fintype X) (F : SimpleGraph X), H.Free F ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], H.Free G →
      graphVCDim G ≤ D → α * Fintype.card V ≤ G.minDegree → Nonempty (G →g F)}

/-- The VC-bounded homomorphism threshold of `H`. -/
noncomputable def vcHomThreshold {W : Type} (H : SimpleGraph W) : ℝ := sInf (vcHomSet H)

theorem homSet_subset_vcHomSet {W : Type} (H : SimpleGraph W) : homSet H ⊆ vcHomSet H := by
  rintro α ⟨h0, X, iX, F, hF, h⟩
  exact ⟨h0, fun _ => ⟨X, iX, F, hF, fun V _ G _ hG _ hd => h V G hG hd⟩⟩

/-! ## Copies of `P₄` and of the gem -/

theorem p4_isContained_iff {V : Type*} (G : SimpleGraph V) : P4.IsContained G ↔
    ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ a ≠ c ∧ b ≠ d ∧ a ≠ d := by
  constructor
  · rintro ⟨f⟩
    have h : ∀ i j, P4.Adj i j → G.Adj (f i) (f j) := fun i j h => f.toHom.map_adj h
    have h' : ∀ i j, i ≠ j → f i ≠ f j := fun i j h e => h (f.injective e)
    exact ⟨f 0, f 1, f 2, f 3, h _ _ (by simp [SimpleGraph.pathGraph_adj]),
      h _ _ (by simp [SimpleGraph.pathGraph_adj]), h _ _ (by simp [SimpleGraph.pathGraph_adj]),
      h' _ _ (by decide), h' _ _ (by decide), h' _ _ (by decide)⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, had⟩
    refine ⟨⟨⟨![a, b, c, d], ?_⟩, ?_⟩⟩
    · intro i j hij
      rw [SimpleGraph.pathGraph_adj] at hij
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [hab, hbc, hcd, hab.symm, hbc.symm, hcd.symm]
    · intro i j hij
      have h1 := hab.ne
      have h2 := hbc.ne
      have h3 := hcd.ne
      have h4 := h1.symm
      have h5 := h2.symm
      have h6 := h3.symm
      have h7 := hac.symm
      have h8 := hbd.symm
      have h9 := had.symm
      fin_cases i <;> fin_cases j <;> simp_all

/-- A vertex `w` whose neighbourhood contains the path `a b c d`. -/
def HasGem {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ w a b c d, G.Adj w a ∧ G.Adj w b ∧ G.Adj w c ∧ G.Adj w d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ a ≠ c ∧ b ≠ d ∧ a ≠ d

theorem gem_isContained_iff {V : Type*} (G : SimpleGraph V) : gem.IsContained G ↔ HasGem G := by
  constructor
  · rintro ⟨f⟩
    have h : ∀ i j, gem.Adj i j → G.Adj (f i) (f j) := fun i j h => f.toHom.map_adj h
    have h' : ∀ i j, i ≠ j → f i ≠ f j := fun i j h e => h (f.injective e)
    have hw : ∀ i, G.Adj (f (.inl ())) (f (.inr i)) := fun i => h _ _ (by simp [gem])
    have hp : ∀ i j, P4.Adj i j → G.Adj (f (.inr i)) (f (.inr j)) := fun i j hij =>
      h _ _ (by simpa [gem] using hij)
    exact ⟨_, _, _, _, _, hw 0, hw 1, hw 2, hw 3, hp _ _ (by simp [SimpleGraph.pathGraph_adj]),
      hp _ _ (by simp [SimpleGraph.pathGraph_adj]), hp _ _ (by simp [SimpleGraph.pathGraph_adj]),
      h' _ _ (by decide), h' _ _ (by decide), h' _ _ (by decide)⟩
  · rintro ⟨w, a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd, hac, hbd, had⟩
    obtain ⟨g, hg⟩ : ∃ g : SimpleGraph.Copy P4 G, ∀ i, G.Adj w (g i) := by
      obtain ⟨g⟩ := (p4_isContained_iff (G.induce {x | G.Adj w x})).2
        ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, hab, hbc, hcd, by simpa using hac,
          by simpa using hbd, by simpa using had⟩
      exact ⟨(SimpleGraph.Copy.induce G _).comp g, fun i => (g i).2⟩
    refine ⟨⟨⟨Sum.elim (fun _ => w) g, ?_⟩, ?_⟩⟩
    · rintro (i | i) (j | j) hij
      · simp [gem] at hij
      · exact hg j
      · exact (hg i).symm
      · exact g.toHom.map_adj (by simpa [gem] using hij)
    · rintro (i | i) (j | j) hij
      · rfl
      · exact absurd hij (hg j).ne
      · exact absurd hij.symm (hg i).ne
      · exact congrArg _ (g.injective hij)

theorem gem_free_iff {V : Type*} (G : SimpleGraph V) : gem.Free G ↔ ¬ HasGem G :=
  not_congr (gem_isContained_iff G)

/-- A graph is gem-free if and only if no neighbourhood contains a `P₄`. -/
theorem gem_free_iff_neighborSet {V : Type*} (G : SimpleGraph V) :
    gem.Free G ↔ ∀ w, P4.Free (G.induce (G.neighborSet w)) := by
  rw [gem_free_iff]
  constructor
  · intro h w hw
    obtain ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, had⟩ := (p4_isContained_iff _).1 hw
    exact h ⟨w, a, b, c, d, a.2, b.2, c.2, d.2, hab, hbc, hcd, fun e => hac (Subtype.ext e),
      fun e => hbd (Subtype.ext e), fun e => had (Subtype.ext e)⟩
  · rintro h ⟨w, a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd, hac, hbd, had⟩
    exact h w ((p4_isContained_iff _).2 ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, hab, hbc, hcd,
      fun e => hac (congrArg Subtype.val e), fun e => hbd (congrArg Subtype.val e),
      fun e => had (congrArg Subtype.val e)⟩)

/-! ## Lemma 1 -/

section P4

variable {V : Type*} {G : SimpleGraph V}

/-- A set `S` of vertices spans a star with centre `u`, possibly a single vertex or edge. -/
def IsStar (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ u ∈ S, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ x ≠ y ∧ (x = u ∨ y = u)

/-- A set `S` consists of the three vertices of a triangle. -/
def IsTriangle (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧ S = {a, b, c}

theorem supp_eq_of_closed {S : Set V} {u : V} (hu : u ∈ S) (hS : ∀ x ∈ S, G.Reachable u x)
    (hc : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) : (G.connectedComponentMk u).supp = S := by
  ext x
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  refine ⟨fun h => ?_, fun h => (hS x h).symm⟩
  obtain ⟨p⟩ := h.symm
  clear hS h
  induction p with
  | nil => exact hu
  | cons h _ ih => exact ih (hc _ hu _ h)

theorem no_p4 (h : P4.Free G) {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : a ≠ c) (hbd : b ≠ d) : a = d := by
  by_contra had
  exact h ((p4_isContained_iff G).2 ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, had⟩)

theorem triangle_closed (h : P4.Free G) {a b c x : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : G.Adj a c) (hx : G.Adj a x) : x = b ∨ x = c := by
  by_contra! hcon
  exact hcon.2 (no_p4 h hx.symm hab hbc hcon.1 hac.ne)

theorem triangle_supp (h : P4.Free G) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : G.Adj a c) : (G.connectedComponentMk a).supp = {a, b, c} := by
  refine supp_eq_of_closed (by simp) ?_ ?_
  · rintro x (rfl | rfl | rfl)
    exacts [.refl _, hab.reachable, hac.reachable]
  · rintro x (rfl | rfl | rfl) y hy
    · rcases triangle_closed h hab hbc hac hy with rfl | rfl <;> simp
    · rcases triangle_closed h hab.symm hac hbc hy with rfl | rfl <;> simp
    · rcases triangle_closed h hac.symm hab hbc.symm hy with rfl | rfl <;> simp

/-- An edge `uv` whose end `v` has no other neighbour, in no triangle: the star around `u`. -/
theorem star_supp (h : P4.Free G) {u v : V} (huv : G.Adj u v) (hv : ∀ x, G.Adj v x → x = u) :
    IsStar G (G.connectedComponentMk u).supp := by
  have key : ∀ w, G.Adj u w → ∀ x, G.Adj w x → x = u := by
    intro w hw x hx
    by_contra hxu
    have := no_p4 h hx.symm hw.symm huv hxu (fun e => by subst e; exact hxu (hv x hx))
    subst this
    exact hw.ne' (hv w hx.symm)
  have hs : (G.connectedComponentMk u).supp = {x | x = u ∨ G.Adj u x} := by
    refine supp_eq_of_closed (.inl rfl) ?_ ?_
    · rintro x (rfl | hx)
      exacts [.refl _, hx.reachable]
    · rintro x (rfl | hx) y hy
      exacts [.inr hy, .inl (key x hx y hy)]
  rw [hs]
  refine ⟨u, .inl rfl, ?_⟩
  rintro x (rfl | hx) y (rfl | hy)
  · simp
  · simp [hy, hy.ne]
  · simp [hx.symm, hx.ne']
  · refine ⟨fun e => absurd (key x hx y e) hy.ne', ?_⟩
    rintro ⟨-, rfl | rfl⟩
    exacts [absurd rfl hx.ne, absurd rfl hy.ne]

/-- The first statement of Lemma 1: every component of a `P₄`-free graph is a star or a
triangle. -/
theorem lemma_one_components (h : P4.Free G) (C : G.ConnectedComponent) :
    IsStar G C.supp ∨ IsTriangle G C.supp := by
  induction C using SimpleGraph.ConnectedComponent.ind with | _ u
  by_cases hiso : ∀ v, ¬ G.Adj u v
  · left
    rw [supp_eq_of_closed (S := {u}) rfl (by rintro x rfl; rfl)
      (by rintro x rfl y hy; exact absurd hy (hiso y))]
    exact ⟨u, rfl, by rintro x rfl y rfl; simp⟩
  push Not at hiso
  obtain ⟨v, huv⟩ := hiso
  by_cases h1 : ∀ x, G.Adj v x → x = u
  · exact .inl (star_supp h huv h1)
  by_cases h2 : ∀ x, G.Adj u x → x = v
  · rw [SimpleGraph.ConnectedComponent.eq.2 huv.reachable]
    exact .inl (star_supp h huv.symm h2)
  push Not at h1 h2
  obtain ⟨x, hx, hxu⟩ := h1
  obtain ⟨y, hy, hyv⟩ := h2
  have := no_p4 h hy.symm huv hx hyv hxu.symm
  subst this
  exact .inr ⟨u, v, y, huv, hx, hy, triangle_supp h huv hx hy⟩

/-- The second statement of Lemma 1: a `P₄`-free graph has at most as many edges as vertices. -/
theorem lemma_one_edges [Fintype V] [DecidableRel G.Adj] (h : P4.Free G) :
    G.edgeFinset.card ≤ Fintype.card V := by
  classical
  -- a vertex of degree at least three has only neighbours of degree one
  have hleaf : ∀ v, 3 ≤ G.degree v → ∀ u, G.Adj v u → G.degree u = 1 := by
    intro v hv u hu
    by_contra hne
    have : ∃ x, G.Adj u x ∧ x ≠ v := by
      by_contra! hcon
      refine hne ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_one]
      exact ⟨v, by ext x; simpa using ⟨hcon x, fun e => e ▸ hu.symm⟩⟩
    obtain ⟨x, hux, hxv⟩ := this
    have hsub : G.neighborFinset v ⊆ {u, x} := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      by_contra hcon
      simp only [mem_insert, mem_singleton, not_or] at hcon
      exact hcon.2 (no_p4 h hy.symm hu hux hcon.1 hxv.symm)
    have := (card_le_card hsub).trans card_le_two
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  let H := univ.filter fun v => 3 ≤ G.degree v
  let L := univ.filter fun v => G.degree v = 1
  have h1 : ∑ v ∈ H, G.degree v ≤ L.card := by
    calc ∑ v ∈ H, G.degree v = ∑ v ∈ H, ∑ u ∈ L, if G.Adj v u then 1 else 0 := by
          refine sum_congr rfl fun v hv => ?_
          rw [← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1
          ext u
          have := hleaf v (mem_filter.1 hv).2 u
          simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and, L]
          tauto
      _ = ∑ u ∈ L, ∑ v ∈ H, if G.Adj v u then 1 else 0 := sum_comm
      _ ≤ ∑ u ∈ L, 1 := by
          refine sum_le_sum fun u hu => ?_
          rw [← card_filter, ← (mem_filter.1 hu).2, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine card_le_card fun v hv => ?_
          simpa using (mem_filter.1 hv).2.symm
      _ = L.card := by simp
  have h2 : ∑ v, G.degree v ≤ ∑ v ∈ H, G.degree v + ∑ v, (if G.degree v = 1 then 1 else
      if 3 ≤ G.degree v then 0 else 2) := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    split_ifs <;> omega
  have h3 : L.card + ∑ v, (if G.degree v = 1 then 1 else if 3 ≤ G.degree v then 0 else 2)
      ≤ ∑ _v : V, 2 := by
    rw [card_filter, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    split_ifs <;> omega
  simp only [sum_const, card_univ, smul_eq_mul] at h3
  omega

/-- Along a walk on which every edge changes the value of `c`, the parity of the length is
determined by the ends. -/
theorem walk_parity (c : V → Prop) {u v : V} (p : G.Walk u v)
    (h : ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → (c x ↔ ¬ c y)) :
    Even p.length ↔ (c u ↔ c v) := by
  induction p with
  | nil => simp
  | @cons a b d hab q ih =>
    have h1 := ih fun x hx y hy => h x (by simp [hx]) y (by simp [hy])
    have h2 := h a (by simp) b (by simp) hab
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, h1]
    tauto

/-- The third statement of Lemma 1: a component of a `P₄`-free graph that contains a closed walk
of odd length is a triangle, and the walk visits all its vertices. -/
theorem lemma_one_odd_walk (h : P4.Free G) {u : V} (p : G.Walk u u) (hp : Odd p.length) :
    IsTriangle G (G.connectedComponentMk u).supp ∧
      ∀ x ∈ (G.connectedComponentMk u).supp, x ∈ p.support := by
  classical
  have hsup : ∀ x ∈ p.support, x ∈ (G.connectedComponentMk u).supp := fun x hx => by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact (p.takeUntil x hx).reachable.symm
  have hodd : ∀ c : V → Prop, ¬ ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → (c x ↔ ¬ c y) :=
    fun c hc => Nat.not_even_iff_odd.2 hp ((walk_parity c p hc).2 Iff.rfl)
  rcases lemma_one_components h (G.connectedComponentMk u) with ⟨z, hz, hst⟩ | htri
  · refine absurd ?_ (hodd fun x => x = z)
    intro x hx y hy hxy
    have := (hst x (hsup x hx) y (hsup y hy)).1 hxy
    constructor
    · rintro rfl e; exact this.1 e.symm
    · exact fun e => this.2.resolve_right e
  · refine ⟨htri, ?_⟩
    obtain ⟨a, b, c, hab, hbc, hac, hS⟩ := htri
    have key : ∀ {a b c : V}, (G.connectedComponentMk u).supp = {a, b, c} → c ∈ p.support := by
      intro a b c hS
      by_contra hc
      refine hodd (fun x => x = a) fun x hx y hy hxy => ?_
      have h1 := hsup x hx
      have h2 := hsup y hy
      have h3 : x ≠ c := fun e => hc (e ▸ hx)
      have h4 : y ≠ c := fun e => hc (e ▸ hy)
      have h5 := hxy.ne
      rw [hS] at h1 h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      grind
    intro x hx
    rw [hS] at hx
    rcases hx with rfl | rfl | rfl
    · exact key (a := b) (b := c) (hS.trans (by ext; simp; tauto))
    · exact key (a := a) (b := c) (hS.trans (by ext; simp; tauto))
    · exact key hS

end P4

end GemHomThreshold

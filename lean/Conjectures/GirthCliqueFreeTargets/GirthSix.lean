import Conjectures.GirthCliqueFreeTargets.LargeGirth
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Graphs of girth six without a homomorphism

Theorem 2 of the written proof: for every graph `H` without an infinite clique there is a graph of
girth at least `6` with no homomorphism to `H` (`exists_girth_six`).

`attach G X` is the graph `G_{ξ+1}` of the written proof, built from `G = G_ξ`. The written proof
measures `H` by an ordinal rank and builds one graph for each ordinal. Here the recursion runs
directly along the common neighbourhoods of the finite cliques of `H`, which is the same
well-founded relation.
-/

open Set Cardinal

namespace GirthCliqueFreeTargets

universe u v

/-- A graph without cycles of length three, four and five has girth at least `6`. -/
lemma six_le_egirth {V : Type u} {G : SimpleGraph V}
    (h3 : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (h4 : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False)
    (h5 : ∀ a b c d e, a ≠ c → b ≠ d → c ≠ e → d ≠ a → e ≠ b →
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a → False) : 6 ≤ G.egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  by_contra hlt
  have hlt : w.length < 6 := by
    rw [not_le] at hlt
    exact_mod_cast hlt
  have hthree := hw.three_le_length
  have hnd := hw.support_nodup
  rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, w⟩⟩⟩⟩⟩⟩
  · simp at hthree
  · simp at hthree
  · simp at hthree
  · exact h3 _ _ _ h₁ h₂ h₃
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact h4 _ _ _ _ (Ne.symm hnd.2.1.2) hnd.1.2.1 h₁ h₂ h₃ h₄
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    exact h5 _ _ _ _ _ (Ne.symm hnd.2.1.2.2) hnd.1.2.1 hnd.2.1.2.1 hnd.2.2.1.2
      (Ne.symm hnd.1.2.2.1) h₁ h₂ h₃ h₄ h₅
  · simp only [SimpleGraph.Walk.length_cons] at hlt
    omega

lemma no_three {V : Type u} {G : SimpleGraph V} (hG : 6 ≤ G.egirth) {a b c : V}
    (h₁ : G.Adj a b) (h₂ : G.Adj b c) (h₃ : G.Adj c a) : False :=
  not_triangle (cliqueFree_of_egirth (le_trans (by decide) hG)) h₁ h₃.symm h₂

lemma no_four {V : Type u} {G : SimpleGraph V} (hG : 6 ≤ G.egirth) {a b c d : V} (hac : a ≠ c)
    (hbd : b ≠ d) (h₁ : G.Adj a b) (h₂ : G.Adj b c) (h₃ : G.Adj c d) (h₄ : G.Adj d a) : False :=
  hbd ((noFourCycle_of_egirth (le_trans (by decide) hG)).common hac h₁ h₂.symm h₄.symm h₃)

lemma no_five {V : Type u} {G : SimpleGraph V} (hG : 6 ≤ G.egirth) {a b c d e : V} (hac : a ≠ c)
    (hbd : b ≠ d) (hce : c ≠ e) (hda : d ≠ a) (heb : e ≠ b) (h₁ : G.Adj a b) (h₂ : G.Adj b c)
    (h₃ : G.Adj c d) (h₄ : G.Adj d e) (h₅ : G.Adj e a) : False := by
  have hw :
      (SimpleGraph.Walk.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ .nil))))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    have := h₁.ne
    have := h₂.ne
    have := h₃.ne
    have := h₄.ne
    have := h₅.ne
    simp [SimpleGraph.Walk.cons_isPath_iff]
    tauto
  have := hG.trans hw.egirth_le_length
  exact absurd this (by simp; decide)

section Attach

variable {V : Type u} (G : SimpleGraph V) (X : Type u)

/-- An independent set `X` together with one copy of `G` for every injection `h : V ↪ X`. The copy
of `v` that belongs to `h` is joined to `h v`. -/
def attach : SimpleGraph (X ⊕ (V ↪ X) × V) where
  Adj
    | .inl _, .inl _ => False
    | .inl x, .inr p => p.1 p.2 = x
    | .inr p, .inl x => p.1 p.2 = x
    | .inr p, .inr q => p.1 = q.1 ∧ G.Adj p.2 q.2
  symm := ⟨by
    rintro (x | p) (y | q) h
    exacts [h, h, h, ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨by
    rintro (x | p) h
    exacts [h, G.irrefl h.2]⟩

variable {G X}

/-- Two vertices of one copy that are joined to the same `x` are equal. -/
lemma attach_inj {p q : (V ↪ X) × V} {x : X} (h1 : p.1 p.2 = x) (h2 : q.1 q.2 = x)
    (h : p.1 = q.1) : p = q := by
  obtain ⟨h, v⟩ := p
  obtain ⟨_, w⟩ := q
  subst h
  exact congrArg _ (h.injective (h1.trans h2.symm))

lemma attach_no_three {x : X} {b c : X ⊕ (V ↪ X) × V} (h1 : (attach G X).Adj (.inl x) b)
    (h2 : (attach G X).Adj b c) (h3 : (attach G X).Adj c (.inl x)) : False := by
  rcases b with b | b
  · exact h1
  rcases c with c | c
  · exact h3
  exact h2.2.ne (congrArg Prod.snd (attach_inj h1 h3 h2.1))

lemma attach_no_four {x : X} {b c d : X ⊕ (V ↪ X) × V} (n1 : .inl x ≠ c) (n2 : b ≠ d)
    (h1 : (attach G X).Adj (.inl x) b) (h2 : (attach G X).Adj b c) (h3 : (attach G X).Adj c d)
    (h4 : (attach G X).Adj d (.inl x)) : False := by
  rcases b with b | b
  · exact h1
  rcases d with d | d
  · exact h4
  rcases c with c | c
  · exact n1 (congrArg _ (Eq.trans (Eq.symm h1) h2))
  exact n2 (congrArg _ (attach_inj h1 h4 (h2.1.trans h3.1)))

lemma attach_no_five {x : X} {b c d e : X ⊕ (V ↪ X) × V} (n1 : .inl x ≠ c) (n2 : d ≠ .inl x)
    (n3 : e ≠ b) (h1 : (attach G X).Adj (.inl x) b) (h2 : (attach G X).Adj b c)
    (h3 : (attach G X).Adj c d) (h4 : (attach G X).Adj d e) (h5 : (attach G X).Adj e (.inl x)) :
    False := by
  rcases b with b | b
  · exact h1
  rcases e with e | e
  · exact h5
  rcases c with c | c
  · exact n1 (congrArg _ (Eq.trans (Eq.symm h1) h2))
  rcases d with d | d
  · exact n2 (congrArg _ (Eq.trans (Eq.symm h4) h5))
  exact n3 (congrArg _ (attach_inj h5 h1 (h4.1.symm.trans (h3.1.symm.trans h2.1.symm))))

/-- Attaching copies of `G` along injections keeps girth at least `6`. -/
lemma six_le_egirth_attach (hG : 6 ≤ G.egirth) : 6 ≤ (attach G X).egirth := by
  refine six_le_egirth ?_ ?_ ?_
  · intro a b c h1 h2 h3
    rcases a with a | a
    · exact attach_no_three h1 h2 h3
    rcases b with b | b
    · exact attach_no_three h2 h3 h1
    rcases c with c | c
    · exact attach_no_three h3 h1 h2
    exact no_three hG h1.2 h2.2 h3.2
  · intro a b c d n1 n2 h1 h2 h3 h4
    rcases a with a | a
    · exact attach_no_four n1 n2 h1 h2 h3 h4
    rcases b with b | b
    · exact attach_no_four n2 n1.symm h2 h3 h4 h1
    rcases c with c | c
    · exact attach_no_four n1.symm n2.symm h3 h4 h1 h2
    rcases d with d | d
    · exact attach_no_four n2.symm n1 h4 h1 h2 h3
    exact no_four hG (fun h => n1 (congrArg _ (Prod.ext (h1.1.trans h2.1) h)))
      (fun h => n2 (congrArg _ (Prod.ext (h2.1.trans h3.1) h))) h1.2 h2.2 h3.2 h4.2
  · intro a b c d e n1 n2 n3 n4 n5 h1 h2 h3 h4 h5
    rcases a with a | a
    · exact attach_no_five n1 n4 n5 h1 h2 h3 h4 h5
    rcases b with b | b
    · exact attach_no_five n2 n5 n1 h2 h3 h4 h5 h1
    rcases c with c | c
    · exact attach_no_five n3 n1 n2 h3 h4 h5 h1 h2
    rcases d with d | d
    · exact attach_no_five n4 n2 n3 h4 h5 h1 h2 h3
    rcases e with e | e
    · exact attach_no_five n5 n3 n4 h5 h1 h2 h3 h4
    exact no_five hG (fun h => n1 (congrArg _ (Prod.ext (h1.1.trans h2.1) h)))
      (fun h => n2 (congrArg _ (Prod.ext (h2.1.trans h3.1) h)))
      (fun h => n3 (congrArg _ (Prod.ext (h3.1.trans h4.1) h)))
      (fun h => n4 (congrArg _ (Prod.ext (h4.1.trans h5.1) h)))
      (fun h => n5 (congrArg _ (Prod.ext (h5.1.trans h1.1) h))) h1.2 h2.2 h3.2 h4.2 h5.2

/-- A homomorphism from `attach G X` to `H` maps a copy of `G` into the neighbourhood of one
vertex, if `X` is large enough. -/
lemma exists_copy {W : Type u} {H : SimpleGraph W} (f : attach G X →g H) (hX : #V < #X)
    (hW : #W < #X) (hinf : ℵ₀ < #X) (hreg : (#X).IsRegular) :
    ∃ (x : X) (g : G →g H), ∀ v, H.Adj (f (.inl x)) (g v) ∧ ∃ p, g v = f (.inr p) := by
  obtain ⟨c, hc⟩ := infinite_pigeonhole_card (fun x : X => f (.inl x)) #X le_rfl hinf.le
    (by rwa [hreg.cof_ord])
  obtain ⟨h⟩ := (Cardinal.le_def _ _).1 (hX.le.trans hc)
  obtain ⟨x, hx⟩ : ((fun x : X => f (.inl x)) ⁻¹' {c}).Nonempty := by
    rw [← Set.nonempty_coe_sort, ← mk_ne_zero_iff]
    exact (aleph0_pos.trans (hinf.trans_le hc)).ne'
  let k : V ↪ X := h.trans (Function.Embedding.subtype _)
  refine ⟨x, ⟨fun v => f (.inr (k, v)), fun {v w} hvw =>
      f.map_adj (show (attach G X).Adj _ _ from ⟨rfl, hvw⟩)⟩,
    fun v => ⟨?_, _, rfl⟩⟩
  have h1 : f (.inl (k v)) = c := (h v).2
  have h2 : f (.inl x) = c := hx
  rw [h2, ← h1]
  exact f.map_adj (show (attach G X).Adj (.inl (k v)) (.inr (k, v)) from rfl)

end Attach

/-- Adjacency in the disjoint union of the graphs `G i`. -/
inductive DisjAdj {ι : Type u} {V : ι → Type u} (G : ∀ i, SimpleGraph (V i)) :
    (Σ i, V i) → (Σ i, V i) → Prop
  | mk {i : ι} {x y : V i} : (G i).Adj x y → DisjAdj G ⟨i, x⟩ ⟨i, y⟩

/-- The disjoint union of the graphs `G i`. -/
def disjUnion {ι : Type u} {V : ι → Type u} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj := DisjAdj G
  symm := ⟨by rintro _ _ ⟨h⟩; exact ⟨h.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩ h
    cases h with
    | mk h => exact (G i).irrefl h⟩

lemma six_le_egirth_disjUnion {ι : Type u} {V : ι → Type u} {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, 6 ≤ (G i).egirth) : 6 ≤ (disjUnion G).egirth := by
  refine six_le_egirth ?_ ?_ ?_
  · rintro _ _ _ ⟨h1⟩ ⟨h2⟩ h3
    cases h3 with
    | mk h3 => exact no_three (hG _) h1 h2 h3
  · rintro _ _ _ _ n1 n2 ⟨h1⟩ ⟨h2⟩ ⟨h3⟩ h4
    cases h4 with
    | mk h4 =>
      exact no_four (hG _) (by rintro rfl; exact n1 rfl) (by rintro rfl; exact n2 rfl) h1 h2 h3 h4
  · rintro _ _ _ _ _ n1 n2 n3 n4 n5 ⟨h1⟩ ⟨h2⟩ ⟨h3⟩ ⟨h4⟩ h5
    cases h5 with
    | mk h5 =>
      exact no_five (hG _) (by rintro rfl; exact n1 rfl) (by rintro rfl; exact n2 rfl)
        (by rintro rfl; exact n3 rfl) (by rintro rfl; exact n4 rfl) (by rintro rfl; exact n5 rfl)
        h1 h2 h3 h4 h5

/-- One step along the tree of finite cliques: `S'` is the set of neighbours in `S` of a vertex of
`S`. -/
def Below {W : Type u} (H : SimpleGraph W) (S' S : Set W) : Prop :=
  ∃ c ∈ S, S' = {w ∈ S | H.Adj c w}

/-- If `H` has no infinite clique, then the recursion along finite cliques is well-founded. -/
lemma wellFounded_below {W : Type u} {H : SimpleGraph W} (hH : (⊤ : SimpleGraph ℕ).Free H) :
    WellFounded (Below H) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨S, hS⟩ => hH ?_⟩
  choose c hc hS using hS
  have hanti : Antitone S := antitone_nat_of_succ_le fun n => by
    rw [hS n]; exact Set.sep_subset _ _
  have hadj : ∀ m n, m < n → H.Adj (c m) (c n) := by
    intro m n hmn
    have h := hanti (Nat.succ_le_of_lt hmn) (hc n)
    rw [Nat.succ_eq_add_one, hS m] at h
    exact h.2
  have hadj' : ∀ m n, m ≠ n → H.Adj (c m) (c n) := fun m n hmn =>
    (lt_or_gt_of_ne hmn).elim (hadj m n) fun h => (hadj n m h).symm
  exact ⟨⟨⟨c, fun {m n} h => hadj' m n h⟩, fun m n h => by_contra fun hmn =>
    (hadj' m n hmn).ne h⟩⟩

/-- **Theorem 2.** For every graph `H` without an infinite clique there is a graph of girth at least
`6` with no homomorphism to `H`. -/
theorem exists_girth_six {W : Type u} (H : SimpleGraph W) (hH : (⊤ : SimpleGraph ℕ).Free H) :
    ∃ (V : Type u) (G : SimpleGraph V), 6 ≤ G.egirth ∧ IsEmpty (G →g H) := by
  have main : ∀ S : Set W, ∃ (V : Type u) (G : SimpleGraph V), 6 ≤ G.egirth ∧
      ∀ f : G →g H, ∃ v, f v ∉ S := by
    intro S
    induction S using (wellFounded_below hH).induction with
    | h S ih =>
      choose! V G hG hno using ih
      let ι : Type u := S
      let T : ι → Set W := fun c => {w ∈ S | H.Adj c w}
      have hT : ∀ c, Below H (T c) S := fun c => ⟨c, c.2, rfl⟩
      let G' := disjUnion fun c : ι => G (T c)
      let μ : Cardinal.{u} := max (max #W #(Σ c : ι, V (T c))) ℵ₀
      let X : Type u := (Order.succ μ).out
      have hX : #X = Order.succ μ := mk_out _
      have hreg : (#X).IsRegular := hX ▸ isRegular_succ (le_max_right _ _)
      have hlt : μ < #X := hX ▸ Order.lt_succ μ
      refine ⟨_, attach G' X, six_le_egirth_attach (six_le_egirth_disjUnion fun c => hG _ (hT c)),
        fun f => ?_⟩
      by_contra hf
      push Not at hf
      obtain ⟨x, g, hg⟩ := exists_copy f
        (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hlt)
        (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hlt)
        ((le_max_right _ _).trans_lt hlt) hreg
      let c : ι := ⟨f (.inl x), hf _⟩
      obtain ⟨v, hv⟩ := hno (T c) (hT c)
        ⟨fun v => g ⟨c, v⟩, fun h => g.map_adj ⟨h⟩⟩
      obtain ⟨h1, p, hp⟩ := hg ⟨c, v⟩
      exact hv ⟨hp ▸ hf (.inr p), h1⟩
  obtain ⟨V, G, hG, h⟩ := main Set.univ
  exact ⟨V, G, hG, ⟨fun f => (h f).elim fun v hv => hv trivial⟩⟩

end GirthCliqueFreeTargets

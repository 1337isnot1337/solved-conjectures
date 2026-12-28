/-
Rainbow rectangles in proper edge-colorings of `K_{m,2m}`.

Cho, Cummings, Defant and Sonneborn (arXiv:1412.3066v3, Section 3) ask for which positive
integers `m` every proper edge-coloring of `K_{m,2m}` contains a rainbow `K_{2,m}`.
This file proves that these are exactly `m = 1, 2, 3`, and that for every `m ≥ 4` there is an
avoiding proper coloring with `2m` colors, the least number any proper coloring can use
(`results/cho-rainbow-rectangles/PROOF.md`).

A proper edge-coloring is a coloring of the line graph; a rainbow `K_{2,m}` is a copy of
`K_{2,m}` in the host on whose edges the coloring is injective.  Both orientations of the copy
are therefore included.
-/
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ChoRainbowRectangles

open SimpleGraph Function

/-! ## Graphs and arrays -/

/-- The host graph `K_{m,2m}`. -/
abbrev host (m : ℕ) : SimpleGraph (Fin m ⊕ Fin (2 * m)) :=
  completeBipartiteGraph (Fin m) (Fin (2 * m))

/-- The graph `K_{2,m}`. -/
abbrev rect (m : ℕ) : SimpleGraph (Fin 2 ⊕ Fin m) :=
  completeBipartiteGraph (Fin 2) (Fin m)

/-- The coloring `C` of the edges of `K_{m,2m}` has a rainbow copy of `K_{2,m}`. -/
def HasRainbow {α : Type*} (m : ℕ) (C : (host m).edgeSet → α) : Prop :=
  ∃ f : (rect m).Copy (host m), Injective fun e : (rect m).edgeSet => C (f.toHom.mapEdgeSet e)

/-- The edge of a complete bipartite graph joining `v` on the left to `w` on the right. -/
def bipEdge {V W : Type*} (p : V × W) : (completeBipartiteGraph V W).edgeSet :=
  ⟨s(Sum.inl p.1, Sum.inr p.2), by simp⟩

lemma bipEdge_bijective (V W : Type*) : Bijective (bipEdge (V := V) (W := W)) := by
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h' := congrArg Subtype.val h
    simpa [bipEdge] using h'
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with a | b <;> rcases v with c | d <;> simp at he
      · exact ⟨(a, d), rfl⟩
      · exact ⟨(c, b), Subtype.ext Sym2.eq_swap⟩

/-- The array of colors of a coloring: rows are the `m` vertices, columns the `2m` vertices. -/
def toArray {α : Type*} {m : ℕ} (C : (host m).edgeSet → α) (i : Fin m) (j : Fin (2 * m)) : α :=
  C (bipEdge (i, j))

/-- Properness of an array: each row and each column has distinct entries. -/
def Latin {ρ κ α : Type*} (A : ρ → κ → α) : Prop :=
  (∀ r, Injective (A r)) ∧ ∀ c, Injective fun r => A r c

/-- A rainbow rectangle of an array: two rows and `m` columns, or all rows and two columns,
with pairwise distinct entries. -/
def ArrayRainbow {ρ κ α : Type*} (m : ℕ) (A : ρ → κ → α) : Prop :=
  (∃ r₁ r₂, r₁ ≠ r₂ ∧ ∃ cols : Fin m → κ,
      Injective fun p : Fin 2 × Fin m => A (![r₁, r₂] p.1) (cols p.2)) ∨
    ∃ c₁ c₂, c₁ ≠ c₂ ∧ Injective fun p : ρ × Fin 2 => A p.1 (![c₁, c₂] p.2)

lemma adj_bipEdge {m : ℕ} (p q : Fin m × Fin (2 * m)) :
    (host m).lineGraph.Adj (bipEdge p) (bipEdge q) ↔ p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2) := by
  rw [lineGraph_adj_iff_exists, (bipEdge_bijective _ _).1.ne_iff]
  refine and_congr_right fun _ => ?_
  simp [bipEdge]

/-- The array of a proper edge-coloring is Latin. -/
lemma latin_toArray {α : Type*} {m : ℕ} (C : (host m).lineGraph.Coloring α) :
    Latin (toArray C) := by
  constructor
  · intro i j j' h
    by_contra hne
    exact C.valid ((adj_bipEdge (i, j) (i, j')).2 ⟨by simpa using hne, Or.inl rfl⟩) h
  · intro j i i' h
    by_contra hne
    exact C.valid ((adj_bipEdge (i, j) (i', j)).2 ⟨by simpa using hne, Or.inr rfl⟩) h

/-- Every Latin array is the array of a proper edge-coloring. -/
lemma exists_coloring_of_latin {α : Type*} {m : ℕ} {A : Fin m → Fin (2 * m) → α} (hA : Latin A) :
    ∃ C : (host m).lineGraph.Coloring α, toArray C = A := by
  let E := Equiv.ofBijective _ (bipEdge_bijective (Fin m) (Fin (2 * m)))
  have hE : ∀ p, E.symm (bipEdge p) = p := fun p => E.symm_apply_apply p
  refine ⟨Coloring.mk (fun e => A (E.symm e).1 (E.symm e).2) ?_, ?_⟩
  · intro e e' hadj h
    obtain ⟨p, rfl⟩ := (bipEdge_bijective _ _).2 e
    obtain ⟨q, rfl⟩ := (bipEdge_bijective _ _).2 e'
    rw [adj_bipEdge] at hadj
    simp only [hE] at h
    obtain ⟨hne, h1 | h2⟩ := hadj
    · rw [← h1] at h
      exact hne (Prod.ext h1 (hA.1 _ h))
    · rw [← h2] at h
      exact hne (Prod.ext (hA.2 _ h) h2)
  · funext i j
    change A (E.symm (bipEdge (i, j))).1 (E.symm (bipEdge (i, j))).2 = A i j
    rw [hE]

/-- A rainbow `K_{2,m}` in the graph sense is the same as a rainbow rectangle of the array,
in one of the two orientations. -/
theorem hasRainbow_iff_arrayRainbow {α : Type*} {m : ℕ} (hm : 1 ≤ m)
    (C : (host m).edgeSet → α) : HasRainbow m C ↔ ArrayRainbow m (toArray C) := by
  -- injectivity on the edges of `K_{2,m}` is injectivity on pairs of vertices
  have key : ∀ f : (rect m).Copy (host m),
      (Injective fun e : (rect m).edgeSet => C (f.toHom.mapEdgeSet e)) ↔
        Injective fun p : Fin 2 × Fin m => C (f.toHom.mapEdgeSet (bipEdge p)) := by
    intro f
    exact ⟨fun h => h.comp (bipEdge_bijective _ _).1,
      fun h => Injective.of_comp_right h (bipEdge_bijective _ _).2⟩
  have mapE : ∀ (f : (rect m).Copy (host m)) (p : Fin 2 × Fin m) (q : Fin m × Fin (2 * m)),
      s(f.toHom (Sum.inl p.1), f.toHom (Sum.inr p.2)) = s(Sum.inl q.1, Sum.inr q.2) →
      C (f.toHom.mapEdgeSet (bipEdge p)) = toArray C q.1 q.2 := by
    intro f p q h
    exact congrArg C (Subtype.ext h)
  constructor
  · rintro ⟨f, hf⟩
    rw [key] at hf
    have hinj : Injective f.toHom := f.injective'
    have adj : ∀ (a : Fin 2) (b : Fin m),
        (host m).Adj (f.toHom (Sum.inl a)) (f.toHom (Sum.inr b)) :=
      fun a b => f.toHom.map_adj (by simp)
    rcases h0 : f.toHom (Sum.inl 0) with r | c
    · have hcol : ∀ b : Fin m, ∃ c, f.toHom (Sum.inr b) = Sum.inr c := by
        intro b
        have h := adj 0 b
        rw [h0] at h
        rcases hb : f.toHom (Sum.inr b) with x | y
        · rw [hb] at h; simp at h
        · exact ⟨y, rfl⟩
      choose col hcol using hcol
      have hrow : ∀ a : Fin 2, ∃ r, f.toHom (Sum.inl a) = Sum.inl r := by
        intro a
        have h := adj a ⟨0, hm⟩
        rw [hcol] at h
        rcases ha : f.toHom (Sum.inl a) with x | y
        · exact ⟨x, rfl⟩
        · rw [ha] at h; simp at h
      choose row hrow using hrow
      have rowinj : Injective row := by
        intro a a' h
        exact Sum.inl_injective (hinj (by rw [hrow, hrow, h]))
      refine Or.inl ⟨row 0, row 1, rowinj.ne (by decide), col, ?_⟩
      have h2 : ∀ a : Fin 2, ![row 0, row 1] a = row a := by
        intro a; fin_cases a <;> rfl
      have e : (fun p : Fin 2 × Fin m => toArray C (![row 0, row 1] p.1) (col p.2))
          = fun p => C (f.toHom.mapEdgeSet (bipEdge p)) := by
        funext p
        rw [h2]
        exact (mapE f p (row p.1, col p.2) (by rw [hrow, hcol])).symm
      rw [e]; exact hf
    · have hrow : ∀ b : Fin m, ∃ r, f.toHom (Sum.inr b) = Sum.inl r := by
        intro b
        have h := adj 0 b
        rw [h0] at h
        rcases hb : f.toHom (Sum.inr b) with x | y
        · exact ⟨x, rfl⟩
        · rw [hb] at h; simp at h
      choose row hrow using hrow
      have hcol : ∀ a : Fin 2, ∃ c, f.toHom (Sum.inl a) = Sum.inr c := by
        intro a
        have h := adj a ⟨0, hm⟩
        rw [hrow] at h
        rcases ha : f.toHom (Sum.inl a) with x | y
        · rw [ha] at h; simp at h
        · exact ⟨y, rfl⟩
      choose col hcol using hcol
      have colinj : Injective col := by
        intro a a' h
        exact Sum.inl_injective (hinj (by rw [hcol, hcol, h]))
      have rowinj : Injective row := by
        intro b b' h
        exact Sum.inr_injective (hinj (by rw [hrow, hrow, h]))
      let R := Equiv.ofBijective row (Finite.injective_iff_bijective.1 rowinj)
      refine Or.inr ⟨col 0, col 1, colinj.ne (by decide), ?_⟩
      have h2 : ∀ a : Fin 2, ![col 0, col 1] a = col a := by
        intro a; fin_cases a <;> rfl
      have e : (fun p : Fin m × Fin 2 => toArray C p.1 (![col 0, col 1] p.2))
          = (fun p => C (f.toHom.mapEdgeSet (bipEdge p))) ∘ fun p => (p.2, R.symm p.1) := by
        funext p
        have hR : row (R.symm p.1) = p.1 := R.apply_symm_apply p.1
        rw [h2]
        refine (mapE f (p.2, R.symm p.1) (p.1, col p.2) ?_).symm
        rw [hrow, hcol, hR]
        exact Sym2.eq_swap
      rw [e]
      refine hf.comp ?_
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (R.symm.injective h.2) h.1
  · rintro (⟨r₁, r₂, hr, cols, h⟩ | ⟨c₁, c₂, hc, h⟩)
    · have rowinj : Injective ![r₁, r₂] := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp at hab ⊢
        · exact hr hab
        · exact hr hab.symm
      have colinj : Injective cols := by
        intro a b hab
        have : ((0 : Fin 2), a) = (0, b) := h (by simp [hab])
        exact congrArg Prod.snd this
      let f : (rect m).Copy (host m) :=
        ⟨⟨Sum.map ![r₁, r₂] cols, by rintro (a | a) (b | b) hab <;> simp at hab ⊢⟩,
          rowinj.sumMap colinj⟩
      refine ⟨f, (key f).2 ?_⟩
      have e : (fun p => C (f.toHom.mapEdgeSet (bipEdge p)))
          = fun p : Fin 2 × Fin m => toArray C (![r₁, r₂] p.1) (cols p.2) := by
        funext p
        exact mapE f p (![r₁, r₂] p.1, cols p.2) rfl
      rw [e]; exact h
    · have colinj : Injective ![c₁, c₂] := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp at hab ⊢
        · exact hc hab
        · exact hc hab.symm
      let f : (rect m).Copy (host m) :=
        ⟨⟨Sum.elim (fun a => Sum.inr (![c₁, c₂] a)) Sum.inl,
          by rintro (a | a) (b | b) hab <;> simp at hab ⊢⟩, by
            refine Injective.sumElim (Sum.inr_injective.comp colinj) Sum.inl_injective ?_
            intro a b; exact Sum.inr_ne_inl⟩
      refine ⟨f, (key f).2 ?_⟩
      have e : (fun p => C (f.toHom.mapEdgeSet (bipEdge p)))
          = (fun p : Fin m × Fin 2 => toArray C p.1 (![c₁, c₂] p.2)) ∘ Prod.swap := by
        funext p
        exact mapE f p (p.2, ![c₁, c₂] p.1) Sym2.eq_swap
      rw [e]; exact h.comp Prod.swap_injective

/-- With distinct entries in each column, two columns fail to give a rainbow rectangle exactly
when they have a symbol in common. -/
lemma not_columns_rainbow_iff {ρ κ α : Type*} {A : ρ → κ → α}
    (hA : ∀ c, Injective fun r => A r c) (c₁ c₂ : κ) :
    (¬ Injective fun p : ρ × Fin 2 => A p.1 (![c₁, c₂] p.2)) ↔ ∃ r r', A r c₁ = A r' c₂ := by
  constructor
  · intro h
    by_contra hcon
    apply h
    rintro ⟨r, a⟩ ⟨r', b⟩ hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · exact hA _ hab
    · exact hcon ⟨r, r', hab⟩
    · exact hcon ⟨r', r, hab.symm⟩
    · exact hA _ hab
  · rintro ⟨r, r', h⟩ hinj
    have : (r, (0 : Fin 2)) = (r', 1) := hinj (by simpa using h)
    simp at this

/-! ## The small widths -/

/-- Two rows and pairwise compatible columns give a rainbow rectangle. -/
lemma rows_rainbow {ρ κ α : Type*} {m : ℕ} {A : ρ → κ → α} (hA : Latin A) {r₁ r₂ : ρ}
    (hr : r₁ ≠ r₂) (cols : Fin m → κ) (hcols : Injective cols)
    (h : ∀ i j, i ≠ j → A r₁ (cols i) ≠ A r₂ (cols j)) : ArrayRainbow m A := by
  refine Or.inl ⟨r₁, r₂, hr, cols, ?_⟩
  have hd : ∀ i j, A r₁ (cols i) ≠ A r₂ (cols j) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact fun e => hr (hA.2 _ e)
    · exact h i j hij
  rintro ⟨a, i⟩ ⟨b, j⟩ e
  fin_cases a <;> fin_cases b <;> simp at e ⊢
  · exact hcols (hA.1 _ e)
  · exact hd _ _ e
  · exact hd _ _ e.symm
  · exact hcols (hA.1 _ e)

lemma rainbow_one {α : Type*} {A : Fin 1 → Fin (2 * 1) → α} (hA : Latin A) :
    ArrayRainbow 1 A := by
  refine Or.inr ⟨(0 : Fin 2), (1 : Fin 2), by decide, ?_⟩
  rintro ⟨r, a⟩ ⟨r', b⟩ h
  obtain rfl : r = r' := Subsingleton.elim _ _
  obtain rfl : r = 0 := Subsingleton.elim _ _
  have h2 : ∀ x : Fin 2, (![(0 : Fin 2), 1] x : Fin (2 * 1)) = x := by
    intro x; fin_cases x <;> rfl
  simp only [h2] at h
  exact Prod.ext rfl (hA.1 0 h)

lemma rainbow_two {α : Type*} {A : Fin 2 → Fin (2 * 2) → α} (hA : Latin A) :
    ArrayRainbow 2 A := by
  let x : Fin 4 → α := A 0
  let y : Fin 4 → α := A 1
  have hx : Injective x := hA.1 0
  have hy : Injective y := hA.1 1
  -- some column is compatible with column 0
  have : ∃ d : Fin 4, d ≠ 0 ∧ x 0 ≠ y d ∧ x d ≠ y 0 := by
    by_contra hcon
    have h : ∀ d : Fin 4, d ≠ 0 → x 0 = y d ∨ x d = y 0 := by
      intro d hd
      by_contra hc
      rw [not_or] at hc
      exact hcon ⟨d, hd, hc.1, hc.2⟩
    have ny : ∀ d e : Fin 4, d ≠ e → x 0 = y d → x 0 = y e → False :=
      fun d e hde h1 h2 => hde (hy (h1.symm.trans h2))
    have nx : ∀ d e : Fin 4, d ≠ e → x d = y 0 → x e = y 0 → False :=
      fun d e hde h1 h2 => hde (hx (h1.trans h2.symm))
    rcases h 1 (by decide) with h1 | h1 <;> rcases h 2 (by decide) with h2 | h2 <;>
      rcases h 3 (by decide) with h3 | h3
    all_goals first
      | exact ny 1 2 (by decide) h1 h2
      | exact ny 1 3 (by decide) h1 h3
      | exact ny 2 3 (by decide) h2 h3
      | exact nx 1 2 (by decide) h1 h2
      | exact nx 1 3 (by decide) h1 h3
      | exact nx 2 3 (by decide) h2 h3
  obtain ⟨d, hd, h1, h2⟩ := this
  refine rows_rainbow (r₁ := 0) (r₂ := 1) hA (by decide) ![(0 : Fin 4), d] ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h1
    · exact h2
    · exact absurd rfl hij

/-- Columns `c`, `d` share a symbol within the two rows `x`, `y`. -/
def Conflict {α : Type*} (x y : Fin 6 → α) (c d : Fin 6) : Prop :=
  x c = y d ∨ y c = x d

/-- A column conflicts with at most two other columns. -/
lemma conflict_degree {α : Type*} {x y : Fin 6 → α} (hx : Injective x) (hy : Injective y)
    {c d₁ d₂ d₃ : Fin 6} (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    (h1 : Conflict x y c d₁) (h2 : Conflict x y c d₂) (h3 : Conflict x y c d₃) : False := by
  have ny : ∀ d e : Fin 6, d ≠ e → x c = y d → x c = y e → False :=
    fun d e hde h1 h2 => hde (hy (h1.symm.trans h2))
  have nx : ∀ d e : Fin 6, d ≠ e → y c = x d → y c = x e → False :=
    fun d e hde h1 h2 => hde (hx (h1.symm.trans h2))
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  all_goals first
    | exact ny _ _ h12 h1 h2
    | exact ny _ _ h13 h1 h3
    | exact ny _ _ h23 h2 h3
    | exact nx _ _ h12 h1 h2
    | exact nx _ _ h13 h1 h3
    | exact nx _ _ h23 h2 h3

/-- Two rows with six columns: either three columns are pairwise compatible, or the columns
split into two triples so that two distinct columns conflict exactly when they lie in the same
triple (the pair graph is two triangles). -/
lemma two_triangles {α : Type*} {x y : Fin 6 → α} (hx : Injective x) (hy : Injective y) :
    (∃ a b c : Fin 6, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬ Conflict x y a b ∧ ¬ Conflict x y a c ∧ ¬ Conflict x y b c) ∨
    ∃ S : Finset (Fin 6), S.card = 3 ∧
      ∀ c d, c ≠ d → (Conflict x y c d ↔ (c ∈ S ↔ d ∈ S)) := by
  classical
  refine or_iff_not_imp_left.2 fun hno => ?_
  have tri : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → ¬ Conflict x y a b →
      ¬ Conflict x y a c → Conflict x y b c := by
    intro a b c hab hac hbc h1 h2
    by_contra h3
    exact hno ⟨a, b, c, hab, hac, hbc, h1, h2, h3⟩
  have symm : ∀ a b, Conflict x y a b → Conflict x y b a := by
    rintro a b (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  let N : Finset (Fin 6) := Finset.univ.filter fun d => d ≠ 0 ∧ ¬ Conflict x y 0 d
  have hN : 3 ≤ N.card := by
    let M : Finset (Fin 6) := Finset.univ.filter fun d => d ≠ 0 ∧ Conflict x y 0 d
    have hM : M.card ≤ 2 := by
      by_contra h
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 h)
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
      exact conflict_degree hx hy hab hac hbc ha.2 hb.2 hc.2
    have hcover : Finset.univ.erase (0 : Fin 6) ⊆ M ∪ N := by
      intro d hd
      have hd0 := Finset.ne_of_mem_erase hd
      by_cases h : Conflict x y 0 d
      · exact Finset.mem_union_left _ (by simp [M, hd0, h])
      · exact Finset.mem_union_right _ (by simp [N, hd0, h])
    have h5 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h5
    omega
  obtain ⟨S, hSN, hS⟩ := Finset.exists_subset_card_eq hN
  have hS0 : ∀ s ∈ S, s ≠ 0 ∧ ¬ Conflict x y 0 s := by
    intro s hs
    simpa [N] using hSN hs
  have inS : ∀ c d, c ∈ S → d ∈ S → c ≠ d → Conflict x y c d := by
    intro c d hc hd hcd
    exact tri 0 c d (hS0 c hc).1.symm (hS0 d hd).1.symm hcd (hS0 c hc).2 (hS0 d hd).2
  have cross : ∀ s t, s ∈ S → t ∉ S → ¬ Conflict x y s t := by
    intro s t hs ht hst
    have h2 : (S.erase s).card = 2 := by rw [Finset.card_erase_of_mem hs, hS]
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h2
    have ha : a ∈ S.erase s := by rw [he]; simp
    have hb : b ∈ S.erase s := by rw [he]; simp
    obtain ⟨has, haS⟩ := Finset.mem_erase.1 ha
    obtain ⟨hbs, hbS⟩ := Finset.mem_erase.1 hb
    exact conflict_degree hx hy (d₃ := t) hab (by rintro rfl; exact ht haS)
      (by rintro rfl; exact ht hbS)
      (inS s a hs haS has.symm) (inS s b hs hbS hbs.symm) hst
  refine ⟨S, hS, fun c d hcd => ?_⟩
  by_cases hc : c ∈ S <;> by_cases hd : d ∈ S
  · simp [hc, hd, inS c d hc hd hcd]
  · simp [hc, hd, cross c d hc hd]
  · have : ¬ Conflict x y c d := fun h => cross d c hd hc (symm _ _ h)
    simp [hc, hd, this]
  · have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨s, hs⟩ := hne
    have h := tri s c d (fun e => hc (e ▸ hs)) (fun e => hd (e ▸ hs)) hcd
      (cross s c hs hc) (cross s d hs hd)
    simp [hc, hd, h]

/-- In a triangle of the pair graph, the two rows carry the same symbols. -/
lemma triple_symbols {α : Type*} {x y : Fin 6 → α} (hx : Injective x) (hy : Injective y)
    {S : Finset (Fin 6)} (hS : S.card = 3)
    (h : ∀ c d, c ≠ d → (Conflict x y c d ↔ (c ∈ S ↔ d ∈ S))) {c : Fin 6} (hc : c ∈ S) :
    (∃ d ∈ S, y d = x c) ∧ ∃ d ∈ S, x d = y c := by
  have h2 : (S.erase c).card = 2 := by rw [Finset.card_erase_of_mem hc, hS]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h2
  have ha : a ∈ S.erase c := by rw [he]; simp
  have hb : b ∈ S.erase c := by rw [he]; simp
  obtain ⟨hac, haS⟩ := Finset.mem_erase.1 ha
  obtain ⟨hbc, hbS⟩ := Finset.mem_erase.1 hb
  have h1 : Conflict x y c a := (h c a hac.symm).2 (by simp [hc, haS])
  have h3 : Conflict x y c b := (h c b hbc.symm).2 (by simp [hc, hbS])
  rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3
  · exact absurd (hy (h1.symm.trans h3)) hab
  · exact ⟨⟨a, haS, h1.symm⟩, ⟨b, hbS, h3.symm⟩⟩
  · exact ⟨⟨b, hbS, h3.symm⟩, ⟨a, haS, h1.symm⟩⟩
  · exact absurd (hx (h1.symm.trans h3)) hab

lemma rainbow_three {α : Type*} {A : Fin 3 → Fin (2 * 3) → α} (hA : Latin A) :
    ArrayRainbow 3 A := by
  by_contra hno
  let x : Fin 6 → α := A 0
  let y : Fin 6 → α := A 1
  let z : Fin 6 → α := A 2
  have hx : Injective x := hA.1 0
  have hy : Injective y := hA.1 1
  have hz : Injective z := hA.1 2
  have triple : ∀ (r₁ r₂ : Fin 3), r₁ ≠ r₂ → ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      (∀ d ∈ [a, b, c], ∀ e ∈ [a, b, c], d ≠ e → A r₁ d ≠ A r₂ e) → False := by
    intro r₁ r₂ hr a b c hab hac hbc h
    have hinj : Injective ![a, b, c] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    have hmem : ∀ i, (![a, b, c] i : Fin 6) ∈ [a, b, c] := by
      intro i; fin_cases i <;> simp
    exact hno (rows_rainbow hA hr ![a, b, c] hinj
      fun i j hij => h _ (hmem i) _ (hmem j) (hinj.ne hij))
  have split : ∀ (r₁ r₂ : Fin 3), r₁ ≠ r₂ → ∃ S : Finset (Fin 6), S.card = 3 ∧
      ∀ c d, c ≠ d → (Conflict (A r₁) (A r₂) c d ↔ (c ∈ S ↔ d ∈ S)) := by
    intro r₁ r₂ hr
    rcases two_triangles (hA.1 r₁) (hA.1 r₂) with ⟨a, b, c, hab, hac, hbc, h1, h2, h3⟩ | h
    · refine (triple r₁ r₂ hr a b c hab hac hbc ?_).elim
      simp only [Conflict, not_or] at h1 h2 h3
      intro d hd e he hde
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd he
      rcases hd with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hde
        | exact h1.1
        | exact h2.1
        | exact h3.1
        | exact Ne.symm h1.2
        | exact Ne.symm h2.2
        | exact Ne.symm h3.2
    · exact h
  obtain ⟨S, hS, hxy⟩ := split 0 1 (by decide)
  obtain ⟨U, hU, hxz⟩ := split 0 2 (by decide)
  have hUc : Uᶜ.card = 3 := by rw [Finset.card_compl, hU]; rfl
  have hxz' : ∀ c d, c ≠ d → (Conflict x z c d ↔ (c ∈ Uᶜ ↔ d ∈ Uᶜ)) := by
    intro c d hcd
    rw [Finset.mem_compl, Finset.mem_compl, not_iff_not]
    exact hxz c d hcd
  -- the third row uses the same six symbols
  have hg : ∀ c, ∃ e, x e = z c := by
    intro c
    by_cases hc : c ∈ U
    · obtain ⟨_, e, _, he⟩ := triple_symbols hx hz hU hxz hc
      exact ⟨e, he⟩
    · obtain ⟨_, e, _, he⟩ := triple_symbols hx hz hUc hxz' (Finset.mem_compl.2 hc)
      exact ⟨e, he⟩
  choose g hg using hg
  have ginj : Injective g := by
    intro a b h
    exact hz (by rw [← hg a, ← hg b, h])
  by_cases hex : ∃ c ∈ S, g c ∈ S
  · obtain ⟨c, hc, hgc⟩ := hex
    have : ∃ d, d ∉ S ∧ g d ∉ S := by
      by_contra hcon
      have hmap : (insert c Sᶜ).image g ⊆ S := by
        intro e he
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact hgc
        · by_contra h
          exact hcon ⟨d, Finset.mem_compl.1 hd, h⟩
      have := Finset.card_le_card hmap
      rw [Finset.card_image_of_injective _ ginj,
        Finset.card_insert_of_notMem (by simpa using hc), Finset.card_compl, hS] at this
      simp at this
    obtain ⟨d, hd, hgd⟩ := this
    have hcd : c ≠ d := fun h => hd (h ▸ hc)
    refine hno (Or.inr ⟨c, d, hcd, ?_⟩)
    by_contra hbad
    obtain ⟨r, r', hrr⟩ := (not_columns_rainbow_iff (A := A) hA.2 c d).1 hbad
    have inS : ∀ r : Fin 3, ∃ e ∈ S, A r c = x e := by
      intro r
      fin_cases r
      · exact ⟨c, hc, rfl⟩
      · obtain ⟨_, e, he, h⟩ := triple_symbols hx hy hS hxy hc
        exact ⟨e, he, h.symm⟩
      · exact ⟨g c, hgc, (hg c).symm⟩
    have hSc : Sᶜ.card = 3 := by rw [Finset.card_compl, hS]; rfl
    have hxy' : ∀ a b, a ≠ b → (Conflict x y a b ↔ (a ∈ Sᶜ ↔ b ∈ Sᶜ)) := by
      intro a b hab
      rw [Finset.mem_compl, Finset.mem_compl, not_iff_not]
      exact hxy a b hab
    have outS : ∀ r : Fin 3, ∃ e ∉ S, A r d = x e := by
      intro r
      fin_cases r
      · exact ⟨d, hd, rfl⟩
      · obtain ⟨_, e, he, h⟩ := triple_symbols hx hy hSc hxy' (Finset.mem_compl.2 hd)
        exact ⟨e, Finset.mem_compl.1 he, h.symm⟩
      · exact ⟨g d, hgd, (hg d).symm⟩
    obtain ⟨e, he, h1⟩ := inS r
    obtain ⟨e', he', h2⟩ := outS r'
    exact he' (hx (h1.symm.trans (hrr.trans h2)) ▸ he)
  · obtain ⟨a, b, c, hab, hac, hbc, hSabc⟩ := Finset.card_eq_three.1 hS
    refine triple 0 2 (by decide) a b c hab hac hbc ?_
    intro d hd e he _ h
    have hdS : d ∈ S := by rw [hSabc]; simpa using hd
    have heS : e ∈ S := by rw [hSabc]; simpa using he
    have h' : x d = x (g e) := h.trans (hg e).symm
    exact hex ⟨e, heS, hx h' ▸ hdS⟩

/-! ## Avoiding arrays -/

/-- The parity obstruction: a set of symbols of odd size which every column meets in both rows
or in neither rules out a rainbow rectangle on these two rows. -/
lemma no_rows_rainbow {κ α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hcard : Fintype.card α = 2 * m) (x y : κ → α) (Q : Finset α) (hQ : Odd Q.card)
    (h : ∀ c, x c ∈ Q ↔ y c ∈ Q) (cols : Fin m → κ) :
    ¬ Injective fun p : Fin 2 × Fin m => (![x, y] p.1) (cols p.2) := by
  intro hinj
  set f := fun p : Fin 2 × Fin m => (![x, y] p.1) (cols p.2) with hf
  have hbij : Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [hcard]⟩
  have h1 : (Finset.univ.filter fun p => f p ∈ Q).image f = Q := by
    ext a
    constructor
    · intro ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      exact (Finset.mem_filter.1 hp).2
    · intro ha
      obtain ⟨p, rfl⟩ := hbij.2 a
      exact Finset.mem_image_of_mem _ (by simp [ha])
  have h2 : (Finset.univ.filter fun p => f p ∈ Q)
      = Finset.univ ×ˢ (Finset.univ.filter fun k => x (cols k) ∈ Q) := by
    ext ⟨a, k⟩
    fin_cases a <;> simp [hf, h]
  have h3 := congrArg Finset.card h1
  rw [Finset.card_image_of_injective _ hinj, h2, Finset.card_product] at h3
  rw [← h3] at hQ
  simp [Nat.odd_mul] at hQ
  exact absurd hQ.1 (by decide)

section Construction

variable (p t : ℕ) (σ : Fin t → Equiv.Perm (Fin (2 * t)))

/-- The construction.  Rows are `O_x` (`x : ZMod p`) and `S_s` (`s : Fin t`); columns are
`L_i`, `R_j` (`i j : ZMod p`) and `E_h` (`h : Fin (2t)`); symbols are `A_i`, `B_j`
(`i j : ZMod p`) and `D_h` (`h : Fin (2t)`), each in the order listed. -/
noncomputable def arr :
    ZMod p ⊕ Fin t → ZMod p ⊕ ZMod p ⊕ Fin (2 * t) → ZMod p ⊕ ZMod p ⊕ Fin (2 * t)
  | .inl x, .inl i => .inl (x + i)
  | .inl x, .inr (.inl j) =>
      if h : ∃ h : Fin (2 * t), j = 2 * x + (h.val : ZMod p) then .inr (.inr h.choose)
      else .inr (.inl (j - x))
  | .inl x, .inr (.inr h) => .inr (.inl (x + (h.val : ZMod p)))
  | .inr s, .inl i => .inr (.inl (i + (s.val : ZMod p)))
  | .inr s, .inr (.inl j) => .inl (j - (s.val : ZMod p))
  | .inr s, .inr (.inr h) => .inr (.inr (σ s h))

variable {p t}

lemma cast_inj {a b : ℕ} (ha : a < p) (hb : b < p) (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

lemma finCast_injective {n : ℕ} (hn : n ≤ p) :
    Injective fun h : Fin n => (h.val : ZMod p) := by
  intro a b h
  exact Fin.val_injective (cast_inj (by omega) (by omega) h)

lemma arr_R_special (h2t : 2 * t ≤ p) (x : ZMod p) (h : Fin (2 * t)) :
    arr p t σ (.inl x) (.inr (.inl (2 * x + (h.val : ZMod p)))) = .inr (.inr h) := by
  have hex : ∃ h' : Fin (2 * t),
      2 * x + (h.val : ZMod p) = 2 * x + (h'.val : ZMod p) := ⟨h, rfl⟩
  have : hex.choose = h :=
    (finCast_injective (p := p) h2t (add_left_cancel hex.choose_spec)).symm
  simp only [arr, dite_eq_left hex, this]

/-- The entry of `O_x` in column `R_j` is either `D_h` with `j = 2x + h`, or `B_{j-x}`. -/
lemma arr_R_cases (x j : ZMod p) :
    (∃ h : Fin (2 * t), j = 2 * x + (h.val : ZMod p) ∧
      arr p t σ (.inl x) (.inr (.inl j)) = .inr (.inr h)) ∨
    ((¬ ∃ h : Fin (2 * t), j = 2 * x + (h.val : ZMod p)) ∧
      arr p t σ (.inl x) (.inr (.inl j)) = .inr (.inl (j - x))) := by
  by_cases h : ∃ h : Fin (2 * t), j = 2 * x + (h.val : ZMod p)
  · exact Or.inl ⟨h.choose, h.choose_spec, by simp only [arr, dite_eq_left h]⟩
  · exact Or.inr ⟨h, by simp only [arr, dite_eq_right h]⟩

lemma two_cancel (hp : Odd p) {a b : ZMod p} (h : 2 * a = 2 * b) : a = b := by
  have u : IsUnit ((2 : ℕ) : ZMod p) :=
    (ZMod.isUnit_iff_coprime 2 p).2 (Nat.coprime_two_left.2 hp)
  exact u.mul_left_cancel (by exact_mod_cast h)

/-- Each row of the construction lists distinct symbols. -/
lemma arr_row_injective (h2t : 2 * t ≤ p) (r : ZMod p ⊕ Fin t) : Injective (arr p t σ r) := by
  rcases r with x | s
  · have mix : ∀ j (h : Fin (2 * t)),
        arr p t σ (.inl x) (.inr (.inl j)) ≠ arr p t σ (.inl x) (.inr (.inr h)) := by
      intro j h e
      rcases arr_R_cases σ x j with ⟨h', _, e'⟩ | ⟨hn, e'⟩
      · rw [e'] at e; simp [arr] at e
      · rw [e'] at e
        simp only [arr, Sum.inr.injEq, Sum.inl.injEq] at e
        exact hn ⟨h, by linear_combination e⟩
    have LR : ∀ i j, arr p t σ (.inl x) (.inl i) ≠ arr p t σ (.inl x) (.inr (.inl j)) := by
      intro i j e
      rcases arr_R_cases σ x j with ⟨h', _, e'⟩ | ⟨_, e'⟩ <;> rw [e'] at e <;> simp [arr] at e
    rintro (i | j | h) (i' | j' | h') e
    · simp [arr] at e; simp [e]
    · exact absurd e (LR _ _)
    · simp [arr] at e
    · exact absurd e.symm (LR _ _)
    · rcases arr_R_cases σ x j with ⟨k, hj, ek⟩ | ⟨_, ek⟩ <;>
        rcases arr_R_cases σ x j' with ⟨k', hj', ek'⟩ | ⟨_, ek'⟩ <;>
        rw [ek, ek'] at e <;> simp at e
      · subst e; rw [hj, hj']
      · rw [e]
    · exact absurd e (mix _ _)
    · simp [arr] at e
    · exact absurd e.symm (mix _ _)
    · simp only [arr, Sum.inr.injEq, Sum.inl.injEq] at e
      rw [finCast_injective h2t (add_left_cancel e)]
  · rintro (i | j | h) (i' | j' | h') e <;> simp [arr] at e <;> simp [e]

/-- Each column of the construction lists distinct symbols. -/
lemma arr_column_injective (hp : Odd p) (h2t : 2 * t ≤ p)
    (hdist : ∀ h, Injective fun s => σ s h) (c : ZMod p ⊕ ZMod p ⊕ Fin (2 * t)) :
    Injective fun r => arr p t σ r c := by
  have htp : t ≤ p := by omega
  rcases c with i | j | h
  · rintro (x | s) (x' | s') e <;> simp [arr] at e
    · rw [e]
    · rw [finCast_injective htp e]
  · have mix : ∀ (x : ZMod p) (s : Fin t),
        arr p t σ (.inl x) (.inr (.inl j)) ≠ arr p t σ (.inr s) (.inr (.inl j)) := by
      intro x s e
      rcases arr_R_cases σ x j with ⟨k, _, ek⟩ | ⟨_, ek⟩ <;> rw [ek] at e <;> simp [arr] at e
    rintro (x | s) (x' | s') e <;> dsimp only at e
    · rcases arr_R_cases σ x j with ⟨k, hj, ek⟩ | ⟨_, ek⟩ <;>
        rcases arr_R_cases σ x' j with ⟨k', hj', ek'⟩ | ⟨_, ek'⟩ <;>
        rw [ek, ek'] at e <;> simp at e
      · subst e
        rw [two_cancel hp (add_right_cancel (hj.symm.trans hj'))]
      · rw [e]
    · exact absurd e (mix _ _)
    · exact absurd e.symm (mix _ _)
    · simp only [arr, Sum.inl.injEq] at e
      rw [finCast_injective htp (sub_right_injective e)]
  · rintro (x | s) (x' | s') e <;> simp [arr] at e
    · rw [e]
    · rw [hdist h e]

/-- The construction is a proper coloring. -/
lemma arr_latin (hp : Odd p) (h2t : 2 * t ≤ p) (hdist : ∀ h, Injective fun s => σ s h) :
    Latin (arr p t σ) :=
  ⟨arr_row_injective σ h2t, arr_column_injective σ hp h2t hdist⟩

/-- Every two columns of the construction share a symbol. -/
lemma arr_columns_meet (hp : Odd p) (ht : 1 ≤ t) (h2t : 2 * t ≤ p)
    (c d : ZMod p ⊕ ZMod p ⊕ Fin (2 * t)) : ∃ r r', arr p t σ r c = arr p t σ r' d := by
  let s : Fin t := ⟨0, ht⟩
  let h0 : Fin (2 * t) := ⟨0, by omega⟩
  obtain ⟨half, hhalf⟩ : ∃ half : ZMod p → ZMod p, ∀ j, 2 * half j = j := by
    have u : IsUnit ((2 : ℕ) : ZMod p) :=
      (ZMod.isUnit_iff_coprime 2 p).2 (Nat.coprime_two_left.2 hp)
    obtain ⟨v, hv⟩ := u.exists_right_inv
    refine ⟨fun j => v * j, fun j => ?_⟩
    rw [← mul_assoc]
    push_cast at hv
    rw [hv, one_mul]
  -- every column `R_j` contains every `D_h`
  have RD : ∀ (j : ZMod p) (h : Fin (2 * t)),
      ∃ r, arr p t σ r (.inr (.inl j)) = .inr (.inr h) := by
    intro j h
    refine ⟨.inl (half (j - (h.val : ZMod p))), ?_⟩
    have e : j = 2 * half (j - (h.val : ZMod p)) + (h.val : ZMod p) := by rw [hhalf]; ring
    have := arr_R_special σ h2t (half (j - (h.val : ZMod p))) h
    rwa [← e] at this
  have LR : ∀ i j : ZMod p, ∃ r r', arr p t σ r (.inl i) = arr p t σ r' (.inr (.inl j)) := by
    intro i j
    refine ⟨.inl (j - (s.val : ZMod p) - i), .inr s, ?_⟩
    simp [arr]
  have LE : ∀ (i : ZMod p) (h : Fin (2 * t)),
      ∃ r r', arr p t σ r (.inl i) = arr p t σ r' (.inr (.inr h)) := by
    intro i h
    refine ⟨.inr s, .inl (i + (s.val : ZMod p) - (h.val : ZMod p)), ?_⟩
    simp [arr]
  have RE : ∀ (j : ZMod p) (h : Fin (2 * t)),
      ∃ r r', arr p t σ r (.inr (.inl j)) = arr p t σ r' (.inr (.inr h)) := by
    intro j h
    obtain ⟨r, hr⟩ := RD j (σ s h)
    exact ⟨r, .inr s, hr.trans rfl⟩
  have swap : ∀ c d, (∃ r r', arr p t σ r c = arr p t σ r' d) →
      ∃ r r', arr p t σ r d = arr p t σ r' c := by
    rintro c d ⟨r, r', e⟩
    exact ⟨r', r, e.symm⟩
  rcases c with i | j | h <;> rcases d with i' | j' | h'
  · refine ⟨.inl 0, .inl (i - i'), ?_⟩
    simp [arr]
  · exact LR _ _
  · exact LE _ _
  · exact swap _ _ (LR _ _)
  · obtain ⟨r, hr⟩ := RD j h0
    obtain ⟨r', hr'⟩ := RD j' h0
    exact ⟨r, r', hr.trans hr'.symm⟩
  · exact RE _ _
  · exact swap _ _ (LE _ _)
  · exact swap _ _ (RE _ _)
  · refine ⟨.inl 0, .inl ((h.val : ZMod p) - (h'.val : ZMod p)), ?_⟩
    simp [arr]

/-- No two rows of the construction carry a rainbow rectangle. -/
lemma arr_rows [NeZero p] (hp : Odd p) (h2t : 2 * t ≤ p) (hfix : ∀ s, ∃ h, σ s h = h)
    (r₁ r₂ : ZMod p ⊕ Fin t) (hr : r₁ ≠ r₂) :
    ∃ Q : Finset (ZMod p ⊕ ZMod p ⊕ Fin (2 * t)), Odd Q.card ∧
      ∀ c, arr p t σ r₁ c ∈ Q ↔ arr p t σ r₂ c ∈ Q := by
  classical
  let A : Finset (ZMod p ⊕ ZMod p ⊕ Fin (2 * t)) := Finset.univ.image Sum.inl
  have hA : Odd A.card := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, ZMod.card]
    exact hp
  have OA : ∀ (x : ZMod p) c, arr p t σ (.inl x) c ∈ A ↔ ∃ i, c = .inl i := by
    intro x c
    rcases c with i | j | h
    · simp [A, arr]
    · rcases arr_R_cases σ x j with ⟨k, _, ek⟩ | ⟨_, ek⟩ <;> rw [ek] <;> simp [A]
    · simp [A, arr]
  have SA : ∀ (s : Fin t) c, arr p t σ (.inr s) c ∈ A ↔ ∃ j, c = .inr (.inl j) := by
    intro s c
    rcases c with i | j | h <;> simp [A, arr]
  have mixed : ∀ (x : ZMod p) (s : Fin t),
      ∃ Q : Finset (ZMod p ⊕ ZMod p ⊕ Fin (2 * t)), Odd Q.card ∧
        ∀ c, arr p t σ (.inl x) c ∈ Q ↔ arr p t σ (.inr s) c ∈ Q := by
    intro x s
    obtain ⟨h, hh⟩ := hfix s
    let b : ZMod p := x + (h.val : ZMod p)
    let a : ZMod p := 2 * x + (h.val : ZMod p) - (s.val : ZMod p)
    refine ⟨{.inr (.inl b), .inl a, .inr (.inr h)}, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
      decide
    · rintro (i | j | h')
      · have e1 : x + i = a ↔ i + (s.val : ZMod p) = b := by
          constructor <;> intro e <;> simp only [a, b] at e ⊢ <;> linear_combination e
        simp [arr, e1]
      · have e2 : j - (s.val : ZMod p) = a ↔ j = 2 * x + (h.val : ZMod p) :=
          sub_left_inj
        rcases arr_R_cases σ x j with ⟨k, hj, ek⟩ | ⟨hn, ek⟩
        · have e3 : k = h ↔ j = 2 * x + (h.val : ZMod p) := by
            constructor
            · rintro rfl; exact hj
            · intro e
              exact finCast_injective (p := p) h2t (add_left_cancel (hj.symm.trans e))
          rw [ek]
          simp [arr, e2, e3]
        · have e4 : j ≠ 2 * x + (h.val : ZMod p) := fun e => hn ⟨h, e⟩
          have e5 : j - x ≠ b := by
            intro e
            exact e4 (by simp only [b] at e; linear_combination e)
          rw [ek]
          simp [arr, e2, e4, e5]
      · have e6 : x + (h'.val : ZMod p) = b ↔ h' = h :=
          ⟨fun e => finCast_injective (p := p) h2t (add_left_cancel e), fun e => by rw [e]⟩
        have e7 : σ s h' = h ↔ h' = h :=
          ⟨fun e => (σ s).injective (e.trans hh.symm), fun e => by rw [e, hh]⟩
        simp [arr, e6, e7]
  rcases r₁ with x | s <;> rcases r₂ with x' | s'
  · exact ⟨A, hA, fun c => (OA x c).trans (OA x' c).symm⟩
  · exact mixed x s'
  · obtain ⟨Q, hQ, h⟩ := mixed x' s
    exact ⟨Q, hQ, fun c => (h c).symm⟩
  · exact ⟨A, hA, fun c => (SA s c).trans (SA s' c).symm⟩

/-- The construction has no rainbow rectangle of width `p + t`, in either orientation. -/
theorem arr_not_rainbow [NeZero p] (hp : Odd p) (ht : 1 ≤ t) (h2t : 2 * t ≤ p)
    (hfix : ∀ s, ∃ h, σ s h = h) (hdist : ∀ h, Injective fun s => σ s h) :
    ¬ ArrayRainbow (p + t) (arr p t σ) := by
  rintro (⟨r₁, r₂, hr, cols, h⟩ | ⟨c₁, c₂, _, h⟩)
  · obtain ⟨Q, hQ, hc⟩ := arr_rows σ hp h2t hfix r₁ r₂ hr
    have hcard : Fintype.card (ZMod p ⊕ ZMod p ⊕ Fin (2 * t)) = 2 * (p + t) := by
      simp [ZMod.card]; ring
    refine no_rows_rainbow hcard _ _ Q hQ hc cols ?_
    have e : (fun q : Fin 2 × Fin (p + t) => (![arr p t σ r₁, arr p t σ r₂] q.1) (cols q.2))
        = fun q => arr p t σ (![r₁, r₂] q.1) (cols q.2) := by
      funext ⟨a, k⟩
      fin_cases a <;> rfl
    rw [e]; exact h
  · exact (not_columns_rainbow_iff (arr_column_injective σ hp h2t hdist) c₁ c₂).2
      (arr_columns_meet σ hp ht h2t c₁ c₂) h

end Construction

/-- Renaming rows, columns and symbols preserves properness and the absence of rainbow
rectangles. -/
lemma reindex_avoiding {ρ κ β : Type*} {m n k : ℕ} (A : ρ → κ → β) (hL : Latin A)
    (hR : ¬ ArrayRainbow m A) (e₁ : Fin m ≃ ρ) (e₂ : Fin n ≃ κ) (e₃ : β ≃ Fin k) :
    ∃ B : Fin m → Fin n → Fin k, Latin B ∧ ¬ ArrayRainbow m B := by
  refine ⟨fun i j => e₃ (A (e₁ i) (e₂ j)), ⟨fun i => ?_, fun j => ?_⟩, ?_⟩
  · exact e₃.injective.comp ((hL.1 _).comp e₂.injective)
  · exact e₃.injective.comp ((hL.2 _).comp e₁.injective)
  · rintro (⟨r₁, r₂, hr, cols, h⟩ | ⟨c₁, c₂, hc, h⟩) <;> apply hR
    · refine Or.inl ⟨e₁ r₁, e₁ r₂, e₁.injective.ne hr, fun i => e₂ (cols i), ?_⟩
      have e : (fun q : Fin 2 × Fin m => A (![e₁ r₁, e₁ r₂] q.1) (e₂ (cols q.2)))
          = e₃.symm ∘ fun q => e₃ (A (e₁ (![r₁, r₂] q.1)) (e₂ (cols q.2))) := by
        funext ⟨a, k⟩
        fin_cases a <;> simp
      rw [e]; exact e₃.symm.injective.comp h
    · refine Or.inr ⟨e₂ c₁, e₂ c₂, e₂.injective.ne hc, ?_⟩
      have e : (fun q : ρ × Fin 2 => A q.1 (![e₂ c₁, e₂ c₂] q.2))
          = (e₃.symm ∘ fun q : Fin m × Fin 2 => e₃ (A (e₁ q.1) (e₂ (![c₁, c₂] q.2))))
            ∘ Prod.map e₁.symm id := by
        funext ⟨r, a⟩
        fin_cases a <;> simp
      rw [e]
      exact (e₃.symm.injective.comp h).comp (e₁.symm.injective.prodMap injective_id)

/-- The construction gives an avoiding `m × 2m` array on `2m` symbols for `m = p + t`. -/
lemma avoiding_of_params {m p t : ℕ} [NeZero p] (hm : m = p + t) (hp : Odd p) (ht : 1 ≤ t)
    (h2t : 2 * t ≤ p) (σ : Fin t → Equiv.Perm (Fin (2 * t))) (hfix : ∀ s, ∃ h, σ s h = h)
    (hdist : ∀ h, Injective fun s => σ s h) :
    ∃ A : Fin m → Fin (2 * m) → Fin (2 * m), Latin A ∧ ¬ ArrayRainbow m A := by
  subst hm
  refine reindex_avoiding (arr p t σ) (arr_latin σ hp h2t hdist)
    (arr_not_rainbow σ hp ht h2t hfix hdist)
    (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm
    (Fintype.equivFinOfCardEq (by simp [ZMod.card]; ring)).symm
    (Fintype.equivFinOfCardEq (by simp [ZMod.card]; ring))

/-! ## Five rows -/

/-- The array for `m = 5`; rows `S_0, S_1, O_2, O_3, O_4`. -/
def five : Fin 5 → Fin 10 → Fin 10 :=
  ![![0, 6, 7, 8, 9, 5, 1, 2, 3, 4],
    ![8, 2, 5, 6, 7, 4, 0, 1, 9, 3],
    ![2, 3, 4, 0, 1, 7, 8, 9, 5, 6],
    ![3, 4, 0, 1, 2, 8, 9, 5, 6, 7],
    ![4, 0, 1, 2, 3, 9, 5, 6, 7, 8]]

/-- For two rows of `five`, the symbols on one cycle (that of `0`) of the permutation taking
the first row to the second. -/
def fiveCycle : Fin 5 → Fin 5 → Finset (Fin 10) :=
  ![![∅, {0, 1, 2, 6, 8}, {0, 1, 2, 8, 9}, {0, 3, 4, 6, 7}, {0, 2, 4, 6, 8}],
    ![{0, 1, 2, 6, 8}, ∅, {0, 2, 3, 6, 8}, {0, 1, 5, 6, 9}, {0, 1, 2, 5, 6}],
    ![{0, 1, 2, 8, 9}, {0, 2, 3, 6, 8}, ∅, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 4}],
    ![{0, 3, 4, 6, 7}, {0, 1, 5, 6, 9}, {0, 1, 2, 3, 4}, ∅, {0, 1, 2, 3, 4}],
    ![{0, 2, 4, 6, 8}, {0, 1, 2, 5, 6}, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 4}, ∅]]

lemma five_latin : Latin five := by
  unfold Latin Injective
  decide

lemma five_not_rainbow : ¬ ArrayRainbow 5 five := by
  rintro (⟨r₁, r₂, hr, cols, h⟩ | ⟨c₁, c₂, hc, h⟩)
  · have key : ∀ r s : Fin 5, r ≠ s → (fiveCycle r s).card = 5 ∧
        ∀ c, five r c ∈ fiveCycle r s ↔ five s c ∈ fiveCycle r s := by decide
    obtain ⟨hQ, hcl⟩ := key r₁ r₂ hr
    refine no_rows_rainbow (m := 5) (by simp) (five r₁) (five r₂) _ (by rw [hQ]; decide) hcl cols ?_
    have e : (fun q : Fin 2 × Fin 5 => (![five r₁, five r₂] q.1) (cols q.2))
        = fun q => five (![r₁, r₂] q.1) (cols q.2) := by
      funext ⟨a, k⟩
      fin_cases a <;> rfl
    rw [e]; exact h
  · have meet : ∀ c d : Fin 10, c ≠ d → ∃ r r', five r c = five r' d := by decide
    exact (not_columns_rainbow_iff five_latin.2 c₁ c₂).2 (meet c₁ c₂ hc) h

/-! ## The classification -/

/-- For every `m ≥ 4` there is a proper `m × 2m` array on `2m` symbols without a rainbow
rectangle in either orientation. -/
theorem exists_avoiding_array (m : ℕ) (hm : 4 ≤ m) :
    ∃ A : Fin m → Fin (2 * m) → Fin (2 * m), Latin A ∧ ¬ ArrayRainbow m A := by
  rcases Nat.even_or_odd m with he | ho
  · have : NeZero (m - 1) := ⟨by omega⟩
    refine avoiding_of_params (p := m - 1) (t := 1) (by omega) ?_ le_rfl (by omega)
      (fun _ => 1) (fun _ => ⟨0, rfl⟩) (fun _ => injective_of_subsingleton _)
    obtain ⟨k, hk⟩ := he
    exact ⟨k - 1, by omega⟩
  · rcases eq_or_ne m 5 with rfl | h5
    · exact ⟨five, five_latin, five_not_rainbow⟩
    · have : NeZero (m - 2) := ⟨by omega⟩
      obtain ⟨k, hk⟩ := ho
      have hk3 : 3 ≤ k := by omega
      refine avoiding_of_params (p := m - 2) (t := 2) (by omega) ⟨k - 1, by omega⟩ (by omega)
        (by omega) ![Equiv.swap (0 : Fin 4) 1, Equiv.swap (2 : Fin 4) 3] ?_ ?_
      · decide
      · unfold Injective
        decide

/-- A proper edge-coloring of `K_{m,2m}` uses at least `2m` colors. -/
theorem two_mul_le_colors {α : Type*} {m : ℕ} (hm : 1 ≤ m) (C : (host m).lineGraph.Coloring α) :
    Nonempty (Fin (2 * m) ↪ α) :=
  ⟨⟨toArray C ⟨0, hm⟩, (latin_toArray C).1 _⟩⟩

/-- For every `m ≥ 4` there is a proper edge-coloring of `K_{m,2m}` using exactly `2m` colors
with no rainbow `K_{2,m}`. -/
theorem exists_avoiding_coloring (m : ℕ) (hm : 4 ≤ m) :
    ∃ C : (host m).lineGraph.Coloring (Fin (2 * m)), Surjective C ∧ ¬ HasRainbow m C := by
  obtain ⟨A, hL, hR⟩ := exists_avoiding_array m hm
  obtain ⟨C, hC⟩ := exists_coloring_of_latin hL
  refine ⟨C, fun a => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.1 (hL.1 ⟨0, by omega⟩) a
    refine ⟨bipEdge (⟨0, by omega⟩, j), ?_⟩
    rw [← hj, ← hC]; rfl
  · rw [hasRainbow_iff_arrayRainbow (by omega), hC]
    exact hR

/-- Every proper edge-coloring of `K_{m,2m}` with `m ∈ {1, 2, 3}`, with any set of colors,
contains a rainbow `K_{2,m}`. -/
theorem hasRainbow_of_le_three {α : Type*} {m : ℕ} (hm : 1 ≤ m) (h3 : m ≤ 3)
    (C : (host m).lineGraph.Coloring α) : HasRainbow m C := by
  rw [hasRainbow_iff_arrayRainbow hm]
  have hL := latin_toArray C
  interval_cases m
  · exact rainbow_one hL
  · exact rainbow_two hL
  · exact rainbow_three hL

/-- **Classification.**  For a positive integer `m`, every proper edge-coloring of `K_{m,2m}`
(with an arbitrary type of colors) contains a rainbow `K_{2,m}` if and only if `m ≤ 3`. -/
theorem rainbow_forced_iff.{u} (m : ℕ) (hm : 1 ≤ m) :
    (∀ (α : Type u) (C : (host m).lineGraph.Coloring α), HasRainbow m C) ↔ m ≤ 3 := by
  constructor
  · intro h
    by_contra h4
    obtain ⟨C, _, hC⟩ := exists_avoiding_coloring m (by omega)
    let C' : (host m).lineGraph.Coloring (ULift.{u} (Fin (2 * m))) :=
      Coloring.mk (fun e => ULift.up (C e)) fun hadj he => C.valid hadj (ULift.up_injective he)
    obtain ⟨f, hf⟩ := h _ C'
    exact hC ⟨f, fun a b hab => hf (congrArg ULift.up hab)⟩
  · intro h3 α C
    exact hasRainbow_of_le_three hm h3 C

/-! ### The written claims about the five-row array -/

section Further

/-- The symbol which row `s` of `five` has in the column where row `r` has `a`. -/
def fiveNext (r s : Fin 5) (a : Fin 10) : Fin 10 :=
  five s (((List.finRange 10).find? fun c => five r c = a).getD 0)

lemma eq_fiveNext (r s : Fin 5) (π : Fin 10 → Fin 10) (hπ : ∀ c, π (five r c) = five s c) :
    π = fiveNext r s := by
  have h : ∀ (r : Fin 5) (a : Fin 10),
      five r (((List.finRange 10).find? fun c => five r c = a).getD 0) = a := by decide
  funext a
  conv_lhs => rw [← h r a]
  exact hπ _

/-- For a reserved row and an ordinary row the permutation moves every symbol and has fifth
iterate the identity: it consists of two cycles of length five. -/
theorem five_mixed_five_cycles (r s : Fin 5) (hr : r.val < 2) (hs : 2 ≤ s.val)
    (π : Fin 10 → Fin 10) (hπ : ∀ c, π (five r c) = five s c) :
    ∀ a, π a ≠ a ∧ π^[5] a = a := by
  have h : ∀ r s : Fin 5, r.val < 2 → 2 ≤ s.val →
      ∀ a, fiveNext r s a ≠ a ∧ (fiveNext r s)^[5] a = a := by decide
  rw [eq_fiveNext r s π hπ]
  exact h r s hr hs

/-- For the two reserved rows the permutation is `(0 8 6 2 1)(7 5 4 3 9)`. -/
theorem five_reserved_cycles (π : Fin 10 → Fin 10) (hπ : ∀ c, π (five 0 c) = five 1 c) :
    π 0 = 8 ∧ π 8 = 6 ∧ π 6 = 2 ∧ π 2 = 1 ∧ π 1 = 0 ∧
      π 7 = 5 ∧ π 5 = 4 ∧ π 4 = 3 ∧ π 3 = 9 ∧ π 9 = 7 := by
  rw [eq_fiveNext 0 1 π hπ]
  decide

end Further

end ChoRainbowRectangles

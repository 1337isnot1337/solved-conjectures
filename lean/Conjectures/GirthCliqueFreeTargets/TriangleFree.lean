import Conjectures.GirthCliqueFreeTargets.LargeGirth
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Order

/-!
# Triangle-free targets

Theorem 3 of the written proof. Every graph of girth at least `13` has a homomorphism to Henson's
graph (`nonempty_hom_henson`), and for every triangle-free graph `H` there is a graph of girth `12`
with no homomorphism to `H` (`exists_girth_twelve`).

The graph `Γ` in the second part is the shift graph on the pairs of a large linearly ordered set.
It is triangle-free, has large chromatic number and visibly contains a four-cycle.
-/

open Set Cardinal

namespace GirthCliqueFreeTargets

universe u v

section Order

variable {V : Type u} {G : SimpleGraph V}

/-- The set `W(u)`: the vertices `v` for which some path of length at most `3` from `u` to `v` has
`v` as its least vertex in the order `t`. -/
def reach (G : SimpleGraph V) (t : V → V → Prop) (u : V) : Set V :=
  {v | ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ 3 ∧ ∀ z ∈ p.support, z ≠ v → t v z}

/-- A walk that ends in `A` splits at its first vertex in `A`. -/
lemma exists_first (A : Set V) {x y : V} (p : G.Walk x y) (hy : y ∈ A) :
    ∃ (m : V) (q₁ : G.Walk x m) (q₂ : G.Walk m y), p = q₁.append q₂ ∧ m ∈ A ∧
      ∀ z ∈ q₁.support, z ∈ A → z = m := by
  induction p with
  | nil => exact ⟨_, .nil, .nil, rfl, hy, by simp⟩
  | @cons a b c h p ih =>
    by_cases ha : a ∈ A
    · exact ⟨a, .nil, .cons h p, rfl, ha, by simp⟩
    · obtain ⟨m, q₁, q₂, rfl, hm, hq⟩ := ih hy
      refine ⟨m, .cons h q₁, q₂, rfl, hm, fun z hz hzA => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact absurd hzA ha
      · exact hq z hz hzA

/-- The entry point of `u` into a `6`-convex set along paths of length at most `3` is unique. -/
lemma entry_unique {A : Set V} (hA : Convex G 6 A) {x p p' : V} (hp : p ∈ A) (hp' : p' ∈ A)
    (P : G.Walk x p) (P' : G.Walk x p') (hP : P.length ≤ 3) (hP' : P'.length ≤ 3)
    (h : ∀ z ∈ P.support, z ∈ A → z = p) (h' : ∀ z ∈ P'.support, z ∈ A → z = p') : p = p' := by
  classical
  by_contra hne
  let Q := (P.reverse.append P').bypass
  have hQ : Q.IsPath := SimpleGraph.Walk.bypass_isPath _
  have hQl : Q.length ≤ 6 := by
    refine (SimpleGraph.Walk.length_bypass_le_length _).trans ?_
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  have hconv : ∀ z ∈ Q.support, z ∈ A := fun z hz => hA.support hp hp' hQ hQl hz
  have hedge : ∀ e ∈ Q.edges, e ∈ P.edges ∨ e ∈ P'.edges := by
    intro e he
    have := SimpleGraph.Walk.edges_bypass_subset_edges _ he
    simpa [SimpleGraph.Walk.edges_append] using this
  have hnil : ¬ Q.Nil := fun hn => hne hn.eq
  obtain ⟨z, hz, Q', hQ'⟩ := SimpleGraph.Walk.not_nil_iff.1 hnil
  have hzA : z ∈ A := hconv z (by rw [hQ']; simp)
  rcases hedge s(p, z) (by rw [hQ']; simp) with he | he
  · exact hz.ne (h z (P.snd_mem_support_of_mem_edges he) hzA).symm
  · exact hne (h' p (P'.fst_mem_support_of_mem_edges he) hp)

/-- The Lemma of Section 4: a graph of girth at least `13` has a well-order for which every `W(u)`
is finite. -/
theorem exists_order_reach (κ : Cardinal.{u}) : ∀ (V : Type u) (G : SimpleGraph V), #V = κ →
    13 ≤ G.egirth → ∃ t : V → V → Prop, IsWellOrder V t ∧ ∀ x, (reach G t x).Finite := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro V G hV hG
    rcases le_or_gt #V ℵ₀ with hc | hc
    · have : Countable V := mk_le_aleph0_iff.1 hc
      obtain ⟨t, ht, hfin⟩ := exists_countable_order V
      refine ⟨t, ht, fun x => ((hfin x).union (finite_singleton x)).subset ?_⟩
      rintro v ⟨p, -, -, hp⟩
      by_cases h : x = v
      · exact Or.inr h.symm
      · exact Or.inl (hp x p.start_mem_support h)
    · obtain ⟨ι, _, _, r, hlt, hle, hsmall⟩ :=
        exists_filtration (S := shortPaths G 6) (countable_shortPaths hG) hc
      choose s hs hsfin using fun α => ih _ (hV ▸ hsmall α) {v // r v = α}
        (G.induce {v | r v = α}) rfl (le_egirth_induce hG _)
      obtain ⟨t, ht, htlt, htle, hfib⟩ := exists_glue r s hs
      refine ⟨t, ht, fun x => ?_⟩
      induction x using ht.wf.induction with
      | h x ihx =>
        -- the vertices of `W(x)` in earlier pieces are reached through one vertex
        have h1 : {v ∈ reach G t x | r v < r x}.Finite := by
          rcases Set.eq_empty_or_nonempty {v ∈ reach G t x | r v < r x} with h | h
          · rw [h]; exact Set.finite_empty
          have hfirst : ∀ v ∈ {v ∈ reach G t x | r v < r x}, ∃ (m : V) (q : G.Walk x m),
              q.length ≤ 3 ∧ r m < r x ∧ (∀ z ∈ q.support, r z < r x → z = m) ∧
                v ∈ reach G t m := by
            rintro v ⟨⟨p, hp, hl, hmin⟩, hv⟩
            obtain ⟨m, q₁, q₂, rfl, hm, hq⟩ := exists_first {v | r v < r x} p hv
            rw [SimpleGraph.Walk.length_append] at hl
            refine ⟨m, q₁, by omega, hm, hq, q₂, hp.of_append_right, by omega, fun z hz => ?_⟩
            exact hmin z ((SimpleGraph.Walk.mem_support_append_iff _ _).2 (Or.inr hz))
          obtain ⟨v₀, hv₀⟩ := h
          obtain ⟨m, q, hq, hm, hqm, -⟩ := hfirst v₀ hv₀
          refine (ihx m (htlt _ _ hm)).subset fun v hv => ?_
          obtain ⟨m', q', hq', hm', hqm', hv'⟩ := hfirst v hv
          rwa [entry_unique (hlt (r x)) hm hm' q q' hq hq' hqm hqm']
        refine (h1.union ((hsfin (r x) ⟨x, rfl⟩).image Subtype.val)).subset ?_
        rintro v ⟨p, hp, hl, hmin⟩
        by_cases hv : r v < r x
        · exact Or.inl ⟨⟨p, hp, hl, hmin⟩, hv⟩
        right
        have hvle : ∀ z ∈ p.support, r v ≤ r z := by
          intro z hz
          by_cases hzv : z = v
          · rw [hzv]
          · exact htle _ _ (hmin z hz hzv)
        have hvx : r v = r x := le_antisymm (hvle x p.start_mem_support) (not_lt.1 hv)
        have hall : ∀ z ∈ p.support, z ∈ {v | r v = r x} := fun z hz =>
          le_antisymm (Convex.support (hle (r x)) (le_refl (r x)) hvx.le hp (by omega) hz)
            (hvx ▸ hvle z hz)
        have hmap : (p.induce {v | r v = r x} hall).map
            (SimpleGraph.Embedding.induce {v | r v = r x}).toHom = p :=
          SimpleGraph.Walk.map_induce _ _
        refine ⟨⟨v, hvx⟩, ⟨p.induce _ hall, ?_, ?_, ?_⟩, rfl⟩
        · refine SimpleGraph.Walk.IsPath.of_map
            (f := (SimpleGraph.Embedding.induce {v | r v = r x}).toHom) ?_
          rwa [hmap]
        · rw [← SimpleGraph.Walk.length_map
            (SimpleGraph.Embedding.induce {v | r v = r x}).toHom, hmap]
          exact hl
        · intro z hz hne
          rw [SimpleGraph.Walk.support_induce] at hz
          have hz' : (z : V) ∈ p.support := (List.mem_attachWith _ _).1 hz
          exact (hfib _ ⟨v, hvx⟩ z).1 (hmin z hz' fun h => hne (Subtype.ext h))

end Order

/-- **Theorem 3, first part.** Every graph of girth at least `13`, of any cardinality, has a
homomorphism to Henson's graph. -/
theorem nonempty_hom_henson {W : Type v} {R : SimpleGraph W} (hR : IsHenson R) {V : Type u}
    (G : SimpleGraph V) (hG : 13 ≤ G.egirth) : Nonempty (G →g R) := by
  classical
  have htri : G.CliqueFree 3 := cliqueFree_of_egirth (le_trans (by decide) hG)
  obtain ⟨t, ht, hfin⟩ := exists_order_reach _ V G rfl hG
  have hlt : ∀ x, ∀ y ∈ reach G t x \ {x}, t y x := by
    rintro x y ⟨⟨p, -, -, hp⟩, hne⟩
    exact hp x p.start_mem_support (Ne.symm hne)
  obtain ⟨c, hc⟩ := exists_greedy ht.wf (fun x => reach G t x \ {x})
    (fun x => (hfin x).subset Set.sdiff_subset) hlt
  have hasymm : ∀ x y, t x y → t y x → False := fun x y h h' => asymm_of t h h'
  -- `x → y` means that `y` is an earlier neighbour of `x`
  have hnear : ∀ x y, G.Adj x y → t y x → y ∈ reach G t x \ {x} := by
    intro x y hxy hyx
    refine ⟨⟨.cons hxy .nil, by simp [hxy.ne], by simp, ?_⟩, hxy.ne'⟩
    intro z hz hne
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hyx
    · exact absurd rfl hne
  have hnb : ∀ x, {y | G.Adj x y ∧ t y x}.Finite := fun x =>
    (hfin x).subset fun y hy => (hnear x y hy.1 hy.2).1
  have hcadj : ∀ x y, G.Adj x y → c x ≠ c y := by
    intro x y hxy
    rcases trichotomous_of t x y with h | h | h
    · exact (hc y x (hnear y x hxy.symm h)).symm
    · exact absurd h hxy.ne
    · exact hc x y (hnear x y hxy h)
  -- (4.1) for paths with three edges whose least vertex is the last one
  have hpath : ∀ w x y z, G.Adj w x → G.Adj x y → G.Adj y z → w ≠ y → w ≠ z → x ≠ z →
      t z w → t z x → t z y → c w ≠ c z := by
    intro w x y z h1 h2 h3 n1 n2 n3 l1 l2 l3
    refine hc w z ⟨⟨.cons h1 (.cons h2 (.cons h3 .nil)), ?_, by simp, ?_⟩, n2.symm⟩
    · simp [SimpleGraph.Walk.cons_isPath_iff, h1.ne, h2.ne, h3.ne, n1, n2, n3]
    · intro v hv hne
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      exacts [l1, l2, l3, absurd rfl hne]
  let c' : V → Finset ℕ := fun x => (hnb x).toFinset.image c
  let f : V → ℕ × Finset (ℕ × Finset ℕ) := fun x =>
    (c x, (hnb x).toFinset.image fun y => (c y, c' y))
  have hf : ∀ x y, G.Adj x y → t y x → (c y, c' y) ∈ (f x).2 := fun x y h h' =>
    Finset.mem_image_of_mem _ ((hnb x).mem_toFinset.2 ⟨h, h'⟩)
  have hf' : ∀ x q, q ∈ (f x).2 → ∃ y, G.Adj x y ∧ t y x ∧ c y = q.1 ∧ c' y = q.2 := by
    intro x q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨h1, h2⟩ := (hnb x).mem_toFinset.1 hy
    exact ⟨y, h1, h2, rfl, rfl⟩
  -- the graph `G / f`
  let Arr : (ℕ × Finset (ℕ × Finset ℕ)) → (ℕ × Finset (ℕ × Finset ℕ)) → Prop := fun a b =>
    ∃ x y, G.Adj x y ∧ t y x ∧ f x = a ∧ f y = b
  have hArr : ∀ a b, Arr a b → a.1 ≠ b.1 := by
    rintro _ _ ⟨x, y, h, -, rfl, rfl⟩
    exact hcadj x y h
  let Q : SimpleGraph (ℕ × Finset (ℕ × Finset ℕ)) :=
    { Adj := fun a b => Arr a b ∨ Arr b a
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => hArr a a (h.elim id id) rfl⟩ }
  -- the first case of the written proof
  have case1 : ∀ a b d, Arr a b → Arr b d → Arr a d → False := by
    rintro a b d ⟨x, y, hxy, lxy, rfl, rfl⟩ ⟨y', z', hyz', lyz', hy', rfl⟩
      ⟨x', w', hxw', lxw', hx', hw'⟩
    have hcw : c w' = c z' := congrArg Prod.fst hw'
    obtain ⟨w, hxw, lxw, hw, -⟩ := hf' x _ (hx' ▸ hf x' w' hxw' lxw')
    obtain ⟨z, hyz, lyz, hz, -⟩ := hf' y _ (hy' ▸ hf y' z' hyz' lyz')
    have hwz : c w = c z := hw.trans (hcw.trans hz.symm)
    have hne : w ≠ z := by rintro rfl; exact not_triangle htri hxy hxw hyz
    have hxz : x ≠ z := by rintro rfl; exact hasymm _ _ lxy lyz
    have hwy : w ≠ y := by rintro rfl; exact hcadj _ _ hyz hwz
    rcases trichotomous_of t w z with h | h | h
    · exact hpath z y x w hyz.symm hxy.symm hxw hxz.symm hne.symm hwy.symm h
        (_root_.trans h lyz) lxw hwz.symm
    · exact hne h
    · exact hpath w x y z hxw.symm hxy hyz hwy hne hxz h (_root_.trans h lxw) lyz hwz
  -- the second case of the written proof
  have case2 : ∀ a b d, Arr a b → Arr b d → Arr d a → False := by
    rintro a b d ⟨x, y, hxy, lxy, rfl, rfl⟩ ⟨y', z', hyz', lyz', hy', rfl⟩
      ⟨z'', x', hzx', lzx', hz'', hx'⟩
    obtain ⟨z, hyz, lyz, -, hz⟩ := hf' y _ (hy' ▸ hf y' z' hyz' lyz')
    have hmem : c x ∈ c' z := by
      obtain ⟨w, hw1, hw2, hw3, -⟩ := hf' z' _ (hz'' ▸ hf z'' x' hzx' lzx')
      rw [hz]
      refine Finset.mem_image.2 ⟨w, (hnb z').mem_toFinset.2 ⟨hw1, hw2⟩, ?_⟩
      exact hw3.trans (congrArg Prod.fst hx')
    obtain ⟨w, hw, hcw⟩ := Finset.mem_image.1 hmem
    obtain ⟨hzw, lzw⟩ := (hnb z).mem_toFinset.1 hw
    have lyw : t w y := _root_.trans lzw lyz
    have lxw : t w x := _root_.trans lyw lxy
    exact hpath x y z w hxy hyz hzw (by rintro rfl; exact hasymm _ _ lxy lyz)
      (by rintro rfl; exact irrefl_of t _ lxw) (by rintro rfl; exact irrefl_of t _ lyw)
      lxw lyw lzw hcw.symm
  have hQ : Q.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, d, hab, had, hbd, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    rcases hab with hab | hab <;> rcases had with had | had <;> rcases hbd with hbd | hbd
    · exact case1 _ _ _ hab hbd had
    · exact case1 _ _ _ had hbd hab
    · exact case2 _ _ _ hab hbd had
    · exact case1 _ _ _ had hab hbd
    · exact case1 _ _ _ hab had hbd
    · exact case2 _ _ _ hab had hbd
    · exact case1 _ _ _ hbd had hab
    · exact case1 _ _ _ hbd hab had
  obtain ⟨φ⟩ := hR.nonempty_embedding hQ
  refine ⟨φ.toHom.comp ⟨f, fun {x y} hxy => ?_⟩⟩
  rcases trichotomous_of t x y with h | h | h
  · exact Or.inr ⟨y, x, hxy.symm, h, rfl, rfl⟩
  · exact absurd h hxy.ne
  · exact Or.inl ⟨x, y, hxy, h, rfl, rfl⟩

section Subdivision

variable {V : Type u} (Γ : SimpleGraph V)

/-- The graph obtained from `Γ` by replacing every edge `u v` by a path `u, (u, v), (v, u), v` of
length three. The new vertices are the ordered pairs of adjacent vertices. -/
def subdivide : SimpleGraph (V ⊕ {d : V × V // Γ.Adj d.1 d.2}) where
  Adj
    | .inl _, .inl _ => False
    | .inl x, .inr d => d.1.1 = x
    | .inr d, .inl x => d.1.1 = x
    | .inr d, .inr d' => d'.1 = d.1.swap
  symm := ⟨by
    rintro (x | p) (y | q) h
    exacts [h, h, h, by simp [show q.1 = p.1.swap from h]]⟩
  loopless := ⟨by
    rintro (x | ⟨⟨a, b⟩, p⟩) h
    · exact h
    · exact p.ne (congrArg Prod.fst h)⟩

variable {Γ}

/-- The new vertex next to `a` on the edge `a b`. -/
abbrev mid {a b : V} (h : Γ.Adj a b) : V ⊕ {d : V × V // Γ.Adj d.1 d.2} := .inr ⟨(a, b), h⟩

lemma subdivide_adj_start {a b : V} (h : Γ.Adj a b) : (subdivide Γ).Adj (.inl a) (mid h) := rfl
lemma subdivide_adj_mid {a b : V} (h : Γ.Adj a b) :
    (subdivide Γ).Adj (mid h) (mid h.symm) := rfl

lemma subdivide_adj_inl {x : V} {v : V ⊕ {d : V × V // Γ.Adj d.1 d.2}}
    (h : (subdivide Γ).Adj (.inl x) v) : ∃ (a : V) (h : Γ.Adj x a), v = mid h := by
  rcases v with v | ⟨⟨y, a⟩, h'⟩
  · exact h.elim
  · obtain rfl : y = x := h
    exact ⟨a, h', rfl⟩

lemma subdivide_adj_inr {a b : V} {h : Γ.Adj a b} {v : V ⊕ {d : V × V // Γ.Adj d.1 d.2}}
    (h' : (subdivide Γ).Adj (mid h) v) : v = .inl a ∨ v = mid h.symm := by
  rcases v with v | ⟨d, hd⟩
  · exact Or.inl (congrArg _ (Eq.symm h'))
  · obtain rfl : d = (b, a) := h'
    exact Or.inr rfl

/-- A trail between old vertices is trivial or starts with a subdivided edge. -/
lemma trail_step {x y : V} (w : (subdivide Γ).Walk (.inl x) (.inl y)) (hw : w.IsTrail) :
    x = y ∧ w.length = 0 ∨ ∃ (a : V) (h : Γ.Adj x a) (w' : (subdivide Γ).Walk (.inl a) (.inl y)),
      w'.IsTrail ∧ w.length = w'.length + 3 ∧ s(.inl x, mid h) ∈ w.edges ∧
      (∀ e ∈ w'.edges, e ∈ w.edges) ∧ s(.inl a, mid h.symm) ∉ w'.edges := by
  rcases w with _ | ⟨h₁, w⟩
  · exact Or.inl ⟨rfl, rfl⟩
  right
  obtain ⟨a, h, rfl⟩ := subdivide_adj_inl h₁
  rcases w with _ | ⟨h₂, w⟩
  simp only [SimpleGraph.Walk.isTrail_cons, SimpleGraph.Walk.edges_cons, List.mem_cons,
    not_or] at hw
  rcases subdivide_adj_inr h₂ with rfl | rfl
  · exact absurd Sym2.eq_swap hw.2.1
  rcases w with _ | ⟨h₃, w⟩
  simp only [SimpleGraph.Walk.isTrail_cons, SimpleGraph.Walk.edges_cons, List.mem_cons,
    not_or] at hw
  rcases subdivide_adj_inr h₃ with rfl | rfl
  · refine ⟨a, h, w, hw.1.1.1, rfl, by simp, fun e he => by simp [he], ?_⟩
    rw [Sym2.eq_swap]
    exact hw.1.1.2
  · exact absurd Sym2.eq_swap hw.1.2.1

/-- If `Γ` is triangle-free, the subdivided graph has girth at least `12`. -/
lemma twelve_le_egirth_subdivide (hΓ : Γ.CliqueFree 3) : 12 ≤ (subdivide Γ).egirth := by
  classical
  -- closed trails at an old vertex
  have key : ∀ x (w : (subdivide Γ).Walk (.inl x) (.inl x)), w.IsTrail → w.length ≠ 0 →
      12 ≤ w.length := by
    intro x w hw h0
    rcases trail_step w hw with h | ⟨a, h₁, w₁, hw₁, l₁, m₁, s₁, n₁⟩
    · exact absurd h.2 h0
    rcases trail_step w₁ hw₁ with h | ⟨b, h₂, w₂, hw₂, l₂, m₂, s₂, n₂⟩
    · exact absurd h.1 h₁.ne'
    have hbx : b ≠ x := by rintro rfl; exact n₁ m₂
    rcases trail_step w₂ hw₂ with h | ⟨d, h₃, w₃, hw₃, l₃, m₃, s₃, n₃⟩
    · exact absurd h.1 hbx
    rcases trail_step w₃ hw₃ with h | ⟨e, h₄, w₄, hw₄, l₄, -⟩
    · obtain rfl := h.1
      exact (not_triangle hΓ h₁ h₃.symm h₂).elim
    omega
  rw [SimpleGraph.le_egirth]
  intro x w hw
  -- every cycle contains an old vertex
  obtain ⟨y, hy⟩ : ∃ y : V, Sum.inl y ∈ w.support := by
    rcases x with x | ⟨⟨a, b⟩, h⟩
    · exact ⟨x, w.start_mem_support⟩
    rcases w with _ | ⟨h₁, w⟩
    · exact absurd rfl hw.ne_nil
    rcases subdivide_adj_inr h₁ with rfl | rfl
    · exact ⟨a, by simp⟩
    rcases w with _ | ⟨h₂, w⟩
    · exact absurd rfl h.ne
    rcases subdivide_adj_inr h₂ with rfl | rfl
    · exact ⟨b, by simp⟩
    · have := hw.isTrail
      simp only [SimpleGraph.Walk.isTrail_cons, SimpleGraph.Walk.edges_cons, List.mem_cons,
        not_or] at this
      exact absurd Sym2.eq_swap this.2.1
  have h1 := key y (w.rotate _ hy) (hw.rotate hy).isTrail
    (by have := (hw.rotate hy).three_le_length; omega)
  rw [SimpleGraph.Walk.length_rotate] at h1
  exact_mod_cast h1

/-- A four-cycle of `Γ` becomes a cycle of length `12`. -/
lemma egirth_subdivide_le {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d) (h₁ : Γ.Adj a b)
    (h₂ : Γ.Adj b c) (h₃ : Γ.Adj c d) (h₄ : Γ.Adj d a) : (subdivide Γ).egirth ≤ 12 := by
  have e : ∀ {x y : V} (h : Γ.Adj x y), (subdivide Γ).Adj (mid h.symm) (.inl y) := fun _ => rfl
  let w : (subdivide Γ).Walk (.inl a) (.inl a) :=
    .cons (subdivide_adj_start h₁) (.cons (subdivide_adj_mid h₁) (.cons (e h₁)
    (.cons (subdivide_adj_start h₂) (.cons (subdivide_adj_mid h₂) (.cons (e h₂)
    (.cons (subdivide_adj_start h₃) (.cons (subdivide_adj_mid h₃) (.cons (e h₃)
    (.cons (subdivide_adj_start h₄) (.cons (subdivide_adj_mid h₄) (.cons (e h₄) .nil)))))))))))
  have hw : w.IsCycle := by
    have n1 := h₁.ne
    have n2 := h₂.ne
    have n3 := h₃.ne
    have n4 := h₄.ne
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    simp [SimpleGraph.Walk.cons_isPath_iff, n1, n2, n3, n4, n1.symm, n2.symm, n3.symm, n4.symm,
      hac, hac.symm, hbd]
  exact hw.egirth_le_length

/-- If no map to `W` is a proper colouring of `Γ`, then the subdivided graph has no homomorphism to
a triangle-free graph on `W`. -/
lemma isEmpty_hom_subdivide {W : Type v} {H : SimpleGraph W} (hH : H.CliqueFree 3)
    (hΓ : IsEmpty (Γ.Coloring W)) : IsEmpty (subdivide Γ →g H) := by
  refine ⟨fun f => hΓ.false (SimpleGraph.Coloring.mk (fun x => f (.inl x)) fun {x y} h heq => ?_)⟩
  have h1 := f.map_adj (subdivide_adj_start h)
  have h2 := f.map_adj (subdivide_adj_mid h)
  have h3 := f.map_adj (subdivide_adj_start h.symm)
  rw [← heq] at h3
  exact not_triangle hH h1 h3 h2

end Subdivision

section Shift

variable (I : Type u) [LinearOrder I]

/-- The shift graph: the vertices are the pairs `a < b`, and `(a, b)` is adjacent to `(b, c)`. -/
def shift : SimpleGraph {p : I × I // p.1 < p.2} where
  Adj p q := p.1.2 = q.1.1 ∨ q.1.2 = p.1.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => p.2.ne (h.elim Eq.symm Eq.symm)⟩

variable {I}

lemma cliqueFree_shift : (shift I).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨⟨⟨a, a'⟩, ha⟩, ⟨⟨b, b'⟩, hb⟩, ⟨⟨c, c'⟩, hc⟩, hab, hac, hbc, -⟩ :=
    SimpleGraph.is3Clique_iff.1 hs
  simp only [shift] at hab hac hbc ha hb hc
  rcases hab with rfl | rfl <;> rcases hac with rfl | rfl <;> rcases hbc with h | h <;>
    subst h <;> order

/-- A proper colouring of the shift graph with colours in `C` gives an injection of `I` into the
subsets of `C`. -/
lemma isEmpty_coloring_shift {C : Type v} (h : ∀ g : I → Set C, ¬ Function.Injective g) :
    IsEmpty ((shift I).Coloring C) := by
  refine ⟨fun c => h (fun a => {k | ∃ b, ∃ hab : a < b, c ⟨(a, b), hab⟩ = k}) ?_⟩
  have key : ∀ a b, a < b → {k | ∃ d, ∃ h : a < d, c ⟨(a, d), h⟩ = k} ≠
      {k | ∃ d, ∃ h : b < d, c ⟨(b, d), h⟩ = k} := by
    intro a b hab heq
    have h1 : c ⟨(a, b), hab⟩ ∈ {k | ∃ d, ∃ h : a < d, c ⟨(a, d), h⟩ = k} := ⟨b, hab, rfl⟩
    rw [heq] at h1
    obtain ⟨d, hd, hcd⟩ := h1
    exact c.valid (v := ⟨(b, d), hd⟩) (w := ⟨(a, b), hab⟩) (Or.inr rfl) hcd
  intro a b hab
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (key a b h)
  · exact h
  · exact absurd hab.symm (key b a h)

/-- The subdivided shift graph on an infinite linear order has girth exactly `12`. -/
lemma egirth_subdivide_shift [Infinite I] : (subdivide (shift I)).egirth = 12 := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq I 5
  let x := s.orderEmbOfFin hs
  have hx : ∀ {i j : Fin 5}, i < j → x i < x j := fun h => x.lt_iff_lt.2 h
  refine le_antisymm ?_ (twelve_le_egirth_subdivide cliqueFree_shift)
  have h02 : x 0 < x 2 := hx (by decide)
  have h12 : x 1 < x 2 := hx (by decide)
  have h23 : x 2 < x 3 := hx (by decide)
  have h24 : x 2 < x 4 := hx (by decide)
  refine egirth_subdivide_le (Γ := shift I) (a := ⟨(x 0, x 2), h02⟩) (b := ⟨(x 2, x 3), h23⟩)
    (c := ⟨(x 1, x 2), h12⟩) (d := ⟨(x 2, x 4), h24⟩) ?_ ?_ (Or.inl rfl) (Or.inr rfl)
    (Or.inl rfl) (Or.inr rfl)
  · intro h
    exact (hx (show (0 : Fin 5) < 1 by decide)).ne (congrArg (fun p => p.1.1) h)
  · intro h
    exact (hx (show (3 : Fin 5) < 4 by decide)).ne (congrArg (fun p => p.1.2) h)

end Shift

/-- **Theorem 3, second part.** For every triangle-free graph `H` there is a graph of girth exactly
`12` with no homomorphism to `H`. -/
theorem exists_girth_twelve {W : Type u} (H : SimpleGraph W) (hH : H.CliqueFree 3) :
    ∃ (V : Type u) (G : SimpleGraph V), G.egirth = 12 ∧ IsEmpty (G →g H) := by
  obtain ⟨I, hinf, hI⟩ : ∃ I : Type u, Infinite I ∧ ∀ g : I → Set W, ¬ Function.Injective g := by
    refine ⟨Set (Set W ⊕ ℕ), ?_, fun g hg => ?_⟩
    · exact Infinite.of_injective (fun n : ℕ => ({Sum.inr n} : Set (Set W ⊕ ℕ)))
        fun m n h => Sum.inr_injective (Set.singleton_injective h)
    · exact Function.cantor_injective (fun s => (Sum.inl (g s) : Set W ⊕ ℕ))
        (Sum.inl_injective.comp hg)
  let _ : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨_, subdivide (shift I), egirth_subdivide_shift,
    isEmpty_hom_subdivide hH (isEmpty_coloring_shift hI)⟩

end GirthCliqueFreeTargets

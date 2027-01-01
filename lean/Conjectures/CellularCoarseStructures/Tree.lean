import Conjectures.CellularCoarseStructures.Distributivity

/-!
# Levels, links and branches

Sections 5.2 and 5.3 of the written proof. A link is recorded as an involution of all of `ℕ`
which is the identity off its two ends. The maps of walks are then permutations of `ℕ`, and
two walks with the same ends give the same permutation, not merely the same one up to finite
sets.
-/

namespace CellularCoarseStructures

open Set Cardinal

/-- A matching between two disjoint infinite sets, as an involution of `ℕ`. -/
structure Link where
  P : Set ℕ
  Q : Set ℕ
  σ : Equiv.Perm ℕ
  invol : ∀ x, σ (σ x) = x
  P_inf : P.Infinite
  disj : Disjoint P Q
  image : σ '' P = Q
  fix : ∀ x, x ∉ P → x ∉ Q → σ x = x

namespace Link

variable (l : Link)

theorem image_image (A : Set ℕ) : l.σ '' (l.σ '' A) = A := by
  rw [← Set.image_comp, show ⇑l.σ ∘ ⇑l.σ = id from funext l.invol, Set.image_id]

theorem image_Q : l.σ '' l.Q = l.P := by rw [← l.image, l.image_image]

theorem Q_inf : l.Q.Infinite := l.image ▸ l.P_inf.image l.σ.injective.injOn

theorem symm_eq : l.σ.symm = l.σ := Equiv.ext fun x => l.σ.symm_apply_eq.2 (l.invol x).symm

/-- `E` is one of the two ends. -/
def IsEnd (E : Set ℕ) : Prop := E = l.P ∨ E = l.Q

theorem IsEnd.infinite {E : Set ℕ} (h : l.IsEnd E) : E.Infinite := by
  rcases h with rfl | rfl
  exacts [l.P_inf, l.Q_inf]

theorem IsEnd.image {E : Set ℕ} (h : l.IsEnd E) : l.IsEnd (l.σ '' E) := by
  rcases h with rfl | rfl
  exacts [Or.inr l.image, Or.inl l.image_Q]

theorem IsEnd.disjoint {E : Set ℕ} (h : l.IsEnd E) : Disjoint E (l.σ '' E) := by
  rcases h with rfl | rfl
  · rw [l.image]; exact l.disj
  · rw [l.image_Q]; exact l.disj.symm

theorem mem_end_of_ne {x : ℕ} (h : l.σ x ≠ x) : x ∈ l.P ∨ x ∈ l.Q := by
  by_contra! hc
  exact h (l.fix x hc.1 hc.2)

end Link

/-- The data of one level: a maximal almost disjoint family and a set of links. -/
structure Level where
  T : Set (Set ℕ)
  L : Set Link

/-- The levels below `α`. -/
abbrev Hist (α : HIdx) := Iio α → Level

variable {α : HIdx}

/-- An index below `β < α`, seen as an index below `α`. -/
def up (β : Iio α) (γ : Iio β.1) : Iio α :=
  ⟨γ.1, lt_trans (show γ.1 < β.1 from γ.2) (show β.1 < α from β.2)⟩

/-- The levels below `β < α`. -/
def Hist.restr (h : Hist α) (β : Iio α) : Hist β.1 := fun γ => h (up β γ)

/-- `A` lies on `b`. -/
def Lies (A : Set ℕ) (b : Iio α → Set ℕ) : Prop := A.Infinite ∧ ∀ β, AlmostSub A (b β)

/-- A branch of length `α`. -/
def IsBranch (h : Hist α) (b : Iio α → Set ℕ) : Prop :=
  (∀ β, b β ∈ (h β).T) ∧ ∃ A, Lies A b

/-- A link together with its level. -/
abbrev Label := HIdx × Link

/-- The link acts on the branch. -/
def Acts (h : Hist α) (x : Label) (b : Iio α → Set ℕ) : Prop :=
  ∃ hx : x.1 < α, x.2 ∈ (h ⟨x.1, hx⟩).L ∧ x.2.IsEnd (b ⟨x.1, hx⟩)

open Classical in
/-- The branch obtained by applying a link to a branch. -/
noncomputable def act (h : Hist α) (x : Label) (b : Iio α → Set ℕ) : Iio α → Set ℕ := fun γ =>
  if hx : x.1 < α then
    Classical.epsilon fun N => N ∈ (h γ).T ∧ AlmostSub (x.2.σ '' b (max γ ⟨x.1, hx⟩)) N
  else b γ

/-- Walks in the graph `Γ_α`, with their lists of links. -/
inductive Walk (h : Hist α) : (Iio α → Set ℕ) → List Label → (Iio α → Set ℕ) → Prop
  | nil (b) : IsBranch h b → Walk h b [] b
  | cons {b x w b'} : IsBranch h b → Acts h x b → Walk h (act h x b) w b' → Walk h b (x :: w) b'

/-- The permutation of `ℕ` given by a walk. -/
def wmap : List Label → Equiv.Perm ℕ
  | [] => Equiv.refl ℕ
  | x :: w => x.2.σ.trans (wmap w)

theorem wmap_append (u v : List Label) : wmap (u ++ v) = (wmap u).trans (wmap v) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.cons_append, wmap, wmap, ih]
    rfl

theorem wmap_reverse (w : List Label) : wmap w.reverse = (wmap w).symm := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.reverse_cons, wmap_append, ih]
    ext n
    simp [wmap, Link.symm_eq]

/-! ### The conditions (a)–(e) -/

/-- The conditions on the level `l` at `α`, given the levels below. -/
structure LevelOK (O : HIdx → Set (Set ℕ)) (α : HIdx) (h : Hist α) (l : Level) : Prop where
  inf : ∀ N ∈ l.T, N.Infinite
  ad : ∀ M ∈ l.T, ∀ N ∈ l.T, (M ∩ N).Infinite → M = N
  max : ∀ X : Set ℕ, X.Infinite → ∃ N ∈ l.T, (X ∩ N).Infinite
  dense : l.T ⊆ O α
  refine_below : ∀ N ∈ l.T, ∀ β, ∃ M ∈ (h β).T, AlmostSub N M
  ends : ∀ k ∈ l.L, k.P ∈ l.T ∧ k.Q ∈ l.T
  uniq : ∀ k ∈ l.L, ∀ k' ∈ l.L, ∀ E, k.IsEnd E → k'.IsEnd E → k = k'
  invariant : ∀ x b, IsBranch h b → ∀ N ∈ l.T, Lies N b → Acts h x b → x.2.σ '' N ∈ l.T
  separated : ∀ k ∈ l.L, ∀ k' ∈ l.L, ∀ E E', k.IsEnd E → k'.IsEnd E' → ∀ b b' w,
    Lies E b → Lies E' b' → Walk h b w b' → E = E'
  /-- Two sets which meet `𝔠` branches each are joined by a link (used for Lemma 5.3). -/
  treats : ∀ X Y : Set ℕ, X.Infinite → Y.Infinite →
    𝔠 ≤ #{b : {b // IsBranch h b} | ∃ A ⊆ X, Lies A b.1} →
    𝔠 ≤ #{b : {b // IsBranch h b} | ∃ A ⊆ Y, Lies A b.1} →
    ∃ k ∈ l.L, k.P ⊆ X ∧ k.Q ⊆ Y

variable {O : HIdx → Set (Set ℕ)}

/-- All levels below `α` satisfy the conditions. -/
def Good (O : HIdx → Set (Set ℕ)) (h : Hist α) : Prop :=
  ∀ β : Iio α, LevelOK O β.1 (h.restr β) (h β)

theorem Good.restr {h : Hist α} (hg : Good O h) (β : Iio α) : Good O (h.restr β) :=
  fun γ => hg (up β γ)

/-- The initial part of a branch. -/
def initPart (b : Iio α → Set ℕ) (β : Iio α) : Iio β.1 → Set ℕ := fun γ => b (up β γ)

theorem Lies.restrict {A : Set ℕ} {b : Iio α → Set ℕ} (h : Lies A b) (β : Iio α) :
    Lies A (initPart b β) := ⟨h.1, fun _ => h.2 _⟩

theorem IsBranch.restrict {h : Hist α} {b : Iio α → Set ℕ} (hb : IsBranch h b) (β : Iio α) :
    IsBranch (h.restr β) (initPart b β) :=
  ⟨fun _ => hb.1 _, hb.2.imp fun _ hA => Lies.restrict hA β⟩

section

variable {h : Hist α} (hg : Good O h)
include hg

/-- The member of a branch at level `β` lies on the branch below `β`. -/
theorem IsBranch.lies_apply {b : Iio α → Set ℕ} (hb : IsBranch h b) (β : Iio α) :
    Lies (b β) (initPart b β) := by
  obtain ⟨A, hA⟩ := hb.2
  refine ⟨(hg β).inf _ (hb.1 β), fun γ => ?_⟩
  obtain ⟨M, hM, hsub⟩ := (hg β).refine_below _ (hb.1 β) γ
  have : M = b (up β γ) :=
    (hg (up β γ)).ad _ hM _ (hb.1 _)
      (AlmostSub.infinite_inter hA.1 ((hA.2 β).trans hsub) (hA.2 _))
  show AlmostSub (b β) (b (up β γ))
  rwa [← this]

theorem lies_unique {A : Set ℕ} {b b' : Iio α → Set ℕ} (hb : IsBranch h b) (hb' : IsBranch h b')
    (hA : Lies A b) (hA' : Lies A b') : b = b' :=
  funext fun β => (hg β).ad _ (hb.1 β) _ (hb'.1 β)
    (AlmostSub.infinite_inter hA.1 (hA.2 β) (hA'.2 β))

/-- A link which acts on a branch moves it to a branch, and moves the sets on the first to
sets on the second. -/
theorem act_spec {x : Label} {b : Iio α → Set ℕ} (hb : IsBranch h b) (hx : Acts h x b) :
    IsBranch h (act h x b) ∧ ∀ A, Lies A b → Lies (x.2.σ '' A) (act h x b) := by
  obtain ⟨hxα, hk, hend⟩ := hx
  set β : Iio α := ⟨x.1, hxα⟩ with hβ
  have hends := (hg β).ends _ hk
  have hother : x.2.σ '' b β ∈ (h β).T := by
    rcases hend.image with h' | h' <;> rw [h']
    exacts [hends.1, hends.2]
  have hex : ∀ γ : Iio α, ∃ N, N ∈ (h γ).T ∧ AlmostSub (x.2.σ '' b (max γ β)) N := by
    intro γ
    rcases lt_trichotomy γ β with hlt | heq | hlt
    · rw [max_eq_right hlt.le]
      exact (hg β).refine_below _ hother ⟨γ.1, hlt⟩
    · rw [heq, max_self]
      exact ⟨_, hother, AlmostSub.refl _⟩
    · rw [max_eq_left hlt.le]
      refine ⟨_, (hg γ).invariant x (initPart b γ) (IsBranch.restrict hb γ) _ (hb.1 γ)
        (hb.lies_apply hg γ) ?_, AlmostSub.refl _⟩
      exact ⟨hlt, hk, hend⟩
  have hspec : ∀ γ : Iio α, act h x b γ ∈ (h γ).T ∧
      AlmostSub (x.2.σ '' b (max γ β)) (act h x b γ) := by
    intro γ
    have : act h x b γ = Classical.epsilon fun N => N ∈ (h γ).T ∧
        AlmostSub (x.2.σ '' b (max γ β)) N := by
      simp only [act, hxα, dite_true]
      rfl
    rw [this]
    exact Classical.epsilon_spec (hex γ)
  have hlies : ∀ A, Lies A b → Lies (x.2.σ '' A) (act h x b) := fun A hA =>
    ⟨hA.1.image x.2.σ.injective.injOn, fun γ => ((hA.2 _).image _).trans (hspec γ).2⟩
  obtain ⟨A, hA⟩ := hb.2
  exact ⟨⟨fun γ => (hspec γ).1, _, hlies A hA⟩, hlies⟩

theorem act_eq_of_lies {x : Label} {b b' : Iio α → Set ℕ} {A : Set ℕ} (hb : IsBranch h b)
    (hx : Acts h x b) (hb' : IsBranch h b') (hA : Lies A b) (hA' : Lies (x.2.σ '' A) b') :
    act h x b = b' :=
  lies_unique hg (act_spec hg hb hx).1 hb' ((act_spec hg hb hx).2 A hA) hA'

/-- The image of the branch at the level of the link is the other end. -/
theorem act_apply_level {x : Label} {b : Iio α → Set ℕ} (hb : IsBranch h b) (hx : Acts h x b)
    (hxα : x.1 < α) : act h x b ⟨x.1, hxα⟩ = x.2.σ '' b ⟨x.1, hxα⟩ := by
  obtain ⟨_, hk, hend⟩ := hx
  set β : Iio α := ⟨x.1, hxα⟩ with hβ
  have hends := (hg β).ends _ hk
  have hother : x.2.σ '' b β ∈ (h β).T := by
    rcases hend.image with h' | h' <;> rw [h']
    exacts [hends.1, hends.2]
  have hact := act_spec hg hb ⟨hxα, hk, hend⟩
  obtain ⟨A, hA⟩ := hb.2
  have h1 := (hact.2 A hA).2 β
  have h2 : AlmostSub (x.2.σ '' A) (x.2.σ '' b β) := (hA.2 β).image _
  exact (hg β).ad _ (hact.1.1 β) _ hother
    (AlmostSub.infinite_inter (hA.1.image x.2.σ.injective.injOn) h1 h2)

theorem acts_act {x : Label} {b : Iio α → Set ℕ} (hb : IsBranch h b) (hx : Acts h x b) :
    Acts h x (act h x b) := by
  obtain ⟨hxα, hk, hend⟩ := hx
  refine ⟨hxα, hk, ?_⟩
  rw [act_apply_level hg hb ⟨hxα, hk, hend⟩ hxα]
  exact hend.image

theorem act_act {x : Label} {b : Iio α → Set ℕ} (hb : IsBranch h b) (hx : Acts h x b) :
    act h x (act h x b) = b := by
  obtain ⟨A, hA⟩ := hb.2
  refine act_eq_of_lies hg (act_spec hg hb hx).1 (acts_act hg hb hx) hb
    ((act_spec hg hb hx).2 A hA) ?_
  rwa [x.2.image_image]

omit hg in
theorem Walk.isBranch_left {b b' : Iio α → Set ℕ} {w} (hw : Walk h b w b') : IsBranch h b := by
  cases hw <;> assumption

omit hg in
theorem Walk.isBranch_right {b b' : Iio α → Set ℕ} {w} (hw : Walk h b w b') : IsBranch h b' := by
  induction hw with
  | nil _ hb => exact hb
  | cons _ _ _ ih => exact ih

omit hg in
theorem Walk.append {b b' b'' : Iio α → Set ℕ} {u v} (hu : Walk h b u b')
    (hv : Walk h b' v b'') : Walk h b (u ++ v) b'' := by
  induction hu with
  | nil => exact hv
  | cons hb hx _ ih => exact .cons hb hx (ih hv)

omit hg in
theorem Walk.of_append {b b'' : Iio α → Set ℕ} {u v} (hw : Walk h b (u ++ v) b'') :
    ∃ b', Walk h b u b' ∧ Walk h b' v b'' := by
  induction u generalizing b with
  | nil =>
    have hb : IsBranch h b := by
      rw [List.nil_append] at hw
      cases hw <;> assumption
    exact ⟨b, .nil b hb, hw⟩
  | cons x u ih =>
    cases hw with
    | cons hb hx hw =>
      obtain ⟨c, h1, h2⟩ := ih hw
      exact ⟨c, .cons hb hx h1, h2⟩

theorem Walk.reverse {b b' : Iio α → Set ℕ} {w} (hw : Walk h b w b') :
    Walk h b' w.reverse b := by
  induction hw with
  | nil b hb => exact .nil b hb
  | cons hb hx hw ih =>
    rw [List.reverse_cons]
    have h1 := (act_spec hg hb hx).1
    refine ih.append (.cons h1 (acts_act hg hb hx) ?_)
    rw [act_act hg hb hx]
    exact .nil _ hb

theorem Walk.lies {b b' : Iio α → Set ℕ} {w} (hw : Walk h b w b') :
    ∀ A, Lies A b → Lies (wmap w '' A) b' := by
  induction hw with
  | nil => intro A hA; simpa [wmap] using hA
  | cons hb hx _ ih =>
    intro A hA
    have := ih _ ((act_spec hg hb hx).2 A hA)
    rwa [wmap, Equiv.coe_trans, Set.image_comp]

/-- Deleting consecutive equal links reduces every walk without changing its ends or its
permutation. -/
theorem Walk.reduce {b b' : Iio α → Set ℕ} {w} (hw : Walk h b w b') :
    ∃ w', Walk h b w' b' ∧ w'.IsChain (· ≠ ·) ∧ wmap w' = wmap w ∧ w' ⊆ w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hc : w.IsChain (· ≠ ·)
    · exact ⟨w, hw, hc, rfl, List.Subset.refl _⟩
    obtain ⟨u, x, v, rfl⟩ : ∃ u x v, w = u ++ x :: x :: v := by
      clear hw hn ih
      induction w with
      | nil => simp at hc
      | cons y w ih =>
        cases w with
        | nil => simp at hc
        | cons z w =>
          by_cases hyz : y = z
          · exact ⟨[], y, w, by simp [hyz]⟩
          · obtain ⟨u, x, v, h'⟩ := ih fun h' => hc (List.isChain_cons_cons.2 ⟨hyz, h'⟩)
            exact ⟨y :: u, x, v, by simp [h']⟩
    obtain ⟨c, hu, hxx⟩ := hw.of_append
    cases hxx with
    | cons hc1 hx1 hxv =>
      cases hxv with
      | cons hc2 hx2 hv =>
        rw [act_act hg hc1 hx1] at hv
        obtain ⟨w', h1, h2, h3, h4⟩ := ih (u ++ v).length
          (by rw [← hn]; simp) (hu.append hv) rfl
        refine ⟨w', h1, h2, h3.trans ?_, List.Subset.trans h4 ?_⟩
        · rw [wmap_append, wmap_append]
          congr 1
          ext m
          simp [wmap, x.2.invol]
        · intro y hy
          simp only [List.mem_append, List.mem_cons] at hy ⊢
          tauto

theorem act_restr {x : Label} {b : Iio α → Set ℕ} (hb : IsBranch h b) (hx : Acts h x b)
    (β : Iio α) (hxβ : x.1 < β.1) :
    Acts (h.restr β) x (initPart b β) ∧ act (h.restr β) x (initPart b β) = initPart (act h x b) β := by
  have hx' : Acts (h.restr β) x (initPart b β) := by
    obtain ⟨_, hk, hend⟩ := hx
    exact ⟨hxβ, hk, hend⟩
  refine ⟨hx', ?_⟩
  obtain ⟨A, hA⟩ := hb.2
  have h1 := act_spec hg hb hx
  exact act_eq_of_lies (hg.restr β) (IsBranch.restrict hb β) hx' (IsBranch.restrict h1.1 β) (Lies.restrict hA β)
    (Lies.restrict (h1.2 A hA) β)

theorem Walk.restr {b b' : Iio α → Set ℕ} {w} (hw : Walk h b w b') (β : Iio α)
    (hlev : ∀ x ∈ w, x.1 < β.1) : Walk (h.restr β) (initPart b β) w (initPart b' β) := by
  induction hw with
  | nil b hb => exact .nil _ (IsBranch.restrict hb β)
  | cons hb hx _ ih =>
    have h1 := act_restr hg hb hx β (hlev _ (List.mem_cons_self ..))
    refine .cons (IsBranch.restrict hb β) h1.1 ?_
    rw [h1.2]
    exact ih fun y hy => hlev y (List.mem_cons_of_mem _ hy)

omit hg in
theorem Walk.level_lt {b b' : Iio α → Set ℕ} {w} (hw : Walk h b w b') : ∀ x ∈ w, x.1 < α := by
  induction hw with
  | nil => simp
  | cons _ hx _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx.1, ih y hy]

/-- At most one link of each level acts on a branch. -/
theorem acts_unique {x y : Label} {b : Iio α → Set ℕ} (hx : Acts h x b) (hy : Acts h y b)
    (hxy : x.1 = y.1) : x = y := by
  obtain ⟨i, k⟩ := x
  obtain ⟨j, k'⟩ := y
  cases hxy
  obtain ⟨hi, hk, hend⟩ := hx
  obtain ⟨_, hk', hend'⟩ := hy
  exact Prod.ext rfl ((hg ⟨i, hi⟩).uniq k hk k' hk' _ hend hend')

end

/-- **Lemma 5.1**: the graph `Γ_α` has no reduced closed walk of positive length. -/
theorem eq_nil_of_walk_self : ∀ (α : HIdx) (h : Hist α), Good O h →
    ∀ (b : Iio α → Set ℕ) (w : List Label), Walk h b w b → w.IsChain (· ≠ ·) → w = [] := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro h hg b w hw hc
    by_contra hne
    -- the greatest level which occurs
    obtain ⟨z, hz⟩ : ∃ z, z ∈ w.map Prod.fst ∧ ∀ i ∈ w.map Prod.fst, i ≤ z := by
      have hne' : (w.map Prod.fst).toFinset.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, List.toFinset_eq_empty_iff, List.map_eq_nil_iff]
        exact hne
      exact ⟨_, List.mem_toFinset.1 (Finset.max'_mem _ hne'),
        fun i hi => Finset.le_max' _ i (List.mem_toFinset.2 hi)⟩
    have hmax : ∀ x ∈ w, x.1 ≤ z := fun x hx => hz.2 _ (List.mem_map_of_mem hx)
    -- split a list at the first link of level `z`
    have split : ∀ l : List Label, (∀ x ∈ l, x.1 ≤ z) → (∀ x ∈ l, x.1 < z) ∨
        ∃ u x v, l = u ++ x :: v ∧ x.1 = z ∧ ∀ y ∈ u, y.1 < z := by
      intro l
      induction l with
      | nil => simp
      | cons a l ihl =>
        intro hl
        rcases (hl a (List.mem_cons_self ..)).lt_or_eq with ha | ha
        · rcases ihl fun x hx => hl x (List.mem_cons_of_mem _ hx) with h1 | ⟨u, x, v, e, hx, hu⟩
          · exact Or.inl (List.forall_mem_cons.2 ⟨ha, h1⟩)
          · exact Or.inr ⟨a :: u, x, v, by simp [e], hx, List.forall_mem_cons.2 ⟨ha, hu⟩⟩
        · exact Or.inr ⟨[], a, l, rfl, ha, by simp⟩
    obtain ⟨x0, hx0, hx0z⟩ := List.mem_map.1 hz.1
    rcases split w hmax with h1 | ⟨u, x, v, rfl, hxz, hu⟩
    · exact (h1 x0 hx0).ne hx0z
    obtain ⟨c, hwu, hxv⟩ := hw.of_append
    cases hxv with
    | cons hcb hx hwv =>
    have hzα : z < α := hxz ▸ hx.1
    set β : Iio α := ⟨z, hzα⟩ with hβ
    have hxα : x.1 < α := hx.1
    have hxβ : (⟨x.1, hxα⟩ : Iio α) = β := Subtype.ext hxz
    set d := act h x c with hd
    have hdb : IsBranch h d := (act_spec hg hcb hx).1
    have hdz : d β = x.2.σ '' c β := by
      rw [← hxβ]
      exact act_apply_level hg hcb hx hxα
    have hxk : x.2 ∈ (h β).L := by
      obtain ⟨_, hk, -⟩ := hx
      rwa [hxβ] at hk
    have hcend : x.2.IsEnd (c β) := by
      obtain ⟨_, -, he⟩ := hx
      rwa [hxβ] at he
    have hdend : x.2.IsEnd (d β) := hdz ▸ hcend.image
    have hne' : c β ≠ d β := by
      intro e
      have h2 := hcend.disjoint
      rw [← hdz, ← e, disjoint_self, Set.bot_eq_empty] at h2
      exact hcend.infinite.nonempty.ne_empty h2
    have hOK := hg β
    have hwalk : Walk h d (v ++ u) c := hwv.append hwu
    have hvu : ∀ y ∈ v ++ u, y.1 ≤ z := by
      intro y hy
      refine hmax y ?_
      simp only [List.mem_append, List.mem_cons] at hy ⊢
      tauto
    rcases split v (fun y hy => hvu y (List.mem_append_left _ hy)) with
      hv | ⟨m, y, v', rfl, hyz, hm⟩
    · -- only one link of level `z`
      have hlow : ∀ y ∈ v ++ u, y.1 < β.1 := fun y hy =>
        (List.mem_append.1 hy).elim (hv y) (hu y)
      have h2 := ((hwalk.restr hg β hlow).reverse (hg.restr β))
      exact hne' (hOK.separated _ hxk _ hxk _ _ hcend hdend _ _ _
        (hcb.lies_apply hg β) (hdb.lies_apply hg β) h2)
    · rw [List.append_assoc, List.cons_append] at hwalk
      obtain ⟨e, hwm, hyv⟩ := hwalk.of_append
      cases hyv with
      | cons heb hy _ =>
      have hyα : y.1 < α := hy.1
      have hyβ : (⟨y.1, hyα⟩ : Iio α) = β := Subtype.ext hyz
      have hyk : y.2 ∈ (h β).L := by
        obtain ⟨_, hk, -⟩ := hy
        rwa [hyβ] at hk
      have heend : y.2.IsEnd (e β) := by
        obtain ⟨_, -, he⟩ := hy
        rwa [hyβ] at he
      have hmr := hwm.restr hg β hm
      have hEE : d β = e β := hOK.separated _ hxk _ hyk _ _ hdend heend _ _ _
        (hdb.lies_apply hg β) (heb.lies_apply hg β) hmr
      have hxy : x = y := by
        refine Prod.ext (hxz.trans hyz.symm) ?_
        exact hOK.uniq _ hxk _ hyk _ hdend (hEE ▸ heend)
      have hres : initPart d β = initPart e β :=
        lies_unique (hg.restr β) (IsBranch.restrict hdb β) (IsBranch.restrict heb β) (hdb.lies_apply hg β)
          (hEE ▸ heb.lies_apply hg β)
      rw [← hres] at hmr
      have hmc : m.IsChain (· ≠ ·) :=
        hc.infix ⟨u ++ [x], y :: v', by simp⟩
      have hm0 : m = [] := ih z hzα (h.restr β) (hg.restr β) _ m hmr hmc
      subst hm0
      have := hc.infix (l₁ := [x, y]) ⟨u, v', by simp⟩
      exact (List.isChain_pair.1 this) hxy

/-- Two walks with the same ends give the same permutation. -/
theorem wmap_eq {h : Hist α} (hg : Good O h) {b b' : Iio α → Set ℕ} {w w'}
    (hw : Walk h b w b') (hw' : Walk h b w' b') : wmap w = wmap w' := by
  obtain ⟨r, hr, hc, hmap, -⟩ := (hw.append (hw'.reverse hg)).reduce hg
  obtain rfl := eq_nil_of_walk_self α h hg b r hr hc
  rw [wmap_append, wmap_reverse] at hmap
  ext n
  have := congrFun (congrArg DFunLike.coe hmap) ((wmap w').symm ((wmap w') n))
  simp only [wmap, Equiv.refl_apply, Equiv.symm_apply_apply, Equiv.trans_apply] at this
  have h2 := congrArg (wmap w') this
  simpa using h2.symm

end CellularCoarseStructures

import Conjectures.LeastPlanarUniversal.Continue
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic

/-!
# The graph `V` (Lemma 2)

`FewCommon` says that every three vertices have only finitely many common neighbours. The vertices of
`capGraph` are given by an inductive type instead of a union of stages. A cap is named by the three
vertices to which it is joined, and a block vertex by its block and the at most two older neighbours of
each vertex of the block.

* `capGraph_fewCommon`: three vertices of `capGraph` have only finitely many common neighbours.
* `isContained_capGraph`: `capGraph` contains every countable graph without `K₅` and `K₃,₃` minors.
-/

namespace LeastPlanarUniversal

open SimpleGraph KrillMinorClass Finset

/-- Every three different vertices have only finitely many common neighbours. -/
def FewCommon {V : Type*} (H : SimpleGraph V) : Prop :=
  ∀ u v w, u ≠ v → u ≠ w → v ≠ w → {x | H.Adj u x ∧ H.Adj v x ∧ H.Adj w x}.Finite

/-- The vertices of `capGraph`. -/
inductive CapVertex : Type
  /-- A place holder, used if a block vertex has fewer than two older neighbours. -/
  | none : CapVertex
  /-- A vertex whose older neighbours are `a`, `b`, `c`. There are two for each triple. -/
  | cap (a b c : CapVertex) (i : Bool) : CapVertex
  /-- The vertex `x` in copy number `k` of the finite graph `A` on `Fin m`. The older neighbours of `x`
  are `l₁ x` and `l₂ x`. -/
  | block (m : ℕ) (A : Fin m → Fin m → Bool) (l₁ l₂ : Fin m → CapVertex) (k : ℕ) (x : Fin m) : CapVertex

namespace CapVertex

/-- `y` is an older neighbour of `x`. -/
def Older : CapVertex → CapVertex → Prop
  | none, _ => False
  | cap a b c _, y => y = a ∨ y = b ∨ y = c
  | block _ _ l₁ l₂ _ x, y => y ≠ none ∧ (y = l₁ x ∨ y = l₂ x)

/-- `u` and `v` are adjacent vertices of the same block. -/
def InBlock (u v : CapVertex) : Prop :=
  ∃ m A l₁ l₂ k x x', u = block m A l₁ l₂ k x ∧ v = block m A l₁ l₂ k x' ∧ x ≠ x' ∧
    (A x x' = true ∨ A x' x = true)

/-- The stage of a vertex. -/
def stage : CapVertex → ℕ
  | none => 0
  | cap a b c _ => max (stage a) (max (stage b) (stage c)) + 1
  | block _ _ l₁ l₂ _ _ => (univ.sup fun i => max (stage (l₁ i)) (stage (l₂ i))) + 1

lemma Older.stage_lt {x y : CapVertex} (h : Older x y) : stage y < stage x := by
  cases x with
  | none => exact h.elim
  | cap a b c i =>
    simp only [stage]
    rcases h with rfl | rfl | rfl <;> omega
  | block m A l₁ l₂ k x =>
    simp only [stage]
    have := le_sup (f := fun i => max (stage (l₁ i)) (stage (l₂ i))) (mem_univ x)
    rcases h.2 with rfl | rfl <;> omega

lemma InBlock.symm {u v : CapVertex} (h : InBlock u v) : InBlock v u := by
  obtain ⟨m, A, l₁, l₂, k, x, x', h1, h2, h3, h4⟩ := h
  exact ⟨m, A, l₁, l₂, k, x', x, h2, h1, h3.symm, h4.symm⟩

lemma InBlock.stage_eq {u v : CapVertex} (h : InBlock u v) : stage u = stage v := by
  obtain ⟨m, A, l₁, l₂, k, x, x', rfl, rfl, -⟩ := h
  rfl

/-- The number of the copy of a block vertex. -/
def copyNumber : CapVertex → ℕ
  | block _ _ _ _ k _ => k
  | _ => 0

/-- The data that determine a vertex, with numbers in place of older vertices. -/
abbrev Code : Type := (ℕ × ℕ × ℕ × Bool) ⊕
  (Σ m : ℕ, (Fin m → Fin m → Bool) × (Fin m → ℕ) × (Fin m → ℕ) × ℕ × Fin m)

/-- An injective numbering of the codes. -/
noncomputable def codeNumber : Code → ℕ := Classical.choose (Countable.exists_injective_nat Code)

lemma codeNumber_injective : Function.Injective codeNumber :=
  Classical.choose_spec (Countable.exists_injective_nat Code)

/-- An injective numbering of the vertices. -/
noncomputable def number : CapVertex → ℕ
  | none => 0
  | cap a b c i => codeNumber (.inl (number a, number b, number c, i)) + 1
  | block m A l₁ l₂ k x => codeNumber (.inr ⟨m, A, fun i => number (l₁ i), fun i => number (l₂ i), k, x⟩) + 1

lemma number_injective : Function.Injective number := by
  intro x
  induction x with
  | none =>
    intro y h
    cases y <;> simp [number] at h ⊢
  | cap a b c i ha hb hc =>
    intro y h
    cases y with
    | none => simp [number] at h
    | cap a' b' c' i' =>
      simp only [number, Nat.add_right_cancel_iff] at h
      have h := codeNumber_injective h
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      rw [ha h.1, hb h.2.1, hc h.2.2.1, h.2.2.2]
    | block =>
      simp only [number, Nat.add_right_cancel_iff] at h
      exact absurd (codeNumber_injective h) (by simp)
  | block m A l₁ l₂ k x h1 h2 =>
    intro y h
    cases y with
    | none => simp [number] at h
    | cap =>
      simp only [number, Nat.add_right_cancel_iff] at h
      exact absurd (codeNumber_injective h) (by simp)
    | block m' A' l₁' l₂' k' x' =>
      simp only [number, Nat.add_right_cancel_iff] at h
      have h := Sum.inr.inj (codeNumber_injective h)
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      have h := eq_of_heq h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h3, h4, rfl, rfl⟩ := h
      rw [funext fun i => h1 i (congrFun h3 i), funext fun i => h2 i (congrFun h4 i)]

instance : Countable CapVertex := ⟨⟨number, number_injective⟩⟩

end CapVertex

open CapVertex

/-- The graph `V` of the written proof, up to names of vertices. -/
def capGraph : SimpleGraph CapVertex where
  Adj u v := Older u v ∨ Older v u ∨ InBlock u v
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h
    exacts [.inr (.inl h), .inl h, .inr (.inr h.symm)]⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h | ⟨m, A, l₁, l₂, k, x, x', rfl, h, h', -⟩
    · exact h.stage_lt.ne rfl
    · exact h.stage_lt.ne rfl
    · injection h with _ _ _ _ _ h
      exact h' h⟩

lemma finite_older (u : CapVertex) : {x | Older u x}.Finite := by
  cases u with
  | none => exact Set.finite_empty.subset fun x h => h
  | cap a b c i =>
    refine (Set.toFinite {a, b, c}).subset fun x h => ?_
    exact h
  | block m A l₁ l₂ k x =>
    refine (Set.toFinite {l₁ x, l₂ x}).subset fun y h => ?_
    simpa using h.2

lemma finite_inBlock (u : CapVertex) : {x | InBlock u x}.Finite := by
  cases u with
  | none => exact Set.finite_empty.subset fun x ⟨_, _, _, _, _, _, _, h, _⟩ => by cases h
  | cap a b c i => exact Set.finite_empty.subset fun x ⟨_, _, _, _, _, _, _, h, _⟩ => by cases h
  | block m A l₁ l₂ k x =>
    refine (Set.finite_range fun x' => block m A l₁ l₂ k x').subset ?_
    rintro y ⟨m', A', l₁', l₂', k', x', x'', h, rfl, -⟩
    cases h
    exact ⟨x'', rfl⟩

/-- In `capGraph` every three vertices have only finitely many common neighbours. -/
theorem capGraph_fewCommon : FewCommon capGraph := by
  -- the case that `u` has the largest stage
  have key : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → stage v ≤ stage u → stage w ≤ stage u →
      {x | capGraph.Adj u x ∧ capGraph.Adj v x ∧ capGraph.Adj w x}.Finite := by
    intro u v w huv huw hvw hv hw
    let T : Set CapVertex := {u, v, w}
    have hT : T.Finite := Set.toFinite _
    refine (((finite_older u).union (finite_inBlock u)).union
      ((hT.prod (hT.prod (hT.prod (Set.finite_univ (α := Bool))))).image
        fun q => cap q.1 q.2.1 q.2.2.1 q.2.2.2)).subset ?_
    rintro x ⟨h1, h2, h3⟩
    rcases h1 with h1 | h1 | h1
    · exact .inl (.inl h1)
    · have up : ∀ z, stage z ≤ stage u → capGraph.Adj z x → Older x z := by
        intro z hz h
        have := h1.stage_lt
        rcases h with h | h | h
        · have := h.stage_lt; omega
        · exact h
        · have := h.stage_eq; omega
      have h2 := up v hv h2
      have h3 := up w hw h3
      cases x with
      | none => exact h1.elim
      | cap a b c i =>
        refine .inr ⟨(a, b, c, i), ?_, rfl⟩
        simp only [Older] at h1 h2 h3
        simp only [T, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, and_true]
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
          rcases h3 with rfl | rfl | rfl <;> simp_all
      | block m A l₁ l₂ k x =>
        exfalso
        rcases h1.2 with rfl | rfl <;> rcases h2.2 with rfl | rfl <;>
          rcases h3.2 with rfl | rfl <;> simp_all
    · exact .inl (.inr h1)
  intro u v w huv huw hvw
  by_cases h1 : stage v ≤ stage u ∧ stage w ≤ stage u
  · exact key u v w huv huw hvw h1.1 h1.2
  by_cases h2 : stage u ≤ stage v ∧ stage w ≤ stage v
  · exact (key v u w huv.symm hvw huw h2.1 h2.2).subset fun x h => ⟨h.2.1, h.1, h.2.2⟩
  · exact (key w u v huw.symm hvw.symm huv (by omega) (by omega)).subset fun x h =>
      ⟨h.2.2, h.1, h.2.1⟩

/-! ## Universality -/

variable {α : Type*} {G : SimpleGraph α}

/-- An embedding of the strong set `Q` that satisfies property (∗) of the written proof. -/
structure Good (G : SimpleGraph α) (Q : Finset α) (f : α → CapVertex) : Prop where
  strong : Strong G Q
  inj : ∀ x ∈ Q, ∀ y ∈ Q, f x = f y → x = y
  adj : ∀ x ∈ Q, ∀ y ∈ Q, G.Adj x y → capGraph.Adj (f x) (f y)
  cap : ∀ x ∈ Q, ∀ a b c i, f x = .cap a b c i → ∃ a' ∈ Q, ∃ b' ∈ Q, ∃ c' ∈ Q,
    f a' = a ∧ f b' = b ∧ f c' = c ∧ G.Adj x a' ∧ G.Adj x b' ∧ G.Adj x c'
  ne : ∀ x ∈ Q, f x ≠ .none

variable [DecidableEq α]

lemma three_nbrs {x : α} {Q : Finset α} (h : 3 ≤ deg G x Q) : ∃ a ∈ Q, ∃ b ∈ Q, ∃ c ∈ Q,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c := by
  classical
  obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq h
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := card_eq_three.1 hT3
  obtain ⟨ha, ha'⟩ := mem_filter.1 (hT (show a ∈ _ by simp))
  obtain ⟨hb, hb'⟩ := mem_filter.1 (hT (show b ∈ _ by simp))
  obtain ⟨hc, hc'⟩ := mem_filter.1 (hT (show c ∈ _ by simp))
  exact ⟨a, ha, b, hb, c, hc, h1, h2, h3, ha', hb', hc'⟩

/-- A vertex with three neighbours in `Q` is mapped to a cap that is not used yet. -/
lemma Good.insert (hG : MinorFree G) {Q : Finset α} {f : α → CapVertex} (h : Good G Q f) {x : α}
    (hx : x ∉ Q) (h3 : 3 ≤ deg G x Q) :
    ∃ f', Good G (insert x Q) f' ∧ ∀ y ∈ Q, f' y = f y := by
  classical
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hxa, hxb, hxc⟩ := three_nbrs h3
  -- `x` has no other neighbours in `Q`
  have hN : ∀ y ∈ Q, G.Adj x y → y = a ∨ y = b ∨ y = c := by
    intro y hy hxy
    by_contra! hne
    have h1 := h.strong {x} (by simpa using hx)
    rw [inc_singleton_self, inc_singleton_left, card_singleton] at h1
    have h2 : ({y, a, b, c} : Finset α) ⊆ Q.filter (G.Adj x) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact mem_filter.2 ⟨by assumption, by assumption⟩
    have h4 := card_le_card h2
    rw [card_insert_of_notMem (by simp [hne]), card_insert_of_notMem (by simp [hab, hac]),
      card_insert_of_notMem (by simp [hbc]), card_singleton] at h4
    unfold deg at h1
    omega
  have hcap : ∀ y ∈ Q, ∀ i, f y = .cap (f a) (f b) (f c) i → G.Adj y a ∧ G.Adj y b ∧ G.Adj y c := by
    intro y hy i hi
    obtain ⟨a', ha', b', hb', c', hc', h1, h2, h3, h4, h5, h6⟩ := h.cap y hy _ _ _ _ hi
    rw [h.inj _ ha' _ ha h1] at h4
    rw [h.inj _ hb' _ hb h2] at h5
    rw [h.inj _ hc' _ hc h3] at h6
    exact ⟨h4, h5, h6⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ y ∈ Q, f y ≠ .cap (f a) (f b) (f c) i := by
    by_contra! hall
    obtain ⟨y, hy, hy'⟩ := hall false
    obtain ⟨z, hz, hz'⟩ := hall true
    have hyz : y ≠ z := by rintro rfl; rw [hy'] at hz'; simp at hz'
    obtain ⟨y1, y2, y3⟩ := hcap y hy _ hy'
    obtain ⟨z1, z2, z3⟩ := hcap z hz _ hz'
    have hxy : x ≠ y := fun e => hx (e ▸ hy)
    have hxz : x ≠ z := fun e => hx (e ▸ hz)
    refine hG.2 (isMinor_K33 (A := ![{x}, {y}, {z}]) (t := ![a, b, c]) ?_ ?_ ?_ ?_ ?_)
    · intro i; fin_cases i <;> exact connected_singleton _
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | exact Set.disjoint_singleton.2 (by assumption)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hij (by assumption)
        | exact absurd hij.symm (by assumption)
    · intro i j
      fin_cases i <;> fin_cases j <;> first
        | exact hxa.ne'
        | exact hxb.ne'
        | exact hxc.ne'
        | exact y1.ne'
        | exact y2.ne'
        | exact y3.ne'
        | exact z1.ne'
        | exact z2.ne'
        | exact z3.ne'
    · intro i j
      fin_cases i <;> fin_cases j <;> exact ⟨_, rfl, Adj.symm (by assumption)⟩
  let f' := Function.update f x (.cap (f a) (f b) (f c) i)
  have hf : ∀ y ∈ Q, f' y = f y := fun y hy => Function.update_of_ne (fun e => hx (by rwa [← e])) _ _
  have hfx : f' x = .cap (f a) (f b) (f c) i := Function.update_self _ _ _
  have hadj : ∀ y ∈ Q, G.Adj x y → capGraph.Adj (f' x) (f' y) := by
    intro y hy hxy
    rw [hfx, hf y hy]
    refine .inl ?_
    rcases hN y hy hxy with rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
  refine ⟨f', ⟨h.strong.insert hx h3, ?_, ?_, ?_, ?_⟩, hf⟩
  · intro y hy z hz e
    rcases mem_insert.1 hy with e1 | hy' <;> rcases mem_insert.1 hz with e2 | hz'
    · rw [e1, e2]
    · rw [e1, hfx, hf z hz'] at e; exact absurd e.symm (hi z hz')
    · rw [e2, hfx, hf y hy'] at e; exact absurd e (hi y hy')
    · rw [hf y hy', hf z hz'] at e; exact h.inj y hy' z hz' e
  · intro y hy z hz e
    rcases mem_insert.1 hy with e1 | hy' <;> rcases mem_insert.1 hz with e2 | hz'
    · exact absurd (e1.trans e2.symm) e.ne
    · rw [e1] at e ⊢; exact hadj z hz' e
    · rw [e2] at e ⊢; exact (hadj y hy' e.symm).symm
    · rw [hf y hy', hf z hz']; exact h.adj y hy' z hz' e
  · intro y hy a₁ b₁ c₁ i₁ e
    rcases mem_insert.1 hy with rfl | hy
    · rw [hfx] at e
      cases e
      exact ⟨a, by simp [ha], b, by simp [hb], c, by simp [hc], hf a ha, hf b hb, hf c hc, hxa, hxb, hxc⟩
    · rw [hf y hy] at e
      obtain ⟨a', ha', b', hb', c', hc', h1, h2, h3, h4⟩ := h.cap y hy _ _ _ _ e
      exact ⟨a', by simp [ha'], b', by simp [hb'], c', by simp [hc'], by rw [hf a' ha', h1],
        by rw [hf b' hb', h2], by rw [hf c' hc', h3], h4⟩
  · intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · rw [hfx]; simp
    · rw [hf y hy]; exact h.ne y hy

lemma two_values {x : α} {Q : Finset α} (f : α → CapVertex) (h : deg G x Q ≤ 2) :
    ∃ p q, ∀ y ∈ Q, G.Adj x y → f y = p ∨ f y = q := by
  classical
  have e : ∀ y ∈ Q, G.Adj x y → y ∈ Q.filter (G.Adj x) := fun y hy h => mem_filter.2 ⟨hy, h⟩
  unfold deg at h
  rcases (show (Q.filter (G.Adj x)).card = 0 ∨ (Q.filter (G.Adj x)).card = 1 ∨
    (Q.filter (G.Adj x)).card = 2 by omega) with h | h | h
  · rw [card_eq_zero.1 h] at e
    exact ⟨.none, .none, fun y hy hxy => absurd (e y hy hxy) (by simp)⟩
  · obtain ⟨a, ha⟩ := card_eq_one.1 h
    rw [ha] at e
    exact ⟨f a, f a, fun y hy hxy => .inl (by rw [mem_singleton.1 (e y hy hxy)])⟩
  · obtain ⟨a, b, -, hab⟩ := card_eq_two.1 h
    rw [hab] at e
    refine ⟨f a, f b, fun y hy hxy => ?_⟩
    have := e y hy hxy
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    exacts [.inl rfl, .inr rfl]

/-- If no vertex of `S` has three neighbours in `Q`, all of `S` is mapped to a new block. -/
lemma Good.union {Q S : Finset α} {f : α → CapVertex} (h : Good G Q f) (hS : Strong G S) (hQS : Q ⊆ S)
    (h2 : ∀ x ∈ S, x ∉ Q → deg G x Q ≤ 2) : ∃ f', Good G S f' ∧ ∀ y ∈ Q, f' y = f y := by
  classical
  let R := S \ Q
  let e := R.equivFin
  have hR : ∀ x : R, x.1 ∈ S ∧ x.1 ∉ Q := fun x => mem_sdiff.1 x.2
  have hl : ∀ i : Fin R.card, ∃ p q, ∀ y ∈ Q, G.Adj (e.symm i).1 y → f y = p ∨ f y = q := fun i =>
    two_values f (h2 _ (hR _).1 (hR _).2)
  choose l₁ l₂ hl using hl
  let A : Fin R.card → Fin R.card → Bool := fun i j => decide (G.Adj (e.symm i).1 (e.symm j).1)
  obtain ⟨k, hk⟩ := (Q.image fun y => copyNumber (f y)).exists_notMem
  let g : R → CapVertex := fun x => .block R.card A l₁ l₂ k (e x)
  have hgQ : ∀ x, ∀ y ∈ Q, f y ≠ g x := fun x y hy he => hk (mem_image.2 ⟨y, hy, by rw [he]; rfl⟩)
  let f' : α → CapVertex := fun x => if hx : x ∈ R then g ⟨x, hx⟩ else f x
  have hf : ∀ y ∈ Q, f' y = f y := fun y hy => dite_eq_right fun h => (mem_sdiff.1 h).2 hy
  have hg : ∀ x : R, f' x = g x := fun x => dite_eq_left x.2
  have hcase : ∀ y ∈ S, y ∈ Q ∨ ∃ x : R, y = x := fun y hy => by
    by_cases hyQ : y ∈ Q
    exacts [.inl hyQ, .inr ⟨⟨y, mem_sdiff.2 ⟨hy, hyQ⟩⟩, rfl⟩]
  have hadj : ∀ x : R, ∀ y ∈ Q, G.Adj x y → capGraph.Adj (f' x) (f' y) := by
    intro x y hy hxy
    rw [hg, hf y hy]
    exact .inl ⟨h.ne y hy, hl (e x) y hy (by rwa [e.symm_apply_apply])⟩
  refine ⟨f', ⟨hS, ?_, ?_, ?_, ?_⟩, hf⟩
  · intro y hy z hz he
    rcases hcase y hy with hy | ⟨y, rfl⟩ <;> rcases hcase z hz with hz | ⟨z, rfl⟩
    · rw [hf y hy, hf z hz] at he; exact h.inj y hy z hz he
    · rw [hf y hy, hg] at he; exact absurd he (hgQ z y hy)
    · rw [hf z hz, hg] at he; exact absurd he.symm (hgQ y z hz)
    · rw [hg, hg] at he
      injection he with _ _ _ _ _ he
      rw [e.injective he]
  · intro y hy z hz hyz
    rcases hcase y hy with hy | ⟨y, rfl⟩ <;> rcases hcase z hz with hz | ⟨z, rfl⟩
    · rw [hf y hy, hf z hz]; exact h.adj y hy z hz hyz
    · exact (hadj z y hy hyz.symm).symm
    · exact hadj y z hz hyz
    · rw [hg, hg]
      refine .inr (.inr ⟨_, _, _, _, _, _, _, rfl, rfl, fun he => hyz.ne ?_, .inl ?_⟩)
      · rw [e.injective he]
      · simpa [A] using hyz
  · intro y hy a b c i he
    rcases hcase y hy with hy | ⟨y, rfl⟩
    · rw [hf y hy] at he
      obtain ⟨a', ha', b', hb', c', hc', h1, h2, h3, h4⟩ := h.cap y hy _ _ _ _ he
      exact ⟨a', hQS ha', b', hQS hb', c', hQS hc', by rw [hf a' ha', h1],
        by rw [hf b' hb', h2], by rw [hf c' hc', h3], h4⟩
    · rw [hg] at he; cases he
  · intro y hy
    rcases hcase y hy with hy | ⟨y, rfl⟩
    · rw [hf y hy]; exact h.ne y hy
    · rw [hg]; intro he; cases he

/-- An embedding of a strong set extends to every larger strong set. -/
lemma Good.extend (hG : MinorFree G) {S : Finset α} (hS : Strong G S) (n : ℕ) :
    ∀ (Q : Finset α) (f : α → CapVertex), Good G Q f → Q ⊆ S → (S \ Q).card = n →
      ∃ f', Good G S f' ∧ ∀ y ∈ Q, f' y = f y := by
  induction n with
  | zero =>
    intro Q f h hQS hn
    obtain rfl : Q = S := hQS.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn))
    exact ⟨f, h, fun _ _ => rfl⟩
  | succ n ih =>
    intro Q f h hQS hn
    by_cases hx : ∃ x ∈ S, x ∉ Q ∧ 3 ≤ deg G x Q
    · obtain ⟨x, hxS, hxQ, h3⟩ := hx
      obtain ⟨f', h', hf'⟩ := h.insert hG hxQ h3
      obtain ⟨f'', h'', hf''⟩ := ih _ f' h' (insert_subset hxS hQS) (by
        rw [sdiff_insert, card_erase_of_mem (mem_sdiff.2 ⟨hxS, hxQ⟩), hn]; rfl)
      exact ⟨f'', h'', fun y hy => by rw [hf'' y (mem_insert_of_mem hy), hf' y hy]⟩
    · push Not at hx
      exact h.union hS hQS fun x hxS hxQ => by have := hx x hxS hxQ; omega

omit [DecidableEq α] in
/-- **Lemma 2.** The graph `capGraph` contains every countable graph without `K₅` and `K₃,₃` minors. -/
theorem isContained_capGraph [Countable α] (hG : MinorFree G) : G ⊑ capGraph := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨⟨⟨fun x => (hα.false x).elim, fun {x} => (hα.false x).elim⟩, fun x => (hα.false x).elim⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat α
  let P := {q : Finset α × (α → CapVertex) // Good G q.1 q.2}
  have h0 : Good G ∅ fun _ => .none := ⟨strong_empty hG, by simp, by simp, by simp, by simp⟩
  have step : ∀ (n : ℕ) (q : P), ∃ q' : P, q.1.1 ⊆ q'.1.1 ∧ e n ∈ q'.1.1 ∧
      ∀ y ∈ q.1.1, q'.1.2 y = q.1.2 y := by
    rintro n ⟨⟨Q, f⟩, h⟩
    obtain ⟨S, hS, hS'⟩ := exists_strong hG (Q ∪ {e n})
    obtain ⟨f', h', hf'⟩ := Good.extend hG hS' _ Q f h (subset_union_left.trans hS) rfl
    exact ⟨⟨(S, f'), h'⟩, subset_union_left.trans hS, hS (by simp), hf'⟩
  choose next h1 h2 h3 using step
  let q : ℕ → P := fun n => Nat.rec ⟨(∅, _), h0⟩ next n
  have hq : ∀ n, q (n + 1) = next n (q n) := fun _ => rfl
  have hmono : ∀ n m, n ≤ m → (q n).1.1 ⊆ (q m).1.1 ∧
      ∀ y ∈ (q n).1.1, (q m).1.2 y = (q n).1.2 y := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨Subset.rfl, fun _ _ => rfl⟩
    | succ m hm ih =>
      rw [hq]
      exact ⟨ih.1.trans (h1 _ _), fun y hy => by rw [h3 _ _ _ (ih.1 hy), ih.2 y hy]⟩
  have hcover : ∀ x, ∃ n, x ∈ (q n).1.1 := fun x => by
    obtain ⟨n, rfl⟩ := he x
    exact ⟨n + 1, h2 n (q n)⟩
  choose N hN using hcover
  have key : ∀ x y, ∃ m, x ∈ (q m).1.1 ∧ y ∈ (q m).1.1 ∧ (q (N x)).1.2 x = (q m).1.2 x ∧
      (q (N y)).1.2 y = (q m).1.2 y := fun x y =>
    ⟨max (N x) (N y), (hmono _ _ (le_max_left _ _)).1 (hN x), (hmono _ _ (le_max_right _ _)).1 (hN y),
      ((hmono _ _ (le_max_left _ _)).2 x (hN x)).symm, ((hmono _ _ (le_max_right _ _)).2 y (hN y)).symm⟩
  refine ⟨⟨⟨fun x => (q (N x)).1.2 x, fun {x y} hxy => ?_⟩, fun x y hxy => ?_⟩⟩
  · obtain ⟨m, hx, hy, ex, ey⟩ := key x y
    rw [ex, ey]
    exact (q m).2.adj x hx y hy hxy
  · obtain ⟨m, hx, hy, ex, ey⟩ := key x y
    have hxy : (q (N x)).1.2 x = (q (N y)).1.2 y := hxy
    rw [ex, ey] at hxy
    exact (q m).2.inj x hx y hy hxy

end LeastPlanarUniversal

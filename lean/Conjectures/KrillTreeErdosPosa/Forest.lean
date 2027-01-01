import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Logic.Function.Iterate

/-!
# Rooted forests

A rooted forest is given by the parent and the level of each vertex. A tree with a chosen root gives
such a forest with one vertex of level `0`, and every such forest gives a tree (`Forest.ofTree`,
`Forest.isTree`).

`BLe S v T w` says that the branch of `S` at `v` has a rooted embedding into the branch of `T`
at `w`.
-/

universe u v w

namespace KrillTreeErdosPosa

open Set

/-- A rooted forest. Roots are the vertices of level `0`. They are their own parents. -/
structure Forest (V : Type u) where
  /-- the parent of a vertex -/
  par : V → V
  /-- the level of a vertex -/
  lev : V → ℕ
  par_root : ∀ v, lev v = 0 → par v = v
  lev_par : ∀ v, lev v ≠ 0 → lev (par v) + 1 = lev v

namespace Forest

variable {V : Type u} {W : Type v} {X : Type w}

/-- `c` is a child of `v`. -/
def Child (T : Forest V) (v c : V) : Prop := T.lev c ≠ 0 ∧ T.par c = v

theorem Child.lev {T : Forest V} {v c : V} (h : T.Child v c) : T.lev c = T.lev v + 1 := by
  rw [← h.2, T.lev_par c h.1]

theorem Child.ne {T : Forest V} {v c : V} (h : T.Child v c) : v ≠ c := by
  rintro rfl; have := h.lev; omega

/-- `w` lies in the branch at `v`. -/
def Desc (T : Forest V) (v w : V) : Prop := ∃ n, T.par^[n] w = v

theorem desc_refl (T : Forest V) (v : V) : T.Desc v v := ⟨0, rfl⟩

theorem Desc.trans {T : Forest V} {a b c : V} (h : T.Desc a b) (h' : T.Desc b c) : T.Desc a c := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨n, rfl⟩ := h'
  exact ⟨m + n, Function.iterate_add_apply _ _ _ _⟩

theorem desc_par (T : Forest V) (v : V) : T.Desc (T.par v) v := ⟨1, rfl⟩

theorem Child.desc {T : Forest V} {v c : V} (h : T.Child v c) : T.Desc v c := h.2 ▸ T.desc_par c

theorem lev_par_le (T : Forest V) (v : V) : T.lev (T.par v) ≤ T.lev v := by
  by_cases h : T.lev v = 0
  · rw [T.par_root v h]
  · have := T.lev_par v h; omega

theorem Desc.lev_le {T : Forest V} {v w : V} (h : T.Desc v w) : T.lev v ≤ T.lev w := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (T.lev_par_le _).trans ih

theorem Desc.of_ne {T : Forest V} {v w : V} (h : T.Desc v w) (hne : w ≠ v) :
    T.lev w ≠ 0 ∧ T.Desc v (T.par w) := by
  obtain ⟨n, hn⟩ := h
  rcases n with _ | n
  · exact absurd hn hne
  refine ⟨fun h0 => hne ?_, n, by rwa [Function.iterate_succ_apply] at hn⟩
  rw [← hn, Function.iterate_fixed (T.par_root w h0)]

theorem Desc.child {T : Forest V} {v w : V} (h : T.Desc v w) (hne : w ≠ v) :
    T.Child (T.par w) w := ⟨(h.of_ne hne).1, rfl⟩

theorem lev_iterate (T : Forest V) (w : V) (n : ℕ) : T.lev (T.par^[n] w) = T.lev w - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : T.lev (T.par^[n] w) = 0
    · rw [T.par_root _ h]; omega
    · have := T.lev_par _ h; omega

theorem Desc.eq_iterate {T : Forest V} {v w : V} (h : T.Desc v w) :
    T.par^[T.lev w - T.lev v] w = v := by
  obtain ⟨n, rfl⟩ := h
  rw [lev_iterate]
  by_cases hn : n ≤ T.lev w
  · rw [show T.lev w - (T.lev w - n) = n by omega]
  · have h0 : T.lev (T.par^[T.lev w] w) = 0 := by rw [lev_iterate]; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (not_le.1 hn).le
    rw [show T.lev w - (T.lev w - n) = T.lev w by omega, hk, Nat.add_comm,
      Function.iterate_add_apply, Function.iterate_fixed (T.par_root _ h0)]

/-- Two vertices of the same level below which the same vertex lies are equal. -/
theorem Desc.unique {T : Forest V} {v v' w : V} (h : T.Desc v w) (h' : T.Desc v' w)
    (hl : T.lev v = T.lev v') : v = v' := by
  rw [← h.eq_iterate, ← h'.eq_iterate, hl]

/-- Induction along a branch. -/
theorem Desc.rec_child {T : Forest V} {v : V} {P : V → Prop} (h0 : P v)
    (h1 : ∀ w, T.Desc v w → w ≠ v → P (T.par w) → P w) : ∀ w, T.Desc v w → P w := by
  intro w
  induction h : T.lev w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro hw
    by_cases hne : w = v
    · exact hne ▸ h0
    · obtain ⟨hl, hd⟩ := hw.of_ne hne
      exact h1 w hw hne (ih _ (by have := T.lev_par w hl; omega) _ rfl hd)

/-- Branches at two different children of a vertex are disjoint. -/
theorem disjoint_children {T : Forest V} {v c c' x : V} (h : T.Child v c) (h' : T.Child v c')
    (hx : T.Desc c x) (hx' : T.Desc c' x) : c = c' :=
  hx.unique hx' (h.lev.trans h'.lev.symm)

/-! ### Rooted embeddings of branches -/

/-- `f` is a rooted embedding of the branch of `S` at `v` into the branch of `T` at `w`. -/
structure IsBranchMap (S : Forest V) (v : V) (T : Forest W) (w : W) (f : V → W) : Prop where
  root : f v = w
  child : ∀ x, S.Desc v x → x ≠ v → T.Child (f (S.par x)) (f x)
  inj : InjOn f {x | S.Desc v x}

/-- The branch of `S` at `v` has a rooted embedding into the branch of `T` at `w`. -/
def BLe (S : Forest V) (v : V) (T : Forest W) (w : W) : Prop := ∃ f, IsBranchMap S v T w f

theorem IsBranchMap.desc {S : Forest V} {v : V} {T : Forest W} {w : W} {f : V → W}
    (h : IsBranchMap S v T w f) : ∀ x, S.Desc v x → T.Desc w (f x) :=
  Desc.rec_child (h.root ▸ T.desc_refl _) fun x hx hne ih => ih.trans (h.child x hx hne).desc

/-- It suffices that a map is injective on the children of each vertex. -/
theorem IsBranchMap.of_siblings {S : Forest V} {v : V} {T : Forest W} {w : W} {f : V → W}
    (h0 : f v = w) (h1 : ∀ x, S.Desc v x → x ≠ v → T.Child (f (S.par x)) (f x))
    (h2 : ∀ x y, S.Desc v x → x ≠ v → S.Desc v y → y ≠ v → S.par x = S.par y → f x = f y → x = y) :
    IsBranchMap S v T w f := by
  have hlev : ∀ x, S.Desc v x → T.lev (f x) + S.lev v = S.lev x + T.lev w :=
    Desc.rec_child (by rw [h0, Nat.add_comm]) fun x hx hne ih => by
      have := (h1 x hx hne).lev
      have := (hx.child hne).lev
      omega
  refine ⟨h0, h1, ?_⟩
  intro x hx
  refine Desc.rec_child (P := fun x => ∀ ⦃y⦄, S.Desc v y → f x = f y → x = y) ?_ ?_ x hx
  · intro y hy hxy
    by_contra hne
    have e1 := hlev v (S.desc_refl v)
    have e2 := hlev y hy
    have e3 := (hy.child (Ne.symm hne)).lev
    have e4 := (hy.of_ne (Ne.symm hne)).2.lev_le
    rw [hxy] at e1
    omega
  · intro x hx hne ih y hy hxy
    have hyv : y ≠ v := by
      rintro rfl
      have e1 := hlev y (S.desc_refl y)
      have e2 := hlev x hx
      have e3 := (hx.child hne).lev
      have e4 := (hx.of_ne hne).2.lev_le
      rw [hxy] at e2
      omega
    refine h2 x y hx hne hy hyv ?_ hxy
    refine ih (hy.of_ne hyv).2 ?_
    rw [← (h1 x hx hne).2, ← (h1 y hy hyv).2, hxy]

theorem BLe.refl (S : Forest V) (v : V) : BLe S v S v :=
  ⟨id, rfl, fun _ hx hne => hx.child hne, injOn_id _⟩

theorem BLe.trans {S : Forest V} {v : V} {T : Forest W} {w : W} {U : Forest X} {x : X}
    (h : BLe S v T w) (h' : BLe T w U x) : BLe S v U x := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨g ∘ f, by simp [hf.root, hg.root], fun y hy hne => ?_, hg.inj.comp hf.inj hf.desc⟩
  have hc := hf.child y hy hne
  have hne' : f y ≠ w := fun e =>
    hne (hf.inj hy (S.desc_refl v) (e.trans hf.root.symm))
  have := hg.child (f y) (hf.desc y hy) hne'
  rwa [hc.2] at this

/-- A rooted embedding of a branch restricts to the smaller branches. -/
theorem IsBranchMap.restrict {S : Forest V} {v : V} {T : Forest W} {w : W} {f : V → W}
    (h : IsBranchMap S v T w f) {x : V} (hx : S.Desc v x) : IsBranchMap S x T (f x) f := by
  refine ⟨rfl, fun y hy hne => h.child y (hx.trans hy) ?_, h.inj.mono fun y hy => hx.trans hy⟩
  rintro rfl
  obtain ⟨m, hm⟩ := hx
  have h1 := Desc.lev_le ⟨m, hm⟩
  have h2 := hy.lev_le
  exact hne (Desc.unique (S.desc_refl y) hy (by omega))

/-! ### The graph of a forest -/

/-- The graph that joins each vertex to its children. -/
def graph (T : Forest V) : SimpleGraph V where
  Adj a b := T.Child a b ∨ T.Child b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact h.ne rfl⟩

theorem graph_adj {T : Forest V} {a b : V} : T.graph.Adj a b ↔ T.Child a b ∨ T.Child b a := Iff.rfl

theorem reachable_of_desc (T : Forest V) {v : V} : ∀ w, T.Desc v w → T.graph.Reachable v w :=
  Desc.rec_child (SimpleGraph.Reachable.refl _) fun _ hw hne ih =>
    ih.trans (SimpleGraph.Adj.reachable (Or.inl (hw.child hne)))

theorem exists_root (T : Forest V) (v : V) : ∃ r, T.lev r = 0 ∧ T.Desc r v :=
  ⟨T.par^[T.lev v] v, by rw [lev_iterate, Nat.sub_self], _, rfl⟩

theorem isAcyclic (T : Forest V) : T.graph.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  have key : ∀ a b, T.Child a b → T.graph.IsBridge s(a, b) := by
    intro a b hab
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨p⟩
    have hstep : ∀ x y, (T.graph \ SimpleGraph.fromEdgeSet {s(a, b)}).Adj x y → ¬ T.Desc b x →
        ¬ T.Desc b y := by
      intro x y hxy hx hy
      have hxy' := (SimpleGraph.sdiff_adj _ _ _ _).1 hxy
      rcases hxy'.1 with h | h
      · by_cases hyb : y = b
        · subst hyb
          have : x = a := h.2.symm.trans hab.2
          subst this
          exact hxy'.2 (by simp [h.ne])
        · exact hx (h.2 ▸ (hy.of_ne hyb).2)
      · exact hx (hy.trans h.desc)
    have hw : ∀ x y, (T.graph \ SimpleGraph.fromEdgeSet {s(a, b)}).Walk x y → ¬ T.Desc b x →
        ¬ T.Desc b y := by
      intro x y q
      induction q with
      | nil => exact id
      | cons h _ ih => exact fun hx => ih (hstep _ _ h hx)
    refine hw a b p (fun h => ?_) (T.desc_refl b)
    have := h.lev_le
    have := hab.lev
    omega
  intro a b h
  rcases h with h | h
  · exact key a b h
  · rw [Sym2.eq_swap]; exact key b a h

/-- A forest with one root is a tree. -/
theorem isTree (T : Forest V) (r : V) (hr : ∀ v, T.lev v = 0 → v = r) : T.graph.IsTree where
  isAcyclic := T.isAcyclic
  connected := by
    have h : ∀ v, T.graph.Reachable r v := fun v => by
      obtain ⟨s, hs, hsv⟩ := T.exists_root v
      obtain rfl := hr s hs
      exact T.reachable_of_desc v hsv
    have : Nonempty V := ⟨r⟩
    exact ⟨fun a b => (h a).symm.trans (h b)⟩

/-- Every tree with a chosen root comes from a rooted forest. -/
theorem ofTree {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    ∃ T : Forest V, T.graph = G ∧ ∀ v, T.lev v = 0 ↔ v = r := by
  classical
  have hdist : ∀ v w, G.Adj v w → G.dist r v = G.dist r w + 1 ∨ G.dist r w = G.dist r v + 1 :=
    fun v w h => hG.dist_eq_dist_add_one_of_adj r h
  have h0 : ∀ v, G.dist r v = 0 ↔ v = r := fun v => by
    rw [hG.connected.dist_eq_zero_iff, eq_comm]
  have hpar : ∀ v, G.dist r v ≠ 0 → ∃ w, G.Adj w v ∧ G.dist r w + 1 = G.dist r v := by
    intro v hv
    obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist v r
    cases p with
    | nil => exact absurd ((h0 _).2 rfl) hv
    | @cons _ w _ h q =>
      refine ⟨w, h.symm, ?_⟩
      have h1 : G.dist r w ≤ q.length := by
        rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hp
      rcases hdist v w h with h2 | h2 <;> omega
  have huniq : ∀ v w w', G.Adj w v → G.dist r w + 1 = G.dist r v → G.Adj w' v →
      G.dist r w' + 1 = G.dist r v → w = w' := by
    intro v w w' hw h1 hw' h1'
    have aux : ∀ w, G.Adj w v → G.dist r w + 1 = G.dist r v →
        ∃ p : G.Walk v r, p.IsPath ∧ p.snd = w := by
      intro w hw h1
      obtain ⟨p, hp, hpl⟩ := hG.connected.exists_path_of_dist w r
      refine ⟨SimpleGraph.Walk.cons hw.symm p, ?_, by simp⟩
      apply SimpleGraph.Walk.isPath_of_length_eq_dist
      rw [SimpleGraph.Walk.length_cons, hpl, SimpleGraph.dist_comm, h1, SimpleGraph.dist_comm]
    obtain ⟨p, hp, rfl⟩ := aux w hw h1
    obtain ⟨q, hq, rfl⟩ := aux w' hw' h1'
    rw [(hG.existsUnique_path v r).unique hp hq]
  let par : V → V := fun v => if h : G.dist r v ≠ 0 then (hpar v h).choose else v
  have hpar1 : ∀ v, G.dist r v ≠ 0 → G.Adj (par v) v ∧ G.dist r (par v) + 1 = G.dist r v := by
    intro v h
    simp only [par, h, ne_eq, not_false_eq_true, ↓reduceDIte]
    exact (hpar v h).choose_spec
  refine ⟨⟨par, G.dist r, fun v h => by simp only [par, h, ne_eq, not_true_eq_false, ↓reduceDIte], fun v h => (hpar1 v h).2⟩, ?_, h0⟩
  have hc : ∀ a b, G.Adj a b → G.dist r b = G.dist r a + 1 → par b = a := fun a b hab h =>
    huniq b _ _ (hpar1 b (by omega)).1 (hpar1 b (by omega)).2 hab h.symm
  ext a b
  rw [graph_adj]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact h' ▸ (hpar1 b h).1
    · exact h' ▸ (hpar1 a h).1.symm
  · intro h
    rcases hdist a b h with h' | h'
    · exact Or.inr ⟨by change G.dist r a ≠ 0; omega, hc b a h.symm h'⟩
    · exact Or.inl ⟨by change G.dist r b ≠ 0; omega, hc a b h h'⟩

/-- A subgraph embedding that sends root to root is a rooted embedding. -/
theorem isBranchMap_of_copy {S : Forest V} {T : Forest W} {r : V} {s : W}
    (hs : T.lev s = 0) (f : SimpleGraph.Copy S.graph T.graph) (hf : f r = s) :
    IsBranchMap S r T s f := by
  have h1 : ∀ x, S.Desc r x → x ≠ r → T.Child (f (S.par x)) (f x) := by
    intro x
    induction h : S.lev x using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      intro hx hne
      have hc := hx.child hne
      have hadj : T.graph.Adj (f (S.par x)) (f x) := f.toHom.map_adj (Or.inl hc)
      rcases hadj with h' | h'
      · exact h'
      exfalso
      by_cases hp : S.par x = r
      · exact h'.1 (by rw [hp, hf, hs])
      · have h2 := ih _ (by have := hc.lev; omega) (S.par x) rfl (hx.of_ne hne).2 hp
        have h3 : f (S.par (S.par x)) = f x := h2.2.symm.trans h'.2
        have h4 : S.par (S.par x) = x := f.injective h3
        have h5 := S.lev_par_le (S.par x)
        have h6 := hc.lev
        rw [h4] at h5
        omega
  exact ⟨hf, h1, f.injective.injOn⟩

/-- A rooted embedding of a tree gives a subgraph embedding. -/
theorem BLe.copy {S : Forest V} {T : Forest W} {r : V} {s : W} (hr : ∀ v, S.lev v = 0 → v = r)
    (h : BLe S r T s) : ∃ f : SimpleGraph.Copy S.graph T.graph, f r = s := by
  obtain ⟨f, hf⟩ := h
  have hd : ∀ v, S.Desc r v := fun v => by
    obtain ⟨t, ht, htv⟩ := S.exists_root v
    exact hr t ht ▸ htv
  have hc : ∀ a b, S.Child a b → T.Child (f a) (f b) := fun a b hab => by
    have := hf.child b (hd b) fun e => by
      have h1 := (hd a).lev_le
      have h2 := hab.lev
      rw [e] at h2
      omega
    rwa [hab.2] at this
  exact ⟨⟨⟨f, fun {a b} h => h.imp (hc a b) (hc b a)⟩, fun a b h => hf.inj (hd a) (hd b) h⟩, hf.root⟩

/-- The disjoint union of rooted forests. -/
def sigma {ι : Type w} {V : ι → Type u} (T : ∀ i, Forest (V i)) : Forest (Σ i, V i) where
  par x := ⟨x.1, (T x.1).par x.2⟩
  lev x := (T x.1).lev x.2
  par_root x h := by rw [(T x.1).par_root x.2 h]
  lev_par x h := (T x.1).lev_par x.2 h

theorem sigma_desc {ι : Type w} {V : ι → Type u} (T : ∀ i, Forest (V i)) {i : ι} {v w : V i}
    (h : (T i).Desc v w) : (sigma T).Desc ⟨i, v⟩ ⟨i, w⟩ := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨n, ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

theorem BLe.of_sigma {ι : Type w} {V : ι → Type u} {T : ∀ i, Forest (V i)} {i j : ι} {v : V i}
    {w : V j} (h : BLe (sigma T) ⟨i, v⟩ (sigma T) ⟨j, w⟩) : BLe (T i) v (T j) w := by
  obtain ⟨f, hf⟩ := h
  have hj : ∀ x, (T i).Desc v x → (f ⟨i, x⟩).1 = j := by
    refine Desc.rec_child (by rw [hf.root]) fun x hx hne ih => ?_
    have := (hf.child ⟨i, x⟩ (sigma_desc T hx) (by simpa using hne)).2
    rw [← ih]
    have h1 : ((sigma T).par (f ⟨i, x⟩)).1 = (f ((sigma T).par ⟨i, x⟩)).1 := by rw [this]
    exact h1
  have hg : ∀ x, ∃ y : V j, (T i).Desc v x → f ⟨i, x⟩ = ⟨j, y⟩ := fun x => by
    by_cases hx : (T i).Desc v x
    · have := hj x hx
      generalize f ⟨i, x⟩ = z at this ⊢
      obtain ⟨k, y⟩ := z
      obtain rfl : k = j := this
      exact ⟨y, fun _ => rfl⟩
    · exact ⟨w, fun h => absurd h hx⟩
  choose g hg using hg
  refine ⟨g, ?_, fun x hx hne => ?_, fun x hx y hy hxy => ?_⟩
  · have := (hg v (desc_refl _ v)).symm.trans hf.root
    simpa using this
  · have h1 := hf.child ⟨i, x⟩ (sigma_desc T hx) (by simpa using hne)
    have h2 : f ((sigma T).par ⟨i, x⟩) = _ := hg _ (hx.of_ne hne).2
    rw [hg x hx, h2] at h1
    exact ⟨h1.1, by simpa [sigma] using h1.2⟩
  · have h1 := hf.inj (sigma_desc T hx) (sigma_desc T hy) (by rw [hg x hx, hg y hy, hxy])
    simpa using h1

end Forest

end KrillTreeErdosPosa

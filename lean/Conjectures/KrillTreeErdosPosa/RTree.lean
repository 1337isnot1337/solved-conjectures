import Conjectures.KrillTreeErdosPosa.Forest
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Rayless rooted trees

Rooted trees without infinite paths as an inductive type `RT`. The relation `RT.le` is rooted
embeddability, and `RT.ple` is embeddability by a map that is not surjective. The file proves that
these relations agree with embeddings of graphs, and that every rooted tree without infinite
paths is isomorphic to an element of `RT`.
-/

universe u v

namespace KrillTreeErdosPosa

open Set Forest

/-- Rooted trees without infinite paths. `RT.mk ι f` has a root whose branches are the `f i`. -/
inductive RT : Type (u + 1)
  | mk (ι : Type u) (f : ι → RT) : RT

/-! ### A new root -/

section Node

variable {ι : Type u} {V : ι → Type u} (F : ∀ i, Forest (V i))

open Classical in
/-- The disjoint union of forests with a new root. -/
noncomputable def node : Forest (Option (Σ i, V i)) where
  par
    | none => none
    | some x => if (F x.1).lev x.2 = 0 then none else some ⟨x.1, (F x.1).par x.2⟩
  lev
    | none => 0
    | some x => (F x.1).lev x.2 + 1
  par_root
    | none, _ => rfl
    | some x, h => by simp at h
  lev_par
    | none, h => absurd rfl h
    | some x, _ => by
        by_cases h : (F x.1).lev x.2 = 0
        · simp [h]
        · simp [h, (F x.1).lev_par x.2 h]

variable {F}

@[simp] theorem node_lev_none : (node F).lev none = 0 := rfl

@[simp] theorem node_lev_some (x : Σ i, V i) : (node F).lev (some x) = (F x.1).lev x.2 + 1 := rfl

theorem node_par_root {i : ι} {v : V i} (h : (F i).lev v = 0) :
    (node F).par (some ⟨i, v⟩) = none := by simp [node, h]

theorem node_par_some {i : ι} {v : V i} (h : (F i).lev v ≠ 0) :
    (node F).par (some ⟨i, v⟩) = some ⟨i, (F i).par v⟩ := by simp [node, h]

theorem node_child_some {i : ι} {v : V i} {y : Option (Σ i, V i)} :
    (node F).Child (some ⟨i, v⟩) y ↔ ∃ c, y = some ⟨i, c⟩ ∧ (F i).Child v c := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases y with _ | ⟨j, c⟩
    · exact absurd rfl h1
    by_cases h : (F j).lev c = 0
    · rw [node_par_root h] at h2; cases h2
    · rw [node_par_some h] at h2
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj (Option.some.inj h2)
      exact ⟨c, rfl, h, eq_of_heq h2⟩
  · rintro ⟨c, rfl, h1, h2⟩
    exact ⟨by simp, by rw [node_par_some h1, h2]⟩

theorem node_child_none {y : Option (Σ i, V i)} :
    (node F).Child none y ↔ ∃ i, ∃ r, y = some ⟨i, r⟩ ∧ (F i).lev r = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases y with _ | ⟨j, c⟩
    · exact absurd rfl h1
    by_cases h : (F j).lev c = 0
    · exact ⟨j, c, rfl, h⟩
    · rw [node_par_some h] at h2; cases h2
  · rintro ⟨i, r, rfl, h⟩
    exact ⟨by simp, node_par_root h⟩

theorem node_desc {i : ι} {v : V i} {y : Option (Σ i, V i)} :
    (node F).Desc (some ⟨i, v⟩) y ↔ ∃ x, y = some ⟨i, x⟩ ∧ (F i).Desc v x := by
  constructor
  · intro h
    refine Desc.rec_child (T := node F) (v := some ⟨i, v⟩)
      (P := fun y => ∃ x, y = some ⟨i, x⟩ ∧ (F i).Desc v x) ⟨v, rfl, desc_refl _ v⟩ ?_ y h
    intro y hy hne ⟨x, hx, hvx⟩
    have hc := hy.child hne
    rw [hx, node_child_some] at hc
    obtain ⟨c, rfl, hc⟩ := hc
    exact ⟨c, rfl, hvx.trans hc.desc⟩
  · rintro ⟨x, rfl, hx⟩
    revert x
    refine Desc.rec_child (desc_refl _ _) fun x hx hne ih => ih.trans ?_
    exact (node_child_some.2 ⟨x, rfl, hx.child hne⟩).desc

variable {κ : Type u} {W : κ → Type u} {G : ∀ i, Forest (W i)}

theorem isBranchMap_node {i : ι} {v : V i} {j : κ} {w : W j}
    {f : Option (Σ i, V i) → Option (Σ i, W i)}
    (hf : IsBranchMap (node F) (some ⟨i, v⟩) (node G) (some ⟨j, w⟩) f) :
    ∃ g, IsBranchMap (F i) v (G j) w g ∧ ∀ x, (F i).Desc v x → f (some ⟨i, x⟩) = some ⟨j, g x⟩ := by
  have hg : ∀ x, ∃ y, (F i).Desc v x → f (some ⟨i, x⟩) = some ⟨j, y⟩ ∧ (G j).Desc w y := fun x => by
    by_cases hx : (F i).Desc v x
    · obtain ⟨y, hy, hy'⟩ := node_desc.1 (hf.desc _ (node_desc.2 ⟨x, rfl, hx⟩))
      exact ⟨y, fun _ => ⟨hy, hy'⟩⟩
    · exact ⟨w, fun h => absurd h hx⟩
  choose g hg using hg
  refine ⟨g, ⟨?_, fun x hx hne => ?_, fun x hx y hy hxy => ?_⟩, fun x hx => (hg x hx).1⟩
  · have := (hg v (desc_refl _ v)).1.symm.trans hf.root
    simpa using this
  · have hc := hx.child hne
    have h1 := hf.child _ (node_desc.2 ⟨x, rfl, hx⟩) (by simpa using hne)
    rw [node_par_some hc.1, (hg x hx).1, (hg _ (hx.of_ne hne).2).1, node_child_some] at h1
    obtain ⟨c, h2, h3⟩ := h1
    obtain rfl : g x = c := by simpa using h2
    exact h3
  · have h1 := hf.inj (node_desc.2 ⟨x, rfl, hx⟩) (node_desc.2 ⟨y, rfl, hy⟩)
      (by rw [(hg x hx).1, (hg y hy).1, hxy])
    simpa using h1

end Node

theorem Forest.desc_of_root {V : Type u} {T : Forest V} {r : V} (hr : ∀ v, T.lev v = 0 → v = r)
    (v : V) : T.Desc r v := by
  obtain ⟨t, ht, htv⟩ := T.exists_root v
  exact hr t ht ▸ htv

/-- A surjective rooted embedding has an inverse. -/
theorem Forest.IsBranchMap.exists_inverse {V : Type u} {W : Type v} {S : Forest V} {v : V}
    {T : Forest W} {w : W} {f : V → W} (hf : IsBranchMap S v T w f)
    (hs : ∀ y, T.Desc w y → ∃ x, S.Desc v x ∧ f x = y) : BLe T w S v := by
  have hg : ∀ y, ∃ x, T.Desc w y → S.Desc v x ∧ f x = y := fun y => by
    by_cases hy : T.Desc w y
    · obtain ⟨x, hx⟩ := hs y hy
      exact ⟨x, fun _ => hx⟩
    · exact ⟨v, fun h => absurd h hy⟩
  choose g hg using hg
  have hgw : g w = v :=
    hf.inj (hg w (T.desc_refl w)).1 (S.desc_refl v) ((hg w (T.desc_refl w)).2.trans hf.root.symm)
  refine ⟨g, hgw, fun y hy hne => ?_, fun x hx y hy hxy => ?_⟩
  · have hne' : g y ≠ v := fun e => hne (by rw [← (hg y hy).2, e, hf.root])
    have h1 := hf.child _ (hg y hy).1 hne'
    rw [(hg y hy).2] at h1
    have h2 : g (T.par y) = S.par (g y) := by
      refine hf.inj (hg _ (hy.of_ne hne).2).1 ((hg y hy).1.of_ne hne').2 ?_
      rw [(hg _ (hy.of_ne hne).2).2, h1.2]
    rw [h2]
    exact (hg y hy).1.child hne'
  · rw [← (hg x hx).2, ← (hg y hy).2, hxy]

namespace RT

/-- The vertices of a rayless rooted tree. -/
def V : RT.{u} → Type u
  | mk _ f => Option (Σ i, V (f i))

/-- The root. -/
def root : ∀ T : RT.{u}, V T
  | mk _ _ => none

/-- The rooted forest given by an element of `RT`. -/
noncomputable def forest : ∀ T : RT.{u}, Forest (V T)
  | mk _ f => node fun i => forest (f i)

theorem lev_eq_zero : ∀ (T : RT.{u}) (v : V T), (forest T).lev v = 0 ↔ v = root T
  | mk _ _, none => ⟨fun _ => rfl, fun _ => rfl⟩
  | mk _ _, some x => by
      constructor
      · intro h; exact absurd h (Nat.succ_ne_zero _)
      · intro h; cases h

theorem desc_root (T : RT.{u}) (v : V T) : (forest T).Desc (root T) v :=
  desc_of_root (fun v h => (lev_eq_zero T v).1 h) v

/-- The branches at the root of `T` at level one. -/
theorem child_root {ι : Type u} {f : ι → RT.{u}} {y : V (mk ι f)} :
    (forest (mk ι f)).Child none y ↔ ∃ i, y = some ⟨i, root (f i)⟩ := by
  refine (node_child_none (F := fun i => forest (f i))).trans ?_
  constructor
  · rintro ⟨i, r, rfl, h⟩
    exact ⟨i, by rw [(lev_eq_zero _ _).1 h]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, _, rfl, (lev_eq_zero _ _).2 rfl⟩

/-- Rooted embeddability. -/
def le : RT.{u} → RT.{u} → Prop
  | mk ι f, mk κ g => ∃ σ : ι ↪ κ, ∀ i, le (f i) (g (σ i))

/-- Rooted embeddability by a map that is not surjective. -/
def ple : RT.{u} → RT.{u} → Prop
  | mk ι f, mk κ g => ∃ σ : ι ↪ κ, (∀ i, le (f i) (g (σ i))) ∧
      (¬ Function.Surjective σ ∨ ∃ i, ple (f i) (g (σ i)))

theorem le_refl : ∀ T : RT.{u}, le T T
  | mk _ f => ⟨Function.Embedding.refl _, fun i => le_refl (f i)⟩

theorem le_trans : ∀ {S T U : RT.{u}}, le S T → le T U → le S U
  | mk _ _, mk _ _, mk _ _, ⟨σ, hσ⟩, ⟨τ, hτ⟩ => ⟨σ.trans τ, fun i => le_trans (hσ i) (hτ (σ i))⟩

theorem ple_of_le_of_ple : ∀ {S T U : RT.{u}}, le S T → ple T U → ple S U
  | mk ι _, mk κ _, mk _ _, ⟨σ, hσ⟩, ⟨τ, hτ, h⟩ => by
    refine ⟨σ.trans τ, fun i => le_trans (hσ i) (hτ (σ i)), ?_⟩
    by_cases hs : Function.Surjective σ
    · rcases h with h | ⟨k, hk⟩
      · exact Or.inl fun h' => h (Function.Surjective.of_comp h')
      · obtain ⟨i, rfl⟩ := hs k
        exact Or.inr ⟨i, ple_of_le_of_ple (hσ i) hk⟩
    · refine Or.inl fun h' => hs fun k => ?_
      obtain ⟨i, hi⟩ := h' (τ k)
      exact ⟨i, τ.injective hi⟩

theorem ple_of_ple_of_le : ∀ {S T U : RT.{u}}, ple S T → le T U → ple S U
  | mk ι _, mk κ _, mk _ _, ⟨σ, hσ, h⟩, ⟨τ, hτ⟩ => by
    refine ⟨σ.trans τ, fun i => le_trans (hσ i) (hτ (σ i)), ?_⟩
    rcases h with h | ⟨i, hi⟩
    · refine Or.inl fun h' => h fun k => ?_
      obtain ⟨i, hi⟩ := h' (τ k)
      exact ⟨i, τ.injective hi⟩
    · exact Or.inr ⟨i, ple_of_ple_of_le hi (hτ _)⟩

/-- A rooted embedding of graphs gives `le`, and `ple` if it is not surjective. -/
theorem le_of_isBranchMap : ∀ {S T : RT.{u}} {f : V S → V T},
    IsBranchMap (forest S) (root S) (forest T) (root T) f →
      le S T ∧ (¬ Function.Surjective f → ple S T)
  | mk ι f, mk κ g, h, hh => by
    have h1 : ∀ i, ∃ j, h (some ⟨i, root (f i)⟩) = some ⟨j, root (g j)⟩ := by
      intro i
      have hc := (child_root (f := f)).2 ⟨i, rfl⟩
      have h2 := hh.child (some ⟨i, root (f i)⟩) (desc_root (mk ι f) _) (by intro e; cases e)
      rw [hc.2, show h none = none from hh.root] at h2
      exact child_root.1 h2
    choose σ hσ using h1
    have hinj : Function.Injective σ := by
      intro i j hij
      have := hh.inj (desc_root (mk ι f) _) (desc_root (mk ι f) _)
        ((hσ i).trans (by rw [hij]; exact (hσ j).symm))
      exact (Sigma.mk.inj (Option.some.inj this)).1
    have h2 : ∀ i, ∃ k, IsBranchMap (forest (f i)) (root (f i)) (forest (g (σ i))) (root (g (σ i))) k ∧
        ∀ x, h (some ⟨i, x⟩) = some ⟨σ i, k x⟩ := by
      intro i
      have h3 := hh.restrict (desc_root (mk ι f) (some ⟨i, root (f i)⟩))
      rw [hσ i] at h3
      obtain ⟨k, hk, hk'⟩ := isBranchMap_node (F := fun i => forest (f i))
        (G := fun i => forest (g i)) h3
      exact ⟨k, hk, fun x => hk' x (desc_root _ _)⟩
    choose k hk hk' using h2
    refine ⟨⟨⟨σ, hinj⟩, fun i => (le_of_isBranchMap (hk i)).1⟩, fun hs =>
      ⟨⟨σ, hinj⟩, fun i => (le_of_isBranchMap (hk i)).1, ?_⟩⟩
    by_contra hcon
    push Not at hcon
    refine hs ?_
    rintro (_ | ⟨j, y⟩)
    · exact ⟨none, hh.root⟩
    · obtain ⟨i, rfl⟩ := hcon.1 j
      have : Function.Surjective (k i) := by
        by_contra hns
        exact hcon.2 i ((le_of_isBranchMap (hk i)).2 hns)
      obtain ⟨x, rfl⟩ := this y
      exact ⟨some ⟨i, x⟩, hk' i x⟩

/-- `le` gives a rooted embedding of graphs. -/
theorem bLe_of_le : ∀ {S T : RT.{u}}, le S T → BLe (forest S) (root S) (forest T) (root T)
  | mk ι f, mk κ g, ⟨σ, hσ⟩ => by
    choose k hk using fun i => bLe_of_le (hσ i)
    refine ⟨fun y => y.map fun x => ⟨σ x.1, k x.1 x.2⟩, rfl, ?_, ?_⟩
    · rintro (_ | ⟨i, x⟩) _ hne
      · exact absurd rfl hne
      by_cases hx : (forest (f i)).lev x = 0
      · have h1 := node_par_root (F := fun i => forest (f i)) hx
        change (forest (mk κ g)).Child (Option.map _ ((node fun i => forest (f i)).par _)) _
        rw [h1]
        refine child_root.2 ⟨σ i, ?_⟩
        rw [(lev_eq_zero _ _).1 hx]
        simp only [Option.map_some]
        rw [(hk i).root]
      · have h1 := node_par_some (F := fun i => forest (f i)) hx
        change (forest (mk κ g)).Child (Option.map _ ((node fun i => forest (f i)).par _)) _
        rw [h1]
        refine (node_child_some (F := fun i => forest (g i))).2 ⟨_, rfl, ?_⟩
        exact (hk i).child x (desc_root _ _) fun e => hx ((lev_eq_zero _ _).2 e)
    · rintro (_ | ⟨i, x⟩) _ (_ | ⟨j, y⟩) _ hxy
      · rfl
      · cases hxy
      · cases hxy
      · obtain ⟨h1, h2⟩ := Sigma.mk.inj (Option.some.inj hxy)
        obtain rfl := σ.injective h1
        exact congrArg (fun z : V (f i) => (some ⟨i, z⟩ : Option (Σ i, V (f i))))
          ((hk i).inj (desc_root _ _) (desc_root _ _) (eq_of_heq h2))

theorem bLe_iff {S T : RT.{u}} : BLe (forest S) (root S) (forest T) (root T) ↔ le S T :=
  ⟨fun ⟨_, hf⟩ => (le_of_isBranchMap hf).1, bLe_of_le⟩

theorem isTree (T : RT.{u}) : (forest T).graph.IsTree :=
  (forest T).isTree (root T) fun v h => (lev_eq_zero T v).1 h

/-- There is no infinite chain of children. -/
theorem no_chain : ∀ (T : RT.{u}) (x : ℕ → V T), ¬ ∀ n, (forest T).Child (x n) (x (n + 1))
  | mk ι f, x, h => by
    have h1 : ∃ i v, x 1 = some ⟨i, v⟩ := by
      have := (h 0).1
      generalize x 1 = y at this
      rcases y with _ | ⟨i, v⟩
      · exact absurd rfl this
      · exact ⟨i, v, rfl⟩
    obtain ⟨i, v, h1⟩ := h1
    have h2 : ∀ n, ∃ w, x (n + 1) = some ⟨i, w⟩ := by
      intro n
      induction n with
      | zero => exact ⟨v, h1⟩
      | succ n ih =>
        obtain ⟨w, hw⟩ := ih
        have h3 := h (n + 1)
        rw [hw] at h3
        obtain ⟨c, hc, -⟩ := (node_child_some (F := fun i => forest (f i))).1 h3
        exact ⟨c, hc⟩
    choose w hw using h2
    refine no_chain (f i) w fun n => ?_
    have h3 := h (n + 1)
    rw [hw, hw] at h3
    obtain ⟨c, hc, hc'⟩ := (node_child_some (F := fun i => forest (f i))).1 h3
    obtain rfl : w (n + 1) = c := by simpa using hc
    exact hc'

end RT

/-! ### Rays -/

/-- A graph is rayless if it has no one-way infinite path. -/
def Rayless {V : Type u} (G : SimpleGraph V) : Prop :=
  ¬ ∃ x : ℕ → V, Function.Injective x ∧ ∀ n, G.Adj (x n) (x (n + 1))

theorem Forest.rayless_iff {V : Type u} (T : Forest V) :
    Rayless T.graph ↔ ∀ x : ℕ → V, ¬ ∀ n, T.Child (x n) (x (n + 1)) := by
  constructor
  · intro h x hx
    have hlev : ∀ n, T.lev (x n) = T.lev (x 0) + n := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [(hx n).lev, ih]; omega
    refine h ⟨x, fun m n hmn => ?_, fun n => Or.inl (hx n)⟩
    have h1 := hlev m
    have h2 := hlev n
    rw [hmn] at h1
    omega
  · rintro h ⟨x, hx, hadj⟩
    -- once the path goes to a child, it continues to children
    have hstep : ∀ n, T.Child (x n) (x (n + 1)) → T.Child (x (n + 1)) (x (n + 2)) := by
      intro n hn
      rcases hadj (n + 1) with h1 | h1
      · exact h1
      · have := hx (h1.2.symm.trans hn.2)
        omega
    by_cases hex : ∃ n, T.Child (x n) (x (n + 1))
    · obtain ⟨n, hn⟩ := hex
      refine h (fun k => x (n + k)) fun k => ?_
      induction k with
      | zero => exact hn
      | succ k ih => exact hstep _ ih
    · push Not at hex
      have hup : ∀ n, T.lev (x n) + n = T.lev (x 0) := fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          have := ((hadj n).resolve_left (hex n)).lev
          omega
      have := hup (T.lev (x 0) + 1)
      omega

theorem RT.rayless (T : RT.{u}) : Rayless (forest T).graph :=
  (forest T).rayless_iff.2 (no_chain T)

/-- Every branch of a forest without infinite chains is isomorphic to an element of `RT`. -/
theorem exists_code {V : Type u} (T : Forest V) (hT : Rayless T.graph) :
    ∃ code : V → RT.{u}, ∀ v, ∃ f : RT.V (code v) → V,
      IsBranchMap (RT.forest (code v)) (RT.root (code v)) T v f ∧
        ∀ y, T.Desc v y → ∃ x, f x = y := by
  have hwf : WellFounded fun c v : V => T.Child v c := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    exact ⟨fun e => T.rayless_iff.1 hT e.1 e.2⟩
  let code : V → RT.{u} := hwf.fix fun v ih => RT.mk {c // T.Child v c} fun c => ih c.1 c.2
  have hcode : ∀ v, code v = RT.mk {c // T.Child v c} fun c => code c.1 := fun v =>
    WellFounded.fix_eq _ _ _
  refine ⟨code, fun v => ?_⟩
  induction v using hwf.induction with
  | _ v ih =>
    rw [hcode]
    choose g hg hg' using fun c : {c // T.Child v c} => ih c.1 c.2
    refine ⟨fun y => match y with
      | none => v
      | some x => g x.1 x.2, ⟨rfl, ?_, ?_⟩, ?_⟩
    · rintro (_ | ⟨c, x⟩) _ hne
      · exact absurd rfl hne
      by_cases hx : (RT.forest (code c.1)).lev x = 0
      · have h1 := node_par_root (F := fun c : {c // T.Child v c} => RT.forest (code c.1)) hx
        have h2 : (RT.forest (RT.mk {c // T.Child v c} fun c => code c.1)).par (some ⟨c, x⟩) = none :=
          h1
        rw [h2]
        have h3 : g c x = c.1 := by rw [(RT.lev_eq_zero _ _).1 hx, (hg c).root]
        change T.Child v (g c x)
        rw [h3]
        exact c.2
      · have h1 := node_par_some (F := fun c : {c // T.Child v c} => RT.forest (code c.1)) hx
        have h2 : (RT.forest (RT.mk {c // T.Child v c} fun c => code c.1)).par (some ⟨c, x⟩) =
          some ⟨c, (RT.forest (code c.1)).par x⟩ := h1
        rw [h2]
        exact (hg c).child x (RT.desc_root _ _) fun e => hx ((RT.lev_eq_zero _ _).2 e)
    · have hlt : ∀ c : {c // T.Child v c}, ∀ x, T.lev v < T.lev (g c x) := fun c x => by
        have h1 := ((hg c).desc x (RT.desc_root _ _)).lev_le
        have h2 := c.2.lev
        omega
      rintro (_ | ⟨c, x⟩) _ (_ | ⟨d, y⟩) _ hxy
      · rfl
      · exact absurd (congrArg T.lev hxy) (hlt d y).ne
      · exact absurd (congrArg T.lev hxy) (hlt c x).ne'
      · change g c x = g d y at hxy
        have h1 := (hg c).desc x (RT.desc_root _ _)
        have h2 := (hg d).desc y (RT.desc_root _ _)
        rw [hxy] at h1
        obtain rfl : c = d := Subtype.ext (disjoint_children c.2 d.2 h1 h2)
        rw [(hg c).inj (RT.desc_root _ _) (RT.desc_root _ _) hxy]
    · refine Desc.rec_child ⟨none, rfl⟩ fun y hy hne _ => ?_
      obtain ⟨n, hn⟩ := hy
      -- the child of `v` above `y`
      have : ∀ n, ∀ y, y ≠ v → T.par^[n] y = v → ∃ c, T.Child v c ∧ T.Desc c y := by
        intro n
        induction n with
        | zero => exact fun y h1 h2 => absurd h2 h1
        | succ n ih =>
          intro y h1 h2
          by_cases hp : T.par y = v
          · exact ⟨y, ⟨(Desc.of_ne ⟨n + 1, h2⟩ h1).1, hp⟩, T.desc_refl y⟩
          · obtain ⟨c, hc, hc'⟩ := ih (T.par y) hp (by rwa [Function.iterate_succ_apply] at h2)
            exact ⟨c, hc, hc'.trans (T.desc_par y)⟩
      obtain ⟨c, hc, hcy⟩ := this n y hne hn
      obtain ⟨x, hx⟩ := hg' ⟨c, hc⟩ y hcy
      exact ⟨some ⟨⟨c, hc⟩, x⟩, hx⟩

end KrillTreeErdosPosa

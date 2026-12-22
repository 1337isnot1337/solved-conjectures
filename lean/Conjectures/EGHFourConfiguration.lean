import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-!
# Erdős–Galvin–Hajnal Problem 9/C: omitting `𝒯₁`, `𝒯₃`, `𝒯₄` and `𝒯₉` together

This file formalizes the theorem of
`results/erdos-galvin-hajnal-four-configuration-avoidance/CH-WITNESS.md`.

* `exists_system_of_card_continuum` (ZFC): every set of cardinality `𝔠` carries a triple system of
  chromatic number `ℵ₁` that omits `𝒯₁`, `𝒯₃`, `𝒯₄` and `𝒯₉` simultaneously.
* `exists_system_on_omega1_of_CH`: if `𝔠 = ℵ₁`, there is such a system on `ω₁` itself.  This is
  the positive half of the answer to Problem 9/C.
* `exists_twoBounded_coloring`: the pairs of a triple system that omits `𝒯₃` and `𝒯₄` have a
  colouring in which every colour is used at most twice and no triple is rainbow.
* `no_system_on_omega1_of_rainbowPartition`: hence, if every two-bounded colouring of the pairs
  from `ω₁` has a partition of `ω₁` into countably many rainbow sets, there is no system on `ω₁`
  as asked for in Problem 9/C.

The vertices of the construction are the nodes of the tree of functions from countable ordinals to
`ℕ`.  A node selects some of its restrictions as lower neighbours, in stages `0, 1, 2, …`, and the
triples are certain directed paths with two edges.  The selection is controlled by a function `h`
on `ω₁` with `h b ≤ b`, the threshold.  The threshold decreases upwards along every edge, and a
level that a node selects later has a threshold above all levels that the node selected earlier.

The written proof splits the countable limit ordinals into `ℵ₁` stationary sets and uses ladders.
Here a weaker property of `h` is enough (`IsThreshold`): for every `m`, the set of all `b` with
`m < h b < b` is stationary.  Such a function comes from the first step of Ulam's matrix argument,
and limit ordinals and ladders are not needed.

The relative consistency statements (Todorčević's model of the rainbow principle, the Cohen
extensions) are not formalized.
-/

namespace EGHFourConfiguration

open Cardinal Set

universe u v

/-! ## Triple systems, patterns and chromatic number -/

section Defs

variable {V : Type u}

/-- A triple system on `V`: a set of three-element subsets of `V`. -/
def IsTripleSystem (H : Set (Finset V)) : Prop := ∀ t ∈ H, t.card = 3

/-- `H` contains a copy, induced or not, of the set system `P` on the points `Fin n`: some
injection of the points into `V` maps every member of `P` to a member of `H`. -/
def Contains {n : ℕ} (P : Finset (Finset (Fin n))) (H : Set (Finset V)) : Prop :=
  ∃ p : Fin n ↪ V, ∀ t ∈ P, t.map p ∈ H

/-- The configuration `𝒯₁ = {012, 034, 135}` on six points. -/
def T₁ : Finset (Finset (Fin 6)) := {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}}

/-- The configuration `𝒯₃ = {012, 013, 023}` on four points. -/
def T₃ : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}

/-- The configuration `𝒯₄ = {012, 123, 234}` on five points. -/
def T₄ : Finset (Finset (Fin 5)) := {{0, 1, 2}, {1, 2, 3}, {2, 3, 4}}

/-- The configuration `𝒯₉ = {012, 013, 234}` on five points. -/
def T₉ : Finset (Finset (Fin 5)) := {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}}

/-- A vertex colouring is proper for `H` if no member of `H` has all its vertices in one
colour. -/
def IsProper {C : Type v} (H : Set (Finset V)) (c : V → C) : Prop :=
  ∀ t ∈ H, ¬ ∃ k, ∀ x ∈ t, c x = k

/-- The chromatic number of `H`: the least cardinality of a set of colours that admits a proper
vertex colouring. -/
noncomputable def chromaticNumber (H : Set (Finset V)) : Cardinal.{u} :=
  sInf {κ | ∃ (C : Type u) (c : V → C), #C = κ ∧ IsProper H c}

end Defs

/-! ## The countable ordinals

`Omega1`, `mk_omega1`, `countable_Iio` and `exists_upper` follow the repository module
`EGHShelahGraphAvoidance`. -/

/-- The first uncountable ordinal, as a type. -/
abbrev Omega1 : Type := (Cardinal.aleph.{0} 1).ord.ToType

theorem mk_omega1 : #Omega1 = ℵ₁ := by simp

theorem nonempty_omega1 : Nonempty Omega1 := by
  rw [← Cardinal.mk_ne_zero_iff, mk_omega1]
  exact (aleph_pos 1).ne'

theorem countable_Iio (b : Omega1) : (Iio b).Countable := by
  have h : #(Iio b) < ℵ₁ := by simpa using Cardinal.mk_Iio_lt b (by simp)
  rwa [← le_aleph0_iff_set_countable, ← Order.lt_succ_iff, succ_aleph0]

/-- Every countable subset of `ω₁` has a strict upper bound. -/
theorem exists_upper {S : Set Omega1} (hS : S.Countable) : ∃ b, ∀ x ∈ S, x < b := by
  by_contra! h
  have h1 : Order.cof Omega1 ≤ #S := Order.cof_le fun b => h b
  rw [Ordinal.cof_toType, isRegular_aleph_one.cof_ord] at h1
  exact aleph0_lt_aleph_one.not_ge (h1.trans (le_aleph0_iff_set_countable.mpr hS))

/-- Every function on `ω₁` has arbitrarily large closure points. -/
theorem exists_closed (f : Omega1 → Omega1) (m : Omega1) : ∃ b, m < b ∧ ∀ x < b, f x < b := by
  have hs : ∀ x : Omega1, ∃ y, x < y ∧ ∀ z ≤ x, f z < y := by
    intro x
    have hc : (insert x (Iio x)).Countable := (countable_Iio x).insert x
    obtain ⟨y, hy⟩ := exists_upper (hc.union (hc.image f))
    exact ⟨y, hy x (.inl (mem_insert _ _)), fun z hz => hy _ (.inr ⟨z, hz.eq_or_lt, rfl⟩)⟩
  choose g hg hfg using hs
  let s (n : ℕ) : Omega1 := g^[n] m
  have hs (n : ℕ) : s (n + 1) = g (s n) := Function.iterate_succ_apply' g n m
  obtain ⟨b, hb, hmin⟩ := wellFounded_lt.has_min {b | ∀ x ∈ range s, x < b}
    (exists_upper (countable_range s))
  refine ⟨b, hb _ ⟨0, rfl⟩, fun x hx => ?_⟩
  have hx' : ¬ ∀ y ∈ range s, y < x := fun h => hmin x h hx
  push Not at hx'
  obtain ⟨-, ⟨n, rfl⟩, hn⟩ := hx'
  exact (hfg _ x hn).trans (hs n ▸ hb _ ⟨n + 1, rfl⟩)

/-- A threshold function: `h b ≤ b` for all `b`, and for every `m` and every `f` some closure
point `b` of `f` has `m < h b < b`.  The second condition says that for every `m` the set of all
`b` with `m < h b < b` is stationary. -/
def IsThreshold (h : Omega1 → Omega1) : Prop :=
  (∀ b, h b ≤ b) ∧ ∀ (m : Omega1) (f : Omega1 → Omega1), ∃ b, m < h b ∧ h b < b ∧ ∀ x < b, f x < b

/-- There is a threshold function.  Number the ordinals below each `b` by an injection `e b` into
`ℕ`, and let `h n b` be the ordinal below `b` with number `n`.  Suppose that every `h n` fails for
some bound `m n` and some function `f n`.  Let `M` be above all `m n`, and let `b` be a common
closure point of all `f n` above `M`.  If `n` is the number of `M` below `b`, then `h n b = M`,
which contradicts the choice of `m n` and `f n`. -/
theorem exists_isThreshold : ∃ h, IsThreshold h := by
  classical
  choose e he using fun b : Omega1 => countable_iff_exists_injOn.mp (countable_Iio b)
  let h (n : ℕ) (b : Omega1) : Omega1 := if H : ∃ a, a < b ∧ e b a = n then H.choose else b
  have hle (n : ℕ) (b : Omega1) : h n b ≤ b := by
    dsimp only [h]
    split_ifs with H
    exacts [H.choose_spec.1.le, le_rfl]
  by_contra! hcon
  simp only [IsThreshold, not_and] at hcon
  choose m hm using fun n => not_forall.mp (hcon (h n) (hle n))
  choose f hf using fun n => not_forall.mp (hm n)
  push Not at hf
  obtain ⟨M, hM⟩ := exists_upper (countable_range m)
  choose g hg using fun x => exists_upper (countable_range fun n => f n x)
  obtain ⟨b, hMb, hgb⟩ := exists_closed g M
  have H : ∃ a, a < b ∧ e b a = e b M := ⟨M, hMb, rfl⟩
  have hh : h (e b M) b = M := by
    dsimp only [h]
    rw [dite_eq_left H]
    exact he b H.choose_spec.1 hMb H.choose_spec.2
  obtain ⟨x, hx, hbx⟩ := hf (e b M) b (hh.symm ▸ hM _ (mem_range_self _)) (hh.symm ▸ hMb)
  exact hbx.not_gt ((hg x _ (mem_range_self _)).trans (hgb x hx))

/-- `b` is good for the colouring `d`: `h b < b`, and every `m < b` is below the threshold `h a` of
some `a < b` with the colour of `b`. -/
def Good {C : Type v} (h : Omega1 → Omega1) (d : Omega1 → C) (b : Omega1) : Prop :=
  h b < b ∧ ∀ m < b, ∃ a < b, d a = d b ∧ m < h a

section Good

variable {C : Type v} [Countable C] {h : Omega1 → Omega1}

/-- Every colouring of `ω₁` with countably many colours has a good ordinal. -/
theorem exists_good (hh : IsThreshold h) (d : Omega1 → C) : ∃ b, Good h d b := by
  have key : ∀ i : C, ∃ (m : Omega1) (f : Omega1 → Omega1),
      (∀ a, d a = i → h a ≤ m) ∨ ∀ x, d (f x) = i ∧ x < h (f x) := by
    intro i
    by_cases H : ∃ m, ∀ a, d a = i → h a ≤ m
    · obtain ⟨m, hm⟩ := H
      exact ⟨m, id, .inl hm⟩
    · push Not at H
      choose f hf using H
      exact ⟨nonempty_omega1.some, f, .inr hf⟩
  choose m f hf using key
  obtain ⟨M, hM⟩ := exists_upper (countable_range m)
  choose g hg using fun x => exists_upper (countable_range fun i => f i x)
  obtain ⟨b, hMb, hb, hgb⟩ := hh.2 M g
  refine ⟨b, hb, fun x hx => ⟨f (d b) x, (hg x _ (mem_range_self _)).trans (hgb x hx), ?_⟩⟩
  rcases hf (d b) with H | H
  · exact absurd (H b rfl) ((hM _ (mem_range_self _)).trans hMb).not_ge
  · exact H x

/-- The two-step form: some ordinal is good through smaller ordinals that are good themselves. -/
theorem exists_good_good (hh : IsThreshold h) (d : Omega1 → C) :
    ∃ b, h b < b ∧ ∀ m < b, ∃ a < b, d a = d b ∧ m < h a ∧ Good h d a := by
  obtain ⟨b, hb, H⟩ := exists_good hh fun a => (d a, Good h d a)
  have hgood : Good h d b := by
    refine ⟨hb, fun m hm => ?_⟩
    obtain ⟨a, ha, he, hma⟩ := H m hm
    exact ⟨a, ha, congrArg Prod.fst he, hma⟩
  refine ⟨b, hb, fun m hm => ?_⟩
  obtain ⟨a, ha, he, hma⟩ := H m hm
  exact ⟨a, ha, congrArg Prod.fst he, hma, (congrArg Prod.snd he).mpr hgood⟩

end Good

/-! ## The tree of countable sequences and the selected edges -/

/-- A node of the tree: a function from the ordinals below a countable ordinal, its level, to
`ℕ`. -/
def Node : Type := Σ b : Omega1, (Iio b → ℕ)

/-- `Ext y i x`: the node `x` extends the node `y` followed by the entry `i`. -/
def Ext (y : Node) (i : ℕ) (x : Node) : Prop :=
  ∃ hlt : y.1 < x.1, (∀ a : Iio y.1, y.2 a = x.2 ⟨a, a.2.trans hlt⟩) ∧ x.2 ⟨y.1, hlt⟩ = i

/-- For every colouring of the nodes there is a branch whose entries are the colours of its own
nodes. -/
theorem exists_branch (c : Node → ℕ) : ∃ g : Omega1 → Node, (∀ b, (g b).1 = b) ∧
    (∀ a b, a < b → Ext (g a) (c (g a)) (g b)) ∧
    ∀ b y i, Ext y i (g b) → y = g y.1 ∧ c y = i := by
  let w : Omega1 → ℕ := wellFounded_lt.fix fun b r => c ⟨b, fun a => r a a.2⟩
  have hw (b : Omega1) : w b = c ⟨b, fun a => w a⟩ := WellFounded.fix_eq ..
  refine ⟨fun b => ⟨b, fun a => w a⟩, fun b => rfl, fun a b hab => ⟨hab, fun _ => rfl, hw a⟩, ?_⟩
  rintro b ⟨a, s⟩ i ⟨hab, hs, hi⟩
  obtain rfl : s = fun x : Iio a => w x := funext hs
  exact ⟨rfl, (hw a).symm.trans hi⟩

open Classical in
/-- The lower neighbour that the node `x` selects at stage `j`: some candidate, if there is one.
A candidate `y` is a restriction of `x` such that the entry of `x` at the level of `y` is `j / 2`
and the threshold of `y` exceeds both the threshold of `x` and all levels that `x` selected at
earlier stages.  An edge selected at an even stage is a base edge.  An edge selected at an odd
stage `j` is a top edge, and then `y` must have selected a base edge at its own stage `j - 1`. -/
noncomputable def sel (h : Omega1 → Omega1) (x : Node) (j : ℕ) : Option Node :=
  if H : ∃ y, ∃ _ : Ext y (j / 2) x, h x.1 < h y.1 ∧
      (∀ i, ∀ _ : i < j, ∀ z, sel h x i = some z → z.1 < h y.1) ∧
      (j % 2 = 1 → ∃ z, sel h y (j - 1) = some z)
  then some H.choose else none
termination_by (x.1, j)
decreasing_by
  · exact Prod.Lex.right _ ‹_›
  · exact Prod.Lex.left _ _ (Exists.fst ‹Ext _ _ _›)

section Selection

variable {h : Omega1 → Omega1}

theorem sel_spec {x y : Node} {j : ℕ} (H : sel h x j = some y) :
    Ext y (j / 2) x ∧ h x.1 < h y.1 ∧ (∀ i < j, ∀ z, sel h x i = some z → z.1 < h y.1) ∧
      (j % 2 = 1 → ∃ z, sel h y (j - 1) = some z) := by
  rw [sel] at H
  split_ifs at H with H'
  obtain rfl := Option.some.inj H
  obtain ⟨h1, h2, h3, h4⟩ := H'.choose_spec
  exact ⟨h1, h2, h3, h4⟩

theorem exists_sel {x y : Node} {j : ℕ} (h1 : Ext y (j / 2) x) (h2 : h x.1 < h y.1)
    (h3 : ∀ i < j, ∀ z, sel h x i = some z → z.1 < h y.1)
    (h4 : j % 2 = 1 → ∃ z, sel h y (j - 1) = some z) : ∃ z, sel h x j = some z := by
  have H : ∃ y, ∃ _ : Ext y (j / 2) x, h x.1 < h y.1 ∧
      (∀ i, ∀ _ : i < j, ∀ z, sel h x i = some z → z.1 < h y.1) ∧
      (j % 2 = 1 → ∃ z, sel h y (j - 1) = some z) := ⟨y, h1, h2, h3, h4⟩
  rw [sel, dite_eq_left H]
  exact ⟨_, rfl⟩

theorem sel_lt {x y : Node} {j : ℕ} (H : sel h x j = some y) : y.1 < x.1 :=
  (sel_spec H).1.fst

/-- What a directed path from `u` to `v` leaves behind: the level does not decrease and the
threshold does not increase. -/
def Below (h : Omega1 → Omega1) (u v : Node) : Prop := u.1 ≤ v.1 ∧ h v.1 ≤ h u.1

theorem Below.refl (u : Node) : Below h u u := ⟨le_rfl, le_rfl⟩

theorem Below.trans {u v w : Node} (h1 : Below h u v) (h2 : Below h v w) : Below h u w :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem below_of_sel {x y : Node} {j : ℕ} (H : sel h x j = some y) : Below h y x :=
  ⟨(sel_lt H).le, (sel_spec H).2.1.le⟩

/-- **Unique directed paths.**  Two directed paths from `u` to `z` end with the same edge, selected
at the same stage.  Otherwise let `a` be selected before `b`; then
`u.1 ≤ a.1 < h b.1 ≤ h u.1 ≤ u.1`. -/
theorem sel_unique (hle : ∀ b, h b ≤ b) {a b u z : Node} {i j : ℕ} (ha : sel h z i = some a)
    (hb : sel h z j = some b) (hua : Below h u a) (hub : Below h u b) : i = j ∧ a = b := by
  have key {a b : Node} {i j : ℕ} (ha : sel h z i = some a) (hb : sel h z j = some b)
      (hua : Below h u a) (hub : Below h u b) : ¬ i < j := fun hij =>
    ((sel_spec hb).2.2.1 i hij a ha).not_ge (hub.2.trans ((hle _).trans hua.1))
  obtain rfl : i = j := le_antisymm (not_lt.mp (key hb ha hub hua)) (not_lt.mp (key ha hb hua hub))
  exact ⟨rfl, Option.some.inj (ha.symm.trans hb)⟩

/-- The selected paths `a → b → c`: for some `i`, the edge from `b` to `c` is the top edge of `c`
at stage `2 * i + 1`, and the edge from `a` to `b` is the base edge of `b` at stage `2 * i`. -/
def Selected (h : Omega1 → Omega1) (a b c : Node) : Prop :=
  ∃ i, sel h c (2 * i + 1) = some b ∧ sel h b (2 * i) = some a

/-- The triple system on the nodes: the vertex sets of the selected paths. -/
def system (h : Omega1 → Omega1) : Set (Finset Node) :=
  {t | ∃ a b c, Selected h a b c ∧ ∀ x, x ∈ t ↔ x = a ∨ x = b ∨ x = c}

/-- If `u` and `v` lie in a triple and `u` has the smaller level, then the path from `u` to `v` in
the triple ends with an edge from some vertex `w` of the triple. -/
theorem system_edge {t : Finset Node} (ht : t ∈ system h) {u v : Node} (hu : u ∈ t) (hv : v ∈ t)
    (huv : u.1 < v.1) : ∃ w ∈ t, ∃ j, sel h v j = some w ∧ Below h u w := by
  obtain ⟨a, b, c, ⟨i, hc, hb⟩, ht⟩ := ht
  have hab := sel_lt hb
  have hbc := sel_lt hc
  rcases (ht v).1 hv with rfl | rfl | rfl <;> rcases (ht u).1 hu with rfl | rfl | rfl
  · exact absurd huv (lt_irrefl _)
  · exact absurd huv hab.not_gt
  · exact absurd huv (hab.trans hbc).not_gt
  · exact ⟨u, hu, _, hb, .refl u⟩
  · exact absurd huv (lt_irrefl _)
  · exact absurd huv hbc.not_gt
  · exact ⟨b, (ht b).2 (.inr (.inl rfl)), _, hc, below_of_sel hb⟩
  · exact ⟨u, hu, _, hc, .refl u⟩
  · exact absurd huv (lt_irrefl _)

/-- Distinct vertices of a triple have distinct levels. -/
theorem system_ne {t : Finset Node} (ht : t ∈ system h) {u v : Node} (hu : u ∈ t) (hv : v ∈ t)
    (huv : u ≠ v) : u.1 < v.1 ∨ v.1 < u.1 := by
  obtain ⟨a, b, c, ⟨i, hc, hb⟩, ht⟩ := ht
  have hab := sel_lt hb
  have hbc := sel_lt hc
  rcases (ht v).1 hv with rfl | rfl | rfl <;> rcases (ht u).1 hu with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact .inr hab
  · exact .inr (hab.trans hbc)
  · exact .inl hab
  · exact absurd rfl huv
  · exact .inr hbc
  · exact .inl (hab.trans hbc)
  · exact .inl hbc
  · exact absurd rfl huv

theorem system_isTripleSystem : IsTripleSystem (system h) := by
  classical
  rintro t ⟨a, b, c, ⟨i, hc, hb⟩, ht⟩
  have hab := sel_lt hb
  have hbc := sel_lt hc
  refine Finset.card_eq_three.2 ⟨a, b, c, ?_, ?_, ?_, by ext x; simp [ht]⟩
  · rintro rfl
    exact lt_irrefl _ hab
  · rintro rfl
    exact lt_irrefl _ (hab.trans hbc)
  · rintro rfl
    exact lt_irrefl _ hbc

/-- If two selected paths share the last vertex `c` of the first one and another vertex `v` of the
first one, they are equal. -/
theorem selected_eq (hle : ∀ b, h b ≤ b) {a b c a' b' c' v : Node} (H : Selected h a b c)
    (H' : Selected h a' b' c') (hv : v = a ∨ v = b) (hv' : v = a' ∨ v = b' ∨ v = c')
    (hcc : c = a' ∨ c = b' ∨ c = c') : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨i, hc, hb⟩ := H
  obtain ⟨i', hc', hb'⟩ := H'
  have hvb : Below h v b := by
    rcases hv with rfl | rfl
    exacts [below_of_sel hb, .refl v]
  have hvc : v.1 < c.1 := hvb.1.trans_lt (sel_lt hc)
  rcases hcc with rfl | rfl | rfl
  · -- `c` is the lowest vertex of the second path, so `v` cannot be in it
    exfalso
    rcases hv' with rfl | rfl | rfl
    · exact lt_irrefl _ hvc
    · exact hvc.not_gt (sel_lt hb')
    · exact hvc.not_gt ((sel_lt hb').trans (sel_lt hc'))
  · -- `c` is the middle vertex: its top edge would also be a base edge
    have hva : v = a' := by
      rcases hv' with rfl | rfl | rfl
      · rfl
      · exact absurd hvc (lt_irrefl _)
      · exact absurd hvc (sel_lt hc').not_gt
    subst hva
    have := (sel_unique hle hc hb' hvb (.refl v)).1
    omega
  · -- `c` is the last vertex: both paths use the same top edge, which determines the base edge
    have hvb' : Below h v b' := by
      rcases hv' with rfl | rfl | rfl
      · exact below_of_sel hb'
      · exact .refl v
      · exact absurd hvc (lt_irrefl _)
    obtain ⟨hi, rfl⟩ := sel_unique hle hc hc' hvb hvb'
    obtain rfl : i = i' := by omega
    exact ⟨Option.some.inj (hb.symm.trans hb'), rfl, rfl⟩

/-- Every triple has a highest vertex `c` with a selected lower neighbour `b` in the triple.  The
other vertices are not above `b`, and the two pairs of the triple that contain `c` lie in no other
triple. -/
theorem system_top (hle : ∀ b, h b ≤ b) {t : Finset Node} (ht : t ∈ system h) :
    ∃ b ∈ t, ∃ c ∈ t, (∃ j, sel h c j = some b) ∧ (∀ y ∈ t, y ≠ c → y.1 ≤ b.1) ∧
      ∀ y ∈ t, y ≠ c → ∀ t' ∈ system h, c ∈ t' → y ∈ t' → t' = t := by
  obtain ⟨a, b, c, H, ht⟩ := ht
  refine ⟨b, (ht b).2 (.inr (.inl rfl)), c, (ht c).2 (.inr (.inr rfl)), ⟨_, H.choose_spec.1⟩,
    fun y hy hyc => ?_, fun y hy hyc t' ht' hct hyt => ?_⟩
  · rcases (ht y).1 hy with rfl | rfl | rfl
    exacts [(sel_lt H.choose_spec.2).le, le_rfl, absurd rfl hyc]
  · obtain ⟨a', b', c', H', ht'⟩ := ht'
    have hy' : y = a ∨ y = b := by
      rcases (ht y).1 hy with rfl | rfl | rfl
      exacts [.inl rfl, .inr rfl, absurd rfl hyc]
    obtain ⟨rfl, rfl, rfl⟩ := selected_eq hle H H' hy' ((ht' y).1 hyt) ((ht' c).1 hct)
    ext x
    rw [ht, ht']

end Selection

/-! ## Excluding the four configurations -/

section Patterns

variable {V : Type u} {H : Set (Finset V)}

/-- In every member of `H` some vertex lies only on private pairs: the pairs from that vertex to
the other vertices of the member belong to no other member of `H`. -/
def HasPrivateApex (H : Set (Finset V)) : Prop :=
  ∀ t ∈ H, ∃ c ∈ t, ∀ y ∈ t, y ≠ c → ∀ t' ∈ H, c ∈ t' → y ∈ t' → t' = t

theorem HasPrivateApex.not_contains_T₃ (hH : HasPrivateApex H) : ¬ Contains T₃ H := by
  rintro ⟨p, hp⟩
  obtain ⟨c, hc, hpriv⟩ := hH _ (hp {0, 1, 2} (by decide))
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hc
  have key : ∀ (k : Fin 4) (s : Finset (Fin 4)), k ∈ ({0, 1, 2} : Finset (Fin 4)) → k ≠ i →
      s ∈ T₃ → i ∈ s → k ∈ s → s = {0, 1, 2} := fun k s hk hki hs his hks =>
    Finset.map_injective p (hpriv (p k) (Finset.mem_map_of_mem p hk) (p.injective.ne hki)
      _ (hp s hs) (Finset.mem_map_of_mem p his) (Finset.mem_map_of_mem p hks))
  clear hpriv hc
  revert i
  decide

theorem HasPrivateApex.not_contains_T₄ (hH : HasPrivateApex H) : ¬ Contains T₄ H := by
  rintro ⟨p, hp⟩
  obtain ⟨c, hc, hpriv⟩ := hH _ (hp {1, 2, 3} (by decide))
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hc
  have key : ∀ (k : Fin 5) (s : Finset (Fin 5)), k ∈ ({1, 2, 3} : Finset (Fin 5)) → k ≠ i →
      s ∈ T₄ → i ∈ s → k ∈ s → s = {1, 2, 3} := fun k s hk hki hs his hks =>
    Finset.map_injective p (hpriv (p k) (Finset.mem_map_of_mem p hk) (p.injective.ne hki)
      _ (hp s hs) (Finset.mem_map_of_mem p his) (Finset.mem_map_of_mem p hks))
  clear hpriv hc
  revert i
  decide

variable {h : Omega1 → Omega1}

theorem system_hasPrivateApex (hle : ∀ b, h b ≤ b) : HasPrivateApex (system h) := fun _ ht => by
  obtain ⟨-, -, c, hc, -, -, H⟩ := system_top hle ht
  exact ⟨c, hc, H⟩

/-- Suppose that `z` is above `u` and `v`, and that the pairs `zu`, `zv` and `uv` lie in the
triples `s₁`, `s₂` and `s₃`.  Then `s₁` and `s₂` share a vertex other than `z`. -/
theorem exists_second_common (hle : ∀ b, h b ≤ b) {s₁ s₂ s₃ : Finset Node} (h₁ : s₁ ∈ system h)
    (h₂ : s₂ ∈ system h) (h₃ : s₃ ∈ system h) {u v z : Node} (hz₁ : z ∈ s₁) (hz₂ : z ∈ s₂)
    (hu₁ : u ∈ s₁) (hv₂ : v ∈ s₂) (hu₃ : u ∈ s₃) (hv₃ : v ∈ s₃) (huv : u ≠ v)
    (huz : u.1 < z.1) (hvz : v.1 < z.1) : ∃ w ∈ s₁, w ∈ s₂ ∧ w ≠ z := by
  obtain ⟨w, hw, i, hi, huw⟩ := system_edge h₁ hu₁ hz₁ huz
  obtain ⟨w', hw', j, hj, hvw⟩ := system_edge h₂ hv₂ hz₂ hvz
  have hne : w ≠ z := by
    rintro rfl
    exact lt_irrefl _ (sel_lt hi)
  rcases system_ne h₃ hu₃ hv₃ huv with hlt | hlt
  · obtain ⟨x, -, k, hk, hux⟩ := system_edge h₃ hu₃ hv₃ hlt
    obtain ⟨-, rfl⟩ := sel_unique hle hi hj huw ((hux.trans (below_of_sel hk)).trans hvw)
    exact ⟨w, hw, hw', hne⟩
  · obtain ⟨x, -, k, hk, hvx⟩ := system_edge h₃ hv₃ hu₃ hlt
    obtain ⟨-, rfl⟩ := sel_unique hle hi hj ((hvx.trans (below_of_sel hk)).trans huw) hvw
    exact ⟨w, hw, hw', hne⟩

theorem system_not_contains_T₁ (hle : ∀ b, h b ≤ b) : ¬ Contains T₁ (system h) := by
  rintro ⟨p, hp⟩
  -- none of the pairwise intersection points `0`, `1`, `3` can be above the other two
  have top (z u v : Fin 6) (s₁ s₂ s₃ : Finset (Fin 6)) (hs : s₁ ∈ T₁ ∧ s₂ ∈ T₁ ∧ s₃ ∈ T₁)
      (hz : z ∈ s₁ ∧ z ∈ s₂) (hu : u ∈ s₁ ∧ u ∈ s₃) (hv : v ∈ s₂ ∧ v ∈ s₃) (huv : u ≠ v)
      (hs₁₂ : ∀ i ∈ s₁, i ∈ s₂ → i = z) (huz : (p u).1 < (p z).1) (hvz : (p v).1 < (p z).1) :
      False := by
    obtain ⟨w, hw₁, hw₂, hwz⟩ := exists_second_common hle (hp _ hs.1) (hp _ hs.2.1) (hp _ hs.2.2)
      (Finset.mem_map_of_mem p hz.1) (Finset.mem_map_of_mem p hz.2) (Finset.mem_map_of_mem p hu.1)
      (Finset.mem_map_of_mem p hv.1) (Finset.mem_map_of_mem p hu.2) (Finset.mem_map_of_mem p hv.2)
      (p.injective.ne huv) huz hvz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hw₁
    exact hwz (congrArg p (hs₁₂ i hi ((Finset.mem_map' p).1 hw₂)))
  have ne (i j : Fin 6) (s : Finset (Fin 6)) (hs : s ∈ T₁) (hij : i ∈ s ∧ j ∈ s ∧ i ≠ j) :
      (p i).1 < (p j).1 ∨ (p j).1 < (p i).1 :=
    system_ne (hp s hs) (Finset.mem_map_of_mem p hij.1) (Finset.mem_map_of_mem p hij.2.1)
      (p.injective.ne hij.2.2)
  have max0 := top 0 1 3 {0, 1, 2} {0, 3, 4} {1, 3, 5} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have max1 := top 1 0 3 {0, 1, 2} {1, 3, 5} {0, 3, 4} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have max3 := top 3 0 1 {0, 3, 4} {1, 3, 5} {0, 1, 2} (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rcases ne 0 1 {0, 1, 2} (by decide) (by decide) with h01 | h01
  · rcases ne 1 3 {1, 3, 5} (by decide) (by decide) with h13 | h13
    · exact max3 (h01.trans h13) h13
    · exact max1 h01 h13
  · rcases ne 0 3 {0, 3, 4} (by decide) (by decide) with h03 | h03
    · exact max3 h03 (h01.trans h03)
    · exact max0 h01 h03

/-- If a triple `xyz` shares the pair `xy` with another triple, then `z` is its highest vertex, and
the higher one of `x` and `y` is the lower neighbour that `z` selected in the triple. -/
theorem shared_pair (hle : ∀ b, h b ≤ b) {s s' : Finset Node} (hs : s ∈ system h)
    (hs' : s' ∈ system h) (hne : s' ≠ s) {x y z : Node} (hxy : x ≠ y)
    (hS : ∀ w, w ∈ s ↔ w = x ∨ w = y ∨ w = z) (hx : x ∈ s') (hy : y ∈ s') :
    ∃ m, (∃ j, sel h z j = some m) ∧ (m = x ∨ m = y) ∧ x.1 ≤ m.1 ∧ y.1 ≤ m.1 := by
  obtain ⟨m, hm, c, hc, ⟨j, hj⟩, hlow, hpriv⟩ := system_top hle hs
  have hxs : x ∈ s := (hS x).2 (.inl rfl)
  have hys : y ∈ s := (hS y).2 (.inr (.inl rfl))
  have hxc : x ≠ c := by
    rintro rfl
    exact hne (hpriv y hys hxy.symm s' hs' hx hy)
  have hyc : y ≠ c := by
    rintro rfl
    exact hne (hpriv x hxs hxy s' hs' hy hx)
  obtain rfl : c = z := by
    rcases (hS c).1 hc with rfl | rfl | rfl
    exacts [absurd rfl hxc, absurd rfl hyc, rfl]
  refine ⟨m, ⟨j, hj⟩, ?_, hlow x hxs hxc, hlow y hys hyc⟩
  rcases (hS m).1 hm with rfl | rfl | rfl
  exacts [.inl rfl, .inr rfl, absurd (sel_lt hj) (lt_irrefl _)]

theorem system_not_contains_T₉ (hle : ∀ b, h b ≤ b) : ¬ Contains T₉ (system h) := by
  rintro ⟨p, hp⟩
  have h₁ := hp {0, 1, 2} (by decide)
  have h₂ := hp {0, 1, 3} (by decide)
  have h₃ := hp {2, 3, 4} (by decide)
  have mem (s : Finset (Fin 5)) (i : Fin 5) (hi : i ∈ s) : p i ∈ s.map p :=
    Finset.mem_map_of_mem p hi
  have ne (i j : Fin 5) (hij : i ≠ j) : p i ≠ p j := p.injective.ne hij
  -- the points `2` and `3` selected the same lower neighbour `m`, the higher one of `0` and `1`
  obtain ⟨m, ⟨i, hi⟩, hm, h0, h1⟩ := shared_pair (x := p 0) (y := p 1) (z := p 2) hle h₁ h₂
    ((Finset.map_injective p).ne (by decide)) (ne 0 1 (by decide)) (fun w => by simp [eq_comm])
    (mem _ 0 (by decide)) (mem _ 1 (by decide))
  obtain ⟨m', ⟨j, hj⟩, hm', h0', h1'⟩ := shared_pair (x := p 0) (y := p 1) (z := p 3) hle h₂ h₁
    ((Finset.map_injective p).ne (by decide)) (ne 0 1 (by decide)) (fun w => by simp [eq_comm])
    (mem _ 0 (by decide)) (mem _ 1 (by decide))
  have h01 := system_ne h₁ (mem _ 0 (by decide)) (mem _ 1 (by decide)) (ne 0 1 (by decide))
  obtain rfl : m = m' := by
    rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
    · rfl
    · exact absurd h01 (by simp [h1.not_gt, h0'.not_gt])
    · exact absurd h01 (by simp [h0.not_gt, h1'.not_gt])
    · rfl
  have hout : m ∉ Finset.map p {2, 3, 4} := by
    rcases hm with rfl | rfl <;> rw [Finset.mem_map'] <;> decide
  -- the third triple gives a second path from `m` to the higher one of the points `2` and `3`
  have h23 := system_ne h₃ (mem _ 2 (by decide)) (mem _ 3 (by decide)) (ne 2 3 (by decide))
  rcases h23 with hlt | hlt
  · obtain ⟨w, hw, k, hk, hbel⟩ := system_edge h₃ (mem _ 2 (by decide)) (mem _ 3 (by decide)) hlt
    obtain ⟨-, rfl⟩ := sel_unique hle hj hk (.refl m) ((below_of_sel hi).trans hbel)
    exact hout hw
  · obtain ⟨w, hw, k, hk, hbel⟩ := system_edge h₃ (mem _ 3 (by decide)) (mem _ 2 (by decide)) hlt
    obtain ⟨-, rfl⟩ := sel_unique hle hi hk (.refl m) ((below_of_sel hj).trans hbel)
    exact hout hw

end Patterns

/-! ## The chromatic number -/

section Chromatic

variable {h : Omega1 → Omega1}

/-- If the threshold of `x` is below the level of `x`, then before every stage some ordinal below
that level bounds the threshold of `x` and all levels that `x` has selected so far. -/
theorem exists_bound {x : Node} (hx : h x.1 < x.1) (j : ℕ) :
    ∃ m < x.1, h x.1 ≤ m ∧ ∀ i < j, ∀ z, sel h x i = some z → z.1 ≤ m := by
  induction j with
  | zero => exact ⟨h x.1, hx, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ j ih =>
    obtain ⟨m, hm, hm1, hm2⟩ := ih
    cases hs : sel h x j with
    | none =>
      refine ⟨m, hm, hm1, fun i hi z hz => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hm2 i hi z hz
      · simp [hs] at hz
    | some y =>
      refine ⟨max m y.1, max_lt hm (sel_lt hs), hm1.trans (le_max_left _ _), fun i hi z hz => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (hm2 i hi z hz).trans (le_max_left _ _)
      · rw [hs, Option.some.injEq] at hz
        exact hz ▸ le_max_right _ _

/-- Every colouring of the nodes with countably many colours has a triple in one colour. -/
theorem exists_monochromatic (hh : IsThreshold h) (c : Node → ℕ) :
    ∃ t ∈ system h, ∃ k, ∀ x ∈ t, c x = k := by
  classical
  obtain ⟨g, hg, hext, hpre⟩ := exists_branch c
  obtain ⟨b, hb, H⟩ := exists_good_good hh fun a => c (g a)
  -- on the branch, a stage for the colour of `g a` succeeds if `h a < a` and every `m < a` is below
  -- the threshold of a candidate of that colour
  have stage (a : Omega1) (j : ℕ) (ha : h a < a) (hj : j / 2 = c (g a))
      (H : ∀ m < a, ∃ a' < a, c (g a') = c (g a) ∧ m < h a' ∧
        (j % 2 = 1 → ∃ z, sel h (g a') (j - 1) = some z)) : ∃ y, sel h (g a) j = some y := by
    obtain ⟨m, hm, hm1, hm2⟩ := exists_bound (h := h) (x := g a) (by rwa [hg]) j
    obtain ⟨a', ha', hc, hma, hodd⟩ := H m (by rwa [hg] at hm)
    refine exists_sel (y := g a') ?_ ?_ (fun i hi z hz => ?_) hodd
    · rw [hj, ← hc]
      exact hext a' a ha'
    · rw [hg a']
      exact hm1.trans_lt hma
    · rw [hg a']
      exact (hm2 i hi z hz).trans_lt hma
  have base (a : Omega1) (ha : Good h (fun a => c (g a)) a) :
      ∃ y, sel h (g a) (2 * c (g a)) = some y := by
    refine stage a _ ha.1 (by omega) fun m hm => ?_
    obtain ⟨a', ha', hc, hma⟩ := ha.2 m hm
    exact ⟨a', ha', hc, hma, fun hodd => by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, sel h (g b) (2 * c (g b) + 1) = some y := by
    refine stage b _ hb (by omega) fun m hm => ?_
    obtain ⟨a, ha, hc, hma, hgood⟩ := H m hm
    exact ⟨a, ha, hc, hma, fun _ => by simpa [← hc] using base a hgood⟩
  -- the selected neighbours lie on the branch, so their colours are the entries of the branch
  obtain ⟨hy1, -, -, hy2⟩ := sel_spec hy
  obtain ⟨z, hz⟩ := hy2 (by omega)
  rw [Nat.add_sub_cancel] at hz
  obtain ⟨hyg, hyc⟩ := hpre _ _ _ hy1
  have hz1 := (sel_spec hz).1
  rw [hyg] at hz1
  obtain ⟨-, hzc⟩ := hpre _ _ _ hz1
  refine ⟨{z, y, g b}, ⟨z, y, g b, ⟨_, hy, hz⟩, by simp⟩, c (g b), ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · omega
  · omega
  · rfl

/-- Colouring every node by its level is proper. -/
theorem system_isProper_level : IsProper (system h) (fun x : Node => x.1) := by
  rintro t ⟨a, b, c, ⟨i, -, hb⟩, ht⟩ ⟨k, hk⟩
  exact (sel_lt hb).ne ((hk a ((ht a).2 (.inl rfl))).trans (hk b ((ht b).2 (.inr (.inl rfl)))).symm)

/-- If `H` has no proper colouring with countably many colours but has one with colours in `ω₁`,
then its chromatic number is `ℵ₁`. -/
theorem chromaticNumber_eq_aleph_one {V : Type u} {H : Set (Finset V)}
    (h₀ : ∀ c : V → ℕ, ¬ IsProper H c) {c : V → Omega1} (hc : IsProper H c) :
    chromaticNumber H = ℵ₁ := by
  have hmem : (ℵ₁ : Cardinal.{u}) ∈ {κ | ∃ (C : Type u) (c : V → C), #C = κ ∧ IsProper H c} := by
    refine ⟨ULift.{u} Omega1, fun x => ⟨c x⟩, by simp, fun t ht ⟨k, hk⟩ => ?_⟩
    exact hc t ht ⟨k.down, fun x hx => congrArg ULift.down (hk x hx)⟩
  refine le_antisymm (csInf_le' hmem) (le_csInf ⟨_, hmem⟩ ?_)
  rintro _ ⟨C, d, rfl, hd⟩
  by_contra hlt
  rw [not_le, ← succ_aleph0, Order.lt_succ_iff, mk_le_aleph0_iff] at hlt
  obtain ⟨f, hf⟩ := exists_injective_nat C
  refine h₀ (f ∘ d) fun t ht ⟨k, hk⟩ => ?_
  obtain ⟨x, hx⟩ : t.Nonempty := by
    by_contra hemp
    exact hc t ht ⟨nonempty_omega1.some, fun x hx => absurd ⟨x, hx⟩ hemp⟩
  exact hd t ht ⟨d x, fun y hy => hf ((hk y hy).trans (hk x hx).symm)⟩

end Chromatic

/-! ## The size of the tree, and systems on other sets -/

theorem mk_node : #Node = 𝔠 := by
  apply le_antisymm
  · calc #Node = Cardinal.sum fun b : Omega1 => #(Iio b → ℕ) := mk_sigma _
      _ ≤ #Omega1 * ⨆ b : Omega1, #(Iio b → ℕ) := sum_le_mk_mul_iSup _
      _ ≤ 𝔠 * 𝔠 := by
        refine mul_le_mul' (mk_omega1 ▸ aleph_one_le_continuum) (ciSup_le' fun b => ?_)
        rw [← aleph0_power_aleph0]
        simpa using power_le_power_left aleph0_ne_zero
          (le_aleph0_iff_set_countable.2 (countable_Iio b))
      _ = 𝔠 := continuum_mul_self
  · have : Infinite Omega1 := by
      rw [← aleph0_le_mk_iff, mk_omega1]
      exact aleph0_le_aleph 1
    let s := Infinite.natEmbedding Omega1
    obtain ⟨b, hb⟩ := exists_upper (countable_range s)
    have hinf : ℵ₀ ≤ #(Iio b) := by
      rw [aleph0_le_mk_iff]
      exact Infinite.of_injective (fun n => (⟨s n, hb _ ⟨n, rfl⟩⟩ : Iio b))
        fun m n hmn => s.injective (congrArg Subtype.val hmn)
    calc 𝔠 = ℵ₀ ^ ℵ₀ := aleph0_power_aleph0.symm
      _ ≤ ℵ₀ ^ #(Iio b) := power_le_power_left aleph0_ne_zero hinf
      _ = #(Iio b → ℕ) := by simp
      _ ≤ #Node := mk_le_of_injective (f := fun f => (⟨b, f⟩ : Node))
        fun _ _ hfg => eq_of_heq (Sigma.mk.inj hfg).2

section Transport

variable {V : Type u} {W : Type v}

/-- The copy on `V` of a system `H` on `W` under the bijection `e`. -/
def pull (e : V ≃ W) (H : Set (Finset W)) : Set (Finset V) := {t | t.map e.toEmbedding ∈ H}

theorem pull_isTripleSystem (e : V ≃ W) {H : Set (Finset W)} (hH : IsTripleSystem H) :
    IsTripleSystem (pull e H) := fun _ ht => (Finset.card_map _).symm.trans (hH _ ht)

theorem pull_not_contains (e : V ≃ W) {H : Set (Finset W)} {n : ℕ} {P : Finset (Finset (Fin n))}
    (hH : ¬ Contains P H) : ¬ Contains P (pull e H) := by
  rintro ⟨p, hp⟩
  refine hH ⟨p.trans e.toEmbedding, fun t ht => ?_⟩
  rw [← Finset.map_map]
  exact hp t ht

theorem pull_isProper (e : V ≃ W) {H : Set (Finset W)} {C : Type*} {c : W → C}
    (hc : IsProper H c) : IsProper (pull e H) (c ∘ e) := by
  rintro t ht ⟨k, hk⟩
  refine hc _ ht ⟨k, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
  exact hk y hy

theorem pull_monochromatic (e : V ≃ W) {H : Set (Finset W)} {C : Type*}
    (hH : ∀ c : W → C, ∃ t ∈ H, ∃ k, ∀ x ∈ t, c x = k) (c : V → C) :
    ∃ t ∈ pull e H, ∃ k, ∀ x ∈ t, c x = k := by
  obtain ⟨t, ht, k, hk⟩ := hH (c ∘ e.symm)
  refine ⟨t.map e.symm.toEmbedding, ?_, k, fun x hx => ?_⟩
  · change (t.map e.symm.toEmbedding).map e.toEmbedding ∈ H
    rw [Finset.map_map]
    convert ht
    ext x
    simp
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact hk y hy

end Transport

/-! ## The main theorems -/

/-- **ZFC.**  Every set `V` of cardinality `𝔠` carries a triple system `H` of chromatic number `ℵ₁`
that omits `𝒯₁`, `𝒯₃`, `𝒯₄` and `𝒯₉` simultaneously.  The chromatic number is also spelled out:
every colouring of `V` with countably many colours has a triple of `H` in one colour, and some
colouring with colours in `ω₁` has no such triple. -/
theorem exists_system_of_card_continuum (V : Type u) (hV : #V = 𝔠) :
    ∃ H : Set (Finset V), IsTripleSystem H ∧
      (∀ c : V → ℕ, ∃ t ∈ H, ∃ k, ∀ x ∈ t, c x = k) ∧
      (∃ c : V → Omega1, IsProper H c) ∧
      chromaticNumber H = ℵ₁ ∧
      ¬ Contains T₁ H ∧ ¬ Contains T₃ H ∧ ¬ Contains T₄ H ∧ ¬ Contains T₉ H := by
  obtain ⟨h, hh⟩ := exists_isThreshold
  obtain ⟨e⟩ : Nonempty (V ≃ Node) := lift_mk_eq'.1 (by rw [hV, mk_node]; simp)
  have h₀ := pull_monochromatic e (exists_monochromatic hh)
  have h₁ := pull_isProper e (system_isProper_level (h := h))
  have ha := system_hasPrivateApex hh.1
  exact ⟨pull e (system h), pull_isTripleSystem e system_isTripleSystem, h₀, ⟨_, h₁⟩,
    chromaticNumber_eq_aleph_one (fun c hc => by
      obtain ⟨t, ht, hk⟩ := h₀ c
      exact hc t ht hk) h₁,
    pull_not_contains e (system_not_contains_T₁ hh.1), pull_not_contains e ha.not_contains_T₃,
    pull_not_contains e ha.not_contains_T₄, pull_not_contains e (system_not_contains_T₉ hh.1)⟩

/-- **CH.**  If `𝔠 = ℵ₁`, then there is a triple system of chromatic number `ℵ₁` on `ω₁` that omits
`𝒯₁`, `𝒯₃`, `𝒯₄` and `𝒯₉` simultaneously.  This is the positive half of the answer to
Problem 9/C. -/
theorem exists_system_on_omega1_of_CH (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ H : Set (Finset Omega1), IsTripleSystem H ∧
      (∀ c : Omega1 → ℕ, ∃ t ∈ H, ∃ k, ∀ x ∈ t, c x = k) ∧
      (∃ c : Omega1 → Omega1, IsProper H c) ∧
      chromaticNumber H = ℵ₁ ∧
      ¬ Contains T₁ H ∧ ¬ Contains T₃ H ∧ ¬ Contains T₄ H ∧ ¬ Contains T₉ H :=
  exists_system_of_card_continuum Omega1 (mk_omega1.trans hCH.symm)

/-! ## The other direction: two-bounded colourings of pairs

The repository module `EGHLinkPathPartition` proves the analogous statements for systems that omit
`𝒯₄` alone, with colourings in which every colour is used at most three times.  The definition of a
rainbow set and the case distinction in `not_two_shared` follow that module. -/

section Rainbow

variable {V : Type u}

/-- A colouring of the pairs of vertices is two-bounded if every colour is used on at most two
pairs.  Pairs are the elements of `Sym2 V` off the diagonal. -/
def TwoBounded {K : Type v} (χ : Sym2 V → K) : Prop :=
  ∀ k, {p : Sym2 V | ¬ p.IsDiag ∧ χ p = k}.encard ≤ 2

/-- A set of vertices is rainbow if distinct pairs from it have distinct colours. -/
def IsRainbow {K : Type v} (χ : Sym2 V → K) (S : Set V) : Prop :=
  ∀ p q : Sym2 V, ¬ p.IsDiag → ¬ q.IsDiag → (∀ x ∈ p, x ∈ S) → (∀ x ∈ q, x ∈ S) →
    χ p = χ q → p = q

/-- The rainbow partition principle for two-bounded colourings: for every such colouring of the
pairs from `V`, the set `V` splits into countably many rainbow sets. -/
def RainbowPartition (V : Type u) : Prop :=
  ∀ (K : Type u) (χ : Sym2 V → K), TwoBounded χ → ∃ f : V → ℕ, ∀ n, IsRainbow χ (f ⁻¹' {n})

variable {H : Set (Finset V)}

/-- If a triple `xyz` shares both `xy` and `xz` with other triples, there is a copy of `𝒯₃` or of
`𝒯₄`. -/
theorem not_two_shared (hH : IsTripleSystem H) (h₃ : ¬ Contains T₃ H) (h₄ : ¬ Contains T₄ H)
    {t t' t'' : Finset V} (ht : t ∈ H) (ht' : t' ∈ H) (ht'' : t'' ∈ H) (hne' : t' ≠ t)
    (hne'' : t'' ≠ t) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x ∈ t)
    (hy : y ∈ t) (hz : z ∈ t) (hx' : x ∈ t') (hy' : y ∈ t') (hx'' : x ∈ t'') (hz'' : z ∈ t'') :
    False := by
  have new {s : Finset V} (hs : s ∈ H) (hne : s ≠ t) : ∃ u ∈ s, u ∉ t := by
    by_contra! hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hH t ht, hH s hs]))
  have img {n : ℕ} (p : Fin n ↪ V) {s : Finset (Fin n)} {r : Finset V} (hr : r ∈ H)
      (hs : s.card = 3) (hsub : ∀ i ∈ s, p i ∈ r) : s.map p ∈ H := by
    have : s.map p = r := by
      refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [Finset.card_map, hs, hH r hr])
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha
      exact hsub i hi
    exact this ▸ hr
  obtain ⟨u, hu, hut⟩ := new ht' hne'
  obtain ⟨w, hw, hwt⟩ := new ht'' hne''
  have ne {a b : V} (ha : a ∈ t) (hb : b ∉ t) : a ≠ b := fun e => hb (e ▸ ha)
  by_cases huw : u = w
  · subst huw
    have hinj : Function.Injective ![x, y, z, u] := by
      rw [← List.nodup_ofFn]
      simp [hxy, hxz, hyz, ne hx hut, ne hy hut, ne hz hut]
    refine h₃ ⟨⟨_, hinj⟩, fun s hs => ?_⟩
    simp only [T₃, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact img _ ht rfl (by simp [hx, hy, hz])
    · exact img _ ht' rfl (by simp [hx', hy', hu])
    · exact img _ ht'' rfl (by simp [hx'', hz'', hw])
  · have hinj : Function.Injective ![u, y, x, z, w] := by
      rw [← List.nodup_ofFn]
      simp [hxy.symm, hxz, hyz, huw, (ne hx hut).symm, (ne hy hut).symm, (ne hz hut).symm,
        ne hx hwt, ne hy hwt, ne hz hwt]
    refine h₄ ⟨⟨_, hinj⟩, fun s hs => ?_⟩
    simp only [T₄, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact img _ ht' rfl (by simp [hx', hy', hu])
    · exact img _ ht rfl (by simp [hx, hy, hz])
    · exact img _ ht'' rfl (by simp [hx'', hz'', hw])

/-- A triple system omits `𝒯₃` and `𝒯₄` exactly when every triple has two private pairs. -/
theorem hasPrivateApex_iff (hH : IsTripleSystem H) :
    HasPrivateApex H ↔ ¬ Contains T₃ H ∧ ¬ Contains T₄ H := by
  classical
  refine ⟨fun h => ⟨h.not_contains_T₃, h.not_contains_T₄⟩, fun ⟨h₃, h₄⟩ t ht => ?_⟩
  by_contra! hcon
  have key {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x ∈ t) (hy : y ∈ t)
      (hz : z ∈ t) (h1 : ∃ t' ∈ H, x ∈ t' ∧ y ∈ t' ∧ t' ≠ t)
      (h2 : ∃ t' ∈ H, x ∈ t' ∧ z ∈ t' ∧ t' ≠ t) : False := by
    obtain ⟨t', ht', hx', hy', hne'⟩ := h1
    obtain ⟨t'', ht'', hx'', hz'', hne''⟩ := h2
    exact not_two_shared hH h₃ h₄ ht ht' ht'' hne' hne'' hxy hxz hyz hx hy hz hx' hy' hx'' hz''
  have symm {x y : V} (h1 : ∃ t' ∈ H, x ∈ t' ∧ y ∈ t' ∧ t' ≠ t) :
      ∃ t' ∈ H, y ∈ t' ∧ x ∈ t' ∧ t' ≠ t := by
    obtain ⟨t', ht', hx', hy', hne'⟩ := h1
    exact ⟨t', ht', hy', hx', hne'⟩
  -- a vertex `x`, a vertex `y` joined to it by a shared pair, and the third vertex `z`
  obtain ⟨x, hx⟩ : t.Nonempty := Finset.card_pos.1 (by rw [hH t ht]; decide)
  obtain ⟨y, hy, hyx, hS⟩ := hcon x hx
  obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({x, y} : Finset V)) (t := t) (by rw [hH t ht, Finset.card_pair hyx.symm]; decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
  obtain ⟨hzx, hzy⟩ := hzn
  have ht' : t = {x, y, z} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · simp [Finset.insert_subset_iff, hx, hy, hz]
    · rw [hH t ht, Finset.card_eq_three.2 ⟨x, y, z, hyx.symm, Ne.symm hzx, Ne.symm hzy, rfl⟩]
  obtain ⟨w, hw, hwz, hS'⟩ := hcon z hz
  have hw' : w = x ∨ w = y ∨ w = z := by simpa [ht'] using hw
  rcases hw' with rfl | rfl | rfl
  · exact key hyx.symm (Ne.symm hzx) (Ne.symm hzy) hx hy hz hS (symm hS')
  · exact key hyx (Ne.symm hzy) (Ne.symm hzx) hy hx hz (symm hS) (symm hS')
  · exact hwz rfl

/-- **Pair colouring.**  The pairs of vertices of a triple system that omits `𝒯₃` and `𝒯₄` have a
colouring in which every colour is used at most twice and no triple is rainbow. -/
theorem exists_twoBounded_coloring (hH : IsTripleSystem H) (h₃ : ¬ Contains T₃ H)
    (h₄ : ¬ Contains T₄ H) :
    ∃ χ : Sym2 V → Sym2 V ⊕ Finset V, TwoBounded χ ∧ ∀ t ∈ H, ¬ IsRainbow χ (t : Set V) := by
  classical
  choose a ha hpriv using (hasPrivateApex_iff hH).2 ⟨h₃, h₄⟩
  -- the two pairs of a triple `t` that contain its vertex `a t` get the colour `t`
  let χ (p : Sym2 V) : Sym2 V ⊕ Finset V :=
    if h : ∃ t, ∃ ht : t ∈ H, a t ht ∈ p ∧ ∀ x ∈ p, x ∈ t then .inr h.choose else .inl p
  have hχ {t : Finset V} (ht : t ∈ H) {y : V} (hy : y ∈ t) (hya : y ≠ a t ht) :
      χ s(a t ht, y) = .inr t := by
    have h : ∃ t', ∃ ht' : t' ∈ H, a t' ht' ∈ s(a t ht, y) ∧ ∀ x ∈ s(a t ht, y), x ∈ t' :=
      ⟨t, ht, by simp, by simp [ha t ht, hy]⟩
    obtain ⟨h1, -, h2⟩ := h.choose_spec
    simp only [χ, dite_eq_left h]
    exact congrArg _ (hpriv t ht y hy hya _ h1 (h2 _ (by simp)) (h2 _ (by simp)))
  refine ⟨χ, ?_, fun t ht hr => ?_⟩
  · rintro (q | t)
    · have hsub : {p : Sym2 V | ¬ p.IsDiag ∧ χ p = .inl q} ⊆ {q} := by
        rintro p ⟨-, hp⟩
        simp only [χ] at hp
        split_ifs at hp
        exact Sum.inl.inj hp
      exact (Set.encard_le_encard hsub).trans (by simp)
    · have hsub : {p : Sym2 V | ¬ p.IsDiag ∧ χ p = .inr t} ⊆
          {p | ∃ ht : t ∈ H, ∃ y ∈ t.erase (a t ht), s(a t ht, y) = p} := by
        rintro p ⟨hd, hp⟩
        simp only [χ] at hp
        split_ifs at hp with h
        have h' := h.choose_spec
        rw [Sum.inr.inj hp] at h'
        obtain ⟨ht, h1, h2⟩ := h'
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 h1
        exact ⟨ht, y, Finset.mem_erase.2 ⟨fun e => hd (by simp [e]), h2 y (by simp)⟩, rfl⟩
      refine (Set.encard_le_encard hsub).trans ?_
      by_cases ht : t ∈ H
      · have himg : {p | ∃ ht : t ∈ H, ∃ y ∈ t.erase (a t ht), s(a t ht, y) = p} =
            (fun y => s(a t ht, y)) '' (t.erase (a t ht) : Set V) := by
          ext p
          exact ⟨fun ⟨_, y, hy, e⟩ => ⟨y, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨ht, y, hy, e⟩⟩
        rw [himg]
        refine (Set.encard_image_le _ _).trans ?_
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem (ha t ht), hH t ht]
        rfl
      · simp [ht]
  · have hcard : 1 < (t.erase (a t ht)).card := by
      rw [Finset.card_erase_of_mem (ha t ht), hH t ht]
      decide
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.1 hcard
    rw [Finset.mem_erase] at hy hz
    refine hyz (Sym2.congr_right.1 (hr s(a t ht, y) s(a t ht, z) ?_ ?_ ?_ ?_
      ((hχ ht hy.2 hy.1).trans (hχ ht hz.2 hz.1).symm)))
    · simpa using hy.1.symm
    · simpa using hz.1.symm
    · simp [ha t ht, hy.2]
    · simp [ha t ht, hz.2]

/-- Under the rainbow partition principle for two-bounded colourings, every triple system on `V`
that omits `𝒯₃` and `𝒯₄` has a proper colouring with countably many colours. -/
theorem exists_isProper_of_rainbowPartition (hV : RainbowPartition V) (hH : IsTripleSystem H)
    (h₃ : ¬ Contains T₃ H) (h₄ : ¬ Contains T₄ H) : ∃ c : V → ℕ, IsProper H c := by
  obtain ⟨χ, hχ, hr⟩ := exists_twoBounded_coloring hH h₃ h₄
  obtain ⟨f, hf⟩ := hV _ χ hχ
  exact ⟨f, fun t ht ⟨k, hk⟩ => hr t ht fun p q hp hq hpt hqt =>
    hf k p q hp hq (fun x hx => hk x (hpt x hx)) fun x hx => hk x (hqt x hx)⟩

/-- If `ω₁` satisfies the rainbow partition principle for two-bounded colourings, then no triple
system of chromatic number `ℵ₁` on `ω₁` omits `𝒯₃` and `𝒯₄`.  In particular none omits all four
configurations, so the existence statement of Problem 9/C fails. -/
theorem no_system_on_omega1_of_rainbowPartition (hR : RainbowPartition Omega1) :
    ¬ ∃ H : Set (Finset Omega1), IsTripleSystem H ∧ chromaticNumber H = ℵ₁ ∧
      ¬ Contains T₃ H ∧ ¬ Contains T₄ H := by
  rintro ⟨H, hH, hχ, h₃, h₄⟩
  obtain ⟨c, hc⟩ := exists_isProper_of_rainbowPartition hR hH h₃ h₄
  have hle : chromaticNumber H ≤ ℵ₀ := csInf_le' ⟨ℕ, c, mk_nat, hc⟩
  exact aleph0_lt_aleph_one.not_ge (hχ ▸ hle)

end Rainbow

end EGHFourConfiguration

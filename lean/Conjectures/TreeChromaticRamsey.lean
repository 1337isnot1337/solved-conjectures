import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# Tree chromatic Ramsey numbers

Let `T` be an `r`-uniform hypertree with `k ≥ 2` edges in which every edge has at most `b`
vertices shared with other edges. `exists_weak_coloring` proves that a finite `r`-uniform
hypergraph whose edges carry `t` labels, without a copy of `T` in one label, has a weak vertex
coloring with `1 + 32 t b² k³` colors.

The hypertree is given by an order of its edges in which every later edge meets the union of the
earlier ones in exactly one vertex.
-/

namespace TreeChromaticRamsey

open Finset

/-! ## Sinks and Eulerian sets of arcs -/

section Arcs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex has as many arcs of `T` leaving it as entering it. -/
def Balanced (T : Finset (V × V)) : Prop :=
  ∀ v, (T.filter fun p => p.1 = v).card = (T.filter fun p => p.2 = v).card

omit [Fintype V] in
lemma balanced_union {T C : Finset (V × V)} (h : Disjoint T C) (hT : Balanced T)
    (hC : Balanced C) : Balanced (T ∪ C) := by
  intro v
  rw [filter_union, filter_union, card_union_of_disjoint (disjoint_filter_filter h),
    card_union_of_disjoint (disjoint_filter_filter h), hT v, hC v]

/-- A map without fixed set would give a cycle; on a nonempty closed set it permutes. -/
lemma exists_cycle (σ : V → V) (U : Finset V) (hU : U.Nonempty) (hσ : ∀ v ∈ U, σ v ∈ U) :
    ∃ P ⊆ U, P.Nonempty ∧ Balanced (P.image fun v => (v, σ v)) := by
  classical
  set F := U.powerset.filter fun P => P.Nonempty ∧ ∀ v ∈ P, σ v ∈ P with hF
  have hne : F.Nonempty := ⟨U, mem_filter.mpr ⟨mem_powerset_self U, hU, hσ⟩⟩
  obtain ⟨P, hP, hmin⟩ := exists_min_image F card hne
  obtain ⟨hPU, hPne, hPc⟩ := mem_filter.mp hP
  rw [mem_powerset] at hPU
  have himg : P.image σ = P := by
    have h1 : P.image σ ⊆ P := image_subset_iff.mpr hPc
    refine eq_of_subset_of_card_le h1 (hmin _ (mem_filter.mpr ⟨?_, hPne.image _, ?_⟩))
    · exact mem_powerset.mpr (h1.trans hPU)
    · intro v hv
      exact mem_image_of_mem _ (h1 hv)
  have hinj : Set.InjOn σ P := card_image_iff.mp (by rw [himg])
  refine ⟨P, hPU, hPne, fun v => ?_⟩
  have h1 : (P.image fun w => (w, σ w)).filter (fun p => p.1 = v) =
      (P.filter fun w => w = v).image fun w => (w, σ w) := by
    rw [filter_image]
  have h2 : (P.image fun w => (w, σ w)).filter (fun p => p.2 = v) =
      (P.filter fun w => σ w = v).image fun w => (w, σ w) := by
    rw [filter_image]
  have inj : Function.Injective fun w => (w, σ w) := fun a c h => (Prod.ext_iff.mp h).1
  rw [h1, h2, card_image_of_injective _ inj, card_image_of_injective _ inj]
  by_cases hv : v ∈ P
  · have a : P.filter (fun w => w = v) = {v} := by
      rw [filter_eq', ite_eq_left hv]
    obtain ⟨u, hu, huv⟩ := mem_image.mp (himg.symm ▸ hv : v ∈ P.image σ)
    have c : P.filter (fun w => σ w = v) = {u} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hu, huv⟩, fun w hw => ?_⟩
      obtain ⟨hw, hwv⟩ := mem_filter.mp hw
      exact hinj hw hu (hwv.trans huv.symm)
    rw [a, c, card_singleton, card_singleton]
  · have a : P.filter (fun w => w = v) = ∅ := by
      rw [filter_eq', ite_eq_right hv]
    have c : P.filter (fun w => σ w = v) = ∅ :=
      filter_eq_empty_iff.mpr fun w hw h => hv (h ▸ hPc w hw)
    rw [a, c]

/-- The charge transfers: enlarge the Eulerian set until a free sink appears. -/
lemma exists_sink (A T : Finset (V × V)) (hTA : T ⊆ A) (hT : Balanced T) (U : Finset V)
    (hU : U.Nonempty) : ∃ T' z, T ⊆ T' ∧ T' ⊆ A ∧ Balanced T' ∧ z ∈ U ∧
      ∀ y ∈ U, (z, y) ∈ A → (z, y) ∈ T' := by
  classical
  set F := A.powerset.filter fun S => T ⊆ S ∧ Balanced S with hF
  have hne : F.Nonempty :=
    ⟨T, mem_filter.mpr ⟨mem_powerset.mpr hTA, Subset.rfl, hT⟩⟩
  obtain ⟨T', hT', hmax⟩ := exists_max_image F card hne
  obtain ⟨h1, h2, h3⟩ := mem_filter.mp hT'
  rw [mem_powerset] at h1
  by_contra hc
  push Not at hc
  have step : ∀ z, ∃ y, z ∈ U → y ∈ U ∧ (z, y) ∈ A ∧ (z, y) ∉ T' := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨y, hy, ha, hn⟩ := hc T' z h2 h1 h3 hz
      exact ⟨y, fun _ => ⟨hy, ha, hn⟩⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose σ hσ using step
  obtain ⟨P, hPU, hPne, hbal⟩ := exists_cycle σ U hU fun v hv => (hσ v hv).1
  set C := P.image fun v => (v, σ v) with hC
  have hdis : Disjoint T' C := by
    refine disjoint_right.mpr fun p hp => ?_
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    exact (hσ v (hPU hv)).2.2
  have hCA : C ⊆ A := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    exact (hσ v (hPU hv)).2.1
  have := hmax (T' ∪ C) (mem_filter.mpr ⟨mem_powerset.mpr (union_subset h1 hCA),
    h2.trans subset_union_left, balanced_union hdis h3 hbal⟩)
  rw [card_union_of_disjoint hdis] at this
  have : 0 < C.card := card_pos.mpr (hPne.image _)
  lia

/-- A graph whose arcs leave each vertex at most `D` times is `2 D + 1` colorable. -/
lemma exists_coloring_of_outdegree {N D : ℕ} (hN : 2 * D < N) (A : Finset (V × V))
    (hout : ∀ v, (A.filter fun p => p.1 = v).card ≤ D) :
    ∃ col : V → Fin N, ∀ p ∈ A, p.1 ≠ p.2 → col p.1 ≠ col p.2 := by
  have : NeZero N := ⟨by lia⟩
  have key : ∀ U : Finset V, ∃ col : V → Fin N,
      ∀ p ∈ A, p.1 ∈ U → p.2 ∈ U → p.1 ≠ p.2 → col p.1 ≠ col p.2 := by
    intro U
    induction h : U.card generalizing U with
    | zero =>
      rw [card_eq_zero] at h
      exact ⟨fun _ => 0, fun p _ h1 => by simp [h] at h1⟩
    | succ n ih =>
      set A' := A.filter fun p => p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2 with hA'
      have hUne : U.Nonempty := card_pos.mp (by lia)
      -- some vertex has at most `2 D` neighbours inside `U`
      have : ∃ z ∈ U, (A'.filter fun p => p.1 = z).card +
          (A'.filter fun p => p.2 = z).card ≤ 2 * D := by
        refine exists_le_of_sum_le hUne ?_
        have s1 : ∑ z ∈ U, (A'.filter fun p => p.1 = z).card = A'.card :=
          (card_eq_sum_card_fiberwise fun p hp => (mem_filter.mp hp).2.1).symm
        have s2 : ∑ z ∈ U, (A'.filter fun p => p.2 = z).card = A'.card :=
          (card_eq_sum_card_fiberwise fun p hp => (mem_filter.mp hp).2.2.1).symm
        have s3 : A'.card ≤ ∑ _z ∈ U, D := by
          rw [← s1]
          exact sum_le_sum fun z _ =>
            (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hout z)
        rw [sum_add_distrib, s1, s2, sum_const, smul_eq_mul]
        rw [sum_const, smul_eq_mul] at s3
        nlinarith
      obtain ⟨z, hz, hdeg⟩ := this
      obtain ⟨col, hcol⟩ := ih (U.erase z) (by rw [card_erase_of_mem hz]; lia)
      set bad := (A'.filter fun p => p.1 = z).image (fun p => col p.2) ∪
        (A'.filter fun p => p.2 = z).image (fun p => col p.1) with hbad
      have : bad.card < (univ : Finset (Fin N)).card := by
        rw [card_univ, Fintype.card_fin]
        refine lt_of_le_of_lt ((card_union_le _ _).trans
          (Nat.add_le_add card_image_le card_image_le)) (by lia)
      obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card this
      refine ⟨Function.update col z c, fun p hp h1 h2 hne => ?_⟩
      have hp' : p ∈ A' := mem_filter.mpr ⟨hp, h1, h2, hne⟩
      by_cases e1 : p.1 = z
      · have e2 : p.2 ≠ z := fun e => hne (e1.trans e.symm)
        rw [e1, Function.update_self, Function.update_of_ne e2]
        refine fun e => hc (mem_union_left _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp', e1⟩, e.symm⟩))
      by_cases e2 : p.2 = z
      · rw [e2, Function.update_self, Function.update_of_ne e1]
        refine fun e => hc (mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp', e2⟩, e⟩))
      rw [Function.update_of_ne e1, Function.update_of_ne e2]
      exact hcol p hp (mem_erase.mpr ⟨e1, h1⟩) (mem_erase.mpr ⟨e2, h2⟩) hne
  obtain ⟨col, h⟩ := key univ
  exact ⟨col, fun p hp => h p hp (mem_univ _) (mem_univ _)⟩

end Arcs

/-! ## The hypertree -/

/-- A hypertree with `k` edges of size `r`, listed so that every later edge meets the union of
the earlier ones in exactly one vertex. -/
structure Tree (W : Type*) [DecidableEq W] (k r : ℕ) where
  /-- The edges. -/
  e : Fin k → Finset W
  card : ∀ i, (e i).card = r
  cover : ∀ w, ∃ i, w ∈ e i
  link : ∀ i : Fin k, 0 < i.val → (e i ∩ (Iio i).biUnion e).card = 1

namespace Tree

variable {W : Type*} [DecidableEq W] {k r : ℕ} (T : Tree W k r)

/-- The first edge containing a vertex. -/
def home (w : W) : Fin k :=
  (univ.filter fun i => w ∈ T.e i).min' (by
    obtain ⟨i, hi⟩ := T.cover w
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)

lemma mem_home (w : W) : w ∈ T.e (T.home w) :=
  (mem_filter.mp (min'_mem (univ.filter fun i => w ∈ T.e i) _)).2

lemma home_le {w : W} {i : Fin k} (h : w ∈ T.e i) : T.home w ≤ i :=
  min'_le (univ.filter fun j => w ∈ T.e j) i
    (mem_filter (p := fun j => w ∈ T.e j).mpr ⟨mem_univ i, h⟩)

lemma exists_anchor {i : Fin k} (hi : 0 < i.val) : ∃ a, a ∈ T.e i ∧ T.home a < i ∧
    ∀ w ∈ T.e i, T.home w < i → w = a := by
  obtain ⟨a, ha⟩ := card_eq_one.mp (T.link i hi)
  have mem : ∀ w, w ∈ T.e i → T.home w < i → w = a := by
    intro w hw h
    have : w ∈ T.e i ∩ (Iio i).biUnion T.e :=
      mem_inter.mpr ⟨hw, mem_biUnion.mpr ⟨_, mem_Iio.mpr h, T.mem_home w⟩⟩
    rwa [ha, mem_singleton] at this
  have : a ∈ T.e i ∩ (Iio i).biUnion T.e := ha ▸ mem_singleton_self a
  obtain ⟨h1, h2⟩ := mem_inter.mp this
  obtain ⟨j, hj, haj⟩ := mem_biUnion.mp h2
  exact ⟨a, h1, (T.home_le haj).trans_lt (mem_Iio.mp hj), mem⟩

/-- The children of an edge: the later edges attached to a vertex first met there. -/
def children (g : Fin k) : Finset (Fin k) :=
  univ.filter fun h => g < h ∧ ∃ a ∈ T.e h, T.home a = g

/-- An edge together with all its descendants. -/
def desc (g : Fin k) : Finset (Fin k) :=
  insert g ((T.children g).attach.biUnion fun h => desc h.1)
  termination_by k - g.val
  decreasing_by
    have h1 : g < h.1 := (mem_filter.mp h.2).2.1
    have := h.1.isLt
    have : g.val < h.1.val := h1
    lia

lemma mem_desc {g h : Fin k} : h ∈ T.desc g ↔ h = g ∨ ∃ c ∈ T.children g, h ∈ T.desc c := by
  rw [desc]
  simp

lemma lt_of_child {g c : Fin k} (h : c ∈ T.children g) : g < c := (mem_filter.mp h).2.1

lemma self_mem_desc (g : Fin k) : g ∈ T.desc g := T.mem_desc.mpr (Or.inl rfl)

lemma le_of_mem_desc {g h : Fin k} (hh : h ∈ T.desc g) : g ≤ h := by
  induction hn : k - g.val using Nat.strong_induction_on generalizing g with
  | h n ih =>
    rcases T.mem_desc.mp hh with rfl | ⟨c, hc, h'⟩
    · exact le_rfl
    have h1 := T.lt_of_child hc
    have h2 : g.val < c.val := h1
    have h3 := c.isLt
    exact h1.le.trans (ih (k - c.val) (by lia) h' rfl)

/-- The anchor of a child is its only vertex with an earlier home, namely the parent. -/
lemma child_anchor {g c : Fin k} (hc : c ∈ T.children g) {w : W} (hw : w ∈ T.e c)
    (hlt : T.home w < c) : T.home w = g := by
  obtain ⟨-, hgc, a, ha, hag⟩ := mem_filter.mp hc
  have pos : 0 < c.val := by have : g.val < c.val := hgc; lia
  obtain ⟨a0, -, -, uniq⟩ := T.exists_anchor pos
  rw [uniq w hw hlt, ← uniq a ha (hag ▸ hgc), hag]

lemma child_unique {g g' c : Fin k} (h : c ∈ T.children g) (h' : c ∈ T.children g') : g = g' := by
  obtain ⟨-, hgc, a, ha, hag⟩ := mem_filter.mp h
  rw [← hag, T.child_anchor h' ha (hag ▸ hgc)]

/-- A vertex of a descendant edge lies below, or is the anchor of the branch. -/
lemma home_of_mem_desc {g h : Fin k} (hh : h ∈ T.desc g) {w : W} (hw : w ∈ T.e h) :
    T.home w ∈ T.desc g ∨ (w ∈ T.e g ∧ T.home w < g) := by
  induction hn : k - g.val using Nat.strong_induction_on generalizing g with
  | h n ih =>
    rcases T.mem_desc.mp hh with rfl | ⟨c, hc, h'⟩
    · rcases (T.home_le hw).lt_or_eq with h1 | h1
      · exact Or.inr ⟨hw, h1⟩
      · exact Or.inl (h1 ▸ T.self_mem_desc _)
    have h1 := T.lt_of_child hc
    have h2 : g.val < c.val := h1
    have h3 := c.isLt
    rcases ih (k - c.val) (by lia) h' rfl with h4 | ⟨h4, h5⟩
    · exact Or.inl (T.mem_desc.mpr (Or.inr ⟨c, hc, h4⟩))
    · exact Or.inl (T.child_anchor hc h4 h5 ▸ T.self_mem_desc g)

/-- Distinct children have disjoint branches. -/
lemma disjoint_desc {g c c' : Fin k} (hc : c ∈ T.children g) (hc' : c' ∈ T.children g)
    (hne : c ≠ c') : Disjoint (T.desc c) (T.desc c') := by
  -- every descendant other than the root of a branch is a child of a member
  have parent : ∀ (c h : Fin k), h ∈ T.desc c → h ≠ c → ∃ p ∈ T.desc c, h ∈ T.children p := by
    intro c h hh
    induction hn : k - c.val using Nat.strong_induction_on generalizing c with
    | h n ih =>
      intro hne
      rcases T.mem_desc.mp hh with rfl | ⟨d, hd, h'⟩
      · exact absurd rfl hne
      by_cases hhd : h = d
      · exact ⟨c, T.self_mem_desc c, hhd ▸ hd⟩
      have h2 : c.val < d.val := T.lt_of_child hd
      have h3 := d.isLt
      obtain ⟨p, hp, hpc⟩ := ih (k - d.val) (by lia) d h' rfl hhd
      exact ⟨p, T.mem_desc.mpr (Or.inr ⟨d, hd, hp⟩), hpc⟩
  have root : ∀ (c c' : Fin k), c ∈ T.children g → c' ∈ T.children g → c ≠ c' →
      c ∉ T.desc c' := by
    intro c c' hc hc' hne h
    obtain ⟨p, hp, hpc⟩ := parent c' c h hne
    have := T.le_of_mem_desc hp
    rw [T.child_unique hpc hc] at this
    exact absurd (T.lt_of_child hc') (not_lt.mpr this)
  refine disjoint_left.mpr fun h h1 h2 => ?_
  induction hv : h.val using Nat.strong_induction_on generalizing h with
  | h n ih =>
    by_cases e1 : h = c
    · exact root c c' hc hc' hne (e1 ▸ h2)
    by_cases e2 : h = c'
    · exact root c' c hc' hc hne.symm (e2 ▸ h1)
    obtain ⟨p, hp, hpc⟩ := parent c h h1 e1
    obtain ⟨p', hp', hpc'⟩ := parent c' h h2 e2
    obtain rfl := T.child_unique hpc hpc'
    have : p.val < h.val := T.lt_of_child hpc
    exact ih p.val (by lia) p hp hp' rfl

/-- The number of edges of a branch. -/
def size (g : Fin k) : ℕ := (T.desc g).card

lemma size_eq (g : Fin k) : T.size g = 1 + ∑ c ∈ T.children g, T.size c := by
  have h1 : T.desc g = insert g ((T.children g).biUnion T.desc) := by
    ext h
    rw [T.mem_desc]
    simp
  have h2 : g ∉ (T.children g).biUnion T.desc := by
    intro h
    obtain ⟨c, hc, h⟩ := mem_biUnion.mp h
    exact absurd (T.lt_of_child hc) (not_lt.mpr (T.le_of_mem_desc h))
  unfold size
  rw [h1, card_insert_of_notMem h2, card_biUnion, add_comm]
  exact fun c hc c' hc' hne => T.disjoint_desc hc hc' hne

lemma size_pos (g : Fin k) : 0 < T.size g := card_pos.mpr ⟨g, T.self_mem_desc g⟩

lemma size_le (g : Fin k) : T.size g ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin k)

lemma size_child {g c : Fin k} (hc : c ∈ T.children g) : T.size c < T.size g := by
  have := single_le_sum (f := T.size) (fun _ _ => Nat.zero_le _) hc
  rw [T.size_eq g]
  lia

lemma desc_zero {z : Fin k} (hz : z.val = 0) : T.desc z = univ := by
  refine eq_univ_of_forall fun h => ?_
  induction hv : h.val using Nat.strong_induction_on generalizing h with
  | h n ih =>
    rcases Nat.eq_zero_or_pos h.val with h0 | h0
    · rw [show h = z from Fin.ext (h0.trans hz.symm)]
      exact T.self_mem_desc z
    obtain ⟨a, ha, hlt, -⟩ := T.exists_anchor h0
    have hp : T.home a ∈ T.desc z := ih (T.home a).val (hv ▸ hlt) _ rfl
    have hc : h ∈ T.children (T.home a) :=
      mem_filter.mpr ⟨mem_univ _, hlt, a, ha, rfl⟩
    -- a child of a member is a member
    have closed : ∀ (g p : Fin k), p ∈ T.desc g → h ∈ T.children p → h ∈ T.desc g := by
      intro g p hp hc
      induction hm : k - g.val using Nat.strong_induction_on generalizing g with
      | h m ih' =>
        rcases T.mem_desc.mp hp with rfl | ⟨d, hd, h'⟩
        · exact T.mem_desc.mpr (Or.inr ⟨h, hc, T.self_mem_desc h⟩)
        have h2 : g.val < d.val := T.lt_of_child hd
        have h3 := d.isLt
        exact T.mem_desc.mpr (Or.inr ⟨d, hd, ih' (k - d.val) (by lia) d h' rfl⟩)
    exact closed z _ hp hc

/-- The vertices of an edge shared with another edge. -/
def shared (i : Fin k) : Finset W := (T.e i).filter fun w => ∃ j, j ≠ i ∧ w ∈ T.e j

end Tree

/-! ## Distributions on copies of branches -/

section Main

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] {k r t N b : ℕ}
  (T : Tree W k r) (Ed : Finset (Finset V)) (lab : Finset V → Fin t)

/-- A vertex map together with its color tokens and vertex tokens. -/
abbrev Sample (W V : Type*) (k N : ℕ) := (W → V) × (Fin k → Fin N) × (Fin k → Finset V)

/-- `f` is a copy of the branch at `g` in label `a` which sends the anchor to `x`. -/
def IsCopy (a : Fin t) (x : V) (g : Fin k) (f : W → V) : Prop :=
  Set.InjOn f {w | T.home w ∈ T.desc g ∨ (w ∈ T.e g ∧ T.home w < g)} ∧
    (∀ h ∈ T.desc g, (T.e h).image f ∈ Ed ∧ lab ((T.e h).image f) = a) ∧
    ∀ w ∈ T.e g, T.home w < g → f w = x

/-- The expected value. -/
def ex {α : Type*} [Fintype α] (μ F : α → ℝ) : ℝ := ∑ ω, μ ω * F ω

/-- The number of color tokens of color `c`. -/
def nc (g : Fin k) (ω : Sample W V k N) (c : Fin N) : ℝ :=
  ∑ h ∈ T.desc g, if ω.2.1 h = c then 1 else 0

/-- The number of vertex tokens at `v`. -/
def nx (g : Fin k) (ω : Sample W V k N) (v : V) : ℝ :=
  ∑ h ∈ T.desc g, if v ∈ ω.2.2 h then 1 else 0

/-- The number of color tokens matching the present color of `v`. -/
def nv (col : V → Option (Fin N)) (g : Fin k) (ω : Sample W V k N) (v : V) : ℝ :=
  ∑ h ∈ T.desc g, if col v = some (ω.2.1 h) then 1 else 0

/-- Prefix blocks of color `c` and exceptions already colored `c`. -/
def load (col : V → Option (Fin N)) (g : Fin k) (ω : Sample W V k N) (c : Fin N) : ℝ :=
  nc T g ω c + ∑ h ∈ T.desc g, (((ω.2.2 h).filter fun v => col v = some c).card : ℝ)

/-- The properties of the support of a distribution. -/
def Supp (col : V → Option (Fin N)) (b : ℕ) (a : Fin t) (x : V) (g : Fin k)
    (ω : Sample W V k N) : Prop :=
  IsCopy T Ed lab a x g ω.1 ∧ (∀ h ∈ T.desc g, (ω.2.2 h).card ≤ b - 1) ∧
    ∀ w, T.home w ∈ T.desc g → ∃ h ∈ T.desc g,
      ω.1 w ∈ ω.2.2 h ∨ col (ω.1 w) = some (ω.2.1 h)

/-- The bound `p_s` on the expected multiplicity of a token. -/
noncomputable def bound (b k s : ℕ) : ℝ :=
  (s : ℝ) / (16 * b * k ^ 2) * (1 + (s : ℝ) / k)

/-- A distribution usable for a child branch. -/
structure Child (col : V → Option (Fin N)) (b : ℕ) (a : Fin t) (y : V) (g : Fin k)
    (μ : Sample W V k N → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ μ ω
  total : ∑ ω, μ ω = 1
  supp : ∀ ω, μ ω ≠ 0 → Supp T Ed lab col b a y g ω
  colors : ∀ c, ex μ (fun ω => nc T g ω c) ≤ bound b k (T.size g)
  verts : ∀ v, ex μ (fun ω => nx T g ω v) ≤ bound b k (T.size g)

lemma ex_le_ex {α : Type*} [Fintype α] {μ F G : α → ℝ} (h0 : ∀ ω, 0 ≤ μ ω)
    (h : ∀ ω, μ ω ≠ 0 → F ω ≤ G ω) : ex μ F ≤ ex μ G := by
  refine sum_le_sum fun ω _ => ?_
  rcases eq_or_ne (μ ω) 0 with h1 | h1
  · simp [h1]
  · exact mul_le_mul_of_nonneg_left (h ω h1) (h0 ω)

lemma ex_const {α : Type*} [Fintype α] {μ : α → ℝ} (h : ∑ ω, μ ω = 1) (c : ℝ) :
    ex μ (fun _ => c) = c := by
  rw [ex, ← sum_mul, h, one_mul]

lemma ex_add {α : Type*} [Fintype α] (μ F G : α → ℝ) :
    ex μ (fun ω => F ω + G ω) = ex μ F + ex μ G := by
  simp only [ex, mul_add, sum_add_distrib]

lemma ex_sum {α ι : Type*} [Fintype α] (μ : α → ℝ) (s : Finset ι) (F : ι → α → ℝ) :
    ex μ (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, ex μ (F i) := by
  unfold ex
  rw [sum_comm]
  exact sum_congr rfl fun ω _ => mul_sum _ _ _

/-- Expected values of a product of functions of independent coordinates. -/
lemma ex_pi_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (μ F : ι → α → ℝ) :
    ex (fun ω : ι → α => ∏ i, μ i (ω i)) (fun ω => ∏ i, F i (ω i)) = ∏ i, ex (μ i) (F i) := by
  unfold ex
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun ω _ => prod_mul_distrib.symm

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {μ : ι → α → ℝ}

lemma ex_pi_one (h : ∀ i, ∑ a, μ i a = 1) (i : ι) (F : α → ℝ) :
    ex (fun ω : ι → α => ∏ i, μ i (ω i)) (fun ω => F (ω i)) = ex (μ i) F := by
  have := ex_pi_prod μ (fun j a => if j = i then F a else 1)
  have h1 : (fun ω : ι → α => ∏ j, if j = i then F (ω j) else 1) = fun ω => F (ω i) := by
    funext ω
    rw [prod_ite_eq' univ i (fun j => F (ω j)), ite_eq_left (mem_univ i)]
  rw [h1] at this
  rw [this, prod_eq_single i]
  · simp
  · intro j _ hj
    simp only [ite_eq_right hj]
    exact ex_const (h j) 1
  · simp

lemma ex_pi_two (h : ∀ i, ∑ a, μ i a = 1) {i j : ι} (hij : i ≠ j) (F : α → α → ℝ) :
    ex (fun ω : ι → α => ∏ i, μ i (ω i)) (fun ω => F (ω i) (ω j)) =
      ex (μ i) (fun a => ex (μ j) (F a)) := by
  classical
  -- expand `F` on indicators
  have expand : ∀ a c, F a c = ∑ x, ∑ y, F x y *
      ((if a = x then 1 else 0) * if c = y then 1 else 0) := by
    intro a c
    simp [mul_ite, sum_ite_eq]
  have prod2 : ∀ x y, ex (fun ω : ι → α => ∏ i, μ i (ω i))
      (fun ω => (if ω i = x then (1 : ℝ) else 0) * if ω j = y then 1 else 0) =
      μ i x * μ j y := by
    intro x y
    have := ex_pi_prod μ (fun l a => if l = i then (if a = x then 1 else 0)
      else if l = j then (if a = y then 1 else 0) else 1)
    have h1 : (fun ω : ι → α => ∏ l, if l = i then (if ω l = x then (1 : ℝ) else 0)
        else if l = j then (if ω l = y then 1 else 0) else 1) =
        fun ω => (if ω i = x then 1 else 0) * if ω j = y then 1 else 0 := by
      funext ω
      rw [← mul_prod_erase univ _ (mem_univ i),
        ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
        prod_eq_one, mul_one, ite_eq_left rfl, ite_eq_right hij.symm, ite_eq_left rfl]
      intro l hl
      obtain ⟨hlj, hl⟩ := mem_erase.mp hl
      rw [ite_eq_right (ne_of_mem_erase hl), ite_eq_right hlj]
    rw [h1] at this
    have one : ∀ (l : ι) (x : α), ex (μ l) (fun a => if a = x then 1 else 0) = μ l x := by
      intro l x
      simp [ex, mul_ite]
    rw [this, ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      prod_eq_one, mul_one]
    · simp only [ite_eq_left, ite_eq_right hij.symm, one]
    intro l hl
    obtain ⟨hlj, hl⟩ := mem_erase.mp hl
    simp only [ite_eq_right (ne_of_mem_erase hl), ite_eq_right hlj]
    exact ex_const (h l) 1
  have lhs : ex (fun ω : ι → α => ∏ i, μ i (ω i)) (fun ω => F (ω i) (ω j)) =
      ∑ x, ∑ y, F x y * (μ i x * μ j y) := by
    have : (fun ω : ι → α => F (ω i) (ω j)) = fun ω => ∑ x, ∑ y, F x y *
        ((if ω i = x then 1 else 0) * if ω j = y then 1 else 0) :=
      funext fun ω => expand _ _
    rw [this, ex_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [ex_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← prod2 x y]
    unfold ex
    rw [mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  rw [lhs]
  unfold ex
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-! ## The arithmetic -/

lemma bound_nonneg (b k s : ℕ) : 0 ≤ bound b k s := by
  unfold bound
  positivity

lemma bound_le {b k s : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) (hs : s ≤ k) :
    bound b k s ≤ (s : ℝ) / (8 * b * k ^ 2) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (s : ℝ) / k ≤ 1 := (div_le_one hk').mpr (by exact_mod_cast hs)
  unfold bound
  refine (mul_le_mul_of_nonneg_left (show 1 + (s : ℝ) / k ≤ 2 by linarith)
    (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-- Conditioning on success is paid for by the slack of the parent. -/
lemma arithmetic {ι : Type*} (s : Finset ι) (σ : ι → ℕ) {b k S : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hS : S = 1 + ∑ i ∈ s, σ i) (hSk : S ≤ k) {Δ : ℝ}
    (hΔ : Δ = (S : ℝ) ^ 2 - 1 - ∑ i ∈ s, (σ i : ℝ) ^ 2) :
    0 ≤ Δ ∧ Δ / (4 * k ^ 2) ≤ 1 / 4 ∧
      (∑ i ∈ s, bound b k (σ i)) ≤
        (1 - Δ / (4 * k ^ 2)) * (bound b k S - 1 / (16 * b * k ^ 2)) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set A : ℝ := ∑ i ∈ s, (σ i : ℝ) with hA
  set B : ℝ := ∑ i ∈ s, (σ i : ℝ) ^ 2 with hB
  have hSr : (S : ℝ) = 1 + A := by rw [hS, hA]; push_cast; ring
  have A0 : 0 ≤ A := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have B0 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have BA : B ≤ A ^ 2 := by
    rw [hA, hB, sq, sum_mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sq]
    exact single_le_sum (f := fun j => (σ i : ℝ) * σ j)
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hi
  have Sk : (S : ℝ) ≤ k := by exact_mod_cast hSk
  have Δ0 : 0 ≤ Δ := by rw [hΔ, hSr]; nlinarith
  have Δk : Δ ≤ (k : ℝ) ^ 2 := by
    rw [hΔ]
    nlinarith [Nat.cast_nonneg (α := ℝ) S]
  have z4 : Δ / (4 * k ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨Δ0, z4, ?_⟩
  set X : ℝ := ∑ i ∈ s, bound b k (σ i) with hX
  have X0 : 0 ≤ X := sum_nonneg fun _ _ => bound_nonneg _ _ _
  have Xeq : X = (A + B / k) / (16 * b * k ^ 2) := by
    rw [hX, hA, hB, add_div, sum_div, sum_div, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold bound
    field_simp
  have slack : bound b k S - 1 / (16 * b * k ^ 2) - X = (1 + Δ) / (k * (16 * b * k ^ 2)) := by
    rw [Xeq, hΔ]
    unfold bound
    rw [hSr]
    field_simp
    ring
  have Xk : X ≤ 2 * k / (16 * b * k ^ 2) := by
    rw [Xeq]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : B / k ≤ A := by
      rw [div_le_iff₀ hk']
      refine BA.trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith) A0
    linarith
  set z := Δ / (4 * (k : ℝ) ^ 2) with hz
  have z0 : 0 ≤ z := div_nonneg Δ0 (by positivity)
  set Q := bound b k S - 1 / (16 * b * k ^ 2) with hQ
  have Qeq : Q = X + (1 + Δ) / (k * (16 * b * k ^ 2)) := by linarith
  have h1 : z * Q ≤ (1 + Δ) / (k * (16 * b * k ^ 2)) := by
    have h2 : z * X ≤ (3 / 4) * ((1 + Δ) / (k * (16 * b * k ^ 2))) := by
      refine (mul_le_mul_of_nonneg_left Xk z0).trans ?_
      have e : z * (2 * k / (16 * b * k ^ 2)) = (1 / 2) * (Δ / (k * (16 * b * k ^ 2))) := by
        rw [hz]
        field_simp
        ring
      rw [e]
      have : Δ / (k * (16 * b * k ^ 2)) ≤ (1 + Δ) / (k * (16 * b * k ^ 2)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have : 0 ≤ Δ / (k * (16 * b * k ^ 2)) := div_nonneg Δ0 (by positivity)
      linarith
    have h3 : z * ((1 + Δ) / (k * (16 * b * k ^ 2))) ≤
        (1 / 4) * ((1 + Δ) / (k * (16 * b * k ^ 2))) :=
      mul_le_mul_of_nonneg_right z4 (div_nonneg (by linarith) (by positivity))
    rw [Qeq, mul_add]
    linarith
  nlinarith

/-! ## Gluing child copies along an edge -/

/-- From independent child copies, a copy of the whole branch with first edge `E`. -/
lemma glue (hk : 2 ≤ k) (hb : 1 ≤ b)
    (col : V → Option (Fin N)) (a : Fin t) (E : Finset V) (hE : E ∈ Ed) (hlab : lab E = a)
    (c0 : Fin N) (hP : ∀ v ∈ E, ∀ d, col v = some d → d = c0)
    (hS : (E.filter fun v => col v = none).card = b) (g : Fin k) (φ : W → V)
    (hφ : Set.InjOn φ (T.e g)) (hφE : (T.e g).image φ = E)
    (hφS : ∀ w ∈ T.shared g, col (φ w) = none) (x : V)
    (hx : ∀ w ∈ T.e g, T.home w < g → φ w = x) (y : Fin k → V)
    (hy : ∀ c ∈ T.children g, ∀ w ∈ T.e c, T.home w < c → φ w = y c)
    (μ : Fin k → Sample W V k N → ℝ)
    (hμ : ∀ c ∈ T.children g, Child T Ed lab col b a (y c) c (μ c))
    (hlight : ∀ c ∈ T.children g,
      ex (μ c) (fun ω => load T col c ω c0) ≤ (T.size c : ℝ) / (8 * k ^ 2)) :
    ∃ ν : Sample W V k N → ℝ, (∀ ω, 0 ≤ ν ω) ∧ (∑ ω, ν ω = 1) ∧
      (∀ ω, ν ω ≠ 0 → IsCopy T Ed lab a x g ω.1 ∧
        (x ∈ E → col x = none → (∀ h ∈ T.desc g, (ω.2.2 h).card ≤ b - 1) ∧
          ((∀ u ∈ T.e g, φ u = x → T.home u < g) → ∀ w, T.home w ∈ T.desc g →
            ∃ h ∈ T.desc g, ω.1 w ∈ ω.2.2 h ∨ col (ω.1 w) = some (ω.2.1 h)))) ∧
      (∀ c, ex ν (fun ω => nc T g ω c) ≤
        (if c0 = c then 1 else 0) + (bound b k (T.size g) - 1 / (16 * b * k ^ 2))) ∧
      (∀ v, ex ν (fun ω => nx T g ω v) ≤
        (if v ∈ (E.filter fun v => col v = none).erase x then 1 else 0) +
          (bound b k (T.size g) - 1 / (16 * b * k ^ 2))) := by
  classical
  set S := E.filter fun v => col v = none with hSdef
  set C := T.children g with hC
  have hk1 : 1 ≤ k := by lia
  have hx0 : ∃ v, v ∈ S := card_pos.mp (by lia)
  -- the independent choice of the child copies
  set μ' : Fin k → Sample W V k N → ℝ := fun c =>
    if c ∈ C then μ c else fun ω => if ω = (φ, fun _ => c0, fun _ => ∅) then 1 else 0 with hμ'
  have μ'C : ∀ c ∈ C, μ' c = μ c := fun c hc => ite_eq_left hc
  have μ'0 : ∀ c ω, 0 ≤ μ' c ω := by
    intro c ω
    simp only [hμ']
    split_ifs with h
    · exact (hμ c h).nonneg ω
    · dsimp only; split_ifs <;> norm_num
  have μ'1 : ∀ c, ∑ ω, μ' c ω = 1 := by
    intro c
    simp only [hμ']
    split_ifs with h
    · exact (hμ c h).total
    · simp
  set P : (Fin k → Sample W V k N) → ℝ := fun ω => ∏ c, μ' c (ω c) with hPdef
  have P0 : ∀ ω, 0 ≤ P ω := fun ω => prod_nonneg fun c _ => μ'0 _ _
  have P1 : ∑ ω, P ω = 1 := by
    rw [hPdef, ← Fintype.prod_sum]
    exact prod_eq_one fun c _ => μ'1 c
  have supp : ∀ ω, P ω ≠ 0 → ∀ c ∈ C, Supp T Ed lab col b a (y c) c (ω c) := by
    intro ω h c hc
    have := prod_ne_zero_iff.mp h c (mem_univ _)
    rw [μ'C c hc] at this
    exact (hμ c hc).supp _ this
  set Good : (Fin k → Sample W V k N) → Prop := fun ω =>
    (∀ c ∈ C, ∀ w, T.home w ∈ T.desc c → (ω c).1 w ∉ E) ∧
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ w w', T.home w ∈ T.desc c → T.home w' ∈ T.desc c' →
        (ω c).1 w ≠ (ω c').1 w' with hGood
  -- the sizes
  have hsize : T.size g = 1 + ∑ c ∈ C, T.size c := T.size_eq g
  set Δ : ℝ := (T.size g : ℝ) ^ 2 - 1 - ∑ c ∈ C, (T.size c : ℝ) ^ 2 with hΔ
  obtain ⟨Δ0, z4, hsum⟩ := arithmetic C T.size hb hk1 hsize (T.size_le g) hΔ
  -- an intersection with `E`
  set hit : Fin k → Sample W V k N → ℝ := fun c ω =>
    load T col c ω c0 + ∑ u ∈ S, nx T c ω u with hhit
  set share : Fin k → Fin k → Sample W V k N → Sample W V k N → ℝ := fun c c' ω ω' =>
    (∑ h ∈ T.desc c, (nc T c' ω' (ω.2.1 h) +
        ∑ v ∈ ω.2.2 h, (nx T c' ω' v + nv T col c' ω' v))) +
      ∑ h ∈ T.desc c', ∑ v ∈ ω'.2.2 h, nv T col c ω v with hshare
  have nc0 : ∀ g' ω d, 0 ≤ nc (W := W) (V := V) (N := N) T g' ω d := fun _ _ _ =>
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have nx0 : ∀ g' (ω : Sample W V k N) v, 0 ≤ nx T g' ω v := fun _ _ _ =>
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have nv0 : ∀ g' (ω : Sample W V k N) v, 0 ≤ nv T col g' ω v := fun _ _ _ =>
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have load0 : ∀ g' (ω : Sample W V k N) d, 0 ≤ load T col g' ω d := fun _ _ _ =>
    add_nonneg (nc0 _ _ _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have one_nx : ∀ g' (ω : Sample W V k N) v h, h ∈ T.desc g' → v ∈ ω.2.2 h →
      1 ≤ nx T g' ω v := by
    intro g' ω v h hh hv
    refine le_trans (by rw [ite_eq_left hv]) (single_le_sum
      (f := fun h => if v ∈ ω.2.2 h then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hh)
  have one_nc : ∀ g' (ω : Sample W V k N) d h, h ∈ T.desc g' → ω.2.1 h = d →
      1 ≤ nc T g' ω d := by
    intro g' ω d h hh hv
    refine le_trans (by rw [ite_eq_left hv]) (single_le_sum
      (f := fun h => if ω.2.1 h = d then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hh)
  have one_nv : ∀ g' (ω : Sample W V k N) v h, h ∈ T.desc g' → col v = some (ω.2.1 h) →
      1 ≤ nv T col g' ω v := by
    intro g' ω v h hh hv
    refine le_trans (by rw [ite_eq_left hv]) (single_le_sum
      (f := fun h => if col v = some (ω.2.1 h) then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) hh)
  have hit0 : ∀ c ω, 0 ≤ hit c ω := fun _ _ =>
    add_nonneg (load0 _ _ _) (sum_nonneg fun _ _ => nx0 _ _ _)
  have share0 : ∀ c c' ω ω', 0 ≤ share c c' ω ω' := fun _ _ _ _ =>
    add_nonneg (sum_nonneg fun _ _ => add_nonneg (nc0 _ _ _)
      (sum_nonneg fun _ _ => add_nonneg (nx0 _ _ _) (nv0 _ _ _)))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => nv0 _ _ _)
  have fail : ∀ ω, P ω ≠ 0 → (if Good ω then (0 : ℝ) else 1) ≤
      (∑ c ∈ C, hit c (ω c)) +
        (1 / 2) * ∑ c ∈ C, ∑ c' ∈ C.erase c, share c c' (ω c) (ω c') := by
    intro ω hω
    have A0 : 0 ≤ ∑ c ∈ C, hit c (ω c) := sum_nonneg fun _ _ => hit0 _ _
    have B0 : 0 ≤ ∑ c ∈ C, ∑ c' ∈ C.erase c, share c c' (ω c) (ω c') :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => share0 _ _ _ _
    split_ifs with hG
    · linarith
    simp only [hGood, not_and_or] at hG
    rcases hG with hG | hG
    · push Not at hG
      obtain ⟨c, hc, w, hw, hwE⟩ := hG
      obtain ⟨-, -, cover⟩ := supp ω hω c hc
      obtain ⟨h, hh, hv⟩ := cover w hw
      set v := (ω c).1 w with hv'
      have : 1 ≤ hit c (ω c) := by
        rcases hcv : col v with - | d
        · rcases hv with hv | hv
          · have vS : v ∈ S := mem_filter.mpr ⟨hwE, hcv⟩
            refine le_add_of_nonneg_of_le (load0 _ _ _) ?_
            exact (one_nx c (ω c) v h hh hv).trans
              (single_le_sum (f := fun u => nx T c (ω c) u) (fun _ _ => nx0 _ _ _) vS)
          · rw [hcv] at hv
            exact absurd hv (by simp)
        · have hd := hP v hwE d hcv
          subst hd
          refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => nx0 _ _ _)
          rcases hv with hv | hv
          · refine le_add_of_nonneg_of_le (nc0 _ _ _) (le_trans ?_ (single_le_sum
              (f := fun h => ((((ω c).2.2 h).filter fun u => col u = some d).card : ℝ))
              (fun _ _ => Nat.cast_nonneg _) hh))
            exact_mod_cast card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hcv⟩⟩
          · rw [hcv, Option.some.injEq] at hv
            exact le_add_of_le_of_nonneg (one_nc c (ω c) d h hh hv.symm)
              (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      have := this.trans (single_le_sum (f := fun c => hit c (ω c)) (fun _ _ => hit0 _ _) hc)
      linarith
    · push Not at hG
      obtain ⟨c, hc, c', hc', hne, w, w', hw, hw', heq⟩ := hG
      have key : ∀ (c c' : Fin k), c ∈ C → c' ∈ C → ∀ w w', T.home w ∈ T.desc c →
          T.home w' ∈ T.desc c' → (ω c).1 w = (ω c').1 w' → 1 ≤ share c c' (ω c) (ω c') := by
        intro c c' hc hc' w w' hw hw' heq
        obtain ⟨-, -, cover⟩ := supp ω hω c hc
        obtain ⟨-, -, cover'⟩ := supp ω hω c' hc'
        obtain ⟨h, hh, hv⟩ := cover w hw
        obtain ⟨h', hh', hv'⟩ := cover' w' hw'
        rw [← heq] at hv'
        set v := (ω c).1 w
        have first : 1 ≤ nc T c' (ω c') ((ω c).2.1 h) +
              ∑ u ∈ (ω c).2.2 h, (nx T c' (ω c') u + nv T col c' (ω c') u) →
            1 ≤ share c c' (ω c) (ω c') := by
          intro H
          refine le_add_of_le_of_nonneg (H.trans (single_le_sum
            (f := fun h => nc T c' (ω c') ((ω c).2.1 h) +
              ∑ u ∈ (ω c).2.2 h, (nx T c' (ω c') u + nv T col c' (ω c') u))
            (fun _ _ => add_nonneg (nc0 _ _ _)
              (sum_nonneg fun _ _ => add_nonneg (nx0 _ _ _) (nv0 _ _ _))) hh))
            (sum_nonneg fun _ _ => sum_nonneg fun _ _ => nv0 _ _ _)
        have exc : v ∈ (ω c).2.2 h → 1 ≤ nx T c' (ω c') v + nv T col c' (ω c') v →
            1 ≤ share c c' (ω c) (ω c') := by
          intro hm H
          refine first (le_add_of_nonneg_of_le (nc0 _ _ _) (H.trans (single_le_sum
            (f := fun u => nx T c' (ω c') u + nv T col c' (ω c') u)
            (fun _ _ => add_nonneg (nx0 _ _ _) (nv0 _ _ _)) hm)))
        rcases hv with hv | hv <;> rcases hv' with hv' | hv'
        · exact exc hv (le_add_of_le_of_nonneg (one_nx _ _ _ _ hh' hv') (nv0 _ _ _))
        · exact exc hv (le_add_of_nonneg_of_le (nx0 _ _ _) (one_nv _ _ _ _ hh' hv'))
        · refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => add_nonneg (nc0 _ _ _)
            (sum_nonneg fun _ _ => add_nonneg (nx0 _ _ _) (nv0 _ _ _))) ?_
          refine (one_nv _ _ _ _ hh hv).trans ((single_le_sum
            (f := fun u => nv T col c (ω c) u) (fun _ _ => nv0 _ _ _) hv').trans ?_)
          exact single_le_sum (f := fun h => ∑ u ∈ (ω c').2.2 h, nv T col c (ω c) u)
            (fun _ _ => sum_nonneg fun _ _ => nv0 _ _ _) hh'
        · rw [hv, Option.some.injEq] at hv'
          exact first (le_add_of_le_of_nonneg (one_nc _ _ _ _ hh' hv'.symm)
            (sum_nonneg fun _ _ => add_nonneg (nx0 _ _ _) (nv0 _ _ _)))
      have pair : ∀ (c c' : Fin k), c ∈ C → c' ∈ C → c ≠ c' → 1 ≤ share c c' (ω c) (ω c') →
          1 ≤ ∑ d ∈ C.erase c, share c d (ω c) (ω d) := fun c c' _ hc' hne H =>
        H.trans (single_le_sum (f := fun d => share c d (ω c) (ω d)) (fun _ _ => share0 _ _ _ _)
          (mem_erase.mpr ⟨hne.symm, hc'⟩))
      have h1 := pair c c' hc hc' hne (key c c' hc hc' w w' hw hw' heq)
      have h2 := pair c' c hc' hc hne.symm (key c' c hc' hc w' w hw' hw heq.symm)
      have : (2 : ℝ) ≤ ∑ c ∈ C, ∑ c' ∈ C.erase c, share c c' (ω c) (ω c') := by
        have hsub : ({c, c'} : Finset (Fin k)) ⊆ C := by
          intro d hd
          rcases mem_insert.mp hd with rfl | hd
          exacts [hc, mem_singleton.mp hd ▸ hc']
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ => sum_nonneg fun _ _ => share0 _ _ _ _)
        rw [sum_pair hne]
        linarith
      linarith
  -- expected values of the child quantities
  have E1 : ∀ c ∈ C, ∀ F : Sample W V k N → ℝ, ex P (fun ω => F (ω c)) = ex (μ c) F := by
    intro c hc F
    rw [hPdef, ex_pi_one μ'1 c F, μ'C c hc]
  have E2 : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ F : Sample W V k N → Sample W V k N → ℝ,
      ex P (fun ω => F (ω c) (ω c')) = ex (μ c) (fun a => ex (μ c') (F a)) := by
    intro c hc c' hc' hne F
    rw [hPdef, ex_pi_two μ'1 hne F, μ'C c hc, μ'C c' hc']
  have pb : ∀ c, bound b k (T.size c) ≤ (T.size c : ℝ) / (8 * b * k ^ 2) := fun c =>
    bound_le hb hk1 (T.size_le c)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
  have Ehit : ∀ c ∈ C, ex (μ c) (hit c) ≤ (T.size c : ℝ) / (4 * k ^ 2) := by
    intro c hc
    have H := hμ c hc
    rw [hhit, ex_add, ex_sum]
    have h2 : ∑ u ∈ S, ex (μ c) (fun ω => nx T c ω u) ≤ (b : ℝ) * bound b k (T.size c) := by
      refine (sum_le_sum fun u _ => H.verts u).trans_eq ?_
      rw [sum_const, hS, nsmul_eq_mul]
    have h3 : (b : ℝ) * bound b k (T.size c) ≤ (T.size c : ℝ) / (8 * k ^ 2) := by
      refine (mul_le_mul_of_nonneg_left (pb c) hb'.le).trans_eq ?_
      field_simp
    have h4 : (T.size c : ℝ) / (4 * k ^ 2) =
        T.size c / (8 * k ^ 2) + T.size c / (8 * k ^ 2) := by
      field_simp
      ring
    rw [h4]
    exact add_le_add (hlight c hc) (h2.trans h3)
  have Eshare : ∀ c ∈ C, ∀ c' ∈ C, ex (μ c) (fun ω => ex (μ c') (share c c' ω)) ≤
      (T.size c : ℝ) * T.size c' / (2 * k ^ 2) := by
    intro c hc c' hc'
    have H := hμ c hc
    have H' := hμ c' hc'
    set p := bound b k (T.size c) with hp
    set p' := bound b k (T.size c') with hp'
    have p0 : 0 ≤ p := bound_nonneg _ _ _
    have p'0 : 0 ≤ p' := bound_nonneg _ _ _
    have Env : ∀ (g' : Fin k) (ν : Sample W V k N → ℝ) (q : ℝ), 0 ≤ q →
        (∀ d, ex ν (fun ω => nc T g' ω d) ≤ q) → (∑ ω, ν ω = 1) →
        ∀ v, ex ν (fun ω => nv T col g' ω v) ≤ q := by
      intro g' ν q q0 hq h1 v
      rcases hv : col v with - | d
      · have : (fun ω : Sample W V k N => nv T col g' ω v) = fun _ => 0 := by
          funext ω
          exact sum_eq_zero fun h _ => by simp [hv]
        rw [this, ex_const h1]
        exact q0
      · have : (fun ω : Sample W V k N => nv T col g' ω v) = fun ω => nc T g' ω d := by
          funext ω
          exact sum_congr rfl fun h _ => by simp [hv, eq_comm]
        rw [this]
        exact hq d
    have split : ∀ ω, ex (μ c') (share c c' ω) =
        (∑ h ∈ T.desc c, (ex (μ c') (fun ω' => nc T c' ω' (ω.2.1 h)) +
          ∑ v ∈ ω.2.2 h, (ex (μ c') (fun ω' => nx T c' ω' v) +
            ex (μ c') (fun ω' => nv T col c' ω' v)))) +
        ex (μ c') (fun ω' => ∑ h ∈ T.desc c', ∑ v ∈ ω'.2.2 h, nv T col c ω v) := by
      intro ω
      rw [hshare]
      dsimp only
      rw [ex_add, ex_sum]
      congr 1
      refine sum_congr rfl fun h _ => ?_
      rw [ex_add, ex_sum]
      congr 1
      exact sum_congr rfl fun v _ => ex_add _ _ _
    have card_le : ∀ (g' : Fin k) (y' : V) (ν : Sample W V k N → ℝ),
        Child T Ed lab col b a y' g' ν → ∀ ω, ν ω ≠ 0 → ∀ h ∈ T.desc g',
          ((ω.2.2 h).card : ℝ) ≤ b - 1 := by
      intro g' y' ν Hν ω hω h hh
      have := (Hν.supp ω hω).2.1 h hh
      have : (ω.2.2 h).card + 1 ≤ b := by lia
      have : ((ω.2.2 h).card : ℝ) + 1 ≤ b := by exact_mod_cast this
      linarith
    have bm : (0 : ℝ) ≤ b - 1 := by
      have : (1 : ℝ) ≤ b := by exact_mod_cast hb
      linarith
    -- tokens of the first copy against the second
    have part1 : ex (μ c) (fun ω => ∑ h ∈ T.desc c,
        (ex (μ c') (fun ω' => nc T c' ω' (ω.2.1 h)) +
          ∑ v ∈ ω.2.2 h, (ex (μ c') (fun ω' => nx T c' ω' v) +
            ex (μ c') (fun ω' => nv T col c' ω' v)))) ≤
        (T.size c : ℝ) * (p' + (b - 1) * (2 * p')) := by
      refine (ex_le_ex H.nonneg fun ω hω => ?_).trans_eq (ex_const H.total _)
      refine (sum_le_sum fun h hh => add_le_add (H'.colors _) ?_).trans_eq
        (by rw [sum_const, nsmul_eq_mul]; rfl)
      refine (sum_le_sum fun v _ => add_le_add (H'.verts v)
        (Env c' (μ c') p' p'0 H'.colors H'.total v)).trans ?_
      rw [sum_const, nsmul_eq_mul, ← two_mul]
      exact mul_le_mul_of_nonneg_right (card_le c _ _ H ω hω h hh) (by positivity)
    -- vertex tokens of the second copy against the colors of the first
    have part2 : ex (μ c) (fun ω => ex (μ c')
        (fun ω' => ∑ h ∈ T.desc c', ∑ v ∈ ω'.2.2 h, nv T col c ω v)) ≤
        (T.size c' : ℝ) * ((b - 1) * p) := by
      have swap : ex (μ c) (fun ω => ex (μ c')
          (fun ω' => ∑ h ∈ T.desc c', ∑ v ∈ ω'.2.2 h, nv T col c ω v)) =
          ex (μ c') (fun ω' => ∑ h ∈ T.desc c', ∑ v ∈ ω'.2.2 h,
            ex (μ c) (fun ω => nv T col c ω v)) := by
        have h1 : ex (μ c) (fun ω => ex (μ c')
            (fun ω' => ∑ h ∈ T.desc c', ∑ v ∈ ω'.2.2 h, nv T col c ω v)) =
            ex (μ c') (fun ω' => ex (μ c)
              (fun ω => ∑ h ∈ T.desc c', ∑ v ∈ ω'.2.2 h, nv T col c ω v)) := by
          unfold ex
          simp only [mul_sum (s := univ)]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        rw [h1]
        refine congrArg _ (funext fun ω' => ?_)
        rw [ex_sum]
        exact sum_congr rfl fun h _ => ex_sum _ _ _
      rw [swap]
      refine (ex_le_ex H'.nonneg fun ω' hω' => ?_).trans_eq (ex_const H'.total _)
      refine (sum_le_sum (g := fun _ => ((b : ℝ) - 1) * p) fun h hh => ?_).trans_eq
        (by rw [sum_const, nsmul_eq_mul]; rfl)
      refine (sum_le_sum fun v _ => Env c (μ c) p p0 H.colors H.total v).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_le c' _ _ H' ω' hω' h hh) p0
    rw [show (fun ω => ex (μ c') (share c c' ω)) = _ from funext split, ex_add]
    refine (add_le_add part1 part2).trans ?_
    have e1 : p' ≤ (T.size c' : ℝ) / (8 * b * k ^ 2) := pb c'
    have e2 : p ≤ (T.size c : ℝ) / (8 * b * k ^ 2) := pb c
    have s0 : (0 : ℝ) ≤ T.size c := Nat.cast_nonneg _
    have s'0 : (0 : ℝ) ≤ T.size c' := Nat.cast_nonneg _
    have f1 : p' + (b - 1) * (2 * p') ≤ 2 * b * p' := by nlinarith
    have f2 : (b - 1) * p ≤ 2 * b * p := by nlinarith
    refine (add_le_add (mul_le_mul_of_nonneg_left f1 s0)
      (mul_le_mul_of_nonneg_left f2 s'0)).trans ?_
    have g1 : 2 * (b : ℝ) * p' ≤ (T.size c' : ℝ) / (4 * k ^ 2) := by
      refine (mul_le_mul_of_nonneg_left e1 (by positivity)).trans_eq ?_
      field_simp
      ring
    have g2 : 2 * (b : ℝ) * p ≤ (T.size c : ℝ) / (4 * k ^ 2) := by
      refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans_eq ?_
      field_simp
      ring
    refine (add_le_add (mul_le_mul_of_nonneg_left g1 s0)
      (mul_le_mul_of_nonneg_left g2 s'0)).trans_eq ?_
    field_simp
    ring
  -- the failure probability
  set z := Δ / (4 * (k : ℝ) ^ 2) with hz
  have Pfail : ex P (fun ω => if Good ω then (0 : ℝ) else 1) ≤ z := by
    refine (ex_le_ex P0 fail).trans ?_
    have h1 : ex P (fun ω => (∑ c ∈ C, hit c (ω c)) +
        (1 / 2) * ∑ c ∈ C, ∑ c' ∈ C.erase c, share c c' (ω c) (ω c')) =
        (∑ c ∈ C, ex P (fun ω => hit c (ω c))) +
          (1 / 2) * ∑ c ∈ C, ∑ c' ∈ C.erase c, ex P (fun ω => share c c' (ω c) (ω c')) := by
      rw [ex_add, ex_sum]
      congr 1
      have h2 : ∀ F : (Fin k → Sample W V k N) → ℝ,
          ex P (fun ω => 1 / 2 * F ω) = 1 / 2 * ex P F := by
        intro F
        unfold ex
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [h2, ex_sum]
      exact congrArg _ (sum_congr rfl fun c _ => ex_sum _ _ _)
    rw [h1]
    have h3 : ∑ c ∈ C, ex P (fun ω => hit c (ω c)) ≤ ∑ c ∈ C, (T.size c : ℝ) / (4 * k ^ 2) :=
      sum_le_sum fun c hc => (E1 c hc (hit c)).trans_le (Ehit c hc)
    have h4 : ∑ c ∈ C, ∑ c' ∈ C.erase c, ex P (fun ω => share c c' (ω c) (ω c')) ≤
        ∑ c ∈ C, ∑ c' ∈ C.erase c, (T.size c : ℝ) * T.size c' / (2 * k ^ 2) :=
      sum_le_sum fun c hc => sum_le_sum fun c' hc' => by
        obtain ⟨hne, hc'⟩ := mem_erase.mp hc'
        exact (E2 c hc c' hc' hne.symm (share c c')).trans_le (Eshare c hc c' hc')
    refine (add_le_add h3 (mul_le_mul_of_nonneg_left h4 (by norm_num))).trans ?_
    set A : ℝ := ∑ c ∈ C, (T.size c : ℝ) with hA
    set B : ℝ := ∑ c ∈ C, (T.size c : ℝ) ^ 2 with hB
    have h5 : ∑ c ∈ C, ∑ c' ∈ C.erase c, (T.size c : ℝ) * T.size c' / (2 * k ^ 2) =
        (A ^ 2 - B) / (2 * k ^ 2) := by
      have h6 : ∀ c ∈ C, ∑ c' ∈ C.erase c, (T.size c : ℝ) * T.size c' / (2 * k ^ 2) =
          ((T.size c : ℝ) * A - (T.size c : ℝ) ^ 2) / (2 * k ^ 2) := by
        intro c hc
        rw [← sum_div, ← mul_sum, sum_erase_eq_sub hc, ← hA]
        ring
      rw [sum_congr rfl h6, ← sum_div, sum_sub_distrib, ← sum_mul, ← hA, ← hB]
      ring
    rw [h5, ← sum_div, ← hA]
    have A0 : 0 ≤ A := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have Δe : Δ = 2 * A + A ^ 2 - B := by
      rw [hΔ, hsize, hA, hB]
      push_cast
      ring
    have h7 : z = A / (4 * k ^ 2) + (1 / 2) * ((A ^ 2 - B) / (2 * k ^ 2)) + A / (4 * k ^ 2) := by
      rw [hz, Δe]
      field_simp
      ring
    rw [h7]
    exact le_add_of_nonneg_right (div_nonneg A0 (by positivity))
  set Z := ex P (fun ω => if Good ω then (1 : ℝ) else 0) with hZ
  have Zge : 1 - z ≤ Z := by
    have : Z + ex P (fun ω => if Good ω then (0 : ℝ) else 1) = 1 := by
      rw [hZ, ← ex_add]
      refine (congrArg _ (funext fun ω => ?_)).trans (ex_const P1 1)
      by_cases h : Good ω <;> simp [h]
    linarith
  have Zpos : 0 < Z := by linarith
  -- the glued sample
  set F : (Fin k → Sample W V k N) → W → V := fun ω w =>
    if w ∈ T.e g then φ w else
      if h : ∃ c ∈ C, T.home w ∈ T.desc c then (ω h.choose).1 w else x with hF
  set colT : (Fin k → Sample W V k N) → Fin k → Fin N := fun ω h =>
    if h' : ∃ c ∈ C, h ∈ T.desc c then (ω h'.choose).2.1 h else c0 with hcolT
  set excT : (Fin k → Sample W V k N) → Fin k → Finset V := fun ω h =>
    if h' : ∃ c ∈ C, h ∈ T.desc c then (ω h'.choose).2.2 h else S.erase x with hexcT
  set glued : (Fin k → Sample W V k N) → Sample W V k N := fun ω => (F ω, colT ω, excT ω)
    with hglued
  have uniq : ∀ c ∈ C, ∀ h ∈ T.desc c, ∀ h' : ∃ c ∈ C, h ∈ T.desc c, h'.choose = c := by
    intro c hc h hh h'
    by_contra hne
    exact disjoint_left.mp (T.disjoint_desc h'.choose_spec.1 hc hne) h'.choose_spec.2 hh
  have gdesc : ∀ c ∈ C, ∀ h ∈ T.desc c, g < h := fun c hc h hh =>
    (T.lt_of_child hc).trans_le (T.le_of_mem_desc hh)
  have Fe : ∀ ω, ∀ w ∈ T.e g, F ω w = φ w := fun ω w hw => ite_eq_left hw
  have Fc : ∀ ω, ∀ c ∈ C, ∀ w, T.home w ∈ T.desc c → F ω w = (ω c).1 w := by
    intro ω c hc w hw
    have hne : w ∉ T.e g := fun h => (gdesc c hc _ hw).not_ge (T.home_le h)
    have h' : ∃ c ∈ C, T.home w ∈ T.desc c := ⟨c, hc, hw⟩
    simp only [hF, ite_eq_right hne, dite_eq_left h']
    rw [uniq c hc _ hw h']
  have colc : ∀ ω, ∀ c ∈ C, ∀ h ∈ T.desc c, colT ω h = (ω c).2.1 h ∧
      excT ω h = (ω c).2.2 h := by
    intro ω c hc h hh
    have h' : ∃ c ∈ C, h ∈ T.desc c := ⟨c, hc, hh⟩
    simp only [hcolT, hexcT, dite_eq_left h']
    rw [uniq c hc _ hh h']
    exact ⟨rfl, rfl⟩
  have notc : ¬ ∃ c ∈ C, g ∈ T.desc c := fun ⟨c, hc, h⟩ => lt_irrefl g (gdesc c hc g h)
  have colg : ∀ ω, colT ω g = c0 ∧ excT ω g = S.erase x := by
    intro ω
    simp only [hcolT, hexcT, dite_eq_right notc]
    exact ⟨trivial, trivial⟩
  have split_desc : ∀ f : Fin k → ℝ, ∑ h ∈ T.desc g, f h = f g + ∑ c ∈ C, ∑ h ∈ T.desc c, f h := by
    intro f
    have h1 : T.desc g = insert g (C.biUnion T.desc) := by
      ext h
      rw [T.mem_desc]
      simp [hC]
    have h2 : g ∉ C.biUnion T.desc := by
      intro h
      obtain ⟨c, hc, h⟩ := mem_biUnion.mp h
      exact notc ⟨c, hc, h⟩
    rw [h1, sum_insert h2, sum_biUnion]
    exact fun c hc c' hc' hne => T.disjoint_desc hc hc' hne
  have gluenc : ∀ ω d, nc T g (glued ω) d =
      (if c0 = d then 1 else 0) + ∑ c ∈ C, nc T c (ω c) d := by
    intro ω d
    unfold nc
    rw [split_desc]
    congr 1
    · simp only [hglued, (colg ω).1]
    · exact sum_congr rfl fun c hc => sum_congr rfl fun h hh => by
        simp only [hglued, (colc ω c hc h hh).1]
  have gluenx : ∀ ω v, nx T g (glued ω) v =
      (if v ∈ S.erase x then 1 else 0) + ∑ c ∈ C, nx T c (ω c) v := by
    intro ω v
    unfold nx
    rw [split_desc]
    congr 1
    · simp only [hglued, (colg ω).2]
    · exact sum_congr rfl fun c hc => sum_congr rfl fun h hh => by
        simp only [hglued, (colc ω c hc h hh).2]
  -- the conditioned distribution
  set ν : Sample W V k N → ℝ := fun s =>
    (∑ ω ∈ univ.filter (fun ω => glued ω = s), if Good ω then P ω else 0) / Z with hν
  have exν : ∀ G : Sample W V k N → ℝ,
      ex ν G = ex P (fun ω => if Good ω then G (glued ω) else 0) / Z := by
    intro G
    unfold ex
    rw [sum_div, ← sum_fiberwise_of_maps_to (g := glued) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun s _ => ?_
    rw [hν]
    dsimp only
    rw [div_mul_eq_mul_div, sum_mul, sum_div]
    refine sum_congr rfl fun ω hω => ?_
    rw [(mem_filter.mp hω).2]
    split_ifs <;> ring
  have ν0 : ∀ s, 0 ≤ ν s := fun s =>
    div_nonneg (sum_nonneg fun ω _ => by split_ifs; exacts [P0 ω, le_rfl]) Zpos.le
  have ν1 : ∑ s, ν s = 1 := by
    have h1 : ex ν (fun _ => 1) = 1 := by
      rw [exν, ← hZ, div_self Zpos.ne']
    simpa [ex] using h1
  have νsupp : ∀ s, ν s ≠ 0 → ∃ ω, P ω ≠ 0 ∧ Good ω ∧ glued ω = s := by
    intro s hs
    have : (∑ ω ∈ univ.filter (fun ω => glued ω = s), if Good ω then P ω else 0) ≠ 0 := by
      intro h
      exact hs (by rw [hν]; dsimp only; rw [h, zero_div])
    obtain ⟨ω, hω, hne⟩ := exists_ne_zero_of_sum_ne_zero this
    by_cases hG : Good ω
    · rw [ite_eq_left hG] at hne
      exact ⟨ω, hne, hG, (mem_filter.mp hω).2⟩
    · exact absurd (ite_eq_right hG) hne
  have bounds : ∀ (G : Sample W V k N → ℝ) (ic : ℝ) (H : Fin k → Sample W V k N → ℝ),
      0 ≤ ic → (∀ c ω, 0 ≤ H c ω) → (∀ ω, G (glued ω) = ic + ∑ c ∈ C, H c (ω c)) →
      (∀ c ∈ C, ex (μ c) (H c) ≤ bound b k (T.size c)) →
      ex ν G ≤ ic + (bound b k (T.size g) - 1 / (16 * b * k ^ 2)) := by
    intro G ic H ic0 H0 hG hH
    set Q := bound b k (T.size g) - 1 / (16 * b * k ^ 2) with hQ
    rw [exν, div_le_iff₀ Zpos]
    have h1 : ex P (fun ω => if Good ω then G (glued ω) else 0) ≤
        ic * Z + ∑ c ∈ C, bound b k (T.size c) := by
      have h2 : ex P (fun ω => if Good ω then G (glued ω) else 0) ≤
          ex P (fun ω => ic * (if Good ω then 1 else 0) + ∑ c ∈ C, H c (ω c)) := by
        refine ex_le_ex P0 fun ω _ => ?_
        split_ifs with h
        · rw [hG, mul_one]
        · rw [mul_zero, zero_add]
          exact sum_nonneg fun _ _ => H0 _ _
      refine h2.trans ?_
      have h3 : ex P (fun ω => ic * (if Good ω then (1 : ℝ) else 0)) = ic * Z := by
        rw [hZ]
        unfold ex
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [ex_add, h3, ex_sum]
      exact add_le_add le_rfl (sum_le_sum fun c hc => (E1 c hc (H c)).trans_le (hH c hc))
    have h4 : ∑ c ∈ C, bound b k (T.size c) ≤ Q * Z := by
      have Q0 : 0 ≤ Q := by
        have X0 : 0 ≤ ∑ c ∈ C, bound b k (T.size c) := sum_nonneg fun _ _ => bound_nonneg _ _ _
        have : 0 ≤ (1 - z) * Q := X0.trans hsum
        exact nonneg_of_mul_nonneg_right this (by linarith)
      refine hsum.trans ?_
      rw [mul_comm Q]
      exact mul_le_mul_of_nonneg_right Zge Q0
    refine h1.trans ?_
    rw [add_mul]
    exact add_le_add le_rfl h4
  refine ⟨ν, ν0, ν1, fun s hs => ?_, fun d => ?_, fun v => ?_⟩
  swap
  · refine bounds _ _ (fun c ω => nc T c ω d) (by split_ifs <;> norm_num) (fun _ _ => nc0 _ _ _)
      (fun ω => gluenc ω d) fun c hc => (hμ c hc).colors d
  swap
  · refine bounds _ _ (fun c ω => nx T c ω v) (by split_ifs <;> norm_num) (fun _ _ => nx0 _ _ _)
      (fun ω => gluenx ω v) fun c hc => (hμ c hc).verts v
  obtain ⟨ω, hω, hG, rfl⟩ := νsupp s hs
  have childsupp := supp ω hω
  have Fmem : ∀ w ∈ T.e g, φ w ∈ E := fun w hw => hφE ▸ mem_image_of_mem _ hw
  have anchor_child : ∀ c ∈ C, ∀ w ∈ T.e c, T.home w < c → w ∈ T.e g ∧ F ω w = (ω c).1 w := by
    intro c hc w hw hlt
    have h1 : T.home w = g := T.child_anchor hc hw hlt
    have h2 : w ∈ T.e g := h1 ▸ T.mem_home w
    refine ⟨h2, ?_⟩
    rw [Fe ω w h2, hy c hc w hw hlt]
    exact ((childsupp c hc).1.2.2 w hw hlt).symm
  have cases_verts : ∀ w, T.home w ∈ T.desc g → w ∈ T.e g ∨ ∃ c ∈ C, T.home w ∈ T.desc c := by
    intro w hw
    rcases T.mem_desc.mp hw with h | h
    · exact Or.inl (h ▸ T.mem_home w)
    · exact Or.inr h
  have inj : Set.InjOn (F ω) {w | T.home w ∈ T.desc g ∨ (w ∈ T.e g ∧ T.home w < g)} := by
    have out : ∀ w, w ∈ T.e g → ∀ w', (∃ c ∈ C, T.home w' ∈ T.desc c) → F ω w ≠ F ω w' := by
      intro w hw w' ⟨c, hc, hw'⟩ h
      rw [Fe ω w hw, Fc ω c hc w' hw'] at h
      exact hG.1 c hc w' hw' (h ▸ Fmem w hw)
    have mem : ∀ w, T.home w ∈ T.desc g ∨ (w ∈ T.e g ∧ T.home w < g) →
        w ∈ T.e g ∨ ∃ c ∈ C, T.home w ∈ T.desc c := fun w h =>
      h.elim (cases_verts w) fun h => Or.inl h.1
    intro w hw w' hw' h
    rcases mem w hw with h1 | h1 <;> rcases mem w' hw' with h2 | h2
    · rw [Fe ω w h1, Fe ω w' h2] at h
      exact hφ h1 h2 h
    · exact absurd h (out w h1 w' h2)
    · exact absurd h.symm (out w' h2 w h1)
    obtain ⟨c, hc, h1⟩ := h1
    obtain ⟨c', hc', h2⟩ := h2
    rw [Fc ω c hc w h1, Fc ω c' hc' w' h2] at h
    rcases eq_or_ne c c' with rfl | hne
    · exact (childsupp c hc).1.1 (Or.inl h1) (Or.inl h2) h
    · exact absurd h (hG.2 c hc c' hc' hne w w' h1 h2)
  have edges : ∀ h ∈ T.desc g, (T.e h).image (F ω) ∈ Ed ∧ lab ((T.e h).image (F ω)) = a := by
    intro h hh
    rcases T.mem_desc.mp hh with rfl | ⟨c, hc, hh'⟩
    · rw [image_congr (g := φ) fun w hw => Fe ω w hw, hφE]
      exact ⟨hE, hlab⟩
    have : (T.e h).image (F ω) = (T.e h).image (ω c).1 := by
      refine image_congr fun w hw => ?_
      rcases T.home_of_mem_desc hh' hw with h1 | ⟨h1, h2⟩
      · exact Fc ω c hc w h1
      · exact (anchor_child c hc w h1 h2).2
    rw [this]
    exact (childsupp c hc).1.2.1 h hh'
  refine ⟨⟨inj, edges, fun w hw hlt => ?_⟩, fun hxE hxc => ⟨fun h hh => ?_, fun hxa w hw => ?_⟩⟩
  · change F ω w = x
    rw [Fe ω w hw]
    exact hx w hw hlt
  · change (excT ω h).card ≤ b - 1
    rcases T.mem_desc.mp hh with rfl | ⟨c, hc, hh'⟩
    · rw [(colg ω).2, card_erase_of_mem (mem_filter.mpr ⟨hxE, hxc⟩), hS]
    · rw [(colc ω c hc h hh').2]
      exact (childsupp c hc).2.1 h hh'
  change ∃ h ∈ T.desc g, F ω w ∈ excT ω h ∨ col (F ω w) = some (colT ω h)
  rcases T.mem_desc.mp hw with hg | ⟨c, hc, hw'⟩
  · have hwe : w ∈ T.e g := hg ▸ T.mem_home w
    refine ⟨g, T.self_mem_desc g, ?_⟩
    rw [Fe ω w hwe, (colg ω).1, (colg ω).2]
    rcases hcv : col (φ w) with - | d
    · refine Or.inl (mem_erase.mpr ⟨fun h => ?_, mem_filter.mpr ⟨Fmem w hwe, hcv⟩⟩)
      exact (hxa w hwe h).ne hg
    · exact Or.inr (by rw [hP _ (Fmem w hwe) d hcv])
  · obtain ⟨h, hh, hv⟩ := (childsupp c hc).2.2 w hw'
    refine ⟨h, T.mem_desc.mpr (Or.inr ⟨c, hc, hh⟩), ?_⟩
    rw [Fc ω c hc w hw', (colc ω c hc h hh).1, (colc ω c hc h hh).2]
    exact hv

/-! ## The coloring process -/

/-- A record: a prefix color, its exceptions and a distribution on copies. -/
structure Record (W V : Type*) (k N : ℕ) where
  color : Fin N
  exc : Finset V
  μ : Sample W V k N → ℝ

/-- The lists of records, by vertex, label and branch. -/
abbrev Lists (W V : Type*) (k t N : ℕ) := V → Fin t → Fin k → List (Record W V k N)

/-- The properties of a record which persist as the coloring proceeds. -/
def Valid (col : V → Option (Fin N)) (b : ℕ) (a : Fin t) (x : V) (g : Fin k)
    (R : Record W V k N) : Prop :=
  (∀ ω, 0 ≤ R.μ ω) ∧ (∑ ω, R.μ ω = 1) ∧ (∀ ω, R.μ ω ≠ 0 → Supp T Ed lab col b a x g ω) ∧
    (∀ c, ex R.μ (fun ω => nc T g ω c) ≤
      (if R.color = c then 1 else 0) + (bound b k (T.size g) - 1 / (16 * b * k ^ 2))) ∧
    (∀ v, ex R.μ (fun ω => nx T g ω v) ≤
      (if v ∈ R.exc then 1 else 0) + (bound b k (T.size g) - 1 / (16 * b * k ^ 2))) ∧
    R.exc.card ≤ b - 1

/-- The number of records of a full list. -/
def cap (b k : ℕ) : ℕ := 16 * b * k ^ 2

/-- The average distribution of a list. -/
noncomputable def avg (b : ℕ) (L : List (Record W V k N)) (ω : Sample W V k N) : ℝ :=
  (L.map fun R => R.μ ω).sum / cap b k

/-- The expected load of a color. -/
noncomputable def wt (col : V → Option (Fin N)) (b : ℕ) (g : Fin k) (L : List (Record W V k N))
    (c : Fin N) : ℝ :=
  ex (avg b L) (fun ω => load T col g ω c)

/-- The colors excluded at a vertex. -/
def Forb (z : Fin k) (b : ℕ) (col : V → Option (Fin N)) (L : Lists W V k t N) (x : V)
    (c : Fin N) : Prop :=
  ∃ a g, g ≠ z ∧ ((∃ R ∈ L x a g, R.color = c) ∨
    ((L x a g).length = cap b k ∧ (T.size g : ℝ) / (8 * k ^ 2) < wt T col b g (L x a g) c))

/-- The pairs which must receive different colors. -/
noncomputable def arcs (L : Lists W V k t N) : Finset (V × V) := by
  classical
  exact univ.filter fun p => ∃ a g, ∃ R ∈ L p.1 a g, p.2 ∈ R.exc

omit [Fintype W] [DecidableEq W] in
lemma mem_arcs {L : Lists W V k t N} {p : V × V} :
    p ∈ arcs L ↔ ∃ a g, ∃ R ∈ L p.1 a g, p.2 ∈ R.exc := by
  classical
  simp [arcs]

/-- An edge which can no longer become monochromatic. -/
def Safe (z : Fin k) (b : ℕ) (col : V → Option (Fin N)) (L : Lists W V k t N) (E : Finset V) :
    Prop :=
  (∃ u ∈ E, ∃ v ∈ E, ∃ c d, col u = some c ∧ col v = some d ∧ c ≠ d) ∨
  (∃ x ∈ E, col x = none ∧ ∃ u ∈ E, ∃ c, col u = some c ∧ Forb T z b col L x c) ∨
  (∃ x ∈ E, ∃ y ∈ E, (x, y) ∈ arcs L ∧ (col x = none ∨ col y = none) ∧ x ≠ y)

/-- The invariant of the lists. -/
def GoodLists (z : Fin k) (b : ℕ) (col : V → Option (Fin N)) (L : Lists W V k t N) : Prop :=
  ∀ x a g, (g = z → L x a g = []) ∧ (L x a g).length ≤ cap b k ∧
    (∀ R ∈ L x a g, Valid T Ed lab col b a x g R) ∧
    (L x a g).Pairwise fun R R' => R.color ≠ R'.color ∧ Disjoint R.exc R'.exc

omit [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] in
lemma sum_map_nonneg {L : List (Record W V k N)} {f : Record W V k N → ℝ}
    (h : ∀ R ∈ L, 0 ≤ f R) : 0 ≤ (L.map f).sum :=
  List.sum_nonneg fun a ha => by
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp ha
    exact h R hR

omit [DecidableEq V] in
lemma ex_avg (b : ℕ) (L : List (Record W V k N)) (F : Sample W V k N → ℝ) :
    ex (avg b L) F = (L.map fun R => ex R.μ F).sum / cap b k := by
  unfold ex avg
  have : ∀ L : List (Record W V k N), (∑ ω, (L.map fun R => R.μ ω).sum * F ω) =
      (L.map fun R => ∑ ω, R.μ ω * F ω).sum := by
    intro L
    induction L with
    | nil => simp
    | cons R L ih => simp [add_mul, sum_add_distrib, ih]
  rw [← this, sum_div]
  exact sum_congr rfl fun ω _ => by ring

omit [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] in
/-- At most one record of a list has a given mark. -/
lemma sum_indicator_le_one {L : List (Record W V k N)} {p : Record W V k N → Prop}
    [DecidablePred p] (h : L.Pairwise fun R R' => ¬ (p R ∧ p R')) :
    (L.map fun R => if p R then (1 : ℝ) else 0).sum ≤ 1 := by
  induction L with
  | nil => simp
  | cons R L ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.sum_cons]
    by_cases hR : p R
    · have : (L.map fun R => if p R then (1 : ℝ) else 0).sum = 0 := by
        refine List.sum_eq_zero fun a ha => ?_
        obtain ⟨R', hR', rfl⟩ := List.mem_map.mp ha
        exact ite_eq_right fun h' => h.1 R' hR' ⟨hR, h'⟩
      rw [ite_eq_left hR, this, add_zero]
    · rw [ite_eq_right hR, zero_add]
      exact ih h.2

/-- A full list whose loads are small is a usable child distribution. -/
lemma child_of_full {z g : Fin k} {col : V → Option (Fin N)} {L : Lists W V k t N} (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hL : GoodLists T Ed lab z b col L) (a : Fin t) (y : V)
    (hfull : (L y a g).length = cap b k) :
    Child T Ed lab col b a y g (avg b (L y a g)) := by
  obtain ⟨-, -, hv, hp⟩ := hL y a g
  set l := L y a g with hl
  have capR : (0 : ℝ) < cap b k := by
    have : 0 < cap b k := by unfold cap; positivity
    exact_mod_cast this
  have capE : (cap b k : ℝ) = 16 * b * k ^ 2 := by unfold cap; push_cast; rfl
  set q := bound b k (T.size g) - 1 / (16 * b * k ^ 2) with hq
  have mean : ∀ (F : Sample W V k N → ℝ) (p : Record W V k N → Prop) [DecidablePred p],
      (∀ R ∈ l, ex R.μ F ≤ (if p R then 1 else 0) + q) →
      (l.Pairwise fun R R' => ¬ (p R ∧ p R')) → ex (avg b l) F ≤ bound b k (T.size g) := by
    intro F p _ h1 h2
    have h3 : (l.map fun R => ex R.μ F).sum ≤
        (l.map fun R => (if p R then (1 : ℝ) else 0) + q).sum := List.sum_le_sum h1
    rw [List.sum_map_add, List.map_const', List.sum_replicate, hfull, nsmul_eq_mul] at h3
    have h4 := h3.trans (add_le_add (sum_indicator_le_one h2) le_rfl)
    rw [ex_avg, div_le_iff₀ capR]
    refine h4.trans_eq ?_
    rw [hq, capE]
    have : (b : ℝ) ≠ 0 := by
      have : (0 : ℝ) < b := by exact_mod_cast hb
      exact this.ne'
    have : (k : ℝ) ≠ 0 := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      exact this.ne'
    field_simp
    ring
  refine
    { nonneg := fun ω => div_nonneg (sum_map_nonneg fun R hR => (hv R hR).1 ω) capR.le
      total := ?_
      supp := fun ω hω => ?_
      colors := fun c => mean _ (fun R => R.color = c) (fun R hR => (hv R hR).2.2.2.1 c)
        (hp.imp fun h h' => h.1 (h'.1.trans h'.2.symm))
      verts := fun v => mean _ (fun R => v ∈ R.exc) (fun R hR => (hv R hR).2.2.2.2.1 v)
        (hp.imp fun {R R'} h (h' : v ∈ R.exc ∧ v ∈ R'.exc) => disjoint_left.mp h.2 h'.1 h'.2) }
  · have h1 : ex (avg b l) (fun _ => 1) = 1 := by
      rw [ex_avg]
      have : (l.map fun R => ex R.μ fun _ => (1 : ℝ)) = l.map fun _ => (1 : ℝ) :=
        List.map_congr_left fun R hR => ex_const (hv R hR).2.1 1
      rw [this, List.map_const', List.sum_replicate, hfull, nsmul_eq_mul, mul_one,
        div_self capR.ne']
    simpa [ex] using h1
  · have : (l.map fun R => R.μ ω).sum ≠ 0 := by
      intro h
      exact hω (by unfold avg; rw [h, zero_div])
    have : ∃ R ∈ l, R.μ ω ≠ 0 := by
      by_contra hc
      push Not at hc
      refine this (List.sum_eq_zero fun a ha => ?_)
      obtain ⟨R, hR, rfl⟩ := List.mem_map.mp ha
      exact hc R hR
    obtain ⟨R, hR, h⟩ := this
    exact (hv R hR).2.2.1 ω h

omit [Fintype W] [Fintype V] in
/-- Edge vertices shared with other edges can be sent to prescribed places. -/
lemma exists_placement (hr : (T.e g).card = E.card) (S : Finset V) (hSE : S ⊆ E)
    (hsh : (T.shared g).card ≤ S.card) (x : V) (α : Option W)
    (hα : ∀ a ∈ α, a ∈ T.shared g ∧ x ∈ S) :
    ∃ φ : W → V, Set.InjOn φ (T.e g) ∧ (T.e g).image φ = E ∧
      (∀ w ∈ T.shared g, φ w ∈ S) ∧ ∀ a ∈ α, φ a = x := by
  classical
  have shsub : T.shared g ⊆ T.e g := filter_subset _ _
  obtain ⟨f⟩ : Nonempty (↥(T.shared g) ↪ ↥S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsh)
  -- send the anchor to `x`
  obtain ⟨f', hf'⟩ : ∃ f' : ↥(T.shared g) ↪ ↥S, ∀ a (ha : a ∈ α), (f' ⟨a, (hα a ha).1⟩).1 = x := by
    rcases α with - | a
    · exact ⟨f, fun a ha => by simp at ha⟩
    have h := hα a rfl
    refine ⟨f.trans (Equiv.swap (f ⟨a, h.1⟩) ⟨x, h.2⟩).toEmbedding, fun a' ha' => ?_⟩
    obtain rfl : a = a' := by simpa using ha'
    simp
  set h : W → V := fun w => if hw : w ∈ T.shared g then (f' ⟨w, hw⟩).1 else x with hh
  set s : Finset ↥(T.e g) := univ.filter fun w => w.1 ∈ T.shared g with hs
  have himg : s.image (fun w => h w.1) ⊆ E := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    have hw' := (mem_filter.mp hw).2
    simp only [hh, dite_eq_left hw']
    exact hSE (f' ⟨w.1, hw'⟩).2
  have hinj : Set.InjOn (fun w : ↥(T.e g) => h w.1) s := by
    intro w hw w' hw' e
    have h1 := (mem_filter.mp (mem_coe.mp hw)).2
    have h2 := (mem_filter.mp (mem_coe.mp hw')).2
    simp only [hh, dite_eq_left h1, dite_eq_left h2] at e
    have := f'.injective (Subtype.ext e)
    exact Subtype.ext (Subtype.ext_iff.mp this :)
  obtain ⟨e, he⟩ := exists_equiv_extend_of_card_eq (α := ↥(T.e g)) (t := E)
    (by rw [Fintype.card_coe, hr]) himg hinj
  set φ : W → V := fun w => if hw : w ∈ T.e g then (e ⟨w, hw⟩).1 else x with hφ
  have φe : ∀ w (hw : w ∈ T.e g), φ w = (e ⟨w, hw⟩).1 := fun w hw => dite_eq_left hw
  have inj : Set.InjOn φ (T.e g) := by
    intro w hw w' hw' h'
    rw [φe w hw, φe w' hw'] at h'
    exact Subtype.ext_iff.mp (e.injective (Subtype.ext h'))
  have img : (T.e g).image φ = E := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun w hw => ?_) ?_
    · rw [φe w hw]; exact (e ⟨w, hw⟩).2
    · rw [card_image_of_injOn inj, hr]
  have shval : ∀ w (hw : w ∈ T.shared g), φ w = (f' ⟨w, hw⟩).1 := by
    intro w hw
    have := he ⟨w, shsub hw⟩ (mem_filter.mpr ⟨mem_univ _, hw⟩)
    rw [φe w (shsub hw), this]
    exact dite_eq_left hw
  refine ⟨φ, inj, img, fun w hw => ?_, fun a ha => ?_⟩
  · rw [shval w hw]; exact (f' _).2
  · rw [shval a (hα a ha).1]; exact hf' a ha

/-- The main case: every edge is larger than the number of shared vertices. -/
lemma coloring_of_lt (hk : 2 ≤ k) (hb : 1 ≤ b) (hbr : b < r)
    (hshared : ∀ i, (T.shared i).card ≤ b) (hr : ∀ E ∈ Ed, E.card = r)
    (hN : 32 * t * b ^ 2 * k ^ 3 < N)
    (hfree : ∀ a, ¬ ∃ f : W → V, Function.Injective f ∧
      ∀ i, (T.e i).image f ∈ Ed ∧ lab ((T.e i).image f) = a) :
    ∃ col : V → Fin N, ∀ E ∈ Ed, ∃ u ∈ E, ∃ v ∈ E, col u ≠ col v := by
  classical
  have hk1 : 1 ≤ k := by lia
  have hN0 : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hN
  set z : Fin k := ⟨0, by lia⟩ with hz
  have hz0 : z.val = 0 := rfl
  set free : (V → Option (Fin N)) → Finset V := fun col => univ.filter fun v => col v = none
    with hfreeS
  set unsafeE : (V → Option (Fin N)) → Lists W V k t N → Finset (Finset V) := fun col L =>
    Ed.filter fun E => (E ∩ free col).card ≤ b ∧ ¬ Safe T z b col L E with hunsafe
  have main : ∀ (n : ℕ) (col : V → Option (Fin N)) (L : Lists W V k t N) (Tr : Finset (V × V)),
      (free col).card * (Ed.card + 1) + (unsafeE col L).card = n →
      GoodLists T Ed lab z b col L → Balanced Tr → Tr ⊆ arcs L →
      (∀ p ∈ arcs L, col p.1 ≠ none → col p.2 = none → p ∈ Tr) →
      (∀ E ∈ Ed, (E ∩ free col).card < b → Safe T z b col L E) →
      ∃ col : V → Fin N, ∀ E ∈ Ed, ∃ u ∈ E, ∃ v ∈ E, col u ≠ col v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro col L Tr hn hL hbal hsub harc hsafe
      by_cases hE : ∃ E ∈ Ed, (E ∩ free col).card = b ∧ ¬ Safe T z b col L E
      · -- add a record for an exposed edge
        obtain ⟨E, hEd, hcard, hns⟩ := hE
        set S := E.filter fun v => col v = none with hS
        have hSf : E ∩ free col = S := by
          ext v; simp [hfreeS, hS]
        have hSb : S.card = b := hSf ▸ hcard
        set a := lab E with ha
        -- the prefix is monochromatic
        obtain ⟨u, huE, c0, hu⟩ : ∃ u ∈ E, ∃ c, col u = some c := by
          by_contra hc
          push Not at hc
          have : S = E := filter_true_of_mem fun v hv =>
            Option.eq_none_iff_forall_ne_some.mpr fun c => hc v hv c
          rw [this, hr E hEd] at hSb
          lia
        have hP : ∀ v ∈ E, ∀ d, col v = some d → d = c0 := by
          intro v hv d hd
          by_contra h
          exact hns (Or.inl ⟨v, hv, u, huE, d, c0, hd, hu, h⟩)
        have hF : ∀ x ∈ S, ¬ Forb T z b col L x c0 := by
          intro x hx h
          obtain ⟨hxE, hxc⟩ := mem_filter.mp hx
          exact hns (Or.inr (Or.inl ⟨x, hxE, hxc, u, huE, c0, hu, h⟩))
        -- copies of the whole branch at `g`, anchored at `x`
        have build : ∀ (g : Fin k), (∀ y ∈ S, ∀ h, h ≠ z → T.size h < T.size g →
              (L y a h).length = cap b k) → ∀ x ∈ S, ∃ ν : Sample W V k N → ℝ,
            (∀ ω, 0 ≤ ν ω) ∧ (∑ ω, ν ω = 1) ∧
            (∀ ω, ν ω ≠ 0 → IsCopy T Ed lab a x g ω.1 ∧ (g ≠ z → Supp T Ed lab col b a x g ω)) ∧
            (∀ c, ex ν (fun ω => nc T g ω c) ≤
              (if c0 = c then 1 else 0) + (bound b k (T.size g) - 1 / (16 * b * k ^ 2))) ∧
            (∀ v, ex ν (fun ω => nx T g ω v) ≤
              (if v ∈ S.erase x then 1 else 0) +
                (bound b k (T.size g) - 1 / (16 * b * k ^ 2))) := by
          intro g hfull x hx
          obtain ⟨hxE, hxc⟩ := mem_filter.mp hx
          have neW : Nonempty W := by
            have : (T.e g).Nonempty := card_pos.mp (by rw [T.card]; lia)
            exact ⟨this.choose⟩
          -- the anchor of `g`, if it has one
          obtain ⟨α0, hα0, hα0'⟩ : ∃ α0 : Option W,
              (∀ w ∈ α0, w ∈ T.e g ∧ T.home w < g) ∧
              (∀ w ∈ T.e g, T.home w < g → w ∈ α0) := by
            by_cases hg : 0 < g.val
            · obtain ⟨w, hw, hlt, huniq⟩ := T.exists_anchor hg
              refine ⟨some w, fun w' hw' => ?_, fun w' h1 h2 => by simp [huniq w' h1 h2]⟩
              obtain rfl : w = w' := by simpa using hw'
              exact ⟨hw, hlt⟩
            · refine ⟨none, fun w hw => by simp at hw, fun w _ h => ?_⟩
              have : (T.home w).val < g.val := h
              lia
          have anc_shared : ∀ w ∈ T.e g, T.home w < g → w ∈ T.shared g := fun w hw hlt =>
            mem_filter.mpr ⟨hw, T.home w, hlt.ne, T.mem_home w⟩
          obtain ⟨φ, φinj, φimg, φsh, φanc⟩ := exists_placement T (E := E) (g := g)
            (by rw [T.card, hr E hEd]) S (filter_subset _ _) (by rw [hSb]; exact hshared g)
            x α0 (fun w hw => ⟨anc_shared w (hα0 w hw).1 (hα0 w hw).2, hx⟩)
          -- the anchors of the children
          have hα : ∀ c, ∃ w, c ∈ T.children g → w ∈ T.e c ∧ T.home w = g := by
            intro c
            by_cases hc : c ∈ T.children g
            · obtain ⟨-, -, w, hw, h⟩ := mem_filter.mp hc
              exact ⟨w, fun _ => ⟨hw, h⟩⟩
            · exact ⟨Classical.choice neW, fun h => absurd h hc⟩
          choose α hα using hα
          have childz : ∀ c ∈ T.children g, c ≠ z := fun c hc h => by
            have := T.lt_of_child hc
            rw [h] at this
            exact Nat.not_lt_zero _ this
          have αsh : ∀ c ∈ T.children g, α c ∈ T.shared g := by
            intro c hc
            obtain ⟨h1, h2⟩ := hα c hc
            exact mem_filter.mpr ⟨h2 ▸ T.mem_home _, c, (T.lt_of_child hc).ne', h1⟩
          have yS : ∀ c ∈ T.children g, φ (α c) ∈ S := fun c hc => φsh _ (αsh c hc)
          have full : ∀ c ∈ T.children g, (L (φ (α c)) a c).length = cap b k :=
            fun c hc => hfull _ (yS c hc) c (childz c hc) (T.size_child hc)
          have light : ∀ c ∈ T.children g,
              ex (avg b (L (φ (α c)) a c)) (fun ω => load T col c ω c0) ≤
                (T.size c : ℝ) / (8 * k ^ 2) := by
            intro c hc
            by_contra h
            push Not at h
            exact hF _ (yS c hc) ⟨a, c, childz c hc, Or.inr ⟨full c hc, h⟩⟩
          obtain ⟨ν, ν0, ν1, νsupp, νnc, νnx⟩ := glue T Ed lab hk hb col a E hEd ha.symm
            c0 hP hSb g φ φinj φimg (fun w hw => (mem_filter.mp (φsh w hw)).2) x
            (fun w hw hlt => φanc w (hα0' w hw hlt)) (fun c => φ (α c))
            (fun c hc w hw hlt => by
              have h1 : T.home w = g := T.child_anchor hc hw hlt
              have pos : 0 < c.val := by
                have : g.val < c.val := T.lt_of_child hc
                lia
              obtain ⟨w0, -, -, huniq⟩ := T.exists_anchor pos
              obtain ⟨h2, h3⟩ := hα c hc
              rw [huniq w hw hlt, ← huniq (α c) h2 (h3 ▸ T.lt_of_child hc)])
            (fun c => avg b (L (φ (α c)) a c))
            (fun c hc => child_of_full T Ed lab hb hk1 hL a _ (full c hc)) light
          refine ⟨ν, ν0, ν1, fun ω hω => ?_, νnc, νnx⟩
          obtain ⟨hcopy, h⟩ := νsupp ω hω
          obtain ⟨hexc, hcov⟩ := h hxE hxc
          refine ⟨hcopy, fun hgz => ⟨hcopy, hexc, hcov fun u hu hux => ?_⟩⟩
          have hxim : x ∈ (T.e g).image φ := φimg.symm ▸ hxE
          rcases α0 with - | w
          · by_cases hg : 0 < g.val
            · obtain ⟨w, hw, hlt, -⟩ := T.exists_anchor hg
              have := hα0' w hw hlt
              simp at this
            exact absurd (Fin.ext (by rw [hz0]; lia) : g = z) hgz
          · have h1 := hα0 w rfl
            have h2 := φanc w rfl
            rw [φinj hu h1.1 (hux.trans h2.symm)]
            exact h1.2
        set cand := (S ×ˢ (univ.erase z)).filter fun p => (L p.1 a p.2).length < cap b k
          with hcand
        have full_of : ∀ y ∈ S, ∀ h, h ≠ z → (y, h) ∉ cand → (L y a h).length = cap b k := by
          intro y hy h hh hn
          refine le_antisymm (hL y a h).2.1 (not_lt.mp fun hlt => hn ?_)
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hy, mem_erase.mpr ⟨hh, mem_univ _⟩⟩, hlt⟩
        have Sne : S.Nonempty := card_pos.mp (by lia)
        rcases cand.eq_empty_or_nonempty with hce | hce
        · -- all lists are full, so the whole tree embeds
          obtain ⟨x, hx⟩ := Sne
          obtain ⟨ν, -, ν1, νsupp, -, -⟩ := build z (fun y hy h hh _ =>
            full_of y hy h hh (by simp [hce])) x hx
          obtain ⟨ω, -, hω⟩ := exists_ne_zero_of_sum_ne_zero (by rw [ν1]; exact one_ne_zero)
          obtain ⟨hinj, hed, -⟩ := (νsupp ω hω).1
          have all : ∀ i, i ∈ T.desc z := fun i => T.desc_zero hz0 ▸ mem_univ i
          exact absurd ⟨ω.1, fun w w' h => hinj (Or.inl (all _)) (Or.inl (all _)) h,
            fun i => hed i (all i)⟩ (hfree a)
        obtain ⟨⟨x, g⟩, hm, hmin⟩ := exists_min_image cand (fun p => T.size p.2) hce
        obtain ⟨hm1, hlen⟩ := mem_filter.mp hm
        obtain ⟨hx, hg⟩ := mem_product.mp hm1
        replace hg : g ≠ z := ne_of_mem_erase hg
        dsimp only at hx hg hlen
        obtain ⟨hxE, hxc⟩ := mem_filter.mp hx
        obtain ⟨ν, ν0, ν1, νsupp, νnc, νnx⟩ := build g (fun y hy h hh hlt =>
          full_of y hy h hh fun hc => (hmin (y, h) hc).not_gt hlt) x hx
        set R : Record W V k N := ⟨c0, S.erase x, ν⟩ with hR
        have hRv : Valid T Ed lab col b a x g R :=
          ⟨ν0, ν1, fun ω hω => (νsupp ω hω).2 hg, νnc, νnx, by
            change (S.erase x).card ≤ b - 1
            rw [card_erase_of_mem hx, hSb]⟩
        set L' : Lists W V k t N := Function.update L x
          (Function.update (L x) a (Function.update (L x a) g (R :: L x a g))) with hL'def
        have L'at : L' x a g = R :: L x a g := by simp [hL'def]
        have L'ne : ∀ y a' g', ¬(y = x ∧ a' = a ∧ g' = g) → L' y a' g' = L y a' g' := by
          intro y a' g' h
          rw [hL'def]
          by_cases hy : y = x
          · subst hy
            rw [Function.update_self]
            by_cases ha' : a' = a
            · subst ha'
              rw [Function.update_self, Function.update_of_ne fun e => h ⟨rfl, rfl, e⟩]
            · rw [Function.update_of_ne ha']
          · rw [Function.update_of_ne hy]
        have L'mem : ∀ y a' g', ∀ R' ∈ L y a' g', R' ∈ L' y a' g' := by
          intro y a' g' R' h
          by_cases e : y = x ∧ a' = a ∧ g' = g
          · obtain ⟨rfl, rfl, rfl⟩ := e
            rw [L'at]
            exact List.mem_cons_of_mem _ h
          · rwa [L'ne _ _ _ e]
        have arcmono : arcs L ⊆ arcs L' := by
          intro p hp
          obtain ⟨a', g', R', h1, h2⟩ := mem_arcs.mp hp
          exact mem_arcs.mpr ⟨a', g', R', L'mem _ _ _ _ h1, h2⟩
        have forbmono : ∀ y d, Forb T z b col L y d → Forb T z b col L' y d := by
          rintro y d ⟨a', g', hg', h⟩
          refine ⟨a', g', hg', h.imp (fun ⟨R', h1, h2⟩ => ⟨R', L'mem _ _ _ _ h1, h2⟩)
            fun ⟨h1, h2⟩ => ?_⟩
          have e : ¬(y = x ∧ a' = a ∧ g' = g) := by
            rintro ⟨rfl, rfl, rfl⟩
            exact hlen.ne h1
          rw [L'ne _ _ _ e]
          exact ⟨h1, h2⟩
        have safemono : ∀ E', Safe T z b col L E' → Safe T z b col L' E' := by
          intro E' h
          rcases h with h | ⟨y, hy, hyc, u', hu', d, hud, hfb⟩ | ⟨u', hu', v, hv, huv, h, hne⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨y, hy, hyc, u', hu', d, hud, forbmono _ _ hfb⟩)
          · exact Or.inr (Or.inr ⟨u', hu', v, hv, arcmono huv, h, hne⟩)
        have safeE : Safe T z b col L' E := by
          refine Or.inr (Or.inl ⟨x, hxE, hxc, u, huE, c0, hu, a, g, hg, Or.inl ⟨R, ?_, rfl⟩⟩)
          rw [L'at]
          exact List.mem_cons_self
        have good' : GoodLists T Ed lab z b col L' := by
          intro y a' g'
          by_cases e : y = x ∧ a' = a ∧ g' = g
          swap
          · rw [L'ne _ _ _ e]
            exact hL y a' g'
          obtain ⟨e1, e2, e3⟩ := e
          rw [e1, e2, e3]
          obtain ⟨-, -, g3, g4⟩ := hL x a g
          rw [L'at]
          refine ⟨fun h => absurd h hg, by simpa using hlen, fun R' hR' => ?_,
            List.pairwise_cons.mpr ⟨fun R' hR' => ⟨?_, ?_⟩, g4⟩⟩
          · rcases List.mem_cons.mp hR' with rfl | hR'
            exacts [hRv, g3 R' hR']
          · exact fun h => hF x hx ⟨a, g, hg, Or.inl ⟨R', hR', h.symm⟩⟩
          · refine disjoint_left.mpr fun v h1 h2 => hns ?_
            obtain ⟨hvy, hv⟩ := mem_erase.mp h1
            obtain ⟨hvE, -⟩ := mem_filter.mp hv
            exact Or.inr (Or.inr ⟨x, hxE, v, hvE, mem_arcs.mpr ⟨a, g, R', hR', h2⟩,
              Or.inl hxc, hvy.symm⟩)
        have fewer : (unsafeE col L').card < (unsafeE col L).card := by
          refine card_lt_card (ssubset_iff_of_subset (fun E' h => ?_) |>.mpr ⟨E, ?_, ?_⟩)
          · obtain ⟨h1, h2, h3⟩ := mem_filter.mp h
            exact mem_filter.mpr ⟨h1, h2, fun h => h3 (safemono _ h)⟩
          · exact mem_filter.mpr ⟨hEd, hcard.le, hns⟩
          · exact fun h => (mem_filter.mp h).2.2 safeE
        refine ih _ ?_ col L' Tr rfl good' hbal (hsub.trans arcmono) ?_ ?_
        · lia
        · intro p hp hp1 hp2
          refine harc p ?_ hp1 hp2
          obtain ⟨a', g', R', h1, h2⟩ := mem_arcs.mp hp
          by_cases e : p.1 = x ∧ a' = a ∧ g' = g
          · exact absurd (e.1 ▸ hxc) hp1
          · rw [L'ne _ _ _ e] at h1
            exact mem_arcs.mpr ⟨a', g', R', h1, h2⟩
        · exact fun E' hE' h => safemono _ (hsafe E' hE' h)
      · push Not at hE
        have all : ∀ E ∈ Ed, (E ∩ free col).card ≤ b → Safe T z b col L E := by
          intro E hEd h
          rcases h.lt_or_eq with h | h
          exacts [hsafe E hEd h, hE E hEd h]
        rcases (free col).eq_empty_or_nonempty with hf | hf
        · have tot : ∀ v, ∃ c, col v = some c := by
            intro v
            rcases h : col v with - | c
            · have : v ∈ free col := mem_filter.mpr ⟨mem_univ _, h⟩
              simp [hf] at this
            · exact ⟨c, rfl⟩
          choose col' hcol' using tot
          refine ⟨col', fun E hEd => ?_⟩
          rcases all E hEd (by simp [hf]) with ⟨u, hu, v, hv, c, d, h1, h2, h3⟩ |
            ⟨x, -, h, -⟩ | ⟨x, -, y, -, -, h, -⟩
          · rw [hcol', Option.some.injEq] at h1 h2
            exact ⟨u, hu, v, hv, by rw [h1, h2]; exact h3⟩
          · rw [hcol'] at h; simp at h
          · rcases h with h | h <;> · rw [hcol'] at h; simp at h
        · -- color a sink
          obtain ⟨Tr', x, h1, h2, h3, hx, hsink⟩ := exists_sink (arcs L) Tr hsub hbal _ hf
          have hxc : col x = none := (mem_filter.mp hx).2
          set D := t * (k - 1) * (cap b k * (b - 1)) with hD
          -- outgoing arcs
          have out : ((arcs L).filter fun p => p.1 = x).card ≤ D := by
            have hsub' : ((arcs L).filter fun p => p.1 = x) ⊆
                (univ.biUnion fun a => (univ.erase z).biUnion fun g =>
                  ((L x a g).toFinset.biUnion fun R => R.exc)).image fun y => (x, y) := by
              intro p hp
              obtain ⟨hpa, hpx⟩ := mem_filter.mp hp
              obtain ⟨a, g, R, hR, hy⟩ := mem_arcs.mp hpa
              rw [hpx] at hR
              refine mem_image.mpr ⟨p.2, ?_, by rw [← hpx]⟩
              have hg : g ≠ z := fun h => by
                rw [(hL x a g).1 h] at hR
                simp at hR
              exact mem_biUnion.mpr ⟨a, mem_univ _, mem_biUnion.mpr ⟨g,
                mem_erase.mpr ⟨hg, mem_univ _⟩, mem_biUnion.mpr ⟨R, List.mem_toFinset.mpr hR, hy⟩⟩⟩
            refine (card_le_card hsub').trans (card_image_le.trans (card_biUnion_le.trans ?_))
            refine (sum_le_sum (g := fun _ : Fin t => (k - 1) * (cap b k * (b - 1)))
              fun a _ => ?_).trans_eq (by
                rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hD]; ring)
            refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => cap b k * (b - 1))
              fun g _ => ?_).trans_eq (by
                rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
                  smul_eq_mul]))
            refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => b - 1) fun R hR =>
              ((hL x a g).2.2.1 R (List.mem_toFinset.mp hR)).2.2.2.2.2).trans ?_)
            rw [sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (hL x a g).2.1)
          -- excluded colors
          set F := univ.filter fun c => Forb T z b col L x c with hF
          have Fcard : F.card ≤ t * (k - 1) * (cap b k + 8 * b * k ^ 2) := by
            set heavy : Fin t → Fin k → Finset (Fin N) := fun a g => univ.filter fun c =>
              (L x a g).length = cap b k ∧
                (T.size g : ℝ) / (8 * k ^ 2) < wt T col b g (L x a g) c with hheavy
            have hsub' : F ⊆ univ.biUnion fun a => (univ.erase z).biUnion fun g =>
                ((L x a g).map Record.color).toFinset ∪ heavy a g := by
              intro c hc
              obtain ⟨a, g, hg, h⟩ := (mem_filter.mp hc).2
              refine mem_biUnion.mpr ⟨a, mem_univ _, mem_biUnion.mpr ⟨g,
                mem_erase.mpr ⟨hg, mem_univ _⟩, mem_union.mpr ?_⟩⟩
              rcases h with ⟨R, hR, rfl⟩ | h
              · exact Or.inl (List.mem_toFinset.mpr (List.mem_map_of_mem hR))
              · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)
            have hcard : ∀ a g, (heavy a g).card ≤ 8 * b * k ^ 2 := by
              intro a g
              rcases (heavy a g).eq_empty_or_nonempty with h | ⟨c0, hc0⟩
              · simp [h]
              have hfull := (mem_filter.mp hc0).2.1
              have hv := (hL x a g).2.2.1
              have capR : (0 : ℝ) < cap b k := by
                have : 0 < cap b k := by unfold cap; positivity
                exact_mod_cast this
              have μ0 : ∀ ω, 0 ≤ avg b (L x a g) ω := fun ω =>
                div_nonneg (sum_map_nonneg fun R hR => (hv R hR).1 ω) capR.le
              have μ1 : ∑ ω, avg b (L x a g) ω = 1 := by
                have h1 : ex (avg b (L x a g)) (fun _ => 1) = 1 := by
                  rw [ex_avg]
                  have : ((L x a g).map fun R => ex R.μ fun _ => (1 : ℝ)) =
                      (L x a g).map fun _ => (1 : ℝ) :=
                    List.map_congr_left fun R hR => ex_const (hv R hR).2.1 1
                  rw [this, List.map_const', List.sum_replicate, hfull, nsmul_eq_mul, mul_one,
                    div_self capR.ne']
                simpa [ex] using h1
              -- the loads of all colors add to at most `b` times the size
              have total : ∑ c, wt T col b g (L x a g) c ≤ (b : ℝ) * T.size g := by
                unfold wt
                rw [← ex_sum]
                refine (ex_le_ex μ0 fun ω hω => ?_).trans_eq (ex_const μ1 _)
                have : (L x a g).map (fun R => R.μ ω) ≠ [] ∧ ∃ R ∈ L x a g, R.μ ω ≠ 0 := by
                  have h' : ∃ R ∈ L x a g, R.μ ω ≠ 0 := by
                    by_contra hc
                    push Not at hc
                    refine hω ?_
                    unfold avg
                    rw [List.sum_eq_zero, zero_div]
                    intro y hy
                    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hy
                    exact hc R hR
                  obtain ⟨R, hR, h⟩ := h'
                  exact ⟨by simpa using List.ne_nil_of_mem hR, R, hR, h⟩
                obtain ⟨-, R, hR, hμ⟩ := this
                have hexc := ((hv R hR).2.2.1 ω hμ).2.1
                unfold load nc
                rw [sum_add_distrib, sum_comm, sum_comm (s := univ)]
                have e1 : ∑ h ∈ T.desc g, ∑ c, (if ω.2.1 h = c then (1 : ℝ) else 0) = T.size g := by
                  simp [Tree.size]
                have e2 : ∑ h ∈ T.desc g, ∑ c, (((ω.2.2 h).filter fun v => col v = some c).card : ℝ)
                    ≤ ((b : ℝ) - 1) * T.size g := by
                  refine (sum_le_sum (g := fun _ => (b : ℝ) - 1) fun h hh => ?_).trans_eq
                    (by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl)
                  have h1 : ∑ c, ((ω.2.2 h).filter fun v => col v = some c).card ≤
                      (ω.2.2 h).card := by
                    rw [← card_biUnion]
                    · exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
                    intro c _ d _ hcd
                    refine disjoint_left.mpr fun v h1 h2 => hcd ?_
                    exact Option.some.inj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
                  have h2 : ∑ c, ((ω.2.2 h).filter fun v => col v = some c).card + 1 ≤ b := by
                    have := hexc h hh
                    lia
                  have : (∑ c, (((ω.2.2 h).filter fun v => col v = some c).card : ℝ)) + 1 ≤ b := by
                    exact_mod_cast h2
                  linarith
                rw [e1]
                linarith
              have lower : ((heavy a g).card : ℝ) * ((T.size g : ℝ) / (8 * k ^ 2)) ≤
                  ∑ c, wt T col b g (L x a g) c := by
                refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (heavy a g))
                  fun c _ _ => sum_nonneg fun ω _ => mul_nonneg (μ0 ω) (add_nonneg
                    (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                    (sum_nonneg fun _ _ => Nat.cast_nonneg _)))
                rw [← nsmul_eq_mul, ← sum_const]
                exact sum_le_sum fun c hc => (mem_filter.mp hc).2.2.le
              have sp : (0 : ℝ) < T.size g := by exact_mod_cast T.size_pos g
              have kp : (0 : ℝ) < k := by exact_mod_cast hk1
              have h3 := lower.trans total
              rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h3
              have h4 : ((heavy a g).card : ℝ) ≤ 8 * b * k ^ 2 := by
                refine le_of_mul_le_mul_right ?_ sp
                linarith
              exact_mod_cast h4
            refine (card_le_card hsub').trans (card_biUnion_le.trans ?_)
            refine (sum_le_sum (g := fun _ : Fin t => (k - 1) * (cap b k + 8 * b * k ^ 2))
              fun a _ => ?_).trans_eq (by
                rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring)
            refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => cap b k + 8 * b * k ^ 2)
              fun g _ => ?_).trans_eq (by
                rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
                  smul_eq_mul]))
            refine (card_union_le _ _).trans (Nat.add_le_add ?_ (hcard a g))
            exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact (hL x a g).2.1)
          -- choose the color
          set out' := ((arcs L).filter fun p => p.1 = x).image fun p => col p.2 with hout'
          set in' := (Tr'.filter fun p => p.2 = x).image fun p => col p.1 with hin'
          have incard : (Tr'.filter fun p => p.2 = x).card ≤ D := by
            rw [← h3 x]
            exact (card_le_card (filter_subset_filter _ h2)).trans out
          set bad : Finset (Option (Fin N)) := F.image some ∪ out' ∪ in' with hbad
          have badcard : bad.card < N := by
            have h4 : bad.card ≤ t * (k - 1) * (cap b k + 8 * b * k ^ 2) + D + D := by
              refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
                (Nat.add_le_add ?_ ?_)) ?_)
              exacts [card_image_le.trans Fcard, card_image_le.trans out,
                card_image_le.trans incard]
            refine lt_of_le_of_lt (h4.trans ?_) hN
            obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
            have hk' : k - 1 ≤ k := Nat.sub_le _ _
            rw [hD]
            unfold cap
            rw [show 1 + b' - 1 = b' by lia]
            have : t * (k - 1) * (16 * (1 + b') * k ^ 2 + 8 * (1 + b') * k ^ 2) +
                t * (k - 1) * (16 * (1 + b') * k ^ 2 * b') +
                t * (k - 1) * (16 * (1 + b') * k ^ 2 * b') =
                t * (k - 1) * k ^ 2 * ((1 + b') * (24 + 32 * b')) := by ring
            rw [this, show 32 * t * (1 + b') ^ 2 * k ^ 3 =
              t * k * k ^ 2 * ((1 + b') * (32 + 32 * b')) by ring]
            exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk'))
              (Nat.mul_le_mul_left _ (by lia))
          obtain ⟨c, hc⟩ : ∃ c : Fin N, some c ∉ bad := by
            by_contra hcon
            push Not at hcon
            have : (univ : Finset (Fin N)).image some ⊆ bad := fun y hy => by
              obtain ⟨c, -, rfl⟩ := mem_image.mp hy
              exact hcon c
            have := card_le_card this
            rw [card_image_of_injective _ (Option.some_injective _), card_univ,
              Fintype.card_fin] at this
            lia
          set col' := Function.update col x (some c) with hcol'
          have keep : ∀ v d, col v = some d → col' v = some d := by
            intro v d h
            rw [hcol', Function.update_of_ne]
            · exact h
            rintro rfl
            rw [hxc] at h
            simp at h
          have cx : col' x = some c := Function.update_self ..
          have cne : ∀ v, v ≠ x → col' v = col v := fun v h => Function.update_of_ne h ..
          have free' : free col' = (free col).erase x := by
            ext v
            rcases eq_or_ne v x with rfl | h
            · simp [hfreeS, cx]
            · simp [hfreeS, cne v h, h]
          have wtmono : ∀ (a : Fin t) (y : V) g d, (∀ R ∈ L y a g, ∀ ω, 0 ≤ R.μ ω) →
              wt T col b g (L y a g) d ≤ wt T col' b g (L y a g) d := by
            intro a y g d h0
            refine ex_le_ex (fun ω => div_nonneg (sum_map_nonneg fun R hR => h0 R hR ω)
              (Nat.cast_nonneg _)) fun ω _ => add_le_add le_rfl (sum_le_sum fun h _ => ?_)
            exact_mod_cast card_le_card (monotone_filter_right _ fun v hv e => keep v d e)
          have forbmono : ∀ y d, Forb T z b col L y d → Forb T z b col' L y d := by
            rintro y d ⟨a, g, hg, h⟩
            refine ⟨a, g, hg, h.imp id fun ⟨h1, h2⟩ => ⟨h1, h2.trans_le
              (wtmono a y g d fun R hR => ((hL y a g).2.2.1 R hR).1)⟩⟩
          have hL' : GoodLists T Ed lab z b col' L := by
            intro y a g
            obtain ⟨g1, g2, g3, g4⟩ := hL y a g
            refine ⟨g1, g2, fun R hR => ?_, g4⟩
            obtain ⟨v1, v2, v3, v4, v5, v6⟩ := g3 R hR
            refine ⟨v1, v2, fun ω hω => ?_, v4, v5, v6⟩
            obtain ⟨s1, s2, s3⟩ := v3 ω hω
            refine ⟨s1, s2, fun w hw => ?_⟩
            obtain ⟨h, hh, hv⟩ := s3 w hw
            exact ⟨h, hh, hv.imp id (keep _ _)⟩
          have safemono : ∀ E ∈ Ed, Safe T z b col L E → Safe T z b col' L E := by
            intro E _ h
            rcases h with ⟨u, hu, v, hv, d, e, h4, h5, h6⟩ | ⟨y, hy, hyc, u, hu, d, hud, hfb⟩ |
              ⟨u, hu, v, hv, huv, hnone, hne⟩
            · exact Or.inl ⟨u, hu, v, hv, d, e, keep _ _ h4, keep _ _ h5, h6⟩
            · rcases eq_or_ne y x with rfl | hyx
              · refine Or.inl ⟨y, hy, u, hu, c, d, cx, keep _ _ hud, fun e => hc ?_⟩
                exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _
                  (mem_filter.mpr ⟨mem_univ _, e ▸ hfb⟩)))
              · exact Or.inr (Or.inl ⟨y, hy, (cne y hyx).trans hyc, u, hu, d, keep _ _ hud,
                  forbmono _ _ hfb⟩)
            · rcases eq_or_ne u x with rfl | hux
              · have hvx : v ≠ u := hne.symm
                rcases hcv : col v with - | d
                · exact Or.inr (Or.inr ⟨u, hu, v, hv, huv, Or.inr ((cne v hvx).trans hcv), hne⟩)
                refine Or.inl ⟨u, hu, v, hv, c, d, cx, keep _ _ hcv, fun e => hc ?_⟩
                exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(u, v),
                  mem_filter.mpr ⟨huv, rfl⟩, by rw [hcv, e]⟩))
              rcases eq_or_ne v x with rfl | hvx
              · rcases hcu : col u with - | d
                · exact Or.inr (Or.inr ⟨u, hu, v, hv, huv, Or.inl ((cne u hux).trans hcu), hne⟩)
                have : (u, v) ∈ Tr' := h1 (harc _ huv (by rw [hcu]; simp) hxc)
                refine Or.inl ⟨v, hv, u, hu, c, d, cx, keep _ _ hcu, fun e => hc ?_⟩
                exact mem_union_right _ (mem_image.mpr ⟨(u, v),
                  mem_filter.mpr ⟨this, rfl⟩, by rw [hcu, e]⟩)
              refine Or.inr (Or.inr ⟨u, hu, v, hv, huv, ?_, hne⟩)
              rw [cne u hux, cne v hvx]
              exact hnone
          have hcardfree : (free col').card + 1 = (free col).card := by
            rw [free', card_erase_add_one hx]
          refine ih _ ?_ col' L Tr' rfl hL' h3 h2 ?_ ?_
          · have h4 : (unsafeE col' L).card ≤ Ed.card := card_filter_le _ _
            have : (free col').card * (Ed.card + 1) + (Ed.card + 1) =
                (free col).card * (Ed.card + 1) := by
              rw [← hcardfree]; ring
            lia
          · intro p hp hp1 hp2
            have h4 : p.2 ≠ x := fun h => by rw [h, cx] at hp2; simp at hp2
            rw [cne _ h4] at hp2
            rcases eq_or_ne p.1 x with h5 | h5
            · have h6 : (x, p.2) = p := by rw [← h5]
              exact h6 ▸ hsink p.2 (mem_filter.mpr ⟨mem_univ _, hp2⟩) (h6.symm ▸ hp)
            · rw [cne _ h5] at hp1
              exact h1 (harc p hp hp1 hp2)
          · intro E hEd h4
            refine safemono E hEd (all E hEd ?_)
            have h5 : E ∩ free col ⊆ insert x (E ∩ free col') := by
              intro v hv
              rw [free']
              rcases eq_or_ne v x with rfl | h
              · exact mem_insert_self _ _
              obtain ⟨h6, h7⟩ := mem_inter.mp hv
              exact mem_insert_of_mem (mem_inter.mpr ⟨h6, mem_erase.mpr ⟨h, h7⟩⟩)
            exact (card_le_card h5).trans ((card_insert_le _ _).trans h4)
  -- start with nothing colored and no records
  have start : GoodLists T Ed lab z b (fun _ => none : V → Option (Fin N)) (fun _ _ _ => []) :=
    fun _ _ _ => ⟨fun _ => rfl, Nat.zero_le _, fun R hR => by simp at hR, List.Pairwise.nil⟩
  have noarcs : arcs (fun _ _ _ => [] : Lists W V k t N) = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨_, _, R, hR, -⟩ := mem_arcs.mp hp
    simp at hR
  refine main _ (fun _ => none) (fun _ _ _ => []) ∅ rfl start (fun _ => by simp) (empty_subset _)
    (fun p hp => by simp [noarcs] at hp) fun E hEd h => ?_
  have : E ∩ free (fun _ => none) = E := by
    ext v; simp [hfreeS]
  rw [this, hr E hEd] at h
  lia

/-! ## Small edges -/

/-- A copy inside `U` of the first `j` edges, in label `a`. -/
def PartialCopy (a : Fin t) (U : Finset V) (j : ℕ) (f : W → V) : Prop :=
  Set.InjOn f {w | ∃ i : Fin k, i.val < j ∧ w ∈ T.e i} ∧
    ∀ i : Fin k, i.val < j → (T.e i).image f ∈ Ed ∧ lab ((T.e i).image f) = a ∧
      (T.e i).image f ⊆ U

/-- Without a copy of the first `j` edges there are few arcs meeting every edge. -/
lemma exists_arcs (hr2 : 2 ≤ r) (hr : ∀ E ∈ Ed, E.card = r) (a : Fin t) :
    ∀ j, 1 ≤ j → j ≤ k → ∀ U : Finset V, (¬ ∃ f, PartialCopy T Ed lab a U j f) →
      ∃ A : Finset (V × V), (∀ p ∈ A, p.1 ∈ U) ∧
        (∀ v, (A.filter fun p => p.1 = v).card ≤ k * r) ∧
        ∀ E ∈ Ed, lab E = a → E ⊆ U → ∃ p ∈ A, p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 := by
  classical
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro hk U hno
    refine ⟨∅, by simp, by simp, fun E hE hlab hEU => absurd ?_ hno⟩
    set i0 : Fin k := ⟨0, hk⟩ with hi0
    obtain ⟨v0, -⟩ : E.Nonempty := card_pos.mp (by rw [hr E hE]; lia)
    obtain ⟨g, hg⟩ := exists_equiv_extend_of_card_eq (α := ↥(T.e i0)) (t := E)
      (by rw [Fintype.card_coe, T.card, hr E hE]) (s := ∅) (f := fun _ => v0) (by simp)
      (by simp)
    set f : W → V := fun w => if h : w ∈ T.e i0 then (g ⟨w, h⟩).1 else v0 with hf
    have inj : Set.InjOn f (T.e i0) := by
      intro w hw w' hw' h
      simp only [hf, dite_eq_left (mem_coe.mp hw), dite_eq_left (mem_coe.mp hw')] at h
      exact Subtype.ext_iff.mp (g.injective (Subtype.ext h))
    have img : (T.e i0).image f = E := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr fun w hw => ?_) ?_
      · simp only [hf, dite_eq_left hw]; exact (g _).2
      · rw [card_image_of_injOn inj, T.card, hr E hE]
    have only : ∀ i : Fin k, i.val < 1 → i = i0 := fun i hi => Fin.ext (by
      change i.val = 0; lia)
    refine ⟨f, ?_, fun i hi => ?_⟩
    · rintro w ⟨i, hi, hw⟩ w' ⟨i', hi', hw'⟩ h
      rw [only i hi] at hw
      rw [only i' hi'] at hw'
      exact inj hw hw' h
    · rw [only i hi, img]
      exact ⟨hE, hlab, hEU⟩
  | succ j hj ih =>
    intro hk U hno
    set ij : Fin k := ⟨j, hk⟩ with hij
    have pos : 0 < ij.val := hj
    obtain ⟨α, hα, hαlt, huniq⟩ := T.exists_anchor pos
    -- the images of the next anchor
    set M := U.filter fun x => ∃ f, PartialCopy T Ed lab a U j f ∧ f α = x with hM
    have hcop : ∀ x, ∃ f : W → V, x ∈ M → PartialCopy T Ed lab a U j f ∧ f α = x := by
      intro x
      by_cases hx : x ∈ M
      · obtain ⟨-, f, h⟩ := mem_filter.mp hx
        exact ⟨f, fun _ => h⟩
      · exact ⟨fun _ => x, fun h => absurd h hx⟩
    choose F hF using hcop
    set verts : Finset W := (univ.filter fun i : Fin k => i.val < j).biUnion T.e with hverts
    have memv : ∀ w, w ∈ verts ↔ ∃ i : Fin k, i.val < j ∧ w ∈ T.e i := by
      intro w
      simp [hverts]
    have vcard : verts.card ≤ k * r := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun i _ => T.card i, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (by simp))
    set new : Finset (V × V) := M.biUnion fun x =>
      ((verts.image (F x)).erase x).image fun y => (x, y) with hnew
    have memnew : ∀ p, p ∈ new ↔ p.1 ∈ M ∧ p.2 ∈ (verts.image (F p.1)).erase p.1 := by
      intro p
      simp only [hnew, mem_biUnion, mem_image]
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        exact ⟨hx, hy⟩
      · rintro ⟨h1, h2⟩
        exact ⟨p.1, h1, p.2, h2, rfl⟩
    have hno' : ¬ ∃ f, PartialCopy T Ed lab a (U \ M) j f := by
      rintro ⟨f, hinj, hed⟩
      have hU : PartialCopy T Ed lab a U j f :=
        ⟨hinj, fun i hi => ⟨(hed i hi).1, (hed i hi).2.1, (hed i hi).2.2.trans sdiff_subset⟩⟩
      -- the anchor lies on an earlier edge
      obtain ⟨i, hi, hαi⟩ : ∃ i : Fin k, i.val < j ∧ α ∈ T.e i :=
        ⟨T.home α, hαlt, T.mem_home α⟩
      have h1 : f α ∈ U \ M := (hed i hi).2.2 (mem_image_of_mem _ hαi)
      obtain ⟨h2, h3⟩ := mem_sdiff.mp h1
      exact h3 (mem_filter.mpr ⟨h2, f, hU, rfl⟩)
    obtain ⟨A, hAU, hAout, hAedge⟩ := ih (by lia) (U \ M) hno'
    refine ⟨A ∪ new, fun p hp => ?_, fun v => ?_, fun E hE hlab hEU => ?_⟩
    · rcases mem_union.mp hp with hp | hp
      · exact (mem_sdiff.mp (hAU p hp)).1
      · exact (mem_filter.mp ((memnew p).mp hp).1).1
    · by_cases hv : v ∈ M
      · have : (A ∪ new).filter (fun p => p.1 = v) ⊆
            ((verts.image (F v)).erase v).image fun y => (v, y) := by
          intro p hp
          obtain ⟨hpu, hpv⟩ := mem_filter.mp hp
          rcases mem_union.mp hpu with h | h
          · exact absurd (hpv ▸ hv) (mem_sdiff.mp (hAU p h)).2
          · exact mem_image.mpr ⟨p.2, hpv ▸ ((memnew p).mp h).2, by rw [← hpv]⟩
        exact (card_le_card this).trans (card_image_le.trans
          ((card_erase_le).trans (card_image_le.trans vcard)))
      · have : (A ∪ new).filter (fun p => p.1 = v) ⊆ A.filter fun p => p.1 = v := by
          intro p hp
          obtain ⟨hp, h⟩ := mem_filter.mp hp
          rcases mem_union.mp hp with hp | hp
          · exact mem_filter.mpr ⟨hp, h⟩
          · exact absurd (h ▸ ((memnew p).mp hp).1) hv
        exact (card_le_card this).trans (hAout v)
    by_cases hx : ∃ x ∈ E, x ∈ M
    swap
    · push Not at hx
      obtain ⟨p, hp, h⟩ := hAedge E hE hlab fun v hv => mem_sdiff.mpr ⟨hEU hv, hx v hv⟩
      exact ⟨p, mem_union_left _ hp, h⟩
    obtain ⟨x, hxE, hxM⟩ := hx
    obtain ⟨⟨hinj, hed⟩, hFx⟩ := hF x hxM
    by_cases hmeet : ∃ y ∈ E, y ∈ (verts.image (F x)).erase x
    · obtain ⟨y, hyE, hy⟩ := hmeet
      exact ⟨(x, y), mem_union_right _ ((memnew _).mpr ⟨hxM, hy⟩), hxE, hyE,
        (ne_of_mem_erase hy).symm⟩
    -- otherwise the edge extends the copy
    exfalso
    push Not at hmeet
    refine hno ?_
    have αv : α ∈ verts := (memv α).mpr ⟨_, hαlt, T.mem_home α⟩
    obtain ⟨g, hg⟩ := exists_equiv_extend_of_card_eq (α := ↥(T.e ij)) (t := E)
      (by rw [Fintype.card_coe, T.card, hr E hE]) (s := {⟨α, hα⟩}) (f := fun _ => x)
      (by simp [hxE]) (by simp)
    have gα : (g ⟨α, hα⟩).1 = x := hg _ (mem_singleton_self _)
    set f : W → V := fun w => if h : w ∈ T.e ij then (g ⟨w, h⟩).1 else F x w with hf
    have fold : ∀ w ∈ verts, f w = F x w := by
      intro w hw
      by_cases h : w ∈ T.e ij
      · obtain ⟨i, hi, hwi⟩ := (memv w).mp hw
        have h1 : T.home w < ij := (T.home_le hwi).trans_lt hi
        have := huniq w h h1
        subst this
        simp only [hf, dite_eq_left h, gα, hFx]
      · simp only [hf, dite_eq_right h]
    have finj : Set.InjOn f (T.e ij) := by
      intro w hw w' hw' h
      simp only [hf, dite_eq_left (mem_coe.mp hw), dite_eq_left (mem_coe.mp hw')] at h
      exact Subtype.ext_iff.mp (g.injective (Subtype.ext h))
    have img : (T.e ij).image f = E := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr fun w hw => ?_) ?_
      · simp only [hf, dite_eq_left hw]; exact (g _).2
      · rw [card_image_of_injOn finj, T.card, hr E hE]
    have step : ∀ i : Fin k, i.val < j + 1 → i.val < j ∨ i = ij := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      exacts [Or.inl h, Or.inr (Fin.ext h)]
    have old : ∀ w, (∃ i : Fin k, i.val < j + 1 ∧ w ∈ T.e i) → w ∈ verts ∨ w ∈ T.e ij := by
      rintro w ⟨i, hi, hw⟩
      rcases step i hi with h | h
      exacts [Or.inl ((memv w).mpr ⟨i, h, hw⟩), Or.inr (h ▸ hw)]
    have cross : ∀ w ∈ verts, ∀ w' ∈ T.e ij, f w = f w' → w = w' := by
      intro w hw w' hw' h
      have h1 : f w' ∈ E := img ▸ mem_image_of_mem _ hw'
      rw [← h, fold w hw] at h1
      have h2 : F x w = x := by
        by_contra hc
        exact hmeet _ h1 (mem_erase.mpr ⟨hc, mem_image_of_mem _ hw⟩)
      have h3 : w = α := by
        obtain ⟨i, hi, hwi⟩ := (memv w).mp hw
        obtain ⟨i', hi', hαi⟩ := (memv α).mp αv
        exact hinj ⟨i, hi, hwi⟩ ⟨i', hi', hαi⟩ (h2.trans hFx.symm)
      rw [h3]
      refine finj hα hw' ?_
      rw [← h3]; exact h
    refine ⟨f, fun w hw w' hw' h => ?_, fun i hi => ?_⟩
    · rcases old w hw with h1 | h1 <;> rcases old w' hw' with h2 | h2
      · obtain ⟨i, hi, hwi⟩ := (memv w).mp h1
        obtain ⟨i', hi', hwi'⟩ := (memv w').mp h2
        rw [fold w h1, fold w' h2] at h
        exact hinj ⟨i, hi, hwi⟩ ⟨i', hi', hwi'⟩ h
      · exact cross w h1 w' h2 h
      · exact (cross w' h2 w h1 h.symm).symm
      · exact finj h1 h2 h
    rcases step i hi with h | h
    · have : (T.e i).image f = (T.e i).image (F x) :=
        image_congr fun w hw => fold w ((memv w).mpr ⟨i, h, hw⟩)
      rw [this]
      exact hed i h
    · rw [h, img]
      exact ⟨hE, hlab, hEU⟩

end Main

/-! ## The theorem -/

/-- **Tree chromatic Ramsey numbers.** Let `T` be a hypertree with `k ≥ 2` edges of size `r ≥ 2`,
each with at most `b` vertices shared with other edges. A finite `r`-uniform hypergraph whose
edges have `t` labels and which contains no copy of `T` in one label has a weak coloring with
`1 + 32 t b² k³` colors: no edge has all its vertices the same color. -/
theorem exists_weak_coloring {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {k r t b : ℕ} (T : Tree W k r) (hk : 2 ≤ k) (hr2 : 2 ≤ r) (hb : 1 ≤ b)
    (hshared : ∀ i, (T.shared i).card ≤ b) (Ed : Finset (Finset V)) (hr : ∀ E ∈ Ed, E.card = r)
    (lab : Finset V → Fin t)
    (hfree : ∀ a, ¬ ∃ f : W → V, Function.Injective f ∧
      ∀ i, (T.e i).image f ∈ Ed ∧ lab ((T.e i).image f) = a) :
    ∃ col : V → Fin (1 + 32 * t * b ^ 2 * k ^ 3), ∀ E ∈ Ed, ∃ u ∈ E, ∃ v ∈ E, col u ≠ col v := by
  classical
  rcases lt_or_ge b r with hbr | hrb
  · exact coloring_of_lt T Ed lab hk hb hbr hshared hr (by lia) hfree
  have each : ∀ a, ∃ A : Finset (V × V), (∀ v, (A.filter fun p => p.1 = v).card ≤ k * r) ∧
      ∀ E ∈ Ed, lab E = a → ∃ p ∈ A, p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 ≠ p.2 := by
    intro a
    obtain ⟨A, -, h1, h2⟩ := exists_arcs T Ed lab hr2 hr a k (by lia) le_rfl univ (by
      rintro ⟨f, hinj, hed⟩
      have all : ∀ w, w ∈ {w | ∃ i : Fin k, i.val < k ∧ w ∈ T.e i} := fun w => by
        obtain ⟨i, hi⟩ := T.cover w
        exact ⟨i, i.isLt, hi⟩
      exact hfree a ⟨f, fun w w' h => hinj (all w) (all w') h,
        fun i => ⟨(hed i i.isLt).1, (hed i i.isLt).2.1⟩⟩)
    exact ⟨A, h1, fun E hE hlab => h2 E hE hlab (subset_univ _)⟩
  choose A hA1 hA2 using each
  have out : ∀ v, ((univ.biUnion A).filter fun p => p.1 = v).card ≤ t * (k * r) := by
    intro v
    rw [filter_biUnion]
    refine card_biUnion_le.trans ((sum_le_sum fun a _ => hA1 a v).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hN : 2 * (t * (k * r)) < 1 + 32 * t * b ^ 2 * k ^ 3 := by
    have h1 : k * r ≤ b ^ 2 * k ^ 3 := by
      have h2 : r ≤ b ^ 2 := hrb.trans (Nat.le_self_pow two_ne_zero b)
      have h3 : k ≤ k ^ 3 := Nat.le_self_pow three_ne_zero k
      calc k * r ≤ k ^ 3 * b ^ 2 := Nat.mul_le_mul h3 h2
        _ = b ^ 2 * k ^ 3 := mul_comm _ _
    have h4 := Nat.mul_le_mul_left (2 * t) h1
    have h5 : 2 * t * (b ^ 2 * k ^ 3) ≤ 32 * t * b ^ 2 * k ^ 3 := by
      have : 2 * t * (b ^ 2 * k ^ 3) ≤ 32 * t * (b ^ 2 * k ^ 3) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
      simpa only [mul_assoc] using this
    have e : 2 * (t * (k * r)) = 2 * t * (k * r) := (mul_assoc _ _ _).symm
    lia
  obtain ⟨col, hcol⟩ := exists_coloring_of_outdegree hN (univ.biUnion A) out
  refine ⟨col, fun E hE => ?_⟩
  obtain ⟨p, hp, h1, h2, h3⟩ := hA2 (lab E) E hE rfl
  exact ⟨p.1, h1, p.2, h2, hcol p (mem_biUnion.mpr ⟨_, mem_univ _, hp⟩) h3⟩

end TreeChromaticRamsey
